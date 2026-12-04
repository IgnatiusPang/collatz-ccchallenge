#!/usr/bin/env python3
# Copyright (c) 2026 Ignatius Pang.
# SPDX-License-Identifier: Apache-2.0
"""Zenodo REST API deposition, packaging, and git-push sync tool for collatz-ccchallenge.

Packages strictly committed Git tree revisions via ``git archive`` (so
uncommitted working-tree edits never leak into a DOI snapshot), creates a new
draft version under Concept RecID ``24682230`` (``10.5281/zenodo.24682230``),
replaces inherited files, updates metadata from ``.zenodo.json``, and
optionally mints and publishes a permanent DataCite Version DOI.

Strictly loop-free functional implementation (``map`` / ``filter`` only; zero
``for``/``while`` loops or comprehensions).
"""

from __future__ import annotations

import argparse
from datetime import date
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request

ROOT_DIR = Path(__file__).resolve().parent.parent
DIST_DIR = ROOT_DIR / "dist"
CITATIONS_PATH = ROOT_DIR / "CITATION.cff"
ZENODO_JSON_PATH = ROOT_DIR / ".zenodo.json"

REPO_SLUG = "collatz-ccchallenge"
CONCEPT_RECID = "24682230"
CONCEPT_DOI = "10.5281/zenodo.24682230"

PROD_HOST = "zenodo.org"
SANDBOX_HOST = "sandbox.zenodo.org"

EXCLUDE_DIRS = frozenset({".git", ".lake", ".worktrees", "__pycache__", "dist", "target"})
EXCLUDE_EXTS = frozenset({".DS_Store", ".c", ".dll", ".dylib", ".ilean", ".llbc", ".o", ".olean", ".pyc", ".so"})
EXCLUDE_NAMES = frozenset({".DS_Store", ".env"})


def normalize_v_tag(version: str) -> str:
    """Return canonical ``vX.Y.Z`` version label."""
    stripped = version.strip().lstrip("v")
    return f"v{stripped}"


def strip_v(version: str) -> str:
    """Return bare ``X.Y.Z`` semantic version string."""
    return version.strip().lstrip("v")


def read_cff_version() -> str:
    """Read the current semantic version from ``CITATION.cff``."""
    text = CITATIONS_PATH.read_text(encoding="utf-8")
    match = re.search(r'^version:\s*["\']?([^"\'\r\n]+)["\']?', text, flags=re.MULTILINE)
    if not match:
        raise ValueError(f"Could not find 'version:' field in {CITATIONS_PATH}")
    return strip_v(match.group(1))


def bump_semver(version: str, part: str) -> str:
    """Increment ``major``, ``minor``, or ``patch`` component of ``X.Y.Z``."""
    parts = strip_v(version).split(".")
    if len(parts) != 3 or not all(map(str.isdigit, parts)):
        raise ValueError(f"Unsupported semantic version '{version}'; expected X.Y.Z")
    major, minor, patch = int(parts[0]), int(parts[1]), int(parts[2])
    if part == "major":
        return f"{major + 1}.0.0"
    if part == "minor":
        return f"{major}.{minor + 1}.0"
    if part == "patch":
        return f"{major}.{minor}.{patch + 1}"
    raise ValueError(f"Unknown bump part: {part}")


def apply_version_bump(part: str) -> str:
    """Bump ``CITATION.cff`` and ``.zenodo.json`` in place and return ``vX.Y.Z``."""
    new_ver = bump_semver(read_cff_version(), part)
    new_tag = normalize_v_tag(new_ver)
    today = date.today().isoformat()

    cff_text = CITATIONS_PATH.read_text(encoding="utf-8")
    cff_text = re.sub(
        r'^(version:\s*)["\']?[^"\'\r\n]+["\']?',
        lambda m: f'{m.group(1)}"{new_ver}"',
        cff_text,
        count=1,
        flags=re.MULTILINE,
    )
    cff_text = re.sub(
        r'^(date-released:\s*)["\']?[^"\'\r\n]+["\']?',
        lambda m: f'{m.group(1)}"{today}"',
        cff_text,
        count=1,
        flags=re.MULTILINE,
    )
    cff_text = re.sub(
        r'^(doi:\s*)["\']?[^"\'\r\n]+["\']?',
        lambda m: f'{m.group(1)}"{CONCEPT_DOI}"',
        cff_text,
        count=1,
        flags=re.MULTILINE,
    )
    CITATIONS_PATH.write_text(cff_text, encoding="utf-8")

    zen_data = json.loads(ZENODO_JSON_PATH.read_text(encoding="utf-8"))
    zen_data["version"] = new_tag
    ZENODO_JSON_PATH.write_text(json.dumps(zen_data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Bumped CITATION.cff -> {new_ver} (Concept DOI {CONCEPT_DOI}) and .zenodo.json -> {new_tag}")
    return new_tag


def _run_git(args: list[str], capture: bool = True) -> subprocess.CompletedProcess[str]:
    """Run git in ``ROOT_DIR`` and fail loudly on non-zero exit."""
    res = subprocess.run(
        ["git", "-C", str(ROOT_DIR), *args],
        capture_output=capture,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        err = (res.stderr or res.stdout or "").strip()
        print(f"Git error ({' '.join(args)}): {err}", file=sys.stderr)
        sys.exit(res.returncode or 1)
    return res


def _is_allowed_rel_path(rel_path: str) -> bool:
    """Return True if a committed Git path belongs in the Zenodo archive."""
    if not rel_path:
        return False
    fpath = Path(rel_path)
    parts = fpath.parts
    if any(map(lambda p: p in EXCLUDE_DIRS or p.startswith("private"), parts[:-1])):
        return False
    if fpath.name in EXCLUDE_NAMES:
        return False
    if fpath.suffix in EXCLUDE_EXTS:
        return False
    if "private" in parts:
        return False
    return True


def collect_committed_paths(git_ref: str = "HEAD") -> tuple[str, ...]:
    """Return sorted committed paths at ``git_ref`` excluding build caches."""
    res = _run_git(["ls-tree", "-r", "-z", "--name-only", git_ref])
    raw_paths = res.stdout.split("\0")
    return tuple(sorted(filter(_is_allowed_rel_path, raw_paths)))


def package_repository(version: str, git_ref: str = "HEAD") -> Path:
    """Create a clean distribution archive from committed ``git_ref`` via ``git archive``."""
    v_tag = normalize_v_tag(version)
    DIST_DIR.mkdir(parents=True, exist_ok=True)
    prefix = f"{REPO_SLUG}-{v_tag}"
    archive_path = DIST_DIR / f"{prefix}.zip"
    if archive_path.exists():
        archive_path.unlink()

    allowed = collect_committed_paths(git_ref)
    if not allowed:
        print(f"ERROR: No files matched under git ref '{git_ref}'.", file=sys.stderr)
        sys.exit(1)

    _run_git([
        "archive",
        "--format=zip",
        f"--prefix={prefix}/",
        f"--output={archive_path}",
        git_ref,
        "--",
        *allowed,
    ])
    size_mb = archive_path.stat().st_size / (1024 * 1024)
    print(f"Packaged {len(allowed)} committed files from {git_ref} into {archive_path} ({size_mb:.2f} MB)")
    return archive_path


def api_url(host: str, path: str, query: str = "") -> str:
    """Construct a Zenodo HTTPS API URL."""
    return urllib.parse.urlunsplit(("https", host, path, query, ""))


def resolve_token(sandbox: bool) -> str:
    """Read Zenodo Personal Access Token strictly from environment variables."""
    expected = "ZENODO_SANDBOX_TOKEN" if sandbox else "ZENODO_TOKEN"
    token = os.environ.get(expected)
    if not token:
        print(f"ERROR: Missing required environment variable {expected}.", file=sys.stderr)
        sys.exit(1)
    return token


def make_request(
    url: str,
    token: str,
    method: str = "GET",
    data: bytes | None = None,
    headers: dict[str, str] | None = None,
) -> dict | list:
    """Execute an authenticated HTTP request against Zenodo."""
    req_headers = dict(headers or {})
    req_headers["Authorization"] = f"Bearer {token}"
    req = urllib.request.Request(url, data=data, headers=req_headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=60) as resp:
            raw = resp.read()
            return json.loads(raw.decode("utf-8")) if raw else {}
    except urllib.error.HTTPError as err:
        body = err.read().decode("utf-8", errors="replace")
        print(f"Zenodo HTTP {err.code} on {method} {url}: {body}", file=sys.stderr)
        sys.exit(1)
    except urllib.error.URLError as err:
        print(f"Network error on {method} {url}: {err.reason}", file=sys.stderr)
        sys.exit(1)


def build_metadata_payload(version: str) -> dict:
    """Load ``.zenodo.json`` metadata and attach version + publication date."""
    if not ZENODO_JSON_PATH.exists():
        print(f"ERROR: Missing metadata file {ZENODO_JSON_PATH}", file=sys.stderr)
        sys.exit(1)
    raw_meta = json.loads(ZENODO_JSON_PATH.read_text(encoding="utf-8"))
    meta = dict(filter(lambda kv: kv[0] not in {"doi", "conceptdoi", "prereserve_doi"}, raw_meta.items()))
    meta["version"] = normalize_v_tag(version)
    meta["publication_date"] = date.today().isoformat()
    return {"metadata": meta}


def find_concept_depositions(host: str, token: str) -> list[dict]:
    """List depositions belonging to ``CONCEPT_RECID``."""
    items = make_request(api_url(host, "/api/deposit/depositions", "size=100"), token, method="GET")
    if not isinstance(items, list):
        return []
    return list(filter(lambda d: str(d.get("conceptrecid", "")) == CONCEPT_RECID, items))


def delete_draft_files(host: str, token: str, draft_id: int, draft_data: dict) -> None:
    """Remove inherited files from a Zenodo new-version draft before uploading the new zip."""
    files = draft_data.get("files", ())
    if not files:
        return

    def remove_one(fobj: dict) -> None:
        fid = fobj.get("id")
        target = fobj.get("links", {}).get("self") or api_url(host, f"/api/deposit/depositions/{draft_id}/files/{fid}")
        make_request(target, token, method="DELETE")

    tuple(map(remove_one, files))
    print(f"Removed {len(files)} inherited file(s) from draft {draft_id}.")


def run_deposition(args: argparse.Namespace) -> None:
    """Run idempotent Zenodo new-version upload and optional publication."""
    host = SANDBOX_HOST if args.sandbox else PROD_HOST
    env_label = "Sandbox" if args.sandbox else "Production"
    token = resolve_token(args.sandbox)
    v_tag = normalize_v_tag(args.version or read_cff_version())

    matching = find_concept_depositions(host, token)
    published = tuple(filter(lambda d: bool(d.get("submitted")), matching))
    drafts = tuple(filter(lambda d: not bool(d.get("submitted")), matching))
    latest_pub = max(published, key=lambda d: int(d["id"])) if published else None

    if latest_pub is not None:
        pub_ver = str(latest_pub.get("metadata", {}).get("version", ""))
        if strip_v(pub_ver) == strip_v(v_tag):
            print(
                f"ZENODO_ALREADY_AT_VERSION: {v_tag} "
                f"(concept_doi={CONCEPT_DOI}, version_doi={latest_pub.get('doi')}, record_id={latest_pub.get('id')})"
            )
            return

    if args.deposition_id:
        draft_data = make_request(api_url(host, f"/api/deposit/depositions/{args.deposition_id}"), token, method="GET")
    elif drafts:
        existing_draft = max(drafts, key=lambda d: int(d["id"]))
        draft_data = make_request(api_url(host, f"/api/deposit/depositions/{existing_draft['id']}"), token, method="GET")
    elif latest_pub is not None:
        nv_url = api_url(host, f"/api/deposit/depositions/{latest_pub['id']}/actions/newversion")
        nv_resp = make_request(nv_url, token, method="POST")
        latest_draft_url = nv_resp.get("links", {}).get("latest_draft")
        if not latest_draft_url:
            refreshed = find_concept_depositions(host, token)
            refreshed_drafts = tuple(filter(lambda d: not bool(d.get("submitted")), refreshed))
            if not refreshed_drafts:
                print("ERROR: Could not locate newly created draft after actions/newversion.", file=sys.stderr)
                sys.exit(1)
            draft_id_fb = max(refreshed_drafts, key=lambda d: int(d["id"]))["id"]
            latest_draft_url = api_url(host, f"/api/deposit/depositions/{draft_id_fb}")
        draft_data = make_request(latest_draft_url, token, method="GET")
    elif args.initial_create or args.sandbox:
        draft_data = make_request(
            api_url(host, "/api/deposit/depositions"),
            token,
            method="POST",
            data=b"{}",
            headers={"Content-Type": "application/json"},
        )
    else:
        print(
            f"ERROR: No existing deposition found on {env_label} for Concept RecID {CONCEPT_RECID}. "
            "Refusing to create a stray Concept DOI without --initial-create.",
            file=sys.stderr,
        )
        sys.exit(1)

    draft_id = int(draft_data["id"])
    reserved_doi = draft_data.get("metadata", {}).get("prereserve_doi", {}).get("doi", "N/A")
    html_url = draft_data.get("links", {}).get("html", "")
    print(f"[{env_label}] Draft ID: {draft_id} | Reserved DOI: {reserved_doi}")
    if html_url:
        print(f"[{env_label}] Draft URL: {html_url}")

    delete_draft_files(host, token, draft_id, draft_data)
    draft_data = make_request(api_url(host, f"/api/deposit/depositions/{draft_id}"), token, method="GET")
    bucket_url = draft_data["links"]["bucket"]

    archive_path = package_repository(v_tag, git_ref=args.git_ref)
    make_request(
        f"{bucket_url}/{archive_path.name}",
        token,
        method="PUT",
        data=archive_path.read_bytes(),
        headers={"Content-Type": "application/octet-stream"},
    )
    print(f"[{env_label}] Uploaded {archive_path.name} to bucket.")

    meta_bytes = json.dumps(build_metadata_payload(v_tag)).encode("utf-8")
    make_request(
        api_url(host, f"/api/deposit/depositions/{draft_id}"),
        token,
        method="PUT",
        data=meta_bytes,
        headers={"Content-Type": "application/json"},
    )
    print(f"[{env_label}] Updated metadata for {v_tag}.")

    if args.publish:
        pub_data = make_request(
            api_url(host, f"/api/deposit/depositions/{draft_id}/actions/publish"),
            token,
            method="POST",
        )
        print(
            f"ZENODO_PUBLISHED: concept_doi={pub_data.get('conceptdoi', CONCEPT_DOI)} "
            f"version_doi={pub_data.get('doi', reserved_doi)} version={v_tag} record_id={pub_data.get('id', draft_id)}"
        )
    else:
        print(f"[{env_label}] Draft saved (unpublished). Re-run with --deposition-id {draft_id} --publish to mint DOI.")


def run_sync_push(args: argparse.Namespace) -> None:
    """Create/verify annotated git tag on HEAD, push branch + tag, and publish to Zenodo."""
    v_tag = normalize_v_tag(args.version or read_cff_version())
    head_sha = _run_git(["rev-parse", "HEAD"]).stdout.strip()
    tag_check = subprocess.run(
        ["git", "-C", str(ROOT_DIR), "rev-parse", "-q", "--verify", f"refs/tags/{v_tag}^{{commit}}"],
        capture_output=True,
        text=True,
        check=False,
    )
    if tag_check.returncode == 0:
        tag_sha = tag_check.stdout.strip()
        if tag_sha != head_sha:
            print(
                f"ERROR: Existing tag {v_tag} points to {tag_sha[:7]}, not HEAD {head_sha[:7]}. Bump version first.",
                file=sys.stderr,
            )
            sys.exit(1)
    else:
        _run_git(["tag", "-a", v_tag, "-m", f"Release {v_tag}"])
        print(f"Created annotated git tag {v_tag} on {head_sha[:7]}.")

    _run_git(["push", args.remote, args.branch, v_tag], capture=False)
    sync_args = argparse.Namespace(
        version=v_tag,
        git_ref=v_tag,
        deposition_id=args.deposition_id,
        sandbox=args.sandbox,
        publish=True,
        initial_create=args.initial_create,
    )
    run_deposition(sync_args)


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=f"Package, sync, and deposit {REPO_SLUG} on Zenodo.")
    parser.add_argument("--version", default=None, help="Target version label (defaults to CITATION.cff version).")
    parser.add_argument("--git-ref", default="HEAD", help="Committed Git ref to archive (default: HEAD).")
    parser.add_argument("--bump", choices=("patch", "minor", "major"), default=None, help="Bump CITATION.cff/.zenodo.json and exit.")
    parser.add_argument("--package", action="store_true", help="Build clean zip under dist/ from --git-ref only.")
    parser.add_argument("--new-version", action="store_true", help="Create/reuse new-version draft under Concept DOI.")
    parser.add_argument("--deposition-id", type=int, default=None, help="Explicit draft deposition ID to update.")
    parser.add_argument("--sandbox", action="store_true", help="Use sandbox.zenodo.org instead of production.")
    parser.add_argument("--publish", action="store_true", help="Publish deposition and mint permanent Version DOI.")
    parser.add_argument("--initial-create", action="store_true", help="Allow initial Concept DOI creation if absent.")
    parser.add_argument("--sync-push", action="store_true", help="Tag HEAD, push branch + tag to remote, and publish to Zenodo.")
    parser.add_argument("--remote", default="origin", help="Git remote for --sync-push (default: origin).")
    parser.add_argument("--branch", default="main", help="Git branch for --sync-push (default: main).")
    return parser.parse_args(argv)


def main() -> None:
    args = parse_args()
    if args.bump:
        apply_version_bump(args.bump)
        return
    if args.package:
        v_tag = normalize_v_tag(args.version or read_cff_version())
        package_repository(v_tag, git_ref=args.git_ref)
        return
    if args.sync_push:
        run_sync_push(args)
        return
    if args.new_version or args.publish or args.deposition_id:
        run_deposition(args)
        return
    run_deposition(args)


if __name__ == "__main__":
    main()

# APAF Bioinformatics | scripts/zenodo_deposit.py | Approved | 2026-12-04

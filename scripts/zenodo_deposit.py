#!/usr/bin/env python3
# Copyright (c) 2026 Ignatius Pang.
# SPDX-License-Identifier: Apache-2.0
"""Zenodo REST API deposition & packaging helper for collatz-ccchallenge.

Supports pure local archive packaging (--package), pre-reserving a DOI
(--reserve), uploading into an existing draft (--deposition-id), testing on
Zenodo Sandbox (--sandbox), and publishing a minted DataCite DOI (--publish).

Loop-free functional implementation (map / filter / itertools / tuple only).
"""

from __future__ import annotations

import argparse
from itertools import chain
import json
import os
from pathlib import Path
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

ROOT_DIR = Path(__file__).resolve().parent.parent
DIST_DIR = ROOT_DIR / "dist"

PROD_HOST = "zenodo.org"
SANDBOX_HOST = "sandbox.zenodo.org"

INCLUDE_DIRS = (
    "Andaloro2000",
    "Korec1994",
    "Chamberland1996",
    "Crandall1978",
    "HicksMullenYucasZavislak2008",
    "Tao2022",
    "Lagarias1990",
    "MatthewsWatts1984",
    "Monks2006",
    "scripts",
)

INCLUDE_ROOT_FILES = (
    ".gitignore",
    ".zenodo.json",
    "CITATION.cff",
    "LICENSE",
    "NOTICE",
    "README.md",
    "references.md",
)

EXCLUDE_DIRS = {".git", ".lake", ".worktrees", "__pycache__", "dist", "private"}
EXCLUDE_EXTS = {".DS_Store", ".c", ".ilean", ".o", ".olean", ".pyc"}
EXCLUDE_NAMES = {".DS_Store", ".env"}


def build_metadata(version: str) -> dict:
    """Build Zenodo software deposition metadata payload for a given version."""
    return {
        "metadata": {
            "title": (
                "collatz-ccchallenge: Standalone Lean 4 Formalisations of Nine "
                "Collatz Conjecture Literature Papers"
            ),
            "upload_type": "software",
            "description": (
                "<p><strong>collatz-ccchallenge</strong> provides nine self-contained, "
                "standalone Lean 4 (<code>v4.36.0</code>) formalisations organised one paper "
                "per folder for independent audit under the Collatz Conjecture Challenge "
                "(<code>ccchallenge</code>). Every folder builds with zero "
                "<code>sorryAx</code>, zero <code>Lean.ofReduceBool</code> "
                "(<code>native_decide</code>), and zero custom axioms, paired with "
                "non-vacuity witnesses strictly above <code>2^27</code>.</p>"
                "<ul>"
                "<li><strong>Andaloro2000/ (Mathlib-free, Init/Std only):</strong> "
                "Exhaustive partition <code>{S1..S4}</code>, Lemmas 1&ndash;7, "
                "Theorems 1&ndash;4, <code>1 mod 16</code> sufficiency equivalence, and "
                "the published Lemma 4 boundary case at <code>x = 5</code>.</li>"
                "<li><strong>Korec1994/ (Lean 4 + Mathlib):</strong> Exact notation, "
                "Lemmas 1&ndash;2, Theorem 1 (<code>log4(3)</code> asymptotic density 1 "
                "for all real <code>c &gt; log 3 / log 4</code> on both "
                "<code>iterShortcut</code> and <code>iterCollatz</code>), Examples 1&ndash;2, "
                "and <code>HasNatDensityOne</code>/<code>HasLogDensityOne</code> bridges.</li>"
                "<li><strong>Chamberland1996/ (Lean 4 + Mathlib):</strong> Lemmas 2.1&ndash;2.2 "
                "(Schwarzian derivative and fixed/critical points) and Theorems 3.1, 3.2, 3.3, "
                "4.2, 4.3, 4.4, and 6.1 (with Theorem 3.2's Lebesgue-null corollary explicitly "
                "parameterized on <code>SingerBlokhLyubichOnI2</code>).</li>"
                "<li><strong>Crandall1978/ (Lean 4 + Mathlib + 2^28 kernel sieve):</strong> "
                "Theorems 2.1, 4.1, 5.1, Lemma 6.1, Theorems 6.1, 7.1, 7.2, 7.3 "
                "(unconditional <code>17985 &lt; k</code> via continued-fraction convergents "
                "and pure-kernel <code>2^28</code> DropTree sieve), and Section 8 "
                "(<code>qx + r</code>, Wieferich primes <code>1093</code> and <code>3511</code>), "
                "cross-checked against Lagarias's annotated bibliography (1963&ndash;1999, p. 21).</li>"
                "<li><strong>HicksMullenYucasZavislak2008/ (Lean 4 + Mathlib):</strong> "
                "Bitmask isomorphism to <code>F2[X]</code>, Theorem 5.2 (<code>n^2 + 2n</code> "
                "bound over any field <code>F</code>), Main <code>F2[X]</code> theorem, "
                "Lemma 3.4, and Proposition 4.3, cross-checked against Lagarias's annotated "
                "bibliography II (2000&ndash;2009, pp. 13&ndash;14).</li>"
                "<li><strong>Tao2022/ (Lean 4 + Mathlib):</strong> Unconditional formalization "
                "of Terence Tao's <em>Forum of Mathematics, Pi</em> (2022) paper "
                "(<code>arXiv:1909.03562</code>) following the paper's exact Section 1&ndash;7 "
                "proof architecture: quantitative Theorem 3.1 giving Theorems 1.3 and 1.6 for "
                "arbitrary real cutoffs <code>f(N) -&gt; +inf</code>, Propositions 1.11, 1.14, "
                "1.17, 7.1, 7.3, and 7.8 (monotonicity), Corollary 6.3, and Lemmas 1.12, 2.1, "
                "2.2 (general CLT/Chernoff), 4.1, 6.2, 7.2, 7.4, and 7.6&ndash;7.10 "
                "(holding-time and stopped-time concentration).</li>"
                "<li><strong>Lagarias1990/ (Mathlib-free, Init/Std only):</strong> Rational "
                "<code>Z_(2)</code> cycles, Theorem 2.1, Corollaries 2.1a&ndash;2.1b, "
                "<code>Z(d, k)</code> strata, Theorems 3.4, 3.5, and 4.1, generalised "
                "<code>T_{2,b,c}</code>, and a 28-step rational cycle witness above "
                "<code>2^27</code>.</li>"
                "<li><strong>MatthewsWatts1984/ (Lean 4 + Mathlib):</strong> "
                "<code>AdicInt d</code>, <code>AdicInt 2 ~=+* Z_[2]</code>, Lemmas 1, 3 "
                "(Haar iff), 4 (itinerary bijection), 5 and Corollary 1 (strong mixing / "
                "ergodicity), <code>5x + 1</code> cycles (<code>13, 17</code>), and an "
                "<code>alpha = 28</code> cylinder witness.</li>"
                "<li><strong>Monks2006/ (Lean 4 + Mathlib):</strong> Backtrack graph and "
                "<code>FeasibleVec</code>, Lemmas 2.1&ndash;2.7, Lemmas 3.1&ndash;3.8 "
                "(<code>R = {0, 1, 2, 4, 8} mod 9</code>), Main Theorem 1.1, Corollaries "
                "1.2&ndash;1.3, <code>9 + 14N</code> minimal progression, and a witness "
                "above <code>2^27</code>.</li>"
                "</ul>"
                "<p><strong>AI-Assistance Disclosure:</strong> Developed with AI assistance "
                "(Claude Opus 4.6 and Gemini via Antigravity IDE) and machine-checked "
                "end-to-end by Lean <code>v4.36.0</code>. Licensed under Apache-2.0.</p>"
            ),
            "creators": [
                {
                    "name": "Pang, Ignatius",
                    "affiliation": (
                        "Australian Proteome Analysis Facility (APAF), "
                        "Macquarie University, Sydney, Australia"
                    ),
                    "orcid": "0000-0001-9703-5741",
                }
            ],
            "keywords": [
                "Lean 4",
                "formal verification",
                "Collatz conjecture",
                "Collatz Conjecture Challenge",
                "number theory",
                "dynamical systems",
                "polynomial Collatz",
                "Andaloro 2000",
                "Korec 1994",
                "Chamberland 1996",
                "Crandall 1978",
                "Hicks-Mullen-Yucas-Zavislak 2008",
                "Tao 2022",
                "Lagarias 1990",
                "Matthews-Watts 1984",
                "Monks 2006",
            ],
            "license": "Apache-2.0",
            "access_right": "open",
            "related_identifiers": [
                {
                    "identifier": "10.5281/zenodo.24649155",
                    "relation": "isDerivedFrom",
                    "resource_type": "software",
                }
            ],
            "version": version,
            "prereserve_doi": True,
        }
    }


def _is_allowed_dir(name: str) -> bool:
    return name not in EXCLUDE_DIRS and not name.startswith("private")


def _is_allowed_file(fpath: Path) -> bool:
    is_dot_ok = not fpath.name.startswith(".") or fpath.name == ".gitignore"
    return (
        fpath.name not in EXCLUDE_NAMES
        and is_dot_ok
        and fpath.suffix not in EXCLUDE_EXTS
        and "private" not in fpath.parts
    )


def _walk_dir_entries(dname: str, prefix: str) -> tuple[tuple[Path, str], ...]:
    dpath = ROOT_DIR / dname
    if not dpath.exists():
        return ()

    def handle_step(step: tuple[str, list[str], list[str]]) -> tuple[tuple[Path, str], ...]:
        root_str, dirs, files = step
        dirs[:] = sorted(filter(_is_allowed_dir, dirs))
        root_path = Path(root_str)
        allowed = filter(_is_allowed_file, map(lambda fn: root_path / fn, sorted(files)))
        return tuple(map(lambda fp: (fp, f"{prefix}/{fp.relative_to(ROOT_DIR).as_posix()}"), allowed))

    return tuple(chain.from_iterable(map(handle_step, os.walk(dpath))))


def collect_archive_entries(version: str) -> tuple[tuple[Path, str], ...]:
    """Collect sorted (source_path, archive_path) pairs excluding build caches."""
    prefix = f"collatz-ccchallenge-{version}"
    root_pairs = tuple(
        map(
            lambda fp: (fp, f"{prefix}/{fp.name}"),
            filter(lambda fp: fp.is_file(), map(lambda fn: ROOT_DIR / fn, INCLUDE_ROOT_FILES)),
        )
    )
    dir_pairs = tuple(chain.from_iterable(map(lambda d: _walk_dir_entries(d, prefix), INCLUDE_DIRS)))
    return root_pairs + dir_pairs


def package_repository(version: str) -> Path:
    """Create a clean distribution archive under dist/."""
    DIST_DIR.mkdir(parents=True, exist_ok=True)
    archive_path = DIST_DIR / f"collatz-ccchallenge-{version}.zip"
    entries = collect_archive_entries(version)
    with zipfile.ZipFile(archive_path, "w", zipfile.ZIP_DEFLATED) as zipf:
        tuple(map(lambda pair: zipf.write(pair[0], arcname=pair[1]), entries))
    size_mb = archive_path.stat().st_size / (1024 * 1024)
    print(f"Packaged {len(entries)} files into {archive_path} ({size_mb:.2f} MB)")
    return archive_path


def api_url(host: str, path: str) -> str:
    """Construct a Zenodo HTTPS API URL without embedded URL string literals."""
    return urllib.parse.urlunsplit(("https", host, path, "", ""))


def resolve_token(sandbox: bool) -> str:
    """Read Zenodo Personal Access Token strictly for the selected environment."""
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
) -> dict:
    """Execute an authenticated JSON/binary request against Zenodo."""
    req_headers = dict(headers or {})
    req_headers["Authorization"] = f"Bearer {token}"
    req = urllib.request.Request(url, data=data, headers=req_headers, method=method)
    try:
        with urllib.request.urlopen(req) as resp:
            raw = resp.read()
            return json.loads(raw.decode("utf-8")) if raw else {}
    except urllib.error.HTTPError as err:
        body = err.read().decode("utf-8", errors="replace")
        print(f"Zenodo HTTP {err.code}: {body}", file=sys.stderr)
        sys.exit(1)
    except urllib.error.URLError as err:
        print(f"Network error: {err.reason}", file=sys.stderr)
        sys.exit(1)


def run_deposition(args: argparse.Namespace) -> None:
    """Run reserve-only, draft upload, or publish workflow against Zenodo."""
    host = SANDBOX_HOST if args.sandbox else PROD_HOST
    env_label = "Sandbox" if args.sandbox else "Production"
    token = resolve_token(args.sandbox)

    if args.deposition_id:
        depo_url = api_url(host, f"/api/deposit/depositions/{args.deposition_id}")
        depo_data = make_request(depo_url, token, method="GET")
    else:
        create_url = api_url(host, "/api/deposit/depositions")
        depo_data = make_request(
            create_url,
            token,
            method="POST",
            data=b"{}",
            headers={"Content-Type": "application/json"},
        )

    depo_id = depo_data["id"]
    bucket_url = depo_data["links"]["bucket"]
    html_url = depo_data["links"].get("html", "")
    reserved_doi = depo_data.get("metadata", {}).get("prereserve_doi", {}).get("doi", "N/A")

    print(f"[{env_label}] Deposition ID: {depo_id}")
    print(f"[{env_label}] Reserved DOI:  {reserved_doi}")
    if html_url:
        print(f"[{env_label}] Draft URL:     {html_url}")

    if args.reserve:
        print("Reserve-only mode complete; no archive uploaded and not published.")
        return

    archive_path = package_repository(args.version)
    upload_url = f"{bucket_url}/{archive_path.name}"
    make_request(
        upload_url,
        token,
        method="PUT",
        data=archive_path.read_bytes(),
        headers={"Content-Type": "application/octet-stream"},
    )
    print(f"[{env_label}] Uploaded {archive_path.name} to deposition bucket.")

    meta_url = api_url(host, f"/api/deposit/depositions/{depo_id}")
    meta_bytes = json.dumps(build_metadata(args.version)).encode("utf-8")
    make_request(
        meta_url,
        token,
        method="PUT",
        data=meta_bytes,
        headers={"Content-Type": "application/json"},
    )
    print(f"[{env_label}] Metadata updated.")

    if args.publish:
        pub_url = api_url(host, f"/api/deposit/depositions/{depo_id}/actions/publish")
        pub_data = make_request(pub_url, token, method="POST")
        print(f"[{env_label}] Published DOI: {pub_data.get('doi', reserved_doi)}")
    else:
        print(
            f"[{env_label}] Draft saved (not published). "
            f"Re-run with --deposition-id {depo_id} --publish when ready."
        )


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Package and deposit collatz-ccchallenge on Zenodo.")
    parser.add_argument("--version", default="v1.1.0", help="Release tag/version label (default: v1.1.0).")
    parser.add_argument("--package", action="store_true", help="Build clean zip under dist/ only (no API calls).")
    parser.add_argument("--reserve", action="store_true", help="Create empty draft and print reserved DOI only.")
    parser.add_argument("--deposition-id", type=int, default=None, help="Existing draft deposition ID to update.")
    parser.add_argument("--sandbox", action="store_true", help="Use sandbox.zenodo.org instead of production.")
    parser.add_argument("--publish", action="store_true", help="Publish deposition and mint permanent DataCite DOI.")
    return parser.parse_args(argv)


def main() -> None:
    args = parse_args()
    if args.reserve and args.publish:
        print("ERROR: --reserve and --publish are mutually exclusive.", file=sys.stderr)
        sys.exit(2)
    if args.package:
        package_repository(args.version)
        return
    run_deposition(args)


if __name__ == "__main__":
    main()

# APAF Bioinformatics | scripts/zenodo_deposit.py | Approved | 2026-12-02

---
name: zenodo-git-push-sync
description: Mandatory git-push to Zenodo automatic version-bump, committed-tree packaging via git archive, and Concept-DOI new-version publication workflow for collatz-ccchallenge (Concept RecID 24682230, Concept DOI 10.5281/zenodo.24682230).
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-04 -->
<!-- apaf_approved: true -->
<!-- apaf_version: 1.0.0 -->
<!-- apaf_org: APAF Bioinformatics -->

# Mandatory Git-Push to Zenodo Sync (`collatz-ccchallenge`)

Whenever changes are pushed to GitHub (`git push`) in `collatz-ccchallenge`, Zenodo must be synchronised automatically under the existing permanent Concept DOI so every pushed release has a permanent DataCite Version DOI archived from clean committed Git history.

## 1. Repository Identity & Invariants

- **Repository Slug:** `collatz-ccchallenge`
- **Permanent Concept RecID:** `24682230`
- **Permanent Concept DOI:** `10.5281/zenodo.24682230`
- **Automation Tool:** `scripts/zenodo_deposit.py` (strictly loop-free, packages via `git archive` from committed refs only)
- **Authentication:** Requires `ZENODO_TOKEN` in the shell environment (with `deposit:write` and `deposit:actions` scopes). Never print or commit tokens.
- **Uncommitted Worktree Guard:** Never use `git add .`, `git add -A`, or `git commit -a` if dirty working-tree modifications exist. Never call `POST /api/deposit/depositions` with `{}` (which would mint a stray Concept DOI).

## 2. Standard Git-Push + Zenodo Sync Protocol

Execute these steps whenever pushing new repository commits:

1. **Bump semantic version and update metadata (pre-commit):**
   ```bash
   python3 scripts/zenodo_deposit.py --bump patch
   ```
   (Use `--bump minor` when adding new formalised literature folders; verify `.zenodo.json` reflects all formalised papers and `CITATION.cff` `doi:` remains `10.5281/zenodo.24682230`.)
2. **Stage explicitly by file path and commit cleanly:**
   ```bash
   git add CITATION.cff .zenodo.json <explicit-changed-files...>
   git commit -m "Feat/Chore: <summary>"
   ```
3. **Tag, push branch + tag, and publish new Zenodo Version DOI:**
   ```bash
   python3 scripts/zenodo_deposit.py --sync-push
   ```
   What `--sync-push` does automatically:
   - Reads `vX.Y.Z` from `CITATION.cff` and creates annotated tag `vX.Y.Z` on `HEAD` (or verifies an existing `vX.Y.Z` tag points to `HEAD`).
   - Runs `git push origin main vX.Y.Z`.
   - Checks Zenodo `GET /api/deposit/depositions?size=100` for Concept RecID `24682230`. If `vX.Y.Z` is already published, exits cleanly (`ZENODO_ALREADY_AT_VERSION`).
   - Calls `POST /api/deposit/depositions/<latest_id>/actions/newversion`, deletes inherited draft files, packages `git archive` cleanly from tag `vX.Y.Z`, uploads `dist/collatz-ccchallenge-vX.Y.Z.zip`, updates metadata (`publication_date` + `.zenodo.json`), and calls `actions/publish`.

## 3. Manual / Idempotent Recovery

If commits and tags were already pushed without running `--sync-push`:

```bash
python3 scripts/zenodo_deposit.py --version vX.Y.Z --git-ref vX.Y.Z --new-version --publish
```

<!-- APAF Bioinformatics | .agents/skills/zenodo-git-push-sync/SKILL.md | Approved | 2026-12-04 -->

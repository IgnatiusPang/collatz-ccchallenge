# Workspace Rules (`collatz-ccchallenge`)

1. **Zero Custom/Unsafe Axioms:** Every standalone folder (`Andaloro2000/`, `Korec1994/`, `Chamberland1996/`, `Crandall1978/`, `HicksMullenYucasZavislak2008/`, `Tao2022/`, `Lagarias1990/`, `MatthewsWatts1984/`, `Monks2006/`) must compile with zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), and zero custom axioms under Lean `v4.36.0`.
2. **Mandatory Git Push & Zenodo Sync Gate (`zenodo-git-push-sync`):** Every `git push` to `origin` MUST follow [`.agents/skills/zenodo-git-push-sync/SKILL.md`](.agents/skills/zenodo-git-push-sync/SKILL.md) using `scripts/zenodo_deposit.py --bump patch` (or `minor` when adding papers) and `scripts/zenodo_deposit.py --sync-push` under permanent Concept DOI `10.5281/zenodo.24682230` (Concept RecID `24682230`).
3. **Dirty Worktree Safety:** Always stage explicit file paths (`git add <file1> <file2> ...`), never `git add .` or `-A`; `scripts/zenodo_deposit.py` archives strictly from committed Git history via `git archive`.
4. Use British spelling in prose and documentation, and never use em dashes (`U+2014`).

<!-- APAF Bioinformatics | GEMINI.md | Approved | 2026-12-04 -->

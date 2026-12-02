# Standalone Lean 4 Formalisations for the Collatz Conjecture Challenge

This repository contains **nine standalone Lean 4 (`v4.36.0`) formalisations** of peer-reviewed Collatz (`3x + 1`) literature, organised **one paper per folder** for direct submission and independent audit on the Collatz Conjecture Challenge (`ccchallenge`).

Every folder is a self-contained Lake package (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `#print axioms` checks, and a 1-to-1 paper-to-Lean `README.md`) with **zero `sorry` / `sorryAx`**, **zero `native_decide` (`Lean.ofReduceBool`)**, **zero custom axioms**, and concrete non-vacuity witnesses strictly above `2^27`.

## Paper Index

| Folder (`ccchallenge` Key) | Reference (`references.md`) | Mathlib | Formalised Results | Audit & Scope Summary |
| :--- | :--- | :--- | :--- | :--- |
| [`Andaloro2000/`](Andaloro2000/README.md) | `andaloro2000` | No (`Init`/`Std` only) | Partition `{S₁..S₄}`, Lemmas 1–7, Theorems 1–4, `1 mod 16` equivalence | Full primary PDF audited; published Lemma 4 boundary case `x = 5` formalised alongside corrected theorem |
| [`Korec1994/`](Korec1994/README.md) | `korec1994` | Yes | Notation, Lemmas 1–2, Theorem 1 (`log₄ 3` density `1`), Examples 1–2, `HasNatDensityOne` / `HasLogDensityOne` bridge | Full primary PDF audited; complete unconditional proof for all real `c > log 3 / log 4` |
| [`Chamberland1996/`](Chamberland1996/README.md) | `chamberland1996-dcdis` | Yes | Lemmas 2.1–2.2, Theorems 3.1, 3.2, 3.3, 4.2, 4.3, 4.4, 6.1 | Full primary PDF audited; Lebesgue-null part of Theorem 3.2 explicitly parameterised on `SingerBlokhLyubichOnI2` |
| [`Crandall1978/`](Crandall1978/README.md) | `crandall1978` | Yes + Mathlib-free `2^28` sieve | Theorems 2.1, 4.1, 5.1, Lemma 6.1, Theorems 6.1, 7.1, 7.2, 7.3 (`k > 17985`), Section 8 (`qx + r`, `1093`, `3511`) | Unconditional `2^28` kernel sieve floor bundled; numbered theorems cross-checked against `lagarias1963-1999` (p. 21) |
| [`HicksMullenYucasZavislak2008/`](HicksMullenYucasZavislak2008/README.md) | `hmyz2008` | Yes | Bitmask equivalence, Theorem 5.2 (any field `F`), Main `𝔽₂[X]` theorem, Lemma 3.4, Proposition 4.3 | Complete over all nonzero `𝔽₂[X]` and monic `F[X]`; cross-checked against `lagarias2000-2009` (pp. 13–14) |
| [`Tao2022/`](Tao2022/README.md) | `tao2022` | Yes | Theorems 1.3 (`f : ℕ → ℝ`), 1.6, 3.1, Propositions 1.11, 1.14, 1.17, 7.1, 7.3, 7.8, Corollary 6.3, Lemmas 1.12, 2.1, 2.2, 4.1, 6.2, 7.2, 7.4, 7.6–7.10 | Full primary-paper method across Sections 1–7 (`Theorem 3.1`, `Hold`/`Stop`, Prop 7.8 monotonicity, Lemma 6.2/Cor 6.3, and `K_coarse` coupling) |
| [`Lagarias1990/`](Lagarias1990/README.md) | `lagarias1990` | No (`Init`/`Std` only) | `ℚ[(2)]` rational cycles, Theorem 2.1, Corollaries 2.1a–2.1b, `Z(d, k)` strata, Theorems 3.4, 3.5, 4.1, generalised `T_{2,b,c}`, `28`-step `> 2^27` witness | Full primary PDF audited; complete pure-`Init` formalisation plus `> 2^27` reduced cycle point |
| [`MatthewsWatts1984/`](MatthewsWatts1984/README.md) | `matthews1984`, `wirsching1998` | Yes | `AdicInt d`, `AdicInt 2 ≃+* ℤ_[2]`, Lemmas 1, 3 (`Haar iff`), 4 (itinerary bijection), 5 & Cor 1 (strong mixing / ergodicity), `5x + 1` cycles (`13, 17`), `α = 28` witness | Full primary PDFs audited; general modulus `d ≥ 2` plus mixing-vs-cycle separation |
| [`Monks2006/`](Monks2006/README.md) | `monks2006` | Yes | Backtrack graph & `FeasibleVec`, Lemmas 2.1–2.7, Lemmas 3.1–3.8 (`R = {0, 1, 2, 4, 8}` mod `9`), Main Theorem 1.1, Corollaries 1.2–1.3, `9 + 14·ℕ` & `> 2^27` witness | Full primary PDF audited; complete unconditional sufficiency proof for every `A + B·ℕ` (`B ≥ 1`) |

## Reproducing & Auditing Any Folder

Each subfolder can be built and verified independently:

```bash
cd <PaperFolder>
lake exe cache get   # only needed for folders that require Mathlib (skip for Andaloro2000 and Lagarias1990)
lake build
```

Building the root target `<PaperFolder>` automatically runs compile-time `#print axioms` checks on all headline theorems and witnesses, confirming `[propext, Classical.choice, Quot.sound]` (or subsets) only.

## AI-Assistance Disclosure (`ccchallenge`)

All nine formalisations in this repository were developed with AI assistance (**Claude Opus 4.6** and **Gemini**, via Antigravity IDE) and machine-checked end-to-end by the Lean `v4.36.0` kernel.

## Citation

If you use these formalisations, please cite [`CITATION.cff`](CITATION.cff) (`v1.1.0`, reserved Zenodo DOI `10.5281/zenodo.24682231`, key `collatz-ccchallenge` in [`references.md`](references.md)).

## Licence & Attribution

Licensed under the **Apache License, Version 2.0** ([LICENSE](LICENSE)) (`SPDX-License-Identifier: Apache-2.0`), matching Mathlib 4 and permissive open-source conventions across `ccchallenge`. See [`NOTICE`](NOTICE) (Apache-2.0 Section 4(d) attribution) and [`CITATION.cff`](CITATION.cff) (both also replicated inside every standalone paper folder).

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-02 -->

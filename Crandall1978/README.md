# Crandall (1978) — Lean 4 Formalization

Standalone Lean 4 (`v4.36.0` + Mathlib) formalization of:

- **Paper:** R. E. Crandall, *"On the '3x + 1' Problem"*, *Mathematics of Computation* **32**(144) (1978), 1281–1292 (key `crandall1978` in [`../references.md`](../references.md)).

## Paper-to-Lean Theorem Mapping

| Paper Statement | Lean Theorem (`CollatzAnalytic` / `CollatzLean`) | Scope & Notes |
| :--- | :--- | :--- |
| **Theorem 2.1** (closed-form Syracuse iterate) | `CollatzAnalytic.crandall_theorem_2_1` | `2^(sumSyracuseVal k m) * iterSyracuse k m = 3^k * m + ∑ 3^(k-1-i) * 2^(sumSyracuseVal i m)` |
| **Theorem 4.1** (inverse tree branching level) | `CollatzAnalytic.crandall_theorem_4_1`, `cramLevel_power_law_list` | Distinct tree level `cramLevel k` of size `2^k` bounded by `64^k`, reaching `1` |
| **Theorem 5.1** (`X^(1/6)` density power law) | `CollatzAnalytic.crandall_theorem_5_1`, `power_law_reaches_one_count` | `X ≤ 64 * (countReachingOne X)^6` and `(1/2) * X^(1/6) ≤ countReachingOne X` |
| **Lemma 6.1** (exact cycle product formula) | `CollatzAnalytic.crandall_lemma_6_1` | `2^S * ∏ m_i = ∏ (3 m_i + 1)` and `(2 : ℝ)^S = ∏ (3 + 1 / m_i)` |
| **Theorem 6.1** (Steiner `1`-circuit exclusion) | `CollatzAnalytic.crandall_theorem_6_1` | No nontrivial `1`-circuit for `a = 1`, `b = 1`, or `m ≤ 4398046511104` |
| **Theorem 7.1** (ratio squeeze) | `CollatzAnalytic.crandall_theorem_7_1` | `3^k < 2^S` and `(1 - ∑ 1/(3 m_i)) * 2^S ≤ 3^k` |
| **Theorem 7.2** (computational floor & period bounds) | `CollatzAnalytic.crandall_theorem_7_2`, `sieveFloor_two_pow_28` | Every nontrivial odd Syracuse cycle stays strictly above `2^28`, with `15601 ≤ k`, `24727 ≤ S`, `40328 ≤ k + S` |
| **Theorem 7.3** (`k > 17985`) | `CollatzAnalytic.crandall_theorem_7_3` | Unconditional `17985 < k` via continued-fraction convergents `24727/15601`, `50508/31867`, and kernel-verified `sieveFloor_two_pow_28` |
| **Section 8** (`qx + r` non-convergence & Wieferich criteria) | `crandall_section_8_qx_plus_r`, `crandall_qx_plus_r_odd_multiple_trapped`, `crandall_five_x_plus_one_cycles`, `crandall_181_x_plus_one_cycles`, `crandall_wieferich_height_two_empty`, `crandall_1093_diverges_from_one`, `crandall_3511_diverges_from_one` | `r ≥ 3` divisibility trapping, explicit `5x+1` / `181x+1` cycles, and `1093` / `3511` Wieferich criterion |
| Non-vacuity witnesses (`> 2^27`) | `crandall_above_sieve_witness`, `crandall_qx_plus_r_above_sieve_witness` | Concrete witnesses strictly above `2^27` |

## Audit Notes & Disclosures

- **Unconditional `2^28` Sieve Floor:** Bundled via the Mathlib-free streaming `DropTree` shards (`StreamSieve268MA`–`StreamSieve268MF` + `SieveFloor28.lean`, pure kernel `rfl`/`decide`), making `crandall_theorem_7_2` and `crandall_theorem_7_3` (`17985 < k`) completely unconditional.
- **Source Verification Note:** Primary publisher PDF (`crandall1978`) returned HTTP 403; exact numbered statements were cross-checked from Lagarias's annotated bibliography (`lagarias1963-1999`, p. 21, Entry #47 in [`../references.md`](../references.md)). Auditing against the publisher PDF is recommended prior to flipping status to `Ready to be audited`.
- **Zero Custom Axioms / Zero `sorry`:** Confirmed via `#print axioms` in `Crandall1978.lean` (`[propext, Classical.choice, Quot.sound]`; zero `sorryAx`, zero `Lean.ofReduceBool`).
- **AI Assistance Disclosure:** AI-assisted formalisation using Claude Opus 4.6 and Gemini (via Antigravity IDE), verified end-to-end by Lean `v4.36.0` kernel checking.

## Build & Verify

```bash
cd Crandall1978
lake exe cache get
lake build
```

> **Note:** Building the bundled unconditional `2^28` pure-kernel `rfl` `DropTree` shards (`StreamSieve16M`–`StreamSieve268MF`) from a cold `.lake/build` cache takes ~90–120 minutes and ~9 GB peak RAM.

## License

Apache-2.0 ([LICENSE](LICENSE)); see [`NOTICE`](NOTICE) and [`CITATION.cff`](CITATION.cff).

<!-- APAF Bioinformatics | README.md | Approved | 2026-11-30 -->

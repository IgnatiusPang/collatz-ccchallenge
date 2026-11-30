# Chamberland (1996) — Lean 4 Formalization

Standalone Lean 4 (`v4.36.0` + Mathlib) formalization of:

- **Paper:** M. Chamberland, *"A Continuous Extension of the 3x + 1 Problem to the Real Line"*, *Dynamics of Continuous, Discrete and Impulsive Systems* **2** (1996), 495–509 (key `chamberland1996-dcdis` in [`../references.md`](../references.md)).

## Paper-to-Lean Theorem Mapping

| Paper Statement | Lean Theorem (`CollatzSynthesis.Chamberland1996`) | Scope & Notes |
| :--- | :--- | :--- |
| Continuous extension & non-integer fixed-point barrier | `chamberlandStep`, `chamberlandStep_nat` (`SmoothContinuationBarrier.lean`), `chamberlandF` | Smooth trigonometric extension agreeing with `shortcutStep` on `ℕ` |
| **Lemma 2.1** (Schwarzian derivative) | `chamberland_lemma_2_1` | Negative Schwarzian `Sf < 0` on `[0, ∞)` (where `f' ≠ 0`) and `Sf (-1/10) > 0` |
| **Lemma 2.2** (fixed & critical points) | `chamberland_lemma_2_2` | Nonnegative fixed points `0 = μ₀ < μ₁ < μ₂ < …` with `μ_n = n - 1/2 + O(1/n)` and critical points `c_n ∈ (μ_n, μ_{n+1})` |
| **Theorem 3.1** (dynamics on `I₁ = [0, μ₁]`) | `chamberland_theorem_3_1` | `I₁` invariance, attracting `0`, repelling `μ₁`, `f^k(x) → 0` on `[0, μ₁)` |
| **Theorem 3.2** (dynamics on `I₂ = [μ₁, μ₃]`) | `chamberland_theorem_3_2`, `chamberland_theorem_3_2_measure_zero` | `I₂` invariance, attracting `2`-cycles `A₁ = {1, 2}` and `A₂ ⊂ (7/6, 6/5) × (2, μ₃)`, plus topological basin decomposition (`chamberland_theorem_3_2_measure_zero` takes `SingerBlokhLyubichOnI2` explicitly) |
| **Theorem 3.3** (integer cycles are attracting) | `chamberland_theorem_3_3` | Every periodic `shortcutStep` cycle on `ℤ⁺` is an attracting periodic orbit of `chamberlandF` |
| **Theorem 4.2** (period-`3` & unbounded orbit) | `chamberland_theorem_4_2` | Period-`3` orbit in `[μ₃, μ₅]` and strictly increasing divergent orbit on `[μ₃, ∞)` |
| **Theorem 4.3** (`μ_n` sharper asymptotics) | `chamberland_theorem_4_3` | `μ_{2n} - 2n → 0` and `μ_{2n+1} - (2n + 3/2) → 0` |
| **Theorem 4.4** (unbounded vs `S₁` dichotomy) | `chamberland_theorem_4_4` | Every point in `(μ₃, ∞)` either enters `[0, μ₃]` or escapes to `+∞` |
| **Theorem 6.1** (functional-equation rigidity) | `chamberland_theorem_6_1` | No nontrivial continuous `g` satisfies both `g(x) = g(3x + 1)` and `g(x) = g(x / 2)` |
| Non-vacuity witness (`> 2^27`) | `chamberland_above_sieve_witness` | Concrete witnesses strictly above `2^27` |

## Audit Notes & Disclosures

- **External Theorem Hypothesis in `chamberland_theorem_3_2_measure_zero`:** Chamberland cites Singer's negative-Schwarzian non-wandering theorem and Blokh–Lyubich's Lebesgue-null residual-set theorem (Section 2, *Theorems 2.1–2.2* cited from 1D dynamical systems literature without proof in the paper and not present in Mathlib `v4.36.0`). Rather than introducing a global `axiom`, we parameterize `chamberland_theorem_3_2_measure_zero` explicitly over `(hsbl : SingerBlokhLyubichOnI2)`, keeping custom axioms at `0`; all other theorems (`chamberland_lemma_2_1`, `2.2`, `3.1`, `3.2`, `3.3`, `4.2`, `4.3`, `4.4`, `6.1`) are 100% unconditional.
- **Zero Custom Axioms / Zero `sorry`:** Confirmed via `#print axioms` in `Chamberland1996.lean` (`[propext, Classical.choice, Quot.sound]`; zero `sorryAx`, zero `Lean.ofReduceBool`).
- **AI Assistance Disclosure:** AI-assisted formalisation using Claude Opus 4.6 and Gemini (via Antigravity IDE), verified end-to-end by Lean `v4.36.0` kernel checking.

## Build & Verify

```bash
cd Chamberland1996
lake exe cache get
lake build
```

## License

Apache-2.0 ([LICENSE](LICENSE)); see [`NOTICE`](NOTICE) and [`CITATION.cff`](CITATION.cff).

<!-- APAF Bioinformatics | README.md | Approved | 2026-11-30 -->

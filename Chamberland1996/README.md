# Chamberland (1996) — Lean 4 Formalization

Standalone Lean 4 (`v4.36.0` + Mathlib) formalization of:

- **Paper:** M. Chamberland, *"A Continuous Extension of the 3x + 1 Problem to the Real Line"*, *Dynamics of Continuous, Discrete and Impulsive Systems* **2** (1996), 495–509 (key `chamberland1996-dcdis` in [`../references.md`](../references.md)).

## Paper-to-Lean Theorem Mapping

| Paper Statement | Lean Theorem (`CollatzSynthesis.Chamberland1996`) | Scope & Notes |
| :--- | :--- | :--- |
| Continuous extension, `[0, ∞)` invariance, & non-integer fixed-point barrier | `chamberlandStep`, `chamberlandStep_nat` (`SmoothContinuationBarrier.lean`), `chamberlandF`, `chamberlandF_mapsTo_nonneg` | Smooth trigonometric extension agreeing with `shortcutStep` on `ℕ` and leaving `ℝ⁺ = [0, ∞)` invariant |
| **Lemma 2.1** (Schwarzian derivative) | `chamberland_lemma_2_1` | Negative Schwarzian `Sf < 0` on `[0, ∞)` (where `f' ≠ 0`), critical non-degeneracy `f'(x) = 0 → f''(x) ≠ 0`, and sharpness `Sf (-1/10) > 0` |
| **Lemma 2.2** (fixed & critical points) | `chamberland_lemma_2_2` | Exhaustive nonnegative fixed points `0 = μ₀ < μ₁ < μ₂ < …` (`n - 1 < μ_n < n`, `μ_n = n - 1/2 + O(1/n)`) and exhaustive critical points `c₁ < c₂ < …` with `c_n ∈ (μ_n, μ_{n+1})` (`c_n = n - (2/(π² n))((-1)^n - 1/2) + O(1/n²)`) |
| **Theorem 3.1** (dynamics on `I₁ = [0, μ₁]`) | `chamberland_theorem_3_1` | `I₁` invariance, attracting `0`, repelling `μ₁`, `f^k(x) → 0` on `[0, μ₁)` |
| **Theorem 3.2** (dynamics on `I₂ = [μ₁, μ₃]`) | `chamberland_theorem_3_2`, `chamberland_theorem_3_2_measure_zero` | `I₂` invariance, exact critical set `{c₁, c₂}`, attracting `2`-cycles `A₁ = {1, 2}` and `A₂ ⊂ (7/6, 6/5) × (2, μ₃)` with unconditional `ω(c₁) = A₂` and `ω(c₂) = A₁`, plus Lebesgue-null basin partition (`chamberland_theorem_3_2_measure_zero` takes general bimodal `SingerBlokhLyubichOnI2`) |
| **Theorem 3.3** (integer cycles are attracting) | `chamberland_theorem_3_3` | Every periodic `shortcutStep` cycle on `ℤ⁺` is an attracting periodic orbit of `chamberlandF` |
| **Theorem 4.2** (period-`3` & uncountable `U_f^0`) | `chamberland_theorem_4_2` | Period-`3` orbit `{z, f(z), f²(z)} ⊂ (μ₃, μ₅)` and uncountability of `U_f^0` (`¬ chamberlandUf0.Countable`) |
| **Theorem 4.3** (`Orb(x)` covers `(1, ∞)`) | `chamberland_theorem_4_3` | For every `ε > 0`, `(1, ∞) ⊆ ⋃_{x ∈ (μ₃, μ₃ + ε)} Orb(x)` where `Orb(x) = {f^k(x) | k ≥ 1}` |
| **Theorem 4.4** (monotone divergent orbit in `U_f^∞`) | `chamberland_theorem_4_4` | Strictly increasing divergent trajectory in `U_f^∞` (`limsup f^k(x) = ∞`) and `chamberlandUfInf.Infinite` |
| **Theorem 6.1** (general continuous interpolations) | `chamberland_theorem_6_1` | Every `g : [0, ∞) → [0, ∞)` continuous on `[0, ∞)` interpolating `shortcutStep` on `ℤ⁺` has a minimal period-`3` orbit in `(2, 3)`, a bi-infinite homoclinic orbit to `M = max {x ≤ 3 | g(x) = x}`, and a strictly increasing divergent trajectory |
| Non-vacuity witness (`> 2^27`) | `chamberland_above_sieve_witness` | Concrete witnesses strictly above `2^27` |

## Audit Notes & Disclosures

- **External Theorem Hypothesis in `chamberland_theorem_3_2_measure_zero`:** Chamberland cites Singer's negative-Schwarzian non-wandering theorem and Blokh–Lyubich's Lebesgue-null residual-set theorem (Section 2, *Theorems 2.1–2.2* cited from 1D dynamical systems literature without proof in the paper and not present in Mathlib `v4.36.0`). Rather than introducing a global `axiom`, we parameterize `chamberland_theorem_3_2_measure_zero` explicitly over the general bimodal statement `(hsbl : SingerBlokhLyubichOnI2)` (`SingerBlokhLyubichBimodal`), discharging every analytic, Schwarzian, critical-point, and critical-orbit premise (`ω(c₁) = A₂`, `ω(c₂) = A₁`) directly for `chamberlandF` on `I₂`, keeping custom axioms at `0`; all other theorems (`chamberlandF_mapsTo_nonneg`, `chamberland_lemma_2_1`, `2.2`, `3.1`, `3.2`, `3.3`, `4.2`, `4.3`, `4.4`, `6.1`) are 100% unconditional.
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

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-02 -->

# Lagarias (1990) — Standalone Lean 4 (`v4.36.0`) Formalisation

Standalone formalisation of Jeffrey C. Lagarias, *"The set of rational cycles for the 3x+1 problem"*, *Acta Arithmetica* **56** (1990), 33–53 (citation key `lagarias1990` in [`references.md`](../references.md)), zero external Mathlib dependencies (`Init` / `Std` only).

## Paper-to-Lean 4 Theorem Mapping

| Paper Statement (`lagarias1990`) | Lean 4 Symbol (`CollatzLean.Lagarias1990`) | Summary |
| :--- | :--- | :--- |
| Section 2, `ℚ[(2)]` (`odd` denominator) | `Q2`, `Q2.eq_iff_cross`, `Q2.mk'`, `Q2.mkInt` | Exact canonicalised 2-adic rational domain `u / d` (`d ≥ 1`, `d` odd, `gcd(|u|, d) = 1`) |
| Section 2, p. 38 Injectivity | `paritySeq_injective`, `shortcutQ2_two_adic_diff` | Global injectivity of infinite parity sequences on `ℚ[(2)]` via `2^k`-adic difference lifting |
| Theorem 2.1, p. 36 | `lagarias_theorem_2_1_unique_cycle` | Unique periodic point `x(v) = N(v) / (2^{\|v\|} - 3^{\|v\|_1})` for every parity vector `v` (`1 ≤ \|v\|`) |
| Section 2, Primitivity Bijection | `lagarias_primitive_cycle_iff_irreducible` | Minimal period equals `\|v\|` iff `v` is rotationally primitive (`¬ ∃ p ∣ \|v\|, p < \|v\| ∧ rotateWord p v = v`) |
| Table 2.2 Cancellation | `lagarias_table2_2_cancellation_witness` | Word `[true, true, false, false, false, false]` cancels `gcd(5, 55) = 5` to `1 / 11` |
| Corollary 2.1a, p. 37 | `lagarias_corollary_2_1a_distinct_sums`, `lagarias_corollary_2_1a_counterexample_varying_k` | Distinct odd-count sums vs Table 2.2 denominator collapse across varying `k` |
| Corollary 2.1b, p. 38 | `lagarias_corollary_2_1b_aperiodic_of_divergent` | Every divergent trajectory in `ℚ[(2)]` has a non-eventually-periodic parity sequence |
| Section 3, p. 40 `Z(d, k)` | `lagarias_Z_d_k_invariant`, `lagariasPoint_den_coprime_six`, `lagarias_rational_cycle_lifts_to_Tk` | Divisor-stratum invariance `d ∣ n ↔ d ∣ T_k(n)` and clearing denominators from `ℚ[(2)]` to `T_k` |
| Theorem 3.4, p. 44 | `lagarias_theorem_3_4_infinitely_many_Tk` | Appending `t * p` trailing `0`s (`2^p ≡ 1 (mod N(v))`) preserves numerator `n₀` across `k_t → ∞` |
| Theorem 3.5, p. 45 | `lagarias_numerator_ge_three_pow_sub_two_pow`, `lagarias_theorem_3_5_negative_cycles` | Every negative rational cycle point satisfies `x(v) ≤ -1`, excluding `-m` from `T_k` cycles for `k > m` |
| Theorem 4.1, p. 47 | `lagarias_numerator_upper_bound`, `lagarias_theorem_4_1_large_modulus_injective` | Residue-class upper bound `N(v) ≤ 3^n - 2^n` and injectivity modulo `M > 3^n` |
| Generalised `T_{2,b,c}` & `> 2^27` | `gen_rational_cycle_step`, `lagarias_gt_two_pow_27_witness` | Generalised `(2, b, c)` rational step extension plus `28`-step cycle `1 / (2^28 - 3)` (`268,435,453 > 2^27`) |

## Verification

```bash
lake build
```

All exported theorems and witnesses are audited in [`Lagarias1990.lean`](Lagarias1990.lean) via `#print axioms`: zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), zero custom axioms.

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-02 -->

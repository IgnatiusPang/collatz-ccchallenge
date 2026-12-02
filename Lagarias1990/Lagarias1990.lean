/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.Lagarias1990

-- Compile-time axiom audit: confirms zero `sorryAx`, zero `Lean.ofReduceBool`, and standard axioms only.
#print axioms CollatzLean.Q2.eq_iff_cross
#print axioms CollatzLean.paritySeq_injective
#print axioms CollatzLean.lagarias_theorem_2_1_unique_cycle
#print axioms CollatzLean.lagarias_primitive_cycle_iff_irreducible
#print axioms CollatzLean.lagarias_table2_2_cancellation_witness
#print axioms CollatzLean.lagarias_corollary_2_1a_distinct_sums
#print axioms CollatzLean.lagarias_corollary_2_1a_counterexample_varying_k
#print axioms CollatzLean.lagarias_corollary_2_1b_aperiodic_of_divergent
#print axioms CollatzLean.lagarias_Z_d_k_invariant
#print axioms CollatzLean.lagariasPoint_den_coprime_six
#print axioms CollatzLean.lagarias_rational_cycle_lifts_to_Tk
#print axioms CollatzLean.lagarias_theorem_3_4_infinitely_many_Tk
#print axioms CollatzLean.lagarias_numerator_ge_three_pow_sub_two_pow
#print axioms CollatzLean.lagarias_theorem_3_5_negative_cycles
#print axioms CollatzLean.lagarias_numerator_upper_bound
#print axioms CollatzLean.lagarias_theorem_4_1_large_modulus_injective
#print axioms CollatzLean.gen_rational_cycle_step
#print axioms CollatzLean.lagarias_gt_two_pow_27_witness

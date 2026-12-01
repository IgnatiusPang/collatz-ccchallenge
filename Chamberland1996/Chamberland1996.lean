/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.Chamberland1996

open CollatzSynthesis.Chamberland1996

-- Compile-time declaration presence checks (`#check`) and axiom audits (`#print axioms`):
-- confirms zero `sorryAx`, zero `Lean.ofReduceBool`, and standard axioms only.
#check chamberlandF
#check chamberlandF'
#check chamberlandF''
#check chamberlandF'''
#check schwarzianDeriv
#check chamberlandMu
#check chamberlandCrit
#check chamberlandTwoCycleBasin
#check SingerBlokhLyubichBimodal
#check SingerBlokhLyubichOnI2
#check IsAttractedToPeriodic
#check chamberlandRf
#check IsAttractingPeriodicInI3
#check chamberlandSf
#check chamberlandUf
#check chamberlandUf0
#check chamberlandUfInf

#check chamberlandF_eq
#check chamberlandF_nat
#check continuous_chamberlandF
#check continuous_chamberlandF'
#check chamberlandF_ge_half
#check chamberlandF_mapsTo_nonneg
#check cos_add_nat_two_pi
#check sin_add_nat_two_pi
#check cos_nat_two_pi
#check sin_nat_two_pi
#check hasDerivAt_chamberlandF
#check hasDerivAt_chamberlandF'
#check hasDerivAt_chamberlandF''
#check deriv_chamberlandF
#check deriv2_chamberlandF
#check deriv3_chamberlandF
#check schwarzian_num_eq
#check schwarzian_num_neg_of_nonneg
#check chamberland_lemma_2_1
#check chamberlandF_fixed_iff
#check exists_unique_fixed_odd
#check exists_unique_fixed_even
#check chamberlandMu_succ_odd
#check chamberlandMu_succ_even
#check chamberlandMu_spec
#check chamberlandMu_half_mem
#check chamberlandMu_strictMono
#check chamberlandMu_exhaustive
#check chamberlandMu_asym
#check chamberlandF'_mu_sign
#check crit_even_ge12
#check crit_odd_ge12
#check exists_crit_point
#check chamberlandF'_pos_on_even_Icc
#check chamberlandF'_strictAnti_odd_half
#check chamberlandF''_strictMono_half_even
#check chamberlandF'_odd_half_neg
#check chamberlandF'_unique_root_half_even
#check chamberlandCrit_spec
#check chamberlandCrit_half_mem
#check chamberlandCrit_strictMono
#check chamberlandCrit_exhaustive
#check chamberland_lemma_2_2
#check chamberlandF_strictMono_I1
#check chamberlandF_lt_self_Ioo_mu1
#check chamberland_theorem_3_1
#check mu3_bounds
#check chamberlandF_mapsTo_I2
#check chamberlandF_iter_deriv
#check second_two_cycle_pt
#check second_two_cycle_image
#check second_two_cycle_fp_a2
#check second_two_cycle_fp_fa2
#check exists_second_attracting_two_cycle
#check crit1_mem_Ioo
#check crit1_in_A2_basin
#check crit2_mem_Ioo
#check crit2_in_A1_basin
#check I2_crit_set
#check chamberlandF'_mu3_gt_one
#check chamberland_theorem_3_2
#check chamberland_theorem_3_2_measure_zero
#check chamberland_theorem_3_3
#check bddAbove_of_isAttractedToPeriodic
#check chamberlandUfInf_subset_Uf
#check chamberlandUf_eq_union
#check chamberlandUf0_disjoint_UfInf
#check chamberlandMu3_mem_Uf0
#check continuous_iter
#check continuousOn_iter
#check ivt_preimage_Icc
#check exists_three_cycle_in_mu3_mu5
#check chamberland_theorem_4_2
#check chamberland_theorem_4_3
#check chamberlandF_interval_climb
#check chamberland_theorem_4_4
#check chamberland_theorem_6_1
#check chamberland_above_sieve_witness

#print axioms chamberlandF_eq
#print axioms chamberlandF_nat
#print axioms continuous_chamberlandF
#print axioms continuous_chamberlandF'
#print axioms chamberlandF_ge_half
#print axioms chamberlandF_mapsTo_nonneg
#print axioms cos_add_nat_two_pi
#print axioms sin_add_nat_two_pi
#print axioms cos_nat_two_pi
#print axioms sin_nat_two_pi
#print axioms hasDerivAt_chamberlandF
#print axioms hasDerivAt_chamberlandF'
#print axioms hasDerivAt_chamberlandF''
#print axioms deriv_chamberlandF
#print axioms deriv2_chamberlandF
#print axioms deriv3_chamberlandF
#print axioms schwarzian_num_eq
#print axioms schwarzian_num_neg_of_nonneg
#print axioms chamberland_lemma_2_1
#print axioms chamberlandF_fixed_iff
#print axioms exists_unique_fixed_odd
#print axioms exists_unique_fixed_even
#print axioms chamberlandMu_succ_odd
#print axioms chamberlandMu_succ_even
#print axioms chamberlandMu_spec
#print axioms chamberlandMu_half_mem
#print axioms chamberlandMu_strictMono
#print axioms chamberlandMu_exhaustive
#print axioms chamberlandMu_asym
#print axioms chamberlandF'_mu_sign
#print axioms crit_even_ge12
#print axioms crit_odd_ge12
#print axioms exists_crit_point
#print axioms chamberlandF'_pos_on_even_Icc
#print axioms chamberlandF'_strictAnti_odd_half
#print axioms chamberlandF''_strictMono_half_even
#print axioms chamberlandF'_odd_half_neg
#print axioms chamberlandF'_unique_root_half_even
#print axioms chamberlandCrit_spec
#print axioms chamberlandCrit_half_mem
#print axioms chamberlandCrit_strictMono
#print axioms chamberlandCrit_exhaustive
#print axioms chamberland_lemma_2_2
#print axioms chamberlandF_strictMono_I1
#print axioms chamberlandF_lt_self_Ioo_mu1
#print axioms chamberland_theorem_3_1
#print axioms mu3_bounds
#print axioms chamberlandF_mapsTo_I2
#print axioms chamberlandF_iter_deriv
#print axioms second_two_cycle_pt
#print axioms second_two_cycle_image
#print axioms second_two_cycle_fp_a2
#print axioms second_two_cycle_fp_fa2
#print axioms exists_second_attracting_two_cycle
#print axioms crit1_mem_Ioo
#print axioms crit1_in_A2_basin
#print axioms crit2_mem_Ioo
#print axioms crit2_in_A1_basin
#print axioms I2_crit_set
#print axioms chamberlandF'_mu3_gt_one
#print axioms chamberland_theorem_3_2
#print axioms chamberland_theorem_3_2_measure_zero
#print axioms chamberland_theorem_3_3
#print axioms bddAbove_of_isAttractedToPeriodic
#print axioms chamberlandUfInf_subset_Uf
#print axioms chamberlandUf_eq_union
#print axioms chamberlandUf0_disjoint_UfInf
#print axioms chamberlandMu3_mem_Uf0
#print axioms continuous_iter
#print axioms continuousOn_iter
#print axioms ivt_preimage_Icc
#print axioms exists_three_cycle_in_mu3_mu5
#print axioms chamberland_theorem_4_2
#print axioms chamberland_theorem_4_3
#print axioms chamberlandF_interval_climb
#print axioms chamberland_theorem_4_4
#print axioms chamberland_theorem_6_1
#print axioms chamberland_above_sieve_witness

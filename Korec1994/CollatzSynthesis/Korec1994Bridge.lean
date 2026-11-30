/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Korec1994
import CollatzSynthesis.LogarithmicDensity
import Mathlib.Tactic

/-!
# Korec (1994) Bridge to `HasNatDensityOne` / `HasLogDensityOne`

Bridges `CollatzAnalytic.Korec1994` (`korec_theorem1`, `korec_theorem1_collatz`, `korec_example1`,
`korec_example2`) into the unified density predicates of `CollatzSynthesis.LogarithmicDensity`.
-/

namespace CollatzSynthesis.Korec1994Bridge

open scoped BigOperators
open Filter Topology CollatzLean CollatzAnalytic.Korec1994 CollatzSynthesis

private lemma natCount_eq_card_filter_range_succ (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    natCount P N =
      ((Finset.range (N + 1)).filter P).card - (if P 0 then 1 else 0) := by
  have hplus : natCount P N + (if P 0 then 1 else 0) = ((Finset.range (N + 1)).filter P).card := by
    induction N with
    | zero =>
      simp only [natCount_zero, zero_add, Finset.range_one]
      by_cases h0 : P 0 <;> simp [Finset.filter_singleton, h0]
    | succ N ih =>
      have hsucc : natCount P (N + 1) = natCount P N + if P (N + 1) then 1 else 0 := by
        unfold natCount
        rw [Finset.sum_range_succ]
      rw [hsucc, show N + 1 + 1 = (N + 1) + 1 from rfl, Finset.range_add_one, Finset.filter_insert]
      by_cases hN1 : P (N + 1)
      · have hnot : N + 1 ∉ (Finset.range (N + 1)).filter P := by
          simp only [Finset.mem_filter, Finset.mem_range, not_and]
          intro h
          omega
        simp only [hN1, ↓reduceIte, Finset.card_insert_of_notMem hnot]
        omega
      · simp only [hN1, ↓reduceIte]
        omega
  omega

private lemma tendsto_natCount_of_tendsto_range_card
    (P : ℕ → Prop) [DecidablePred P]
    (htend : Tendsto (fun a : ℕ => (((Finset.range a).filter P).card : ℝ) / (a : ℝ))
      atTop (nhds 1)) :
    HasNatDensityOne P := by
  unfold HasNatDensityOne
  have hshift : Tendsto (fun N : ℕ => (((Finset.range (N + 1)).filter P).card : ℝ) /
      ((N + 1 : ℕ) : ℝ)) atTop (nhds 1) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun _ => by
      simp [one_div]
  have hNratio : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    push_cast
    field_simp [hN_ne]
  have hprod : Tendsto (fun N : ℕ =>
      ((((Finset.range (N + 1)).filter P).card : ℝ) / ((N + 1 : ℕ) : ℝ)) *
        (((N + 1 : ℕ) : ℝ) / (N : ℝ)) - 1 / (N : ℝ)) atTop (nhds (1 * 1 - 0)) :=
    (hshift.mul hNratio).sub hinv
  rw [mul_one, sub_zero] at hprod
  have hbounds : ∀ᶠ N : ℕ in atTop,
      ((((Finset.range (N + 1)).filter P).card : ℝ) / ((N + 1 : ℕ) : ℝ)) *
          (((N + 1 : ℕ) : ℝ) / (N : ℝ)) - 1 / (N : ℝ) ≤
        (natCount P N : ℝ) / (N : ℝ) ∧
      (natCount P N : ℝ) / (N : ℝ) ≤ 1 := by
    refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcnt := natCount_eq_card_filter_range_succ P N
    have hsub : ((Finset.range (N + 1)).filter P).card ≤ natCount P N + 1 := by
      have : (if P 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    refine ⟨?_, ?_⟩
    · have hcast : (((Finset.range (N + 1)).filter P).card : ℝ) - 1 ≤ (natCount P N : ℝ) := by
        have : (((Finset.range (N + 1)).filter P).card : ℝ) ≤ (natCount P N : ℝ) + 1 := by
          exact_mod_cast hsub
        linarith
      have hdiv := div_le_div_of_nonneg_right hcast hN_pos.le
      refine hdiv.trans_eq' ?_
      field_simp [hN1_ne, hN_pos.ne']
    · rw [div_le_one hN_pos]
      exact_mod_cast natCount_le P N
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod tendsto_const_nhds
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

private theorem natCount_le_of_bounded_local (P : ℕ → Prop) [DecidablePred P] (B : ℕ)
    (hB : ∀ n, P n → n ≤ B) (N : ℕ) : natCount P N ≤ B := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases le_or_gt (N + 1) B with hle | hgt
    · exact le_trans (natCount_le P (N + 1)) hle
    · have hnp : ¬ P (N + 1) := fun hp => absurd (hB (N + 1) hp) (by omega)
      simp only [natCount, Finset.sum_range_succ, hnp, ↓reduceIte, add_zero]
      exact ih

private theorem bounded_pred_hasNatDensityZero_local (P : ℕ → Prop) [DecidablePred P] (B : ℕ)
    (hB : ∀ n, P n → n ≤ B) : HasNatDensityZero P := by
  unfold HasNatDensityZero
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil ((B : ℝ) / ε) + 1, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hceil : (B : ℝ) / ε < (N : ℝ) := by
    have h1 : (B : ℝ) / ε ≤ (Nat.ceil ((B : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((B : ℝ) / ε) : ℝ) < (Nat.ceil ((B : ℝ) / ε) + 1 : ℕ) := by
      push_cast; linarith
    have h3 : ((Nat.ceil ((B : ℝ) / ε) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hB_lt : (B : ℝ) < ε * (N : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hceil
  have hcnt : (natCount P N : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast natCount_le_of_bounded_local P B hB N
  have hnn : 0 ≤ (natCount P N : ℝ) / (N : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  calc
    (natCount P N : ℝ) / (N : ℝ) ≤ (B : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hcnt hN_pos.le
    _ < (ε * (N : ℝ)) / (N : ℝ) := div_lt_div_of_pos_right hB_lt hN_pos
    _ = ε := mul_div_cancel_right₀ ε (ne_of_gt hN_pos)

private theorem natCount_and_not_le_local (Good Exc : ℕ → Prop) [DecidablePred Good]
    [DecidablePred Exc] (N : ℕ) : natCount (fun n => Good n ∧ ¬ Exc n) N ≤ natCount Good N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [natCount, Finset.sum_range_succ] at ih ⊢
    by_cases hg : Good (N + 1) <;> by_cases he : Exc (N + 1) <;>
      simp only [hg, he, not_true_eq_false, not_false_eq_true, and_self, and_true, and_false,
        ↓reduceIte] <;> omega

private theorem natCount_le_and_not_add_local (Good Exc : ℕ → Prop) [DecidablePred Good]
    [DecidablePred Exc] (N : ℕ) :
    natCount Good N ≤ natCount (fun n => Good n ∧ ¬ Exc n) N + natCount Exc N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [natCount, Finset.sum_range_succ] at ih ⊢
    by_cases hg : Good (N + 1) <;> by_cases he : Exc (N + 1) <;>
      simp only [hg, he, not_true_eq_false, not_false_eq_true, and_self, and_true, and_false,
        ↓reduceIte] <;> omega

private theorem bulk_density_one_blind_to_bounded_exceptions_local (Good Exc : ℕ → Prop)
    [DecidablePred Good] [DecidablePred Exc] (B : ℕ) (hExc : ∀ n, Exc n → n ≤ B)
    (hGood : HasNatDensityOne Good) :
    HasNatDensityOne (fun n => Good n ∧ ¬ Exc n) ∧
    HasLogDensityOne (fun n => Good n ∧ ¬ Exc n) := by
  have hnat : HasNatDensityOne (fun n => Good n ∧ ¬ Exc n) := by
    unfold HasNatDensityOne
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hGood (ε / 2) (by linarith)
    have hExc0 := bounded_pred_hasNatDensityZero_local Exc B hExc
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hExc0 (ε / 2) (by linarith)
    refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
    have h1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have h2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hpos_N : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := le_trans (le_max_right _ _) hN
      exact_mod_cast this
    have hg_dist : |(natCount Good N : ℝ) / (N : ℝ) - 1| < ε / 2 := by
      simpa [Real.dist_eq] using hN₁ N h1
    have hle1 : (natCount (fun n => Good n ∧ ¬ Exc n) N : ℝ) / (N : ℝ) ≤
        (natCount Good N : ℝ) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hpos_N.le
      exact_mod_cast natCount_and_not_le_local Good Exc N
    have hle2 : (natCount Good N : ℝ) / (N : ℝ) ≤
        (natCount (fun n => Good n ∧ ¬ Exc n) N : ℝ) / (N : ℝ) +
          (natCount Exc N : ℝ) / (N : ℝ) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hpos_N.le
      exact_mod_cast natCount_le_and_not_add_local Good Exc N
    have hg_lo : -(ε / 2) < (natCount Good N : ℝ) / (N : ℝ) - 1 := (abs_lt.mp hg_dist).1
    have hg_hi : (natCount Good N : ℝ) / (N : ℝ) - 1 < ε / 2 := (abs_lt.mp hg_dist).2
    have he_lt : (natCount Exc N : ℝ) / (N : ℝ) < ε / 2 := by
      have hdist := hN₂ N h2
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact ⟨hnat, natDensityOne_implies_logDensityOne _ hnat⟩

/-- **Korec (1994) Theorem 1 (`HasNatDensityOne` & `HasLogDensityOne` for Shortcut):**
For every real `c > Real.log 3 / Real.log 4`, `korecMc c` has both natural density `1` and
logarithmic density `1`. -/
theorem korec_theorem1_hasNatAndLogDensityOne (c : ℝ) (hc : Real.log 3 / Real.log 4 < c) :
    open Classical in
    HasNatDensityOne (fun y : ℕ => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c) ∧
    HasLogDensityOne (fun y : ℕ => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c) := by
  classical
  have hnat : HasNatDensityOne (fun y : ℕ => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c) :=
    tendsto_natCount_of_tendsto_range_card _ (korec_theorem1 c hc)
  exact ⟨hnat, natDensityOne_implies_logDensityOne _ hnat⟩

/-- **Korec (1994) Theorem 1 (`HasNatDensityOne` & `HasLogDensityOne` for `iterCollatz`):**
For every real `c > Real.log 3 / Real.log 4`, sublinear `iterCollatz` contraction has both
natural density `1` and logarithmic density `1`. -/
theorem korec_theorem1_collatz_hasNatAndLogDensityOne (c : ℝ)
    (hc : Real.log 3 / Real.log 4 < c) :
    open Classical in
    HasNatDensityOne (fun y : ℕ => ∃ s : ℕ, (iterCollatz s y : ℝ) < (y : ℝ) ^ c) ∧
    HasLogDensityOne (fun y : ℕ => ∃ s : ℕ, (iterCollatz s y : ℝ) < (y : ℝ) ^ c) := by
  classical
  have hnat : HasNatDensityOne (fun y : ℕ => ∃ s : ℕ, (iterCollatz s y : ℝ) < (y : ℝ) ^ c) :=
    tendsto_natCount_of_tendsto_range_card _ (korec_theorem1_collatz c hc)
  exact ⟨hnat, natDensityOne_implies_logDensityOne _ hnat⟩

/-- Even after removing any finite exceptional set `Exc` bounded by `B`, Korec's sublinear
`iterCollatz` contraction set still has `HasNatDensityOne` and `HasLogDensityOne`, showing
density-`1` contraction alone cannot exclude bounded nontrivial cycles. -/
theorem korec_density_one_blind_to_cycles (c : ℝ) (hc : Real.log 3 / Real.log 4 < c)
    (Exc : ℕ → Prop) [DecidablePred Exc] (B : ℕ) (hExc : ∀ n, Exc n → n ≤ B) :
    open Classical in
    HasNatDensityOne (fun y : ℕ => (∃ s : ℕ, (iterCollatz s y : ℝ) < (y : ℝ) ^ c) ∧ ¬ Exc y) ∧
    HasLogDensityOne (fun y : ℕ => (∃ s : ℕ, (iterCollatz s y : ℝ) < (y : ℝ) ^ c) ∧ ¬ Exc y) := by
  classical
  exact bulk_density_one_blind_to_bounded_exceptions_local _ Exc B hExc
    (korec_theorem1_collatz_hasNatAndLogDensityOne c hc).1

end CollatzSynthesis.Korec1994Bridge

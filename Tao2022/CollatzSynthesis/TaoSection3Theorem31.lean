/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.TaoAlmostBoundedProof

/-!
# Tao (2022), Section 3: Reduction from Stabilisation of First Passage to Theorem 3.1

Formalizes Section 3 (`collatz.tex` Section `main-reduce`) verbatim from
`syracuse_first_passage_stabilization` (Proposition 1.11):

1. `tao_theorem_3_1_syracuse` (**Theorem 3.1, Syracuse form**):
   For all integers `N₀ ≥ 2` and `x ≥ 2`,
   `(1 / log x) * ∑_{N ∈ (2ℕ+1) ∩ [1, x], Syr_min(N) > N₀} (1 / N) ≤ C / (log N₀)^c`.
2. `tao_theorem_3_1_collatz` (**Theorem 3.1, Collatz form**):
   For all integers `N₀ ≥ 2` and `x ≥ 2`,
   `(1 / log x) * ∑_{N ∈ [1, x], Col_min(N) > N₀} (1 / N) ≤ C' / (log N₀)^c`.
3. `tao_theorem_1_6_odd` and `tao_theorem_1_3` / `tao_theorem_1_3_compl`:
   Derived directly from **Theorem 3.1** using Tao's monotone lower-envelope
   `f̃(x) = inf_{N ≥ x} f(N) → +∞` argument.
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter Topology CollatzLean CollatzAnalytic

noncomputable section

section
open Classical

/-- Minimal value attained along the Collatz orbit of `n`: `Col_min(n) = inf_k T^k(n)`. -/
noncomputable def collatzMin (n : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ k : ℕ, iterCollatz k n = m }

theorem collatzMin_attained (n : ℕ) : ∃ k : ℕ, iterCollatz k n = collatzMin n := by
  have hne : ({ m : ℕ | ∃ k : ℕ, iterCollatz k n = m }).Nonempty :=
    ⟨iterCollatz 0 n, 0, rfl⟩
  exact Nat.sInf_mem hne

theorem collatzMin_le_iter (k n : ℕ) : collatzMin n ≤ iterCollatz k n :=
  Nat.sInf_le ⟨k, rfl⟩

theorem collatzMin_le_self (n : ℕ) : collatzMin n ≤ n :=
  collatzMin_le_iter 0 n

theorem collatzMin_lt_real_iff (n : ℕ) (r : ℝ) :
    (collatzMin n : ℝ) < r ↔ ∃ k : ℕ, (iterCollatz k n : ℝ) < r := by
  constructor
  · intro hlt
    obtain ⟨k, hk⟩ := collatzMin_attained n
    exact ⟨k, by simpa [hk] using hlt⟩
  · rintro ⟨k, hk⟩
    have hle : (collatzMin n : ℝ) ≤ (iterCollatz k n : ℝ) := by
      exact_mod_cast collatzMin_le_iter k n
    exact lt_of_le_of_lt hle hk

/-- Minimal value attained along the odd Syracuse orbit of `n`: `Syr_min(n) = inf_t Syr^t(n)`. -/
noncomputable def syracuseMin (n : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ t : ℕ, iterSyracuse t n = m }

theorem syracuseMin_attained (n : ℕ) : ∃ t : ℕ, iterSyracuse t n = syracuseMin n := by
  have hne : ({ m : ℕ | ∃ t : ℕ, iterSyracuse t n = m }).Nonempty :=
    ⟨iterSyracuse 0 n, 0, rfl⟩
  exact Nat.sInf_mem hne

theorem syracuseMin_le_iter (t n : ℕ) : syracuseMin n ≤ iterSyracuse t n :=
  Nat.sInf_le ⟨t, rfl⟩

theorem syracuseMin_le_self (n : ℕ) : syracuseMin n ≤ n :=
  syracuseMin_le_iter 0 n

theorem syracuseMin_lt_real_iff (n : ℕ) (r : ℝ) :
    (syracuseMin n : ℝ) < r ↔ ∃ t : ℕ, (iterSyracuse t n : ℝ) < r := by
  constructor
  · intro hlt
    obtain ⟨t, ht⟩ := syracuseMin_attained n
    exact ⟨t, by simpa [ht] using hlt⟩
  · rintro ⟨t, ht⟩
    have hle : (syracuseMin n : ℝ) ≤ (iterSyracuse t n : ℝ) := by
      exact_mod_cast syracuseMin_le_iter t n
    exact lt_of_le_of_lt hle ht

private theorem syracuseMin_iterSyracuse_le (t n : ℕ) :
    syracuseMin n ≤ syracuseMin (iterSyracuse t n) := by
  obtain ⟨s, hs⟩ := syracuseMin_attained (iterSyracuse t n)
  rw [← hs, ← iterSyracuse_add]
  exact syracuseMin_le_iter (t + s) n

private theorem passOpt_some_odd {B n w : ℕ} (hn_odd : n % 2 = 1) (h : passOpt B n = some w) :
    w % 2 = 1 := by
  classical
  unfold passOpt at h
  split_ifs at h with hex
  · cases h
    exact iterSyracuse_odd _ n hn_odd

private theorem passOpt_some_syracuseMin_le {B n w : ℕ} (h : passOpt B n = some w) :
    syracuseMin n ≤ syracuseMin w := by
  classical
  unfold passOpt at h
  split_ifs at h with hex
  · cases h
    exact syracuseMin_iterSyracuse_le _ n

private theorem passDist_sum_eq_one_of_pos (B : ℕ) {y α : ℝ} (hy : 2 ≤ y)
    (hgap : ⌈y⌉₊ + 2 ≤ ⌈y ^ α⌉₊) :
    passDist B (oddShellPMF y α) (oddShell y α) none +
      ∑ z ∈ Finset.Icc 0 B, passDist B (oddShellPMF y α) (oddShell y α) (some z) = 1 := by
  have hw_pos : 0 < oddShellWeight y α := oddShellWeight_pos hy hgap
  have hsum_pmf : ∑ n ∈ oddShell y α, oddShellPMF y α n = 1 := by
    unfold oddShellPMF oddShellWeight
    calc
      ∑ n ∈ oddShell y α, (if n ∈ oddShell y α then (n : ℝ)⁻¹ / ∑ m ∈ oddShell y α, (m : ℝ)⁻¹ else 0)
          = ∑ n ∈ oddShell y α, (n : ℝ)⁻¹ / ∑ m ∈ oddShell y α, (m : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun n hn => by simp [hn]
      _ = (∑ n ∈ oddShell y α, (n : ℝ)⁻¹) / ∑ m ∈ oddShell y α, (m : ℝ)⁻¹ := by
            rw [← Finset.sum_div]
      _ = 1 := div_self hw_pos.ne'
  unfold passDist
  have hswap :
      (∑ z ∈ Finset.Icc 0 B, ∑ n ∈ oddShell y α,
          if passOpt B n = some z then oddShellPMF y α n else 0) =
        ∑ n ∈ oddShell y α, ∑ z ∈ Finset.Icc 0 B,
          if passOpt B n = some z then oddShellPMF y α n else 0 :=
    Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib, ← hsum_pmf]
  refine Finset.sum_congr rfl fun n _ => ?_
  cases hn : passOpt B n with
  | none => simp
  | some w =>
    have hw_mem : w ∈ Finset.Icc 0 B := Finset.mem_Icc.mpr ⟨Nat.zero_le _, passOpt_some_le hn⟩
    simp only [reduceCtorEq, ↓reduceIte, zero_add, Option.some.injEq]
    rw [Finset.sum_eq_single w]
    · simp
    · intro z _ hzne; simp [Ne.symm hzne]
    · intro hnot; exact absurd hw_mem hnot

private theorem oddShell_gap_of_log_ge {y α : ℝ} (hα : 1 < α) (hy2 : 2 ≤ y)
    (hlog : 4 / (α - 1) ≤ Real.log y) :
    ⌈y⌉₊ + 2 ≤ ⌈y ^ α⌉₊ := by
  have hy_pos : 0 < y := by linarith
  have h_mul_sub : 4 ≤ (α - 1) * Real.log y := by
    have hpos_a : 0 < α - 1 := by linarith
    have := mul_le_mul_of_nonneg_left hlog hpos_a.le
    have hcancel : (α - 1) * (4 / (α - 1)) = 4 := by field_simp
    linarith
  have hx_diff : 4 ≤ y ^ α - y := by
    have hlog_eq : Real.log (y ^ (α - 1)) = (α - 1) * Real.log y := Real.log_rpow hy_pos _
    have hexp4 : (5 : ℝ) ≤ y ^ (α - 1) := by
      have hexp_ge : Real.exp 4 ≤ Real.exp ((α - 1) * Real.log y) := Real.exp_le_exp.mpr h_mul_sub
      rw [← hlog_eq, Real.exp_log (Real.rpow_pos_of_pos hy_pos _)] at hexp_ge
      have h1e : 5 ≤ Real.exp 4 := by
        have := Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)
        linarith
      linarith
    have hprod : y ^ α = y * y ^ (α - 1) := by
      calc
        y ^ α = y ^ ((1 : ℝ) + (α - 1)) := by congr 1; ring
        _ = y ^ (1 : ℝ) * y ^ (α - 1) := Real.rpow_add hy_pos _ _
        _ = y * y ^ (α - 1) := by rw [Real.rpow_one]
    nlinarith
  have hc1 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc2 : y ^ α ≤ (⌈y ^ α⌉₊ : ℝ) := Nat.le_ceil _
  exact_mod_cast (show (⌈y⌉₊ : ℝ) + 2 ≤ (⌈y ^ α⌉₊ : ℝ) by linarith)

private theorem rpow_neg_nat_mul_pos {α : ℝ} (hα : 1 < α) (x : ℝ) (hx : 0 < x) (k : ℕ) :
    (x ^ (α ^ (-(k : ℝ)))) ^ (α ^ (k : ℝ)) = x := by
  rw [← Real.rpow_mul hx.le, ← Real.rpow_add (by linarith : 0 < α), neg_add_cancel, Real.rpow_zero,
    Real.rpow_one]

private theorem rpow_step_alpha {α : ℝ} (hα : 1 < α) (x : ℝ) (hx : 0 < x) (s : ℝ) :
    (x ^ (α ^ s)) ^ α = x ^ (α ^ (s + 1)) := by
  rw [← Real.rpow_mul hx.le, Real.rpow_add (by linarith : 0 < α), Real.rpow_one]

private theorem rpow_step_alpha_sq {α : ℝ} (hα : 1 < α) (x : ℝ) (hx : 0 < x) (s : ℝ) :
    (x ^ (α ^ s)) ^ (α ^ 2) = x ^ (α ^ (s + 2)) := by
  rw [← Real.rpow_mul hx.le, Real.rpow_add (by linarith : 0 < α), Real.rpow_two]

private theorem one_add_mul_le_rpow_nat' (α : ℝ) (hα : 1 < α) (k : ℕ) :
    1 + (k : ℝ) * (α - 1) ≤ α ^ (k : ℝ) := by
  rw [Real.rpow_natCast]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hnn : 0 ≤ (k : ℝ) * (α - 1) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
    have hmul : (1 + (k : ℝ) * (α - 1)) * α ≤ α ^ k * α :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hexp : (1 + ((k + 1 : ℕ) : ℝ) * (α - 1)) ≤ (1 + (k : ℝ) * (α - 1)) * α := by
      push_cast; nlinarith
    exact le_trans hexp hmul

private theorem oddShell_pmf_bad_le_complement {y α : ℝ} {B_x : ℕ} {E : ℕ → Prop} [DecidablePred E]
    (hE_imp : ∀ n, n % 2 = 1 → (∃ w, passOpt B_x n = some w ∧ E w) → E n) :
    (∑ n ∈ oddShell y α, if ¬ E n then oddShellPMF y α n else 0) ≤
      (∑ n ∈ oddShell y α, oddShellPMF y α n) -
        ∑ w ∈ (Finset.Icc 0 B_x).filter E, passDist B_x (oddShellPMF y α) (oddShell y α) (some w) := by
  have hsum_good :
      ∑ w ∈ (Finset.Icc 0 B_x).filter E, passDist B_x (oddShellPMF y α) (oddShell y α) (some w) =
        ∑ n ∈ oddShell y α, if (∃ w, passOpt B_x n = some w ∧ E w) then oddShellPMF y α n else 0 := by
    unfold passDist
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    cases hn : passOpt B_x n with
    | none => simp
    | some w =>
      have hw_le : w ≤ B_x := passOpt_some_le hn
      by_cases hEw : E w
      · have hw_mem : w ∈ (Finset.Icc 0 B_x).filter E :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hw_le⟩, hEw⟩
        simp only [Option.some.injEq, exists_eq_left', hEw, ↓reduceIte]
        rw [Finset.sum_eq_single w]
        · simp
        · intro z _ hzne; simp [Ne.symm hzne]
        · intro hnot; exact absurd hw_mem hnot
      · simp only [Option.some.injEq, exists_eq_left', hEw, ↓reduceIte]
        refine Finset.sum_eq_zero fun z hz => ?_
        have hzE : E z := (Finset.mem_filter.mp hz).2
        have hzw : w ≠ z := fun h => hEw (h ▸ hzE)
        simp [hzw]
  rw [hsum_good, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn_odd : n % 2 = 1 := (Finset.mem_filter.mp hn).2
  have hnn : 0 ≤ oddShellPMF y α n := by
    unfold oddShellPMF
    by_cases hm : n ∈ oddShell y α
    · simp only [hm, ↓reduceIte]
      exact div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    · simp [hm]
  by_cases hEx : ∃ w, passOpt B_x n = some w ∧ E w
  · have hEn : E n := hE_imp n hn_odd hEx
    simp [hEn, hEx]
  · simp only [hEx, ↓reduceIte, sub_zero]
    by_cases hEn : E n <;> simp [hEn, hnn]

private theorem tao_shell_bad_le
    (α c C X₀ : ℝ) (hα : 1 < α) (hc : 0 < c) (hC : 0 < C) (hX₀ : 4 ≤ X₀)
    (hprop : ∀ x : ℝ, X₀ ≤ x →
      passDist ⌊x⌋₊ (oddShellPMF (x ^ α) α) (oddShell (x ^ α) α) none ≤ C * (Real.log x) ^ (-c) ∧
      optTvDist ⌊x⌋₊
        (passDist ⌊x⌋₊ (oddShellPMF (x ^ α) α) (oddShell (x ^ α) α))
        (passDist ⌊x⌋₊ (oddShellPMF (x ^ (α ^ 2)) α) (oddShell (x ^ (α ^ 2)) α)) ≤
        C * (Real.log x) ^ (-c))
    (N₀ : ℕ) (z : ℝ)
    (hN₀_thr : Real.exp (α ^ 3 * max (max (Real.log X₀) 4) (4 / (α - 1))) ≤ (N₀ : ℝ))
    (hz_thr : Real.exp (α ^ 3 * max (max (Real.log X₀) 4) (4 / (α - 1))) ≤ z) :
    (∑ n ∈ oddShell z α, if N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0) ≤
      (α ^ (2 * c) * (C * α ^ c * (1 + (1 - α ^ (-c))⁻¹))) * (Real.log (N₀ : ℝ)) ^ (-c) *
        oddShellWeight z α := by
  have hα_pos : 0 < α := by linarith
  let M_geo : ℝ := 1 + (1 - α ^ (-c))⁻¹
  have hM_geo_pos : 0 < M_geo := by
    have hlt : α ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith)
    have : 0 < (1 - α ^ (-c))⁻¹ := inv_pos.mpr (by linarith)
    linarith
  let L_thr : ℝ := max (max (Real.log X₀) 4) (4 / (α - 1))
  have hL_thr_ge4 : 4 ≤ L_thr := le_trans (le_max_right _ _) (le_max_left _ _)
  let N_thr : ℝ := Real.exp (α ^ 3 * L_thr)
  have hN_thr_ge4 : 4 ≤ N_thr := by
    have h1 : 4 ≤ α ^ 3 * L_thr := by have ha3 : 1 ≤ α ^ 3 := one_le_pow₀ hα.le; nlinarith
    have hlt := Real.add_one_lt_exp (by linarith : α ^ 3 * L_thr ≠ 0)
    dsimp [N_thr]; linarith
  let C_shell : ℝ := C * α ^ c * M_geo
  have hC_shell_pos : 0 < C_shell := by positivity
  have hz_pos : 0 < z := by linarith
  have hN₀_pos : 0 < (N₀ : ℝ) := by linarith
  have hN₀_gt1 : 1 < (N₀ : ℝ) := by linarith
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos hN₀_gt1
  have hgap_z : ⌈z⌉₊ + 2 ≤ ⌈z ^ α⌉₊ := by
    have hlogz : 4 / (α - 1) ≤ Real.log z := by
      have h1 : α ^ 3 * L_thr ≤ Real.log z := by
        simpa [N_thr, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hz_thr
      have ha3 : 1 ≤ α ^ 3 := one_le_pow₀ hα.le
      have hgapL : 4 / (α - 1) ≤ L_thr := le_max_right _ _
      nlinarith [show 0 ≤ 4 / (α - 1) by positivity]
    exact oddShell_gap_of_log_ge hα (by linarith) hlogz
  have hwz_pos : 0 < oddShellWeight z α := oddShellWeight_pos (by linarith) hgap_z
  rcases le_or_gt (z ^ α) (N₀ : ℝ) with hz_le | hN₀_lt
  · have hzero : (∑ n ∈ oddShell z α, if N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn_lt : n < ⌈z ^ α⌉₊ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
      have hceil_le : ⌈z ^ α⌉₊ ≤ N₀ := Nat.ceil_le.mpr hz_le
      have hmin : syracuseMin n ≤ N₀ := le_trans (syracuseMin_le_self n) (by omega)
      simp [not_lt.mpr hmin]
    rw [hzero]; positivity
  · have hJ_ex : ∃ J : ℕ, z ^ (α ^ (-(J : ℝ))) < (N₀ : ℝ) := by
      have hexp : ∃ J : ℕ, Real.log z < (α : ℝ) ^ (J : ℝ) * Real.log (N₀ : ℝ) := by
        let K : ℕ := Nat.ceil ((Real.log z / Real.log (N₀ : ℝ)) / (α - 1)) + 1
        refine ⟨K, ?_⟩
        have hK_gt : (Real.log z / Real.log (N₀ : ℝ)) / (α - 1) < (K : ℝ) := by
          have := Nat.le_ceil ((Real.log z / Real.log (N₀ : ℝ)) / (α - 1))
          dsimp [K]; push_cast; linarith
        have hαK := one_add_mul_le_rpow_nat' α hα K
        have ha_pos : 0 < α - 1 := by linarith
        have h1 : Real.log z / Real.log (N₀ : ℝ) < (K : ℝ) * (α - 1) := by
          calc Real.log z / Real.log (N₀ : ℝ)
              = ((Real.log z / Real.log (N₀ : ℝ)) / (α - 1)) * (α - 1) := by field_simp [ha_pos.ne']
            _ < (K : ℝ) * (α - 1) := mul_lt_mul_of_pos_right hK_gt ha_pos
        exact (div_lt_iff₀ hlogN₀_pos).mp (by linarith)
      obtain ⟨J, hJ⟩ := hexp
      refine ⟨J, ?_⟩
      rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hz_pos _) hN₀_pos, Real.log_rpow hz_pos]
      have haJ_pos : 0 < α ^ (J : ℝ) := Real.rpow_pos_of_pos hα_pos _
      rw [Real.rpow_neg hα_pos.le, ← div_eq_inv_mul, div_lt_iff₀ haJ_pos]
      simpa [mul_comm] using hJ
    let J₀ : ℕ := Nat.find hJ_ex
    let y₀ : ℝ := z ^ (α ^ (-((J₀ + 1 : ℕ) : ℝ)))
    have hy₀_pos : 0 < y₀ := Real.rpow_pos_of_pos hz_pos _
    have hlog_y₀_eq : Real.log y₀ = α ^ (-((J₀ + 1 : ℕ) : ℝ)) * Real.log z := by
      dsimp [y₀]; exact Real.log_rpow hz_pos _
    have hlogN₀_ge : α ^ 3 * L_thr ≤ Real.log (N₀ : ℝ) := by
      simpa [N_thr, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hN₀_thr
    have hlogN₀_le_y₀2 : Real.log (N₀ : ℝ) ≤ α ^ 2 * Real.log y₀ := by
      rcases Nat.eq_zero_or_pos J₀ with hJ0 | hJ_pos
      · have hy2_eq : y₀ ^ (α ^ 2) = z ^ α := by
          have hy0' : y₀ = z ^ (α ^ (-1 : ℝ)) := by simp [y₀, hJ0]
          rw [hy0', rpow_step_alpha_sq hα z hz_pos]
          congr 2; norm_num
        have hlt : (N₀ : ℝ) < y₀ ^ (α ^ 2) := hy2_eq ▸ hN₀_lt
        have h1 := Real.log_le_log hN₀_pos hlt.le
        rwa [Real.log_rpow hy₀_pos] at h1
      · have hmin := Nat.find_min hJ_ex (show J₀ - 1 < J₀ by omega)
        have hgeN₀ : (N₀ : ℝ) ≤ z ^ (α ^ (-((J₀ - 1 : ℕ) : ℝ))) := le_of_not_gt hmin
        have hy2_eq : α ^ 2 * Real.log y₀ = α ^ (-((J₀ - 1 : ℕ) : ℝ)) * Real.log z := by
          rw [hlog_y₀_eq, ← mul_assoc]
          congr 1
          have hexp : α ^ (-((J₀ - 1 : ℕ) : ℝ)) = α ^ (2 : ℝ) * α ^ (-((J₀ + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hα_pos]
            congr 1
            have hJ1 : ((J₀ - 1 : ℕ) : ℝ) + 2 = ((J₀ + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show J₀ - 1 + 2 = J₀ + 1 by omega)
            linarith
          rw [Real.rpow_two α] at hexp
          exact hexp.symm
        have h1 := Real.log_le_log hN₀_pos hgeN₀
        rw [Real.log_rpow hz_pos, ← hy2_eq] at h1
        exact h1
    have hlog_w0_ge : α * L_thr ≤ Real.log y₀ := by
      have ha2_pos : 0 < α ^ 2 := by positivity
      have h1 : α ^ 2 * (α * L_thr) ≤ α ^ 2 * Real.log y₀ := by
        have h2 : α ^ 3 * L_thr = α ^ 2 * (α * L_thr) := by ring
        linarith [hlogN₀_ge, hlogN₀_le_y₀2]
      exact le_of_mul_le_mul_left h1 ha2_pos
    have hlog_y₀_ge_thr : L_thr ≤ Real.log y₀ := by
      have hL_nn : 0 ≤ L_thr := by linarith
      nlinarith
    have hy₀_ge_X₀ : X₀ ≤ y₀ := by
      have hlogX : Real.log X₀ ≤ L_thr := le_trans (le_max_left _ _) (le_max_left _ _)
      have hX₀_pos : 0 < X₀ := by linarith
      rw [← Real.exp_log hX₀_pos, ← Real.exp_log hy₀_pos]
      exact Real.exp_le_exp.mpr (le_trans hlogX hlog_y₀_ge_thr)
    have hy₀_gt1 : 1 < y₀ := by linarith
    have hy₀_lt_N₀ : y₀ ^ α < (N₀ : ℝ) := by
      have hsp : y₀ ^ α = z ^ (α ^ (-(J₀ : ℝ))) := by
        rw [rpow_step_alpha hα z hz_pos]
        congr 2; push_cast; ring
      rw [hsp]
      exact Nat.find_spec hJ_ex
    let E_N0 : ℕ → Prop := fun w => w % 2 = 1 ∧ syracuseMin w ≤ N₀
    let x_r : ℕ → ℝ := fun r => y₀ ^ (α ^ (r : ℝ))
    have hx_r_succ : ∀ r : ℕ, (x_r r) ^ α = x_r (r + 1) := fun r => by
      dsimp [x_r]
      rw [rpow_step_alpha hα y₀ hy₀_pos]
      congr 2; push_cast; ring
    have hx_r_sq : ∀ r : ℕ, (x_r r) ^ (α ^ 2) = x_r (r + 2) := fun r => by
      dsimp [x_r]
      rw [rpow_step_alpha_sq hα y₀ hy₀_pos]
      congr 2; push_cast; ring
    have hx_r_ge_y₀ : ∀ r : ℕ, y₀ ≤ x_r r := fun r => by
      have hp1 : 1 ≤ α ^ (r : ℝ) := by rw [Real.rpow_natCast]; exact one_le_pow₀ hα.le
      calc y₀ = y₀ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ y₀ ^ (α ^ (r : ℝ)) := Real.rpow_le_rpow_of_exponent_le hy₀_gt1.le hp1
    have hx_r_ge_X₀ : ∀ r : ℕ, X₀ ≤ x_r r := fun r => le_trans hy₀_ge_X₀ (hx_r_ge_y₀ r)
    let pB_r : ℕ → ℝ := fun r =>
      ∑ w ∈ (Finset.Icc 0 ⌊x_r r⌋₊).filter E_N0,
        passDist ⌊x_r r⌋₊ (oddShellPMF (x_r (r + 1)) α) (oddShell (x_r (r + 1)) α) (some w)
    have hpB0 : 1 - C * (Real.log y₀) ^ (-c) ≤ pB_r 0 := by
      have hx0 : x_r 0 = y₀ := by simp [x_r]
      have hx1 : x_r 1 = y₀ ^ α := by simp [x_r]
      have hgap1 : ⌈y₀ ^ α⌉₊ + 2 ≤ ⌈(y₀ ^ α) ^ α⌉₊ := by
        have hy1_gt2 : 2 ≤ y₀ ^ α := by
          have := hx_r_ge_y₀ 1; simp only [x_r, Real.rpow_one] at this; linarith
        have hlog1 : 4 / (α - 1) ≤ Real.log (y₀ ^ α) := by
          rw [Real.log_rpow hy₀_pos]
          have hgapL : 4 / (α - 1) ≤ L_thr := le_max_right _ _
          nlinarith [show 0 ≤ 4 / (α - 1) by positivity]
        exact oddShell_gap_of_log_ge hα hy1_gt2 hlog1
      have hsum1 := passDist_sum_eq_one_of_pos ⌊y₀⌋₊ (by
        have := hx_r_ge_y₀ 1; simp only [x_r, Real.rpow_one] at this; linarith) hgap1
      have hnone0 := (hprop y₀ hy₀_ge_X₀).1
      have heven_zero : ∀ w ∈ Finset.Icc 0 ⌊y₀⌋₊, ¬ E_N0 w →
          passDist ⌊y₀⌋₊ (oddShellPMF (y₀ ^ α) α) (oddShell (y₀ ^ α) α) (some w) = 0 := by
        intro w hw hnot
        unfold passDist
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn_odd : n % 2 = 1 := (Finset.mem_filter.mp hn).2
        split_ifs with hpw
        · have hw_odd : w % 2 = 1 := passOpt_some_odd hn_odd hpw
          have hw_le : w ≤ ⌊y₀⌋₊ := (Finset.mem_Icc.mp hw).2
          have hy₀_ltN : y₀ < (N₀ : ℝ) := by
            have : y₀ ≤ y₀ ^ α := by
              calc y₀ = y₀ ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ y₀ ^ α := Real.rpow_le_rpow_of_exponent_le hy₀_gt1.le hα.le
            linarith
          have hw_real : (w : ℝ) < (N₀ : ℝ) :=
            lt_of_le_of_lt (le_trans (by exact_mod_cast hw_le) (Nat.floor_le hy₀_pos.le)) hy₀_ltN
          have hw_le_N₀ : syracuseMin w ≤ N₀ :=
            le_trans (syracuseMin_le_self w) (by exact_mod_cast hw_real.le)
          exact absurd ⟨hw_odd, hw_le_N₀⟩ hnot
        · rfl
      have hsplit_E :
          ∑ w ∈ Finset.Icc 0 ⌊y₀⌋₊,
              passDist ⌊y₀⌋₊ (oddShellPMF (y₀ ^ α) α) (oddShell (y₀ ^ α) α) (some w) =
            ∑ w ∈ (Finset.Icc 0 ⌊y₀⌋₊).filter E_N0,
              passDist ⌊y₀⌋₊ (oddShellPMF (y₀ ^ α) α) (oddShell (y₀ ^ α) α) (some w) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 0 ⌊y₀⌋₊) E_N0]
        have h0 : ∑ w ∈ (Finset.Icc 0 ⌊y₀⌋₊).filter (fun w => ¬ E_N0 w),
            passDist ⌊y₀⌋₊ (oddShellPMF (y₀ ^ α) α) (oddShell (y₀ ^ α) α) (some w) = 0 :=
          Finset.sum_eq_zero fun w hw =>
            heven_zero w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2
        linarith
      dsimp [pB_r]
      rw [hx0, hx1, ← hsplit_E]
      linarith [hsum1, hnone0]
    have hpB_step : ∀ r : ℕ,
        pB_r r - C * (Real.log y₀) ^ (-c) * (α ^ (-c)) ^ r ≤ pB_r (r + 1) := by
      intro r
      have hx_le : ⌊x_r r⌋₊ ≤ ⌊x_r (r + 1)⌋₊ := Nat.floor_mono (by
        rw [← hx_r_succ r]
        have h1x : 1 ≤ x_r r := by linarith [hx_r_ge_y₀ r]
        calc x_r r = (x_r r) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (x_r r) ^ α := Real.rpow_le_rpow_of_exponent_le h1x hα.le)
      let P₁ := passDist ⌊x_r r⌋₊ (oddShellPMF (x_r (r + 1)) α) (oddShell (x_r (r + 1)) α)
      let P₂ := passDist ⌊x_r r⌋₊ (oddShellPMF (x_r (r + 2)) α) (oddShell (x_r (r + 2)) α)
      have hP₂_le_pB : ∑ w ∈ (Finset.Icc 0 ⌊x_r r⌋₊).filter E_N0, P₂ (some w) ≤ pB_r (r + 1) := by
        dsimp [pB_r, P₂, passDist]
        rw [Finset.sum_comm]
        have hcomm_r1 :
            ∑ w ∈ (Finset.Icc 0 ⌊x_r (r + 1)⌋₊).filter E_N0,
                ∑ n ∈ oddShell (x_r (r + 2)) α,
                  (if passOpt ⌊x_r (r + 1)⌋₊ n = some w then oddShellPMF (x_r (r + 2)) α n else 0) =
              ∑ n ∈ oddShell (x_r (r + 2)) α,
                ∑ w ∈ (Finset.Icc 0 ⌊x_r (r + 1)⌋₊).filter E_N0,
                  (if passOpt ⌊x_r (r + 1)⌋₊ n = some w then oddShellPMF (x_r (r + 2)) α n else 0) :=
          Finset.sum_comm
        rw [hcomm_r1]
        refine Finset.sum_le_sum fun n hn => ?_
        have hn_odd : n % 2 = 1 := (Finset.mem_filter.mp hn).2
        have hnn : 0 ≤ oddShellPMF (x_r (r + 2)) α n := by
          unfold oddShellPMF
          by_cases hm : n ∈ oddShell (x_r (r + 2)) α
          · simp only [hm, ↓reduceIte]
            exact div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
          · simp [hm]
        cases h1 : passOpt ⌊x_r r⌋₊ n with
        | none =>
          have hL0 : (∑ w ∈ (Finset.Icc 0 ⌊x_r r⌋₊).filter E_N0,
              if none = some w then oddShellPMF (x_r (r + 2)) α n else 0) = 0 := by simp
          rw [hL0]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hnn; exact le_rfl]
        | some w =>
          have hw_le : w ≤ ⌊x_r r⌋₊ := passOpt_some_le h1
          have hbind := passOpt_bind hx_le n
          rw [h1] at hbind
          cases h2 : passOpt ⌊x_r (r + 1)⌋₊ n with
          | none => rw [h2] at hbind; simp at hbind
          | some u =>
            rw [h2, Option.bind_some] at hbind
            have hu_le : u ≤ ⌊x_r (r + 1)⌋₊ := passOpt_some_le h2
            have hu_odd : u % 2 = 1 := passOpt_some_odd hn_odd h2
            have hu_min : syracuseMin u ≤ syracuseMin w := passOpt_some_syracuseMin_le hbind.symm
            by_cases hEw : E_N0 w
            · have hEu : E_N0 u := ⟨hu_odd, le_trans hu_min hEw.2⟩
              have hw_mem : w ∈ (Finset.Icc 0 ⌊x_r r⌋₊).filter E_N0 :=
                Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hw_le⟩, hEw⟩
              have hu_mem : u ∈ (Finset.Icc 0 ⌊x_r (r + 1)⌋₊).filter E_N0 :=
                Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hu_le⟩, hEu⟩
              rw [Finset.sum_eq_single w _ (fun hnot => absurd hw_mem hnot),
                Finset.sum_eq_single u _ (fun hnot => absurd hu_mem hnot)]
              · simp
              · intro z _ hzu; simp [Ne.symm hzu]
              · intro z _ hzw; simp [Ne.symm hzw]
            · have hL0 : (∑ z ∈ (Finset.Icc 0 ⌊x_r r⌋₊).filter E_N0,
                  if some w = some z then oddShellPMF (x_r (r + 2)) α n else 0) = 0 :=
                Finset.sum_eq_zero fun z hz => by
                  have hzw : w ≠ z := fun h => hEw (h ▸ (Finset.mem_filter.mp hz).2)
                  simp [hzw]
              rw [hL0]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hnn; exact le_rfl]
      have htv_sub : pB_r r - ∑ w ∈ (Finset.Icc 0 ⌊x_r r⌋₊).filter E_N0, P₂ (some w) ≤
          optTvDist ⌊x_r r⌋₊ P₁ P₂ := by
        have hsub_eq :
            pB_r r - ∑ w ∈ (Finset.Icc 0 ⌊x_r r⌋₊).filter E_N0, P₂ (some w) =
              ∑ w ∈ (Finset.Icc 0 ⌊x_r r⌋₊).filter E_N0, (P₁ (some w) - P₂ (some w)) := by
          dsimp [pB_r, P₁]; rw [← Finset.sum_sub_distrib]
        rw [hsub_eq]
        refine le_trans (le_abs_self _) (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
        have hsub_tot :
            ∑ w ∈ (Finset.Icc 0 ⌊x_r r⌋₊).filter E_N0, |P₁ (some w) - P₂ (some w)| ≤
              ∑ w ∈ Finset.Icc 0 ⌊x_r r⌋₊, |P₁ (some w) - P₂ (some w)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
        unfold optTvDist
        linarith [abs_nonneg (P₁ none - P₂ none), hsub_tot]
      have hstab_r := (hprop (x_r r) (hx_r_ge_X₀ r)).2
      have hst : optTvDist ⌊x_r r⌋₊ P₁ P₂ ≤ C * (Real.log (x_r r)) ^ (-c) := by
        dsimp [P₁, P₂]; rw [← hx_r_succ r, ← hx_r_sq r]; exact hstab_r
      have hlog_r : Real.log (x_r r) = α ^ (r : ℝ) * Real.log y₀ := by
        dsimp [x_r]; exact Real.log_rpow hy₀_pos _
      have hlog_neg : (Real.log (x_r r)) ^ (-c) = (Real.log y₀) ^ (-c) * (α ^ (-c)) ^ r := by
        have hlogy_pos : 0 < Real.log y₀ := by linarith
        rw [hlog_r, Real.mul_rpow (Real.rpow_nonneg hα_pos.le _) hlogy_pos.le]
        have hpow_comm : (α ^ (r : ℝ)) ^ (-c) = (α ^ (-c)) ^ r := by
          rw [← Real.rpow_mul hα_pos.le, mul_comm (r : ℝ) (-c), Real.rpow_mul hα_pos.le, Real.rpow_natCast]
        rw [hpow_comm, mul_comm]
      have htv_le : optTvDist ⌊x_r r⌋₊ P₁ P₂ ≤ C * (Real.log y₀) ^ (-c) * (α ^ (-c)) ^ r := by
        rw [hlog_neg] at hst; linarith
      linarith [hP₂_le_pB, htv_sub, htv_le]
    have hgeom_sum : ∀ K : ℕ, ∑ r ∈ Finset.range K, (α ^ (-c)) ^ r ≤ (1 - α ^ (-c))⁻¹ := by
      intro K
      have hr_nn : 0 ≤ α ^ (-c) := Real.rpow_nonneg hα_pos.le _
      have hr_lt : α ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith)
      have hts : Summable (fun r : ℕ => (α ^ (-c)) ^ r) := summable_geometric_of_lt_one hr_nn hr_lt
      have hle := hts.sum_le_tsum (Finset.range K) (fun _ _ => pow_nonneg hr_nn _)
      simpa [tsum_geometric_of_lt_one hr_nn hr_lt] using hle
    have hpB_J : 1 - C * M_geo * (Real.log y₀) ^ (-c) ≤ pB_r J₀ := by
      have htel : ∀ K : ℕ,
          pB_r 0 - ∑ r ∈ Finset.range K, C * (Real.log y₀) ^ (-c) * (α ^ (-c)) ^ r ≤ pB_r K := by
        intro K
        induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ]; linarith [ih, hpB_step K]
      have hlogy_pos : 0 < Real.log y₀ := by linarith
      have hpow_nn : 0 ≤ (Real.log y₀) ^ (-c) := Real.rpow_nonneg hlogy_pos.le _
      have hsum_le :
          ∑ r ∈ Finset.range J₀, C * (Real.log y₀) ^ (-c) * (α ^ (-c)) ^ r ≤
            C * (1 - α ^ (-c))⁻¹ * (Real.log y₀) ^ (-c) := by
        calc
          ∑ r ∈ Finset.range J₀, C * (Real.log y₀) ^ (-c) * (α ^ (-c)) ^ r
              = C * (Real.log y₀) ^ (-c) * ∑ r ∈ Finset.range J₀, (α ^ (-c)) ^ r := by
                rw [← Finset.mul_sum]
          _ ≤ C * (Real.log y₀) ^ (-c) * (1 - α ^ (-c))⁻¹ :=
                mul_le_mul_of_nonneg_left (hgeom_sum J₀) (mul_nonneg hC.le hpow_nn)
          _ = C * (1 - α ^ (-c))⁻¹ * (Real.log y₀) ^ (-c) := by ring
      have hM : C * M_geo * (Real.log y₀) ^ (-c) =
          C * (Real.log y₀) ^ (-c) + C * (1 - α ^ (-c))⁻¹ * (Real.log y₀) ^ (-c) := by
        dsimp [M_geo]; ring
      linarith [htel J₀, hpB0, hsum_le, hM]
    have hxJ1 : x_r (J₀ + 1) = z := by
      dsimp [x_r, y₀]
      rw [← Real.rpow_mul hz_pos.le, ← Real.rpow_add hα_pos]
      simp
    have hbad_pmf :
        (∑ n ∈ oddShell z α, if N₀ < syracuseMin n then oddShellPMF z α n else 0) ≤
          C * M_geo * (Real.log y₀) ^ (-c) := by
      have h1 := oddShell_pmf_bad_le_complement (y := z) (α := α) (B_x := ⌊x_r J₀⌋₊) (E := E_N0)
        (fun n hn_odd ⟨w, hpw, hEw⟩ => ⟨hn_odd, le_trans (passOpt_some_syracuseMin_le hpw) hEw.2⟩)
      have hsum1 : ∑ n ∈ oddShell z α, oddShellPMF z α n = 1 := by
        unfold oddShellPMF oddShellWeight
        calc
          ∑ n ∈ oddShell z α, (if n ∈ oddShell z α then (n : ℝ)⁻¹ / ∑ m ∈ oddShell z α, (m : ℝ)⁻¹ else 0)
              = ∑ n ∈ oddShell z α, (n : ℝ)⁻¹ / ∑ m ∈ oddShell z α, (m : ℝ)⁻¹ :=
                Finset.sum_congr rfl fun n hn => by simp [hn]
          _ = (∑ n ∈ oddShell z α, (n : ℝ)⁻¹) / ∑ m ∈ oddShell z α, (m : ℝ)⁻¹ := by
                rw [← Finset.sum_div]
          _ = 1 := div_self hwz_pos.ne'
      have hbad_rew :
          (∑ n ∈ oddShell z α, if N₀ < syracuseMin n then oddShellPMF z α n else 0) ≤
            (∑ n ∈ oddShell z α, if ¬ E_N0 n then oddShellPMF z α n else 0) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn_odd : n % 2 = 1 := (Finset.mem_filter.mp hn).2
        by_cases hgt : N₀ < syracuseMin n
        · have hnotE : ¬ E_N0 n := fun h => by omega
          simp [hgt, hnotE]
        · have hnn : 0 ≤ oddShellPMF z α n := by
            unfold oddShellPMF
            by_cases hm : n ∈ oddShell z α
            · simp only [hm, ↓reduceIte]; exact div_nonneg (by positivity) hwz_pos.le
            · simp [hm]
          by_cases hE : E_N0 n <;> simp [hgt, hE, hnn]
      have hpB_eq : pB_r J₀ =
          ∑ w ∈ (Finset.Icc 0 ⌊x_r J₀⌋₊).filter E_N0,
            passDist ⌊x_r J₀⌋₊ (oddShellPMF z α) (oddShell z α) (some w) := by
        dsimp [pB_r]; rw [hxJ1]
      linarith [h1, hsum1, hbad_rew, hpB_J, hpB_eq]
    have hlogy_neg : (Real.log y₀) ^ (-c) ≤ α ^ (2 * c) * (Real.log (N₀ : ℝ)) ^ (-c) := by
      have hlogy_pos : 0 < Real.log y₀ := by linarith
      have hdiv : Real.log (N₀ : ℝ) / α ^ 2 ≤ Real.log y₀ := by
        have ha2 : 0 < α ^ 2 := by positivity
        exact (div_le_iff₀ ha2).mpr (by linarith [hlogN₀_le_y₀2])
      have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < Real.log (N₀ : ℝ) / α ^ 2) hdiv
        (by linarith : (-c : ℝ) ≤ 0)
      have hsplit : (Real.log (N₀ : ℝ) / α ^ 2) ^ (-c) =
          (Real.log (N₀ : ℝ)) ^ (-c) * α ^ (2 * c) := by
        rw [div_eq_mul_inv, Real.mul_rpow hlogN₀_pos.le (by positivity)]
        congr 1
        rw [← Real.rpow_neg_one (α ^ 2), ← Real.rpow_natCast α 2,
          ← Real.rpow_mul hα_pos.le, ← Real.rpow_mul hα_pos.le]
        congr 1; push_cast; ring
      linarith [hrpow, hsplit]
    have hmul := mul_le_mul_of_nonneg_right hbad_pmf hwz_pos.le
    have hLHS :
        (∑ n ∈ oddShell z α, if N₀ < syracuseMin n then oddShellPMF z α n else 0) * oddShellWeight z α =
          ∑ n ∈ oddShell z α, if N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      unfold oddShellPMF
      by_cases hgt : N₀ < syracuseMin n
      · simp [hgt, hn, hwz_pos.ne']
      · simp [hgt]
    have hRHS_step :
        C * M_geo * (Real.log y₀) ^ (-c) * oddShellWeight z α ≤
          (α ^ (2 * c) * C_shell) * (Real.log (N₀ : ℝ)) ^ (-c) * oddShellWeight z α := by
      have hCM_nn : 0 ≤ C * M_geo := mul_nonneg hC.le hM_geo_pos.le
      have h1 : C * M_geo * (Real.log y₀) ^ (-c) ≤ C * M_geo * (α ^ (2 * c) * (Real.log (N₀ : ℝ)) ^ (-c)) :=
        mul_le_mul_of_nonneg_left hlogy_neg hCM_nn
      have hαc : 1 ≤ α ^ c := by
        rw [← Real.rpow_zero α]
        exact Real.rpow_le_rpow_of_exponent_le hα.le hc.le
      have hle_shell : C * M_geo ≤ C_shell := by
        dsimp [C_shell]
        nlinarith [mul_nonneg hC.le hM_geo_pos.le]
      have hpow_nn : 0 ≤ α ^ (2 * c) * (Real.log (N₀ : ℝ)) ^ (-c) := by positivity
      calc
        C * M_geo * (Real.log y₀) ^ (-c) * oddShellWeight z α
            ≤ (C * M_geo * (α ^ (2 * c) * (Real.log (N₀ : ℝ)) ^ (-c))) * oddShellWeight z α :=
              mul_le_mul_of_nonneg_right h1 hwz_pos.le
        _ ≤ (C_shell * (α ^ (2 * c) * (Real.log (N₀ : ℝ)) ^ (-c))) * oddShellWeight z α :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_shell hpow_nn) hwz_pos.le
        _ = (α ^ (2 * c) * C_shell) * (Real.log (N₀ : ℝ)) ^ (-c) * oddShellWeight z α := by ring
    linarith

/-- **Tao (2022), Theorem 3.1 (`main-alt`, Syracuse formulation):**
    Unconditional quantitative bound from `syracuse_first_passage_stabilization` (Proposition 1.11):
    there exist `c > 0`, `C > 0` such that for all `N₀ ≥ 2` and `x ≥ 2`,
    `(logWeight (fun N => N % 2 = 1 ∧ N₀ < syracuseMin N) x : ℝ) / Real.log x ≤ C / (Real.log N₀) ^ c`. -/
theorem tao_theorem_3_1_syracuse :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      (logWeight (fun N => N % 2 = 1 ∧ N₀ < syracuseMin N) x : ℝ) / Real.log (x : ℝ) ≤
        C / (Real.log (N₀ : ℝ)) ^ c := by
  obtain ⟨α, c, C, X₀, hα, hc, hC, hX₀, hprop⟩ := syracuse_first_passage_stabilization
  have hα_pos : 0 < α := by linarith
  let M_geo : ℝ := 1 + (1 - α ^ (-c))⁻¹
  have hM_geo_pos : 0 < M_geo := by
    have hlt : α ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith)
    have : 0 < (1 - α ^ (-c))⁻¹ := inv_pos.mpr (by linarith)
    linarith
  let L_thr : ℝ := max (max (Real.log X₀) 4) (4 / (α - 1))
  have hL_thr_ge4 : 4 ≤ L_thr := le_trans (le_max_right _ _) (le_max_left _ _)
  let N_thr : ℝ := Real.exp (α ^ 3 * L_thr)
  have hN_thr_ge4 : 4 ≤ N_thr := by
    have h1 : 4 ≤ α ^ 3 * L_thr := by have ha3 : 1 ≤ α ^ 3 := one_le_pow₀ hα.le; nlinarith
    have hlt := Real.add_one_lt_exp (by linarith : α ^ 3 * L_thr ≠ 0)
    dsimp [N_thr]; linarith
  let C_shell : ℝ := C * α ^ c * M_geo
  have hC_shell_pos : 0 < C_shell := by positivity
  have hshell_bound : ∀ (N₀ : ℕ) (z : ℝ), N_thr ≤ (N₀ : ℝ) → N_thr ≤ z →
      (∑ n ∈ oddShell z α, if N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0) ≤
        (α ^ (2 * c) * C_shell) * (Real.log (N₀ : ℝ)) ^ (-c) * oddShellWeight z α :=
    fun N₀ z hN₀ hz => tao_shell_bad_le α c C X₀ hα hc hC hX₀ hprop N₀ z hN₀ hz
  let C_syr_big : ℝ := (α ^ (2 * c) * C_shell) * (1 + α)
  let C_small : ℝ := (Real.log N_thr) ^ c * (2 / Real.log 2 + 1)
  have hC_syr_pos : 0 < C_syr_big := by dsimp [C_syr_big]; positivity
  have hC_small_pos : 0 < C_small := by
    have h1 : 1 < N_thr := by linarith
    have h2 : 0 < Real.log N_thr := Real.log_pos h1
    have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [C_small]; positivity
  let C_tot : ℝ := max C_syr_big C_small
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le hC_syr_pos (le_max_left _ _)
  refine ⟨c, C_tot, hc, hC_tot_pos, fun N₀ x hN₀ hx => ?_⟩
  have hx_ge2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hN₀_ge2 : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by linarith)
  have hBad : (logWeight (fun N => N % 2 = 1 ∧ N₀ < syracuseMin N) x : ℝ) / Real.log (x : ℝ) ≤
      (if N_thr ≤ (N₀ : ℝ) then C_syr_big else C_small) / (Real.log (N₀ : ℝ)) ^ c := by
    by_cases hN₀_big : N_thr ≤ (N₀ : ℝ)
    · rw [if_pos hN₀_big]
      rcases le_or_gt x N₀ with hxN₀ | hN₀x
      · have hzero : (logWeight (fun N => N % 2 = 1 ∧ N₀ < syracuseMin N) x : ℝ) = 0 := by
          unfold logWeight
          rw [Rat.cast_sum]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi_lt : i + 1 ≤ x := Finset.mem_range.mp hi
          have hmin : syracuseMin (i + 1) ≤ N₀ := le_trans (syracuseMin_le_self (i + 1)) (by omega)
          simp [not_lt.mpr hmin]
        rw [hzero, zero_div]
        positivity
      · -- N₀ < x and N_thr ≤ N₀. Cover `[N₀ + 1, x + 1)` by shells `[z_k, z_k^α)` starting at `z_0 = N₀`!
        have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by linarith
        have hN₀_gt1 : (1 : ℝ) < (N₀ : ℝ) := by linarith
        have hex_K : ∃ K : ℕ, (x : ℝ) < (N₀ : ℝ) ^ (α ^ (K + 1 : ℕ)) := by
          let M_k : ℕ := Nat.ceil ((Real.log (x : ℝ) / Real.log (N₀ : ℝ)) / (α - 1)) + 1
          refine ⟨M_k, ?_⟩
          have h1 : Real.log (x : ℝ) / Real.log (N₀ : ℝ) < (M_k : ℝ) * (α - 1) := by
            have ha_pos : 0 < α - 1 := by linarith
            have hce := Nat.le_ceil ((Real.log (x : ℝ) / Real.log (N₀ : ℝ)) / (α - 1))
            dsimp [M_k]; push_cast
            calc Real.log (x : ℝ) / Real.log (N₀ : ℝ)
                = ((Real.log (x : ℝ) / Real.log (N₀ : ℝ)) / (α - 1)) * (α - 1) := by field_simp [ha_pos.ne']
              _ < ((Nat.ceil ((Real.log (x : ℝ) / Real.log (N₀ : ℝ)) / (α - 1)) : ℝ) + 1) * (α - 1) :=
                    mul_lt_mul_of_pos_right (by linarith) ha_pos
          have h2 := one_add_mul_le_rpow_nat' α hα (M_k + 1)
          have hlt : Real.log (x : ℝ) / Real.log (N₀ : ℝ) < α ^ (M_k + 1 : ℕ) := by
            rw [Real.rpow_natCast] at h2
            push_cast at h2
            linarith
          have hlog_lt : Real.log (x : ℝ) < Real.log ((N₀ : ℝ) ^ (α ^ (M_k + 1 : ℕ))) := by
            rw [Real.log_rpow hN₀_pos]
            exact (div_lt_iff₀ hlogN₀_pos).mp hlt
          exact (Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos hN₀_pos _)).mp hlog_lt
        let K : ℕ := Nat.find hex_K
        let z_k : ℕ → ℝ := fun k => (N₀ : ℝ) ^ (α ^ (k : ℕ))
        have hz_k_ge : ∀ k : ℕ, N_thr ≤ z_k k := fun k => by
          refine le_trans hN₀_big ?_
          dsimp [z_k]
          calc (N₀ : ℝ) = (N₀ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (N₀ : ℝ) ^ (α ^ (k : ℕ)) := Real.rpow_le_rpow_of_exponent_le hN₀_gt1.le (one_le_pow₀ hα.le)
        have hz_k_succ : ∀ k : ℕ, (z_k k) ^ α = z_k (k + 1) := fun k => by
          dsimp [z_k]
          rw [← Real.rpow_mul hN₀_pos.le, pow_succ]
        have hz_k_mono : ∀ k : ℕ, z_k k ≤ z_k (k + 1) := fun k => by
          rw [← hz_k_succ k]
          have hzk_ge4 : 4 ≤ z_k k := le_trans hN_thr_ge4 (hz_k_ge k)
          have hgt1 : 1 ≤ z_k k := by linarith
          calc z_k k = (z_k k) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (z_k k) ^ α := Real.rpow_le_rpow_of_exponent_le hgt1 hα.le
        have hceil_mono : ∀ k : ℕ, ⌈z_k k⌉₊ ≤ ⌈z_k (k + 1)⌉₊ := fun k =>
          Nat.ceil_mono (hz_k_mono k)
        have hx_le_zK : (x : ℝ) < z_k (K + 1) := Nat.find_spec hex_K
        have hzK_le_x : z_k K ≤ (x : ℝ) := by
          rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
          · simp only [z_k, hK0, pow_zero, Real.rpow_one]
            exact_mod_cast (le_of_lt hN₀x)
          · have hmin := Nat.find_min hex_K (show K - 1 < K by omega)
            have hk1 : K - 1 + 1 = K := by omega
            rw [hk1] at hmin
            exact not_lt.mp hmin
        have hlw_le :
            (logWeight (fun N => N % 2 = 1 ∧ N₀ < syracuseMin N) x : ℝ) ≤
              ∑ k ∈ Finset.range (K + 1),
                ∑ n ∈ oddShell (z_k k) α, if N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0 := by
          have hre :
              (logWeight (fun N => N % 2 = 1 ∧ N₀ < syracuseMin N) x : ℝ) =
                ∑ n ∈ Finset.Ico 1 (x + 1),
                  if n % 2 = 1 ∧ N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0 := by
            unfold logWeight
            rw [Rat.cast_sum]
            have hcon :
                ∑ i ∈ Finset.range x,
                    ((if (i + 1) % 2 = 1 ∧ N₀ < syracuseMin (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0 : ℚ) : ℝ) =
                  ∑ i ∈ Finset.range x,
                    if (i + 1) % 2 = 1 ∧ N₀ < syracuseMin (i + 1) then ((i + 1 : ℕ) : ℝ)⁻¹ else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h : (i + 1) % 2 = 1 ∧ N₀ < syracuseMin (i + 1) <;> simp [h]
            rw [hcon]
            refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
            · intro i hi; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
            · intro _ _ _ _ h; omega
            · intro n hn; have := Finset.mem_Ico.mp hn; exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
          have hsub :
              (∑ n ∈ Finset.Ico 1 (x + 1),
                  if n % 2 = 1 ∧ N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0) ≤
                ∑ n ∈ Finset.Ico ⌈z_k 0⌉₊ ⌈z_k (K + 1)⌉₊,
                  if n % 2 = 1 ∧ N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0 := by
            have h0_eq : ⌈z_k 0⌉₊ = N₀ := by simp [z_k]
            have hK1_lt : x + 1 ≤ ⌈z_k (K + 1)⌉₊ := by
              have : (x : ℝ) < (⌈z_k (K + 1)⌉₊ : ℝ) := lt_of_lt_of_le hx_le_zK (Nat.le_ceil _)
              exact_mod_cast this
            have hsplit_ico :
                ∑ n ∈ Finset.Ico 1 (x + 1), (if n % 2 = 1 ∧ N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0) =
                  (∑ n ∈ Finset.Ico 1 N₀, (if n % 2 = 1 ∧ N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0)) +
                    ∑ n ∈ Finset.Ico N₀ (x + 1),
                      (if n % 2 = 1 ∧ N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0) :=
              (Finset.sum_Ico_consecutive _ (by omega : 1 ≤ N₀) (by omega : N₀ ≤ x + 1)).symm
            have hpref0 :
                (∑ n ∈ Finset.Ico 1 N₀, if n % 2 = 1 ∧ N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0) = 0 :=
              Finset.sum_eq_zero fun n hn => by
                have hn_lt : n < N₀ := (Finset.mem_Ico.mp hn).2
                have hm : syracuseMin n ≤ N₀ := le_trans (syracuseMin_le_self n) hn_lt.le
                simp [not_lt.mpr hm]
            rw [hsplit_ico, hpref0, zero_add, h0_eq]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hK1_lt)
              fun _ _ _ => by split_ifs <;> positivity
          have hblock :
              (∑ k ∈ Finset.range (K + 1),
                  ∑ n ∈ Finset.Ico ⌈z_k k⌉₊ ⌈z_k (k + 1)⌉₊,
                    if n % 2 = 1 ∧ N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0) =
                ∑ n ∈ Finset.Ico ⌈z_k 0⌉₊ ⌈z_k (K + 1)⌉₊,
                  if n % 2 = 1 ∧ N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0 := by
            clear hre hsub hx_le_zK hzK_le_x
            induction (K + 1) with
            | zero => simp
            | succ M ih =>
              rw [Finset.sum_range_succ, ih]
              have hle0 : ⌈z_k 0⌉₊ ≤ ⌈z_k M⌉₊ := by
                clear ih
                induction M with
                | zero => exact le_rfl
                | succ M ihm => exact le_trans ihm (hceil_mono M)
              exact Finset.sum_Ico_consecutive _ hle0 (hceil_mono M)
          have hfilt : ∀ k : ℕ,
              (∑ n ∈ Finset.Ico ⌈z_k k⌉₊ ⌈z_k (k + 1)⌉₊,
                  if n % 2 = 1 ∧ N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0) =
                ∑ n ∈ oddShell (z_k k) α, if N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0 := by
            intro k
            unfold oddShell
            rw [hz_k_succ k, Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => ?_
            by_cases ho : n % 2 = 1 <;> by_cases hgt : N₀ < syracuseMin n <;> simp [ho, hgt]
          calc
            (logWeight (fun N => N % 2 = 1 ∧ N₀ < syracuseMin N) x : ℝ)
                = ∑ n ∈ Finset.Ico 1 (x + 1),
                    if n % 2 = 1 ∧ N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0 := hre
            _ ≤ ∑ n ∈ Finset.Ico ⌈z_k 0⌉₊ ⌈z_k (K + 1)⌉₊,
                    if n % 2 = 1 ∧ N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0 := hsub
            _ = ∑ k ∈ Finset.range (K + 1),
                    ∑ n ∈ Finset.Ico ⌈z_k k⌉₊ ⌈z_k (k + 1)⌉₊,
                      if n % 2 = 1 ∧ N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0 := hblock.symm
            _ = ∑ k ∈ Finset.range (K + 1),
                    ∑ n ∈ oddShell (z_k k) α, if N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0 :=
                  Finset.sum_congr rfl fun k _ => hfilt k
        have hsum_shells :
            (∑ k ∈ Finset.range (K + 1),
                ∑ n ∈ oddShell (z_k k) α, if N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0) ≤
              (α ^ (2 * c) * C_shell) * (Real.log (N₀ : ℝ)) ^ (-c) *
                (harmonic ⌈z_k (K + 1)⌉₊ : ℝ) := by
          have hw_sum :
              (∑ k ∈ Finset.range (K + 1), oddShellWeight (z_k k) α) ≤
                (harmonic ⌈z_k (K + 1)⌉₊ : ℝ) := by
            have hshell_le : ∀ k : ℕ, oddShellWeight (z_k k) α ≤
                ∑ n ∈ Finset.Ico ⌈z_k k⌉₊ ⌈z_k (k + 1)⌉₊, (n : ℝ)⁻¹ := fun k => by
              dsimp [oddShellWeight, oddShell]; rw [hz_k_succ k]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
            have hblock_all :
                (∑ k ∈ Finset.range (K + 1), ∑ n ∈ Finset.Ico ⌈z_k k⌉₊ ⌈z_k (k + 1)⌉₊, (n : ℝ)⁻¹) =
                  ∑ n ∈ Finset.Ico ⌈z_k 0⌉₊ ⌈z_k (K + 1)⌉₊, (n : ℝ)⁻¹ := by
              clear hshell_le hlw_le
              induction (K + 1) with
              | zero => simp
              | succ M ih =>
                rw [Finset.sum_range_succ, ih]
                have hle0 : ⌈z_k 0⌉₊ ≤ ⌈z_k M⌉₊ := by
                  clear ih
                  induction M with
                  | zero => exact le_rfl
                  | succ M ihm => exact le_trans ihm (hceil_mono M)
                exact Finset.sum_Ico_consecutive _ hle0 (hceil_mono M)
            have h0_ge1 : 1 ≤ ⌈z_k 0⌉₊ := by simp [z_k]; omega
            calc
              ∑ k ∈ Finset.range (K + 1), oddShellWeight (z_k k) α
                  ≤ ∑ k ∈ Finset.range (K + 1), ∑ n ∈ Finset.Ico ⌈z_k k⌉₊ ⌈z_k (k + 1)⌉₊, (n : ℝ)⁻¹ :=
                    Finset.sum_le_sum fun k _ => hshell_le k
              _ = ∑ n ∈ Finset.Ico ⌈z_k 0⌉₊ ⌈z_k (K + 1)⌉₊, (n : ℝ)⁻¹ := hblock_all
              _ ≤ ∑ n ∈ Finset.Ico 1 (⌈z_k (K + 1)⌉₊ + 1), (n : ℝ)⁻¹ :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h0_ge1 (by omega))
                      fun _ _ _ => by positivity
              _ = (harmonic ⌈z_k (K + 1)⌉₊ : ℝ) := by
                    rw [← logWeight_true ⌈z_k (K + 1)⌉₊]
                    unfold logWeight; push_cast
                    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
                    · intro n hn; have := Finset.mem_Ico.mp hn; exact Finset.mem_range.mpr (by omega)
                    · intro n₁ hn₁ n₂ hn₂ h
                      have h1 := (Finset.mem_Ico.mp hn₁).1
                      have h2 := (Finset.mem_Ico.mp hn₂).1
                      omega
                    · intro i hi; have := Finset.mem_range.mp hi; exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                    · intro n hn
                      have h1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
                      congr 2
                      exact_mod_cast (Nat.sub_add_cancel h1).symm
          have hbound_k : ∀ k : ℕ,
              (∑ n ∈ oddShell (z_k k) α, if N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0) ≤
                (α ^ (2 * c) * C_shell) * (Real.log (N₀ : ℝ)) ^ (-c) * oddShellWeight (z_k k) α :=
            fun k => hshell_bound N₀ (z_k k) hN₀_big (hz_k_ge k)
          calc
            (∑ k ∈ Finset.range (K + 1),
                ∑ n ∈ oddShell (z_k k) α, if N₀ < syracuseMin n then (n : ℝ)⁻¹ else 0)
                ≤ ∑ k ∈ Finset.range (K + 1),
                    (α ^ (2 * c) * C_shell) * (Real.log (N₀ : ℝ)) ^ (-c) * oddShellWeight (z_k k) α :=
                  Finset.sum_le_sum fun k _ => hbound_k k
            _ = (α ^ (2 * c) * C_shell) * (Real.log (N₀ : ℝ)) ^ (-c) *
                  ∑ k ∈ Finset.range (K + 1), oddShellWeight (z_k k) α := by rw [← Finset.mul_sum]
            _ ≤ (α ^ (2 * c) * C_shell) * (Real.log (N₀ : ℝ)) ^ (-c) * (harmonic ⌈z_k (K + 1)⌉₊ : ℝ) :=
                  mul_le_mul_of_nonneg_left hw_sum (by positivity)
        have hharm_le : (harmonic ⌈z_k (K + 1)⌉₊ : ℝ) ≤ (1 + α) * Real.log (x : ℝ) := by
          have h1 := harmonic_le_one_add_log ⌈z_k (K + 1)⌉₊
          have hzK_ge4 : 4 ≤ z_k K := le_trans hN_thr_ge4 (hz_k_ge K)
          have hzK1_ge4 : 4 ≤ z_k (K + 1) := le_trans hN_thr_ge4 (hz_k_ge (K + 1))
          have hzK_pos : 0 < z_k K := by linarith
          have hc_pos : (0 : ℝ) < (⌈z_k (K + 1)⌉₊ : ℝ) := by
            have := Nat.le_ceil (z_k (K + 1)); linarith
          have hc_lt : (⌈z_k (K + 1)⌉₊ : ℝ) ≤ 2 * z_k (K + 1) := by
            have := Nat.ceil_lt_add_one (by linarith : 0 ≤ z_k (K + 1)); linarith
          have hlog_c : Real.log (⌈z_k (K + 1)⌉₊ : ℝ) ≤ Real.log 2 + Real.log (z_k (K + 1)) := by
            calc Real.log (⌈z_k (K + 1)⌉₊ : ℝ) ≤ Real.log (2 * z_k (K + 1)) := Real.log_le_log hc_pos hc_lt
              _ = Real.log 2 + Real.log (z_k (K + 1)) := Real.log_mul (by norm_num) (by linarith)
          have hlog2_le1 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          have hlog_zK1 : Real.log (z_k (K + 1)) ≤ α * Real.log (x : ℝ) := by
            rw [← hz_k_succ K, Real.log_rpow hzK_pos]
            exact mul_le_mul_of_nonneg_left (Real.log_le_log hzK_pos hzK_le_x) hα_pos.le
          have hlogx_ge2 : Real.log 2 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) hx_ge2
          have hlogN_ge_3 : 4 ≤ Real.log (N₀ : ℝ) := by
            have h1 := Real.log_le_log (Real.exp_pos _) hN₀_big
            rw [Real.log_exp] at h1
            have ha3 : 1 ≤ α ^ 3 := one_le_pow₀ hα.le
            nlinarith
          have hlogx_ge4 : 4 ≤ Real.log (x : ℝ) := le_trans hlogN_ge_3 (Real.log_le_log hN₀_pos (by exact_mod_cast hN₀x.le))
          linarith
        have htot :
            (logWeight (fun N => N % 2 = 1 ∧ N₀ < syracuseMin N) x : ℝ) ≤
              C_syr_big * (Real.log (N₀ : ℝ)) ^ (-c) * Real.log (x : ℝ) := by
          have hcoeff_nn : 0 ≤ (α ^ (2 * c) * C_shell) * (Real.log (N₀ : ℝ)) ^ (-c) := by positivity
          calc
            (logWeight (fun N => N % 2 = 1 ∧ N₀ < syracuseMin N) x : ℝ)
                ≤ (α ^ (2 * c) * C_shell) * (Real.log (N₀ : ℝ)) ^ (-c) * (harmonic ⌈z_k (K + 1)⌉₊ : ℝ) :=
                  le_trans hlw_le hsum_shells
            _ ≤ (α ^ (2 * c) * C_shell) * (Real.log (N₀ : ℝ)) ^ (-c) * ((1 + α) * Real.log (x : ℝ)) :=
                  mul_le_mul_of_nonneg_left hharm_le hcoeff_nn
            _ = C_syr_big * (Real.log (N₀ : ℝ)) ^ (-c) * Real.log (x : ℝ) := by dsimp [C_syr_big]; ring
        rw [div_le_iff₀ hlogx_pos]
        calc
          (logWeight (fun N => N % 2 = 1 ∧ N₀ < syracuseMin N) x : ℝ)
              ≤ C_syr_big * (Real.log (N₀ : ℝ)) ^ (-c) * Real.log (x : ℝ) := htot
          _ = C_syr_big / (Real.log (N₀ : ℝ)) ^ c * Real.log (x : ℝ) := by
                rw [Real.rpow_neg hlogN₀_pos.le, div_eq_mul_inv]
    · simp only [hN₀_big, ↓reduceIte]
      have hN₀_lt : (N₀ : ℝ) < N_thr := lt_of_not_ge hN₀_big
      have hlw_le_h : (logWeight (fun N => N % 2 = 1 ∧ N₀ < syracuseMin N) x : ℝ) ≤ (harmonic x : ℝ) := by
        exact_mod_cast logWeight_le_harmonic _ x
      have h1 := harmonic_le_one_add_log x
      have hlogx_ge2 : Real.log 2 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) hx_ge2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hdiv_hx : (harmonic x : ℝ) / Real.log (x : ℝ) ≤ 2 / Real.log 2 + 1 := by
        rw [div_le_iff₀ hlogx_pos]
        have h1div : (1 : ℝ) ≤ (Real.log (x : ℝ) / Real.log 2) := (one_le_div hlog2_pos).mpr hlogx_ge2
        have : (1 : ℝ) + Real.log (x : ℝ) ≤ (2 / Real.log 2 + 1) * Real.log (x : ℝ) := by
          have : (2 / Real.log 2) * Real.log (x : ℝ) = 2 * (Real.log (x : ℝ) / Real.log 2) := by ring
          linarith
        linarith
      have hlogN₀_pow : (Real.log (N₀ : ℝ)) ^ c ≤ (Real.log N_thr) ^ c :=
        Real.rpow_le_rpow hlogN₀_pos.le (Real.log_le_log (by linarith) hN₀_lt.le) hc.le
      have hdiv_le_C : 2 / Real.log 2 + 1 ≤ C_small / (Real.log (N₀ : ℝ)) ^ c := by
        have hCpow : 0 < (Real.log (N₀ : ℝ)) ^ c := Real.rpow_pos_of_pos hlogN₀_pos c
        rw [le_div_iff₀ hCpow]
        dsimp [C_small]
        have hpos2 : 0 ≤ 2 / Real.log 2 + 1 := by positivity
        calc
          (2 / Real.log 2 + 1) * (Real.log (N₀ : ℝ)) ^ c
              ≤ (2 / Real.log 2 + 1) * (Real.log N_thr) ^ c := mul_le_mul_of_nonneg_left hlogN₀_pow hpos2
          _ = (Real.log N_thr) ^ c * (2 / Real.log 2 + 1) := by ring
      calc
        (logWeight (fun N => N % 2 = 1 ∧ N₀ < syracuseMin N) x : ℝ) / Real.log (x : ℝ)
            ≤ (harmonic x : ℝ) / Real.log (x : ℝ) := div_le_div_of_nonneg_right hlw_le_h hlogx_pos.le
        _ ≤ 2 / Real.log 2 + 1 := hdiv_hx
        _ ≤ C_small / (Real.log (N₀ : ℝ)) ^ c := hdiv_le_C
  have hmax : (if N_thr ≤ (N₀ : ℝ) then C_syr_big else C_small) ≤ C_tot := by
    dsimp [C_tot]
    split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  exact le_trans hBad (div_le_div_of_nonneg_right hmax (Real.rpow_nonneg hlogN₀_pos.le _))

private theorem nat_lt_two_pow_succ_self' (a : ℕ) : a < 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ]; omega

private theorem inv_two_pow_geom_sum_le_two' (N : ℕ) :
    ∑ a ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ a ≤ 2 := by
  have hident :
      ∑ a ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ a = 2 - (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => norm_num
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hident]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

private theorem collatzMin_le_syracuseMin_oddPart (n : ℕ) (hn : 1 ≤ n) :
    collatzMin n ≤ syracuseMin (oddPart n) := by
  obtain ⟨t, ht⟩ := syracuseMin_attained (oddPart n)
  obtain ⟨k₀, hk₀⟩ := oddPart_embeds_collatz n hn
  obtain ⟨k₁, hk₁⟩ := iterSyracuse_embeds t (oddPart n) (oddPart_odd n hn)
  have hcomb : iterCollatz (k₀ + k₁) n = iterSyracuse t (oddPart n) := by
    rw [iterCollatz_add, hk₀]
    exact hk₁
  rw [← ht, ← hcomb]
  exact collatzMin_le_iter (k₀ + k₁) n

/-- **Tao (2022), Theorem 3.1 (`main-alt`, Collatz formulation):**
    For all integers `N₀ ≥ 2` and `x ≥ 2`,
    `(1 / log x) * ∑_{N ∈ [1, x], Col_min(N) > N₀} (1 / N) ≤ C' / (log N₀)^c`. -/
theorem tao_theorem_3_1_collatz :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      (logWeight (fun N => N₀ < collatzMin N) x : ℝ) / Real.log (x : ℝ) ≤
        C / (Real.log (N₀ : ℝ)) ^ c := by
  obtain ⟨c, C, hc, hC, hSyr⟩ := tao_theorem_3_1_syracuse
  refine ⟨c, 2 * C, hc, by positivity, fun N₀ x hN₀ hx => ?_⟩
  let Bad : ℕ → Prop := fun N => N₀ < collatzMin N
  let OddBad : ℕ → Prop := fun m => m % 2 = 1 ∧ N₀ < syracuseMin m
  let pairs : Finset (ℕ × ℕ) := (Finset.Icc 1 x).filter OddBad ×ˢ Finset.range (x + 1)
  let g : ℕ → ℕ × ℕ := fun i =>
    (oddPart (i + 1), Classical.choose (oddPart_pow_two_mul (i + 1) (by omega)))
  have hg_mem : ∀ i ∈ (Finset.range x).filter (fun i => Bad (i + 1)), g i ∈ pairs := by
    intro i hi
    have hi_lt : i < x := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hi_bad : Bad (i + 1) := (Finset.mem_filter.mp hi).2
    have hn_pos : 1 ≤ i + 1 := by omega
    have ha := Classical.choose_spec (oddPart_pow_two_mul (i + 1) hn_pos)
    set m := oddPart (i + 1)
    set a := Classical.choose (oddPart_pow_two_mul (i + 1) hn_pos)
    have hm_pos : 1 ≤ m := oddPart_pos (i + 1) hn_pos
    have hm_odd : m % 2 = 1 := oddPart_odd (i + 1) hn_pos
    have hm_le : m ≤ x := by
      have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
      nlinarith [ha]
    have ha_le : a ≤ x := by
      by_contra hgt
      have hax : x + 1 ≤ a := by omega
      have h2x : 2 ^ (x + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hax
      have hxlt := nat_lt_two_pow_succ_self' (x + 1)
      have hprod : 2 ^ a ≤ i + 1 := by nlinarith [ha, hm_pos]
      omega
    have hm_bad : OddBad m := ⟨hm_odd, lt_of_lt_of_le hi_bad (collatzMin_le_syracuseMin_oddPart (i + 1) hn_pos)⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_bad⟩,
      Finset.mem_range.mpr ?_⟩
    change a < x + 1
    omega
  have hg_inj : Set.InjOn g ↑((Finset.range x).filter (fun i => Bad (i + 1))) := by
    intro i₁ _ i₂ _ heq
    have ha₁ := Classical.choose_spec (oddPart_pow_two_mul (i₁ + 1) (by omega))
    have ha₂ := Classical.choose_spec (oddPart_pow_two_mul (i₂ + 1) (by omega))
    have hmul : 2 ^ (g i₁).2 * (g i₁).1 = 2 ^ (g i₂).2 * (g i₂).1 := by rw [heq]
    have h12 : i₁ + 1 = i₂ + 1 := by
      calc i₁ + 1 = 2 ^ (g i₁).2 * (g i₁).1 := ha₁.symm
        _ = 2 ^ (g i₂).2 * (g i₂).1 := hmul
        _ = i₂ + 1 := ha₂
    omega
  have hg_term : ∀ i ∈ (Finset.range x).filter (fun i => Bad (i + 1)),
      ((i + 1 : ℕ) : ℝ)⁻¹ = ((g i).1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (g i).2 := by
    intro i _
    have ha := Classical.choose_spec (oddPart_pow_two_mul (i + 1) (by omega))
    have hcast : ((i + 1 : ℕ) : ℝ) = (2 : ℝ) ^ (g i).2 * ((g i).1 : ℝ) := by exact_mod_cast ha.symm
    rw [hcast, mul_inv, one_div, inv_pow, mul_comm]
  have hsum_le :
      (logWeight Bad x : ℝ) ≤ ∑ p ∈ pairs, (p.1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ p.2 := by
    have hlog_eq : (logWeight Bad x : ℝ) =
        ∑ i ∈ (Finset.range x).filter (fun i => Bad (i + 1)), ((i + 1 : ℕ) : ℝ)⁻¹ := by
      unfold logWeight
      rw [Rat.cast_sum]
      have hcon :
          ∑ i ∈ Finset.range x, ((if Bad (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0 : ℚ) : ℝ) =
            ∑ i ∈ Finset.range x, if Bad (i + 1) then ((i + 1 : ℕ) : ℝ)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : Bad (i + 1) <;> simp [h]
      rw [hcon, Finset.sum_filter]
    rw [hlog_eq]
    calc
      ∑ i ∈ (Finset.range x).filter (fun i => Bad (i + 1)), ((i + 1 : ℕ) : ℝ)⁻¹
          = ∑ i ∈ (Finset.range x).filter (fun i => Bad (i + 1)), ((g i).1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (g i).2 :=
            Finset.sum_congr rfl hg_term
      _ ≤ ∑ p ∈ pairs, (p.1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ p.2 := by
            let s := (Finset.range x).filter (fun i => Bad (i + 1))
            have himg : Finset.image g s ⊆ pairs := by
              intro p hp; rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩; exact hg_mem i hi
            have heq_img :
                ∑ p ∈ Finset.image g s, (p.1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ p.2 =
                  ∑ i ∈ s, ((g i).1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (g i).2 :=
              Finset.sum_image (fun x hx y hy => hg_inj hx hy)
            rw [← heq_img]
            exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
  have hprod_sum :
      ∑ p ∈ pairs, (p.1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ p.2 =
        (∑ m ∈ (Finset.Icc 1 x).filter OddBad, (m : ℝ)⁻¹) *
          ∑ a ∈ Finset.range (x + 1), (1 / 2 : ℝ) ^ a := by
    dsimp [pairs]; rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  have hodd_rewrite :
      ∑ m ∈ (Finset.Icc 1 x).filter OddBad, (m : ℝ)⁻¹ = (logWeight OddBad x : ℝ) := by
    unfold logWeight
    rw [Rat.cast_sum]
    have hcon :
        ∑ i ∈ Finset.range x, ((if OddBad (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0 : ℚ) : ℝ) =
          ∑ i ∈ Finset.range x, if OddBad (i + 1) then ((i + 1 : ℕ) : ℝ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : OddBad (i + 1) <;> simp [h]
    rw [hcon, Finset.sum_filter]
    refine (Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_).symm
    · intro i hi; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
    · intro _ _ _ _ h; omega
    · intro m hm; have := Finset.mem_Icc.mp hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hlog_x_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hodd_nn : 0 ≤ (logWeight OddBad x : ℝ) := by exact_mod_cast logWeight_nonneg OddBad x
  have hgeom2 := inv_two_pow_geom_sum_le_two' x
  have htot : (logWeight Bad x : ℝ) ≤ 2 * (logWeight OddBad x : ℝ) := by
    calc (logWeight Bad x : ℝ)
        ≤ ∑ p ∈ pairs, (p.1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ p.2 := hsum_le
      _ = (logWeight OddBad x : ℝ) * ∑ a ∈ Finset.range (x + 1), (1 / 2 : ℝ) ^ a := by
            rw [hprod_sum, hodd_rewrite]
      _ ≤ (logWeight OddBad x : ℝ) * 2 := mul_le_mul_of_nonneg_left hgeom2 hodd_nn
      _ = 2 * (logWeight OddBad x : ℝ) := by ring
  have hS := hSyr N₀ x hN₀ hx
  calc
    (logWeight Bad x : ℝ) / Real.log (x : ℝ)
        ≤ (2 * (logWeight OddBad x : ℝ)) / Real.log (x : ℝ) :=
          div_le_div_of_nonneg_right htot hlog_x_pos.le
    _ = 2 * ((logWeight OddBad x : ℝ) / Real.log (x : ℝ)) := by ring
    _ ≤ 2 * (C / (Real.log (N₀ : ℝ)) ^ c) := mul_le_mul_of_nonneg_left hS (by norm_num)
    _ = (2 * C) / (Real.log (N₀ : ℝ)) ^ c := by ring

private theorem tendsto_log_zero_of_3_1_bound
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (P : ℕ → Prop) [DecidablePred P]
    (Q : ℕ → ℕ → Prop) [∀ N₀, DecidablePred (Q N₀)]
    (h31 : ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      (logWeight (Q N₀) x : ℝ) / Real.log (x : ℝ) ≤ C / (Real.log (N₀ : ℝ)) ^ c)
    (hcut : ∀ N₀ : ℕ, 2 ≤ N₀ → ∃ M₀ : ℕ, ∀ n, M₀ + 1 ≤ n → P n → Q N₀ n) :
    Filter.Tendsto (fun N : ℕ => (logWeight P N : ℝ) / Real.log (N : ℝ)) Filter.atTop (nhds 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp (tendsto_rpow_neg_atTop hc) (ε / (2 * C)) (by positivity)
  let N₀ : ℕ := max 2 ⌈Real.exp L₁⌉₊
  have hN₀_ge2 : 2 ≤ N₀ := le_max_left _ _
  have hlogN₀_ge : L₁ ≤ Real.log (N₀ : ℝ) := by
    have h1 : Real.exp L₁ ≤ (N₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 _)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hpow_le : C / (Real.log (N₀ : ℝ)) ^ c ≤ ε / 2 := by
    have hdist := hL₁ (Real.log (N₀ : ℝ)) hlogN₀_ge
    have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hlogN₀_pos.le _),
      Real.rpow_neg hlogN₀_pos.le] at hdist
    have hmul := mul_lt_mul_of_pos_left hdist hC
    rw [← div_eq_mul_inv] at hmul
    have hcancel : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC.ne']
    linarith
  obtain ⟨M₀, hM₀⟩ := hcut N₀ hN₀_ge2
  have hlog_nat : Filter.Tendsto (fun x : ℕ => Real.log (x : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.tendsto_atTop.mpr fun b =>
      Filter.eventually_atTop.mpr ⟨Nat.ceil b, fun n hn => le_trans (Nat.le_ceil b) (by exact_mod_cast hn)⟩)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp hlog_nat (4 * (harmonic M₀ : ℝ) / ε))
  refine ⟨max X₁ 2, fun x hx => ?_⟩
  have hx1 : X₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hsplit : (logWeight P x : ℝ) ≤ (harmonic M₀ : ℝ) + (logWeight (Q N₀) x : ℝ) := by
    have hsplit_q : logWeight P x ≤ harmonic M₀ + logWeight (Q N₀) x := by
      rcases Nat.le_total x M₀ with hle | hge
      · have h1 := logWeight_le_harmonic P x
        have h2 : harmonic x ≤ harmonic M₀ := by
          rw [← logWeight_true x, ← logWeight_true M₀]
          unfold logWeight
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ => by positivity
        have h3 := logWeight_nonneg (Q N₀) x
        linarith
      · have hs : x = M₀ + (x - M₀) := by omega
        have hsum1 : ∑ i ∈ Finset.range M₀, (if P (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) ≤ harmonic M₀ := by
          rw [← logWeight_true M₀]; unfold logWeight
          exact Finset.sum_le_sum fun i _ => by
            by_cases h : P (i + 1)
            · simp [h]
            · simp [h]; positivity
        have hsum2 : ∑ j ∈ Finset.range (x - M₀), (if P (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) ≤
            logWeight (Q N₀) x := by
          have h1 : ∑ j ∈ Finset.range (x - M₀), (if P (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) ≤
              ∑ j ∈ Finset.range (x - M₀), (if Q N₀ (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hp : P (M₀ + j + 1)
            · have hq : Q N₀ (M₀ + j + 1) := hM₀ (M₀ + j + 1) (by omega) hp
              simp [hp, hq]
            · simp only [hp, ↓reduceIte]
              by_cases hq : Q N₀ (M₀ + j + 1)
              · simp [hq]; positivity
              · simp [hq]
          have hnn : 0 ≤ ∑ i ∈ Finset.range M₀, (if Q N₀ (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) :=
            Finset.sum_nonneg fun i _ => by
              by_cases h : Q N₀ (i + 1)
              · simp [h]; positivity
              · simp [h]
          have hQ_eq : (∑ i ∈ Finset.range M₀, if Q N₀ (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) +
              ∑ j ∈ Finset.range (x - M₀), (if Q N₀ (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) =
              logWeight (Q N₀) x := by
            unfold logWeight; conv_rhs => rw [hs, Finset.sum_range_add]
          linarith
        have hP_eq : logWeight P x = (∑ i ∈ Finset.range M₀, if P (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) +
            ∑ j ∈ Finset.range (x - M₀), (if P (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) := by
          unfold logWeight; conv_lhs => rw [hs, Finset.sum_range_add]
        linarith
    exact_mod_cast hsplit_q
  have hQ_div := le_trans (h31 N₀ x hN₀_ge2 hx2) hpow_le
  have hM_div : (harmonic M₀ : ℝ) / Real.log (x : ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ hlogx_pos]
    have hx_ge := hX₁ x hx1
    calc (harmonic M₀ : ℝ) = (ε / 4) * (4 * (harmonic M₀ : ℝ) / ε) := by field_simp
      _ ≤ (ε / 4) * Real.log (x : ℝ) := mul_le_mul_of_nonneg_left hx_ge (by linarith)
  have hdiv_nn : 0 ≤ (logWeight P x : ℝ) / Real.log (x : ℝ) :=
    div_nonneg (by exact_mod_cast logWeight_nonneg P x) hlogx_pos.le
  have hdiv_le : (logWeight P x : ℝ) / Real.log (x : ℝ) ≤ ε / 4 + ε / 2 := by
    have h1 := div_le_div_of_nonneg_right hsplit hlogx_pos.le
    rw [add_div] at h1
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nn]
  linarith

/-- **Tao (2022), Theorem 1.6 (`main-syr`):** derived directly from `tao_theorem_3_1_syracuse`
    via Tao's Section 3 argument (`f̃(x) = inf_{N ≥ x} f(N)`). -/
theorem tao_theorem_1_6_odd (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (logWeight (fun n => n % 2 = 1 ∧ ¬ ((syracuseMin n : ℝ) < f n)) N : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds 0) := by
  obtain ⟨c, C, hc, hC, h31⟩ := tao_theorem_3_1_syracuse
  refine tendsto_log_zero_of_3_1_bound c C hc hC
    (fun n => n % 2 = 1 ∧ ¬ ((syracuseMin n : ℝ) < f n))
    (fun N₀ n => n % 2 = 1 ∧ N₀ < syracuseMin n) h31 ?_
  intro N₀ _
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf ((N₀ + 1 : ℕ) : ℝ))
  refine ⟨M₀, fun n hn ⟨hn_odd, hp⟩ => ⟨hn_odd, ?_⟩⟩
  by_contra hle
  have hmin_r : (syracuseMin n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (not_lt.mp hle)
  have hf_ge : ((N₀ + 1 : ℕ) : ℝ) ≤ f n := hM₀ n (by omega)
  have hN1 : (N₀ : ℝ) + 1 = ((N₀ + 1 : ℕ) : ℝ) := by push_cast; ring
  exact hp (by linarith)

/-- **Tao (2022), Theorem 1.3 (`main`):** derived directly from `tao_theorem_3_1_collatz`
    via Tao's Section 3 argument (`f̃(x) = inf_{N ≥ x} f(N)`). -/
theorem tao_theorem_1_3 (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ => (logWeight (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds 0) := by
  obtain ⟨c, C, hc, hC, h31⟩ := tao_theorem_3_1_collatz
  refine tendsto_log_zero_of_3_1_bound c C hc hC
    (fun n => ¬ ((collatzMin n : ℝ) < f n))
    (fun N₀ n => N₀ < collatzMin n) h31 ?_
  intro N₀ _
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf ((N₀ + 1 : ℕ) : ℝ))
  refine ⟨M₀, fun n hn hp => ?_⟩
  by_contra hle
  have hmin_r : (collatzMin n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (not_lt.mp hle)
  have hf_ge : ((N₀ + 1 : ℕ) : ℝ) ≤ f n := hM₀ n (by omega)
  have hN1 : (N₀ : ℝ) + 1 = ((N₀ + 1 : ℕ) : ℝ) := by push_cast; ring
  exact hp (by linarith)

end

#print axioms tao_theorem_3_1_syracuse
#print axioms tao_theorem_3_1_collatz
#print axioms tao_theorem_1_6_odd
#print axioms tao_theorem_1_3

end

end CollatzSynthesis

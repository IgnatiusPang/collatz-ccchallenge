/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.TaoLemma22Chernoff
import CollatzAnalytic.TaoSection7Triangles

/-!
# Tao (2022), Section 7: Holding-Time Renewal (`Hold`), `Q`, `Stop`, and Lemmas 7.6–7.7

Formalizes the holding-time renewal process of **Tao (2022), Section 7 (`arXiv:1909.03562`)**:
* `pascalW`, `pascalPMF` (mean `4`), `pascalPrimeW`, `pascalPrimePMF` (mean `13 / 3`);
* The 2D holding-time law `holdPMF` on `ℤ²` (`Hold = (j, b_{[1,j]})` stopped at the first `b_j = 3`)
  with exact mean `(4, 16)`, exponential tail (`HasExpTail`), and non-degeneracy (`IsNonDegenerate`);
* **Lemma 7.6 (`tao_lemma_7_6_hold`)**: Local limit & tail Chernoff bounds for `pmfConv holdPMF m`
  by instantiating `tao_lemma_2_2_pointwise` and `tao_lemma_2_2_tail`.
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology

noncomputable section

section
open Classical

/-! ## 1. Elementary Geometric Moment Identities & `Pascal` / `Pascal'` Laws -/

/-- Exact closed-form partial sum for `∑ k < N, (k + 1) * r ^ k`. -/
private theorem sum_range_coe_add_one_mul_pow (r : ℝ) (N : ℕ) :
    (1 - r) ^ 2 * (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k) =
      1 - ((N + 1 : ℕ) : ℝ) * r ^ N + (N : ℝ) * r ^ (N + 1) := by
  induction N with
  | zero => simp
  | @succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ r N, pow_succ r (N + 1)]
    ring

/-- Exact closed-form partial sum for `∑ k < N, (k + 1)^2 * r ^ k`. -/
private theorem sum_range_coe_add_one_sq_mul_pow (r : ℝ) (N : ℕ) :
    (1 - r) ^ 3 * (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k) =
      1 + r - ((N + 1 : ℕ) : ℝ) ^ 2 * r ^ N +
        (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) * r ^ (N + 1) -
        (N : ℝ) ^ 2 * r ^ (N + 2) := by
  induction N with
  | zero => simp
  | @succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ r N, pow_succ r (N + 1), pow_succ r (N + 2)]
    ring

/-- Elementary Bernoulli inequality `1 + N * δ ≤ (1 + δ)^N` for `0 ≤ δ`. -/
private theorem one_add_nat_mul_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) :
    1 + (N : ℝ) * δ ≤ (1 + δ) ^ N := by
  induction N with
  | zero => simp
  | @succ N ih =>
    calc
      1 + ((N + 1 : ℕ) : ℝ) * δ ≤ (1 + (N : ℝ) * δ) * (1 + δ) := by
        have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hsq : 0 ≤ (N : ℝ) * δ * δ := mul_nonneg (mul_nonneg hNnn hδ) hδ
        have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        linarith
      _ ≤ (1 + δ) ^ N * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + δ) ^ (N + 1) := (pow_succ (1 + δ) N).symm

/-- Polynomial-times-exponential decay: `((N : ℝ) ^ d) * r ^ N → 0` for `0 ≤ r < 1`. -/
private theorem tendsto_nat_pow_mul_pow_zero (d : ℕ) :
    ∀ r : ℝ, 0 ≤ r → r < 1 → Tendsto (fun N : ℕ => (N : ℝ) ^ d * r ^ N) atTop (nhds 0) := by
  induction d with
  | zero =>
    intro r hr0 hr1
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  | @succ d ih =>
    intro r hr0 hr1
    by_cases hrz : r = 0
    · subst hrz
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN => ?_
      have hN0 : N ≠ 0 := by omega
      simp [zero_pow hN0]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
      set s : ℝ := (r + 1) / 2
      have hrs : r < s := by dsimp [s]; linarith
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hs1 : s < 1 := by dsimp [s]; linarith
      set δ : ℝ := s / r - 1
      have hδ_pos : 0 < δ := by
        have h1 : 1 < s / r := (one_lt_div hr_pos).mpr hrs
        linarith
      have hten : Tendsto (fun N : ℕ => ((N : ℝ) ^ d * s ^ N) / δ) atTop (nhds 0) := by
        simpa [zero_div] using (ih s hs0 hs1).div_const δ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hten
        (fun N => by positivity) (fun N => ?_)
      have hber := one_add_nat_mul_le_pow hδ_pos.le N
      have hsr : 1 + δ = s / r := by dsimp [δ]; ring
      rw [hsr] at hber
      have hpow_ne : r ^ N ≠ 0 := (pow_pos hr_pos N).ne'
      have hmul_N : (N : ℝ) * r ^ N ≤ s ^ N / δ := by
        have h1 : (N : ℝ) * δ ≤ (s / r) ^ N := by linarith
        have h2 : (N : ℝ) * δ * r ^ N ≤ (s / r) ^ N * r ^ N :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 N)
        rw [div_pow, div_mul_cancel₀ _ hpow_ne] at h2
        exact (le_div_iff₀ hδ_pos).mpr (by linarith)
      calc
        (N : ℝ) ^ (d + 1) * r ^ N = (N : ℝ) ^ d * ((N : ℝ) * r ^ N) := by
          rw [pow_succ]; ring
        _ ≤ (N : ℝ) ^ d * (s ^ N / δ) :=
          mul_le_mul_of_nonneg_left hmul_N (pow_nonneg (Nat.cast_nonneg N) d)
        _ = ((N : ℝ) ^ d * s ^ N) / δ := by ring

private theorem tendsto_nat_add_one_mul_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * r ^ N) atTop (nhds 0) := by
  have h1 := tendsto_nat_pow_mul_pow_zero 1 r hr0 hr1
  have h0 := tendsto_nat_pow_mul_pow_zero 0 r hr0 hr1
  have hsum : Tendsto (fun N : ℕ => (N : ℝ) ^ 1 * r ^ N + (N : ℝ) ^ 0 * r ^ N) atTop (nhds 0) := by
    simpa using h1.add h0
  refine hsum.congr fun N => ?_
  push_cast; ring

private theorem tendsto_nat_add_one_sq_mul_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ 2 * r ^ N) atTop (nhds 0) := by
  have h2 := tendsto_nat_pow_mul_pow_zero 2 r hr0 hr1
  have h1 := (tendsto_nat_pow_mul_pow_zero 1 r hr0 hr1).const_mul 2
  have h0 := tendsto_nat_pow_mul_pow_zero 0 r hr0 hr1
  have hsum : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * r ^ N + 2 * ((N : ℝ) ^ 1 * r ^ N) + (N : ℝ) ^ 0 * r ^ N)
      atTop (nhds 0) := by simpa using (h2.add h1).add h0
  refine hsum.congr fun N => ?_
  push_cast; ring

private theorem hasSum_coe_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ k) (1 / (1 - r) ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))]
  have hne : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hr1))
  have hten_N1 := tendsto_nat_add_one_mul_pow_zero hr0 hr1
  have hten_N : Tendsto (fun N : ℕ => (N : ℝ) * r ^ (N + 1)) atTop (nhds 0) := by
    simpa [pow_succ, mul_assoc] using (tendsto_nat_pow_mul_pow_zero 1 r hr0 hr1).mul_const r
  have hnum : Tendsto (fun N : ℕ =>
      (1 - ((N + 1 : ℕ) : ℝ) * r ^ N + (N : ℝ) * r ^ (N + 1)) / (1 - r) ^ 2)
      atTop (nhds (1 / (1 - r) ^ 2)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hten_N1).add hten_N).div_const ((1 - r) ^ 2)
  refine hnum.congr fun N => ?_
  rw [← sum_range_coe_add_one_mul_pow r N, mul_div_cancel_left₀ _ hne]

private theorem hasSum_coe_add_one_sq_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k) ((1 + r) / (1 - r) ^ 3) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _))]
  have hne : (1 - r) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr (ne_of_gt hr1))
  have h2 := tendsto_nat_pow_mul_pow_zero 2 r hr0 hr1
  have h1 := tendsto_nat_pow_mul_pow_zero 1 r hr0 hr1
  have h0 := tendsto_nat_pow_mul_pow_zero 0 r hr0 hr1
  have htA : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ 2 * r ^ N) atTop (nhds 0) :=
    tendsto_nat_add_one_sq_mul_pow_zero hr0 hr1
  have htB : Tendsto (fun N : ℕ => (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) * r ^ (N + 1)) atTop (nhds 0) := by
    have hcomb := (((h2.const_mul 2).add (h1.const_mul 2)).sub h0).mul_const r
    simpa [pow_succ, add_mul, sub_mul, mul_assoc] using
      hcomb.congr (fun N => by simp [pow_succ]; ring)
  have htC : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * r ^ (N + 2)) atTop (nhds 0) := by
    simpa [pow_succ, mul_assoc] using (h2.mul_const (r ^ 2)).congr (fun N => by simp [pow_succ]; ring)
  have hnum : Tendsto (fun N : ℕ =>
      (1 + r - ((N + 1 : ℕ) : ℝ) ^ 2 * r ^ N +
        (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) * r ^ (N + 1) -
        (N : ℝ) ^ 2 * r ^ (N + 2)) / (1 - r) ^ 3)
      atTop (nhds ((1 + r) / (1 - r) ^ 3)) := by
    simpa using (((tendsto_const_nhds.sub htA).add htB).sub htC).div_const ((1 - r) ^ 3)
  refine hnum.congr fun N => ?_
  rw [← sum_range_coe_add_one_sq_mul_pow r N, mul_div_cancel_left₀ _ hne]

/-- Tao's `Pascal` weight on `ℕ`: `(b - 1) / 2 ^ b` for `b ≥ 2`, `0` otherwise. -/
def pascalW (b : ℕ) : ℝ :=
  if 2 ≤ b then ((b - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ b else 0

theorem pascalW_nonneg (b : ℕ) : 0 ≤ pascalW b := by
  unfold pascalW
  split_ifs <;> positivity

@[simp] theorem pascalW_zero : pascalW 0 = 0 := by unfold pascalW; norm_num
@[simp] theorem pascalW_one : pascalW 1 = 0 := by unfold pascalW; norm_num
@[simp] theorem pascalW_three : pascalW 3 = 1 / 4 := by unfold pascalW; norm_num

theorem hasSum_pascalW : HasSum pascalW 1 := by
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ i ∈ Finset.range 2, pascalW i = 0 := by simp [Finset.sum_range_succ]
  rw [h01, sub_zero]
  have hfn : (fun k : ℕ => pascalW (k + 2)) =
      fun k => (1 / 4 : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := by
    ext k
    unfold pascalW
    rw [if_pos (by omega), pow_add]
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    ring
  rw [hfn]
  have hbase := (hasSum_coe_add_one_mul_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  convert hbase using 1
  norm_num

theorem hasSum_mul_pascalW : HasSum (fun b : ℕ => (b : ℝ) * pascalW b) 4 := by
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ i ∈ Finset.range 2, (i : ℝ) * pascalW i = 0 := by simp [Finset.sum_range_succ]
  rw [h01, sub_zero]
  have hfn : (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * pascalW (k + 2)) =
      fun k => (1 / 4 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) +
        (1 / 4 : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := by
    ext k
    unfold pascalW
    rw [if_pos (by omega), pow_add]
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    push_cast
    ring
  rw [hfn]
  have hsq := (hasSum_coe_add_one_sq_mul_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  have hlin := (hasSum_coe_add_one_mul_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  convert hsq.add hlin using 1
  norm_num

/-- Tao's conditioned distribution `Pascal'` on `ℕ`: `Pascal` conditioned on `b ≠ 3`. -/
def pascalPrimeW (b : ℕ) : ℝ :=
  if b = 3 then 0 else (4 / 3 : ℝ) * pascalW b

theorem pascalPrimeW_nonneg (b : ℕ) : 0 ≤ pascalPrimeW b := by
  unfold pascalPrimeW
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (pascalW_nonneg b)

@[simp] theorem pascalPrimeW_zero : pascalPrimeW 0 = 0 := by unfold pascalPrimeW; simp
@[simp] theorem pascalPrimeW_one : pascalPrimeW 1 = 0 := by unfold pascalPrimeW; simp
@[simp] theorem pascalPrimeW_three : pascalPrimeW 3 = 0 := by unfold pascalPrimeW; simp
@[simp] theorem pascalPrimeW_two : pascalPrimeW 2 = 1 / 3 := by
  unfold pascalPrimeW pascalW; norm_num
@[simp] theorem pascalPrimeW_four : pascalPrimeW 4 = 1 / 4 := by
  unfold pascalPrimeW pascalW; norm_num
@[simp] theorem pascalPrimeW_five : pascalPrimeW 5 = 1 / 6 := by
  unfold pascalPrimeW pascalW; norm_num

theorem pascalW_eq_split (b : ℕ) :
    pascalW b = (3 / 4 : ℝ) * pascalPrimeW b + (if b = 3 then (1 / 4 : ℝ) else 0) := by
  unfold pascalPrimeW
  split_ifs with hb
  · subst hb; simp
  · ring

theorem hasSum_pascalPrimeW : HasSum pascalPrimeW 1 := by
  have hsplit : pascalPrimeW =
      fun b : ℕ => (4 / 3 : ℝ) * (pascalW b - if b = 3 then (1 / 4 : ℝ) else 0) := by
    ext b
    rw [pascalW_eq_split b]
    ring
  rw [hsplit]
  have h3 : HasSum (fun b : ℕ => if b = 3 then (1 / 4 : ℝ) else 0) (1 / 4) := hasSum_ite_eq 3 (1 / 4)
  convert (hasSum_pascalW.sub h3).mul_left (4 / 3 : ℝ) using 1
  norm_num

theorem hasSum_mul_pascalPrimeW : HasSum (fun b : ℕ => (b : ℝ) * pascalPrimeW b) (13 / 3) := by
  have hsplit : (fun b : ℕ => (b : ℝ) * pascalPrimeW b) =
      fun b : ℕ => (4 / 3 : ℝ) * ((b : ℝ) * pascalW b - if b = 3 then (3 / 4 : ℝ) else 0) := by
    ext b
    rw [pascalW_eq_split b]
    by_cases hb : b = 3
    · subst hb; norm_num
    · simp [hb]; ring
  rw [hsplit]
  have h3 : HasSum (fun b : ℕ => if b = 3 then (3 / 4 : ℝ) else 0) (3 / 4) := hasSum_ite_eq 3 (3 / 4)
  convert (hasSum_mul_pascalW.sub h3).mul_left (4 / 3 : ℝ) using 1
  norm_num

/-- Exponential moment bound at `ρ = 25 / 24`: `(3/4) * ∑ b, pascalPrimeW b * (25 / 24) ^ b ≤ 9 / 10`. -/
private theorem hasSum_pascalPrimeW_exp :
    ∃ M : ℝ, HasSum (fun b : ℕ => pascalPrimeW b * (25 / 24 : ℝ) ^ b) M ∧ (3 / 4 : ℝ) * M ≤ 9 / 10 := by
  set rho : ℝ := 25 / 24
  have hpas_rho : HasSum (fun b : ℕ => pascalW b * rho ^ b) (625 / 529) := by
    rw [← hasSum_nat_add_iff' 2]
    have h01 : ∑ i ∈ Finset.range 2, pascalW i * rho ^ i = 0 := by
      simp [Finset.sum_range_succ]
    rw [h01, sub_zero]
    have hfn : (fun k : ℕ => pascalW (k + 2) * rho ^ (k + 2)) =
        fun k => (625 / 2304 : ℝ) * (((k + 1 : ℕ) : ℝ) * (25 / 48 : ℝ) ^ k) := by
      ext k
      unfold pascalW
      rw [if_pos (by omega)]
      have hsub : k + 2 - 1 = k + 1 := by omega
      rw [hsub]
      dsimp [rho]
      calc
        ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2) * (25 / 24 : ℝ) ^ (k + 2)
          = ((k + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (25 / 24 : ℝ)) ^ (k + 2) := by rw [mul_pow]; ring
        _ = ((k + 1 : ℕ) : ℝ) * (25 / 48 : ℝ) ^ (k + 2) := by norm_num
        _ = (625 / 2304 : ℝ) * (((k + 1 : ℕ) : ℝ) * (25 / 48 : ℝ) ^ k) := by rw [pow_add]; norm_num; ring
    rw [hfn]
    have hsum := (hasSum_coe_add_one_mul_pow (by norm_num : (0 : ℝ) ≤ 25 / 48)
      (by norm_num : (25 / 48 : ℝ) < 1)).mul_left (625 / 2304 : ℝ)
    convert hsum using 1
    norm_num
  have h3 : HasSum (fun b : ℕ => (if b = 3 then (1 / 4 : ℝ) else 0) * rho ^ b)
      ((1 / 4 : ℝ) * rho ^ 3) := by
    have h3' := hasSum_ite_eq 3 ((1 / 4 : ℝ) * rho ^ 3)
    convert h3' using 1
    ext b
    split_ifs with hb
    · subst hb; rfl
    · simp
  have hprime_fn : (fun b : ℕ => pascalPrimeW b * rho ^ b) =
      fun b => (4 / 3 : ℝ) * (pascalW b * rho ^ b - (if b = 3 then (1 / 4 : ℝ) else 0) * rho ^ b) := by
    ext b
    rw [pascalW_eq_split b]
    by_cases hb : b = 3
    · subst hb; simp [pascalPrimeW]
    · simp [hb]; ring
  set M : ℝ := (4 / 3 : ℝ) * (625 / 529 - (1 / 4 : ℝ) * rho ^ 3)
  refine ⟨M, ?_, ?_⟩
  · rw [hprime_fn]
    exact (hpas_rho.sub h3).mul_left (4 / 3 : ℝ)
  · dsimp [M, rho]
    norm_num

/-! ## 2. Convolution `pascalPrimeConv` & Holding-Time PMF `holdPMF` on `ℤ²` -/

/-- Exact finite-range swap for Cauchy partial sums on `ℕ`. -/
private theorem sum_range_conv_swap (f g : ℕ → ℝ) (N : ℕ) :
    ∑ L ∈ Finset.range N, ∑ a ∈ Finset.range (L + 1), f a * g (L - a) =
      ∑ a ∈ Finset.range N, f a * ∑ b ∈ Finset.range (N - a), g b := by
  induction N with
  | zero => simp
  | @succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hsplit : ∑ a ∈ Finset.range (N + 1), f a * ∑ b ∈ Finset.range (N + 1 - a), g b =
        (∑ a ∈ Finset.range N, f a * ∑ b ∈ Finset.range (N + 1 - a), g b) +
          f N * ∑ b ∈ Finset.range (N + 1 - N), g b := Finset.sum_range_succ _ N
    rw [hsplit]
    have hrest : ∑ a ∈ Finset.range N, f a * ∑ b ∈ Finset.range (N + 1 - a), g b =
        (∑ a ∈ Finset.range N, f a * ∑ b ∈ Finset.range (N - a), g b) +
          ∑ a ∈ Finset.range N, f a * g (N - a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have haN : a < N := Finset.mem_range.mp ha
      rw [show N + 1 - a = (N - a) + 1 by omega, Finset.sum_range_succ, mul_add]
    rw [hrest, Finset.sum_range_succ (fun a => f a * g (N - a))]
    simp [Nat.sub_self]
    ring

/-- Nonnegative Cauchy convolution preserves `HasSum`. -/
private theorem hasSum_conv_of_nonneg {f g : ℕ → ℝ} {A B : ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hg_nn : ∀ n, 0 ≤ g n)
    (hf : HasSum f A) (hg : HasSum g B) :
    HasSum (fun L : ℕ => ∑ a ∈ Finset.range (L + 1), f a * g (L - a)) (A * B) := by
  have hten_f : Tendsto (fun M : ℕ => ∑ a ∈ Finset.range M, f a) atTop (nhds A) := hf.tendsto_sum_nat
  have hten_g : Tendsto (fun M : ℕ => ∑ b ∈ Finset.range M, g b) atTop (nhds B) := hg.tendsto_sum_nat
  have hten_half : Tendsto (fun N : ℕ => (∑ a ∈ Finset.range (N / 2), f a) *
      (∑ b ∈ Finset.range (N / 2), g b)) atTop (nhds (A * B)) := by
    have hdiv : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      refine ⟨2 * M, fun N hN => by omega⟩
    exact (hten_f.comp hdiv).mul (hten_g.comp hdiv)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun L => Finset.sum_nonneg fun a _ => mul_nonneg (hf_nn a) (hg_nn _))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hten_half tendsto_const_nhds (fun N => ?_) (fun N => ?_)
  · rw [sum_range_conv_swap, Finset.sum_mul]
    have hsub : Finset.range (N / 2) ⊆ Finset.range N := Finset.range_mono (by omega)
    refine le_trans (Finset.sum_le_sum fun a ha => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
      mul_nonneg (hf_nn a) (Finset.sum_nonneg fun b _ => hg_nn b))
    have ha_lt : a < N / 2 := Finset.mem_range.mp ha
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun b _ _ => hg_nn b) (hf_nn a)
  · rw [sum_range_conv_swap]
    have hsum_g_le : ∀ M, ∑ b ∈ Finset.range M, g b ≤ B := fun M =>
      (hg.summable.sum_le_tsum _ fun b _ => hg_nn b).trans_eq hg.tsum_eq
    have hsum_f_le : ∑ a ∈ Finset.range N, f a ≤ A :=
      (hf.summable.sum_le_tsum (Finset.range N) fun a _ => hf_nn a).trans_eq hf.tsum_eq
    have hB_nn : 0 ≤ B := hg.nonneg hg_nn
    calc
      ∑ a ∈ Finset.range N, f a * ∑ b ∈ Finset.range (N - a), g b
        ≤ ∑ a ∈ Finset.range N, f a * B :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hsum_g_le _) (hf_nn a)
      _ = (∑ a ∈ Finset.range N, f a) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ A * B := mul_le_mul_of_nonneg_right hsum_f_le hB_nn

/-- Linear-weighted nonnegative Cauchy convolution: `∑ L, L * (f * g)(L) = μ_f * B + A * μ_g`. -/
private theorem hasSum_mul_conv_of_nonneg {f g : ℕ → ℝ} {A B μf μg : ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hg_nn : ∀ n, 0 ≤ g n)
    (hf : HasSum f A) (hg : HasSum g B)
    (hmf : HasSum (fun n : ℕ => (n : ℝ) * f n) μf)
    (hmg : HasSum (fun n : ℕ => (n : ℝ) * g n) μg) :
    HasSum (fun L : ℕ => (L : ℝ) * ∑ a ∈ Finset.range (L + 1), f a * g (L - a)) (μf * B + A * μg) := by
  have hfn : (fun L : ℕ => (L : ℝ) * ∑ a ∈ Finset.range (L + 1), f a * g (L - a)) =
      fun L => (∑ a ∈ Finset.range (L + 1), ((a : ℝ) * f a) * g (L - a)) +
        ∑ a ∈ Finset.range (L + 1), f a * (((L - a : ℕ) : ℝ) * g (L - a)) := by
    ext L
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haL : a ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    have hcast : (L : ℝ) = (a : ℝ) + ((L - a : ℕ) : ℝ) := by exact_mod_cast (by omega : L = a + (L - a))
    rw [hcast]
    ring
  rw [hfn]
  have h1 := hasSum_conv_of_nonneg (fun n => mul_nonneg (Nat.cast_nonneg n) (hf_nn n)) hg_nn hmf hg
  have h2 := hasSum_conv_of_nonneg hf_nn (fun n => mul_nonneg (Nat.cast_nonneg n) (hg_nn n)) hf hmg
  exact h1.add h2

/-- Exact `r`-fold convolution of `Pascal'` on `ℕ`: probability that `r` independent `Pascal'` steps sum to `L`. -/
def pascalPrimeConv : ℕ → ℕ → ℝ
  | 0, L => if L = 0 then 1 else 0
  | r + 1, L => ∑ b ∈ Finset.range (L + 1), pascalPrimeW b * pascalPrimeConv r (L - b)

@[simp] theorem pascalPrimeConv_zero_zero : pascalPrimeConv 0 0 = 1 := by simp [pascalPrimeConv]

@[simp] theorem pascalPrimeConv_one_eq (L : ℕ) : pascalPrimeConv 1 L = pascalPrimeW L := by
  unfold pascalPrimeConv
  rw [Finset.sum_eq_single L]
  · simp
  · intro b hb_mem hb
    have hb_le : b ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hb_mem)
    have hsub : L - b ≠ 0 := by omega
    simp [pascalPrimeConv, hsub]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self L)) hnot

theorem pascalPrimeConv_nonneg (r L : ℕ) : 0 ≤ pascalPrimeConv r L := by
  induction r generalizing L with
  | zero => unfold pascalPrimeConv; split_ifs <;> norm_num
  | @succ r ih =>
    unfold pascalPrimeConv
    exact Finset.sum_nonneg fun b _ => mul_nonneg (pascalPrimeW_nonneg b) (ih _)

theorem pascalPrimeConv_support {r L : ℕ} (h : pascalPrimeConv r L ≠ 0) : 2 * r ≤ L := by
  induction r generalizing L with
  | zero => simp
  | @succ r ih =>
    unfold pascalPrimeConv at h
    obtain ⟨b, hb_mem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hb_le : b ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hb_mem)
    have hpw : pascalPrimeW b ≠ 0 := left_ne_zero_of_mul hterm
    have hconv : pascalPrimeConv r (L - b) ≠ 0 := right_ne_zero_of_mul hterm
    have hb2 : 2 ≤ b := by
      unfold pascalPrimeW pascalW at hpw
      by_contra hlt
      simp [show ¬ 2 ≤ b by omega] at hpw
    have hr := ih hconv
    omega

theorem hasSum_pascalPrimeConv (r : ℕ) : HasSum (pascalPrimeConv r) 1 := by
  induction r with
  | zero =>
    convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    ext L; simp [pascalPrimeConv, eq_comm]
  | @succ r ih =>
    have hconv := hasSum_conv_of_nonneg pascalPrimeW_nonneg (pascalPrimeConv_nonneg r)
      hasSum_pascalPrimeW ih
    have hfn : pascalPrimeConv (r + 1) =
        fun L => ∑ a ∈ Finset.range (L + 1), pascalPrimeW a * pascalPrimeConv r (L - a) := rfl
    rw [hfn]
    simpa [mul_one] using hconv

theorem hasSum_mul_pascalPrimeConv (r : ℕ) :
    HasSum (fun L : ℕ => (L : ℝ) * pascalPrimeConv r L) ((r : ℝ) * (13 / 3)) := by
  induction r with
  | zero =>
    have hz : (fun L : ℕ => (L : ℝ) * pascalPrimeConv 0 L) = fun _ => 0 := by
      ext L
      by_cases hL : L = 0 <;> simp [pascalPrimeConv, hL]
    rw [hz]
    simpa using hasSum_zero
  | @succ r ih =>
    have hconv := hasSum_mul_conv_of_nonneg pascalPrimeW_nonneg (pascalPrimeConv_nonneg r)
      hasSum_pascalPrimeW (hasSum_pascalPrimeConv r) hasSum_mul_pascalPrimeW ih
    have hfn : (fun L : ℕ => (L : ℝ) * pascalPrimeConv (r + 1) L) =
        fun L : ℕ => (L : ℝ) * ∑ a ∈ Finset.range (L + 1), pascalPrimeW a * pascalPrimeConv r (L - a) := rfl
    rw [hfn]
    convert hconv using 1
    push_cast; ring

/-- Exponential Chernoff bound on `pascalPrimeConv r L` at `ρ = 25 / 24`. -/
private theorem pascalPrimeConv_mul_exp_le :
    ∃ M : ℝ, 0 ≤ M ∧ (3 / 4 : ℝ) * M ≤ 9 / 10 ∧
      ∀ r L : ℕ, pascalPrimeConv r L * (25 / 24 : ℝ) ^ L ≤ M ^ r := by
  obtain ⟨M, hM_sum, hM_bd⟩ := hasSum_pascalPrimeW_exp
  have hM_nn : 0 ≤ M := hM_sum.nonneg fun b => mul_nonneg (pascalPrimeW_nonneg b) (by positivity)
  refine ⟨M, hM_nn, hM_bd, fun r => ?_⟩
  induction r with
  | zero =>
    intro L
    unfold pascalPrimeConv
    split_ifs with hL <;> simp [hL]
  | @succ r ih =>
    intro L
    unfold pascalPrimeConv
    rw [Finset.sum_mul]
    have hterm_le : ∀ b ∈ Finset.range (L + 1),
        pascalPrimeW b * pascalPrimeConv r (L - b) * (25 / 24 : ℝ) ^ L ≤
          (pascalPrimeW b * (25 / 24 : ℝ) ^ b) * M ^ r := by
      intro b hb_mem
      have hb_le : b ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hb_mem)
      have hpow : (25 / 24 : ℝ) ^ L = (25 / 24 : ℝ) ^ b * (25 / 24 : ℝ) ^ (L - b) := by
        rw [← pow_add, Nat.add_sub_of_le hb_le]
      rw [hpow]
      have h1 : pascalPrimeW b * pascalPrimeConv r (L - b) * ((25 / 24 : ℝ) ^ b * (25 / 24 : ℝ) ^ (L - b)) =
          (pascalPrimeW b * (25 / 24 : ℝ) ^ b) * (pascalPrimeConv r (L - b) * (25 / 24 : ℝ) ^ (L - b)) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (ih (L - b)) (mul_nonneg (pascalPrimeW_nonneg b) (by positivity))
    refine le_trans (Finset.sum_le_sum hterm_le) ?_
    rw [← Finset.sum_mul]
    have hsum_le : ∑ b ∈ Finset.range (L + 1), pascalPrimeW b * (25 / 24 : ℝ) ^ b ≤ M :=
      (hM_sum.summable.sum_le_tsum _ fun b _ => mul_nonneg (pascalPrimeW_nonneg b) (by positivity)).trans_eq
        hM_sum.tsum_eq
    simpa [pow_succ'] using mul_le_mul_of_nonneg_right hsum_le (pow_nonneg hM_nn r)

/-- Tao's 2D holding-time PMF `Hold = (j, b_{[1,j]})` on `ℤ²` (`j ≥ 1`, `L ≥ 3`). -/
def holdPMF (v : Fin 2 → ℤ) : ℝ :=
  if 1 ≤ v 0 ∧ 3 ≤ v 1 then
    (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (v 0 - 1).toNat *
      pascalPrimeConv (v 0 - 1).toNat (v 1 - 3).toNat
  else 0

theorem holdPMF_nonneg (v : Fin 2 → ℤ) : 0 ≤ holdPMF v := by
  unfold holdPMF
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (pascalPrimeConv_nonneg _ _)
  · exact le_rfl

theorem holdPMF_support {v : Fin 2 → ℤ} (h : holdPMF v ≠ 0) :
    1 ≤ v 0 ∧ 3 ≤ v 1 ∧ 2 * v 0 + 1 ≤ v 1 := by
  unfold holdPMF at h
  split_ifs at h with hv
  · have hconv : pascalPrimeConv (v 0 - 1).toNat (v 1 - 3).toNat ≠ 0 := right_ne_zero_of_mul h
    have hsup := pascalPrimeConv_support hconv
    refine ⟨hv.1, hv.2, ?_⟩
    omega
  · contradiction

/-- Equivalence between `ℕ × ℕ` and `{v : Fin 2 → ℤ // 1 ≤ v 0 ∧ 3 ≤ v 1}`. -/
private def holdSupportEquiv : (ℕ × ℕ) ≃ {v : Fin 2 → ℤ // 1 ≤ v 0 ∧ 3 ≤ v 1} where
  toFun p := ⟨![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)], by simp⟩
  invFun v := ((v.1 0 - 1).toNat, (v.1 1 - 3).toNat)
  left_inv p := by ext <;> simp
  right_inv v := by
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · have := v.2.1; simp; omega
    · have := v.2.2; simp; omega

private theorem tsum_hold_subtype {f : (Fin 2 → ℤ) → ℝ}
    (hf_zero : ∀ v, ¬ (1 ≤ v 0 ∧ 3 ≤ v 1) → f v = 0) :
    ∑' v : Fin 2 → ℤ, f v =
      ∑' p : ℕ × ℕ, f ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] := by
  have h1 : ∑' v : Fin 2 → ℤ, f v = ∑' x : {v : Fin 2 → ℤ // 1 ≤ v 0 ∧ 3 ≤ v 1}, f x.1 :=
    (tsum_congr fun v => by
      dsimp [Set.indicator]
      split_ifs with hv
      · rfl
      · exact hf_zero v hv).trans (tsum_subtype {v : Fin 2 → ℤ | 1 ≤ v 0 ∧ 3 ≤ v 1} f).symm
  rw [h1, ← holdSupportEquiv.tsum_eq]
  rfl

/-- Helper lemma: finite sum over `ℕ × ℕ` of a nonnegative summable fibered product. -/
private theorem hasSum_hold_fibers {A S : ℝ} (w : ℕ → ℝ) (hw_nn : ∀ r, 0 ≤ w r)
    (f : ℕ → ℕ → ℝ) (hf_nn : ∀ r L, 0 ≤ f r L)
    {M : ℕ → ℝ} (hf_sum : ∀ r, HasSum (f r) (M r))
    (hm_sum : HasSum (fun r => w r * M r) S) :
    HasSum (fun p : ℕ × ℕ => w p.1 * f p.1 p.2) S := by
  have hrow : ∀ r : ℕ, HasSum (fun L : ℕ => w r * f r L) (w r * M r) := fun r =>
    (hf_sum r).mul_left (w r)
  have hrow_sum : ∀ r : ℕ, Summable (fun L : ℕ => w r * f r L) := fun r => (hrow r).summable
  have htot_sum : Summable (fun r : ℕ => ∑' L : ℕ, w r * f r L) := by
    simpa [fun r => (hrow r).tsum_eq] using hm_sum.summable
  have hprod : Summable (fun p : ℕ × ℕ => w p.1 * f p.1 p.2) :=
    (summable_prod_of_nonneg fun p => mul_nonneg (hw_nn p.1) (hf_nn p.1 p.2)).mpr
      ⟨hrow_sum, htot_sum⟩
  refine hprod.hasSum_iff.mpr ?_
  rw [hprod.tsum_prod' hrow_sum]
  simp_rw [fun r => (hrow r).tsum_eq]
  exact hm_sum.tsum_eq

theorem holdPMF_isDiscretePMF : IsDiscretePMF 2 holdPMF := by
  refine ⟨holdPMF_nonneg, ?_⟩
  rw [tsum_hold_subtype fun v hv => by unfold holdPMF; simp [hv]]
  have hgeom : HasSum (fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * 1) 1 := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
    convert hg using 1
    · ext r; ring
    · norm_num
  have hfib := hasSum_hold_fibers (A := 1)
    (fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r)
    (fun r => by positivity)
    pascalPrimeConv pascalPrimeConv_nonneg hasSum_pascalPrimeConv hgeom
  convert hfib.tsum_eq using 1
  refine tsum_congr fun p => ?_
  unfold holdPMF
  simp

/-- Helper identity for `∑ r, (1/4) * (3/4)^r * r = 3`. -/
private theorem hasSum_geom4_coe_mul :
    HasSum (fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * (r : ℝ)) 3 := by
  have h1 := (hasSum_coe_add_one_mul_pow (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  have h0 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  have hdiff := h1.sub h0
  have hfn : (fun r : ℕ => (1 / 4 : ℝ) * (((r + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ r) -
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r) = fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * (r : ℝ) := by
    ext r; push_cast; ring
  rw [hfn] at hdiff
  convert hdiff using 1
  norm_num

theorem holdPMF_mean_zero : pmfMean holdPMF 0 = 4 := by
  unfold pmfMean
  rw [tsum_hold_subtype fun v hv => by unfold holdPMF; simp [hv]]
  have hm : HasSum (fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * ((r : ℝ) + 1)) 4 := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
    convert hasSum_geom4_coe_mul.add hg using 1
    · ext r; ring
    · norm_num
  have hfib := hasSum_hold_fibers (A := 1)
    (fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r)
    (fun r => by positivity)
    (fun r L => ((r : ℝ) + 1) * pascalPrimeConv r L)
    (fun r L => mul_nonneg (by positivity) (pascalPrimeConv_nonneg r L))
    (fun r => by
      simpa [mul_one] using (hasSum_pascalPrimeConv r).mul_left ((r : ℝ) + 1))
    hm
  convert hfib.tsum_eq using 1
  refine tsum_congr fun p => ?_
  unfold holdPMF
  simp; ring

theorem holdPMF_mean_one : pmfMean holdPMF 1 = 16 := by
  unfold pmfMean
  rw [tsum_hold_subtype fun v hv => by unfold holdPMF; simp [hv]]
  have hm : HasSum (fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * ((r : ℝ) * (13 / 3) + 3)) 16 := by
    have hA := hasSum_geom4_coe_mul.mul_left (13 / 3 : ℝ)
    have hB := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (3 / 4 : ℝ)
    convert hA.add hB using 1
    · ext r; ring
    · norm_num
  have hfib := hasSum_hold_fibers (A := 1)
    (fun r : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r)
    (fun r => by positivity)
    (fun r L => ((L : ℝ) + 3) * pascalPrimeConv r L)
    (fun r L => mul_nonneg (by positivity) (pascalPrimeConv_nonneg r L))
    (fun r => by
      have h1 := hasSum_mul_pascalPrimeConv r
      have h2 := (hasSum_pascalPrimeConv r).mul_left (3 : ℝ)
      convert h1.add h2 using 1
      · ext L; ring
      · ring)
    hm
  convert hfib.tsum_eq using 1
  refine tsum_congr fun p => ?_
  unfold holdPMF
  simp; ring

theorem holdPMF_hasExpTail :
    HasExpTail holdPMF (Real.log (25 / 24) / 2) ((1 / 4 : ℝ) * (25 / 24 : ℝ) ^ 3) := by
  set c₀ : ℝ := Real.log (25 / 24) / 2
  set C₀ : ℝ := (1 / 4 : ℝ) * (25 / 24 : ℝ) ^ 3
  have hc₀_pos : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨hc₀_pos, hC₀_pos, fun v => ?_⟩
  by_cases hv : holdPMF v = 0
  · rw [hv]
    exact mul_nonneg hC₀_pos.le (Real.exp_pos _).le
  · obtain ⟨hv0, hv1, hv_sup⟩ := holdPMF_support hv
    obtain ⟨M, hM_nn, hM_bd, hconv_bd⟩ := pascalPrimeConv_mul_exp_le
    set r : ℕ := (v 0 - 1).toNat
    set S : ℕ := (v 1 - 3).toNat
    have hr_cast : (r : ℤ) + 1 = v 0 := by dsimp [r]; omega
    have hS_cast : (S : ℤ) + 3 = v 1 := by dsimp [S]; omega
    have hnorm_le : intVecL2Norm v ≤ 2 * (v 1 : ℝ) := by
      have hv_le : (v 0 : ℝ) ≤ (v 1 : ℝ) := by exact_mod_cast (by omega : v 0 ≤ v 1)
      have hv0_nn : (0 : ℝ) ≤ (v 0 : ℝ) := by exact_mod_cast (by omega : 0 ≤ v 0)
      have hv1_nn : (0 : ℝ) ≤ (v 1 : ℝ) := by exact_mod_cast (by omega : 0 ≤ v 1)
      unfold intVecL2Norm vecL2Norm
      rw [Fin.sum_univ_two]
      have hsq : (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 ≤ (2 * (v 1 : ℝ)) ^ 2 := by nlinarith
      exact le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq (by linarith)])
    have hexp_ge : ((25 / 24 : ℝ) ^ (S + 3))⁻¹ ≤ Real.exp (-c₀ * intVecL2Norm v) := by
      have hv1_eq : (v 1 : ℝ) = ((S + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : v 1 = (S : ℤ) + 3)
      have harg : -(2 * c₀ * ((S + 3 : ℕ) : ℝ)) ≤ -c₀ * intVecL2Norm v := by
        rw [← hv1_eq]
        nlinarith [hc₀_pos]
      refine le_trans ?_ (Real.exp_le_exp.mpr harg)
      have h2c : 2 * c₀ = Real.log (25 / 24) := by dsimp [c₀]; ring
      rw [h2c]
      have hneg : -(Real.log (25 / 24) * ((S + 3 : ℕ) : ℝ)) = -(((S + 3 : ℕ) : ℝ) * Real.log (25 / 24)) := by
        ring
      rw [hneg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hconv_rS := hconv_bd r S
    have hpow_r : ((3 / 4 : ℝ) * M) ^ r ≤ 1 :=
      pow_le_one₀ (mul_nonneg (by norm_num) hM_nn) (le_trans hM_bd (by norm_num))
    have hhold_eq : holdPMF v = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * pascalPrimeConv r S := by
      unfold holdPMF
      simp [hv0, hv1, r, S]
    rw [hhold_eq]
    have hpos_pow : (0 : ℝ) < (25 / 24 : ℝ) ^ S := by positivity
    calc
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * pascalPrimeConv r S
        ≤ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ r * (M ^ r * ((25 / 24 : ℝ) ^ S)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (le_mul_inv_iff₀ hpos_pow).mpr (by simpa [mul_comm] using hconv_rS)
      _ = (1 / 4 : ℝ) * ((3 / 4 : ℝ) * M) ^ r * ((25 / 24 : ℝ) ^ S)⁻¹ := by
          rw [mul_pow]; ring
      _ ≤ (1 / 4 : ℝ) * 1 * ((25 / 24 : ℝ) ^ S)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_r (by norm_num)) (by positivity)
      _ = C₀ * ((25 / 24 : ℝ) ^ (S + 3))⁻¹ := by
          dsimp [C₀]; rw [pow_add]; field_simp
      _ ≤ C₀ * Real.exp (-c₀ * intVecL2Norm v) := mul_le_mul_of_nonneg_left hexp_ge hC₀_pos.le

theorem holdPMF_isNonDegenerate : IsNonDegenerate holdPMF := by
  have hp0 : holdPMF ![1, 3] ≠ 0 := by unfold holdPMF; norm_num
  have hp1 : holdPMF ![2, 5] ≠ 0 := by unfold holdPMF; norm_num
  have hp2 : holdPMF ![2, 7] ≠ 0 := by unfold holdPMF; norm_num
  have hp3 : holdPMF ![2, 8] ≠ 0 := by unfold holdPMF; norm_num
  rintro ⟨H, a, hne_top, hmem⟩
  have h0 := hmem _ hp0
  have h1 := hmem _ hp1
  have h2 := hmem _ hp2
  have h3 := hmem _ hp3
  have he1 : ![0, 1] ∈ H := by
    convert H.sub_mem h3 h2 using 1
    ext i; fin_cases i <;> simp
  have he0 : ![1, 0] ∈ H := by
    have hdiff := H.sub_mem h1 h0
    have hsub := H.sub_mem hdiff (H.zsmul_mem he1 2)
    convert hsub using 1
    ext i; fin_cases i <;> simp
  apply hne_top
  rw [eq_top_iff]
  intro x _
  have hx : x = x 0 • ![(1 : ℤ), 0] + x 1 • ![(0 : ℤ), 1] := by
    ext i; fin_cases i <;> simp
  rw [hx]
  exact H.add_mem (H.zsmul_mem he0 (x 0)) (H.zsmul_mem he1 (x 1))

/-! ## 3. Tao (2022), Lemma 7.6 (`hold`): Pointwise & Tail Chernoff Concentration -/

/-- **Tao (2022), Lemma 7.6 (`hold`):**
    Two-dimensional Chernoff tail and local concentration bounds for `pmfConv holdPMF m`
    around mean `(4 m, 16 m)`, instantiated directly from Lemma 2.2 (`tao_lemma_2_2_pointwise`
    and `tao_lemma_2_2_tail`). -/
theorem tao_lemma_7_6_hold :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (m : ℕ) (L : Fin 2 → ℤ),
        pmfConv holdPMF m L ≤
          C * (max m 1 : ℝ) ^ (-(1 : ℝ)) *
            taoG m (c * vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 4 else 16)))) ∧
      (∀ (m : ℕ) (lam : ℝ), 0 ≤ lam →
        (∑' L : Fin 2 → ℤ,
          if lam ≤ vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 4 else 16))
          then pmfConv holdPMF m L else 0) ≤ C * taoG m (c * lam)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hpt⟩ :=
    tao_lemma_2_2_pointwise (d := 2) (by decide) holdPMF_isDiscretePMF holdPMF_hasExpTail holdPMF_isNonDegenerate
  obtain ⟨c₂, C₂, hc₂, hC₂, htail⟩ :=
    tao_lemma_2_2_tail (d := 2) (by decide) holdPMF_isDiscretePMF holdPMF_hasExpTail
  have hmean : ∀ i : Fin 2, pmfMean holdPMF i = if i = 0 then 4 else 16 := by
    intro i; fin_cases i
    · exact holdPMF_mean_zero
    · exact holdPMF_mean_one
  refine ⟨min c₁ c₂, max C₁ (2 * C₂), lt_min hc₁ hc₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_, ?_⟩
  · intro m L
    have hpt_m := hpt m L
    simp_rw [hmean] at hpt_m
    have hneg1 : -(2 : ℝ) / 2 = -1 := by norm_num
    have hpt_m' : pmfConv holdPMF m L ≤
        C₁ * (max m 1 : ℝ) ^ (-(1 : ℝ)) *
          taoG m (c₁ * vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 4 else 16))) := by
      simpa [hneg1] using hpt_m
    have hmono := taoG_mono_abs (n := m)
      (y := min c₁ c₂ * vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 4 else 16)))
      (x := c₁ * vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 4 else 16)))
      (by
        rw [abs_of_nonneg (mul_nonneg (lt_min hc₁ hc₂).le (vecL2Norm_nonneg _)),
          abs_of_nonneg (mul_nonneg hc₁.le (vecL2Norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (vecL2Norm_nonneg _))
    refine le_trans hpt_m' ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hmono
      (taoG_nonneg _ _) (by positivity)
  · intro m lam hlam
    have htail_m := htail m lam hlam
    simp_rw [hmean] at htail_m
    have hmono := taoG_mono_abs (n := m) (y := min c₁ c₂ * lam) (x := c₂ * lam) (by
      rw [abs_of_nonneg (mul_nonneg (lt_min hc₁ hc₂).le hlam),
        abs_of_nonneg (mul_nonneg hc₂.le hlam)]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hlam)
    refine le_trans htail_m ?_
    have hC2_le : C₂ * (2 : ℝ) ≤ max C₁ (2 * C₂) := by linarith [le_max_right C₁ (2 * C₂)]
    have hC2_nn : 0 ≤ C₂ * (2 : ℝ) := by linarith [hC₂]
    -- `tao_lemma_2_2_tail` outputs `C₂ * ↑2 * taoG m (c₂ * lam)` or `C₂ * taoG m (c₂ * lam)`; handle directly:
    have hC2_1 : C₂ ≤ max C₁ (2 * C₂) := le_trans (by linarith [hC₂]) hC2_le
    exact mul_le_mul hC2_1 hmono (taoG_nonneg _ _) (le_trans hC₂.le hC2_1)

/-! ## 4. Exact Pair-Expectation Envelope `taoQ` & Bridge to `pascalW` -/

/-- For any function `g : ℕ → ℝ`, `geomPairExpect g` equals `∑' b : ℕ, pascalW b * g b`. -/
theorem geomPairExpect_eq_pascal_tsum (g : ℕ → ℝ) :
    geomPairExpect g = ∑' b : ℕ, pascalW b * g b := by
  unfold geomPairExpect
  let f : ℕ → ℝ := fun b => pascalW b * g b
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f 1 = 0 := by simp [f]
  have hshift : (fun s : ℕ => ((s : ℝ) + 1) * (1 / 2 : ℝ) ^ (s + 2) * g (s + 2)) =
      fun s => f (s + 2) := by
    ext s
    have h2 : 2 ≤ s + 2 := by omega
    simp only [f, pascalW, h2, ↓reduceIte]
    have hsub : s + 2 - 1 = s + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
  rw [hshift]
  by_cases hsum : Summable (fun s : ℕ => f (s + 2))
  · have hf_sum : HasSum f (∑' s : ℕ, f (s + 2)) := by
      rw [← hasSum_nat_add_iff' 2]
      have h01 : ∑ i ∈ Finset.range 2, f i = 0 := by simp [Finset.sum_range_succ, h0, h1]
      rw [h01, sub_zero]
      exact hsum.hasSum
    exact hf_sum.tsum_eq.symm
  · have hnf : ¬ Summable f := fun hf => hsum ((summable_nat_add_iff 2).mpr hf)
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hnf]

/-- Exact finite-depth Fourier envelope `Q` along pair steps (`r` remaining pair steps down from
    level `n - 2 * (J - r)` to level `n - 2 * J`). -/
def taoQ (n : ℕ) (ξ : ZMod (3 ^ n)) (J : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | r + 1, l =>
      geomPairExpect (fun b =>
        geomPairFactor n (n - 2 * (J - (r + 1))) l b ξ * taoQ n ξ J r (l + b))

theorem taoQ_bounds (n : ℕ) (ξ : ZMod (3 ^ n)) (J r l : ℕ) :
    0 ≤ taoQ n ξ J r l ∧ taoQ n ξ J r l ≤ 1 := by
  induction r generalizing l with
  | zero => simp [taoQ]
  | @succ r ih =>
    unfold taoQ
    refine ⟨geomPairExpect_nonneg _ fun b _ => ?_, geomPairExpect_le_const 1 zero_le_one _ fun b _ => ?_⟩
    · exact mul_nonneg (geomPairFactor_nonneg _ _ _ _ _) (ih _).1
    · have h1 := geomPairFactor_le_one n (n - 2 * (J - (r + 1))) l b ξ
      have h2 := (ih (l + b)).2
      exact ⟨mul_nonneg (geomPairFactor_nonneg _ _ _ _ _) (ih _).1,
        (mul_le_mul h1 h2 (ih (l + b)).1 zero_le_one).trans_eq (mul_one _)⟩

/-- Helper lemma: geometric tuple expectation norm is at most `1` on unit-norm complex functions. -/
private theorem geomTupleExpect_norm_le_one' (k : ℕ) (G : List ℕ → ℂ) (hG : ∀ l, l.length = k → ‖G l‖ ≤ 1) :
    ‖geomTupleExpect k G‖ ≤ 1 := by
  induction k generalizing G with
  | zero => exact hG [] rfl
  | succ k ihk =>
    simp only [geomTupleExpect, geomExpect]
    have hsub : ∀ r : ℕ, ‖geomTupleExpect k (fun l => G ((r + 1) :: l))‖ ≤ 1 :=
      fun r => ihk _ fun l hl => hG _ (by simp [hl])
    have hsum1 : HasSum (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1)) 1 := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
      convert hg using 1
      · ext r; rw [pow_succ']
      · norm_num
    have hsn : Summable (fun r : ℕ => ‖(1 / 2 : ℂ) ^ (r + 1) * geomTupleExpect k (fun l => G ((r + 1) :: l))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hsum1.summable
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      exact mul_le_of_le_one_right (by positivity) (hsub r)
    refine le_trans (norm_tsum_le_tsum_norm hsn) ?_
    have hts := hsn.tsum_le_tsum (fun r => by
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      exact mul_le_of_le_one_right (by positivity) (hsub r)) hsum1.summable
    exact hts.trans_eq hsum1.tsum_eq

/-- Boundedness of `‖syracIterShiftChar n t L len ξ‖ ≤ 1`. -/
theorem norm_syracIterShiftChar_le_one' (n t L len : ℕ) (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftChar n t L len ξ‖ ≤ 1 := by
  unfold syracIterShiftChar
  refine geomTupleExpect_norm_le_one' len _ fun l _ => ?_
  exact le_of_eq (norm_stdChar _ _)

/-- Pointwise monotonicity of `geomPairExpect` for bounded non-negative functions. -/
theorem geomPairExpect_mono {f g : ℕ → ℝ}
    (hf0 : ∀ c, 2 ≤ c → 0 ≤ f c) (hfg : ∀ c, 2 ≤ c → f c ≤ g c) (hg1 : ∀ c, 2 ≤ c → g c ≤ 1) :
    geomPairExpect f ≤ geomPairExpect g := by
  unfold geomPairExpect
  have hsum_bd : Summable (fun s : ℕ => ((s + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) := by
    have h1 := (hasSum_coe_add_one_mul_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
    have hs : (fun s : ℕ => ((s + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) =
        fun s => (1 / 4 : ℝ) * (((s + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ s) := by
      ext s; rw [pow_add]; ring
    rw [hs]
    exact h1.summable
  have hsf : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * f (s + 2)) := by
    refine Summable.of_nonneg_of_le
      (fun s => mul_nonneg (by positivity) (hf0 _ (by omega)))
      (fun s => ?_) hsum_bd
    have hle1 : f (s + 2) ≤ 1 := le_trans (hfg _ (by omega)) (hg1 _ (by omega))
    simpa [Nat.cast_add, Nat.cast_one] using mul_le_of_le_one_right (by positivity) hle1
  have hsg : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)) := by
    refine Summable.of_nonneg_of_le
      (fun s => mul_nonneg (by positivity) (le_trans (hf0 _ (by omega)) (hfg _ (by omega))))
      (fun s => ?_) hsum_bd
    simpa [Nat.cast_add, Nat.cast_one] using mul_le_of_le_one_right (by positivity) (hg1 _ (by omega))
  exact hsf.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (hfg _ (by omega)) (by positivity)) hsg

/-- `taoQ n ξ J r l` bounds `‖syracIterShiftChar n (2 * (J - r)) l (2 * r + rem) ξ‖`. -/
theorem norm_syracIterShiftChar_le_taoQ {n rem J : ℕ} (ξ : ZMod (3 ^ n))
    {r : ℕ} (hr : r ≤ J) (hJn : 2 * J ≤ n) (l : ℕ) :
    ‖syracIterShiftChar n (2 * (J - r)) l (2 * r + rem) ξ‖ ≤ taoQ n ξ J r l := by
  induction r generalizing l with
  | zero =>
    unfold taoQ
    exact norm_syracIterShiftChar_le_one' _ _ _ _ _
  | @succ r ih =>
    unfold taoQ
    have hpair := syracIterShiftChar_pair_step_le n (2 * (J - (r + 1))) l r rem (by omega) ξ
    have ht_eq : 2 * (J - (r + 1)) + 2 = 2 * (J - r) := by omega
    rw [ht_eq] at hpair
    refine le_trans hpair ?_
    refine geomPairExpect_mono (fun c _ => mul_nonneg (geomPairFactor_nonneg _ _ _ _ _) (norm_nonneg _))
      (fun c _ => mul_le_mul_of_nonneg_left (ih (by omega) (l + c)) (geomPairFactor_nonneg _ _ _ _ _))
      (fun c _ => mul_le_one₀ (geomPairFactor_le_one _ _ _ _ _) (taoQ_bounds _ _ _ _ _).1
        (taoQ_bounds _ _ _ _ _).2)

/-- At any white point `(n - 2 * (J - (r + 1)), l + 2)`, one `taoQ` step contracts to `≤ whiteBeta`. -/
theorem taoQ_le_whiteBeta_of_white {n J r l : ℕ} {ξ : ZMod (3 ^ n)}
    (hwhite : isWhite n (n - 2 * (J - (r + 1))) (l + 2) ξ) :
    taoQ n ξ J (r + 1) l ≤ whiteBeta := by
  unfold taoQ
  have hsplit : geomPairExpect (fun b => geomPairFactor n (n - 2 * (J - (r + 1))) l b ξ * taoQ n ξ J r (l + b)) ≤
      geomPairExpect (fun b => if b = 3 then whiteRho else 1) := by
    refine geomPairExpect_mono (fun c _ => mul_nonneg (geomPairFactor_nonneg _ _ _ _ _) (taoQ_bounds _ _ _ _ _).1)
      (fun c _ => ?_) (fun c _ => by split_ifs; exact whiteRho_pos_lt_one.2.le; exact le_rfl)
    split_ifs with hc3
    · subst hc3
      have hrho := geomPairFactor_white_three_le hwhite.2.1 hwhite.1 ξ hwhite.2.2
      exact (mul_le_mul hrho (taoQ_bounds _ _ _ _ _).2 (taoQ_bounds _ _ _ _ _).1
        whiteRho_pos_lt_one.1.le).trans_eq (mul_one _)
    · exact mul_le_one₀ (geomPairFactor_le_one _ _ _ _ _) (taoQ_bounds _ _ _ _ _).1 (taoQ_bounds _ _ _ _ _).2
  refine le_trans hsplit ?_
  rw [geomPairExpect_eq_pascal_tsum]
  have hfn : (fun b : ℕ => pascalW b * if b = 3 then whiteRho else (1 : ℝ)) =
      fun b => pascalW b - if b = 3 then (1 - whiteRho) * (1 / 4 : ℝ) else 0 := by
    ext b
    split_ifs with hb
    · subst hb; rw [pascalW_three]; ring
    · ring
  rw [hfn]
  have h3 : HasSum (fun b : ℕ => if b = 3 then (1 - whiteRho) * (1 / 4 : ℝ) else 0)
      ((1 - whiteRho) * (1 / 4 : ℝ)) := hasSum_ite_eq 3 _
  have hdiff := (hasSum_pascalW.sub h3).tsum_eq
  rw [hdiff]
  unfold whiteBeta
  exact le_of_eq (by ring)

/-! ## 5. Stopped Process `Stop` (`stopPre`, `stopAt`) & Lemma 7.7 -/

/-- Exact pre-stopping walk weight after `m` `Hold` steps without reaching height `R`. -/
def stopPre : ℕ → ℕ → (Fin 2 → ℤ) → ℝ
  | 0, R, v => if 1 ≤ R ∧ v = 0 then 1 else 0
  | m + 1, R, v => if v 0 < (R : ℤ) then
      ∑' u : Fin 2 → ℤ, (if 1 ≤ u 0 then stopPre m R (v - u) * holdPMF u else 0)
    else 0

theorem stopPre_nonneg (m R : ℕ) (v : Fin 2 → ℤ) : 0 ≤ stopPre m R v := by
  induction m generalizing v with
  | zero => unfold stopPre; split_ifs <;> norm_num
  | @succ m ih =>
    unfold stopPre
    split_ifs
    · exact tsum_nonneg fun u => by split_ifs; exact mul_nonneg (ih _) (holdPMF_nonneg u); exact le_rfl
    · exact le_rfl

theorem stopPre_support {m R : ℕ} {v : Fin 2 → ℤ} (h : stopPre m R v ≠ 0) :
    (m : ℤ) ≤ v 0 ∧ v 0 < (R : ℤ) ∧ 1 ≤ R := by
  induction m generalizing v with
  | zero =>
    unfold stopPre at h
    split_ifs at h with hr
    · rw [hr.2]; simp; omega
    · contradiction
  | @succ m ih =>
    unfold stopPre at h
    split_ifs at h with hvR
    · by_contra hnot
      have hz_fn : (fun u : Fin 2 → ℤ => if 1 ≤ u 0 then stopPre m R (v - u) * holdPMF u else 0) =
          fun _ => 0 := by
        ext u
        split_ifs with hu1
        · by_cases hs : stopPre m R (v - u) = 0
          · simp [hs]
          · obtain ⟨hm_le, _, hR1⟩ := ih hs
            exfalso; apply hnot
            refine ⟨by push_cast; simp at hm_le; omega, hvR, hR1⟩
        · rfl
      exact h (by rw [hz_fn, tsum_zero])
    · contradiction

theorem stopPre_eq_zero_of_le {m R : ℕ} (hRm : R ≤ m) (v : Fin 2 → ℤ) : stopPre m R v = 0 := by
  by_contra h
  obtain ⟨hm_le, hvR, _⟩ := stopPre_support h
  omega

theorem stopPre_le_pmfConv (m R : ℕ) (v : Fin 2 → ℤ) : stopPre m R v ≤ pmfConv holdPMF m v := by
  induction m generalizing v with
  | zero =>
    by_cases h1 : 1 ≤ R <;> by_cases hv : v = 0 <;> simp [stopPre, pmfConv, h1, hv]
  | @succ m ih =>
    unfold stopPre pmfConv
    split_ifs with hvR
    · have hsum_conv : Summable (fun u : Fin 2 → ℤ => holdPMF u * pmfConv holdPMF m (v - u)) :=
        Summable.of_nonneg_of_le
          (fun u => mul_nonneg (holdPMF_nonneg u) (pmfConv_nonneg holdPMF_nonneg _ _))
          (fun u => mul_le_of_le_one_right (holdPMF_nonneg u)
            (pmfConv_le_one holdPMF_isDiscretePMF _ _))
          holdPMF_isDiscretePMF.summable
      have hsum_pre : Summable (fun u : Fin 2 → ℤ =>
          if 1 ≤ u 0 then stopPre m R (v - u) * holdPMF u else 0) :=
        Summable.of_nonneg_of_le (fun u => by
          split_ifs
          · exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg u)
          · exact le_rfl)
          (fun u => by
            split_ifs
            · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (ih (v - u)) (holdPMF_nonneg u)
            · exact mul_nonneg (holdPMF_nonneg u) (pmfConv_nonneg holdPMF_nonneg _ _))
          hsum_conv
      exact hsum_pre.tsum_le_tsum (fun u => by
        split_ifs
        · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (ih (v - u)) (holdPMF_nonneg u)
        · exact mul_nonneg (holdPMF_nonneg u) (pmfConv_nonneg holdPMF_nonneg _ _)) hsum_conv
    · exact pmfConv_nonneg holdPMF_nonneg (m + 1) v

theorem stopPre_summable (m R : ℕ) : Summable (stopPre m R) :=
  Summable.of_nonneg_of_le (stopPre_nonneg m R) (stopPre_le_pmfConv m R)
    (pmfConv_isDiscretePMF holdPMF_isDiscretePMF m).summable

/-- Stopped `Hold` process `Stop_r` crossing vertical threshold `r` (`v 0 ≥ r`). -/
def stopAt : ℕ → (Fin 2 → ℤ) → ℝ
  | 0, v => if v = 0 then 1 else 0
  | r + 1, v => if (r + 1 : ℤ) ≤ v 0 then
      ∑ m ∈ Finset.range (r + 1), ∑' w : Fin 2 → ℤ, stopPre m (r + 1) w * holdPMF (v - w)
    else 0

theorem stopAt_nonneg (r : ℕ) (v : Fin 2 → ℤ) : 0 ≤ stopAt r v := by
  induction r with
  | zero => simp only [stopAt]; split_ifs <;> norm_num
  | succ r _ =>
    simp only [stopAt]; split_ifs
    · exact Finset.sum_nonneg fun m _ => tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
    · exact le_rfl

theorem stopAt_support_ge {r : ℕ} {v : Fin 2 → ℤ} (h : stopAt r v ≠ 0) : (r : ℤ) ≤ v 0 := by
  induction r with
  | zero =>
    simp only [stopAt] at h
    split_ifs at h with hv
    · rw [hv]; simp
    · contradiction
  | succ r _ =>
    simp only [stopAt] at h
    split_ifs at h with hv
    · exact_mod_cast hv
    · contradiction

/-- Local Finset sum swap with `tsum` for real functions. -/
private theorem tsum_finset_sum' {α ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Summable (f i)) :
    ∑' a : α, ∑ i ∈ s, f i a = ∑ i ∈ s, ∑' a : α, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hsum_j : Summable (f j) := hf j (Finset.mem_insert_self j s)
    have hsum_s : Summable (fun a => ∑ i ∈ s, f i a) :=
      summable_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun a : α => ∑ i ∈ insert j s, f i a) = fun a => f j a + ∑ i ∈ s, f i a := by
      ext a; rw [Finset.sum_insert hj]
    rw [hfn, hsum_j.tsum_add hsum_s, Finset.sum_insert hj,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Bijection `(w, u) ↦ (w + u, w)` on `ℤ² × ℤ²`. -/
private def convSwapEquiv : (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) where
  toFun p := (p.1 + p.2, p.1)
  invFun q := (q.2, q.1 - q.2)
  left_inv p := by ext i <;> simp
  right_inv q := by ext i <;> simp

@[simp] private theorem convSwapEquiv_apply (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    convSwapEquiv p = (p.1 + p.2, p.1) := rfl

@[simp] private theorem convSwapEquiv_symm_apply (q : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    convSwapEquiv.symm q = (q.2, q.1 - q.2) := rfl

private theorem summable_conv_swap2 (a b : (Fin 2 → ℤ) → ℝ)
    (hF : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a p.1 * b p.2)) :
    Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a q.2 * b (q.1 - q.2)) := by
  have hc : Summable ((fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a q.2 * b (q.1 - q.2)) ∘ ⇑convSwapEquiv) :=
    hF.congr fun p => by simp only [Function.comp_apply, convSwapEquiv_apply, add_sub_cancel_left]
  exact (convSwapEquiv.summable_iff).mp hc

private theorem summable_conv_swap3 (a b w : (Fin 2 → ℤ) → ℝ)
    (hF : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a p.1 * b p.2 * w (p.1 + p.2))) :
    Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => w q.1 * (a q.2 * b (q.1 - q.2))) := by
  have hc : Summable ((fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => w q.1 * (a q.2 * b (q.1 - q.2))) ∘ ⇑convSwapEquiv) :=
    hF.congr fun p => by simp only [Function.comp_apply, convSwapEquiv_apply, add_sub_cancel_left]; ring
  exact (convSwapEquiv.summable_iff).mp hc

private theorem tsum_conv_swap3 (a b w : (Fin 2 → ℤ) → ℝ) :
    (∑' q : (Fin 2 → ℤ) × (Fin 2 → ℤ), w q.1 * (a q.2 * b (q.1 - q.2))) =
      ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), a p.1 * b p.2 * w (p.1 + p.2) := by
  rw [← convSwapEquiv.tsum_eq]
  exact tsum_congr fun p => by simp only [convSwapEquiv_apply, add_sub_cancel_left]; ring

private theorem conv_flip_tsum (a b : (Fin 2 → ℤ) → ℝ) (v : Fin 2 → ℤ) :
    (∑' w : Fin 2 → ℤ, a w * b (v - w)) = ∑' u : Fin 2 → ℤ, a (v - u) * b u := by
  let f_inv : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun w => v - w
      invFun := fun u => v - u
      left_inv := fun w => by simp
      right_inv := fun u => by simp }
  exact (tsum_congr fun w => by simp [f_inv, sub_sub_cancel]).symm.trans
    (f_inv.tsum_eq fun u => a (v - u) * b u)

private theorem stopPre_succ_add_exitT (m R : ℕ) (v : Fin 2 → ℤ) :
    stopPre (m + 1) R v + (if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0) =
      ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) := by
  have honly1 : (∑' u : Fin 2 → ℤ, stopPre m R (v - u) * holdPMF u) =
      ∑' u : Fin 2 → ℤ, (if 1 ≤ u 0 then stopPre m R (v - u) * holdPMF u else 0) := by
    refine tsum_congr fun u => ?_
    by_cases hu1 : 1 ≤ u 0
    · simp [hu1]
    · by_cases hz : holdPMF u = 0
      · simp [hu1, hz]
      · exact absurd (holdPMF_support hz).1 hu1
  rw [stopPre]
  by_cases hvR : v 0 < (R : ℤ)
  · have hvR' : ¬ (R : ℤ) ≤ v 0 := by omega
    rw [if_pos hvR, if_neg hvR', add_zero, ← honly1, ← conv_flip_tsum]
  · have hvR' : (R : ℤ) ≤ v 0 := by omega
    rw [if_neg hvR, if_pos hvR', zero_add]

/-- Generic nonnegative weighted convolution swap. -/
private theorem tsum_conv_swap_nonneg (a b : (Fin 2 → ℤ) → ℝ)
    (ha0 : ∀ w, 0 ≤ a w) (hb0 : ∀ u, 0 ≤ b u)
    (ha : Summable a) (hb : Summable b) (hb_bd : ∀ u, b u ≤ 1) :
    (∑' v : Fin 2 → ℤ, ∑' w : Fin 2 → ℤ, a w * b (v - w)) = (∑' w, a w) * (∑' u, b u) := by
  have hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a p.1 * b p.2) :=
    (summable_prod_of_nonneg fun p => mul_nonneg (ha0 p.1) (hb0 p.2)).mpr
      ⟨fun w => hb.mul_left (a w), by
        simp_rw [tsum_mul_left]
        exact ha.mul_right _⟩
  have hsum_vw : Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a q.2 * b (q.1 - q.2)) :=
    summable_conv_swap2 a b hprod
  have htsum_eq : ∑' q : (Fin 2 → ℤ) × (Fin 2 → ℤ), a q.2 * b (q.1 - q.2) =
      (∑' w, a w) * (∑' u, b u) := by
    calc
      ∑' q : (Fin 2 → ℤ) × (Fin 2 → ℤ), a q.2 * b (q.1 - q.2)
        = ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), a p.1 * b p.2 := by
          rw [← convSwapEquiv.tsum_eq]
          refine tsum_congr fun p => ?_
          simp [convSwapEquiv_apply, add_sub_cancel_left]
      _ = ∑' w : Fin 2 → ℤ, ∑' u : Fin 2 → ℤ, a w * b u := hprod.tsum_prod' fun w => hb.mul_left (a w)
      _ = ∑' w : Fin 2 → ℤ, a w * (∑' u : Fin 2 → ℤ, b u) := by simp_rw [tsum_mul_left]
      _ = (∑' w, a w) * (∑' u, b u) := tsum_mul_right
  have hrow_v : ∀ v : Fin 2 → ℤ, Summable (fun w : Fin 2 → ℤ => a w * b (v - w)) := fun v =>
    Summable.of_nonneg_of_le (fun w => mul_nonneg (ha0 w) (hb0 _))
      (fun w => mul_le_of_le_one_right (ha0 w) (hb_bd _)) ha
  rw [← htsum_eq, hsum_vw.tsum_prod' hrow_v]

theorem stopAt_isDiscretePMF (r : ℕ) : IsDiscretePMF 2 (stopAt r) := by
  refine ⟨stopAt_nonneg r, ?_⟩
  cases r with
  | zero =>
    convert (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).tsum_eq using 1
    refine tsum_congr fun v => by simp [stopAt, eq_comm]
  | succ r =>
    set R : ℕ := r + 1
    let exitT : ℕ → (Fin 2 → ℤ) → ℝ := fun m v =>
      if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0
    have hexit_nn : ∀ m v, 0 ≤ exitT m v := fun m v => by
      dsimp [exitT]; split_ifs
      · exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
      · exact le_rfl
    have hhold_le1 : ∀ u, holdPMF u ≤ 1 := fun u =>
      (holdPMF_isDiscretePMF.summable.le_tsum u fun _ _ => holdPMF_nonneg _).trans_eq
        holdPMF_isDiscretePMF.tsum_eq_one
    have hconv_eq : ∀ m : ℕ,
        (∑' v : Fin 2 → ℤ, ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) =
          ∑' w : Fin 2 → ℤ, stopPre m R w := fun m => by
      have hs := tsum_conv_swap_nonneg (stopPre m R) holdPMF
        (stopPre_nonneg m R) holdPMF_nonneg (stopPre_summable m R) holdPMF_isDiscretePMF.summable
        hhold_le1
      simpa [holdPMF_isDiscretePMF.tsum_eq_one] using hs
    have hsplit_v : ∀ m v,
        stopPre (m + 1) R v + exitT m v =
          ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) := fun m v =>
      stopPre_succ_add_exitT m R v
    have hsrhs : ∀ m : ℕ,
        Summable (fun v : Fin 2 → ℤ => ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) := fun m => by
      have hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => stopPre m R p.1 * holdPMF p.2) :=
        (summable_prod_of_nonneg fun p => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)).mpr
          ⟨fun w => holdPMF_isDiscretePMF.summable.mul_left (stopPre m R w),
            by simp_rw [tsum_mul_left]; exact (stopPre_summable m R).mul_right _⟩
      have hvw : Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => stopPre m R q.2 * holdPMF (q.1 - q.2)) :=
        summable_conv_swap2 (stopPre m R) holdPMF hprod
      exact ((summable_prod_of_nonneg fun q => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)).mp hvw).2
    have hs_exit : ∀ m : ℕ, Summable (exitT m) := fun m =>
      Summable.of_nonneg_of_le (hexit_nn m) (fun v => by
        rw [← hsplit_v m v]; linarith only [stopPre_nonneg (m + 1) R v]) (hsrhs m)
    have hstep_sum : ∀ m : ℕ,
        (∑' v : Fin 2 → ℤ, stopPre (m + 1) R v) + (∑' v : Fin 2 → ℤ, exitT m v) =
          ∑' w : Fin 2 → ℤ, stopPre m R w := fun m => by
      rw [← (stopPre_summable (m + 1) R).tsum_add (hs_exit m)]
      simp_rw [hsplit_v m]
      exact hconv_eq m
    have htele : ∀ M : ℕ,
        (∑' v : Fin 2 → ℤ, stopPre M R v) + ∑ m ∈ Finset.range M, (∑' v : Fin 2 → ℤ, exitT m v) =
          ∑' v : Fin 2 → ℤ, stopPre 0 R v := fun M => by
      induction M with
      | zero => simp
      | @succ M ih =>
        rw [Finset.sum_range_succ]
        linarith only [ih, hstep_sum M]
    have h0 : ∑' v : Fin 2 → ℤ, stopPre 0 R v = 1 := by
      have hfn : stopPre 0 R = fun v => if v = 0 then (1 : ℝ) else 0 := by
        ext v; unfold stopPre; simp [R]
      rw [hfn]
      exact (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).tsum_eq
    have hR0 : ∑' v : Fin 2 → ℤ, stopPre R R v = 0 := by
      have hz : stopPre R R = fun _ => 0 := funext fun v => stopPre_eq_zero_of_le (le_refl R) v
      rw [hz, tsum_zero]
    have htot := htele R
    rw [h0, hR0, zero_add] at htot
    have hstop_eq : stopAt (r + 1) = fun v => ∑ m ∈ Finset.range R, exitT m v := by
      ext v; unfold stopAt; dsimp [exitT, R]; split_ifs <;> simp
    rw [hstop_eq, tsum_finset_sum' (Finset.range R) fun m _ => hs_exit m]
    exact htot

/-- Exact memoryless first-coordinate marginal of `holdPMF`:
    for `g ≥ 1`, `∑' u with g + K ≤ u 0, holdPMF u = (3/4)^K * ∑' u with g ≤ u 0, holdPMF u`. -/
private theorem holdPMF_tail_first_shift (g K : ℕ) (hg : 1 ≤ g) :
    (∑' u : Fin 2 → ℤ, if (g + K : ℤ) ≤ u 0 then holdPMF u else 0) =
      (3 / 4 : ℝ) ^ K * (∑' u : Fin 2 → ℤ, if (g : ℤ) ≤ u 0 then holdPMF u else 0) := by
  have hcol : ∀ k : ℕ, (∑' S : ℕ, holdPMF ![((k : ℤ) + 1), ((S : ℤ) + 3)]) =
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k := fun k => by
    have hfn : (fun S : ℕ => holdPMF ![((k : ℤ) + 1), ((S : ℤ) + 3)]) =
        fun S => ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k) * pascalPrimeConv k S := by
      ext S; unfold holdPMF; simp
    rw [hfn, tsum_mul_left, (hasSum_pascalPrimeConv k).tsum_eq, mul_one]
  have hslice : ∀ T : ℕ, 1 ≤ T →
      (∑' u : Fin 2 → ℤ, if (T : ℤ) ≤ u 0 then holdPMF u else 0) = (3 / 4 : ℝ) ^ (T - 1) := by
    intro T hT
    rw [tsum_hold_subtype fun v hv => by split_ifs; unfold holdPMF; simp [hv]; rfl]
    have hrow_sum : ∀ k : ℕ,
        Summable (fun S : ℕ => if (T : ℤ) ≤ ((k : ℤ) + 1) then holdPMF ![((k : ℤ) + 1), ((S : ℤ) + 3)] else 0) :=
      fun k => by
        by_cases hk : (T : ℤ) ≤ (k : ℤ) + 1
        · simp [hk]
          exact ((hasSum_pascalPrimeConv k).mul_left ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k)).summable.congr
            fun S => by unfold holdPMF; simp
        · simp [hk, summable_zero]
    have hcol_T : ∀ k : ℕ,
        (∑' S : ℕ, if (T : ℤ) ≤ ((k : ℤ) + 1) then holdPMF ![((k : ℤ) + 1), ((S : ℤ) + 3)] else 0) =
          if T - 1 ≤ k then (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k else 0 := fun k => by
      split_ifs with h1 h2
      · simpa [h1] using hcol k
      · exfalso; omega
      · exfalso; omega
      · simp
    have htot_sum : Summable (fun k : ℕ => if T - 1 ≤ k then (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs; exact le_rfl; positivity)
        ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
          (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (1 / 4 : ℝ)).summable
    have hprod : Summable (fun p : ℕ × ℕ =>
        if (T : ℤ) ≤ ((p.1 : ℤ) + 1) then holdPMF ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] else 0) :=
      (summable_prod_of_nonneg fun p => by split_ifs; exact holdPMF_nonneg _; exact le_rfl).mpr
        ⟨hrow_sum, by simpa [hcol_T] using htot_sum⟩
    have hswap_eq := hprod.tsum_prod' hrow_sum
    have hswap_fn : (∑' p : ℕ × ℕ, if (T : ℤ) ≤ ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] 0 then holdPMF ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] else 0) =
        ∑' p : ℕ × ℕ, if (T : ℤ) ≤ ((p.1 : ℤ) + 1) then holdPMF ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] else 0 := rfl
    rw [hswap_fn, hswap_eq]
    simp_rw [hcol_T]
    have hshift : (∑' k : ℕ, if T - 1 ≤ k then (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k else 0) =
        ∑' d : ℕ, (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (d + (T - 1)) := by
      let e : ℕ ≃ {k : ℕ // T - 1 ≤ k} :=
        { toFun := fun d => ⟨d + (T - 1), by omega⟩
          invFun := fun k => k.1 - (T - 1)
          left_inv := fun d => by simp
          right_inv := fun k => Subtype.ext (by have := k.2; simp; omega) }
      have h1 : (∑' k : ℕ, if T - 1 ≤ k then (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k else 0) =
          ∑' x : {k : ℕ // T - 1 ≤ k}, (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ x.1 :=
        (tsum_congr fun k => by
          dsimp [Set.indicator]; split_ifs <;> rfl).trans
          (tsum_subtype {k : ℕ | T - 1 ≤ k} (fun k => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k)).symm
      rw [h1, ← e.tsum_eq]
      rfl
    rw [hshift]
    have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_left ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (T - 1))
    convert hgeom.tsum_eq using 1
    · refine tsum_congr fun d => ?_; rw [pow_add]; ring
    · ring
  have h1 := hslice (g + K) (by omega)
  have h2 := hslice g hg
  have hcon1 : ∀ u : Fin 2 → ℤ, ((g + K : ℕ) : ℤ) ≤ u 0 ↔ (g : ℤ) + (K : ℤ) ≤ u 0 := fun u => by
    push_cast; rfl
  simp_rw [hcon1] at h1
  rw [h1, h2, show g + K - 1 = K + (g - 1) by omega, pow_add]

/-- Weighted convolution swap for arbitrary nonnegative functions on `ℤ²`. -/
private theorem tsum_conv_swap_weight (a b wfn : (Fin 2 → ℤ) → ℝ)
    (ha0 : ∀ w, 0 ≤ a w) (hb0 : ∀ u, 0 ≤ b u) (hw0 : ∀ v, 0 ≤ wfn v)
    (hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a p.1 * b p.2 * wfn (p.1 + p.2))) :
    (∑' v : Fin 2 → ℤ, wfn v * ∑' w : Fin 2 → ℤ, a w * b (v - w)) =
      ∑' w : Fin 2 → ℤ, a w * ∑' u : Fin 2 → ℤ, b u * wfn (w + u) := by
  have hsum_vw : Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      wfn q.1 * (a q.2 * b (q.1 - q.2))) :=
    summable_conv_swap3 a b wfn hprod
  have hrow_v : ∀ v : Fin 2 → ℤ, Summable (fun w : Fin 2 → ℤ => wfn v * (a w * b (v - w))) :=
    ((summable_prod_of_nonneg fun q => mul_nonneg (hw0 q.1) (mul_nonneg (ha0 q.2) (hb0 _))).mp hsum_vw).1
  have hprod' : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a p.1 * (b p.2 * wfn (p.1 + p.2))) :=
    hprod.congr fun p => mul_assoc _ _ _
  have hrow_w : ∀ w : Fin 2 → ℤ, Summable (fun u : Fin 2 → ℤ => a w * (b u * wfn (w + u))) :=
    ((summable_prod_of_nonneg fun p => mul_nonneg (ha0 p.1) (mul_nonneg (hb0 p.2) (hw0 _))).mp hprod').1
  have hLHS : (∑' v : Fin 2 → ℤ, wfn v * ∑' w : Fin 2 → ℤ, a w * b (v - w)) =
      ∑' q : (Fin 2 → ℤ) × (Fin 2 → ℤ), wfn q.1 * (a q.2 * b (q.1 - q.2)) := by
    simp_rw [← tsum_mul_left]
    exact (hsum_vw.tsum_prod' hrow_v).symm
  have hRHS : (∑' w : Fin 2 → ℤ, a w * ∑' u : Fin 2 → ℤ, b u * wfn (w + u)) =
      ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), a p.1 * b p.2 * wfn (p.1 + p.2) := by
    simp_rw [← tsum_mul_left]
    calc
      ∑' w : Fin 2 → ℤ, ∑' u : Fin 2 → ℤ, a w * (b u * wfn (w + u))
        = ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), a p.1 * (b p.2 * wfn (p.1 + p.2)) :=
          (hprod'.tsum_prod' hrow_w).symm
      _ = ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), a p.1 * b p.2 * wfn (p.1 + p.2) :=
          tsum_congr fun p => (mul_assoc _ _ _).symm
  rw [hLHS, hRHS, ← convSwapEquiv.tsum_eq]
  refine tsum_congr fun p => ?_
  simp [convSwapEquiv_apply, add_sub_cancel_left]; ring

/-- Closed-form geometric overshoot tail bound: `P_{stopAt r}(v 0 ≥ r + K) ≤ (3 / 4) ^ K`. -/
theorem stopAt_overshoot_tail (r K : ℕ) :
    (∑' v : Fin 2 → ℤ, if (r + K : ℤ) ≤ v 0 then stopAt r v else 0) ≤ (3 / 4 : ℝ) ^ K := by
  induction r with
  | zero =>
    cases K with
    | zero =>
      simp only [Nat.cast_zero, add_zero, pow_zero]
      have hle : ∀ v : Fin 2 → ℤ, (if (0 : ℤ) ≤ v 0 then stopAt 0 v else 0) ≤ stopAt 0 v := fun v => by
        split_ifs; exact le_rfl; exact stopAt_nonneg 0 v
      have hs : Summable (fun v => if (0 : ℤ) ≤ v 0 then stopAt 0 v else 0) :=
        Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg 0 v; exact le_rfl)
          hle (stopAt_isDiscretePMF 0).summable
      exact (hs.tsum_le_tsum hle (stopAt_isDiscretePMF 0).summable).trans_eq (stopAt_isDiscretePMF 0).tsum_eq_one
    | succ K =>
      have hz : (fun v : Fin 2 → ℤ => if ((0 : ℕ) + (K + 1 : ℕ) : ℤ) ≤ v 0 then stopAt 0 v else 0) =
          fun _ => 0 := by
        ext v; split_ifs with h
        · by_cases hv : v = 0
          · subst hv; simp at h; omega
          · simp [stopAt, hv]
        · rfl
      rw [hz, tsum_zero]
      positivity
  | succ r _ =>
    set R : ℕ := r + 1
    let exitT : ℕ → (Fin 2 → ℤ) → ℝ := fun m v =>
      if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0
    have hstep : ∀ (T : ℕ) (_hRT : R ≤ T) (m : ℕ),
        (∑' v : Fin 2 → ℤ, (if (T : ℤ) ≤ v 0 then (1 : ℝ) else 0) * ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) =
          ∑' w : Fin 2 → ℤ, stopPre m R w *
            ∑' u : Fin 2 → ℤ, (if (T : ℤ) ≤ (w + u) 0 then holdPMF u else 0) := by
      intro T _ m
      have hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          stopPre m R p.1 * holdPMF p.2 * (if (T : ℤ) ≤ (p.1 + p.2) 0 then (1 : ℝ) else 0)) := by
        have hbase : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => stopPre m R p.1 * holdPMF p.2) :=
          (summable_prod_of_nonneg fun p => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)).mpr
            ⟨fun w => holdPMF_isDiscretePMF.summable.mul_left (stopPre m R w),
              by simp_rw [tsum_mul_left]; exact (stopPre_summable m R).mul_right _⟩
        refine Summable.of_nonneg_of_le (fun p => by
          split_ifs
          · exact mul_nonneg (mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)) zero_le_one
          · exact mul_nonneg (mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)) le_rfl)
          (fun p => by
            split_ifs
            · rw [mul_one]
            · rw [mul_zero]; exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))
          hbase
      have hsw := tsum_conv_swap_weight (stopPre m R) holdPMF (fun v => if (T : ℤ) ≤ v 0 then 1 else 0)
        (stopPre_nonneg m R) holdPMF_nonneg (fun v => by split_ifs <;> norm_num) hprod
      simpa [mul_ite, mul_one, mul_zero] using hsw
    have hexit_rel : ∀ m : ℕ,
        (∑' v : Fin 2 → ℤ, if (R + K : ℤ) ≤ v 0 then exitT m v else 0) =
          (3 / 4 : ℝ) ^ K * ∑' v : Fin 2 → ℤ, exitT m v := fun m => by
      have hLHS_eq : (fun v : Fin 2 → ℤ => if (R + K : ℤ) ≤ v 0 then exitT m v else 0) =
          fun v => (if ((R + K : ℕ) : ℤ) ≤ v 0 then (1 : ℝ) else 0) *
            ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) := by
        ext v; dsimp [exitT]
        by_cases h1 : (R + K : ℤ) ≤ v 0
        · have h2 : (R : ℤ) ≤ v 0 := by omega
          have h1' : ((R + K : ℕ) : ℤ) ≤ v 0 := by exact_mod_cast h1
          simp [h1, h2, h1']
        · have h1' : ¬ ((R + K : ℕ) : ℤ) ≤ v 0 := by exact_mod_cast h1
          simp [h1, h1']
      have hRHS_eq : exitT m = fun v => (if (R : ℤ) ≤ v 0 then (1 : ℝ) else 0) *
          ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) := by
        ext v; dsimp [exitT]; split_ifs <;> simp
      rw [hLHS_eq, hstep (R + K) (by omega) m, hRHS_eq, hstep R le_rfl m, ← tsum_mul_left]
      refine tsum_congr fun w => ?_
      by_cases hw : stopPre m R w = 0
      · simp [hw]
      · obtain ⟨_, hwR, _⟩ := stopPre_support hw
        set g : ℕ := (R - w 0).toNat
        have hg1 : 1 ≤ g := by dsimp [g]; omega
        have hcond1 : ∀ u : Fin 2 → ℤ, ((R + K : ℕ) : ℤ) ≤ (w + u) 0 ↔ (g + K : ℤ) ≤ u 0 := fun u => by
          simp [g]; omega
        have hcond2 : ∀ u : Fin 2 → ℤ, (R : ℤ) ≤ (w + u) 0 ↔ (g : ℤ) ≤ u 0 := fun u => by
          simp [g]; omega
        simp_rw [hcond1, hcond2]
        rw [holdPMF_tail_first_shift g K hg1]
        ring
    have hexit_sum : ∀ m : ℕ, Summable (exitT m) := fun m => by
      have hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => stopPre m R p.1 * holdPMF p.2) :=
        (summable_prod_of_nonneg fun p => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)).mpr
          ⟨fun w => holdPMF_isDiscretePMF.summable.mul_left (stopPre m R w),
            by simp_rw [tsum_mul_left]; exact (stopPre_summable m R).mul_right _⟩
      have hvw : Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => stopPre m R q.2 * holdPMF (q.1 - q.2)) :=
        summable_conv_swap2 (stopPre m R) holdPMF hprod
      have hsrhs := ((summable_prod_of_nonneg fun q => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)).mp hvw).2
      exact Summable.of_nonneg_of_le (fun v => by
        dsimp [exitT]; split_ifs
        · exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
        · exact le_rfl)
        (fun v => by
          dsimp [exitT]; split_ifs
          · exact le_rfl
          · exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))
        hsrhs
    have hexit_K_sum : ∀ m : ℕ, Summable (fun v : Fin 2 → ℤ => if (R + K : ℤ) ≤ v 0 then exitT m v else 0) := fun m =>
      Summable.of_nonneg_of_le (fun v => by
        split_ifs
        · dsimp [exitT]; split_ifs
          · exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
          · exact le_rfl
        · exact le_rfl)
        (fun v => by
          split_ifs
          · exact le_rfl
          · dsimp [exitT]; split_ifs
            · exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
            · exact le_rfl) (hexit_sum m)
    have hstop_eq : stopAt (r + 1) = fun v => ∑ m ∈ Finset.range R, exitT m v := by
      ext v; unfold stopAt; dsimp [exitT, R]; split_ifs <;> simp
    have hstopK_eq : (fun v : Fin 2 → ℤ => if ((r + 1 : ℕ) + K : ℤ) ≤ v 0 then stopAt (r + 1) v else 0) =
        fun v => ∑ m ∈ Finset.range R, (if (R + K : ℤ) ≤ v 0 then exitT m v else 0) := by
      ext v; rw [hstop_eq]; split_ifs <;> simp
    rw [hstopK_eq, tsum_finset_sum' (Finset.range R) fun m _ => hexit_K_sum m]
    simp_rw [hexit_rel]
    rw [← Finset.mul_sum, ← tsum_finset_sum' (Finset.range R) fun m _ => hexit_sum m,
      ← hstop_eq, (stopAt_isDiscretePMF (r + 1)).tsum_eq_one, mul_one]

/-- Quadratic centered MGF bound for `holdPMF` along `u 1 - 4 * u 0`. -/
private theorem holdPMF_drift_mgf_bound :
    ∃ c_mgf C_mgf : ℝ, 0 < c_mgf ∧ 0 < C_mgf ∧
      ∀ t : ℝ, |t| ≤ c_mgf →
        Summable (fun u : Fin 2 → ℤ => holdPMF u * Real.exp (t * ((u 1 : ℝ) - 4 * (u 0 : ℝ)))) ∧
        (∑' u : Fin 2 → ℤ, holdPMF u * Real.exp (t * ((u 1 : ℝ) - 4 * (u 0 : ℝ)))) ≤ Real.exp (C_mgf * t ^ 2) := by
  obtain ⟨C_q, hCq_pos, hquad⟩ := centered_mgf_quad_bound holdPMF_isDiscretePMF holdPMF_hasExpTail
  set c₀ : ℝ := Real.log (25 / 24) / 2
  have hc₀_pos : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  set c_mgf : ℝ := c₀ / 40
  set C_mgf : ℝ := 25 * C_q
  refine ⟨c_mgf, C_mgf, div_pos hc₀_pos (by norm_num), mul_pos (by norm_num) hCq_pos, fun t ht => ?_⟩
  let lam : Fin 2 → ℝ := ![-(4 * t), t]
  have hnorm_sq : vecL2Norm lam ^ 2 = 17 * t ^ 2 := by
    rw [vecL2Norm_sq, Fin.sum_univ_two]
    dsimp [lam]; ring
  have hnorm_le : vecL2Norm lam ≤ 5 * |t| := by
    have h1 : vecL2Norm lam ^ 2 ≤ (5 * |t|) ^ 2 := by
      rw [hnorm_sq, mul_pow, sq_abs]; nlinarith [sq_nonneg t]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (vecL2Norm_nonneg _), Real.sqrt_sq (by positivity)] at h2
    exact h2
  have hlam_bd : vecL2Norm lam ≤ c₀ / (4 * (max (2 : ℕ) 1 : ℝ)) := by
    have hm : (4 * (max (2 : ℕ) 1 : ℝ)) = 8 := by norm_num
    rw [hm]
    calc
      vecL2Norm lam ≤ 5 * |t| := hnorm_le
      _ ≤ 5 * c_mgf := by nlinarith
      _ = c₀ / 8 := by dsimp [c_mgf]; ring
  have hsum := tilted_term_summable holdPMF_isDiscretePMF holdPMF_hasExpTail hlam_bd
  have hdot_eq : ∀ u : Fin 2 → ℤ, vecDot lam (fun i => (u i : ℝ)) = t * ((u 1 : ℝ) - 4 * (u 0 : ℝ)) := fun u => by
    unfold vecDot
    rw [Fin.sum_univ_two]
    dsimp [lam]; ring
  have hdot_mean : vecDot lam (pmfMean holdPMF) = 0 := by
    unfold vecDot
    rw [Fin.sum_univ_two]
    dsimp [lam]
    rw [holdPMF_mean_zero, holdPMF_mean_one]
    ring
  have hq := hquad lam hlam_bd
  rw [hdot_mean, neg_zero, Real.exp_zero, one_mul] at hq
  refine ⟨hsum.congr (fun u => by rw [hdot_eq]), ?_⟩
  have hmgf_eq : (∑' u : Fin 2 → ℤ, holdPMF u * Real.exp (t * ((u 1 : ℝ) - 4 * (u 0 : ℝ)))) =
      realMGF holdPMF lam := by
    unfold realMGF
    refine tsum_congr fun u => by rw [hdot_eq]
  rw [hmgf_eq]
  calc
    realMGF holdPMF lam ≤ 1 + C_q * vecL2Norm lam ^ 2 := hq
    _ ≤ 1 + C_q * (25 * t ^ 2) := by
      have hsq : vecL2Norm lam ^ 2 ≤ 25 * t ^ 2 := by rw [hnorm_sq]; nlinarith [sq_nonneg t]
      nlinarith [hCq_pos]
    _ = 1 + C_mgf * t ^ 2 := by dsimp [C_mgf]; ring
    _ ≤ Real.exp (C_mgf * t ^ 2) := by linarith [Real.add_one_le_exp (C_mgf * t ^ 2)]

/-- Tilted exponential martingale / Chernoff bound for `stopAt r` along `v 1 - 4 * v 0`. -/
theorem stopAt_drift_chernoff :
    ∃ c_mgf C_mgf : ℝ, 0 < c_mgf ∧ 0 < C_mgf ∧
      ∀ (r : ℕ) (t : ℝ), |t| ≤ c_mgf →
        Summable (fun v : Fin 2 → ℤ => stopAt r v * Real.exp (t * ((v 1 : ℝ) - 4 * (v 0 : ℝ)))) ∧
        (∑' v : Fin 2 → ℤ, stopAt r v * Real.exp (t * ((v 1 : ℝ) - 4 * (v 0 : ℝ)))) ≤
          Real.exp (C_mgf * (r : ℝ) * t ^ 2) := by
  obtain ⟨c_mgf, C_mgf, hc, hC, hmgf⟩ := holdPMF_drift_mgf_bound
  refine ⟨c_mgf, C_mgf, hc, hC, fun r t ht => ?_⟩
  let ψ : (Fin 2 → ℤ) → ℝ := fun v => Real.exp (t * ((v 1 : ℝ) - 4 * (v 0 : ℝ)))
  have hψ_pos : ∀ v, 0 < ψ v := fun _ => Real.exp_pos _
  have hψ_add : ∀ w u, ψ (w + u) = ψ w * ψ u := fun w u => by
    dsimp [ψ]
    rw [← Real.exp_add]
    congr 1
    simp; ring
  have hψ_sub : ∀ v w, ψ v = ψ w * ψ (v - w) := fun v w => by
    have h := hψ_add w (v - w)
    simpa [add_sub_cancel] using h
  obtain ⟨hhold_sum, hhold_bd⟩ := hmgf t ht
  set Et : ℝ := Real.exp (C_mgf * t ^ 2)
  have hEt_ge1 : 1 ≤ Et := Real.one_le_exp (mul_nonneg hC.le (sq_nonneg t))
  cases r with
  | zero =>
    have hfn : (fun v : Fin 2 → ℤ => stopAt 0 v * ψ v) = fun v => if v = 0 then (1 : ℝ) else 0 := by
      ext v; simp only [stopAt]; by_cases hv : v = 0 <;> simp [hv, ψ]
    rw [hfn]
    refine ⟨(hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).summable, ?_⟩
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero]
    exact (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).tsum_eq.le
  | succ r =>
    set R : ℕ := r + 1
    let exitT : ℕ → (Fin 2 → ℤ) → ℝ := fun m v =>
      if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0
    have hexit_nn : ∀ m v, 0 ≤ exitT m v := fun m v => by
      dsimp [exitT]; split_ifs
      · exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
      · exact le_rfl
    have hstep_gen : ∀ (m : ℕ) (hsum_m : Summable (fun w : Fin 2 → ℤ => stopPre m R w * ψ w)),
        Summable (fun v : Fin 2 → ℤ => stopPre (m + 1) R v * ψ v) ∧
        Summable (fun v : Fin 2 → ℤ => exitT m v * ψ v) ∧
        (∑' v : Fin 2 → ℤ, stopPre (m + 1) R v * ψ v) + (∑' v : Fin 2 → ℤ, exitT m v * ψ v) ≤
          (∑' w : Fin 2 → ℤ, stopPre m R w * ψ w) * Et := by
      intro m hsum_m
      have hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          (stopPre m R p.1 * ψ p.1) * (holdPMF p.2 * ψ p.2)) :=
        (summable_prod_of_nonneg fun p => mul_nonneg (mul_nonneg (stopPre_nonneg _ _ _) (hψ_pos _).le)
          (mul_nonneg (holdPMF_nonneg _) (hψ_pos _).le)).mpr
          ⟨fun w => hhold_sum.mul_left (stopPre m R w * ψ w),
            by simp_rw [tsum_mul_left]; exact hsum_m.mul_right _⟩
      have hprod_add : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          stopPre m R p.1 * holdPMF p.2 * ψ (p.1 + p.2)) := by
        refine hprod.congr fun p => ?_
        rw [hψ_add]; ring
      have hvw : Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          ψ q.1 * (stopPre m R q.2 * holdPMF (q.1 - q.2))) :=
        summable_conv_swap3 (stopPre m R) holdPMF ψ hprod_add
      have hvw_pair := (summable_prod_of_nonneg fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          mul_nonneg (hψ_pos _).le (mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))).mp hvw
      have hconv_sum : Summable (fun v : Fin 2 → ℤ =>
          ψ v * ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) := by
        simpa [← tsum_mul_left] using hvw_pair.2
      have hsplit : ∀ v : Fin 2 → ℤ,
          stopPre (m + 1) R v * ψ v + exitT m v * ψ v =
            ψ v * ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) := fun v => by
        rw [← add_mul, mul_comm _ (ψ v)]
        congr 1
        exact stopPre_succ_add_exitT m R v
      have hs1 : Summable (fun v => stopPre (m + 1) R v * ψ v) :=
        Summable.of_nonneg_of_le (fun v => mul_nonneg (stopPre_nonneg _ _ _) (hψ_pos _).le)
          (fun v => by rw [← hsplit v]; linarith only [mul_nonneg (hexit_nn m v) (hψ_pos v).le])
          hconv_sum
      have hse : Summable (fun v => exitT m v * ψ v) :=
        Summable.of_nonneg_of_le (fun v => mul_nonneg (hexit_nn m v) (hψ_pos _).le)
          (fun v => by rw [← hsplit v]; linarith only [mul_nonneg (stopPre_nonneg (m + 1) R v) (hψ_pos v).le])
          hconv_sum
      refine ⟨hs1, hse, ?_⟩
      rw [← hs1.tsum_add hse]
      simp_rw [hsplit]
      have htot : (∑' v : Fin 2 → ℤ, ψ v * ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) =
          (∑' w : Fin 2 → ℤ, stopPre m R w * ψ w) * (∑' u : Fin 2 → ℤ, holdPMF u * ψ u) := by
        have h1 : (∑' v : Fin 2 → ℤ, ψ v * ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) =
            ∑' q : (Fin 2 → ℤ) × (Fin 2 → ℤ), ψ q.1 * (stopPre m R q.2 * holdPMF (q.1 - q.2)) := by
          simp_rw [← tsum_mul_left]
          exact (hvw.tsum_prod' hvw_pair.1).symm
        rw [h1, tsum_conv_swap3 (stopPre m R) holdPMF ψ]
        have hcongr_p : (∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), stopPre m R p.1 * holdPMF p.2 * ψ (p.1 + p.2)) =
            ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), (stopPre m R p.1 * ψ p.1) * (holdPMF p.2 * ψ p.2) :=
          tsum_congr fun p => by rw [hψ_add]; ring
        rw [hcongr_p, hprod.tsum_prod' fun w => hhold_sum.mul_left (stopPre m R w * ψ w)]
        simp_rw [tsum_mul_left]
        exact tsum_mul_right
      rw [htot]
      exact mul_le_mul_of_nonneg_left hhold_bd (tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (hψ_pos _).le)
    have hsum_pre_all : ∀ m : ℕ, Summable (fun v : Fin 2 → ℤ => stopPre m R v * ψ v) := fun m => by
      induction m with
      | zero =>
        have h0_eq : (fun v : Fin 2 → ℤ => stopPre 0 R v * ψ v) = fun v => if v = 0 then (1 : ℝ) else 0 := by
          ext v
          by_cases hv : v = 0
          · subst hv; simp [stopPre, R, ψ]
          · simp [stopPre, R, ψ, hv]
        rw [h0_eq]; exact (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).summable.congr fun v => by simp [eq_comm]
      | @succ m ih => exact (hstep_gen m ih).1
    have hsum_exit_all : ∀ m : ℕ, Summable (fun v : Fin 2 → ℤ => exitT m v * ψ v) :=
      fun m => (hstep_gen m (hsum_pre_all m)).2.1
    have htele : ∀ M : ℕ,
        (∑' v : Fin 2 → ℤ, stopPre M R v * ψ v) + ∑ m ∈ Finset.range M, (∑' v : Fin 2 → ℤ, exitT m v * ψ v) ≤
          Et ^ M := by
      intro M
      induction M with
      | zero =>
        have h0_eq : (fun v : Fin 2 → ℤ => stopPre 0 R v * ψ v) = fun v => if v = 0 then (1 : ℝ) else 0 := by
          ext v
          by_cases hv : v = 0
          · subst hv; simp [stopPre, R, ψ]
          · simp [stopPre, R, ψ, hv]
        simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero]
        rw [h0_eq]
        exact (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).tsum_eq.le
      | @succ M ih =>
        have hst := (hstep_gen M (hsum_pre_all M)).2.2
        have h_et_nn : 0 ≤ Et := by positivity
        have hmul := mul_le_mul_of_nonneg_right ih h_et_nn
        have hnonneg_sum : 0 ≤ ∑ m ∈ Finset.range M, (∑' v : Fin 2 → ℤ, exitT m v * ψ v) :=
          Finset.sum_nonneg fun m _ => tsum_nonneg fun v => mul_nonneg (hexit_nn m v) (hψ_pos v).le
        have hle_mul : (∑ m ∈ Finset.range M, (∑' v : Fin 2 → ℤ, exitT m v * ψ v)) ≤
            (∑ m ∈ Finset.range M, (∑' v : Fin 2 → ℤ, exitT m v * ψ v)) * Et :=
          le_mul_of_one_le_right hnonneg_sum hEt_ge1
        rw [Finset.sum_range_succ, pow_succ]
        linarith
    have hstop_eq : (fun v : Fin 2 → ℤ => stopAt (r + 1) v * ψ v) =
        fun v => ∑ m ∈ Finset.range R, exitT m v * ψ v := by
      ext v; dsimp [exitT, R, stopAt]; rw [ite_mul, zero_mul, Finset.sum_mul]; split_ifs <;> simp
    have hs_tot : Summable (fun v : Fin 2 → ℤ => stopAt (r + 1) v * ψ v) := by
      rw [hstop_eq]; exact summable_sum fun m _ => hsum_exit_all m
    refine ⟨hs_tot, ?_⟩
    have htot := htele R
    have hR0 : ∑' v : Fin 2 → ℤ, stopPre R R v * ψ v = 0 := by
      have h0 : (fun v : Fin 2 → ℤ => stopPre R R v * ψ v) = fun _ => 0 := by
        ext v; rw [stopPre_eq_zero_of_le (le_refl R) v, zero_mul]
      rw [h0, tsum_zero]
    rw [hR0, zero_add] at htot
    rw [hstop_eq, tsum_finset_sum' (Finset.range R) fun m _ => hsum_exit_all m]
    have hpow_eq : Et ^ R = Real.exp (C_mgf * ((r + 1 : ℕ) : ℝ) * t ^ 2) := by
      dsimp [Et, R]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    exact htot.trans_eq hpow_eq

/-- Elementary `ℤ²` Gaussian-exponential summability (`∑' z, exp(-c * intVecL2Norm z) < ∞`). -/
private theorem summable_exp_neg_intVecL2Norm {c : ℝ} (hc : 0 < c) :
    Summable (fun z : Fin 2 → ℤ => Real.exp (-c * intVecL2Norm z)) := by
  have h1d : ∀ a : ℝ, 0 < a → Summable (fun k : ℤ => Real.exp (-a * |(k : ℝ)|)) := fun a ha => by
    have hpos : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ))) := by
      have hg := summable_geometric_of_lt_one (Real.exp_pos (-a)).le (Real.exp_lt_one_iff.mpr (by linarith))
      refine hg.congr fun n => ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    refine (summable_int_iff_summable_nat_and_neg).mpr ⟨?_, ?_⟩
    · exact hpos.congr fun n => by
        simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · exact hpos.congr fun n => by
        simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hc2 : 0 < c / 2 := half_pos hc
  have hprod : Summable (fun p : ℤ × ℤ =>
      Real.exp (-(c / 2) * |(p.1 : ℝ)|) * Real.exp (-(c / 2) * |(p.2 : ℝ)|)) :=
    (h1d (c / 2) hc2).mul_of_nonneg (h1d (c / 2) hc2) (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun z => (z 0, z 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by simp }
  refine (e.symm.summable_iff (f := fun z : Fin 2 → ℤ => Real.exp (-c * intVecL2Norm z))).mp ?_
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_) hprod
  have hnorm : |(p.1 : ℝ)| + |(p.2 : ℝ)| ≤ 2 * intVecL2Norm ![p.1, p.2] := by
    unfold intVecL2Norm vecL2Norm
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hsq : (|(p.1 : ℝ)| + |(p.2 : ℝ)|) ^ 2 ≤ (2 * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ 2 := by
      rw [add_sq, mul_pow, Real.sq_sqrt (by positivity), sq_abs, sq_abs]
      have hcs : 2 * |(p.1 : ℝ)| * |(p.2 : ℝ)| ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (|(p.1 : ℝ)| - |(p.2 : ℝ)|), sq_abs (p.1 : ℝ), sq_abs (p.2 : ℝ)]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  change -c * intVecL2Norm (e.symm p) ≤ -(c / 2) * |(p.1 : ℝ)| + -(c / 2) * |(p.2 : ℝ)|
  dsimp [e]
  nlinarith [hc]

/-- Product splitting of `taoG` across two independent coordinate bounds. -/
private theorem taoG_le_mul_of_max_le (m : ℕ) (x y a : ℝ) (hx : |x| ≤ a) (hy : |y| ≤ a) :
    taoG m (2 * a) ≤ taoG m x * taoG m y := by
  have ha0 : 0 ≤ a := le_trans (abs_nonneg x) hx
  have h2a0 : 0 ≤ 2 * a := by linarith
  unfold taoG
  split_ifs with hm
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have h1 : |x| + |y| ≤ |2 * a| := by rw [abs_of_nonneg h2a0]; linarith
      linarith)
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hsq : x ^ 2 + y ^ 2 ≤ (2 * a) ^ 2 := by
      have hx2 : x ^ 2 ≤ a ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
      have hy2 : y ^ 2 ≤ a ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
      nlinarith
    have h1 : Real.exp (-((2 * a) ^ 2 / (m : ℝ))) ≤ Real.exp (-(x ^ 2 / (m : ℝ))) * Real.exp (-(y ^ 2 / (m : ℝ))) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        rw [← neg_add, neg_le_neg_iff, ← add_div]
        exact div_le_div_of_nonneg_right hsq hm_pos.le)
    have h2 : Real.exp (-|2 * a|) ≤ Real.exp (-|x|) * Real.exp (-|y|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by rw [abs_of_nonneg (by positivity)]; linarith)
    nlinarith [Real.exp_pos (-(x ^ 2 / (m : ℝ))), Real.exp_pos (-(y ^ 2 / (m : ℝ))),
      Real.exp_pos (-|x|), Real.exp_pos (-|y|)]

/-- `taoG m x` is monotone non-decreasing in `m ≥ 1`. -/
private theorem taoG_mono_scale {m r : ℕ} (hm : 1 ≤ m) (hmr : m ≤ r) (x : ℝ) :
    taoG m x ≤ taoG r x := by
  have hm0 : m ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  unfold taoG
  rw [if_neg hm0, if_neg hr0]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmr_r : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr
  refine add_le_add (Real.exp_le_exp.mpr ?_) le_rfl
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg x) hm_pos hmr_r)

/-- Lattice bucket sum: `∑ m ∈ range r, taoG r (c * |x - 4 * m|) ≤ C * √(max r 1)`. -/
private theorem sum_range_taoG_le_sqrt {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (x : ℝ),
      ∑ m ∈ Finset.range r, taoG r (c * |x - 4 * (m : ℝ)|) ≤ C * Real.sqrt (max r 1 : ℝ) := by
  set α : ℝ := min (c ^ 2) c
  have hα_pos : 0 < α := lt_min (sq_pos_of_pos hc) hc
  have hq0 : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have hq1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set S_geo : ℝ := 1 / (1 - Real.exp (-α))
  have hS_pos : 0 < S_geo := by dsimp [S_geo]; positivity
  refine ⟨16 * (2 + S_geo), by positivity, fun r x => ?_⟩
  by_cases hr0 : r = 0
  · subst hr0; simp; positivity
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hmax_r : max (r : ℝ) 1 = (r : ℝ) := max_eq_left (by exact_mod_cast hr1)
  set K : ℕ := Nat.floor (Real.sqrt (r : ℝ)) + 1
  have hK_pos : 1 ≤ K := by dsimp [K]; omega
  have hK_ge_sqrt : Real.sqrt (r : ℝ) ≤ (K : ℝ) := by
    dsimp [K]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hK_le_2sqrt : (K : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      simpa using Real.sqrt_le_sqrt this
    have hfl : (Nat.floor (Real.sqrt (r : ℝ)) : ℝ) ≤ Real.sqrt (r : ℝ) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    dsimp [K]; push_cast; linarith
  let x₀ : ℤ := Int.floor x
  let bucket : ℕ → ℕ := fun m => (x₀ - 4 * (m : ℤ)).natAbs / K
  let M_max : ℕ := (Finset.range r).sup bucket + 1
  have hmap : ∀ m ∈ Finset.range r, bucket m ∈ Finset.range M_max := fun m hm =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hm))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hcard_fib : ∀ k : ℕ, ((Finset.range r).filter (fun m => bucket m = k)).card ≤ 2 * (K + 1) := by
    intro k
    let F : Finset ℕ := (Finset.range r).filter (fun m => bucket m = k)
    let Fpos : Finset ℕ := Finset.filter (fun m : ℕ => x₀ ≤ 4 * (m : ℤ)) F
    let Fneg : Finset ℕ := Finset.filter (fun m : ℕ => 4 * (m : ℤ) < x₀) F
    have hsplit_F : F.card ≤ Fpos.card + Fneg.card := by
      have hun : F = Fpos ∪ Fneg := by
        ext m; simp only [Finset.mem_union, Finset.mem_filter, Fpos, Fneg]
        constructor
        · intro hm; by_cases h : x₀ ≤ 4 * (m : ℤ); exact Or.inl ⟨hm, h⟩; exact Or.inr ⟨hm, by omega⟩
        · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
      rw [hun]
      exact Finset.card_union_le _ _
    have hpos_card : Fpos.card ≤ K + 1 := by
      by_cases hne : Fpos.Nonempty
      · set m₀ : ℕ := Fpos.min' hne
        have hm₀ := Finset.min'_mem Fpos hne
        have hsub : Fpos ⊆ Finset.Icc m₀ (m₀ + K) := by
          intro m hm
          have hm₀_le : m₀ ≤ m := Finset.min'_le Fpos m hm
          have hb0 : bucket m₀ = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₀).1).2
          have hb : bucket m = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
          have hx₀ : x₀ ≤ 4 * (m₀ : ℤ) := (Finset.mem_filter.mp hm₀).2
          have hx : x₀ ≤ 4 * (m : ℤ) := (Finset.mem_filter.mp hm).2
          dsimp [bucket] at hb0 hb
          have hlo : (k * K : ℤ) ≤ 4 * (m₀ : ℤ) - x₀ := by
            have hdiv := Nat.div_mul_le_self (x₀ - 4 * (m₀ : ℤ)).natAbs K
            rw [hb0, show (x₀ - 4 * (m₀ : ℤ)).natAbs = (4 * (m₀ : ℤ) - x₀).natAbs by
              rw [← Int.natAbs_neg (x₀ - 4 * (m₀ : ℤ)), neg_sub]] at hdiv
            zify at hdiv
            rw [abs_of_nonneg (by omega)] at hdiv
            linarith
          have hhi : 4 * (m : ℤ) - x₀ < ((k + 1) * K : ℤ) := by
            have hdiv := Nat.lt_mul_div_succ (x₀ - 4 * (m : ℤ)).natAbs (by omega : 0 < K)
            rw [hb, show (x₀ - 4 * (m : ℤ)).natAbs = (4 * (m : ℤ) - x₀).natAbs by
              rw [← Int.natAbs_neg (x₀ - 4 * (m : ℤ)), neg_sub]] at hdiv
            zify at hdiv
            rw [abs_of_nonneg (by omega)] at hdiv
            linarith
          have heq : ((k + 1 : ℕ) : ℤ) * (K : ℤ) = ((k * K : ℕ) : ℤ) + (K : ℤ) := by push_cast; ring
          have hdif : 4 * (m : ℤ) - 4 * (m₀ : ℤ) < (K : ℤ) := by
            push_cast at hhi hlo; linarith [heq, hhi, hlo]
          exact Finset.mem_Icc.mpr ⟨hm₀_le, by omega⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hneg_card : Fneg.card ≤ K + 1 := by
      by_cases hne : Fneg.Nonempty
      · set m₀ : ℕ := Fneg.min' hne
        have hm₀ := Finset.min'_mem Fneg hne
        have hsub : Fneg ⊆ Finset.Icc m₀ (m₀ + K) := by
          intro m hm
          have hm₀_le : m₀ ≤ m := Finset.min'_le Fneg m hm
          have hb0 : bucket m₀ = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₀).1).2
          have hb : bucket m = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
          have hx₀ : 4 * (m₀ : ℤ) < x₀ := (Finset.mem_filter.mp hm₀).2
          have hx : 4 * (m : ℤ) < x₀ := (Finset.mem_filter.mp hm).2
          dsimp [bucket] at hb0 hb
          have hhi : x₀ - 4 * (m₀ : ℤ) < ((k + 1) * K : ℤ) := by
            have hdiv := Nat.lt_mul_div_succ (x₀ - 4 * (m₀ : ℤ)).natAbs (by omega : 0 < K)
            rw [hb0] at hdiv
            zify at hdiv
            rw [abs_of_nonneg (by omega)] at hdiv
            linarith
          have hlo : (k * K : ℤ) ≤ x₀ - 4 * (m : ℤ) := by
            have hdiv := Nat.div_mul_le_self (x₀ - 4 * (m : ℤ)).natAbs K
            rw [hb] at hdiv
            zify at hdiv
            rw [abs_of_nonneg (by omega)] at hdiv
            linarith
          have heq : ((k + 1 : ℕ) : ℤ) * (K : ℤ) = ((k * K : ℕ) : ℤ) + (K : ℤ) := by push_cast; ring
          have hdif : 4 * (m : ℤ) - 4 * (m₀ : ℤ) < (K : ℤ) := by
            push_cast at hhi hlo; linarith [heq, hhi, hlo]
          exact Finset.mem_Icc.mpr ⟨hm₀_le, by omega⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    exact hsplit_F.trans (by omega)
  have hfib_bd : ∀ k : ℕ,
      (∑ m ∈ (Finset.range r).filter (fun m => bucket m = k), taoG r (c * |x - 4 * (m : ℝ)|)) ≤
        (2 * (K + 1 : ℝ)) * (if k = 0 then (2 : ℝ) else 2 * Real.exp (-α * ((k - 1 : ℕ) : ℝ))) := by
    intro k
    have hpt : ∀ m ∈ (Finset.range r).filter (fun m => bucket m = k),
        taoG r (c * |x - 4 * (m : ℝ)|) ≤
          if k = 0 then (2 : ℝ) else 2 * Real.exp (-α * ((k - 1 : ℕ) : ℝ)) := by
      intro m hm
      have hbk : bucket m = k := (Finset.mem_filter.mp hm).2
      split_ifs with hk0
      · unfold taoG; rw [if_neg hr0]
        have h1 : Real.exp (-((c * |x - 4 * (m : ℝ)|) ^ 2 / (r : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have h2 : Real.exp (-abs (c * |x - 4 * (m : ℝ)|)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
        linarith only [h1, h2]
      · have hfl_lo : (x₀ : ℝ) ≤ x := Int.floor_le x
        have hfl_hi : x < (x₀ : ℝ) + 1 := Int.lt_floor_add_one x
        have hnat_ge : k * K ≤ (x₀ - 4 * (m : ℤ)).natAbs := by
          dsimp [bucket] at hbk; rw [← hbk]; exact Nat.div_mul_le_self _ _
        have hreal_ge : ((k : ℝ) * (K : ℝ)) - 1 ≤ |x - 4 * (m : ℝ)| := by
          have hnat_r : (k : ℝ) * (K : ℝ) ≤ |(x₀ : ℝ) - 4 * (m : ℝ)| := by
            have hnat_z : ((k * K : ℕ) : ℝ) ≤ ((x₀ - 4 * (m : ℤ)).natAbs : ℝ) := by exact_mod_cast hnat_ge
            have hab : ((x₀ - 4 * (m : ℤ)).natAbs : ℝ) = |(x₀ : ℝ) - 4 * (m : ℝ)| := by
              have hz : ((x₀ - 4 * (m : ℤ)).natAbs : ℤ) = |x₀ - 4 * (m : ℤ)| := (Int.abs_eq_natAbs _).symm
              have hr := congrArg (Int.cast : ℤ → ℝ) hz
              simpa using hr
            push_cast at hnat_z
            linarith
          have htri : |(x₀ : ℝ) - 4 * (m : ℝ)| ≤ |x - 4 * (m : ℝ)| + |x - (x₀ : ℝ)| := by
            have h1 := abs_sub_le (x₀ : ℝ) x (4 * (m : ℝ))
            rw [abs_sub_comm (x₀ : ℝ) x] at h1
            linarith
          have hxx0 : |x - (x₀ : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          linarith
        have hkm1 : ((k - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ) ≤ |x - 4 * (m : ℝ)| := by
          have hk1_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
          have hK1 : 1 ≤ (K : ℝ) := by exact_mod_cast hK_pos
          nlinarith [hK_ge_sqrt, hreal_ge]
        have hmono := taoG_mono_abs (n := r) (y := c * (((k - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ)))
          (x := c * |x - 4 * (m : ℝ)|) (by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left hkm1 hc.le)
        refine le_trans hmono ?_
        unfold taoG; rw [if_neg hr0]
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
        have hsq_term : -((c * (((k - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ))) ^ 2 / (r : ℝ)) ≤
            -α * ((k - 1 : ℕ) : ℝ) := by
          have hsq_eq : (c * (((k - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ))) ^ 2 / (r : ℝ) =
              c ^ 2 * ((k - 1 : ℕ) : ℝ) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hr_pos.le]; field_simp [hr_pos.ne']
          rw [hsq_eq]
          have hle_k : ((k - 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ 2 := by
            have : (k - 1 : ℕ) ≤ (k - 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
            exact_mod_cast this
          have hα1 : α ≤ c ^ 2 := min_le_left _ _
          nlinarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
        have hlin_term : -|c * (((k - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ))| ≤ -α * ((k - 1 : ℕ) : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          have h1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
            have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            simpa using Real.sqrt_le_sqrt this
          have hα2 : α ≤ c := min_le_right _ _
          have hk1_nn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have ha : α * ((k - 1 : ℕ) : ℝ) ≤ c * ((k - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hα2 hk1_nn
          have hb : c * ((k - 1 : ℕ) : ℝ) ≤ c * (((k - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ)) := by
            rw [mul_comm ((k - 1 : ℕ) : ℝ) (Real.sqrt _), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le h1) hk1_nn
          linarith only [ha, hb]
        linarith [Real.exp_le_exp.mpr hsq_term, Real.exp_le_exp.mpr hlin_term]
    refine le_trans (Finset.sum_le_sum hpt) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (((Finset.range r).filter (fun m => bucket m = k)).card : ℝ) ≤ 2 * (K + 1 : ℝ) := by
      exact_mod_cast hcard_fib k
    refine mul_le_mul_of_nonneg_right hcard_r ?_
    split_ifs <;> positivity
  refine le_trans (Finset.sum_le_sum fun k _ => hfib_bd k) ?_
  rw [← Finset.mul_sum]
  have hsum_k : (∑ k ∈ Finset.range M_max, if k = 0 then (2 : ℝ) else 2 * Real.exp (-α * ((k - 1 : ℕ) : ℝ))) ≤
      2 * (2 + S_geo) := by
    have hsplit_0 : ∀ k ∈ Finset.range M_max,
        (if k = 0 then (2 : ℝ) else 2 * Real.exp (-α * ((k - 1 : ℕ) : ℝ))) ≤
          (if k = 0 then (2 : ℝ) else 0) + 2 * (if k = 0 then (0 : ℝ) else (Real.exp (-α)) ^ (k - 1)) := by
      intro k _; split_ifs with hk
      · linarith
      · rw [zero_add, ← Real.exp_nat_mul, mul_comm (-α)]
    refine le_trans (Finset.sum_le_sum hsplit_0) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0_le : ∑ k ∈ Finset.range M_max, (if k = 0 then (2 : ℝ) else 0) ≤ 2 := by
      by_cases hM : 0 < M_max
      · rw [Finset.sum_eq_single 0] <;> simp [hM]
      · simp [Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hM)]
    have hgeo_le : ∑ k ∈ Finset.range M_max, (if k = 0 then (0 : ℝ) else (Real.exp (-α)) ^ (k - 1)) ≤ S_geo := by
      have hsub : ∑ k ∈ Finset.range M_max, (if k = 0 then (0 : ℝ) else (Real.exp (-α)) ^ (k - 1)) ≤
          ∑ j ∈ Finset.range M_max, (Real.exp (-α)) ^ j := by
        cases M_max with
        | zero => simp
        | succ M =>
          rw [Finset.sum_range_succ', if_pos rfl, add_zero]
          rw [Finset.sum_range_succ]
          have hnon : 0 ≤ (Real.exp (-α)) ^ M := pow_nonneg hq0 _
          have heq : ∑ i ∈ Finset.range M, (if i + 1 = 0 then (0 : ℝ) else (Real.exp (-α)) ^ (i + 1 - 1)) =
              ∑ i ∈ Finset.range M, (Real.exp (-α)) ^ i :=
            Finset.sum_congr rfl fun i _ => by simp
          linarith
      exact hsub.trans (((hasSum_geometric_of_lt_one hq0 hq1).summable.sum_le_tsum _
        fun j _ => pow_nonneg hq0 _).trans_eq ((hasSum_geometric_of_lt_one hq0 hq1).tsum_eq.trans (one_div _).symm))
    linarith
  have hK1_le : (K + 1 : ℝ) ≤ 4 * Real.sqrt (max r 1 : ℝ) := by
    rw [hmax_r]
    have h1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      simpa using Real.sqrt_le_sqrt this
    linarith [hK_le_2sqrt]
  calc
    2 * (K + 1 : ℝ) * (∑ k ∈ Finset.range M_max, if k = 0 then (2 : ℝ) else 2 * Real.exp (-α * ((k - 1 : ℕ) : ℝ)))
      ≤ 2 * (4 * Real.sqrt (max r 1 : ℝ)) * (2 * (2 + S_geo)) :=
        mul_le_mul (by linarith) hsum_k (Finset.sum_nonneg fun k _ => by split_ifs <;> positivity) (by positivity)
    _ = 16 * (2 + S_geo) * Real.sqrt (max r 1 : ℝ) := by ring

/-- Weighted `m⁻¹` sum over `1 ≤ m < r` for `w₀ ≥ r / 2`. -/
private theorem sum_Ico_m_inv_taoG_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (w₀ : ℝ), 1 ≤ r → (r : ℝ) / 2 ≤ w₀ →
      ∑ m ∈ Finset.Ico 1 r, (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|) ≤
        C * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C_sqrt, hCs_pos, hsqrt⟩ := sum_range_taoG_le_sqrt hc
  set a : ℝ := min (c ^ 2 / 16) (c / 4)
  have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
  have hr_exp_bd : ∀ r : ℕ, 1 ≤ r → (r : ℝ) * Real.exp (-a * (r : ℝ)) ≤ (2 / a) ^ 2 * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro r hr1
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    -- Since `(1 + x)^2 / 2 ≤ exp x` for `x ≥ 0`, `x^2 / 2 ≤ exp x`:
    have hx : 0 ≤ a * (r : ℝ) := by positivity
    have hpoly : (a * (r : ℝ)) ^ 2 / 2 ≤ Real.exp (a * (r : ℝ)) := by
      have h2 := Real.sum_le_exp_of_nonneg hx 3
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      linarith
    have hinv : Real.exp (-a * (r : ℝ)) ≤ 2 / (a ^ 2 * (r : ℝ) ^ 2) := by
      rw [show -a * (r : ℝ) = -(a * (r : ℝ)) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
      calc
        (Real.exp (a * (r : ℝ)))⁻¹ * (a ^ 2 * (r : ℝ) ^ 2)
          ≤ (Real.exp (a * (r : ℝ)))⁻¹ * (2 * Real.exp (a * (r : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (by nlinarith [hpoly]) (by positivity)
        _ = 2 := by field_simp [(Real.exp_pos _).ne']
    have hr12 : (1 : ℝ) ≤ (r : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast hr1) (by norm_num)
    have hpow : (r : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ)) = (r : ℝ) ^ (1 / 2 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (r : ℝ)]
      rw [← Real.rpow_add hr_pos]; norm_num
    have hinv2 : (r : ℝ)⁻¹ ≤ (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hr_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos _)
        ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr1) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _))
    calc
      (r : ℝ) * Real.exp (-a * (r : ℝ)) ≤ (r : ℝ) * (2 / (a ^ 2 * (r : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hinv hr_pos.le
      _ = (2 / a ^ 2) * (r : ℝ)⁻¹ := by field_simp [hr_pos.ne']
      _ ≤ (2 / a) ^ 2 * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hle_a : 2 / a ^ 2 ≤ (2 / a) ^ 2 := by
          rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg a)
        exact mul_le_mul hle_a hinv2 (by positivity) (by positivity)
  refine ⟨2 * (2 / a) ^ 2 + 16 * C_sqrt, by positivity, fun r w₀ hr1 hw₀ => ?_⟩
  have hmax : max (r : ℝ) 1 = (r : ℝ) := max_eq_left (by exact_mod_cast hr1)
  have hsplit : ∑ m ∈ Finset.Ico 1 r, (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|) =
      (∑ m ∈ (Finset.Ico 1 r).filter (fun m => 16 * m ≤ r), (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|)) +
      (∑ m ∈ (Finset.Ico 1 r).filter (fun m => r < 16 * m), (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 r) (fun m => 16 * m ≤ r)]
    congr 1
    refine Finset.sum_congr (by ext m; simp [not_le]) (fun _ _ => rfl)
  rw [hsplit]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hlow : ∑ m ∈ (Finset.Ico 1 r).filter (fun m => 16 * m ≤ r), (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|) ≤
      2 * (2 / a) ^ 2 * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hpt : ∀ m ∈ (Finset.Ico 1 r).filter (fun m => 16 * m ≤ r),
        (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|) ≤ 2 * Real.exp (-a * (r : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
      have hmr : m < r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
      have h16 : 16 * m ≤ r := (Finset.mem_filter.mp hm).2
      have hm_inv : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm1)
      have hdist : (r : ℝ) / 4 ≤ |w₀ - 4 * (m : ℝ)| := by
        have h16r : 4 * (m : ℝ) ≤ (r : ℝ) / 4 := by
          have : (16 : ℝ) * (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast h16
          linarith
        have hpos_d : (r : ℝ) / 4 ≤ w₀ - 4 * (m : ℝ) := by linarith
        exact le_trans hpos_d (le_abs_self _)
      have htg : taoG m (c * |w₀ - 4 * (m : ℝ)|) ≤ taoG m (c * ((r : ℝ) / 4)) :=
        taoG_mono_abs (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hdist hc.le)
      have htg2 : taoG m (c * ((r : ℝ) / 4)) ≤ 2 * Real.exp (-a * (r : ℝ)) := by
        unfold taoG; rw [if_neg (by omega : m ≠ 0)]
        have hmr_r : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr.le
        have h1 : -((c * ((r : ℝ) / 4)) ^ 2 / (m : ℝ)) ≤ -a * (r : ℝ) := by
          have hdiv : (r : ℝ) ^ 2 / (r : ℝ) ≤ (r : ℝ) ^ 2 / (m : ℝ) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hmr_r
          have ha1 : a ≤ c ^ 2 / 16 := min_le_left _ _
          have hsq : (c * ((r : ℝ) / 4)) ^ 2 = (c ^ 2 / 16) * (r : ℝ) ^ 2 := by ring
          rw [hsq]
          have hmul_r : a * (r : ℝ) ≤ (c ^ 2 / 16) * (r : ℝ) := mul_le_mul_of_nonneg_right ha1 hr_pos.le
          have hdiv2 : (c ^ 2 / 16) * (r : ℝ) ≤ (c ^ 2 / 16) * (r : ℝ) ^ 2 / (m : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < m))]; nlinarith [hr_pos, hmr_r]
          linarith
        have h2 : -|c * ((r : ℝ) / 4)| ≤ -a * (r : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          have ha2 : a ≤ c / 4 := min_le_right _ _
          nlinarith [hr_pos]
        linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
      calc
        (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|) ≤ 1 * (2 * Real.exp (-a * (r : ℝ))) :=
          mul_le_mul hm_inv (le_trans htg htg2) (taoG_nonneg _ _) zero_le_one
        _ = 2 * Real.exp (-a * (r : ℝ)) := one_mul _
    refine le_trans (Finset.sum_le_sum hpt) ?_
    have hcard_le : (((Finset.Ico 1 r).filter (fun m => 16 * m ≤ r)).card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (((Finset.Ico 1 r).filter (fun m => 16 * m ≤ r)).card : ℝ) * (2 * Real.exp (-a * (r : ℝ)))
        ≤ (r : ℝ) * (2 * Real.exp (-a * (r : ℝ))) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 * ((r : ℝ) * Real.exp (-a * (r : ℝ))) := by ring
      _ ≤ 2 * ((2 / a) ^ 2 * (r : ℝ) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (hr_exp_bd r hr1) (by norm_num)
      _ = 2 * (2 / a) ^ 2 * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hmax]; ring
  have hhigh : ∑ m ∈ (Finset.Ico 1 r).filter (fun m => r < 16 * m), (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|) ≤
      16 * C_sqrt * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hpt : ∀ m ∈ (Finset.Ico 1 r).filter (fun m => r < 16 * m),
        (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|) ≤
          (16 / (r : ℝ)) * taoG r (c * |w₀ - 4 * (m : ℝ)|) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
      have hmr : m < r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
      have h16 : r < 16 * m := (Finset.mem_filter.mp hm).2
      have hm_inv : (m : ℝ)⁻¹ ≤ 16 / (r : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < m)) hr_pos]
        have : (r : ℝ) ≤ 16 * (m : ℝ) := by exact_mod_cast h16.le
        linarith
      exact mul_le_mul hm_inv (taoG_mono_scale hm1 hmr.le _) (taoG_nonneg _ _) (by positivity)
    have hsub : (Finset.Ico 1 r).filter (fun m => r < 16 * m) ⊆ Finset.range r := fun m hm =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
    calc
      ∑ m ∈ (Finset.Ico 1 r).filter (fun m => r < 16 * m), (m : ℝ)⁻¹ * taoG m (c * |w₀ - 4 * (m : ℝ)|)
        ≤ ∑ m ∈ (Finset.Ico 1 r).filter (fun m => r < 16 * m), (16 / (r : ℝ)) * taoG r (c * |w₀ - 4 * (m : ℝ)|) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ m ∈ Finset.range r, (16 / (r : ℝ)) * taoG r (c * |w₀ - 4 * (m : ℝ)|) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => mul_nonneg (by positivity) (taoG_nonneg _ _)
      _ = (16 / (r : ℝ)) * ∑ m ∈ Finset.range r, taoG r (c * |w₀ - 4 * (m : ℝ)|) := (Finset.mul_sum _ _ _).symm
      _ ≤ (16 / (r : ℝ)) * (C_sqrt * Real.sqrt (max r 1 : ℝ)) := mul_le_mul_of_nonneg_left (hsqrt r w₀) (by positivity)
      _ = 16 * C_sqrt * ((r : ℝ) ^ (1 / 2 : ℝ) * (r : ℝ) ^ (-1 : ℝ)) := by
        rw [hmax, Real.sqrt_eq_rpow, Real.rpow_neg_one]; ring
      _ = 16 * C_sqrt * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hmax, ← Real.rpow_add hr_pos]; norm_num
  linarith

private theorem tao_lemma_7_7_tail_aux :
    ∃ c_tail : ℝ, 0 < c_tail ∧ ∀ c : ℝ, 0 < c → c ≤ c_tail → ∀ (r : ℕ) (lam : ℝ), 0 ≤ lam →
      (∑' v : Fin 2 → ℤ, if lam ≤ |(v 1 : ℝ) - 4 * (r : ℝ)| then stopAt r v else 0) ≤
        4 * taoG r (c * lam) := by
  obtain ⟨c_mgf, C_mgf, hcm_pos, hCm_pos, hchern⟩ := stopAt_drift_chernoff
  set c_tail : ℝ := min (Real.log (4 / 3) / 16) (min (c_mgf / 4) (Real.sqrt (1 / (16 * C_mgf))))
  have hct_pos : 0 < c_tail := by
    refine lt_min (div_pos (Real.log_pos (by norm_num)) (by norm_num))
      (lt_min (div_pos hcm_pos (by norm_num)) (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨c_tail, hct_pos, fun c hc_pos hc_le r lam hlam => ?_⟩
  · by_cases hr0 : r = 0
    · subst hr0
      by_cases hlam0 : lam = 0
      · subst hlam0
        have hsum_eq1 : (∑' v : Fin 2 → ℤ, if (0 : ℝ) ≤ |(v 1 : ℝ) - 4 * ((0 : ℕ) : ℝ)| then stopAt 0 v else 0) ≤ 1 := by
          have hle : ∀ v : Fin 2 → ℤ, (if (0 : ℝ) ≤ |(v 1 : ℝ) - 4 * ((0 : ℕ) : ℝ)| then stopAt 0 v else 0) ≤ stopAt 0 v := fun v => by
            split_ifs; exact le_rfl; exact stopAt_nonneg 0 v
          have hs : Summable (fun v : Fin 2 → ℤ => if (0 : ℝ) ≤ |(v 1 : ℝ) - 4 * ((0 : ℕ) : ℝ)| then stopAt 0 v else 0) :=
            Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg 0 v; exact le_rfl)
              hle (stopAt_isDiscretePMF 0).summable
          exact (hs.tsum_le_tsum hle (stopAt_isDiscretePMF 0).summable).trans_eq (stopAt_isDiscretePMF 0).tsum_eq_one
        have htg0 : taoG 0 (c * 0) = 1 := by simp [taoG]
        rw [htg0]; linarith
      · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
        have hz : (fun v : Fin 2 → ℤ => if lam ≤ |(v 1 : ℝ) - 4 * ((0 : ℕ) : ℝ)| then stopAt 0 v else 0) =
            fun _ => 0 := by
          ext v; split_ifs with h
          · by_cases hv : v = 0
            · subst hv; simp only [Nat.cast_zero, mul_zero, sub_zero, Pi.zero_apply, Int.cast_zero, abs_zero] at h; linarith
            · simp [stopAt, hv]
          · rfl
        rw [hz, tsum_zero]
        exact mul_nonneg (by norm_num) (taoG_nonneg _ _)
    set K : ℕ := Nat.floor (lam / 8)
    have hK_le : (K : ℝ) ≤ lam / 8 := Nat.floor_le (by positivity)
    have hK_ge : lam / 8 - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
    have hpt_split : ∀ v : Fin 2 → ℤ,
        (if lam ≤ |(v 1 : ℝ) - 4 * (r : ℝ)| then stopAt r v else 0) ≤
          (if (r + K : ℤ) ≤ v 0 then stopAt r v else 0) +
            (if lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| then stopAt r v else 0) := by
      intro v
      have hif_nn : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then stopAt r v else 0 := fun P _ => by
        split_ifs; exact stopAt_nonneg r v; exact le_rfl
      by_cases hsv : stopAt r v = 0
      · simp [hsv]
      have hv0 : (r : ℤ) ≤ v 0 := stopAt_support_ge hsv
      by_cases h1 : lam ≤ |(v 1 : ℝ) - 4 * (r : ℝ)|
      · by_cases h2 : (r + K : ℤ) ≤ v 0
        · rw [if_pos h1, if_pos h2]
          linarith only [hif_nn (lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)|)]
        · have hv_lt : (v 0 : ℝ) - (r : ℝ) < (K : ℝ) := by
            have : v 0 - (r : ℤ) < (K : ℤ) := by omega
            exact_mod_cast this
          have htri : |(v 1 : ℝ) - 4 * (r : ℝ)| ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| + 4 * ((v 0 : ℝ) - (r : ℝ)) := by
            have heq : (v 1 : ℝ) - 4 * (r : ℝ) = ((v 1 : ℝ) - 4 * (v 0 : ℝ)) + 4 * ((v 0 : ℝ) - (r : ℝ)) := by ring
            have h0 : 0 ≤ (v 0 : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast hv0)
            rw [heq]
            linarith [abs_add_le ((v 1 : ℝ) - 4 * (v 0 : ℝ)) (4 * ((v 0 : ℝ) - (r : ℝ))),
              abs_of_nonneg (by positivity : 0 ≤ 4 * ((v 0 : ℝ) - (r : ℝ)))]
          have h2' : lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| := by linarith
          rw [if_pos h1, if_pos h2']
          linarith only [hif_nn ((r + K : ℤ) ≤ v 0)]
      · rw [if_neg h1]
        exact add_nonneg (hif_nn _) (hif_nn _)
    have hs_L : Summable (fun v : Fin 2 → ℤ => if lam ≤ |(v 1 : ℝ) - 4 * (r : ℝ)| then stopAt r v else 0) :=
      Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
        (fun v => by split_ifs; exact le_rfl; exact stopAt_nonneg _ _) (stopAt_isDiscretePMF r).summable
    have hs_A : Summable (fun v : Fin 2 → ℤ => if (r + K : ℤ) ≤ v 0 then stopAt r v else 0) :=
      Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
        (fun v => by split_ifs; exact le_rfl; exact stopAt_nonneg _ _) (stopAt_isDiscretePMF r).summable
    have hs_B : Summable (fun v : Fin 2 → ℤ => if lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| then stopAt r v else 0) :=
      Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
        (fun v => by split_ifs; exact le_rfl; exact stopAt_nonneg _ _) (stopAt_isDiscretePMF r).summable
    have hsum_le : (∑' v : Fin 2 → ℤ, if lam ≤ |(v 1 : ℝ) - 4 * (r : ℝ)| then stopAt r v else 0) ≤
        (∑' v : Fin 2 → ℤ, if (r + K : ℤ) ≤ v 0 then stopAt r v else 0) +
          (∑' v : Fin 2 → ℤ, if lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| then stopAt r v else 0) := by
      rw [← hs_A.tsum_add hs_B]
      exact hs_L.tsum_le_tsum hpt_split (hs_A.add hs_B)
    have hA_bd : (∑' v : Fin 2 → ℤ, if (r + K : ℤ) ≤ v 0 then stopAt r v else 0) ≤
        2 * taoG r (c * lam) := by
      have hov := stopAt_overshoot_tail r K
      have h34_exp : (3 / 4 : ℝ) ^ K ≤ (4 / 3 : ℝ) * Real.exp (-(c * lam)) := by
        have hlog : (3 / 4 : ℝ) = Real.exp (-Real.log (4 / 3)) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        rw [hlog, ← Real.exp_nat_mul]
        have hc_lt : c ≤ Real.log (4 / 3) / 16 := le_trans hc_le (min_le_left _ _)
        have hexp_k : -(K : ℝ) * Real.log (4 / 3) ≤ Real.log (4 / 3) - (c * lam) := by
          nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)]
        calc
          Real.exp ((K : ℝ) * -Real.log (4 / 3))
            ≤ Real.exp (Real.log (4 / 3) - c * lam) := Real.exp_le_exp.mpr (by linarith)
          _ = (4 / 3 : ℝ) * Real.exp (-(c * lam)) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
      have hexp_tg : Real.exp (-(c * lam)) ≤ taoG r (c * lam) := by
        unfold taoG; rw [if_neg hr0, abs_of_nonneg (mul_nonneg hc_pos.le hlam)]
        linarith [Real.exp_pos (-((c * lam) ^ 2 / (r : ℝ)))]
      exact le_trans hov (le_trans h34_exp (by linarith [taoG_nonneg r (c * lam)]))
    have hB_bd : (∑' v : Fin 2 → ℤ, if lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| then stopAt r v else 0) ≤
        2 * taoG r (c * lam) := by
      set t₀ : ℝ := min c_mgf (lam / (4 * C_mgf * (max r 1 : ℝ)))
      have ht0_nn : 0 ≤ t₀ := le_min hcm_pos.le (by positivity)
      have ht0_le : |t₀| ≤ c_mgf := by rw [abs_of_nonneg ht0_nn]; exact min_le_left _ _
      have ht0_neg : |-t₀| ≤ c_mgf := by rw [abs_neg]; exact ht0_le
      obtain ⟨hs_pos, hbd_pos⟩ := hchern r t₀ ht0_le
      obtain ⟨hs_neg, hbd_neg⟩ := hchern r (-t₀) ht0_neg
      have hmarkov_pos : (∑' v : Fin 2 → ℤ, if lam / 2 ≤ (v 1 : ℝ) - 4 * (v 0 : ℝ) then stopAt r v else 0) ≤
          Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2)) := by
        have hpt : ∀ v : Fin 2 → ℤ,
            (if lam / 2 ≤ (v 1 : ℝ) - 4 * (v 0 : ℝ) then stopAt r v else 0) ≤
              Real.exp (-(t₀ * (lam / 2))) * (stopAt r v * Real.exp (t₀ * ((v 1 : ℝ) - 4 * (v 0 : ℝ)))) := fun v => by
          split_ifs with h
          · rw [← mul_assoc, mul_comm (Real.exp _) (stopAt r v), mul_assoc, ← Real.exp_add]
            refine le_mul_of_one_le_right (stopAt_nonneg r v) (Real.one_le_exp (by nlinarith [ht0_nn]))
          · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (stopAt_nonneg _ _) (Real.exp_pos _).le)
        have hsi : Summable (fun v => if lam / 2 ≤ (v 1 : ℝ) - 4 * (v 0 : ℝ) then stopAt r v else 0) :=
          Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
            (fun v => by split_ifs; exact le_rfl; exact stopAt_nonneg _ _) (stopAt_isDiscretePMF r).summable
        refine le_trans (hsi.tsum_le_tsum hpt (hs_pos.mul_left _)) ?_
        rw [tsum_mul_left]
        calc
          Real.exp (-(t₀ * (lam / 2))) * ∑' v : Fin 2 → ℤ, stopAt r v * Real.exp (t₀ * ((v 1 : ℝ) - 4 * (v 0 : ℝ)))
            ≤ Real.exp (-(t₀ * (lam / 2))) * Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2) :=
              mul_le_mul_of_nonneg_left hbd_pos (Real.exp_pos _).le
          _ = Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2)) := by rw [← Real.exp_add]; congr 1; ring
      have hmarkov_neg : (∑' v : Fin 2 → ℤ, if lam / 2 ≤ -((v 1 : ℝ) - 4 * (v 0 : ℝ)) then stopAt r v else 0) ≤
          Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2)) := by
        have hpt : ∀ v : Fin 2 → ℤ,
            (if lam / 2 ≤ -((v 1 : ℝ) - 4 * (v 0 : ℝ)) then stopAt r v else 0) ≤
              Real.exp (-(t₀ * (lam / 2))) * (stopAt r v * Real.exp ((-t₀) * ((v 1 : ℝ) - 4 * (v 0 : ℝ)))) := fun v => by
          split_ifs with h
          · rw [← mul_assoc, mul_comm (Real.exp _) (stopAt r v), mul_assoc, ← Real.exp_add]
            refine le_mul_of_one_le_right (stopAt_nonneg r v) (Real.one_le_exp (by nlinarith [ht0_nn]))
          · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (stopAt_nonneg _ _) (Real.exp_pos _).le)
        have hsi : Summable (fun v => if lam / 2 ≤ -((v 1 : ℝ) - 4 * (v 0 : ℝ)) then stopAt r v else 0) :=
          Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
            (fun v => by split_ifs; exact le_rfl; exact stopAt_nonneg _ _) (stopAt_isDiscretePMF r).summable
        refine le_trans (hsi.tsum_le_tsum hpt (hs_neg.mul_left _)) ?_
        rw [tsum_mul_left]
        calc
          Real.exp (-(t₀ * (lam / 2))) * ∑' v : Fin 2 → ℤ, stopAt r v * Real.exp ((-t₀) * ((v 1 : ℝ) - 4 * (v 0 : ℝ)))
            ≤ Real.exp (-(t₀ * (lam / 2))) * Real.exp (C_mgf * (r : ℝ) * (-t₀) ^ 2) :=
              mul_le_mul_of_nonneg_left hbd_neg (Real.exp_pos _).le
          _ = Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2)) := by rw [← Real.exp_add]; congr 1; ring
      have hunion : (∑' v : Fin 2 → ℤ, if lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| then stopAt r v else 0) ≤
          (∑' v : Fin 2 → ℤ, if lam / 2 ≤ (v 1 : ℝ) - 4 * (v 0 : ℝ) then stopAt r v else 0) +
            (∑' v : Fin 2 → ℤ, if lam / 2 ≤ -((v 1 : ℝ) - 4 * (v 0 : ℝ)) then stopAt r v else 0) := by
        have hpt : ∀ v : Fin 2 → ℤ,
            (if lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)| then stopAt r v else 0) ≤
              (if lam / 2 ≤ (v 1 : ℝ) - 4 * (v 0 : ℝ) then stopAt r v else 0) +
                (if lam / 2 ≤ -((v 1 : ℝ) - 4 * (v 0 : ℝ)) then stopAt r v else 0) := fun v => by
          have hif_nn : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then stopAt r v else 0 := fun P _ => by
            split_ifs; exact stopAt_nonneg r v; exact le_rfl
          by_cases h : lam / 2 ≤ |(v 1 : ℝ) - 4 * (v 0 : ℝ)|
          · rw [if_pos h]
            rcases le_abs.mp h with hp | hn
            · rw [if_pos hp]; linarith only [hif_nn (lam / 2 ≤ -((v 1 : ℝ) - 4 * (v 0 : ℝ)))]
            · rw [if_pos hn]; linarith only [hif_nn (lam / 2 ≤ (v 1 : ℝ) - 4 * (v 0 : ℝ))]
          · rw [if_neg h]; exact add_nonneg (hif_nn _) (hif_nn _)
        have hs1 : Summable (fun v => if lam / 2 ≤ (v 1 : ℝ) - 4 * (v 0 : ℝ) then stopAt r v else 0) :=
          Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
            (fun v => by split_ifs; exact le_rfl; exact stopAt_nonneg _ _) (stopAt_isDiscretePMF r).summable
        have hs2 : Summable (fun v => if lam / 2 ≤ -((v 1 : ℝ) - 4 * (v 0 : ℝ)) then stopAt r v else 0) :=
          Summable.of_nonneg_of_le (fun v => by split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
            (fun v => by split_ifs; exact le_rfl; exact stopAt_nonneg _ _) (stopAt_isDiscretePMF r).summable
        rw [← hs1.tsum_add hs2]
        exact hs_B.tsum_le_tsum hpt (hs1.add hs2)
      have hexp_tg : Real.exp (C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2)) ≤ taoG r (c * lam) := by
        have hmr : (r : ℝ) ≤ (max r 1 : ℝ) := by exact_mod_cast le_max_left r 1
        have ht0_bd1 : t₀ ≤ lam / (4 * C_mgf * (max r 1 : ℝ)) := min_le_right _ _
        have hquad_le : C_mgf * (r : ℝ) * t₀ ^ 2 ≤ t₀ * (lam / 4) := by
          have hm1 : C_mgf * (max r 1 : ℝ) * t₀ ≤ lam / 4 := by
            have := mul_le_mul_of_nonneg_left ht0_bd1 (by positivity : 0 ≤ C_mgf * (max r 1 : ℝ))
            have hne : (max r 1 : ℝ) ≠ 0 := by positivity
            have heq : C_mgf * (max r 1 : ℝ) * (lam / (4 * C_mgf * (max r 1 : ℝ))) = lam / 4 := by
              field_simp [hCm_pos.ne', hne]
            linarith only [this, heq]
          have hmr1 : C_mgf * (r : ℝ) * t₀ ≤ C_mgf * (max r 1 : ℝ) * t₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmr hCm_pos.le) ht0_nn
          calc
            C_mgf * (r : ℝ) * t₀ ^ 2 = t₀ * (C_mgf * (r : ℝ) * t₀) := by ring
            _ ≤ t₀ * (lam / 4) := mul_le_mul_of_nonneg_left (hmr1.trans hm1) ht0_nn
        have hneg_le : C_mgf * (r : ℝ) * t₀ ^ 2 - t₀ * (lam / 2) ≤ -(t₀ * (lam / 4)) := by linarith
        refine le_trans (Real.exp_le_exp.mpr hneg_le) ?_
        unfold taoG
        have hc1 : c ≤ c_mgf / 4 := le_trans hc_le (le_trans (min_le_right _ _) (min_le_left _ _))
        have hc2 : c ≤ Real.sqrt (1 / (16 * C_mgf)) := le_trans hc_le (le_trans (min_le_right _ _) (min_le_right _ _))
        by_cases hbranch : c_mgf ≤ lam / (4 * C_mgf * (max r 1 : ℝ))
        · have ht0_eq : t₀ = c_mgf := min_eq_left hbranch
          rw [ht0_eq, if_neg hr0]
          have hlin : -(c_mgf * (lam / 4)) ≤ -|c * lam| := by
            rw [abs_of_nonneg (mul_nonneg hc_pos.le hlam)]
            nlinarith [hlam]
          linarith [Real.exp_le_exp.mpr hlin, Real.exp_pos (-((c * lam) ^ 2 / (r : ℝ)))]
        · have ht0_eq : t₀ = lam / (4 * C_mgf * (max r 1 : ℝ)) := min_eq_right (le_of_not_ge hbranch)
          have hr1 : max (r : ℝ) 1 = (r : ℝ) := max_eq_left (by exact_mod_cast Nat.pos_of_ne_zero hr0)
          rw [ht0_eq, if_neg hr0, hr1]
          have hsq_c : c ^ 2 ≤ 1 / (16 * C_mgf) :=
            (pow_le_pow_left₀ hc_pos.le hc2 2).trans_eq (Real.sq_sqrt (by positivity))
          have hquad_exp : -((lam / (4 * C_mgf * (r : ℝ))) * (lam / 4)) ≤ -((c * lam) ^ 2 / (r : ℝ)) := by
            have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
            have heq : (lam / (4 * C_mgf * (r : ℝ))) * (lam / 4) = (lam ^ 2 / (16 * C_mgf)) / (r : ℝ) := by ring
            rw [heq, neg_le_neg_iff]
            refine div_le_div_of_nonneg_right ?_ hr_pos.le
            calc
              (c * lam) ^ 2 = c ^ 2 * lam ^ 2 := by ring
              _ ≤ (1 / (16 * C_mgf)) * lam ^ 2 := mul_le_mul_of_nonneg_right hsq_c (sq_nonneg _)
              _ = lam ^ 2 / (16 * C_mgf) := by ring
          linarith [Real.exp_le_exp.mpr hquad_exp, Real.exp_pos (-|c * lam|)]
      linarith [hunion, hmarkov_pos, hmarkov_neg, hexp_tg]
    linarith [hsum_le, hA_bd, hB_bd]

private theorem tao_lemma_7_7_low_aux
    {c₀ C₀ c_pt c_s C_q C_e1 : ℝ}
    (hc₀_eq : c₀ = Real.log (25 / 24) / 2)
    (hC₀_eq : C₀ = (1 / 4 : ℝ) * (25 / 24 : ℝ) ^ 3)
    (hc₀_pos : 0 < c₀) (hC₀_pos : 0 < C₀) (hcpt_pos : 0 < c_pt) (hcs_pos : 0 < c_s) (hCq_pos : 0 < C_q)
    (hcpt_le_cs2 : c_pt ≤ c_s / 2) (hcpt_le_c096 : c_pt ≤ c₀ / 96)
    (hcs_le_80 : c_s ≤ c₀ / 80) (hcs_le_sq : c_s ≤ Real.sqrt (c₀ / (16 * (25 * C_q + 1))))
    (hquad_m : ∀ lam : Fin 2 → ℝ,
      vecL2Norm lam ≤ Real.log (25 / 24) / 2 / (4 * (max (2 : ℕ) 1 : ℝ)) →
        Real.exp (-vecDot lam (pmfMean holdPMF)) * realMGF holdPMF lam ≤ 1 + C_q * vecL2Norm lam ^ 2)
    (hCe1 : ∀ r : ℕ, 1 ≤ r → (r : ℝ) * Real.exp (-(c₀ / 16) * (r : ℝ)) ≤ C_e1 * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    {R : ℕ} (hR1 : 1 ≤ R) {v : Fin 2 → ℤ} (hv0 : (R : ℤ) ≤ v 0)
    (htg_exp : ∀ x : ℝ, 0 ≤ x → Real.exp (-c_pt * x) ≤ taoG R (c_pt * x)) :
    (∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) ≤
      2 * C₀ * C_e1 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
        taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
  let lamP : Fin 2 → ℝ := ![-(4 * c_s), c_s]
  let lamN : Fin 2 → ℝ := ![4 * c_s, -c_s]
  have hnormP : vecL2Norm lamP ≤ Real.log (25 / 24) / 2 / (4 * (max (2 : ℕ) 1 : ℝ)) := by
    rw [← hc₀_eq]
    have hsq : vecL2Norm lamP ^ 2 = 17 * c_s ^ 2 := by rw [vecL2Norm_sq, Fin.sum_univ_two]; dsimp [lamP]; ring
    have hle : vecL2Norm lamP ≤ 5 * c_s := by
      have h1 : vecL2Norm lamP ^ 2 ≤ (5 * c_s) ^ 2 := by rw [hsq]; nlinarith [sq_nonneg c_s]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (vecL2Norm_nonneg _), Real.sqrt_sq (by positivity)] at h2
    have hm : (4 * (max (2 : ℕ) 1 : ℝ)) = 8 := by norm_num
    rw [hm]; linarith only [hle, hcs_le_80, hc₀_pos]
  have hnormN : vecL2Norm lamN ≤ Real.log (25 / 24) / 2 / (4 * (max (2 : ℕ) 1 : ℝ)) := by
    have heq : vecL2Norm lamN = vecL2Norm lamP := by
      unfold vecL2Norm; rw [Fin.sum_univ_two, Fin.sum_univ_two]; dsimp [lamP, lamN]; ring_nf
    rwa [heq]
  have hm_term : ∀ m ∈ Finset.Ico 1 R,
      (∑' w : Fin 2 → ℤ, if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) ≤
        2 * C₀ * Real.exp (-(c₀ / 16) * (R : ℝ)) *
          Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmR : m < R := (Finset.mem_Ico.mp hm).2
    have hnormP' : vecL2Norm lamP ≤ c₀ / (4 * (max (2 : ℕ) 1 : ℝ)) := hc₀_eq ▸ hnormP
    have hnormN' : vecL2Norm lamN ≤ c₀ / (4 * (max (2 : ℕ) 1 : ℝ)) := hc₀_eq ▸ hnormN
    have hconvP := pmfConv_tilted_summable_and_tsum holdPMF_nonneg lamP
      (tilted_term_summable holdPMF_isDiscretePMF holdPMF_hasExpTail (hc₀_eq ▸ hnormP)) m
    have hconvN := pmfConv_tilted_summable_and_tsum holdPMF_nonneg lamN
      (tilted_term_summable holdPMF_isDiscretePMF holdPMF_hasExpTail (hc₀_eq ▸ hnormN)) m
    have hqP := hquad_m lamP hnormP
    have hqN := hquad_m lamN hnormN
    have hmeanP : vecDot lamP (pmfMean holdPMF) = 0 := by
      unfold vecDot; rw [Fin.sum_univ_two]; dsimp [lamP]; rw [holdPMF_mean_zero, holdPMF_mean_one]; ring
    have hmeanN : vecDot lamN (pmfMean holdPMF) = 0 := by
      unfold vecDot; rw [Fin.sum_univ_two]; dsimp [lamN]; rw [holdPMF_mean_zero, holdPMF_mean_one]; ring
    rw [hmeanP, neg_zero, Real.exp_zero, one_mul] at hqP
    rw [hmeanN, neg_zero, Real.exp_zero, one_mul] at hqN
    have hMGF_bd : (∑' v_u : Fin 2 → ℤ, holdPMF v_u * Real.exp (vecDot lamP (fun i => (v_u i : ℝ)))) ≤
        Real.exp (25 * C_q * c_s ^ 2) := by
      have hsq : vecL2Norm lamP ^ 2 ≤ 25 * c_s ^ 2 := by
        rw [vecL2Norm_sq, Fin.sum_univ_two]; dsimp [lamP]; nlinarith only [sq_nonneg c_s]
      calc
        realMGF holdPMF lamP ≤ 1 + C_q * vecL2Norm lamP ^ 2 := hqP
        _ ≤ 1 + C_q * (25 * c_s ^ 2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hCq_pos.le)
        _ = 1 + 25 * C_q * c_s ^ 2 := by ring
        _ ≤ Real.exp (25 * C_q * c_s ^ 2) := (add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _)
    have hMGF_bdN : (∑' v_u : Fin 2 → ℤ, holdPMF v_u * Real.exp (vecDot lamN (fun i => (v_u i : ℝ)))) ≤
        Real.exp (25 * C_q * c_s ^ 2) := by
      have hsq : vecL2Norm lamN ^ 2 ≤ 25 * c_s ^ 2 := by
        rw [vecL2Norm_sq, Fin.sum_univ_two]; dsimp [lamN]; nlinarith only [sq_nonneg c_s]
      calc
        realMGF holdPMF lamN ≤ 1 + C_q * vecL2Norm lamN ^ 2 := hqN
        _ ≤ 1 + C_q * (25 * c_s ^ 2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hCq_pos.le)
        _ = 1 + 25 * C_q * c_s ^ 2 := by ring
        _ ≤ Real.exp (25 * C_q * c_s ^ 2) := (add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _)
    have hpow_cs : (m : ℝ) * (25 * C_q * c_s ^ 2) ≤ (c₀ / 16) * (R : ℝ) := by
      have hcs2 : c_s ^ 2 ≤ c₀ / (16 * (25 * C_q + 1)) :=
        (pow_le_pow_left₀ hcs_pos.le hcs_le_sq 2).trans_eq (Real.sq_sqrt (by positivity))
      have hmR_r : (m : ℝ) ≤ (R : ℝ) := by exact_mod_cast hmR.le
      have h1 : 25 * C_q * c_s ^ 2 ≤ c₀ / 16 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
        have hle' : c_s ^ 2 * (16 * (25 * C_q + 1)) ≤ c₀ := (le_div_iff₀ (by positivity)).mp hcs2
        nlinarith only [hle', sq_nonneg c_s]
      exact (mul_le_mul hmR_r h1 (mul_nonneg (by positivity) (sq_nonneg c_s)) (Nat.cast_nonneg R)).trans_eq
        (mul_comm _ _)
    have hpt_w : ∀ w : Fin 2 → ℤ,
        (if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) ≤
          C₀ * Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
            Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
            (pmfConv holdPMF m w * Real.exp (vecDot lamP (fun i => (w i : ℝ))) +
             pmfConv holdPMF m w * Real.exp (vecDot lamN (fun i => (w i : ℝ)))) := by
      intro w
      split_ifs with hw_lt
      · by_cases hw0_z : stopPre m R w = 0
        · rw [hw0_z, zero_mul]
          exact mul_nonneg (by positivity)
            (add_nonneg (mul_nonneg (pmfConv_nonneg holdPMF_nonneg _ _) (Real.exp_pos _).le)
              (mul_nonneg (pmfConv_nonneg holdPMF_nonneg _ _) (Real.exp_pos _).le))
        obtain ⟨hm_le, _, _⟩ := stopPre_support hw0_z
        have hzw0 : (R : ℝ) / 2 ≤ ((v - w) 0 : ℝ) := by
          have hvR' : (R : ℤ) ≤ v 0 := hv0
          have h2 : (R : ℤ) ≤ 2 * ((v - w) 0) := by simp; omega
          have h2r : (R : ℝ) ≤ 2 * ((v - w) 0 : ℝ) := by exact_mod_cast h2
          linarith only [h2r]
        have hv0r : |(v 0 : ℝ) - (R : ℝ)| ≤ ((v - w) 0 : ℝ) := by
          have hvr' : (R : ℝ) ≤ (v 0 : ℝ) := by exact_mod_cast hv0
          have hge0 : 0 ≤ (v 0 : ℝ) - (R : ℝ) := sub_nonneg.mpr hvr'
          have hw_le_R : (w 0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (stopPre_support hw0_z).2.1.le
          rw [abs_of_nonneg hge0]
          have hvsub : ((v - w) 0 : ℝ) = (v 0 : ℝ) - (w 0 : ℝ) := by simp
          linarith only [hvsub, hw_le_R]
        have hnorm_ge0 : (R : ℝ) / 2 ≤ intVecL2Norm (v - w) :=
          le_trans hzw0 (le_trans (le_abs_self _) (abs_coord_le_vecL2Norm _ 0))
        have hnorm_ge_v0 : |(v 0 : ℝ) - (R : ℝ)| ≤ intVecL2Norm (v - w) :=
          le_trans hv0r (le_trans (le_abs_self _) (abs_coord_le_vecL2Norm _ 0))
        have hnorm_ge1 : |((v - w) 1 : ℝ)| ≤ intVecL2Norm (v - w) := abs_coord_le_vecL2Norm _ 1
        have hhold_vw : holdPMF (v - w) ≤ C₀ * Real.exp (-c₀ * intVecL2Norm (v - w)) := by
          rw [hc₀_eq, hC₀_eq]
          exact holdPMF_hasExpTail.2.2 (v - w)
        have hdotP : vecDot lamP (fun i => (w i : ℝ)) = c_s * ((w 1 : ℝ) - 4 * (w 0 : ℝ)) := by
          unfold vecDot; rw [Fin.sum_univ_two]; dsimp [lamP]; ring
        have hdotN : vecDot lamN (fun i => (w i : ℝ)) = -(c_s * ((w 1 : ℝ) - 4 * (w 0 : ℝ))) := by
          unfold vecDot; rw [Fin.sum_univ_two]; dsimp [lamN]; ring
        have hcs_abs : Real.exp (c_s * |(w 1 : ℝ) - 4 * (w 0 : ℝ)|) ≤
            Real.exp (vecDot lamP (fun i => (w i : ℝ))) + Real.exp (vecDot lamN (fun i => (w i : ℝ))) := by
          rw [hdotP, hdotN]
          rcases le_total 0 ((w 1 : ℝ) - 4 * (w 0 : ℝ)) with hp | hn
          · rw [abs_of_nonneg hp]; linarith [Real.exp_pos (-(c_s * ((w 1 : ℝ) - 4 * (w 0 : ℝ))))]
          · rw [abs_of_nonpos hn, mul_neg]; linarith [Real.exp_pos (c_s * ((w 1 : ℝ) - 4 * (w 0 : ℝ)))]
        have hexp_pt : Real.exp (-c₀ * intVecL2Norm (v - w)) ≤
            Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
              Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) * Real.exp (c_s * |(w 1 : ℝ) - 4 * (w 0 : ℝ)|) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hN_nn : 0 ≤ intVecL2Norm (v - w) := vecL2Norm_nonneg _
          have hc0N : 0 ≤ c₀ * intVecL2Norm (v - w) := mul_nonneg hc₀_pos.le hN_nn
          by_cases hv1R : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ 8 * (R : ℝ)
          · have hcs_nn : 0 ≤ c_s * |(w 1 : ℝ) - 4 * (w 0 : ℝ)| := mul_nonneg hcs_pos.le (abs_nonneg _)
            have h1 : c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ (c₀ / 12) * (R : ℝ) := by
              have h1a : c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ c_pt * (8 * (R : ℝ)) :=
                mul_le_mul_of_nonneg_left hv1R hcpt_pos.le
              have h1b : 8 * c_pt ≤ c₀ / 12 := by linarith only [hcpt_le_c096]
              have h1c : c_pt * (8 * (R : ℝ)) = (8 * c_pt) * (R : ℝ) := by ring
              exact h1a.trans (h1c ▸ mul_le_mul_of_nonneg_right h1b (Nat.cast_nonneg R))
            have h2 : c_pt * |(v 0 : ℝ) - (R : ℝ)| ≤ (c₀ / 8) * intVecL2Norm (v - w) :=
              mul_le_mul (hcpt_le_c096.trans (by linarith only [hc₀_pos])) hnorm_ge_v0 (abs_nonneg _) (by positivity)
            have h3 : (c₀ / 8) * (R : ℝ) ≤ (c₀ / 4) * intVecL2Norm (v - w) := by
              have := mul_le_mul_of_nonneg_left hnorm_ge0 (by positivity : 0 ≤ c₀ / 4)
              linarith only [this]
            have h4 : (c₀ / 12) * (R : ℝ) ≤ (c₀ / 4) * intVecL2Norm (v - w) := by
              have h4a : (c₀ / 12) * (R : ℝ) ≤ (c₀ / 8) * (R : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith only [hc₀_pos]) (Nat.cast_nonneg R)
              exact h4a.trans h3
            have h5 : (c₀ / 8) * (R : ℝ) + c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)| + c_pt * |(v 0 : ℝ) - (R : ℝ)| ≤
                c₀ * intVecL2Norm (v - w) := by
              linarith only [h1, h2, h3, h4, hc0N]
            linarith only [h5, hcs_nn]
          · have h8R : 8 * (R : ℝ) < |(v 1 : ℝ) - 4 * (R : ℝ)| := lt_of_not_ge hv1R
            have h4wR : 4 * |(w 0 : ℝ) - (R : ℝ)| ≤ 4 * (R : ℝ) := by
              have hw0_nn : (0 : ℝ) ≤ (w 0 : ℝ) := by exact_mod_cast (by omega : 0 ≤ w 0)
              have hwR_r : (w 0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : w 0 < R)
              rw [abs_of_nonpos (by linarith only [hwR_r])]; linarith only [hw0_nn, hwR_r]
            have htri : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ |((v - w) 1 : ℝ)| + |(w 1 : ℝ) - 4 * (w 0 : ℝ)| + 4 * |(w 0 : ℝ) - (R : ℝ)| := by
              have heq : (v 1 : ℝ) - 4 * (R : ℝ) = ((v - w) 1 : ℝ) + ((w 1 : ℝ) - 4 * (w 0 : ℝ)) + 4 * ((w 0 : ℝ) - (R : ℝ)) := by
                simp; ring
              rw [heq]
              have h1 := abs_add_le (((v - w) 1 : ℝ) + ((w 1 : ℝ) - 4 * (w 0 : ℝ))) (4 * ((w 0 : ℝ) - (R : ℝ)))
              have h2 := abs_add_le ((v - w) 1 : ℝ) ((w 1 : ℝ) - 4 * (w 0 : ℝ))
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h1
              linarith only [h1, h2]
            have hhalf : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ 2 * |((v - w) 1 : ℝ)| + 2 * |(w 1 : ℝ) - 4 * (w 0 : ℝ)| := by
              linarith only [htri, h4wR, h8R]
            have h1 : c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ (c₀ / 4) * intVecL2Norm (v - w) + c_s * |(w 1 : ℝ) - 4 * (w 0 : ℝ)| := by
              have hc_1 : 2 * c_pt ≤ c₀ / 4 := by linarith only [hcpt_le_c096, hc₀_pos]
              have hc_2 : 2 * c_pt ≤ c_s := by linarith only [hcpt_le_cs2]
              have ha := mul_le_mul_of_nonneg_left hhalf hcpt_pos.le
              have hb : 2 * c_pt * |((v - w) 1 : ℝ)| ≤ (c₀ / 4) * intVecL2Norm (v - w) :=
                mul_le_mul hc_1 hnorm_ge1 (abs_nonneg _) (by positivity)
              have hc' : 2 * c_pt * |(w 1 : ℝ) - 4 * (w 0 : ℝ)| ≤ c_s * |(w 1 : ℝ) - 4 * (w 0 : ℝ)| :=
                mul_le_mul_of_nonneg_right hc_2 (abs_nonneg _)
              linarith only [ha, hb, hc']
            have h2 : c_pt * |(v 0 : ℝ) - (R : ℝ)| ≤ (c₀ / 4) * intVecL2Norm (v - w) :=
              mul_le_mul (hcpt_le_c096.trans (by linarith only [hc₀_pos])) hnorm_ge_v0 (abs_nonneg _) (by positivity)
            have h3 : (c₀ / 8) * (R : ℝ) ≤ (c₀ / 4) * intVecL2Norm (v - w) := by
              have := mul_le_mul_of_nonneg_left hnorm_ge0 (by positivity : 0 ≤ c₀ / 4)
              linarith only [this]
            linarith only [h1, h2, h3, hc0N]
        calc
          stopPre m R w * holdPMF (v - w)
            ≤ pmfConv holdPMF m w * (C₀ * Real.exp (-c₀ * intVecL2Norm (v - w))) :=
              mul_le_mul (stopPre_le_pmfConv m R w) hhold_vw (holdPMF_nonneg _) (pmfConv_nonneg holdPMF_nonneg _ _)
          _ ≤ pmfConv holdPMF m w * (C₀ * (Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
                Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) * Real.exp (c_s * |(w 1 : ℝ) - 4 * (w 0 : ℝ)|))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_pt hC₀_pos.le) (pmfConv_nonneg holdPMF_nonneg _ _)
          _ ≤ pmfConv holdPMF m w * (C₀ * (Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
                Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
                (Real.exp (vecDot lamP (fun i => (w i : ℝ))) + Real.exp (vecDot lamN (fun i => (w i : ℝ)))))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs_abs (by positivity)) hC₀_pos.le) (pmfConv_nonneg holdPMF_nonneg _ _)
          _ = C₀ * Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
                Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
                (pmfConv holdPMF m w * Real.exp (vecDot lamP (fun i => (w i : ℝ))) +
                 pmfConv holdPMF m w * Real.exp (vecDot lamN (fun i => (w i : ℝ)))) := by ring
      · exact mul_nonneg (by positivity)
          (add_nonneg (mul_nonneg (pmfConv_nonneg holdPMF_nonneg _ _) (Real.exp_pos _).le)
            (mul_nonneg (pmfConv_nonneg holdPMF_nonneg _ _) (Real.exp_pos _).le))
    have hs_term : Summable (fun w : Fin 2 → ℤ =>
        if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) :=
      Summable.of_nonneg_of_le (fun w => by split_ifs; exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _); exact le_rfl)
        (fun w => by
          split_ifs
          · exact mul_le_of_le_one_right (stopPre_nonneg _ _ _)
              ((holdPMF_isDiscretePMF.summable.le_tsum (v - w) fun _ _ => holdPMF_nonneg _).trans_eq holdPMF_isDiscretePMF.tsum_eq_one)
          · exact stopPre_nonneg m R w)
        (stopPre_summable m R)
    have hsum_P := hconvP.1
    have hsum_N := hconvN.1
    have hsum_rhs : Summable (fun w : Fin 2 → ℤ =>
        C₀ * Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
          Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
          (pmfConv holdPMF m w * Real.exp (vecDot lamP (fun i => (w i : ℝ))) +
           pmfConv holdPMF m w * Real.exp (vecDot lamN (fun i => (w i : ℝ))))) :=
      (hsum_P.add hsum_N).mul_left _
    refine le_trans (hs_term.tsum_le_tsum hpt_w hsum_rhs) ?_
    rw [tsum_mul_left, hsum_P.tsum_add hsum_N, hconvP.2, hconvN.2]
    have hpow1 : (∑' v_u, holdPMF v_u * Real.exp (vecDot lamP (fun i => (v_u i : ℝ)))) ^ m ≤
        Real.exp ((c₀ / 16) * (R : ℝ)) := by
      calc
        _ ≤ (Real.exp (25 * C_q * c_s ^ 2)) ^ m := pow_le_pow_left₀ (tsum_nonneg fun _ => mul_nonneg (holdPMF_nonneg _) (Real.exp_pos _).le) hMGF_bd m
        _ = Real.exp ((m : ℝ) * (25 * C_q * c_s ^ 2)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((c₀ / 16) * (R : ℝ)) := Real.exp_le_exp.mpr hpow_cs
    have hpow2 : (∑' v_u, holdPMF v_u * Real.exp (vecDot lamN (fun i => (v_u i : ℝ)))) ^ m ≤
        Real.exp ((c₀ / 16) * (R : ℝ)) := by
      calc
        _ ≤ (Real.exp (25 * C_q * c_s ^ 2)) ^ m := pow_le_pow_left₀ (tsum_nonneg fun _ => mul_nonneg (holdPMF_nonneg _) (Real.exp_pos _).le) hMGF_bdN m
        _ = Real.exp ((m : ℝ) * (25 * C_q * c_s ^ 2)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((c₀ / 16) * (R : ℝ)) := Real.exp_le_exp.mpr hpow_cs
    have hexp_comb : Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp ((c₀ / 16) * (R : ℝ)) =
        Real.exp (-(c₀ / 16) * (R : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      C₀ * Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
          Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
          ((∑' v_u, holdPMF v_u * Real.exp (vecDot lamP (fun i => (v_u i : ℝ)))) ^ m +
           (∑' v_u, holdPMF v_u * Real.exp (vecDot lamN (fun i => (v_u i : ℝ)))) ^ m)
        ≤ C₀ * Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) *
            Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) * (2 * Real.exp ((c₀ / 16) * (R : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * C₀ * (Real.exp (-(c₀ / 8) * (R : ℝ)) * Real.exp ((c₀ / 16) * (R : ℝ))) *
            Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by ring
      _ = 2 * C₀ * Real.exp (-(c₀ / 16) * (R : ℝ)) *
            Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
          rw [hexp_comb]
  refine le_trans (Finset.sum_le_sum hm_term) ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hR_le : (((R - 1 : ℕ) : ℝ)) ≤ (R : ℝ) := by exact_mod_cast (by omega : R - 1 ≤ R)
  have hRe := hCe1 R hR1
  calc
    (((R - 1 : ℕ) : ℝ)) * (2 * C₀ * Real.exp (-(c₀ / 16) * (R : ℝ)) *
        Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|))
      ≤ 2 * C₀ * ((R : ℝ) * Real.exp (-(c₀ / 16) * (R : ℝ))) *
          Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
        have h1 := mul_le_mul_of_nonneg_right hR_le (by positivity : 0 ≤ 2 * C₀ * Real.exp (-(c₀ / 16) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|))
        linarith
    _ ≤ 2 * C₀ * (C_e1 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
          taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
        have hCe1_nn : 0 ≤ C_e1 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          le_trans (mul_nonneg (Nat.cast_nonneg R) (Real.exp_pos _).le) hRe
        refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hRe (by positivity))
          (htg_exp _ (abs_nonneg _)) (Real.exp_pos _).le (mul_nonneg (by positivity) hCe1_nn)) (Real.exp_pos _).le
    _ = 2 * C₀ * C_e1 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
          taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by ring

private theorem tao_lemma_7_7_pointwise_aux :
    ∃ c_pt C_pt : ℝ, 0 < c_pt ∧ 0 < C_pt ∧ ∀ (r : ℕ) (v : Fin 2 → ℤ),
      stopAt r v ≤
        C_pt * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
          taoG r (c_pt * |(v 1 : ℝ) - 4 * (r : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (r : ℝ)|) := by
  obtain ⟨c_mgf, C_mgf, hcm_pos, hCm_pos, _⟩ := stopAt_drift_chernoff
  obtain ⟨c_h, C_h, hch_pos, hCh_pos, hhold_pt, _⟩ := tao_lemma_7_6_hold
  set c₀ : ℝ := Real.log (25 / 24) / 2
  set C₀ : ℝ := (1 / 4 : ℝ) * (25 / 24 : ℝ) ^ 3
  have hc₀_pos : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  set c_w : ℝ := min (c_h / 40) (min (c₀ / 96) (min (c₀ / 80) (Real.sqrt (c₀ / (16 * (25 * C_mgf + 1))))))
  have hcw_pos : 0 < c_w := by
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))))
  obtain ⟨C_Ico, hCI_pos, hIco⟩ := sum_Ico_m_inv_taoG_le (c := c_h / 2) (by positivity)
  obtain ⟨C_q, hCq_pos, hquad_m⟩ := centered_mgf_quad_bound holdPMF_isDiscretePMF holdPMF_hasExpTail
  set c_s : ℝ := min (c₀ / 80) (Real.sqrt (c₀ / (16 * (25 * C_q + 1))))
  have hcs_pos : 0 < c_s := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  set c_pt : ℝ := min c_w (c_s / 2)
  have hcpt_pos : 0 < c_pt := lt_min hcw_pos (half_pos hcs_pos)
  have hcpt_le_cw : c_pt ≤ c_w := min_le_left _ _
  have hcpt_le_cs2 : c_pt ≤ c_s / 2 := min_le_right _ _
  have hcpt_le_ch40 : c_pt ≤ c_h / 40 := le_trans hcpt_le_cw (min_le_left _ _)
  have hcpt_le_c096 : c_pt ≤ c₀ / 96 := le_trans hcpt_le_cw (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr_exp_bd : ∀ a : ℝ, 0 < a → ∃ C_a : ℝ, 0 < C_a ∧
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) * Real.exp (-a * (r : ℝ)) ≤ C_a * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro a ha
    refine ⟨(2 / a) ^ 2, by positivity, fun r hr1 => ?_⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hpoly : (a * (r : ℝ)) ^ 2 / 2 ≤ Real.exp (a * (r : ℝ)) := by
      have h2 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a * (r : ℝ)) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_one, Nat.cast_ofNat, div_one] at h2
      nlinarith only [h2, ha, hr_pos]
    have hinv : Real.exp (-a * (r : ℝ)) ≤ 2 / (a ^ 2 * (r : ℝ) ^ 2) := by
      rw [show -a * (r : ℝ) = -(a * (r : ℝ)) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
      calc
        (Real.exp (a * (r : ℝ)))⁻¹ * (a ^ 2 * (r : ℝ) ^ 2)
          ≤ (Real.exp (a * (r : ℝ)))⁻¹ * (2 * Real.exp (a * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left (by nlinarith [hpoly]) (by positivity)
        _ = 2 := by field_simp [(Real.exp_pos _).ne']
    have hinv2 : (r : ℝ)⁻¹ ≤ (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hr_pow : (1 : ℝ) ≤ (r : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast hr1) (by norm_num)
      rw [Real.rpow_neg hr_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos _)
        ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr1) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _))
    have hmax : max (r : ℝ) 1 = (r : ℝ) := max_eq_left (by exact_mod_cast hr1)
    rw [hmax]
    calc
      (r : ℝ) * Real.exp (-a * (r : ℝ)) ≤ (r : ℝ) * (2 / (a ^ 2 * (r : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hinv hr_pos.le
      _ = (2 / a ^ 2) * (r : ℝ)⁻¹ := by field_simp [hr_pos.ne']
      _ ≤ (2 / a) ^ 2 * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hle_a : 2 / a ^ 2 ≤ (2 / a) ^ 2 := by rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg a)
        exact mul_le_mul hle_a hinv2 (by positivity) (by positivity)
  obtain ⟨C_e0, hCe0_pos, hCe0⟩ := hr_exp_bd (c₀ / 4) (by positivity)
  obtain ⟨C_e1, hCe1_pos, hCe1⟩ := hr_exp_bd (c₀ / 16) (by positivity)
  have hz_summable : Summable (fun z : Fin 2 → ℤ => Real.exp (-(c₀ / 8) * intVecL2Norm z)) :=
    summable_exp_neg_intVecL2Norm (c := c₀ / 8) (by positivity)
  set C_zsum : ℝ := ∑' z : Fin 2 → ℤ, Real.exp (-(c₀ / 8) * intVecL2Norm z)
  have hCz_nn : 0 ≤ C_zsum := tsum_nonneg fun _ => (Real.exp_pos _).le
  set C_pt : ℝ := max 1 (C₀ * C_e0 + 2 * C₀ * C_e1 + 2 * C_h * C_Ico * C₀ * C_zsum)
  have hCpt_pos : 0 < C_pt := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact ⟨c_pt, C_pt, hcpt_pos, hCpt_pos, fun r v => by
    by_cases hsv : stopAt r v = 0
    · rw [hsv]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCpt_pos.le (Real.rpow_nonneg (by positivity) _)) (taoG_nonneg _ _))
        (Real.exp_pos _).le
    have hv0 : (r : ℤ) ≤ v 0 := stopAt_support_ge hsv
    cases r with
    | zero =>
      have hv_eq : v = 0 := by
        by_contra hne
        unfold stopAt at hsv; simp [hne] at hsv
      subst hv_eq
      have h1 : (1 : ℝ) ≤ C_pt := le_max_left _ _
      have htg0 : taoG 0 (c_pt * |((0 : Fin 2 → ℤ) 1 : ℝ) - 4 * ((0 : ℕ) : ℝ)|) = 1 := by simp [taoG]
      have hexp0 : Real.exp (-c_pt * |((0 : Fin 2 → ℤ) 0 : ℝ) - ((0 : ℕ) : ℝ)|) = 1 := by simp
      have hst0 : stopAt 0 (0 : Fin 2 → ℤ) = 1 := by simp [stopAt]
      have hmax0 : (max ((0 : ℕ) : ℝ) 1) ^ (-(1 / 2 : ℝ)) = 1 := by simp
      rw [hst0, hmax0, htg0, hexp0, mul_one, mul_one, mul_one]
      exact h1
    | succ r =>
      set R : ℕ := r + 1
      have hR1 : 1 ≤ R := by omega
      have hmax : max (R : ℝ) 1 = (R : ℝ) := max_eq_left (by exact_mod_cast hR1)
      have htg_exp : ∀ x : ℝ, 0 ≤ x → Real.exp (-c_pt * x) ≤ taoG R (c_pt * x) := fun x hx => by
        unfold taoG
        rw [if_neg (by omega : R ≠ 0), abs_of_nonneg (mul_nonneg hcpt_pos.le hx),
          show -c_pt * x = -(c_pt * x) by ring]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
      have hstop_val : stopAt R v =
          (∑' w : Fin 2 → ℤ, stopPre 0 R w * holdPMF (v - w)) +
            ∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) := by
        have hdef : stopAt R v = if (R : ℤ) ≤ v 0 then
            ∑ m ∈ Finset.range R, ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0 := by
          dsimp [R, stopAt]
        rw [hdef, if_pos hv0, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hR1]
      -- Case `m = 0`:
      have hm0_val : ∑' w : Fin 2 → ℤ, stopPre 0 R w * holdPMF (v - w) = holdPMF v := by
        have hfn : (fun w : Fin 2 → ℤ => stopPre 0 R w * holdPMF (v - w)) =
            fun w => if w = 0 then holdPMF v else 0 := by
          ext w; unfold stopPre; by_cases hw : w = 0 <;> simp [hw, hR1]
        rw [hfn, tsum_ite_eq]
      have hm0_bd : holdPMF v ≤
          C₀ * C_e0 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
        have hht := holdPMF_hasExpTail.2.2 v
        have hnorm_R : (R : ℝ) ≤ intVecL2Norm v := by
          have : |(v 0 : ℝ)| ≤ intVecL2Norm v := abs_coord_le_vecL2Norm _ 0
          have hv0r : (R : ℝ) ≤ (v 0 : ℝ) := by exact_mod_cast hv0
          exact le_trans (le_trans hv0r (le_abs_self _)) this
        have hnorm_v0 : |(v 0 : ℝ) - (R : ℝ)| ≤ intVecL2Norm v := by
          have h0_nn : |(v 0 : ℝ)| ≤ intVecL2Norm v := abs_coord_le_vecL2Norm _ 0
          have hv0r : (R : ℝ) ≤ (v 0 : ℝ) := by exact_mod_cast hv0
          have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
          have hv0_nn : 0 ≤ (v 0 : ℝ) := le_trans hR_nn hv0r
          rw [abs_of_nonneg (sub_nonneg.mpr hv0r)]
          rw [abs_of_nonneg hv0_nn] at h0_nn
          linarith only [hv0r, hR_nn, h0_nn]
        have hnorm_v1 : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ 5 * intVecL2Norm v := by
          have h1 : |(v 1 : ℝ)| ≤ intVecL2Norm v := abs_coord_le_vecL2Norm _ 1
          have htri : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ |(v 1 : ℝ)| + 4 * (R : ℝ) := by
            simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (R : ℝ))] using abs_sub (v 1 : ℝ) (4 * (R : ℝ))
          linarith only [h1, htri, hnorm_R]
        have hexp_split : Real.exp (-c₀ * intVecL2Norm v) ≤
            Real.exp (-(c₀ / 4) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hc1 : c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ (c₀ / 2) * intVecL2Norm v := by
            have hca : c_pt ≤ c₀ / 10 := hcpt_le_c096.trans (by linarith only [hc₀_pos])
            exact (mul_le_mul hca hnorm_v1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have hc2 : c_pt * |(v 0 : ℝ) - (R : ℝ)| ≤ (c₀ / 4) * intVecL2Norm v := by
            have hcb : c_pt ≤ c₀ / 4 := hcpt_le_c096.trans (by linarith only [hc₀_pos])
            exact mul_le_mul hcb hnorm_v0 (abs_nonneg _) (by positivity)
          have hc3 : (c₀ / 4) * (R : ℝ) ≤ (c₀ / 4) * intVecL2Norm v :=
            mul_le_mul_of_nonneg_left hnorm_R (by positivity)
          linarith only [hc1, hc2, hc3]
        have hR1_le : Real.exp (-(c₀ / 4) * (R : ℝ)) ≤ C_e0 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have hce := hCe0 R hR1
          have h1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
          have hle1 : Real.exp (-(c₀ / 4) * (R : ℝ)) ≤ (R : ℝ) * Real.exp (-(c₀ / 4) * (R : ℝ)) :=
            le_mul_of_one_le_left (Real.exp_pos _).le h1R
          exact hle1.trans (hce.trans_eq (by rw [hmax]))
        calc
          holdPMF v ≤ C₀ * Real.exp (-c₀ * intVecL2Norm v) := hht
          _ ≤ C₀ * (Real.exp (-(c₀ / 4) * (R : ℝ)) * Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|)) :=
            mul_le_mul_of_nonneg_left hexp_split hC₀_pos.le
          _ ≤ C₀ * ((C_e0 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ))) * taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|)) := by
            refine mul_le_mul_of_nonneg_left ?_ hC₀_pos.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul hR1_le (htg_exp _ (abs_nonneg _)) (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
          _ = C₀ * C_e0 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) * taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by ring
      -- Split `1 ≤ m < R` into `2 * w 0 < R` and `R ≤ 2 * w 0`:
      have hm_split : ∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) =
          (∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) +
          (∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, if (R : ℤ) ≤ 2 * w 0 then stopPre m R w * holdPMF (v - w) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hs_all : Summable (fun w : Fin 2 → ℤ => stopPre m R w * holdPMF (v - w)) :=
          Summable.of_nonneg_of_le (fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))
            (fun w => mul_le_of_le_one_right (stopPre_nonneg m R w)
              ((holdPMF_isDiscretePMF.summable.le_tsum (v - w) fun _ _ => holdPMF_nonneg _).trans_eq holdPMF_isDiscretePMF.tsum_eq_one))
            (stopPre_summable m R)
        have hs1 : Summable (fun w : Fin 2 → ℤ => if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) :=
          Summable.of_nonneg_of_le (fun w => by split_ifs; exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _); exact le_rfl)
            (fun w => by split_ifs; exact le_rfl; exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)) hs_all
        have hs2 : Summable (fun w : Fin 2 → ℤ => if (R : ℤ) ≤ 2 * w 0 then stopPre m R w * holdPMF (v - w) else 0) :=
          Summable.of_nonneg_of_le (fun w => by split_ifs; exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _); exact le_rfl)
            (fun w => by split_ifs; exact le_rfl; exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)) hs_all
        rw [← hs1.tsum_add hs2]
        refine tsum_congr fun w => ?_
        by_cases h : 2 * w 0 < (R : ℤ)
        · rw [if_pos h, if_neg (by omega), add_zero]
        · rw [if_neg h, if_pos (by omega), zero_add]
      -- Subcase A: `2 * w 0 < R`
      have hlow_bd : (∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) ≤
          2 * C₀ * C_e1 * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) :=
        tao_lemma_7_7_low_aux rfl rfl hc₀_pos hC₀_pos hcpt_pos hcs_pos hCq_pos hcpt_le_cs2 hcpt_le_c096
          (min_le_left _ _) (min_le_right _ _) hquad_m hCe1 hR1 hv0 htg_exp
      -- Subcase B: `R ≤ 2 * w 0`
      have hhigh_bd : (∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, if (R : ℤ) ≤ 2 * w 0 then stopPre m R w * holdPMF (v - w) else 0) ≤
          2 * C_h * C_Ico * C₀ * C_zsum * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
        let G_z : ℕ → (Fin 2 → ℤ) → ℝ := fun m z =>
          if (R : ℤ) ≤ 2 * (v - z) 0 ∧ (v - z) 0 < (R : ℤ) then
            stopPre m R (v - z) * holdPMF z
          else 0
        have hreindex_m : ∀ m ∈ Finset.Ico 1 R,
            (∑' w : Fin 2 → ℤ, if (R : ℤ) ≤ 2 * w 0 then stopPre m R w * holdPMF (v - w) else 0) =
              ∑' z : Fin 2 → ℤ, G_z m z := by
          intro m _
          let e_sub : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
            ⟨fun z => v - z, fun w => v - w, fun _ => by simp, fun _ => by simp⟩
          rw [← e_sub.tsum_eq]
          refine tsum_congr fun z => ?_
          dsimp [e_sub, G_z]
          rw [show v - (v - z) = z by simp]
          by_cases hs : stopPre m R (v - z) = 0
          · simp [hs]
          · have hlt : v 0 - z 0 < (R : ℤ) := by simpa using (stopPre_support hs).2.1
            by_cases h1 : (R : ℤ) ≤ 2 * (v 0 - z 0) <;> simp [h1, hlt]
        have hG_sum : ∀ m : ℕ, Summable (G_z m) := fun m =>
          Summable.of_nonneg_of_le (fun z => by dsimp [G_z]; split_ifs; exact mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _); exact le_rfl)
            (fun z => by
              dsimp [G_z]; split_ifs
              · exact mul_le_of_le_one_left (holdPMF_nonneg z) (le_trans (stopPre_le_pmfConv _ _ _) (pmfConv_le_one holdPMF_isDiscretePMF _ _))
              · exact holdPMF_nonneg z)
            holdPMF_isDiscretePMF.summable
        have hswap : (∑ m ∈ Finset.Ico 1 R, ∑' w : Fin 2 → ℤ, if (R : ℤ) ≤ 2 * w 0 then stopPre m R w * holdPMF (v - w) else 0) =
            ∑' z : Fin 2 → ℤ, ∑ m ∈ Finset.Ico 1 R, G_z m z := by
          rw [Finset.sum_congr rfl hreindex_m, ← tsum_finset_sum' (Finset.Ico 1 R) fun m _ => hG_sum m]
        rw [hswap]
        have hz_pt : ∀ z : Fin 2 → ℤ,
            (∑ m ∈ Finset.Ico 1 R, G_z m z) ≤
              2 * C_h * C_Ico * C₀ * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
                Real.exp (-(c₀ / 8) * intVecL2Norm z) := by
          intro z
          by_cases hz_cond : (R : ℤ) ≤ 2 * (v - z) 0 ∧ (v - z) 0 < (R : ℤ)
          · have hhalf : (R : ℝ) / 2 ≤ ((v - z) 0 : ℝ) := by
              have h1 : (R : ℝ) ≤ 2 * ((v - z) 0 : ℝ) := by exact_mod_cast hz_cond.1
              linarith
            have hz0_ge : |(v 0 : ℝ) - (R : ℝ)| ≤ intVecL2Norm z := by
              have h0 : 0 ≤ (v 0 : ℝ) - (R : ℝ) := sub_nonneg.mpr (by exact_mod_cast hv0)
              have hz_ge : (v 0 : ℝ) - (R : ℝ) ≤ (z 0 : ℝ) := by
                have : (v - z) 0 < (R : ℤ) := hz_cond.2
                have h2 : v 0 - (R : ℤ) ≤ z 0 := by simp at this; omega
                exact_mod_cast h2
              rw [abs_of_nonneg h0]
              exact le_trans hz_ge (le_trans (le_abs_self _) (abs_coord_le_vecL2Norm _ 0))
            have hm_le_term : ∀ m ∈ Finset.Ico 1 R,
                G_z m z ≤ holdPMF z * (C_h * (m : ℝ)⁻¹ *
                  taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|) *
                  taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) := by
              intro m hm
              have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
              have hmR : m < R := (Finset.mem_Ico.mp hm).2
              dsimp [G_z]; rw [if_pos (by simpa using hz_cond), mul_comm (stopPre m R (v - z)) (holdPMF z)]
              refine mul_le_mul_of_nonneg_left ?_ (holdPMF_nonneg z)
              refine le_trans (stopPre_le_pmfConv m R (v - z)) (le_trans (hhold_pt m (v - z)) ?_)
              have hmax_m : (max (m : ℝ) 1) ^ (-(1 : ℝ)) = (m : ℝ)⁻¹ := by
                rw [max_eq_left (by exact_mod_cast hm1), Real.rpow_neg_one]
              rw [hmax_m]
              let dvec : Fin 2 → ℝ := fun i => ((v - z) i : ℝ) - (m : ℝ) * (if i = 0 then 4 else 16)
              have hnorm0 : |((v - z) 0 : ℝ) - 4 * (m : ℝ)| ≤ vecL2Norm dvec := by
                simpa [dvec, mul_comm] using abs_coord_le_vecL2Norm dvec 0
              have hnorm1 : |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)| ≤ 5 * vecL2Norm dvec := by
                have hA : |((v - z) 1 : ℝ) - 16 * (m : ℝ)| ≤ vecL2Norm dvec := by
                  simpa [dvec, mul_comm] using abs_coord_le_vecL2Norm dvec 1
                have heq : ((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ) =
                    (((v - z) 1 : ℝ) - 16 * (m : ℝ)) - 4 * (((v - z) 0 : ℝ) - 4 * (m : ℝ)) := by ring
                rw [heq]
                have hsub := abs_sub (((v - z) 1 : ℝ) - 16 * (m : ℝ)) (4 * (((v - z) 0 : ℝ) - 4 * (m : ℝ)))
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hsub
                linarith
              have htg_prod := taoG_le_mul_of_max_le m
                ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|)
                ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)
                ((c_h / 2) * vecL2Norm dvec)
                (by rw [abs_of_nonneg (by positivity)]; nlinarith [hch_pos])
                (by rw [abs_of_nonneg (by positivity)]; nlinarith [hch_pos])
              have hmono_a : taoG m (c_h * vecL2Norm dvec) ≤ taoG m (2 * ((c_h / 2) * vecL2Norm dvec)) :=
                taoG_mono_abs (by rw [show 2 * ((c_h / 2) * vecL2Norm dvec) = c_h * vecL2Norm dvec by ring])
              have hmono_y : taoG m ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) ≤
                  taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) :=
                taoG_mono_scale hm1 hmR.le _
              calc
                C_h * (m : ℝ)⁻¹ * taoG m (c_h * vecL2Norm dvec)
                  ≤ C_h * (m : ℝ)⁻¹ * (taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|) *
                      taoG m ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) :=
                    mul_le_mul_of_nonneg_left (le_trans hmono_a htg_prod) (by positivity)
                _ ≤ C_h * (m : ℝ)⁻¹ * (taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|) *
                      taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono_y (taoG_nonneg _ _)) (by positivity)
                _ = C_h * (m : ℝ)⁻¹ * taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|) *
                      taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) := by ring
            have hsum_Ico := hIco R ((v - z) 0 : ℝ) hR1 hhalf
            have hsum_m : ∑ m ∈ Finset.Ico 1 R, G_z m z ≤
                holdPMF z * C_h * C_Ico * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                  taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) := by
              refine le_trans (Finset.sum_le_sum hm_le_term) ?_
              have hfac : ∀ m ∈ Finset.Ico 1 R,
                  holdPMF z * (C_h * (m : ℝ)⁻¹ * taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|) *
                    taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) =
                    (holdPMF z * C_h * taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) *
                      ((m : ℝ)⁻¹ * taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|)) := fun m _ => by ring
              rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
              calc
                (holdPMF z * C_h * taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) *
                    ∑ m ∈ Finset.Ico 1 R, (m : ℝ)⁻¹ * taoG m ((c_h / 2) * |((v - z) 0 : ℝ) - 4 * (m : ℝ)|)
                  ≤ (holdPMF z * C_h * taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) *
                      (C_Ico * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ))) :=
                    mul_le_mul_of_nonneg_left hsum_Ico (mul_nonneg (mul_nonneg (holdPMF_nonneg z) hCh_pos.le) (taoG_nonneg _ _))
                _ = holdPMF z * C_h * C_Ico * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                      taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) := by ring
            have hhold_z := holdPMF_hasExpTail.2.2 z
            have htg_shift : Real.exp (-(c₀ / 4) * intVecL2Norm z) *
                taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) ≤
                2 * taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) := by
              by_cases hz_v1 : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ 12 * intVecL2Norm z
              · have h1 : Real.exp (-(c₀ / 4) * intVecL2Norm z) ≤ Real.exp (-c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) := by
                  refine Real.exp_le_exp.mpr ?_
                  have hc48 : c_pt ≤ c₀ / 48 := le_trans hcpt_le_c096 (by linarith only [hc₀_pos])
                  have h1a : c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ (c₀ / 48) * (12 * intVecL2Norm z) :=
                    mul_le_mul hc48 hz_v1 (abs_nonneg _) (by positivity)
                  linarith only [h1a]
                have htg_le2 : taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) ≤ 2 := by
                  unfold taoG; rw [if_neg (by omega : R ≠ 0)]
                  have ha1 : -(((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) ^ 2 / (R : ℝ)) ≤ 0 :=
                    neg_nonpos.mpr (by positivity)
                  have ha2 : -abs ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) ≤ 0 :=
                    neg_nonpos.mpr (abs_nonneg _)
                  linarith only [Real.exp_le_one_iff.mpr ha1, Real.exp_le_one_iff.mpr ha2]
                have h2 := htg_exp |(v 1 : ℝ) - 4 * (R : ℝ)| (abs_nonneg _)
                calc
                  Real.exp (-(c₀ / 4) * intVecL2Norm z) * taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)
                    ≤ taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * 2 :=
                      mul_le_mul (le_trans h1 h2) htg_le2 (taoG_nonneg _ _) (taoG_nonneg _ _)
                  _ = 2 * taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) := mul_comm _ _
              · have hgt : 12 * intVecL2Norm z < |(v 1 : ℝ) - 4 * (R : ℝ)| := lt_of_not_ge hz_v1
                have hz0_n : |(z 0 : ℝ)| ≤ intVecL2Norm z := abs_coord_le_vecL2Norm _ 0
                have hz1_n : |(z 1 : ℝ)| ≤ intVecL2Norm z := abs_coord_le_vecL2Norm _ 1
                have htri : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤
                    |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)| + |(z 1 : ℝ)| + 4 * |(z 0 : ℝ)| + 4 * |(v 0 : ℝ) - (R : ℝ)| := by
                  have heq : (v 1 : ℝ) - 4 * (R : ℝ) =
                      (((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)) + (z 1 : ℝ) - 4 * (z 0 : ℝ) + 4 * ((v 0 : ℝ) - (R : ℝ)) := by
                    simp; ring
                  rw [heq]
                  have h1 := abs_add_le ((((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)) + (z 1 : ℝ) - 4 * (z 0 : ℝ)) (4 * ((v 0 : ℝ) - (R : ℝ)))
                  have h2 := abs_sub ((((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)) + (z 1 : ℝ)) (4 * (z 0 : ℝ))
                  have h3 := abs_add_le (((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)) (z 1 : ℝ)
                  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h1 h2
                  linarith only [h1, h2, h3]
                have h4th : |(v 1 : ℝ) - 4 * (R : ℝ)| ≤ 4 * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)| := by
                  linarith only [hgt, hz0_n, hz1_n, hz0_ge, htri]
                have hmono := taoG_mono_abs (n := R)
                  (y := c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|)
                  (x := (c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)
                  (by
                    rw [abs_of_nonneg (mul_nonneg hcpt_pos.le (abs_nonneg _)),
                      abs_of_nonneg (mul_nonneg (div_nonneg hch_pos.le (by norm_num)) (abs_nonneg _))]
                    have ha := mul_le_mul_of_nonneg_left h4th hcpt_pos.le
                    have hb : c_pt * (4 * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) =
                        (4 * c_pt) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)| := by ring
                    have hc4 : 4 * c_pt ≤ c_h / 10 := by linarith only [hcpt_le_ch40]
                    rw [hb] at ha
                    exact ha.trans (mul_le_mul_of_nonneg_right hc4 (abs_nonneg _)))
                have hexp1 : Real.exp (-(c₀ / 4) * intVecL2Norm z) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc₀_pos])
                    (vecL2Norm_nonneg (fun i => (z i : ℝ))))
                linarith only [mul_le_mul hexp1 hmono (taoG_nonneg _ _) zero_le_one,
                  taoG_nonneg R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|)]
            have hz_exp_rem : Real.exp (-(3 * c₀ / 4) * intVecL2Norm z) ≤
                Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) * Real.exp (-(c₀ / 8) * intVecL2Norm z) := by
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have hc3 : c_pt ≤ c₀ / 2 := le_trans hcpt_le_c096 (by linarith only [hc₀_pos])
              have hzm : c_pt * |(v 0 : ℝ) - (R : ℝ)| ≤ (c₀ / 2) * intVecL2Norm z :=
                mul_le_mul hc3 hz0_ge (abs_nonneg _) (div_nonneg hc₀_pos.le (by norm_num))
              have h58 : (c₀ / 2) * intVecL2Norm z + (c₀ / 8) * intVecL2Norm z =
                  (5 * c₀ / 8) * intVecL2Norm z := by ring
              have h34 : (5 * c₀ / 8) * intVecL2Norm z ≤ (3 * c₀ / 4) * intVecL2Norm z :=
                mul_le_mul_of_nonneg_right (by linarith only [hc₀_pos]) (vecL2Norm_nonneg _)
              linarith only [hzm, h58, h34]
            calc
              ∑ m ∈ Finset.Ico 1 R, G_z m z
                ≤ holdPMF z * C_h * C_Ico * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                    taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) := hsum_m
              _ ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm z)) * C_h * C_Ico * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                    taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|) := by
                  refine mul_le_mul_of_nonneg_right ?_ (taoG_nonneg _ _)
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhold_z hCh_pos.le) hCI_pos.le)
                    (Real.rpow_nonneg (by positivity) _)
              _ = C_h * C_Ico * C₀ * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                    (Real.exp (-(c₀ / 4) * intVecL2Norm z) * taoG R ((c_h / 10) * |((v - z) 1 : ℝ) - 4 * ((v - z) 0 : ℝ)|)) *
                    Real.exp (-(3 * c₀ / 4) * intVecL2Norm z) := by
                  have hex : Real.exp (-c₀ * intVecL2Norm z) =
                      Real.exp (-(c₀ / 4) * intVecL2Norm z) * Real.exp (-(3 * c₀ / 4) * intVecL2Norm z) := by
                    rw [← Real.exp_add]; congr 1; ring
                  rw [hex]; ring
              _ ≤ C_h * C_Ico * C₀ * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                    (2 * taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|)) *
                    (Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) * Real.exp (-(c₀ / 8) * intVecL2Norm z)) := by
                  have hfac_nn : 0 ≤ C_h * C_Ico * C₀ * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
                    mul_nonneg (mul_nonneg (mul_nonneg hCh_pos.le hCI_pos.le) hC₀_pos.le)
                      (Real.rpow_nonneg (by positivity) _)
                  refine mul_le_mul (mul_le_mul_of_nonneg_left htg_shift hfac_nn) hz_exp_rem
                    (Real.exp_pos _).le (mul_nonneg hfac_nn (mul_nonneg (by norm_num) (taoG_nonneg _ _)))
              _ = 2 * C_h * C_Ico * C₀ * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
                    taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) *
                    Real.exp (-(c₀ / 8) * intVecL2Norm z) := by ring
          · have hz_zero : ∑ m ∈ Finset.Ico 1 R, G_z m z = 0 :=
              Finset.sum_eq_zero fun m _ => by dsimp [G_z]; rw [if_neg (by simpa using hz_cond)]
            rw [hz_zero]
            refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (taoG_nonneg _ _)) (Real.exp_pos _).le) (Real.exp_pos _).le
            exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
        have hs_fin : Summable (fun z : Fin 2 → ℤ => ∑ m ∈ Finset.Ico 1 R, G_z m z) :=
          summable_sum fun m _ => hG_sum m
        refine le_trans (hs_fin.tsum_le_tsum hz_pt (hz_summable.mul_left _)) ?_
        rw [tsum_mul_left]
        exact le_of_eq (by ring)
      -- Combine `m = 0`, `low`, `high`:
      rw [hstop_val, hm0_val, hm_split]
      have hCpt_le : C₀ * C_e0 + 2 * C₀ * C_e1 + 2 * C_h * C_Ico * C₀ * C_zsum ≤ C_pt := le_max_right _ _
      calc
        holdPMF v + ((∑ m ∈ Finset.Ico 1 R, ∑' w, if 2 * w 0 < (R : ℤ) then stopPre m R w * holdPMF (v - w) else 0) +
            ∑ m ∈ Finset.Ico 1 R, ∑' w, if (R : ℤ) ≤ 2 * w 0 then stopPre m R w * holdPMF (v - w) else 0)
          ≤ (C₀ * C_e0 + 2 * C₀ * C_e1 + 2 * C_h * C_Ico * C₀ * C_zsum) *
              (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
              taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
            linarith only [hm0_bd, hlow_bd, hhigh_bd]
        _ ≤ C_pt * (max R 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
              taoG R (c_pt * |(v 1 : ℝ) - 4 * (R : ℝ)|) * Real.exp (-c_pt * |(v 0 : ℝ) - (R : ℝ)|) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpt_le
              (Real.rpow_nonneg (by positivity) _)) (taoG_nonneg _ _)) (Real.exp_pos _).le
  ⟩

/-- **Tao (2022), Lemma 7.7 (`stop`):**
    Pointwise `O(max(r, 1)^{-1/2} G_r(c |L - 4 r|) e^{-c |j - r|})` local concentration and
    Chernoff tail concentration `O(G_r(c λ))` for the stopped holding-time process `stopAt r`. -/
theorem tao_lemma_7_7_stop :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (r : ℕ) (v : Fin 2 → ℤ),
        stopAt r v ≤
          C * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            taoG r (c * |(v 1 : ℝ) - 4 * (r : ℝ)|) * Real.exp (-c * |(v 0 : ℝ) - (r : ℝ)|)) ∧
      (∀ (r : ℕ) (lam : ℝ), 0 ≤ lam →
        (∑' v : Fin 2 → ℤ, if lam ≤ |(v 1 : ℝ) - 4 * (r : ℝ)| then stopAt r v else 0) ≤
          C * taoG r (c * lam)) := by
  obtain ⟨c_tail, hct_pos, htail_bd⟩ := tao_lemma_7_7_tail_aux
  obtain ⟨c_pt, C_pt, hcpt_pos, hCpt_pos, hpt_bd⟩ := tao_lemma_7_7_pointwise_aux
  set c : ℝ := min c_tail c_pt
  have hc_pos : 0 < c := lt_min hct_pos hcpt_pos
  have hc_le_tail : c ≤ c_tail := min_le_left _ _
  have hc_le_pt : c ≤ c_pt := min_le_right _ _
  refine ⟨c, max 4 C_pt, hc_pos, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_, ?_⟩
  · intro r v
    have hmono := taoG_mono_abs (n := r) (y := c * |(v 1 : ℝ) - 4 * (r : ℝ)|)
      (x := c_pt * |(v 1 : ℝ) - 4 * (r : ℝ)|) (by
        rw [abs_of_nonneg (mul_nonneg hc_pos.le (abs_nonneg _)),
          abs_of_nonneg (mul_nonneg hcpt_pos.le (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right hc_le_pt (abs_nonneg _))
    have hexp : Real.exp (-c_pt * |(v 0 : ℝ) - (r : ℝ)|) ≤ Real.exp (-c * |(v 0 : ℝ) - (r : ℝ)|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc_le_pt) (abs_nonneg _))
    refine le_trans (hpt_bd r v) ?_
    have hr_rpow_nn : 0 ≤ (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have h4_le : (0 : ℝ) ≤ max 4 C_pt := (lt_of_lt_of_le (by norm_num) (le_max_left 4 C_pt)).le
    refine mul_le_mul ?_ hexp (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg h4_le hr_rpow_nn) (taoG_nonneg _ _))
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right 4 C_pt) hr_rpow_nn) hmono
      (taoG_nonneg _ _) (mul_nonneg h4_le hr_rpow_nn)
  · intro r lam hlam
    exact le_trans (htail_bd c hc_pos hc_le_tail r lam hlam)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (taoG_nonneg _ _))

#print axioms tao_lemma_7_6_hold
#print axioms tao_lemma_7_7_stop

end

end

end CollatzAnalytic

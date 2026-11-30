/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.TaoSection7HoldingTime

/-!
# Tao (2022), Section 7: `Hold`/`Stop` Monotonicity, Lemmas 7.9–7.10, Propositions 7.8, 7.3, 7.1 & 1.17

Completes **Tao (2022), Section 7 (`arXiv:1909.03562`, key `tao2022` in `references.md`)** directly
from `taoQ`, `holdPMF` (`tao_lemma_7_6_hold`), `stopAt` (`tao_lemma_7_7_stop`), and the black-triangle
geometry of `TaoSection7Triangles`:
* Renewal bridge from `taoQ` and `geomPairTupleExpect` to `holdPMF` and `stopAt`;
* Exact number-theoretic vertical concentration law (`vertical_concentration_after_wall`);
* **Lemma 7.9 (`tao_lemma_7_9_many_triangles_white`)**: Many triangle exits force many white points;
* **Lemma 7.10 (`tao_lemma_7_10_large_triangles`)**: Large triangles are rarely hit shortly after a crossing;
* **Proposition 7.8 (`tao_proposition_7_8_mono`)**: Scale monotonicity `taoQMon n ξ J A m ≤ taoQMon n ξ J A (m - 1)`;
* **Proposition 7.3 (`tao_proposition_7_3`)**, **Proposition 7.1 (`tao_proposition_7_1`)**, and
  **Proposition 1.17 (`tao_proposition_1_17 : AllLevelFourierDecay`)**.
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology CollatzLean

noncomputable section

open Classical

/-! ## 1. `geomPairExpect` & `geomPairTupleExpect` Bounded Combinators and `Pascal` Chernoff -/

private theorem sum_range_coe_add_one_mul_pow' (r : ℝ) (N : ℕ) :
    (1 - r) ^ 2 * (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k) =
      1 - ((N + 1 : ℕ) : ℝ) * r ^ N + (N : ℝ) * r ^ (N + 1) := by
  induction N with
  | zero => simp
  | @succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ r N, pow_succ r (N + 1)]
    ring

private theorem one_add_nat_mul_le_pow' {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) :
    1 + (N : ℝ) * δ ≤ (1 + δ) ^ N := by
  induction N with
  | zero => simp
  | @succ N ih =>
    calc 1 + ((N + 1 : ℕ) : ℝ) * δ ≤ (1 + (N : ℝ) * δ) * (1 + δ) := by
          have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          have hsq : 0 ≤ (N : ℝ) * δ * δ := mul_nonneg (mul_nonneg hNnn hδ) hδ
          have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
          rw [hcast]; linarith
      _ ≤ (1 + δ) ^ N * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + δ) ^ (N + 1) := (pow_succ (1 + δ) N).symm

private theorem tendsto_nat_pow_mul_pow_zero' (d : ℕ) :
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
      have hδ_pos : 0 < δ := by have h1 : 1 < s / r := (one_lt_div hr_pos).mpr hrs; linarith
      have hten : Tendsto (fun N : ℕ => ((N : ℝ) ^ d * s ^ N) / δ) atTop (nhds 0) := by
        simpa [zero_div] using (ih s hs0 hs1).div_const δ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hten
        (fun N => by positivity) (fun N => ?_)
      have hber := one_add_nat_mul_le_pow' hδ_pos.le N
      have hsr : 1 + δ = s / r := by dsimp [δ]; ring
      rw [hsr] at hber
      have hpow_ne : r ^ N ≠ 0 := (pow_pos hr_pos N).ne'
      have hmul_N : (N : ℝ) * r ^ N ≤ s ^ N / δ := by
        have h1 : (N : ℝ) * δ ≤ (s / r) ^ N := by linarith
        have h2 : (N : ℝ) * δ * r ^ N ≤ (s / r) ^ N * r ^ N :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 N)
        rw [div_pow, div_mul_cancel₀ _ hpow_ne] at h2
        exact (le_div_iff₀ hδ_pos).mpr (by linarith)
      calc (N : ℝ) ^ (d + 1) * r ^ N = (N : ℝ) ^ d * ((N : ℝ) * r ^ N) := by rw [pow_succ]; ring
        _ ≤ (N : ℝ) ^ d * (s ^ N / δ) := mul_le_mul_of_nonneg_left hmul_N (pow_nonneg (Nat.cast_nonneg N) d)
        _ = ((N : ℝ) ^ d * s ^ N) / δ := by ring

private theorem hasSum_coe_add_one_mul_pow' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ k) (1 / (1 - r) ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))]
  have hne : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hr1))
  have hten_N1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * r ^ N) atTop (nhds 0) := by
    have h1 := tendsto_nat_pow_mul_pow_zero' 1 r hr0 hr1
    have h0 := tendsto_nat_pow_mul_pow_zero' 0 r hr0 hr1
    simpa using (h1.add h0).congr fun N => by push_cast; ring
  have hten_N : Tendsto (fun N : ℕ => (N : ℝ) * r ^ (N + 1)) atTop (nhds 0) := by
    simpa [pow_succ, mul_assoc] using (tendsto_nat_pow_mul_pow_zero' 1 r hr0 hr1).mul_const r
  have hnum : Tendsto (fun N : ℕ =>
      (1 - ((N + 1 : ℕ) : ℝ) * r ^ N + (N : ℝ) * r ^ (N + 1)) / (1 - r) ^ 2)
      atTop (nhds (1 / (1 - r) ^ 2)) := by
    convert (((tendsto_const_nhds.sub hten_N1).add hten_N).div_const ((1 - r) ^ 2)) using 1
    simp [sub_zero, add_zero]
  refine hnum.congr fun N => ?_
  rw [← sum_range_coe_add_one_mul_pow' r N, mul_div_cancel_left₀ _ hne]

private theorem pow_anti_of_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    a ^ n ≤ a ^ m := by
  rw [show n = m + (n - m) by omega, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg ha0 m) (pow_le_one₀ ha0 ha1)

private theorem hasSum_pascalW_split_geom :
    HasSum (fun s : ℕ => ((s + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) 1 := by
  have hfn : (fun s : ℕ => ((s + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) =
      fun s => (1 / 4 : ℝ) * (((s + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ s) := by
    ext s; rw [pow_add]; ring
  rw [hfn]
  have hbase := (hasSum_coe_add_one_mul_pow' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  convert hbase using 1
  norm_num

theorem geomPairExpect_const' (C : ℝ) : geomPairExpect (fun _ => C) = C := by
  rw [geomPairExpect_eq_pascal_tsum]
  rw [show (fun b : ℕ => pascalW b * C) = fun b => C * pascalW b by ext b; ring]
  rw [tsum_mul_left, hasSum_pascalW.tsum_eq, mul_one]

theorem geomPairExpect_mono_of_bd (C : ℝ) {f g : ℕ → ℝ}
    (hf0 : ∀ c, 2 ≤ c → 0 ≤ f c) (hfg : ∀ c, 2 ≤ c → f c ≤ g c)
    (hgC : ∀ c, 2 ≤ c → g c ≤ C) :
    geomPairExpect f ≤ geomPairExpect g := by
  have hC0 : 0 ≤ C := by
    have := hgC 2 le_rfl
    have := hf0 2 le_rfl
    have := hfg 2 le_rfl
    linarith
  have hsum_C : Summable (fun b : ℕ => pascalW b * C) :=
    hasSum_pascalW.summable.mul_right C
  have hsf : Summable (fun b : ℕ => pascalW b * f b) := by
    refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_) hsum_C
    · by_cases hb : 2 ≤ b
      · exact mul_nonneg (pascalW_nonneg b) (hf0 b hb)
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul]
    · by_cases hb : 2 ≤ b
      · exact mul_le_mul_of_nonneg_left ((hfg b hb).trans (hgC b hb)) (pascalW_nonneg b)
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul, zero_mul]
  have hsg : Summable (fun b : ℕ => pascalW b * g b) := by
    refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_) hsum_C
    · by_cases hb : 2 ≤ b
      · exact mul_nonneg (pascalW_nonneg b) ((hf0 b hb).trans (hfg b hb))
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul]
    · by_cases hb : 2 ≤ b
      · exact mul_le_mul_of_nonneg_left (hgC b hb) (pascalW_nonneg b)
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul, zero_mul]
  rw [geomPairExpect_eq_pascal_tsum, geomPairExpect_eq_pascal_tsum]
  exact hsf.tsum_le_tsum (fun b => by
    by_cases hb : 2 ≤ b
    · exact mul_le_mul_of_nonneg_left (hfg b hb) (pascalW_nonneg b)
    · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
      rw [h0, zero_mul, zero_mul]) hsg

theorem geomPairExpect_add_of_bd (C : ℝ) {f g : ℕ → ℝ}
    (hf : ∀ c, 2 ≤ c → 0 ≤ f c ∧ f c ≤ C)
    (hg : ∀ c, 2 ≤ c → 0 ≤ g c ∧ g c ≤ C) :
    geomPairExpect (fun c => f c + g c) = geomPairExpect f + geomPairExpect g := by
  have hC0 : 0 ≤ C := by linarith [(hf 2 le_rfl).1, (hf 2 le_rfl).2]
  have hsum_C : Summable (fun b : ℕ => pascalW b * C) := hasSum_pascalW.summable.mul_right C
  have hsf : Summable (fun b : ℕ => pascalW b * f b) := by
    refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_) hsum_C
    · by_cases hb : 2 ≤ b
      · exact mul_nonneg (pascalW_nonneg b) (hf b hb).1
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul]
    · by_cases hb : 2 ≤ b
      · exact mul_le_mul_of_nonneg_left (hf b hb).2 (pascalW_nonneg b)
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul, zero_mul]
  have hsg : Summable (fun b : ℕ => pascalW b * g b) := by
    refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_) hsum_C
    · by_cases hb : 2 ≤ b
      · exact mul_nonneg (pascalW_nonneg b) (hg b hb).1
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul]
    · by_cases hb : 2 ≤ b
      · exact mul_le_mul_of_nonneg_left (hg b hb).2 (pascalW_nonneg b)
      · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
        rw [h0, zero_mul, zero_mul]
  rw [geomPairExpect_eq_pascal_tsum, geomPairExpect_eq_pascal_tsum, geomPairExpect_eq_pascal_tsum]
  have hfn : (fun b : ℕ => pascalW b * (f b + g b)) = fun b => pascalW b * f b + pascalW b * g b := by
    ext b; ring
  rw [hfn, hsf.tsum_add hsg]

theorem geomPairTupleExpect_congr_len (m : ℕ) (G₁ G₂ : List ℕ → ℝ)
    (h : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → G₁ cs = G₂ cs) :
    geomPairTupleExpect m G₁ = geomPairTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact h [] rfl fun _ hc => by simp at hc
  | succ m ih =>
    simp only [geomPairTupleExpect, geomPairExpect]
    congr 1; funext s; congr 1
    exact ih (fun cs => G₁ ((s + 2) :: cs)) (fun cs => G₂ ((s + 2) :: cs)) fun cs hlen h2 =>
      h ((s + 2) :: cs) (by simp [hlen]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]

theorem geomPairTupleExpect_const (m : ℕ) (C : ℝ) :
    geomPairTupleExpect m (fun _ => C) = C := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [geomPairTupleExpect, ih]
    exact geomPairExpect_const' C

theorem geomPairTupleExpect_mul_const (m : ℕ) (a : ℝ) (G : List ℕ → ℝ) :
    geomPairTupleExpect m (fun cs => a * G cs) = a * geomPairTupleExpect m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih =>
    simp only [geomPairTupleExpect]
    have hr : (fun c => geomPairTupleExpect m (fun cs => a * G (c :: cs))) =
        fun c => a * geomPairTupleExpect m (fun cs => G (c :: cs)) := by
      funext c; exact ih (fun cs => G (c :: cs))
    rw [hr, geomPairExpect_mul_left]

theorem geomPairTupleExpect_add_of_bd (m : ℕ) (C : ℝ) (G₁ G₂ : List ℕ → ℝ)
    (h1 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₁ cs ∧ G₁ cs ≤ C)
    (h2 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₂ cs ∧ G₂ cs ≤ C) :
    geomPairTupleExpect m (fun cs => G₁ cs + G₂ cs) =
      geomPairTupleExpect m G₁ + geomPairTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => rfl
  | succ m ih =>
    have hC0 : 0 ≤ C := by
      have h0 := h1 (List.replicate (m + 1) 2) (List.length_replicate)
        (fun x hx => by rw [List.mem_replicate.mp hx |>.2])
      linarith [h0.1, h0.2]
    simp only [geomPairTupleExpect]
    have hcon : (fun c => geomPairTupleExpect m (fun cs => G₁ (c :: cs) + G₂ (c :: cs))) =
        fun c => if 2 ≤ c then
          geomPairTupleExpect m (fun cs => G₁ (c :: cs)) + geomPairTupleExpect m (fun cs => G₂ (c :: cs))
        else geomPairTupleExpect m (fun cs => G₁ (c :: cs) + G₂ (c :: cs)) := by
      funext c
      split_ifs with hc
      · exact ih _ _
          (fun cs hl h2c => h1 (c :: cs) (by simp [hl]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm])
          (fun cs hl h2c => h2 (c :: cs) (by simp [hl]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm])
      · rfl
    have heq_s : geomPairExpect (fun c => geomPairTupleExpect m (fun cs => G₁ (c :: cs) + G₂ (c :: cs))) =
        geomPairExpect (fun c => geomPairTupleExpect m (fun cs => G₁ (c :: cs)) +
          geomPairTupleExpect m (fun cs => G₂ (c :: cs))) := by
      unfold geomPairExpect
      congr 1; funext s
      congr 1
      exact ih _ _
        (fun cs hl h2c => h1 ((s + 2) :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2c x hm])
        (fun cs hl h2c => h2 ((s + 2) :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2c x hm])
    rw [heq_s]
    refine geomPairExpect_add_of_bd C
      (fun c hc => ⟨geomPairTupleExpect_nonneg (fun cs hl h2c => (h1 (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]).1),
        geomPairTupleExpect_le_const m C hC0 _ fun cs hl h2c => h1 (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]⟩)
      (fun c hc => ⟨geomPairTupleExpect_nonneg (fun cs hl h2c => (h2 (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]).1),
        geomPairTupleExpect_le_const m C hC0 _ fun cs hl h2c => h2 (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]⟩)

theorem geomPairTupleExpect_mono_of_bd (m : ℕ) (C : ℝ) (G₁ G₂ : List ℕ → ℝ)
    (h1 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₁ cs)
    (h12 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → G₁ cs ≤ G₂ cs)
    (h2 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → G₂ cs ≤ C) :
    geomPairTupleExpect m G₁ ≤ geomPairTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact h12 [] rfl fun _ hc => by simp at hc
  | succ m ih =>
    have hC0 : 0 ≤ C := by
      have hb := List.length_replicate (n := m + 1) (a := 2)
      have h2m : ∀ x ∈ List.replicate (m + 1) 2, 2 ≤ x := fun x hx => by
        rw [(List.mem_replicate.mp hx).2]
      linarith [h1 _ hb h2m, h12 _ hb h2m, h2 _ hb h2m]
    simp only [geomPairTupleExpect]
    refine geomPairExpect_mono_of_bd C ?_ ?_ ?_
    · intro c hc
      exact geomPairTupleExpect_nonneg fun cs hl h2c => h1 (c :: cs) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]
    · intro c hc
      exact ih _ _
        (fun cs hl h2c => h1 (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm])
        (fun cs hl h2c => h12 (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm])
        (fun cs hl h2c => h2 (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm])
    · intro c hc
      exact geomPairTupleExpect_le_const m C hC0 _ fun cs hl h2c =>
        ⟨le_trans (h1 (c :: cs) (by simp [hl]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm])
          (h12 (c :: cs) (by simp [hl]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]),
         h2 (c :: cs) (by simp [hl]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]⟩

theorem geomPairTupleExpect_append_factor (a b : ℕ) (G₁ G₂ : List ℕ → ℝ)
    (h1 : ∀ cs, cs.length = a → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₁ cs ∧ G₁ cs ≤ 1)
    (h2 : ∀ cs, cs.length = b → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₂ cs ∧ G₂ cs ≤ 1) :
    geomPairTupleExpect (a + b) (fun cs => G₁ (cs.take a) * G₂ (cs.drop a)) =
      geomPairTupleExpect a G₁ * geomPairTupleExpect b G₂ := by
  induction a generalizing G₁ with
  | zero =>
    rw [Nat.zero_add]
    have hcon : geomPairTupleExpect b (fun cs => G₁ (cs.take 0) * G₂ (cs.drop 0)) =
        geomPairTupleExpect b (fun cs => G₁ [] * G₂ cs) :=
      geomPairTupleExpect_congr_len b _ _ fun cs _ _ => by simp
    rw [hcon, geomPairTupleExpect_mul_const]
    rfl
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [geomPairTupleExpect]
    have heq_s : geomPairExpect (fun c => geomPairTupleExpect (a + b)
          (fun cs => G₁ ((c :: cs).take (a + 1)) * G₂ ((c :: cs).drop (a + 1)))) =
        geomPairExpect (fun c => geomPairTupleExpect b G₂ *
          geomPairTupleExpect a (fun cs => G₁ (c :: cs))) := by
      unfold geomPairExpect
      congr 1; funext s
      congr 1
      have hc : 2 ≤ s + 2 := by omega
      have h1c : ∀ cs, cs.length = a → (∀ x ∈ cs, 2 ≤ x) → 0 ≤ G₁ ((s + 2) :: cs) ∧ G₁ ((s + 2) :: cs) ≤ 1 :=
        fun cs hl h2c => h1 ((s + 2) :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2c x hm]
      have heq : (fun cs : List ℕ => G₁ (((s + 2) :: cs).take (a + 1)) * G₂ (((s + 2) :: cs).drop (a + 1))) =
          fun cs => G₁ ((s + 2) :: cs.take a) * G₂ (cs.drop a) := by
        ext cs; simp [List.take_succ_cons, List.drop_succ_cons]
      dsimp only
      rw [heq, ih (fun cs => G₁ ((s + 2) :: cs)) h1c, mul_comm]
    rw [heq_s, geomPairExpect_mul_left, mul_comm]

theorem geomPairTupleExpect_prefix_stopping_le (m : ℕ) (stop : List ℕ → Bool)
    (P : List ℕ → Prop)
    (huniq : ∀ a b, stop a = true → b ≠ [] → stop (a ++ b) = false)
    (p : ℝ) (hp0 : 0 ≤ p)
    (hp : ∀ pref, pref.length ≤ m → (∀ c ∈ pref, 2 ≤ c) → stop pref = true →
      geomPairTupleExpect (m - pref.length) (fun rem => if P (pref ++ rem) then 1 else 0) ≤ p) :
    geomPairTupleExpect m (fun cs => if P cs ∧ ∃ j ≤ m, stop (cs.take j) = true then 1 else 0) ≤ p := by
  induction m generalizing stop P with
  | zero =>
    by_cases h0 : stop [] = true
    · have hbase := hp [] le_rfl (fun _ hc => by simp at hc) h0
      simp only [Nat.sub_zero, List.nil_append, geomPairTupleExpect] at hbase
      simpa [geomPairTupleExpect, h0] using hbase
    · have hf : stop [] = false := Bool.eq_false_iff.mpr h0
      simp [geomPairTupleExpect, hf, hp0]
  | succ m ih =>
    by_cases h0 : stop [] = true
    · have hcongr : geomPairTupleExpect (m + 1)
          (fun cs => if P cs ∧ ∃ j ≤ m + 1, stop (cs.take j) = true then 1 else 0) =
          geomPairTupleExpect (m + 1) (fun cs => if P ([] ++ cs) then 1 else 0) := by
        refine geomPairTupleExpect_congr_len (m + 1) _ _ fun cs _ _ => ?_
        have hex : ∃ j ≤ m + 1, stop (cs.take j) = true := ⟨0, Nat.zero_le _, by simp [h0]⟩
        simp [hex]
      rw [hcongr]
      have hbase := hp [] (Nat.zero_le _) (fun _ hc => by simp at hc) h0
      simpa using hbase
    · have hf : stop [] = false := Bool.eq_false_iff.mpr h0
      simp only [geomPairTupleExpect]
      have hpt : ∀ c, 2 ≤ c →
          geomPairTupleExpect m (fun rem =>
            if P (c :: rem) ∧ ∃ j ≤ m + 1, stop ((c :: rem).take j) = true then (1 : ℝ) else 0) ≤ p := by
        intro c hc
        let stop' : List ℕ → Bool := fun l => stop (c :: l)
        let P' : List ℕ → Prop := fun l => P (c :: l)
        have huniq' : ∀ a b, stop' a = true → b ≠ [] → stop' (a ++ b) = false := by
          intro a b ha hb; exact huniq (c :: a) b ha hb
        have hp' : ∀ pref, pref.length ≤ m → (∀ x ∈ pref, 2 ≤ x) → stop' pref = true →
            geomPairTupleExpect (m - pref.length) (fun rem => if P' (pref ++ rem) then 1 else 0) ≤ p := by
          intro pref hlen h2pref hst
          have hbig := hp (c :: pref) (by simp [hlen])
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2pref x hm]) hst
          simpa [P', List.length_cons, Nat.succ_sub_succ] using hbig
        have hih := ih stop' P' huniq' hp'
        have hcongr : geomPairTupleExpect m (fun rem =>
              if P (c :: rem) ∧ ∃ j ≤ m + 1, stop ((c :: rem).take j) = true then (1 : ℝ) else 0) =
            geomPairTupleExpect m (fun rem =>
              if P' rem ∧ ∃ j ≤ m, stop' (rem.take j) = true then (1 : ℝ) else 0) := by
          refine geomPairTupleExpect_congr_len m _ _ fun rem _ _ => ?_
          have heq_ex : (∃ j ≤ m + 1, stop ((c :: rem).take j) = true) ↔
              ∃ j ≤ m, stop' (rem.take j) = true := by
            constructor
            · rintro ⟨j, hj, hst⟩
              cases j with
              | zero => simp [hf] at hst
              | succ j' => exact ⟨j', by omega, by simpa [stop', List.take_succ_cons] using hst⟩
            · rintro ⟨j', hj', hst⟩
              exact ⟨j' + 1, by omega, by simpa [stop', List.take_succ_cons] using hst⟩
          simp only [P', heq_ex]
        rw [hcongr]
        exact hih
      have hmono : geomPairExpect (fun c => geomPairTupleExpect m (fun rem =>
            if P (c :: rem) ∧ ∃ j ≤ m + 1, stop ((c :: rem).take j) = true then 1 else 0)) ≤
          geomPairExpect (fun _ => p) := by
        refine geomPairExpect_mono_of_bd (max 1 p)
          (fun c _ => geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
          hpt (fun _ _ => le_max_right 1 p)
      exact le_trans hmono (le_of_eq (geomPairExpect_const' p))

/-- `Pascal` MGF: `geomPairExpect (fun c => t ^ c) = t^2 / (2 - t)^2` for `0 < t < 2`. -/
theorem pascal_mgf_eq (t : ℝ) (ht0 : 0 < t) (ht2 : t < 2) :
    HasSum (fun b : ℕ => pascalW b * t ^ b) (t ^ 2 / (2 - t) ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ i ∈ Finset.range 2, pascalW i * t ^ i = 0 := by
    simp [Finset.sum_range_succ]
  rw [h01, sub_zero]
  have hr : 0 ≤ t / 2 := div_nonneg ht0.le (by norm_num)
  have hr1 : t / 2 < 1 := (div_lt_one (by norm_num)).mpr ht2
  have hbase := (hasSum_coe_add_one_mul_pow' hr hr1).mul_left ((t / 2) ^ 2)
  have hfn : (fun s : ℕ => pascalW (s + 2) * t ^ (s + 2)) =
      fun s => (t / 2) ^ 2 * (((s + 1 : ℕ) : ℝ) * (t / 2) ^ s) := by
    ext s
    unfold pascalW
    rw [if_pos (by omega)]
    have hsub : s + 2 - 1 = s + 1 := by omega
    rw [hsub]
    ring
  rw [hfn]
  convert hbase using 1
  have hne : (2 - t) ≠ 0 := sub_ne_zero.mpr ht2.ne'
  field_simp [hne]

theorem geomPairTupleExpect_exp_mul (m : ℕ) (t : ℝ) (ht0 : 0 < t) (ht2 : t < 2) :
    geomPairTupleExpect m (fun cs => t ^ cs.sum) = (t ^ 2 / (2 - t) ^ 2) ^ m := by
  induction m with
  | zero => simp [geomPairTupleExpect]
  | succ m ih =>
    simp only [geomPairTupleExpect]
    have hcon : (fun c : ℕ => geomPairTupleExpect m (fun cs => t ^ (c :: cs).sum)) =
        fun c => (t ^ 2 / (2 - t) ^ 2) ^ m * t ^ c := by
      funext c
      have hpow : (fun cs : List ℕ => t ^ (c :: cs).sum) = fun cs => t ^ c * t ^ cs.sum := by
        ext cs; rw [List.sum_cons, pow_add]
      rw [hpow, geomPairTupleExpect_mul_const, ih, mul_comm]
    rw [hcon, geomPairExpect_mul_left, geomPairExpect_eq_pascal_tsum, (pascal_mgf_eq t ht0 ht2).tsum_eq,
      pow_succ]
    ring

/-- `geomPairTupleExpect` of any nonneg unbounded MGF vs indicator of `t ^ cs.sum`: Markov upper bound. -/
theorem geomPairTupleExpect_indicator_le_pascal_mgf (m : ℕ) (P : List ℕ → Prop)
    (t C : ℝ) (ht0 : 0 < t) (ht2 : t < 2) (hC0 : 0 ≤ C)
    (hbd : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → P cs → C ≤ t ^ cs.sum) :
    geomPairTupleExpect m (fun cs => if P cs then C else 0) ≤ (t ^ 2 / (2 - t) ^ 2) ^ m := by
  have hle : geomPairTupleExpect m (fun cs => if P cs then C else 0) ≤
      geomPairTupleExpect m (fun cs => t ^ cs.sum) := by
    induction m generalizing P C with
    | zero =>
      simp only [geomPairTupleExpect]
      split_ifs with hp
      · exact hbd [] rfl (fun _ hc => by simp at hc) hp
      · simp
    | succ m ih =>
      simp only [geomPairTupleExpect]
      have hpt : ∀ c, 2 ≤ c →
          geomPairTupleExpect m (fun cs => if P (c :: cs) then C else 0) ≤
            (t ^ 2 / (2 - t) ^ 2) ^ m * t ^ c := by
        intro c hc
        have hstep := ih (fun cs => P (c :: cs)) (C / t ^ c) (div_nonneg hC0 (pow_nonneg ht0.le c))
          (fun cs hl h2 hp => by
            rw [div_le_iff₀ (pow_pos ht0 c), mul_comm (t ^ cs.sum) (t ^ c), ← pow_add, ← List.sum_cons]
            exact hbd (c :: cs) (by simp [hl]) (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]) hp)
        have hmul_eq : geomPairTupleExpect m (fun cs => if P (c :: cs) then C else 0) =
            t ^ c * geomPairTupleExpect m (fun cs => if P (c :: cs) then C / t ^ c else 0) := by
          have hfn : (fun cs : List ℕ => if P (c :: cs) then C else 0) =
              fun cs => t ^ c * if P (c :: cs) then C / t ^ c else 0 := by
            ext cs; split_ifs
            · exact (mul_div_cancel₀ C (pow_pos ht0 c).ne').symm
            · exact (mul_zero _).symm
          rw [hfn, geomPairTupleExpect_mul_const]
        rw [hmul_eq]
        exact (mul_le_mul_of_nonneg_left hstep (pow_nonneg ht0.le c)).trans_eq
          (by rw [geomPairTupleExpect_exp_mul m t ht0 ht2, mul_comm])
      have hterm : ∀ b : ℕ, pascalW b * geomPairTupleExpect m (fun cs => if P (b :: cs) then C else 0) ≤
          ((t ^ 2 / (2 - t) ^ 2) ^ m) * (pascalW b * t ^ b) := by
        intro b
        by_cases hb : 2 ≤ b
        · calc pascalW b * geomPairTupleExpect m (fun cs => if P (b :: cs) then C else 0)
              ≤ pascalW b * ((t ^ 2 / (2 - t) ^ 2) ^ m * t ^ b) :=
                mul_le_mul_of_nonneg_left (hpt b hb) (pascalW_nonneg b)
            _ = (t ^ 2 / (2 - t) ^ 2) ^ m * (pascalW b * t ^ b) := by ring
        · have h0 : pascalW b = 0 := by unfold pascalW; rw [if_neg hb]
          rw [h0, zero_mul, zero_mul, mul_zero]
      have hsum_rhs : HasSum (fun b => (t ^ 2 / (2 - t) ^ 2) ^ m * (pascalW b * t ^ b))
          ((t ^ 2 / (2 - t) ^ 2) ^ (m + 1)) := by
        convert (pascal_mgf_eq t ht0 ht2).mul_left ((t ^ 2 / (2 - t) ^ 2) ^ m) using 1
        rw [pow_succ]
      have hsum_lhs : Summable (fun b => pascalW b *
            geomPairTupleExpect m (fun cs => if P (b :: cs) then C else 0)) := by
        refine Summable.of_nonneg_of_le (fun b => mul_nonneg (pascalW_nonneg b)
          (geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> linarith)) hterm hsum_rhs.summable
      rw [geomPairExpect_eq_pascal_tsum]
      have hres := (hsum_lhs.tsum_le_tsum hterm hsum_rhs.summable).trans_eq hsum_rhs.tsum_eq
      have heq_m : geomPairTupleExpect (m + 1) (fun cs => t ^ cs.sum) = (t ^ 2 / (2 - t) ^ 2) ^ (m + 1) :=
        geomPairTupleExpect_exp_mul (m + 1) t ht0 ht2
      exact hres.trans_eq heq_m.symm
  exact hle.trans_eq (geomPairTupleExpect_exp_mul m t ht0 ht2)

/-- Markov Chernoff bound directly to `(t^2 / (2-t)^2)^m`: avoids redundant equality conversion. -/
theorem geomPairTupleExpect_markov_exp (m : ℕ) (P : List ℕ → Prop)
    (t C : ℝ) (ht0 : 0 < t) (ht2 : t < 2) (hC0 : 0 < C)
    (hbd : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → P cs → C ≤ t ^ cs.sum) :
    geomPairTupleExpect m (fun cs => if P cs then (1 : ℝ) else 0) ≤
      C⁻¹ * (t ^ 2 / (2 - t) ^ 2) ^ m := by
  have h1 := geomPairTupleExpect_indicator_le_pascal_mgf m P t C ht0 ht2 hC0.le hbd
  have heq : (fun cs : List ℕ => if P cs then C else 0) = fun cs => C * (if P cs then (1 : ℝ) else 0) := by
    ext cs; split_ifs <;> ring
  rw [heq, geomPairTupleExpect_mul_const] at h1
  exact (le_inv_mul_iff₀ hC0).mpr (by simpa [mul_comm] using h1)

/-- Upper and lower `Pascal` Chernoff tail bounds around `4 * s`. -/
theorem geomPairTupleExpect_pascal_chernoff_dev (s Δ : ℕ) (hs_le : s ≤ 7 * Δ) :
    geomPairTupleExpect s (fun cs => if 4 * s + Δ ≤ cs.sum ∨ cs.sum + Δ ≤ 4 * s then (1 : ℝ) else 0) ≤
      2 * (993 / 1000 : ℝ) ^ Δ := by
  have hadd : geomPairTupleExpect s
        (fun cs => if 4 * s + Δ ≤ cs.sum ∨ cs.sum + Δ ≤ 4 * s then (1 : ℝ) else 0) ≤
      geomPairTupleExpect s (fun cs => if 4 * s + Δ ≤ cs.sum then (1 : ℝ) else 0) +
        geomPairTupleExpect s (fun cs => if cs.sum + Δ ≤ 4 * s then (1 : ℝ) else 0) := by
    rw [← geomPairTupleExpect_add_of_bd s 1 _ _
      (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)]
    exact geomPairTupleExpect_mono_of_bd s 2 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun cs _ _ => by by_cases h1 : 4 * s + Δ ≤ cs.sum <;> by_cases h2 : cs.sum + Δ ≤ 4 * s <;> simp [h1, h2])
      (fun _ _ _ => by split_ifs <;> norm_num)
  have hup : geomPairTupleExpect s (fun cs => if 4 * s + Δ ≤ cs.sum then (1 : ℝ) else 0) ≤
      (993 / 1000 : ℝ) ^ Δ := by
    have ht0 : (0 : ℝ) < 21 / 20 := by norm_num
    have ht2 : (21 / 20 : ℝ) < 2 := by norm_num
    have hC0 : (0 : ℝ) < (21 / 20 : ℝ) ^ (4 * s + Δ) := by positivity
    have hmkv := geomPairTupleExpect_markov_exp s (fun cs => 4 * s + Δ ≤ cs.sum)
      (21 / 20) ((21 / 20 : ℝ) ^ (4 * s + Δ)) ht0 ht2 hC0 fun cs _ _ hp =>
      pow_le_pow_right₀ (by norm_num) hp
    refine le_trans (by convert hmkv) ?_
    have hrw : ((21 / 20 : ℝ) ^ (4 * s + Δ))⁻¹ * ((21 / 20 : ℝ) ^ 2 / (2 - (21 / 20 : ℝ)) ^ 2) ^ s =
        (160000 / 159201 : ℝ) ^ s * (20 / 21 : ℝ) ^ Δ := by
      have heq_base : (21 / 20 : ℝ) ^ 2 / (2 - (21 / 20 : ℝ)) ^ 2 = (441 / 361 : ℝ) := by norm_num
      rw [heq_base, pow_add, mul_inv, ← inv_pow, ← inv_pow]
      have h1 : ((21 / 20 : ℝ)⁻¹) ^ (4 * s) * (441 / 361 : ℝ) ^ s = (160000 / 159201 : ℝ) ^ s := by
        rw [pow_mul, ← mul_pow]
        congr 1; norm_num
      have h2 : ((21 / 20 : ℝ)⁻¹) ^ Δ = (20 / 21 : ℝ) ^ Δ := by congr 1; norm_num
      rw [h2]
      calc (((21 / 20 : ℝ)⁻¹) ^ (4 * s) * (20 / 21 : ℝ) ^ Δ) * (441 / 361 : ℝ) ^ s
          = (((21 / 20 : ℝ)⁻¹) ^ (4 * s) * (441 / 361 : ℝ) ^ s) * (20 / 21 : ℝ) ^ Δ := by ring
        _ = (160000 / 159201 : ℝ) ^ s * (20 / 21 : ℝ) ^ Δ := by rw [h1]
    rw [hrw]
    calc (160000 / 159201 : ℝ) ^ s * (20 / 21 : ℝ) ^ Δ
        ≤ (160000 / 159201 : ℝ) ^ (7 * Δ) * (20 / 21 : ℝ) ^ Δ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs_le) (by positivity)
      _ = ((160000 / 159201 : ℝ) ^ 7 * (20 / 21 : ℝ)) ^ Δ := by rw [pow_mul, ← mul_pow]
      _ ≤ (993 / 1000 : ℝ) ^ Δ := pow_le_pow_left₀ (by positivity) (by norm_num) Δ
  have hlo : geomPairTupleExpect s (fun cs => if cs.sum + Δ ≤ 4 * s then (1 : ℝ) else 0) ≤
      (993 / 1000 : ℝ) ^ Δ := by
    have ht0 : (0 : ℝ) < 19 / 20 := by norm_num
    have ht2 : (19 / 20 : ℝ) < 2 := by norm_num
    have hC0 : (0 : ℝ) < (20 / 19 : ℝ) ^ Δ * (19 / 20 : ℝ) ^ (4 * s) := by positivity
    have hmkv := geomPairTupleExpect_markov_exp s (fun cs => cs.sum + Δ ≤ 4 * s)
      (19 / 20) ((20 / 19 : ℝ) ^ Δ * (19 / 20 : ℝ) ^ (4 * s)) ht0 ht2 hC0 fun cs _ _ hp => by
      have hsub : cs.sum ≤ 4 * s - Δ := by omega
      have hΔ : Δ ≤ 4 * s := by omega
      have hp1 : (20 / 19 : ℝ) ^ Δ * (19 / 20 : ℝ) ^ (4 * s) = (19 / 20 : ℝ) ^ (4 * s - Δ) := by
        conv_lhs => rw [show 4 * s = (4 * s - Δ) + Δ by omega, pow_add]
        have hinv : (20 / 19 : ℝ) ^ Δ * (19 / 20 : ℝ) ^ Δ = 1 := by rw [← mul_pow]; norm_num
        calc (20 / 19 : ℝ) ^ Δ * ((19 / 20 : ℝ) ^ (4 * s - Δ) * (19 / 20 : ℝ) ^ Δ)
            = ((20 / 19 : ℝ) ^ Δ * (19 / 20 : ℝ) ^ Δ) * (19 / 20 : ℝ) ^ (4 * s - Δ) := by ring
          _ = (19 / 20 : ℝ) ^ (4 * s - Δ) := by rw [hinv, one_mul]
      rw [hp1]
      exact pow_anti_of_le_one (by norm_num) (by norm_num) hsub
    refine le_trans (by convert hmkv) ?_
    have hrw : ((20 / 19 : ℝ) ^ Δ * (19 / 20 : ℝ) ^ (4 * s))⁻¹ *
          ((19 / 20 : ℝ) ^ 2 / (2 - (19 / 20 : ℝ)) ^ 2) ^ s =
        (160000 / 159201 : ℝ) ^ s * (19 / 20 : ℝ) ^ Δ := by
      have heq_base : (19 / 20 : ℝ) ^ 2 / (2 - (19 / 20 : ℝ)) ^ 2 = (361 / 441 : ℝ) := by norm_num
      rw [heq_base, mul_inv, ← inv_pow, ← inv_pow]
      have h1 : ((19 / 20 : ℝ)⁻¹) ^ (4 * s) * (361 / 441 : ℝ) ^ s = (160000 / 159201 : ℝ) ^ s := by
        rw [pow_mul, ← mul_pow]; congr 1; norm_num
      have h2 : ((20 / 19 : ℝ)⁻¹) ^ Δ = (19 / 20 : ℝ) ^ Δ := by congr 1; norm_num
      rw [h2]; calc
        (19 / 20 : ℝ) ^ Δ * ((19 / 20 : ℝ)⁻¹) ^ (4 * s) * (361 / 441 : ℝ) ^ s =
            (((19 / 20 : ℝ)⁻¹) ^ (4 * s) * (361 / 441 : ℝ) ^ s) * (19 / 20 : ℝ) ^ Δ := by ring
        _ = (160000 / 159201 : ℝ) ^ s * (19 / 20 : ℝ) ^ Δ := by rw [h1]
    rw [hrw]
    calc (160000 / 159201 : ℝ) ^ s * (19 / 20 : ℝ) ^ Δ
        ≤ (160000 / 159201 : ℝ) ^ (7 * Δ) * (19 / 20 : ℝ) ^ Δ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs_le) (by positivity)
      _ = ((160000 / 159201 : ℝ) ^ 7 * (19 / 20 : ℝ)) ^ Δ := by rw [pow_mul, ← mul_pow]
      _ ≤ (993 / 1000 : ℝ) ^ Δ := pow_le_pow_left₀ (by positivity) (by norm_num) Δ
  linarith

/-- Lower Chernoff bound for `Pascal` when `4 * cs.sum ≤ 9 * s` (`cs.sum ≤ (9/4) s`). -/
theorem geomPairTupleExpect_pascal_very_low (s : ℕ) :
    geomPairTupleExpect s (fun cs => if 4 * cs.sum ≤ 9 * s then (1 : ℝ) else 0) ≤
      (97 / 100 : ℝ) ^ s := by
  have ht0 : (0 : ℝ) < 19 / 20 := by norm_num
  have ht2 : (19 / 20 : ℝ) < 2 := by norm_num
  have hC0 : (0 : ℝ) < (19 / 20 : ℝ) ^ ((9 * s) / 4) := by positivity
  have hmkv : geomPairTupleExpect s (fun cs => if 4 * cs.sum ≤ 9 * s then (1 : ℝ) else 0) ≤
      (((19 / 20 : ℝ) ^ ((9 * s) / 4))⁻¹) * ((19 / 20 : ℝ) ^ 2 / (2 - (19 / 20 : ℝ)) ^ 2) ^ s := by
    convert geomPairTupleExpect_markov_exp s (fun cs => 4 * cs.sum ≤ 9 * s)
      (19 / 20) ((19 / 20 : ℝ) ^ ((9 * s) / 4)) ht0 ht2 hC0 fun cs _ _ hp => ?_
    exact pow_anti_of_le_one (by norm_num) (by norm_num) (by omega)
  refine le_trans hmkv ?_
  have heq_base : (19 / 20 : ℝ) ^ 2 / (2 - (19 / 20 : ℝ)) ^ 2 = (361 / 441 : ℝ) := by norm_num
  rw [heq_base, ← inv_pow, show (19 / 20 : ℝ)⁻¹ = (20 / 19 : ℝ) by norm_num]
  refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity) ?_
  calc
    ((20 / 19 : ℝ) ^ ((9 * s) / 4) * (361 / 441 : ℝ) ^ s) ^ 4
      = (20 / 19 : ℝ) ^ (4 * ((9 * s) / 4)) * (361 / 441 : ℝ) ^ (4 * s) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm ((9 * s) / 4) 4, mul_comm s 4]
    _ ≤ (20 / 19 : ℝ) ^ (9 * s) * (361 / 441 : ℝ) ^ (4 * s) := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = ((20 / 19 : ℝ) ^ 9 * (361 / 441 : ℝ) ^ 4) ^ s := by
        rw [pow_mul, pow_mul, ← mul_pow]
    _ ≤ ((97 / 100 : ℝ) ^ 4) ^ s := pow_le_pow_left₀ (by positivity) (by norm_num) s
    _ = ((97 / 100 : ℝ) ^ s) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm 4 s]

/-- Upper Chernoff bound for `Pascal` when `5 * s ≤ U ≤ cs.sum`. -/
theorem geomPairTupleExpect_pascal_far_high {s U : ℕ} (hsU : 5 * s ≤ U) :
    geomPairTupleExpect s (fun cs => if U ≤ cs.sum then (1 : ℝ) else 0) ≤
      (93 / 100 : ℝ) ^ (U / 5) := by
  have ht0 : (0 : ℝ) < 11 / 10 := by norm_num
  have ht2 : (11 / 10 : ℝ) < 2 := by norm_num
  have hC0 : (0 : ℝ) < (11 / 10 : ℝ) ^ U := by positivity
  have hmkv : geomPairTupleExpect s (fun cs => if U ≤ cs.sum then (1 : ℝ) else 0) ≤
      (((11 / 10 : ℝ) ^ U)⁻¹) * ((11 / 10 : ℝ) ^ 2 / (2 - (11 / 10 : ℝ)) ^ 2) ^ s := by
    convert geomPairTupleExpect_markov_exp s (fun cs => U ≤ cs.sum)
      (11 / 10) ((11 / 10 : ℝ) ^ U) ht0 ht2 hC0 fun cs _ _ hp =>
      pow_le_pow_right₀ (by norm_num) hp
  refine le_trans hmkv ?_
  have heq_base : (11 / 10 : ℝ) ^ 2 / (2 - (11 / 10 : ℝ)) ^ 2 = (121 / 81 : ℝ) := by norm_num
  rw [heq_base, ← inv_pow, show (11 / 10 : ℝ)⁻¹ = (10 / 11 : ℝ) by norm_num]
  have hU5 : 5 * (U / 5) ≤ U := by omega
  calc
    (10 / 11 : ℝ) ^ U * (121 / 81 : ℝ) ^ s
      ≤ (10 / 11 : ℝ) ^ (5 * (U / 5)) * (121 / 81 : ℝ) ^ (U / 5) :=
        mul_le_mul (pow_anti_of_le_one (by norm_num) (by norm_num) hU5)
          (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    _ = ((10 / 11 : ℝ) ^ 5 * (121 / 81 : ℝ)) ^ (U / 5) := by
        rw [pow_mul, ← mul_pow]
    _ ≤ (93 / 100 : ℝ) ^ (U / 5) := pow_le_pow_left₀ (by positivity) (by norm_num) (U / 5)

/-- Lower Chernoff bound for `Pascal` when `cs.sum ≤ 7 * s / 2` (`2 * cs.sum ≤ 7 * s`). -/
theorem geomPairTupleExpect_pascal_below_seven_halves (s : ℕ) :
    geomPairTupleExpect s (fun cs => if 2 * cs.sum ≤ 7 * s then (1 : ℝ) else 0) ≤
      2 * (993 / 1000 : ℝ) ^ (s / 2) := by
  by_cases hs2 : 2 ≤ s
  · have hsub : geomPairTupleExpect s (fun cs => if 2 * cs.sum ≤ 7 * s then (1 : ℝ) else 0) ≤
        geomPairTupleExpect s (fun cs => if 4 * s + (s / 2) ≤ cs.sum ∨ cs.sum + (s / 2) ≤ 4 * s then (1 : ℝ) else 0) :=
      geomPairTupleExpect_mono_of_bd s 1 _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun cs _ _ => by
          by_cases h1 : 2 * cs.sum ≤ 7 * s
          · have h2 : 4 * s + s / 2 ≤ cs.sum ∨ cs.sum + s / 2 ≤ 4 * s := Or.inr (by omega)
            simp [h1, h2]
          · simp [h1]; split_ifs <;> norm_num)
        (fun _ _ _ => by split_ifs <;> norm_num)
    exact le_trans hsub (geomPairTupleExpect_pascal_chernoff_dev s (s / 2) (by omega))
  · simp only [Nat.div_eq_of_lt (by omega : s < 2), pow_zero, mul_one]
    exact le_trans (geomPairTupleExpect_le_const s 1 zero_le_one _ fun _ _ _ => by split_ifs <;> norm_num)
      (by norm_num)

/-- Single-step `Pascal` jump tail: `geomPairExpect (fun c => if J < c then 1 else 0) ≤ 4 * (4 / 5)^J`. -/
theorem geomPairExpect_jump_gt_le (J : ℕ) :
    geomPairExpect (fun c => if J < c then (1 : ℝ) else 0) ≤ (4 : ℝ) * (4 / 5 : ℝ) ^ J := by
  have ht0 : (0 : ℝ) < 5 / 4 := by norm_num
  have ht2 : (5 / 4 : ℝ) < 2 := by norm_num
  have h1 := geomPairTupleExpect_markov_exp 1 (fun cs => J < cs.sum)
    (5 / 4) ((5 / 4 : ℝ) ^ J) ht0 ht2 (by positivity) fun cs hl _ hp => by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h1' : geomPairExpect (fun c => if J < c then (1 : ℝ) else 0) ≤
      (((5 / 4 : ℝ) ^ J)⁻¹) * ((5 / 4 : ℝ) ^ 2 / (2 - (5 / 4 : ℝ)) ^ 2) ^ 1 := by
    convert h1 using 2
    simp [geomPairTupleExpect]
  refine le_trans h1' ?_
  have hrw : ((5 / 4 : ℝ) ^ J)⁻¹ * ((5 / 4 : ℝ) ^ 2 / (2 - (5 / 4 : ℝ)) ^ 2) ^ 1 =
      (25 / 9 : ℝ) * (4 / 5 : ℝ) ^ J := by
    rw [pow_one, ← inv_pow, show (5 / 4 : ℝ)⁻¹ = (4 / 5 : ℝ) by norm_num]; ring
  rw [hrw]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Union bound for max `Pascal` jump `> J` across `s` steps. -/
theorem geomPairTupleExpect_exists_jump_gt_le (s J : ℕ) :
    geomPairTupleExpect s (fun cs => if ∃ c ∈ cs, J < c then (1 : ℝ) else 0) ≤
      (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J) := by
  induction s with
  | zero => simp [geomPairTupleExpect]
  | succ s ih =>
    simp only [geomPairTupleExpect]
    have hpt : ∀ c : ℕ, 2 ≤ c →
        geomPairTupleExpect s (fun cs => if ∃ x ∈ (c :: cs), J < x then (1 : ℝ) else 0) ≤
          (if J < c then (1 : ℝ) else 0) + (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J) := by
      intro c _
      by_cases hc : J < c
      · simp only [hc, ↓reduceIte]
        have h1 : geomPairTupleExpect s (fun cs => if ∃ x ∈ (c :: cs), J < x then (1 : ℝ) else 0) ≤ 1 :=
          geomPairTupleExpect_le_const s 1 zero_le_one _ fun _ _ _ => by split_ifs <;> norm_num
        linarith [show (0 : ℝ) ≤ (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J) by positivity]
      · simp only [hc, ↓reduceIte, zero_add]
        have hcon : geomPairTupleExpect s (fun cs => if ∃ x ∈ (c :: cs), J < x then (1 : ℝ) else 0) =
            geomPairTupleExpect s (fun cs => if ∃ x ∈ cs, J < x then (1 : ℝ) else 0) := by
          refine geomPairTupleExpect_congr_len s _ _ fun cs _ _ => ?_
          simp [List.mem_cons, hc]
        rw [hcon]
        exact ih
    let B : ℝ := 1 + (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J)
    have hmono : geomPairExpect (fun c => geomPairTupleExpect s (fun cs => if ∃ x ∈ (c :: cs), J < x then (1 : ℝ) else 0)) ≤
        geomPairExpect (fun c => (if J < c then (1 : ℝ) else 0) + (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J)) :=
      geomPairExpect_mono_of_bd B
        (fun _ _ => geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
        hpt
        (fun _ _ => by dsimp [B]; split_ifs <;> linarith [show (0 : ℝ) ≤ (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J) by positivity])
    refine le_trans hmono ?_
    rw [geomPairExpect_add_of_bd B
      (fun _ _ => ⟨by split_ifs <;> norm_num, by dsimp [B]; split_ifs <;> linarith [show (0 : ℝ) ≤ (s : ℝ) * ((4 : ℝ) * (4 / 5 : ℝ) ^ J) by positivity]⟩)
      (fun _ _ => ⟨by positivity, by dsimp [B]; linarith⟩)]
    rw [geomPairExpect_const']
    have hj := geomPairExpect_jump_gt_le J
    push_cast
    linarith

/-! ## 2. Exact `Hold` / `Stop` Renewal Bridge (`taoQ_le_hold_step`, `taoQ_le_stopAt`, `firstThreeFrom`) -/

private theorem prod_mk_inj_right {α β : Type*} (a : α) :
    Function.Injective (Prod.mk a : β → α × β) :=
  fun _ _ h => (Prod.mk.inj h).2

private theorem tsum_ite_eq_single {α : Type*} (a : α) (c : ℝ) :
    (∑' x : α, if x = a then c else 0) = c := by
  rw [tsum_eq_single a (fun _ hx => if_neg hx), if_pos rfl]

private theorem geomPairTupleExpect_zero (m : ℕ) :
    geomPairTupleExpect m (fun _ => (0 : ℝ)) = 0 := by
  induction m with
  | zero => simp [geomPairTupleExpect]
  | succ m ih =>
    simp only [geomPairTupleExpect, ih]
    simpa [mul_zero] using geomPairExpect_const' (0 : ℝ)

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

private theorem tsum_comp_le_of_nonneg' {α β : Type*} {f : β → ℝ} {i : α → β}
    (hf0 : ∀ b, 0 ≤ f b) (hf : Summable f) (hi : Function.Injective i) :
    (∑' a, f (i a)) ≤ ∑' b, f b := by
  have h1 : (∑' a, f (i a)) = ∑' x : Set.range i, f x.1 :=
    (Equiv.ofInjective i hi).tsum_eq (fun x : Set.range i => f x.1)
  have h2 : (∑' x : Set.range i, f x.1) = ∑' b, (Set.range i).indicator f b :=
    tsum_subtype (Set.range i) f
  rw [h1, h2]
  exact (hf.indicator (Set.range i)).tsum_le_tsum
    (fun b => by dsimp [Set.indicator]; split_ifs; exact le_rfl; exact hf0 b) hf

private theorem isDiscretePMF_le_one {d : ℕ} {P : (Fin d → ℤ) → ℝ}
    (hP : IsDiscretePMF d P) (v : Fin d → ℤ) : P v ≤ 1 :=
  (hP.summable.le_tsum v fun _ _ => hP.nonneg _).trans_eq hP.tsum_eq_one

/-- Whether a `Hold` renewal vector `v = (j, L)` from `(r, l)` hits a white check point `(n - 2*(J - (r - j + 1)), l + L - 1)`. -/
def holdHitsWhite (n : ℕ) (ξ : ZMod (3 ^ n)) (J r l : ℕ) (v : Fin 2 → ℤ) : Prop :=
  isWhite n (n - 2 * (J - (r - (v 0).toNat + 1))) (l + (v 1).toNat - 1) ξ

/-- One-step `Hold` renewal multiplier weighting `holdHitsWhite` by `whiteRho`. -/
def holdWhiteFactor (n : ℕ) (ξ : ZMod (3 ^ n)) (J r l : ℕ) (v : Fin 2 → ℤ) : ℝ :=
  if (v 0).toNat ≤ r then
    (if holdHitsWhite n ξ J r l v then whiteRho else 1) *
      taoQ n ξ J (r - (v 0).toNat) (l + (v 1).toNat)
  else 1

private theorem holdWhiteFactor_bounds (n : ℕ) (ξ : ZMod (3 ^ n)) (J r l : ℕ) (v : Fin 2 → ℤ) :
    0 ≤ holdWhiteFactor n ξ J r l v ∧ holdWhiteFactor n ξ J r l v ≤ 1 := by
  unfold holdWhiteFactor
  split_ifs
  · exact ⟨mul_nonneg whiteRho_pos_lt_one.1.le (taoQ_bounds _ _ _ _ _).1,
      mul_le_one₀ whiteRho_pos_lt_one.2.le (taoQ_bounds _ _ _ _ _).1 (taoQ_bounds _ _ _ _ _).2⟩
  · exact ⟨mul_nonneg zero_le_one (taoQ_bounds _ _ _ _ _).1,
      (one_mul _).trans_le (taoQ_bounds _ _ _ _ _).2⟩
  · exact ⟨zero_le_one, le_rfl⟩

private theorem pascalPrimeW_le_mul_pascalW (b : ℕ) :
    (3 / 4 : ℝ) * pascalPrimeW b ≤ pascalW b := by
  rw [pascalW_eq_split b]
  split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / 4 by norm_num]

private theorem pascalPrimeConv_succ_sum (j : ℕ) (g : ℕ → ℝ) (hg0 : ∀ L, 0 ≤ g L) (hg1 : ∀ L, g L ≤ 1) :
    ∑' L : ℕ, pascalPrimeConv (j + 1) L * g L =
      ∑' b : ℕ, pascalPrimeW b * ∑' L' : ℕ, pascalPrimeConv j L' * g (b + L') := by
  let F : ℕ × ℕ → ℝ := fun q =>
    if q.2 ≤ q.1 then pascalPrimeW q.2 * pascalPrimeConv j (q.1 - q.2) * g q.1 else 0
  have hF_nn : ∀ q, 0 ≤ F q := fun q => by
    dsimp [F]; split_ifs
    · exact mul_nonneg (mul_nonneg (pascalPrimeW_nonneg _) (pascalPrimeConv_nonneg _ _)) (hg0 _)
    · exact le_rfl
  have hcol : ∀ b : ℕ, HasSum (fun L : ℕ => F (L, b))
      (pascalPrimeW b * ∑' L' : ℕ, pascalPrimeConv j L' * g (b + L')) := by
    intro b
    have hs' : Summable (fun L' : ℕ => pascalPrimeW b * (pascalPrimeConv j L' * g (b + L'))) :=
      Summable.of_nonneg_of_le
        (fun L' => mul_nonneg (pascalPrimeW_nonneg b) (mul_nonneg (pascalPrimeConv_nonneg j L') (hg0 _)))
        (fun L' =>
          calc pascalPrimeW b * (pascalPrimeConv j L' * g (b + L'))
              ≤ pascalPrimeW b * pascalPrimeConv j L' :=
                mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pascalPrimeConv_nonneg _ _) (hg1 _))
                  (pascalPrimeW_nonneg _))
        ((hasSum_pascalPrimeConv j).summable.mul_left _)
    have hshift : HasSum (fun L : ℕ => F (L, b)) (∑' L' : ℕ, pascalPrimeW b * (pascalPrimeConv j L' * g (b + L'))) := by
      rw [← hasSum_nat_add_iff' b]
      have hpref : ∑ i ∈ Finset.range b, F (i, b) = 0 := Finset.sum_eq_zero fun i hi => by
        have : ¬ b ≤ i := by have := Finset.mem_range.mp hi; omega
        dsimp [F]; rw [if_neg this]
      rw [hpref, sub_zero]
      have hfn : (fun L' : ℕ => F (L' + b, b)) = fun L' => pascalPrimeW b * (pascalPrimeConv j L' * g (b + L')) := by
        ext L'; dsimp [F]; rw [if_pos (by omega), Nat.add_sub_cancel, Nat.add_comm L' b, mul_assoc]
      rw [hfn]
      exact hs'.hasSum
    simpa [tsum_mul_left] using hshift
  have hrow : ∀ L : ℕ, Summable (fun b : ℕ => F (L, b)) := fun L =>
    summable_of_ne_finset_zero (s := Finset.range (L + 1)) fun b hb => by
      have : ¬ b ≤ L := fun hle => hb (Finset.mem_range.mpr (by omega))
      dsimp [F]; rw [if_neg this]
  have houter : Summable (fun b : ℕ => ∑' L : ℕ, F (L, b)) := by
    have heq : (fun b : ℕ => ∑' L : ℕ, F (L, b)) =
        fun b => pascalPrimeW b * ∑' L' : ℕ, pascalPrimeConv j L' * g (b + L') :=
      funext fun b => (hcol b).tsum_eq
    rw [heq]
    refine Summable.of_nonneg_of_le
      (fun b => mul_nonneg (pascalPrimeW_nonneg b) (tsum_nonneg fun L' =>
        mul_nonneg (pascalPrimeConv_nonneg _ _) (hg0 _)))
      (fun b => ?_) hasSum_pascalPrimeW.summable
    have hbd : ∑' L' : ℕ, pascalPrimeConv j L' * g (b + L') ≤ 1 := by
      have hss : Summable (fun L' : ℕ => pascalPrimeConv j L' * g (b + L')) :=
        Summable.of_nonneg_of_le (fun L' => mul_nonneg (pascalPrimeConv_nonneg _ _) (hg0 _))
          (fun L' => mul_le_of_le_one_right (pascalPrimeConv_nonneg _ _) (hg1 _))
          (hasSum_pascalPrimeConv j).summable
      exact (hss.tsum_le_tsum (fun L' => mul_le_of_le_one_right (pascalPrimeConv_nonneg _ _) (hg1 _))
        (hasSum_pascalPrimeConv j).summable).trans_eq (hasSum_pascalPrimeConv j).tsum_eq
    exact mul_le_of_le_one_right (pascalPrimeW_nonneg b) hbd
  have hsum_F : Summable F := by
    have hswap : Summable (fun p : ℕ × ℕ => F (p.2, p.1)) :=
      (summable_prod_of_nonneg fun p => hF_nn (p.2, p.1)).mpr
        ⟨fun b => (hcol b).summable, houter⟩
    exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hswap
  have h1 := hsum_F.tsum_prod' hrow
  have h2 := ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hsum_F).tsum_prod' (fun b => (hcol b).summable)
  have hswap_eq : (∑' p : ℕ × ℕ, F p) = ∑' p : ℕ × ℕ, F p.swap :=
    (Equiv.prodComm ℕ ℕ).tsum_eq F |>.symm
  have hrow_val : ∀ L : ℕ, (∑' b : ℕ, F (L, b)) = pascalPrimeConv (j + 1) L * g L := by
    intro L
    rw [tsum_eq_sum (s := Finset.range (L + 1)) fun b hb => by
      have : ¬ b ≤ L := fun hle => hb (Finset.mem_range.mpr (by omega))
      dsimp [F]; rw [if_neg this]]
    have heq_f : ∀ b ∈ Finset.range (L + 1), F (L, b) = (pascalPrimeW b * pascalPrimeConv j (L - b)) * g L := by
      intro b hb; dsimp [F]; rw [if_pos (by have := Finset.mem_range.mp hb; omega)]
    rw [Finset.sum_congr rfl heq_f, ← Finset.sum_mul]
    rfl
  calc
    ∑' L : ℕ, pascalPrimeConv (j + 1) L * g L
      = ∑' L : ℕ, ∑' b : ℕ, F (L, b) := tsum_congr fun L => (hrow_val L).symm
    _ = ∑' p : ℕ × ℕ, F p := h1.symm
    _ = ∑' p : ℕ × ℕ, F p.swap := hswap_eq
    _ = ∑' b : ℕ, ∑' L : ℕ, F (L, b) := h2
    _ = ∑' b : ℕ, pascalPrimeW b * ∑' L' : ℕ, pascalPrimeConv j L' * g (b + L') :=
        tsum_congr fun b => (hcol b).tsum_eq

private theorem vec2_inj_snd (a : ℤ) : Function.Injective (fun L : ℕ => ![a, (L : ℤ)]) := fun L₁ L₂ h => by
  have := congrArg (fun f : Fin 2 → ℤ => f 1) h
  simp at this
  exact_mod_cast this

private theorem vec2_inj_snd3 (a : ℤ) : Function.Injective (fun L : ℕ => ![a, (L : ℤ) + 3]) := fun L₁ L₂ h => by
  have := congrArg (fun f : Fin 2 → ℤ => f 1) h
  simp at this
  omega

private def holdSupportEquiv : (ℕ × ℕ) ≃ {v : Fin 2 → ℤ // 1 ≤ v 0 ∧ 3 ≤ v 1} where
  toFun p := ⟨![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)], by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega⟩
  invFun v := ((v.1 0 - 1).toNat, (v.1 1 - 3).toNat)
  left_inv p := by
    ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega
  right_inv v := Subtype.ext (by
    ext i
    fin_cases i
    · have := v.2.1; simp; omega
    · have := v.2.2; simp; omega)

private theorem tsum_hold_fib_eq (f : (Fin 2 → ℤ) → ℝ)
    (hf0 : ∀ v, ¬ (1 ≤ v 0 ∧ 3 ≤ v 1) → f v = 0) :
    ∑' v : Fin 2 → ℤ, f v = ∑' p : ℕ × ℕ, f ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] := by
  have hs1 : ∑' v : Fin 2 → ℤ, f v =
      ∑' x : {v : Fin 2 → ℤ // 1 ≤ v 0 ∧ 3 ≤ v 1}, f x.1 :=
    (tsum_congr fun v => by
      dsimp [Set.indicator]; split_ifs with hv; exact rfl; exact hf0 v hv).trans
      (tsum_subtype {v : Fin 2 → ℤ | 1 ≤ v 0 ∧ 3 ≤ v 1} f).symm
  rw [hs1, ← holdSupportEquiv.tsum_eq]
  rfl

private theorem summable_hold_fib {f : (Fin 2 → ℤ) → ℝ} (hf : Summable f) :
    Summable (fun p : ℕ × ℕ => f ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)]) :=
  hf.comp_injective fun p₁ p₂ h => by
    have h0 := congrArg (fun g : Fin 2 → ℤ => g 0) h
    have h1 := congrArg (fun g : Fin 2 → ℤ => g 1) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext <;> omega

private theorem holdPMF_fib_eq (j L : ℕ) :
    holdPMF ![((j + 1 : ℕ) : ℤ), ((L + 3 : ℕ) : ℤ)] =
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j * pascalPrimeConv j L := by
  dsimp only [holdPMF]
  rw [if_pos (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; constructor <;> omega)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : (((j + 1 : ℕ) : ℤ) - 1).toNat = j := by omega
  have h2 : (((L + 3 : ℕ) : ℤ) - 3).toNat = L := by omega
  rw [h1, h2]

private theorem hasSum_holdPMF_white_split (f : (Fin 2 → ℤ) → ℝ)
    (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ v, f v ≤ 1) :
    Summable (fun v : Fin 2 → ℤ => holdPMF v * f v) :=
  Summable.of_nonneg_of_le (fun v => mul_nonneg (holdPMF_nonneg v) (hf0 v))
    (fun v => mul_le_of_le_one_right (holdPMF_nonneg v) (hf1 v))
    holdPMF_isDiscretePMF.summable

private theorem holdPMF_white_tsum_le_one (f : (Fin 2 → ℤ) → ℝ)
    (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ v, f v ≤ 1) :
    ∑' v : Fin 2 → ℤ, holdPMF v * f v ≤ 1 :=
  (hasSum_holdPMF_white_split f hf0 hf1).tsum_le_tsum
    (fun v => mul_le_of_le_one_right (holdPMF_nonneg v) (hf1 v))
    holdPMF_isDiscretePMF.summable |>.trans_eq holdPMF_isDiscretePMF.tsum_eq_one

private theorem holdPMF_first_step_tail (Φ : ℕ → ℕ → ℝ) (hΦ0 : ∀ j L, 0 ≤ Φ j L) (hΦ1 : ∀ j L, Φ j L ≤ 1) :
    (∑' j : ℕ, ∑' L : ℕ, holdPMF ![((j + 1 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)] *
        Φ (j + 2) (L + 3)) =
      ∑' b : ℕ, (3 / 4 : ℝ) * pascalPrimeW b *
        ∑' u : Fin 2 → ℤ, holdPMF u * Φ ((u 0).toNat + 1) ((u 1).toNat + b) := by
  have htail_j : ∀ j : ℕ,
      (∑' L : ℕ, holdPMF ![((j + 1 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)] * Φ (j + 2) (L + 3)) =
      ∑' b : ℕ, (3 / 4 : ℝ) * pascalPrimeW b *
        (∑' L' : ℕ, holdPMF ![((j : ℤ) + 1), ((L' : ℤ) + 3)] *
          Φ (((j : ℕ) + 1) + 1) (L' + 3 + b)) := by
    intro j
    have hfn_eq : (fun L : ℕ => holdPMF ![((j + 1 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)] *
          Φ (j + 2) (L + 3)) =
        fun L => ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j + 1)) *
          (pascalPrimeConv (j + 1) L * Φ (j + 2) (L + 3)) := by
      ext L
      have hp := holdPMF_fib_eq (j + 1) L
      rw [show ((j + 1 : ℕ) : ℤ) + 1 = ((j + 1 + 1 : ℕ) : ℤ) by push_cast; rfl,
        show ((L : ℤ) + 3) = ((L + 3 : ℕ) : ℤ) by push_cast; rfl, hp]; ring
    rw [hfn_eq, tsum_mul_left]
    have hconv := pascalPrimeConv_succ_sum j (fun L => Φ (j + 2) (L + 3)) (fun _ => hΦ0 _ _) (fun _ => hΦ1 _ _)
    rw [hconv]
    have hpow : (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j + 1) =
        (3 / 4 : ℝ) * ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j) := by rw [pow_succ']; ring
    rw [hpow, mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun b => ?_
    have hs1 : ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j) *
          (∑' L' : ℕ, pascalPrimeConv j L' * Φ (j + 2) (b + L' + 3)) =
        ∑' L' : ℕ, holdPMF ![((j : ℤ) + 1), ((L' : ℤ) + 3)] * Φ ((j + 1) + 1) (L' + 3 + b) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun L' => ?_
      have hp := holdPMF_fib_eq j L'
      rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl,
        show ((L' : ℤ) + 3) = ((L' + 3 : ℕ) : ℤ) by push_cast; rfl, hp,
        show b + L' + 3 = L' + 3 + b by omega, show j + 2 = (j + 1) + 1 by omega]
      ring
    calc (3 / 4 : ℝ) * ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j *
            (pascalPrimeW b * ∑' L' : ℕ, pascalPrimeConv j L' * Φ (j + 2) (b + L' + 3)))
        = (3 / 4 : ℝ) * pascalPrimeW b *
            (((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j) * ∑' L' : ℕ, pascalPrimeConv j L' * Φ (j + 2) (b + L' + 3)) := by ring
      _ = (3 / 4 : ℝ) * pascalPrimeW b *
            ∑' L' : ℕ, holdPMF ![((j : ℤ) + 1), ((L' : ℤ) + 3)] * Φ ((j + 1) + 1) (L' + 3 + b) := by rw [hs1]
  let G : ℕ × ℕ → ℝ := fun p =>
    (3 / 4 : ℝ) * pascalPrimeW p.2 *
      (∑' L' : ℕ, holdPMF ![((p.1 : ℤ) + 1), ((L' : ℤ) + 3)] * Φ ((p.1 + 1) + 1) (L' + 3 + p.2))
  have hG_nn : ∀ p, 0 ≤ G p := fun p =>
    mul_nonneg (mul_nonneg (by norm_num) (pascalPrimeW_nonneg p.2))
      (tsum_nonneg fun L' => mul_nonneg (holdPMF_nonneg _) (hΦ0 _ _))
  have hG_bound : ∀ j b : ℕ, G (j, b) ≤ (3 / 4 : ℝ) * ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j) * pascalPrimeW b := by
    intro j b; dsimp [G]
    have hbd : ∑' L' : ℕ, holdPMF ![((j : ℤ) + 1), ((L' : ℤ) + 3)] * Φ ((j + 1) + 1) (L' + 3 + b) ≤
        (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j := by
      have heq : (fun L' : ℕ => holdPMF ![((j : ℤ) + 1), ((L' : ℤ) + 3)] * Φ ((j + 1) + 1) (L' + 3 + b)) =
          fun L' => ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j) * (pascalPrimeConv j L' * Φ ((j + 1) + 1) (L' + 3 + b)) := by
        ext L'; rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl,
          show ((L' : ℤ) + 3) = ((L' + 3 : ℕ) : ℤ) by push_cast; rfl, holdPMF_fib_eq]; ring
      rw [heq, tsum_mul_left]
      have hsL : Summable (fun L' : ℕ => pascalPrimeConv j L' * Φ ((j + 1) + 1) (L' + 3 + b)) :=
        Summable.of_nonneg_of_le (fun L' => mul_nonneg (pascalPrimeConv_nonneg _ _) (hΦ0 _ _))
          (fun L' => mul_le_of_le_one_right (pascalPrimeConv_nonneg _ _) (hΦ1 _ _)) (hasSum_pascalPrimeConv j).summable
      exact mul_le_of_le_one_right (by positivity)
        ((hsL.tsum_le_tsum (fun L' => mul_le_of_le_one_right (pascalPrimeConv_nonneg _ _) (hΦ1 _ _))
          (hasSum_pascalPrimeConv j).summable).trans_eq (hasSum_pascalPrimeConv j).tsum_eq)
    calc (3 / 4 : ℝ) * pascalPrimeW b *
          ∑' L' : ℕ, holdPMF ![((j : ℤ) + 1), ((L' : ℤ) + 3)] * Φ ((j + 1) + 1) (L' + 3 + b)
        ≤ (3 / 4 : ℝ) * pascalPrimeW b * ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left hbd (mul_nonneg (by norm_num) (pascalPrimeW_nonneg b))
      _ = (3 / 4 : ℝ) * ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j) * pascalPrimeW b := by ring
  have hG_row : ∀ j : ℕ, Summable (fun b : ℕ => G (j, b)) := fun j =>
    Summable.of_nonneg_of_le (fun b => hG_nn (j, b)) (fun b => hG_bound j b)
      (hasSum_pascalPrimeW.summable.mul_left _)
  have hG_outer : Summable (fun j : ℕ => ∑' b : ℕ, G (j, b)) := by
    have hdom : Summable (fun j : ℕ => ((3 / 4 : ℝ) * (1 / 4 : ℝ)) * (3 / 4 : ℝ) ^ j) :=
      (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1)).summable.mul_left ((3 / 4 : ℝ) * (1 / 4 : ℝ))
    have hle : ∀ j : ℕ, (∑' b : ℕ, G (j, b)) ≤ ((3 / 4 : ℝ) * (1 / 4 : ℝ)) * (3 / 4 : ℝ) ^ j := fun j =>
      calc ∑' b : ℕ, G (j, b)
          ≤ ∑' b : ℕ, (3 / 4 : ℝ) * ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j) * pascalPrimeW b :=
            (hG_row j).tsum_le_tsum (hG_bound j) (hasSum_pascalPrimeW.summable.mul_left _)
        _ = ((3 / 4 : ℝ) * (1 / 4 : ℝ)) * (3 / 4 : ℝ) ^ j := by
            rw [tsum_mul_left, hasSum_pascalPrimeW.tsum_eq, mul_one]; ring
    exact Summable.of_nonneg_of_le (fun j => tsum_nonneg fun b => hG_nn (j, b)) hle hdom
  have hG_prod : Summable G := (summable_prod_of_nonneg hG_nn).mpr ⟨hG_row, hG_outer⟩
  have hG_col : ∀ b : ℕ, Summable (fun j : ℕ => G (j, b)) :=
    fun b => ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hG_prod).comp_injective (i := Prod.mk b) (prod_mk_inj_right b)
  have hswap_G : (∑' j : ℕ, ∑' b : ℕ, G (j, b)) = ∑' b : ℕ, ∑' j : ℕ, G (j, b) := by
    rw [← hG_prod.tsum_prod' hG_row, ← (Equiv.prodComm ℕ ℕ).tsum_eq G]
    exact ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hG_prod).tsum_prod' hG_col
  have hrecomb : ∀ b : ℕ, (∑' j : ℕ, G (j, b)) =
      (3 / 4 : ℝ) * pascalPrimeW b * ∑' u : Fin 2 → ℤ, holdPMF u * Φ ((u 0).toNat + 1) ((u 1).toNat + b) := by
    intro b
    have hpull : (fun j : ℕ => G (j, b)) = fun j : ℕ => ((3 / 4 : ℝ) * pascalPrimeW b) *
        ∑' L' : ℕ, holdPMF ![((j : ℤ) + 1), ((L' : ℤ) + 3)] * Φ ((j + 1) + 1) (L' + 3 + b) := funext fun j => rfl
    rw [hpull, tsum_mul_left]
    congr 1
    let g_u : (Fin 2 → ℤ) → ℝ := fun u => Φ ((u 0).toNat + 1) ((u 1).toNat + b)
    have hts := tsum_hold_fib_eq (fun u => holdPMF u * g_u u) fun v hv => by
      have h0 : holdPMF v = 0 := by unfold holdPMF; rw [if_neg hv]
      rw [h0, zero_mul]
    have hps := summable_hold_fib (hasSum_holdPMF_white_split g_u (fun _ => hΦ0 _ _) (fun _ => hΦ1 _ _))
    rw [hts, hps.tsum_prod' fun j => hps.comp_injective (i := Prod.mk j) (fun _ _ h => (Prod.mk.inj h).2)]
    refine tsum_congr fun j => tsum_congr fun L' => ?_
    dsimp [g_u]
    congr 1
  calc (∑' j : ℕ, ∑' L : ℕ, holdPMF ![((j + 1 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)] * Φ (j + 2) (L + 3))
      = ∑' j : ℕ, ∑' b : ℕ, G (j, b) := tsum_congr htail_j
    _ = ∑' b : ℕ, ∑' j : ℕ, G (j, b) := hswap_G
    _ = ∑' b : ℕ, (3 / 4 : ℝ) * pascalPrimeW b *
          ∑' u : Fin 2 → ℤ, holdPMF u * Φ ((u 0).toNat + 1) ((u 1).toNat + b) := tsum_congr hrecomb

/-- Clean shift-form 1-step `Hold` renewal decomposition: for any `[0, 1]`-bounded `Φ : ℕ → ℕ → ℝ`,
    `E_{Hold}[Φ(j, L)] = (1/4) Φ(1, 3) + ∑_{b} (3/4) P'(b) E_{Hold}[Φ(u.1 + 1, u.2 + b)]`. -/
private theorem holdPMF_first_step_decomp (Φ : ℕ → ℕ → ℝ) (hΦ0 : ∀ j L, 0 ≤ Φ j L) (hΦ1 : ∀ j L, Φ j L ≤ 1) :
    (∑' v : Fin 2 → ℤ, holdPMF v * Φ (v 0).toNat (v 1).toNat) =
      (1 / 4 : ℝ) * Φ 1 3 +
        ∑' b : ℕ, (3 / 4 : ℝ) * pascalPrimeW b *
          ∑' u : Fin 2 → ℤ, holdPMF u * Φ ((u 0).toNat + 1) ((u 1).toNat + b) := by
  let wf : (Fin 2 → ℤ) → ℝ := fun v => Φ (v 0).toNat (v 1).toNat
  have hwf0 : ∀ v, 0 ≤ wf v := fun v => hΦ0 _ _
  have hwf1 : ∀ v, wf v ≤ 1 := fun v => hΦ1 _ _
  have hhold_tsum : ∑' v : Fin 2 → ℤ, holdPMF v * wf v =
      ∑' p : ℕ × ℕ, holdPMF ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] *
        wf ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] :=
    tsum_hold_fib_eq _ fun v hv => by
      have h0 : holdPMF v = 0 := by unfold holdPMF; rw [if_neg hv]
      simp [h0]
  have hprod_sum := summable_hold_fib (hasSum_holdPMF_white_split wf hwf0 hwf1)
  have hrow_sum : ∀ j : ℕ, Summable (fun L : ℕ => holdPMF ![((j : ℤ) + 1), ((L : ℤ) + 3)] *
      wf ![((j : ℤ) + 1), ((L : ℤ) + 3)]) :=
    fun j => hprod_sum.comp_injective (i := Prod.mk j) (fun _ _ h => (Prod.mk.inj h).2)
  have houter_sum : Summable (fun j : ℕ => ∑' L : ℕ, holdPMF ![((j : ℤ) + 1), ((L : ℤ) + 3)] *
      wf ![((j : ℤ) + 1), ((L : ℤ) + 3)]) := by
    have hdom : Summable (fun j : ℕ => (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j) :=
      (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1)).summable.mul_left (1 / 4 : ℝ)
    have hle : ∀ j : ℕ, (∑' L : ℕ, holdPMF ![((j : ℤ) + 1), ((L : ℤ) + 3)] *
        wf ![((j : ℤ) + 1), ((L : ℤ) + 3)]) ≤ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j := by
      intro j
      have heq : (fun L : ℕ => holdPMF ![((j : ℤ) + 1), ((L : ℤ) + 3)] * wf ![((j : ℤ) + 1), ((L : ℤ) + 3)]) =
          fun L => ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j) * (pascalPrimeConv j L * wf ![((j : ℤ) + 1), ((L : ℤ) + 3)]) := by
        ext L; rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl,
          show ((L : ℤ) + 3) = ((L + 3 : ℕ) : ℤ) by push_cast; rfl, holdPMF_fib_eq]; ring
      rw [heq, tsum_mul_left]
      have hsL : Summable (fun L : ℕ => pascalPrimeConv j L * wf ![((j : ℤ) + 1), ((L : ℤ) + 3)]) :=
        Summable.of_nonneg_of_le (fun L => mul_nonneg (pascalPrimeConv_nonneg _ _) (hwf0 _))
          (fun L => mul_le_of_le_one_right (pascalPrimeConv_nonneg _ _) (hwf1 _)) (hasSum_pascalPrimeConv j).summable
      exact mul_le_of_le_one_right (by positivity)
        ((hsL.tsum_le_tsum (fun L => mul_le_of_le_one_right (pascalPrimeConv_nonneg _ _) (hwf1 _))
          (hasSum_pascalPrimeConv j).summable).trans_eq (hasSum_pascalPrimeConv j).tsum_eq)
    exact Summable.of_nonneg_of_le (fun j => tsum_nonneg fun L => mul_nonneg (holdPMF_nonneg _) (hwf0 _)) hle hdom
  rw [hhold_tsum, hprod_sum.tsum_prod' hrow_sum, houter_sum.tsum_eq_zero_add]
  have h0_eq : (∑' L : ℕ, holdPMF ![((0 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)] *
      wf ![((0 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)]) = (1 / 4 : ℝ) * Φ 1 3 := by
    have hfn0 : ∀ L : ℕ, L ≠ 0 → holdPMF ![((0 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)] *
        wf ![((0 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)] = 0 := by
      intro L hL0
      have hconv0 : pascalPrimeConv 0 L = 0 := by
        simp [pascalPrimeConv, hL0]
      have h0 : holdPMF ![((0 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)] = 0 := by
        have hp := holdPMF_fib_eq 0 L
        rw [hconv0, mul_zero] at hp
        simpa using hp
      rw [h0, zero_mul]
    rw [tsum_eq_single 0 hfn0]
    simp only [Nat.cast_zero]
    have hconv00 : pascalPrimeConv 0 0 = 1 := rfl
    have hpmf0 : holdPMF ![((0 : ℤ) + 1), ((0 : ℤ) + 3)] = 1 / 4 := by
      have hp := holdPMF_fib_eq 0 0
      rw [hconv00, mul_one, pow_zero, mul_one] at hp
      simpa using hp
    have hwf00 : wf ![((0 : ℤ) + 1), ((0 : ℤ) + 3)] = Φ 1 3 := by
      dsimp [wf]
    rw [hpmf0, hwf00]
  have hwf_shift : ∀ j L : ℕ,
      wf ![((j + 1 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)] = Φ (j + 2) (L + 3) := by
    intro j L; dsimp [wf]; congr 1 <;> omega
  have hsum_tail : (∑' j : ℕ, ∑' L : ℕ, holdPMF ![((j + 1 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)] *
        wf ![((j + 1 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)]) =
      ∑' b : ℕ, (3 / 4 : ℝ) * pascalPrimeW b *
        ∑' u : Fin 2 → ℤ, holdPMF u * Φ ((u 0).toNat + 1) ((u 1).toNat + b) := by
    calc (∑' j : ℕ, ∑' L : ℕ, holdPMF ![((j + 1 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)] *
            wf ![((j + 1 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)])
        = ∑' j : ℕ, ∑' L : ℕ, holdPMF ![((j + 1 : ℕ) : ℤ) + 1, ((L : ℤ) + 3)] *
            Φ (j + 2) (L + 3) :=
          tsum_congr fun j => tsum_congr fun L => congrArg _ (hwf_shift j L)
      _ = ∑' b : ℕ, (3 / 4 : ℝ) * pascalPrimeW b *
            ∑' u : Fin 2 → ℤ, holdPMF u * Φ ((u 0).toNat + 1) ((u 1).toNat + b) :=
          holdPMF_first_step_tail Φ hΦ0 hΦ1
  rw [h0_eq, hsum_tail]

/-- **1-Step `Hold` Renewal Upper Bound for `taoQ`:**
    Every `r` step of `taoQ` (`r ≤ J`) is bounded by one `Hold` renewal weighting `holdHitsWhite` by `whiteRho`. -/
theorem taoQ_le_hold_step (n : ℕ) (ξ : ZMod (3 ^ n)) (J : ℕ) :
    ∀ r l : ℕ, r ≤ J →
      taoQ n ξ J r l ≤ ∑' v : Fin 2 → ℤ, holdPMF v * holdWhiteFactor n ξ J r l v := by
  intro r
  induction r with
  | zero =>
    intro l _
    have hq0 : taoQ n ξ J 0 l = 1 := rfl
    rw [hq0]
    have hcon : (fun v : Fin 2 → ℤ => holdPMF v * holdWhiteFactor n ξ J 0 l v) = holdPMF := by
      ext v
      by_cases hv : 1 ≤ v 0 ∧ 3 ≤ v 1
      · have hnot0 : ¬ (v 0).toNat ≤ 0 := by omega
        simp [holdWhiteFactor, hnot0]
      · have h0 : holdPMF v = 0 := by unfold holdPMF; rw [if_neg hv]
        simp [h0]
    rw [hcon, holdPMF_isDiscretePMF.tsum_eq_one]
  | @succ r ih =>
    intro l hr
    have hr1 : r ≤ J := by omega
    let Φ : ℕ → ℕ → ℝ := fun j L =>
      if j ≤ r + 1 then
        (if isWhite n (n - 2 * (J - (r + 1 - j + 1))) (l + L - 1) ξ then whiteRho else 1) *
          taoQ n ξ J (r + 1 - j) (l + L)
      else 1
    have hΦ0 : ∀ j L, 0 ≤ Φ j L := fun j L => by
      dsimp [Φ]; split_ifs
      · exact mul_nonneg whiteRho_pos_lt_one.1.le (taoQ_bounds _ _ _ _ _).1
      · exact mul_nonneg zero_le_one (taoQ_bounds _ _ _ _ _).1
      · exact zero_le_one
    have hΦ1 : ∀ j L, Φ j L ≤ 1 := fun j L => by
      dsimp [Φ]; split_ifs
      · exact mul_le_one₀ whiteRho_pos_lt_one.2.le (taoQ_bounds _ _ _ _ _).1 (taoQ_bounds _ _ _ _ _).2
      · exact (one_mul _).trans_le (taoQ_bounds _ _ _ _ _).2
      · exact le_rfl
    have hdecomp := holdPMF_first_step_decomp Φ hΦ0 hΦ1
    have hwf_eq : ∀ v : Fin 2 → ℤ, holdPMF v * holdWhiteFactor n ξ J (r + 1) l v =
        holdPMF v * Φ (v 0).toNat (v 1).toNat := fun _ => rfl
    rw [tsum_congr hwf_eq, hdecomp]
    have h0_val : Φ 1 3 = (if isWhite n (n - 2 * (J - (r + 1))) (l + 2) ξ then whiteRho else 1) *
        taoQ n ξ J r (l + 3) := by
      simp only [Φ, show 1 ≤ r + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, show l + 3 - 1 = l + 2 by omega]
    have hshift_val : ∀ b : ℕ, ∀ u : Fin 2 → ℤ, 1 ≤ u 0 → 3 ≤ u 1 →
        Φ ((u 0).toNat + 1) ((u 1).toNat + b) = holdWhiteFactor n ξ J r (l + b) u := by
      intro b u hu0 hu1
      dsimp [Φ, holdWhiteFactor, holdHitsWhite]
      by_cases hur : (u 0).toNat ≤ r
      · have hle : (u 0).toNat + 1 ≤ r + 1 := by omega
        rw [if_pos hle, if_pos hur]
        congr 1
        · refine if_congr ?_ rfl rfl
          rw [show r + 1 - ((u 0).toNat + 1) = r - (u 0).toNat by omega,
            show l + ((u 1).toNat + b) - 1 = l + b + (u 1).toNat - 1 by omega]
        · rw [show r + 1 - ((u 0).toNat + 1) = r - (u 0).toNat by omega,
            show l + ((u 1).toNat + b) = l + b + (u 1).toNat by omega]
      · rw [if_neg (by omega), if_neg hur]
    have htail_eq : ∀ b : ℕ,
        (∑' u : Fin 2 → ℤ, holdPMF u * Φ ((u 0).toNat + 1) ((u 1).toNat + b)) =
          ∑' u : Fin 2 → ℤ, holdPMF u * holdWhiteFactor n ξ J r (l + b) u := by
      intro b
      refine tsum_congr fun u => ?_
      by_cases hu : 1 ≤ u 0 ∧ 3 ≤ u 1
      · rw [hshift_val b u hu.1 hu.2]
      · have h0 : holdPMF u = 0 := by unfold holdPMF; rw [if_neg hu]
        rw [h0, zero_mul, zero_mul]
    rw [h0_val]
    simp_rw [htail_eq]
    conv_lhs => unfold taoQ
    rw [geomPairExpect_eq_pascal_tsum]
    have hstep_b : ∀ b : ℕ,
        pascalW b * (geomPairFactor n (n - 2 * (J - (r + 1))) l b ξ * taoQ n ξ J r (l + b)) ≤
          (if b = 3 then (1 / 4 : ℝ) * ((if isWhite n (n - 2 * (J - (r + 1))) (l + 2) ξ then whiteRho else 1) *
              taoQ n ξ J r (l + 3)) else 0) +
            (3 / 4 : ℝ) * pascalPrimeW b *
              ∑' u : Fin 2 → ℤ, holdPMF u * holdWhiteFactor n ξ J r (l + b) u := by
      intro b
      by_cases hb3 : b = 3
      · subst hb3
        rw [pascalW_three, if_pos rfl, pascalPrimeW_three, mul_zero, zero_mul, add_zero]
        have hf : geomPairFactor n (n - 2 * (J - (r + 1))) l 3 ξ ≤
            if isWhite n (n - 2 * (J - (r + 1))) (l + 2) ξ then whiteRho else 1 := by
          split_ifs with hw
          · exact geomPairFactor_white_three_le hw.2.1 hw.1 ξ hw.2.2
          · exact geomPairFactor_le_one _ _ _ _ _
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (taoQ_bounds _ _ _ _ _).1) (by norm_num)
      · rw [pascalW_eq_split b, if_neg hb3, if_neg hb3, add_zero, zero_add]
        have hq := ih (l + b) hr1
        calc
          (3 / 4 : ℝ) * pascalPrimeW b * (geomPairFactor n (n - 2 * (J - (r + 1))) l b ξ * taoQ n ξ J r (l + b))
            ≤ (3 / 4 : ℝ) * pascalPrimeW b * (1 * taoQ n ξ J r (l + b)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (geomPairFactor_le_one _ _ _ _ _)
                (taoQ_bounds _ _ _ _ _).1) (mul_nonneg (by norm_num) (pascalPrimeW_nonneg b))
          _ ≤ (3 / 4 : ℝ) * pascalPrimeW b * ∑' u : Fin 2 → ℤ, holdPMF u * holdWhiteFactor n ξ J r (l + b) u := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num) (pascalPrimeW_nonneg b))
    have hsum_lhs : Summable (fun b : ℕ =>
        pascalW b * (geomPairFactor n (n - 2 * (J - (r + 1))) l b ξ * taoQ n ξ J r (l + b))) :=
      Summable.of_nonneg_of_le
        (fun b => mul_nonneg (pascalW_nonneg b) (mul_nonneg (geomPairFactor_nonneg _ _ _ _ _) (taoQ_bounds _ _ _ _ _).1))
        (fun b => mul_le_of_le_one_right (pascalW_nonneg b)
          (mul_le_one₀ (geomPairFactor_le_one _ _ _ _ _) (taoQ_bounds _ _ _ _ _).1 (taoQ_bounds _ _ _ _ _).2))
        hasSum_pascalW.summable
    have hsum_r1 : Summable (fun b : ℕ =>
        if b = 3 then (1 / 4 : ℝ) * ((if isWhite n (n - 2 * (J - (r + 1))) (l + 2) ξ then whiteRho else 1) *
          taoQ n ξ J r (l + 3)) else 0) :=
      summable_of_ne_finset_zero (s := {3}) fun b hb => if_neg (by simpa using hb)
    have hsum_r2 : Summable (fun b : ℕ =>
        (3 / 4 : ℝ) * pascalPrimeW b * ∑' u : Fin 2 → ℤ, holdPMF u * holdWhiteFactor n ξ J r (l + b) u) :=
      Summable.of_nonneg_of_le
        (fun b => mul_nonneg (mul_nonneg (by norm_num) (pascalPrimeW_nonneg b))
          (tsum_nonneg fun u => mul_nonneg (holdPMF_nonneg u) (holdWhiteFactor_bounds _ _ _ _ _ u).1))
        (fun b => mul_le_of_le_one_right (mul_nonneg (by norm_num) (pascalPrimeW_nonneg b))
          (holdPMF_white_tsum_le_one _ (fun u => (holdWhiteFactor_bounds _ _ _ _ _ u).1)
            (fun u => (holdWhiteFactor_bounds _ _ _ _ _ u).2)))
        (hasSum_pascalPrimeW.summable.mul_left (3 / 4 : ℝ))
    have hts := hsum_lhs.tsum_le_tsum hstep_b (hsum_r1.add hsum_r2)
    rw [hsum_r1.tsum_add hsum_r2, tsum_ite_eq] at hts
    exact hts

private def convSwapEquivMono : (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) where
  toFun p := (p.1 + p.2, p.1)
  invFun q := (q.2, q.1 - q.2)
  left_inv p := by ext i <;> simp
  right_inv q := by ext i <;> simp

private theorem tsum_conv_swap3_mono (a b w : (Fin 2 → ℤ) → ℝ) :
    (∑' q : (Fin 2 → ℤ) × (Fin 2 → ℤ), w q.1 * (a q.2 * b (q.1 - q.2))) =
      ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), a p.1 * b p.2 * w (p.1 + p.2) := by
  rw [← convSwapEquivMono.tsum_eq]
  exact tsum_congr fun p => by simp [convSwapEquivMono, add_sub_cancel_left]; ring

private theorem stopPre_support_nonneg {m R : ℕ} {v : Fin 2 → ℤ} (h : stopPre m R v ≠ 0) :
    0 ≤ v 0 ∧ 0 ≤ v 1 := by
  induction m generalizing v with
  | zero =>
    unfold stopPre at h; split_ifs at h with hr
    · rw [hr.2]; simp
    · contradiction
  | @succ m ih =>
    unfold stopPre at h; split_ifs at h with hvR
    · by_contra hnot
      have hz_fn : (fun u : Fin 2 → ℤ => if 1 ≤ u 0 then stopPre m R (v - u) * holdPMF u else 0) =
          fun _ => 0 := by
        ext u; split_ifs with hu1
        · by_cases hs : stopPre m R (v - u) = 0
          · simp [hs]
          · by_cases hh : holdPMF u = 0
            · simp [hh]
            · obtain ⟨hv0, hv1⟩ := ih hs
              obtain ⟨hu0', hu1', _⟩ := holdPMF_support hh
              exfalso; apply hnot; refine ⟨?_, ?_⟩
              · have : v 0 = (v - u) 0 + u 0 := by simp
                omega
              · have : v 1 = (v - u) 1 + u 1 := by simp
                omega
        · rfl
      exact h (by rw [hz_fn, tsum_zero])
    · contradiction

private theorem stopPre_succ_add_exit (m R : ℕ) (v : Fin 2 → ℤ) :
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
  have hflip : (∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) =
      ∑' u : Fin 2 → ℤ, stopPre m R (v - u) * holdPMF u := by
    let inv : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
      { toFun := fun w => v - w, invFun := fun u => v - u, left_inv := fun w => by simp, right_inv := fun u => by simp }
    exact (tsum_congr fun w => by simp [inv, sub_sub_cancel]).symm.trans (inv.tsum_eq fun u => stopPre m R (v - u) * holdPMF u)
  rw [stopPre]
  by_cases hvR : v 0 < (R : ℤ)
  · rw [if_pos hvR, if_neg (by omega : ¬ (R : ℤ) ≤ v 0), add_zero, ← honly1, ← hflip]
  · rw [if_neg hvR, if_pos (by omega : (R : ℤ) ≤ v 0), zero_add]

/-- **Multi-Step `Stop` Renewal Upper Bound for `taoQ`:**
    Wait until `stopAt R` crosses vertical height `R` (`v 0 ≥ R`); `taoQ` is bounded by the `stopAt R` expectation! -/
theorem taoQ_le_stopAt (n : ℕ) (ξ : ZMod (3 ^ n)) (J : ℕ) (R : ℕ) :
    ∀ r l : ℕ, r ≤ J →
      taoQ n ξ J r l ≤ ∑' v : Fin 2 → ℤ, stopAt R v *
        (if (v 0).toNat ≤ r then taoQ n ξ J (r - (v 0).toNat) (l + (v 1).toNat) else 1) := by
  intro r l hr
  by_cases hR0 : R = 0
  · subst hR0
    have hs : (fun v : Fin 2 → ℤ => stopAt 0 v *
        (if (v 0).toNat ≤ r then taoQ n ξ J (r - (v 0).toNat) (l + (v 1).toNat) else 1)) =
        fun v => if v = 0 then taoQ n ξ J r l else 0 := by
      ext v; by_cases hv : v = 0
      · subst hv; simp [stopAt]
      · simp [stopAt, hv]
    rw [hs, tsum_ite_eq]
  · have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
    let Φ : (Fin 2 → ℤ) → ℝ := fun v =>
      if (v 0).toNat ≤ r then taoQ n ξ J (r - (v 0).toNat) (l + (v 1).toNat) else 1
    have hΦ_bd : ∀ v : Fin 2 → ℤ, 0 ≤ Φ v ∧ Φ v ≤ 1 := fun v => by
      dsimp [Φ]; split_ifs; exact taoQ_bounds _ _ _ _ _; exact ⟨zero_le_one, le_rfl⟩
    have hhold_inv : ∀ w : Fin 2 → ℤ, 0 ≤ w 0 → 0 ≤ w 1 → Φ w ≤ ∑' u : Fin 2 → ℤ, holdPMF u * Φ (w + u) := by
      intro w hw0 hw1
      by_cases hwr : (w 0).toNat ≤ r
      · have hw_sub : r - (w 0).toNat ≤ J := by omega
        have h1 := taoQ_le_hold_step n ξ J (r - (w 0).toNat) (l + (w 1).toNat) hw_sub
        have hstep_le : ∑' u : Fin 2 → ℤ, holdPMF u *
              holdWhiteFactor n ξ J (r - (w 0).toNat) (l + (w 1).toNat) u ≤
            ∑' u : Fin 2 → ℤ, holdPMF u * Φ (w + u) := by
          refine (hasSum_holdPMF_white_split _
            (fun u => (holdWhiteFactor_bounds _ _ _ _ _ u).1)
            (fun u => (holdWhiteFactor_bounds _ _ _ _ _ u).2)).tsum_le_tsum (fun u => ?_)
            (hasSum_holdPMF_white_split _ (fun u => (hΦ_bd (w + u)).1) (fun u => (hΦ_bd (w + u)).2))
          by_cases hu : 1 ≤ u 0 ∧ 3 ≤ u 1
          · refine mul_le_mul_of_nonneg_left ?_ (holdPMF_nonneg u)
            have hsum_0 : ((w + u) 0).toNat = (w 0).toNat + (u 0).toNat := by simp; omega
            have hsum_1 : ((w + u) 1).toNat = (w 1).toNat + (u 1).toNat := by simp; omega
            have hΦ_wu : Φ (w + u) = if (w 0).toNat + (u 0).toNat ≤ r then
                taoQ n ξ J (r - ((w 0).toNat + (u 0).toNat)) (l + ((w 1).toNat + (u 1).toNat)) else 1 := by
              simp only [Φ, hsum_0, hsum_1]
            rw [hΦ_wu]
            dsimp [holdWhiteFactor, holdHitsWhite]
            by_cases hur : (u 0).toNat ≤ r - (w 0).toNat
            · rw [if_pos hur, if_pos (by omega)]
              have hsub_eq : r - (w 0).toNat - (u 0).toNat = r - ((w 0).toNat + (u 0).toNat) := by omega
              have hadd_eq : l + (w 1).toNat + (u 1).toNat = l + ((w 1).toNat + (u 1).toNat) := by omega
              calc (if holdHitsWhite n ξ J (r - (w 0).toNat) (l + (w 1).toNat) u then whiteRho else 1) *
                      taoQ n ξ J (r - (w 0).toNat - (u 0).toNat) (l + (w 1).toNat + (u 1).toNat)
                  ≤ 1 * taoQ n ξ J (r - (w 0).toNat - (u 0).toNat) (l + (w 1).toNat + (u 1).toNat) :=
                    mul_le_mul_of_nonneg_right
                      (by split_ifs <;> [exact whiteRho_pos_lt_one.2.le; exact le_rfl])
                      (taoQ_bounds _ _ _ _ _).1
                _ = taoQ n ξ J (r - ((w 0).toNat + (u 0).toNat)) (l + ((w 1).toNat + (u 1).toNat)) := by
                    rw [one_mul, hsub_eq, hadd_eq]
            · rw [if_neg hur, if_neg (by omega)]
          · have h0 : holdPMF u = 0 := by unfold holdPMF; rw [if_neg hu]
            simp [h0]
        have hΦ_eq : Φ w = taoQ n ξ J (r - (w 0).toNat) (l + (w 1).toNat) := if_pos hwr
        rw [hΦ_eq]; exact h1.trans hstep_le
      · have hΦw : Φ w = 1 := if_neg hwr
        rw [hΦw]
        have hcon : (fun u : Fin 2 → ℤ => holdPMF u * Φ (w + u)) = holdPMF := by
          ext u
          by_cases hu : 1 ≤ u 0 ∧ 3 ≤ u 1
          · have hgt : ¬ ((w + u) 0).toNat ≤ r := by simp only [Pi.add_apply]; omega
            have hΦu : Φ (w + u) = 1 := if_neg hgt
            rw [hΦu, mul_one]
          · have h0 : holdPMF u = 0 := by unfold holdPMF; rw [if_neg hu]
            rw [h0, zero_mul]
        rw [hcon, holdPMF_isDiscretePMF.tsum_eq_one]
    have htele : ∀ m : ℕ,
        (∑' v : Fin 2 → ℤ, stopPre m R v * Φ v) ≤
          (∑' v : Fin 2 → ℤ, stopPre (m + 1) R v * Φ v) +
            ∑' v : Fin 2 → ℤ, (if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0) * Φ v := by
      intro m
      have hterm1 : ∀ w : Fin 2 → ℤ,
          stopPre m R w * Φ w ≤ stopPre m R w * ∑' u : Fin 2 → ℤ, holdPMF u * Φ (w + u) := by
        intro w
        by_cases hw : stopPre m R w = 0
        · rw [hw, zero_mul, zero_mul]
        · obtain ⟨hw0, hw1⟩ := stopPre_support_nonneg hw
          exact mul_le_mul_of_nonneg_left (hhold_inv w hw0 hw1) (stopPre_nonneg m R w)
      have hs_preΦ : Summable (fun w : Fin 2 → ℤ => stopPre m R w * Φ w) :=
        Summable.of_nonneg_of_le (fun w => mul_nonneg (stopPre_nonneg _ _ _) (hΦ_bd w).1)
          (fun w => mul_le_of_le_one_right (stopPre_nonneg _ _ _) (hΦ_bd w).2) (stopPre_summable m R)
      have hs_rhs : Summable (fun w : Fin 2 → ℤ => stopPre m R w * ∑' u : Fin 2 → ℤ, holdPMF u * Φ (w + u)) :=
        Summable.of_nonneg_of_le (fun w => mul_nonneg (stopPre_nonneg _ _ _)
            (tsum_nonneg fun u => mul_nonneg (holdPMF_nonneg u) (hΦ_bd _).1))
          (fun w => mul_le_of_le_one_right (stopPre_nonneg _ _ _)
            (holdPMF_white_tsum_le_one _ (fun u => (hΦ_bd (w + u)).1) (fun u => (hΦ_bd (w + u)).2)))
          (stopPre_summable m R)
      have hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => stopPre m R p.1 * holdPMF p.2 * Φ (p.1 + p.2)) := by
        refine (summable_prod_of_nonneg fun p => mul_nonneg (mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))
          (hΦ_bd _).1).mpr ⟨fun w => by
            have hs' := (hasSum_holdPMF_white_split (fun u => Φ (w + u))
              (fun u => (hΦ_bd _).1) (fun u => (hΦ_bd _).2)).mul_left (stopPre m R w)
            exact hs'.congr fun u => by ring,
          hs_rhs.congr fun w => by rw [← tsum_mul_left]; refine tsum_congr fun u => by ring⟩
      have hconv_prod : Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
          Φ q.1 * (stopPre m R q.2 * holdPMF (q.1 - q.2))) :=
        convSwapEquivMono.summable_iff.mp (hprod.congr fun p => by
          simp [convSwapEquivMono, add_sub_cancel_left]; ring)
      have hconv_row : ∀ v : Fin 2 → ℤ, Summable (fun w : Fin 2 → ℤ => Φ v * (stopPre m R w * holdPMF (v - w))) :=
        fun v => Summable.of_nonneg_of_le
          (fun w => mul_nonneg (hΦ_bd v).1 (mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)))
          (fun w => mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (stopPre_nonneg _ _ _) (isDiscretePMF_le_one holdPMF_isDiscretePMF _)) (hΦ_bd v).1)
          ((stopPre_summable m R).mul_left (Φ v))
      have h1 : (∑' v : Fin 2 → ℤ, stopPre m R v * Φ v) ≤
          ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), stopPre m R p.1 * holdPMF p.2 * Φ (p.1 + p.2) := by
        refine le_trans (hs_preΦ.tsum_le_tsum hterm1 hs_rhs) ?_
        rw [hprod.tsum_prod' fun w => by
          have hs' := (hasSum_holdPMF_white_split (fun u => Φ (w + u)) (fun u => (hΦ_bd _).1) (fun u => (hΦ_bd _).2)).mul_left (stopPre m R w)
          exact hs'.congr fun u => by ring]
        exact le_of_eq (tsum_congr fun w => by simp_rw [mul_assoc, ← tsum_mul_left])
      have h2 : (∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), stopPre m R p.1 * holdPMF p.2 * Φ (p.1 + p.2)) =
          ∑' v : Fin 2 → ℤ, (∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) * Φ v := by
        rw [← tsum_conv_swap3_mono (stopPre m R) holdPMF Φ]
        rw [hconv_prod.tsum_prod' hconv_row]
        refine tsum_congr fun v => by simp_rw [tsum_mul_left]; ring
      have h3 : (fun v : Fin 2 → ℤ => (∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) * Φ v) =
          fun v => stopPre (m + 1) R v * Φ v +
            (if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0) * Φ v := by
        ext v; rw [← add_mul, stopPre_succ_add_exit]
      have hs_v1 : Summable (fun v => stopPre (m + 1) R v * Φ v) :=
        Summable.of_nonneg_of_le (fun v => mul_nonneg (stopPre_nonneg _ _ _) (hΦ_bd v).1)
          (fun v => mul_le_of_le_one_right (stopPre_nonneg _ _ _) (hΦ_bd v).2) (stopPre_summable (m + 1) R)
      have hs_conv_v : Summable (fun v => ∑' w : Fin 2 → ℤ, Φ v * (stopPre m R w * holdPMF (v - w))) :=
        ((summable_prod_of_nonneg fun q => mul_nonneg (hΦ_bd q.1).1
          (mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))).mp hconv_prod).2
      have hs_v2 : Summable (fun v =>
          (if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0) * Φ v) := by
        refine Summable.of_nonneg_of_le (fun v => mul_nonneg (by
            by_cases hv : (R : ℤ) ≤ v 0
            · rw [if_pos hv]
              exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
            · rw [if_neg hv]) (hΦ_bd v).1)
          (fun v => ?_) hs_conv_v
        by_cases hv : (R : ℤ) ≤ v 0
        · rw [if_pos hv, mul_comm, ← tsum_mul_left]
        · rw [if_neg hv, zero_mul]
          exact tsum_nonneg fun w => mul_nonneg (hΦ_bd v).1 (mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))
      refine le_trans h1 ?_
      rw [h2, h3, hs_v1.tsum_add hs_v2]
    have hind : ∀ k : ℕ, (∑' v : Fin 2 → ℤ, stopPre 0 R v * Φ v) ≤
        (∑' v : Fin 2 → ℤ, stopPre k R v * Φ v) +
          ∑ m ∈ Finset.range k, ∑' v : Fin 2 → ℤ,
            (if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0) * Φ v := by
      intro k
      induction k with
      | zero => simp
      | @succ k ihk =>
        rw [Finset.sum_range_succ]
        linarith [htele k, ihk]
    have hR_bound := hind R
    have h0_val : (∑' v : Fin 2 → ℤ, stopPre 0 R v * Φ v) = taoQ n ξ J r l := by
      rw [tsum_eq_single 0 (fun v hv => by unfold stopPre; rw [if_neg (fun h => hv h.2), zero_mul])]
      unfold stopPre; simp [Φ, hR1]
    have hR_zero : (∑' v : Fin 2 → ℤ, stopPre R R v * Φ v) = 0 := by
      simp [stopPre_eq_zero_of_le le_rfl]
    have hs_exit_m : ∀ m ∈ Finset.range R, Summable (fun v : Fin 2 → ℤ =>
        (if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0) * Φ v) := by
      intro m _
      have hs_conv_v : Summable (fun v : Fin 2 → ℤ => ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w)) := by
        have hprod0 : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => stopPre m R p.1 * holdPMF p.2) :=
          (summable_prod_of_nonneg fun p => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)).mpr
            ⟨fun w => Summable.mul_left (stopPre m R w) holdPMF_isDiscretePMF.summable,
              (stopPre_summable m R).congr fun w => by
                dsimp only
                rw [tsum_mul_left, holdPMF_isDiscretePMF.tsum_eq_one, mul_one]⟩
        have hswap0 : Summable (fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) => stopPre m R q.2 * holdPMF (q.1 - q.2)) :=
          (convSwapEquivMono.summable_iff (f := fun q : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
            stopPre m R q.2 * holdPMF (q.1 - q.2))).mp
            (hprod0.congr fun p => by simp only [Function.comp_apply, convSwapEquivMono, Equiv.coe_fn_mk, add_sub_cancel_left])
        exact ((summable_prod_of_nonneg fun q => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)).mp hswap0).2
      refine Summable.of_nonneg_of_le (fun v => mul_nonneg (by
          by_cases hv : (R : ℤ) ≤ v 0
          · rw [if_pos hv]
            exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
          · rw [if_neg hv]) (hΦ_bd v).1)
        (fun v => ?_) hs_conv_v
      by_cases hv : (R : ℤ) ≤ v 0
      · rw [if_pos hv]
        exact mul_le_of_le_one_right (tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)) (hΦ_bd v).2
      · rw [if_neg hv, zero_mul]
        exact tsum_nonneg fun w => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _)
    have hsum_swap : (∑ m ∈ Finset.range R, ∑' v : Fin 2 → ℤ,
          (if (R : ℤ) ≤ v 0 then ∑' w : Fin 2 → ℤ, stopPre m R w * holdPMF (v - w) else 0) * Φ v) =
        ∑' v : Fin 2 → ℤ, stopAt R v * Φ v := by
      rw [← tsum_finset_sum' (Finset.range R) hs_exit_m]
      refine tsum_congr fun v => ?_
      rw [← Finset.sum_mul, show R = (R - 1) + 1 by omega]
      rw [show ((R - 1 + 1 : ℕ) : ℤ) = (R : ℤ) by omega]
      simp only [stopAt, show ((R - 1 : ℕ) : ℤ) + 1 = (R : ℤ) by omega, show R - 1 + 1 = R by omega]
      split_ifs <;> simp
    rw [h0_val, hR_zero, zero_add, hsum_swap] at hR_bound
    exact hR_bound

/-! ### Stopping-Time Equivalence: `firstThreeFrom R` vs `stopAt R` on `geomPairTupleExpect` -/

/-- Auxiliary shifted first-`3` search: stops at first `3` once `rem = 0`. -/
def firstThreeAfter : ℕ → List ℕ → Option ℕ
  | _, [] => none
  | 0, c :: cs => if c = 3 then some 1 else (firstThreeAfter 0 cs).map (· + 1)
  | r + 1, _ :: cs => (firstThreeAfter r cs).map (· + 1)

/-- 1-based step index `j` (`R ≤ j ≤ cs.length`) of the first `3` at or after step `R` (requiring `1 ≤ R`). -/
def firstThreeFrom (R : ℕ) (cs : List ℕ) : Option ℕ :=
  firstThreeAfter (R - 1) cs

private theorem firstThreeAfter_bounds (rem : ℕ) (cs : List ℕ) {j : ℕ}
    (h : firstThreeAfter rem cs = some j) : rem + 1 ≤ j ∧ j ≤ cs.length := by
  induction cs generalizing rem j with
  | nil => simp [firstThreeAfter] at h
  | cons c cs ih =>
    cases rem with
    | zero =>
      simp only [firstThreeAfter] at h
      split_ifs at h with hc
      · cases h; exact ⟨by omega, by simp⟩
      · cases hm : firstThreeAfter 0 cs with
        | none => simp [hm] at h
        | some j' =>
          simp [hm] at h; cases h
          have h' := ih 0 hm; simp; omega
    | succ r =>
      simp only [firstThreeAfter] at h
      cases hm : firstThreeAfter r cs with
      | none => simp [hm] at h
      | some j' =>
        simp [hm] at h; cases h
        have h' := ih r hm; simp; omega

private theorem firstThreeAfter_step_one (R : ℕ) (hR : 1 ≤ R) (cs : List ℕ) :
    firstThreeAfter (R - 1) cs =
      match firstThreeAfter 0 cs with
      | none => none
      | some j₀ =>
        if R ≤ j₀ then some j₀
        else (firstThreeAfter (R - j₀ - 1) (cs.drop j₀)).map (· + j₀) := by
  induction cs generalizing R with
  | nil => simp [firstThreeAfter]
  | cons c cs ih =>
    cases R with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        simp only [Nat.sub_self, firstThreeAfter]
        split_ifs with hc
        · simp
        · cases hm : firstThreeAfter 0 cs with
          | none => simp [hm]
          | some j₀ =>
            simp [hm, show 1 ≤ j₀ + 1 by omega]
      | succ r' =>
        simp only [Nat.succ_sub_one, firstThreeAfter]
        have hih := ih (r' + 1) (by omega)
        simp only [Nat.succ_sub_one] at hih
        by_cases hc : c = 3
        · simp only [hc, ↓reduceIte]
          have hnot : ¬ r' + 2 ≤ 1 := by omega
          simp [hnot, show r' + 2 - 1 - 1 = r' by omega]
        · simp only [hc, ↓reduceIte]
          cases hm : firstThreeAfter 0 cs with
          | none =>
            have hnone : firstThreeAfter r' cs = none := by rw [hih, hm]
            simp [hnone]
          | some j₀ =>
            have hs : firstThreeAfter r' cs =
                if r' + 1 ≤ j₀ then some j₀
                else (firstThreeAfter (r' + 1 - j₀ - 1) (cs.drop j₀)).map (· + j₀) := by
              simpa [hm] using hih
            rw [hs]
            simp only [Option.map_some, List.drop_succ_cons]
            by_cases h1 : r' + 2 ≤ j₀ + 1
            · rw [if_pos (by omega), if_pos h1, Option.map_some]
            · rw [if_neg (by omega), if_neg h1]
              have heq : r' + 1 - j₀ - 1 = r' + 2 - (j₀ + 1) - 1 := by omega
              have heq2 : r' + 2 - (j₀ + 1) - 1 = r' + 1 + 1 - (j₀ + 1) - 1 := by omega
              rw [heq, heq2]; simp only [Option.map_map]
              exact congrArg (fun f => Option.map f _) (funext fun x => by dsimp; omega)

private theorem firstThreeAfter_zero_none_prob (m : ℕ) :
    geomPairTupleExpect m (fun cs => if firstThreeAfter 0 cs = none then (1 : ℝ) else 0) =
      (3 / 4 : ℝ) ^ m := by
  induction m with
  | zero => simp [geomPairTupleExpect, firstThreeAfter]
  | succ m ih =>
    simp only [geomPairTupleExpect, geomPairExpect_eq_pascal_tsum]
    have hcon : (fun b : ℕ => pascalW b *
          geomPairTupleExpect m (fun cs => if firstThreeAfter 0 (b :: cs) = none then (1 : ℝ) else 0)) =
        fun b => (3 / 4 : ℝ) * pascalPrimeW b * (3 / 4 : ℝ) ^ m := by
      ext b
      by_cases hb3 : b = 3
      · subst hb3
        rw [pascalPrimeW_three]
        have hz : geomPairTupleExpect m (fun cs => if firstThreeAfter 0 (3 :: cs) = none then (1 : ℝ) else 0) = 0 :=
          (geomPairTupleExpect_congr_len m _ _ fun cs _ _ => by simp only [firstThreeAfter, ↓reduceIte, reduceCtorEq]).trans
            (geomPairTupleExpect_zero m)
        rw [hz]; ring
      · have heq : geomPairTupleExpect m (fun cs => if firstThreeAfter 0 (b :: cs) = none then (1 : ℝ) else 0) =
            (3 / 4 : ℝ) ^ m := by
          have hcond : ∀ cs, (firstThreeAfter 0 (b :: cs) = none) ↔ (firstThreeAfter 0 cs = none) := by
            intro cs; simp [firstThreeAfter, hb3]
          simpa [hcond] using ih
        rw [heq, pascalW_eq_split b, if_neg hb3, add_zero]
    rw [hcon]
    rw [show (fun b : ℕ => (3 / 4 : ℝ) * pascalPrimeW b * (3 / 4 : ℝ) ^ m) =
        fun b => ((3 / 4 : ℝ) ^ (m + 1)) * pascalPrimeW b by ext b; rw [pow_succ']; ring]
    rw [tsum_mul_left, hasSum_pascalPrimeW.tsum_eq, mul_one]

theorem geomPairTupleExpect_firstThreeFrom_none_le (R m : ℕ) (hR : 1 ≤ R) (hRm : R ≤ m) :
    geomPairTupleExpect m (fun cs => if firstThreeFrom R cs = none then (1 : ℝ) else 0) ≤
      (3 / 4 : ℝ) ^ (m - R + 1) := by
  unfold firstThreeFrom
  induction m generalizing R with
  | zero => omega
  | @succ m ih =>
    cases R with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        simp only [Nat.sub_self, Nat.succ_sub_one, Nat.add_sub_cancel]
        exact le_of_eq (firstThreeAfter_zero_none_prob (m + 1))
      | succ r' =>
        simp only [Nat.succ_sub_one, geomPairTupleExpect, firstThreeAfter]
        have heq_f : (fun (c : ℕ) => geomPairTupleExpect m (fun cs =>
              if (firstThreeAfter r' cs).map (· + 1) = none then (1 : ℝ) else 0)) =
            fun (_ : ℕ) => geomPairTupleExpect m (fun cs => if firstThreeAfter r' cs = none then (1 : ℝ) else 0) := by
          funext c; refine geomPairTupleExpect_congr_len m _ _ fun cs _ _ => ?_; simp
        rw [heq_f, geomPairExpect_const']
        have hih := ih (r' + 1) (by omega) (by omega)
        simpa [Nat.succ_sub_succ, show m - (r' + 1) + 1 = m + 1 - (r' + 2) + 1 by omega] using hih

private theorem firstThreeAfter_zero_eq_hold (M : ℕ) (F : ℕ → ℕ → List ℕ → ℝ)
    (hF0 : ∀ j L cs, 0 ≤ F j L cs) (hF1 : ∀ j L cs, F j L cs ≤ 1) :
    geomPairTupleExpect M (fun cs =>
        match firstThreeAfter 0 cs with
        | none => 0
        | some j => F j (cs.take j).sum (cs.drop j)) =
      ∑ j ∈ Finset.Icc 1 M, ∑' L : ℕ,
        holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L) := by
  induction M generalizing F with
  | zero => simp [geomPairTupleExpect, firstThreeAfter]
  | @succ M ih =>
    simp only [geomPairTupleExpect, geomPairExpect_eq_pascal_tsum]
    have hsplit_b : ∀ b : ℕ,
        pascalW b * geomPairTupleExpect M (fun cs =>
          match firstThreeAfter 0 (b :: cs) with
          | none => 0
          | some j => F j ((b :: cs).take j).sum ((b :: cs).drop j)) =
        (if b = 3 then (1 / 4 : ℝ) * geomPairTupleExpect M (F 1 3) else 0) +
          ((3 / 4 : ℝ) * pascalPrimeW b *
            ∑ j ∈ Finset.Icc 1 M, ∑' L : ℕ,
              holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L))) := by
      intro b
      by_cases hb3 : b = 3
      · subst hb3
        rw [pascalW_three, if_pos rfl, pascalPrimeW_three, mul_zero, zero_mul, add_zero]
        have hcon : geomPairTupleExpect M (fun cs =>
              match firstThreeAfter 0 (3 :: cs) with
              | none => 0
              | some j => F j ((3 :: cs).take j).sum ((3 :: cs).drop j)) =
            geomPairTupleExpect M (F 1 3) :=
          geomPairTupleExpect_congr_len M _ _ fun cs _ _ => by simp [firstThreeAfter]
        rw [hcon]
      · rw [pascalW_eq_split b, if_neg hb3, if_neg hb3, zero_add]
        have hcon : geomPairTupleExpect M (fun cs =>
              match firstThreeAfter 0 (b :: cs) with
              | none => 0
              | some j => F j ((b :: cs).take j).sum ((b :: cs).drop j)) =
            geomPairTupleExpect M (fun cs =>
              match firstThreeAfter 0 cs with
              | none => 0
              | some j => F (j + 1) (b + (cs.take j).sum) (cs.drop j)) := by
          refine geomPairTupleExpect_congr_len M _ _ fun cs _ _ => ?_
          simp only [firstThreeAfter, if_neg hb3]
          cases hm : firstThreeAfter 0 cs with
          | none => rfl
          | some j => simp [List.take_succ_cons, List.sum_cons, List.drop_succ_cons]
        rw [hcon, ih (fun j L cs => F (j + 1) (b + L) cs) (fun _ _ _ => hF0 _ _ _) (fun _ _ _ => hF1 _ _ _)]
        ring
    have hs_r1 : Summable (fun b : ℕ => if b = 3 then (1 / 4 : ℝ) * geomPairTupleExpect M (F 1 3) else 0) :=
      summable_of_ne_finset_zero (s := {3}) fun b hb => if_neg (by simpa using hb)
    have hs_r2 : Summable (fun b : ℕ => (3 / 4 : ℝ) * pascalPrimeW b *
        ∑ j ∈ Finset.Icc 1 M, ∑' L : ℕ, holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L))) := by
      refine Summable.of_nonneg_of_le (fun b => mul_nonneg (mul_nonneg (by norm_num) (pascalPrimeW_nonneg b))
        (Finset.sum_nonneg fun j _ => tsum_nonneg fun L => mul_nonneg (holdPMF_nonneg _)
          (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _))) (fun b => ?_)
        (hasSum_pascalPrimeW.summable.mul_left (3 / 4 : ℝ))
      have hsum_le1 : ∑ j ∈ Finset.Icc 1 M, ∑' L : ℕ,
            holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L)) ≤ 1 := by
        rw [← ih (fun j L cs => F (j + 1) (b + L) cs) (fun _ _ _ => hF0 _ _ _) (fun _ _ _ => hF1 _ _ _)]
        exact geomPairTupleExpect_le_const M 1 zero_le_one _ fun cs _ _ => by
          cases firstThreeAfter 0 cs with
          | none => norm_num
          | some j => exact ⟨hF0 _ _ _, hF1 _ _ _⟩
      exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (pascalPrimeW_nonneg b)) hsum_le1
    have hIcc_split : (∑ j ∈ Finset.Icc 1 (M + 1), ∑' L : ℕ,
          holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M + 1 - j) (F j L)) =
        (∑' L : ℕ, holdPMF ![((1 : ℕ) : ℤ), ((L : ℤ))] * geomPairTupleExpect (M + 1 - 1) (F 1 L)) +
          ∑ j ∈ Finset.Ioc 1 (M + 1), ∑' L : ℕ,
            holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M + 1 - j) (F j L) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (M + 1)) (fun j => j = 1)]
      congr 1
      · have heq : (Finset.Icc 1 (M + 1)).filter (fun j => j = 1) = {1} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; constructor <;> intro h <;> omega
        rw [heq, Finset.sum_singleton]
      · have heq : (Finset.Icc 1 (M + 1)).filter (fun j => j ≠ 1) = Finset.Ioc 1 (M + 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; constructor <;> intro h <;> omega
        rw [heq]
    rw [tsum_congr hsplit_b, hs_r1.tsum_add hs_r2, tsum_ite_eq, hIcc_split]
    have h1_term : (∑' L : ℕ, holdPMF ![((1 : ℕ) : ℤ), ((L : ℤ))] * geomPairTupleExpect (M + 1 - 1) (F 1 L)) =
        (1 / 4 : ℝ) * geomPairTupleExpect M (F 1 3) := by
      have hfn : ∀ L : ℕ, L ≠ 3 → holdPMF ![((1 : ℕ) : ℤ), ((L : ℤ))] * geomPairTupleExpect (M + 1 - 1) (F 1 L) = 0 := by
        intro L hL3
        by_cases hL3_ge : 3 ≤ L
        · have hp := holdPMF_fib_eq 0 (L - 3)
          have hconv : pascalPrimeConv 0 (L - 3) = 0 := by simp [pascalPrimeConv, show L - 3 ≠ 0 by omega]
          rw [hconv, mul_zero, show ((0 + 1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) by rfl,
            show ((L - 3 + 3 : ℕ) : ℤ) = (L : ℤ) by omega] at hp
          rw [hp, zero_mul]
        · have h0 : holdPMF ![((1 : ℕ) : ℤ), ((L : ℤ))] = 0 := by unfold holdPMF; simp [hL3_ge]
          rw [h0, zero_mul]
      rw [tsum_eq_single 3 hfn]
      have hpmf3 : holdPMF ![((1 : ℕ) : ℤ), ((3 : ℕ) : ℤ)] = 1 / 4 := by
        unfold holdPMF; simp [pascalPrimeConv]
      rw [hpmf3, Nat.add_sub_cancel]
    rw [h1_term]
    congr 1
    have hshift_sum : (∑ j ∈ Finset.Ioc 1 (M + 1), ∑' L : ℕ,
          holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M + 1 - j) (F j L)) =
        ∑ j ∈ Finset.Icc 1 M, ∑' L : ℕ,
          holdPMF ![((j + 1 : ℕ) : ℤ), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) L) := by
      have hIoc : Finset.Ioc 1 (M + 1) = Finset.Ico 2 (M + 2) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro h <;> omega
      rw [hIoc]
      refine Finset.sum_bij (fun j _ => j - 1) (fun j hj => by
        rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega)
        (fun a ha b hb h => by rw [Finset.mem_Ico] at ha hb; omega)
        (fun k hk => by rw [Finset.mem_Icc] at hk; exact ⟨k + 1, Finset.mem_Ico.mpr (by omega), by omega⟩)
        (fun j hj => by rw [Finset.mem_Ico] at hj; rw [show (j - 1 + 1) = j by omega, show M + 1 - j = M - (j - 1) by omega])
    rw [hshift_sum]
    have hs_b_j : ∀ j ∈ Finset.Icc 1 M, Summable (fun b : ℕ =>
        (3 / 4 : ℝ) * pascalPrimeW b * ∑' L : ℕ,
          holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L))) := by
      intro j _
      refine Summable.of_nonneg_of_le (fun b => mul_nonneg (mul_nonneg (by norm_num) (pascalPrimeW_nonneg b))
        (tsum_nonneg fun L => mul_nonneg (holdPMF_nonneg _) (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _)))
        (fun b => mul_le_of_le_one_right (mul_nonneg (by norm_num) (pascalPrimeW_nonneg b)) ?_)
        (hasSum_pascalPrimeW.summable.mul_left (3 / 4 : ℝ))
      have hsL : Summable (fun L : ℕ => holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L))) :=
        Summable.of_nonneg_of_le (fun L => mul_nonneg (holdPMF_nonneg _) (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _))
          (fun L => mul_le_of_le_one_right (holdPMF_nonneg _)
            (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩))
          (holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd (j : ℤ)))
      have htot_le : (∑' L : ℕ, holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L))) ≤
          ∑' v : Fin 2 → ℤ, holdPMF v := by
        have hcomp : (∑' L : ℕ, holdPMF ![((j : ℤ)), ((L : ℤ))]) ≤ ∑' v : Fin 2 → ℤ, holdPMF v :=
          tsum_comp_le_of_nonneg' holdPMF_nonneg holdPMF_isDiscretePMF.summable (vec2_inj_snd (j : ℤ))
        exact le_trans (hsL.tsum_le_tsum (fun L => mul_le_of_le_one_right (holdPMF_nonneg _)
          (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩))
          (holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd (j : ℤ)))) hcomp
      exact htot_le.trans_eq holdPMF_isDiscretePMF.tsum_eq_one
    have hpush_b : (∑' b : ℕ, (3 / 4 : ℝ) * pascalPrimeW b * ∑ j ∈ Finset.Icc 1 M, ∑' L : ℕ,
          holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L))) =
        ∑' b : ℕ, ∑ j ∈ Finset.Icc 1 M, (3 / 4 : ℝ) * pascalPrimeW b * ∑' L : ℕ,
          holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F (j + 1) (b + L)) :=
      tsum_congr fun b => Finset.mul_sum _ _ _
    rw [hpush_b, tsum_finset_sum' (Finset.Icc 1 M) hs_b_j]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    let g_j : ℕ → ℝ := fun L => geomPairTupleExpect (M - j) (F (j + 1) L)
    have hg0 : ∀ L, 0 ≤ g_j L := fun L => geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _
    have hg1 : ∀ L, g_j L ≤ 1 := fun L =>
      geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩
    have hLHS_shift : (∑' L : ℕ, holdPMF ![((j + 1 : ℕ) : ℤ), ((L : ℤ))] * g_j L) =
        ∑' L' : ℕ, holdPMF ![((j + 1 : ℕ) : ℤ), ((L' + 3 : ℕ) : ℤ)] * g_j (L' + 3) := by
      have hsL_g : Summable (fun L : ℕ => holdPMF ![((j + 1 : ℕ) : ℤ), ((L : ℤ))] * g_j L) :=
        Summable.of_nonneg_of_le (fun L => mul_nonneg (holdPMF_nonneg _) (hg0 L))
          (fun L => mul_le_of_le_one_right (holdPMF_nonneg _) (hg1 L))
          (holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd ((j + 1 : ℕ) : ℤ)))
      have hsub := ((hasSum_nat_add_iff' 3).mpr hsL_g.hasSum).tsum_eq
      have h0 : ∑ i ∈ Finset.range 3, holdPMF ![((j + 1 : ℕ) : ℤ), ((i : ℕ) : ℤ)] * g_j i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi3 : i < 3 := Finset.mem_range.mp hi
          have hpmf0 : holdPMF ![((j + 1 : ℕ) : ℤ), ((i : ℕ) : ℤ)] = 0 := by
            unfold holdPMF; rw [if_neg (fun h => by simp at h; omega)]
          rw [hpmf0, zero_mul]
      rw [h0, sub_zero] at hsub
      exact hsub.symm
    have hRHS_shift : (∑' b : ℕ, (3 / 4 : ℝ) * pascalPrimeW b *
          ∑' L : ℕ, holdPMF ![((j : ℤ)), ((L : ℤ))] * g_j (b + L)) =
        ∑' b : ℕ, (3 / 4 : ℝ) * pascalPrimeW b *
          ∑' L' : ℕ, holdPMF ![((j : ℤ)), ((L' + 3 : ℕ) : ℤ)] * g_j (b + (L' + 3)) := by
      refine tsum_congr fun b => ?_; congr 1
      have hsL_g : Summable (fun L : ℕ => holdPMF ![((j : ℤ)), ((L : ℤ))] * g_j (b + L)) :=
        Summable.of_nonneg_of_le (fun L => mul_nonneg (holdPMF_nonneg _) (hg0 _))
          (fun L => mul_le_of_le_one_right (holdPMF_nonneg _) (hg1 _))
          (holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd (j : ℤ)))
      have hsub := ((hasSum_nat_add_iff' 3).mpr hsL_g.hasSum).tsum_eq
      have h0 : ∑ i ∈ Finset.range 3, holdPMF ![((j : ℤ)), ((i : ℕ) : ℤ)] * g_j (b + i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi3 : i < 3 := Finset.mem_range.mp hi
          have hpmf0 : holdPMF ![((j : ℤ)), ((i : ℕ) : ℤ)] = 0 := by
            unfold holdPMF; rw [if_neg (fun h => by simp at h; omega)]
          rw [hpmf0, zero_mul]
      rw [h0, sub_zero] at hsub
      exact hsub.symm
    rw [hRHS_shift, hLHS_shift]
    have hL_pmf : (∑' L' : ℕ, holdPMF ![((j + 1 : ℕ) : ℤ), ((L' + 3 : ℕ) : ℤ)] * g_j (L' + 3)) =
        ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j) * ∑' L' : ℕ, pascalPrimeConv j L' * g_j (L' + 3) := by
      have heq : (fun L' : ℕ => holdPMF ![((j + 1 : ℕ) : ℤ), ((L' + 3 : ℕ) : ℤ)] * g_j (L' + 3)) =
          fun L' => ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ j) * (pascalPrimeConv j L' * g_j (L' + 3)) := by
        ext L'; rw [holdPMF_fib_eq]; ring
      rw [heq, tsum_mul_left]
    rw [hL_pmf, show j = (j - 1) + 1 by omega]
    rw [pascalPrimeConv_succ_sum (j - 1) (fun L => g_j (L + 3)) (fun _ => hg0 _) (fun _ => hg1 _)]
    have hpow : (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ ((j - 1) + 1) =
        (3 / 4 : ℝ) * ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1)) := by rw [pow_succ']; ring
    rw [hpow, ← tsum_mul_left]
    refine tsum_congr fun b => ?_
    have heq_b : (3 / 4 : ℝ) * ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1)) *
          (pascalPrimeW b * ∑' L' : ℕ, pascalPrimeConv (j - 1) L' * g_j (b + L' + 3)) =
        (3 / 4 : ℝ) * pascalPrimeW b * ∑' L' : ℕ, holdPMF ![(((j - 1) + 1 : ℕ) : ℤ), ((L' + 3 : ℕ) : ℤ)] *
          g_j (b + (L' + 3)) := by
      have hts : (∑' L' : ℕ, ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1)) *
            (pascalPrimeConv (j - 1) L' * g_j (b + L' + 3))) =
          ∑' L' : ℕ, holdPMF ![(((j - 1) + 1 : ℕ) : ℤ), ((L' + 3 : ℕ) : ℤ)] * g_j (b + (L' + 3)) := by
        refine tsum_congr fun L' => ?_
        have hp := holdPMF_fib_eq (j - 1) L'
        rw [hp, show b + (L' + 3) = b + L' + 3 by omega]
        ring
      calc (3 / 4 : ℝ) * ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1)) *
              (pascalPrimeW b * ∑' L' : ℕ, pascalPrimeConv (j - 1) L' * g_j (b + L' + 3))
          = (3 / 4 : ℝ) * pascalPrimeW b *
              (((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1)) * ∑' L' : ℕ, pascalPrimeConv (j - 1) L' * g_j (b + L' + 3)) := by ring
        _ = (3 / 4 : ℝ) * pascalPrimeW b *
              ∑' L' : ℕ, ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1)) *
                (pascalPrimeConv (j - 1) L' * g_j (b + L' + 3)) := by rw [← tsum_mul_left]
        _ = (3 / 4 : ℝ) * pascalPrimeW b *
              ∑' L' : ℕ, holdPMF ![(((j - 1) + 1 : ℕ) : ℤ), ((L' + 3 : ℕ) : ℤ)] * g_j (b + (L' + 3)) := by rw [hts]
    rw [heq_b]

private theorem stopPre_shift_step (m R : ℕ) (hR : 1 ≤ R) (v : Fin 2 → ℤ) :
    stopPre (m + 1) R v = if v 0 < (R : ℤ) then
      ∑' w₁ : Fin 2 → ℤ, (if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
        holdPMF w₁ * stopPre m (R - (w₁ 0).toNat) (v - w₁) else 0) else 0 := by
  induction m generalizing R v with
  | zero =>
    unfold stopPre
    split_ifs with hvR
    · have h1 : (∑' u : Fin 2 → ℤ, if 1 ≤ u 0 then (if 1 ≤ R ∧ v - u = 0 then (1 : ℝ) else 0) * holdPMF u else 0) =
          holdPMF v := by
        have hfn : (fun u : Fin 2 → ℤ => if 1 ≤ u 0 then (if 1 ≤ R ∧ v - u = 0 then (1 : ℝ) else 0) * holdPMF u else 0) =
            fun u => if u = v then holdPMF v else 0 := by
          ext u; by_cases huv : u = v
          · subst huv; by_cases hu1 : 1 ≤ u 0
            · rw [if_pos hu1, if_pos ⟨hR, sub_self u⟩, one_mul, if_pos rfl]
            · have h0 : holdPMF u = 0 := by unfold holdPMF; rw [if_neg (fun h => hu1 h.1)]
              rw [if_neg hu1, if_pos rfl, h0]
          · have hne : ¬ (v - u = 0) := fun h => huv (sub_eq_zero.mp h).symm
            by_cases h1 : 1 ≤ u 0
            · rw [if_pos h1, if_neg (fun h => hne h.2), zero_mul, if_neg huv]
            · rw [if_neg h1, if_neg huv]
        rw [hfn, tsum_eq_single v (fun _ hx => if_neg hx), if_pos rfl]
      have h2 : (∑' w₁ : Fin 2 → ℤ, if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
            holdPMF w₁ * (if 1 ≤ R - (w₁ 0).toNat ∧ v - w₁ = 0 then (1 : ℝ) else 0) else 0) =
          holdPMF v := by
        have hfn : (fun w₁ : Fin 2 → ℤ => if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
              holdPMF w₁ * (if 1 ≤ R - (w₁ 0).toNat ∧ v - w₁ = 0 then (1 : ℝ) else 0) else 0) =
            fun w₁ => if w₁ = v then holdPMF v else 0 := by
          ext w₁; by_cases hwv : w₁ = v
          · subst hwv; by_cases hw1 : 1 ≤ w₁ 0
            · have hsub : 1 ≤ R - (w₁ 0).toNat := by omega
              rw [if_pos ⟨hw1, hvR⟩, if_pos ⟨hsub, sub_self w₁⟩, mul_one, if_pos rfl]
            · have h0 : holdPMF w₁ = 0 := by unfold holdPMF; rw [if_neg (fun h => hw1 h.1)]
              rw [if_neg (fun h => hw1 h.1), if_pos rfl, h0]
          · have hne : ¬ (v - w₁ = 0) := fun h => hwv (sub_eq_zero.mp h).symm
            by_cases h1 : 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ)
            · rw [if_pos h1, if_neg (fun h => hne h.2), mul_zero, if_neg hwv]
            · rw [if_neg h1, if_neg hwv]
        rw [hfn, tsum_eq_single v (fun _ hx => if_neg hx), if_pos rfl]
      simp only [stopPre]; rw [h1, h2]
    · rfl
  | @succ m ih =>
    unfold stopPre
    split_ifs with hvR
    · -- LHS sums over last jump `u`, apply `ih` to `(v - u)`, swap `(u, w₁)`!
      let G : (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℝ := fun p =>
        if 1 ≤ p.1 0 ∧ 1 ≤ p.2 0 ∧ p.2 0 < (R : ℤ) ∧ (v - p.1) 0 < (R : ℤ) then
          holdPMF p.1 * holdPMF p.2 * stopPre m (R - (p.2 0).toNat) ((v - p.2) - p.1)
        else 0
      have hG_nn : ∀ p, 0 ≤ G p := fun p => by
        dsimp [G]; split_ifs
        · exact mul_nonneg (mul_nonneg (holdPMF_nonneg _) (holdPMF_nonneg _)) (stopPre_nonneg _ _ _)
        · exact le_rfl
      have hG_prod : Summable G := by
        refine Summable.of_nonneg_of_le hG_nn (fun p => ?_)
          ((summable_prod_of_nonneg fun p => mul_nonneg (holdPMF_nonneg p.1) (holdPMF_nonneg p.2)).mpr
            ⟨fun u => Summable.mul_left (holdPMF u) holdPMF_isDiscretePMF.summable,
              holdPMF_isDiscretePMF.summable.congr fun u => by
                dsimp only; rw [tsum_mul_left, holdPMF_isDiscretePMF.tsum_eq_one, mul_one]⟩)
        dsimp [G]; split_ifs
        · exact mul_le_of_le_one_right (mul_nonneg (holdPMF_nonneg _) (holdPMF_nonneg _))
            ((stopPre_le_pmfConv _ _ _).trans (pmfConv_le_one holdPMF_isDiscretePMF _ _))
        · exact mul_nonneg (holdPMF_nonneg _) (holdPMF_nonneg _)
      have hrow : ∀ u : Fin 2 → ℤ,
          (∑' w₁ : Fin 2 → ℤ, G (u, w₁)) =
            (if 1 ≤ u 0 then
              (if (v - u) 0 < (R : ℤ) then
                ∑' w₁ : Fin 2 → ℤ, if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
                  holdPMF w₁ * stopPre m (R - (w₁ 0).toNat) (v - u - w₁) else 0 else 0) * holdPMF u else 0) := by
        intro u; by_cases hu1 : 1 ≤ u 0
        · by_cases hvu : (v - u) 0 < (R : ℤ)
          · rw [if_pos hu1, if_pos hvu]
            rw [← tsum_mul_right]
            refine tsum_congr fun w₁ => ?_
            dsimp [G]
            by_cases hw : 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ)
            · rw [if_pos ⟨hu1, hw.1, hw.2, hvu⟩, if_pos hw]
              have hsub : v - w₁ - u = v - u - w₁ := sub_right_comm v w₁ u
              rw [hsub]; ring
            · rw [if_neg hw, if_neg (fun h => hw ⟨h.2.1, h.2.2.1⟩), zero_mul]
          · have h0 : (fun w₁ => G (u, w₁)) = fun _ => 0 := by ext w₁; dsimp [G]; rw [if_neg (fun h => hvu h.2.2.2)]
            rw [h0, tsum_zero, if_pos hu1, if_neg hvu, zero_mul]
        · have h0 : (fun w₁ => G (u, w₁)) = fun _ => 0 := by ext w₁; dsimp [G]; rw [if_neg (fun h => hu1 h.1)]
          rw [h0, tsum_zero, if_neg hu1]
      have hcol : ∀ w₁ : Fin 2 → ℤ,
          (∑' u : Fin 2 → ℤ, G (u, w₁)) =
            (if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
              holdPMF w₁ * (if (v - w₁) 0 < (R : ℤ) then
                ∑' u : Fin 2 → ℤ, if 1 ≤ u 0 then stopPre m (R - (w₁ 0).toNat) ((v - w₁) - u) * holdPMF u else 0 else 0)
            else 0) := by
        intro w₁; by_cases hw : 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ)
        · have hvw_t : (v - w₁) 0 < (R : ℤ) := by simp; omega
          simp only [hw.1, hw.2, and_self, ↓reduceIte, hvw_t]
          rw [← tsum_mul_left]
          refine tsum_congr fun u => ?_
          dsimp [G]
          by_cases hu1 : 1 ≤ u 0
          · have hvu_t : (v - u) 0 < (R : ℤ) := by simp; omega
            rw [if_pos hu1, if_pos ⟨hu1, hw.1, hw.2, hvu_t⟩]; ring
          · rw [if_neg hu1, if_neg (fun h => hu1 h.1), mul_zero]
        · have h0 : (fun u => G (u, w₁)) = fun _ => 0 := by
            ext u; dsimp [G]; rw [if_neg (fun h => hw ⟨h.2.1, h.2.2.1⟩)]
          rw [h0, tsum_zero, if_neg hw]
      have hswap := hG_prod.tsum_prod' (fun u => hG_prod.comp_injective (prod_mk_inj_right u))
      have hswap2 := ((Equiv.prodComm _ _).summable_iff.mpr hG_prod).tsum_prod'
        (fun w₁ => ((Equiv.prodComm _ _).summable_iff.mpr hG_prod).comp_injective (prod_mk_inj_right w₁))
      have heq1 : (∑' u : Fin 2 → ℤ, if 1 ≤ u 0 then
            (if (v - u) 0 < (R : ℤ) then ∑' w₁ : Fin 2 → ℤ, if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
              holdPMF w₁ * stopPre m (R - (w₁ 0).toNat) (v - u - w₁) else 0 else 0) * holdPMF u else 0) =
          (∑' w₁ : Fin 2 → ℤ, if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
            holdPMF w₁ * (if (v - w₁) 0 < (R : ℤ) then ∑' u : Fin 2 → ℤ, if 1 ≤ u 0 then
              stopPre m (R - (w₁ 0).toNat) ((v - w₁) - u) * holdPMF u else 0 else 0) else 0) := by
        calc _ = ∑' u, ∑' w₁, G (u, w₁) := tsum_congr fun u => (hrow u).symm
          _ = ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), G p := hswap.symm
          _ = ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), G p.swap := (Equiv.prodComm _ _).tsum_eq G |>.symm
          _ = ∑' w₁, ∑' u, G (u, w₁) := hswap2
          _ = _ := tsum_congr hcol
      -- Match the inner recursive calls to `ih` on LHS and `stopPre (m+1)` on RHS!
      have hLHS_ih : ∀ u : Fin 2 → ℤ, stopPre (m + 1) R (v - u) =
          if (v - u) 0 < (R : ℤ) then ∑' w₁ : Fin 2 → ℤ, if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
            holdPMF w₁ * stopPre m (R - (w₁ 0).toNat) (v - u - w₁) else 0 else 0 :=
        fun u => ih R hR (v - u)
      have hRHS_rec : ∀ w₁ : Fin 2 → ℤ, 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) →
          stopPre (m + 1) (R - (w₁ 0).toNat) (v - w₁) =
            if (v - w₁) 0 < (R : ℤ) then ∑' u : Fin 2 → ℤ, if 1 ≤ u 0 then
              stopPre m (R - (w₁ 0).toNat) ((v - w₁) - u) * holdPMF u else 0 else 0 := by
        intro w₁ hw
        have hlt_eq : ((v - w₁) 0 < (R - (w₁ 0).toNat : ℕ)) ↔ (v - w₁) 0 < (R : ℤ) := by
          have : (v - w₁) 0 = v 0 - w₁ 0 := by simp
          omega
        conv_lhs => unfold stopPre
        by_cases h1 : (v - w₁) 0 < (R : ℤ)
        · rw [if_pos (hlt_eq.mpr h1), if_pos h1]
        · rw [if_neg (mt hlt_eq.mp h1), if_neg h1]
      calc ∑' u : Fin 2 → ℤ, (if 1 ≤ u 0 then stopPre (m + 1) R (v - u) * holdPMF u else 0)
          = ∑' u : Fin 2 → ℤ, (if 1 ≤ u 0 then
              (if (v - u) 0 < (R : ℤ) then ∑' w₁ : Fin 2 → ℤ, if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
                holdPMF w₁ * stopPre m (R - (w₁ 0).toNat) (v - u - w₁) else 0 else 0) * holdPMF u else 0) :=
            tsum_congr fun u => by
              by_cases hu : 1 ≤ u 0
              · rw [if_pos hu, if_pos hu, hLHS_ih u]
              · rw [if_neg hu, if_neg hu]
        _ = _ := heq1
        _ = ∑' w₁ : Fin 2 → ℤ, if 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ) then
              holdPMF w₁ * stopPre (m + 1) (R - (w₁ 0).toNat) (v - w₁) else 0 :=
            tsum_congr fun w₁ => by
              by_cases hw : 1 ≤ w₁ 0 ∧ w₁ 0 < (R : ℤ)
              · rw [if_pos hw, if_pos hw, hRHS_rec w₁ hw]
              · rw [if_neg hw, if_neg hw]
    · rfl

private theorem stopAt_rec_hold (R : ℕ) (hR : 1 ≤ R) (v : Fin 2 → ℤ) :
    stopAt R v = if (R : ℤ) ≤ v 0 then
      holdPMF v + ∑' w : Fin 2 → ℤ,
        (if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then holdPMF w * stopAt (R - (w 0).toNat) (v - w) else 0)
    else 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0) with ⟨r, rfl⟩
  have hsr : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
  conv_lhs => simp only [stopAt]
  rw [hsr]
  by_cases hvR : (r : ℤ) + 1 ≤ v 0
  · rw [if_pos hvR, if_pos hvR, Finset.sum_range_succ']
    have hm0 : (∑' w : Fin 2 → ℤ, stopPre 0 (r + 1) w * holdPMF (v - w)) = holdPMF v := by
      have hfn : (fun w : Fin 2 → ℤ => stopPre 0 (r + 1) w * holdPMF (v - w)) =
          fun w => if w = 0 then holdPMF v else 0 := by
        ext w; unfold stopPre; by_cases hw : w = 0
        · subst hw; rw [if_pos ⟨hR, rfl⟩, one_mul, sub_zero, if_pos rfl]
        · rw [if_neg (fun h => hw h.2), zero_mul, if_neg hw]
      rw [hfn, tsum_eq_single 0 (fun _ hw => if_neg hw), if_pos rfl]
    rw [hm0, add_comm]
    congr 1
    let K : ℕ → (Fin 2 → ℤ) → ℝ := fun m w₁ =>
      if 1 ≤ w₁ 0 ∧ w₁ 0 < (r : ℤ) + 1 then
        holdPMF w₁ * ∑' w' : Fin 2 → ℤ, stopPre m ((r + 1) - (w₁ 0).toNat) w' * holdPMF ((v - w₁) - w')
      else 0
    have hK_step : ∀ m : ℕ, (∑' w : Fin 2 → ℤ, stopPre (m + 1) (r + 1) w * holdPMF (v - w)) =
        ∑' w₁ : Fin 2 → ℤ, K m w₁ := by
      intro m
      let H : (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℝ := fun p =>
        if 1 ≤ p.2 0 ∧ p.2 0 < (r : ℤ) + 1 ∧ p.1 0 < (r : ℤ) + 1 then
          holdPMF p.2 * stopPre m ((r + 1) - (p.2 0).toNat) (p.1 - p.2) * holdPMF (v - p.1)
        else 0
      have hH_nn : ∀ p, 0 ≤ H p := fun p => by
        dsimp [H]; split_ifs
        · exact mul_nonneg (mul_nonneg (holdPMF_nonneg _) (stopPre_nonneg _ _ _)) (holdPMF_nonneg _)
        · exact le_rfl
      have hH_sum : Summable H := by
        refine Summable.of_nonneg_of_le hH_nn (fun p => ?_)
          ((summable_prod_of_nonneg fun p => mul_nonneg (holdPMF_nonneg (v - p.1)) (holdPMF_nonneg p.2)).mpr
            ⟨fun w => Summable.mul_left (holdPMF (v - w)) holdPMF_isDiscretePMF.summable,
              ((Equiv.subLeft v).summable_iff.mpr holdPMF_isDiscretePMF.summable).congr fun w => by
                simp only [Function.comp_apply, Equiv.subLeft_apply]
                rw [tsum_mul_left, holdPMF_isDiscretePMF.tsum_eq_one, mul_one]⟩)
        dsimp [H]; split_ifs
        · calc holdPMF p.2 * stopPre m ((r + 1) - (p.2 0).toNat) (p.1 - p.2) * holdPMF (v - p.1)
              ≤ holdPMF p.2 * 1 * holdPMF (v - p.1) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  ((stopPre_le_pmfConv _ _ _).trans (pmfConv_le_one holdPMF_isDiscretePMF _ _)) (holdPMF_nonneg _))
                  (holdPMF_nonneg _)
            _ = holdPMF (v - p.1) * holdPMF p.2 := by ring
        · exact mul_nonneg (holdPMF_nonneg _) (holdPMF_nonneg _)
      have hH_row : ∀ w : Fin 2 → ℤ, (∑' w₁ : Fin 2 → ℤ, H (w, w₁)) = stopPre (m + 1) (r + 1) w * holdPMF (v - w) := by
        intro w
        have hsh := stopPre_shift_step m (r + 1) hR w
        simp only [hsr] at hsh
        rw [hsh]
        by_cases hwR : w 0 < (r : ℤ) + 1
        · rw [if_pos hwR, ← tsum_mul_right]
          refine tsum_congr fun w₁ => ?_; dsimp [H]
          by_cases hw1 : 1 ≤ w₁ 0 ∧ w₁ 0 < (r : ℤ) + 1
          · rw [if_pos hw1, if_pos ⟨hw1.1, hw1.2, hwR⟩]
          · have hnot : ¬ (1 ≤ w₁ 0 ∧ w₁ 0 < (r : ℤ) + 1 ∧ w 0 < (r : ℤ) + 1) := fun h => hw1 ⟨h.1, h.2.1⟩
            rw [if_neg hw1, if_neg hnot, zero_mul]
        · have hz : (fun w₁ => H (w, w₁)) = fun _ => 0 := by ext w₁; dsimp [H]; rw [if_neg (fun h => hwR h.2.2)]
          rw [hz, tsum_zero, if_neg hwR, zero_mul]
      have hH_col : ∀ w₁ : Fin 2 → ℤ, (∑' w : Fin 2 → ℤ, H (w, w₁)) = K m w₁ := by
        intro w₁; dsimp [K]
        by_cases hw1 : 1 ≤ w₁ 0 ∧ w₁ 0 < (r : ℤ) + 1
        · rw [if_pos hw1]
          let sh : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := Equiv.addRight w₁
          rw [← sh.tsum_eq, ← tsum_mul_left]
          refine tsum_congr fun w' => ?_; dsimp [H, sh]
          by_cases hstop0 : stopPre m ((r + 1) - (w₁ 0).toNat) w' = 0
          · by_cases hlt : (w' + w₁) 0 < (r : ℤ) + 1
            · rw [if_pos ⟨hw1.1, hw1.2, hlt⟩, add_sub_cancel_right, hstop0, mul_zero, zero_mul, zero_mul, mul_zero]
            · rw [if_neg (fun h => hlt h.2.2), hstop0, zero_mul, mul_zero]
          · have hsupp := (stopPre_support hstop0).2.1
            have hlt : (w' + w₁) 0 < (r : ℤ) + 1 := by simp; omega
            have heq_sub : v - (w' + w₁) = (v - w₁) - w' := by ext i; simp; ring
            rw [if_pos ⟨hw1.1, hw1.2, hlt⟩, add_sub_cancel_right, heq_sub]
            ring
        · have hz : (fun w => H (w, w₁)) = fun _ => 0 := by ext w; dsimp [H]; rw [if_neg (fun h => hw1 ⟨h.1, h.2.1⟩)]
          rw [hz, tsum_zero, if_neg hw1]
      have hsw : (∑' p, H p) = ∑' w₁, ∑' w, H (w, w₁) := by
        rw [← (Equiv.prodComm (Fin 2 → ℤ) (Fin 2 → ℤ)).tsum_eq H]
        exact ((Equiv.prodComm _ _).summable_iff.mpr hH_sum).tsum_prod'
          (fun w₁ => ((Equiv.prodComm _ _).summable_iff.mpr hH_sum).comp_injective (prod_mk_inj_right w₁))
      rw [← tsum_congr hH_row, ← hH_sum.tsum_prod' (fun w => hH_sum.comp_injective (prod_mk_inj_right w)), hsw]
      exact tsum_congr hH_col
    simp_rw [hK_step]
    have hK_sum : ∀ m ∈ Finset.range r, Summable (K m) := by
      intro m _
      refine Summable.of_nonneg_of_le (fun w₁ => by
        dsimp [K]; split_ifs
        · exact mul_nonneg (holdPMF_nonneg _) (tsum_nonneg fun w' => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))
        · exact le_rfl) (fun w₁ => ?_) holdPMF_isDiscretePMF.summable
      dsimp [K]; split_ifs
      · have hs' : Summable (fun w' => stopPre m ((r + 1) - (w₁ 0).toNat) w' * holdPMF ((v - w₁) - w')) :=
          Summable.of_nonneg_of_le (fun w' => mul_nonneg (stopPre_nonneg _ _ _) (holdPMF_nonneg _))
            (fun w' => mul_le_of_le_one_left (holdPMF_nonneg _)
              ((stopPre_le_pmfConv _ _ _).trans (pmfConv_le_one holdPMF_isDiscretePMF _ _)))
            ((Equiv.subLeft (v - w₁)).summable_iff.mpr holdPMF_isDiscretePMF.summable)
        have hle1 : (∑' w', stopPre m ((r + 1) - (w₁ 0).toNat) w' * holdPMF ((v - w₁) - w')) ≤ 1 :=
          (hs'.tsum_le_tsum (fun w' => mul_le_of_le_one_left (holdPMF_nonneg _)
            ((stopPre_le_pmfConv _ _ _).trans (pmfConv_le_one holdPMF_isDiscretePMF _ _)))
            ((Equiv.subLeft (v - w₁)).summable_iff.mpr holdPMF_isDiscretePMF.summable)).trans_eq
            (((Equiv.subLeft (v - w₁)).tsum_eq holdPMF).trans holdPMF_isDiscretePMF.tsum_eq_one)
        exact mul_le_of_le_one_right (holdPMF_nonneg _) hle1
      · exact holdPMF_nonneg _
    rw [← tsum_finset_sum' (Finset.range r) hK_sum]
    refine tsum_congr fun w => ?_
    by_cases hw : 1 ≤ w 0 ∧ w 0 < (r : ℤ) + 1
    · have hK_eq : ∀ m, K m w = holdPMF w * ∑' w' : Fin 2 → ℤ,
          stopPre m ((r + 1) - (w 0).toNat) w' * holdPMF ((v - w) - w') := fun m => if_pos hw
      simp_rw [hK_eq]
      rw [if_pos hw, ← Finset.mul_sum]
      congr 1
      have hRw : ((r + 1) - (w 0).toNat : ℕ) = ((r + 1) - (w 0).toNat - 1) + 1 := by omega
      have hvw_ge : (((r + 1) - (w 0).toNat : ℕ) : ℤ) ≤ (v - w) 0 := by simp; omega
      have hstop_eq : stopAt ((r + 1) - (w 0).toNat) (v - w) =
          ∑ m ∈ Finset.range ((r + 1) - (w 0).toNat), ∑' w' : Fin 2 → ℤ,
            stopPre m ((r + 1) - (w 0).toNat) w' * holdPMF ((v - w) - w') := by
        conv_lhs => rw [hRw]; simp only [stopAt]
        rw [show (((r + 1) - (w 0).toNat - 1 : ℕ) : ℤ) + 1 = (((r + 1) - (w 0).toNat : ℕ) : ℤ) by omega,
          show (r + 1) - (w 0).toNat - 1 + 1 = (r + 1) - (w 0).toNat by omega, if_pos hvw_ge]
      rw [hstop_eq]
      have hge_zero : ∀ m : ℕ, (r + 1) - (w 0).toNat ≤ m →
          (∑' w' : Fin 2 → ℤ, stopPre m ((r + 1) - (w 0).toNat) w' * holdPMF ((v - w) - w')) = 0 := by
        intro m hm
        simp [stopPre_eq_zero_of_le hm]
      have hsub_le : (r + 1) - (w 0).toNat ≤ r := by omega
      rw [← Finset.sum_subset (Finset.range_mono hsub_le) fun m _ hm_not =>
        hge_zero m (by rw [Finset.mem_range] at hm_not; omega)]
    · have hz : ∀ m ∈ Finset.range r, K m w = 0 := fun m _ => by dsimp [K]; rw [if_neg hw]
      rw [Finset.sum_eq_zero hz, if_neg hw]
  · rw [if_neg hvR, if_neg hvR]

private theorem stopAt_support_coord1_nonneg {R : ℕ} {v : Fin 2 → ℤ} (h : stopAt R v ≠ 0) : 0 ≤ v 1 := by
  induction R with
  | zero => simp only [stopAt] at h; split_ifs at h with hv; rw [hv]; simp; contradiction
  | succ R _ =>
    simp only [stopAt] at h; split_ifs at h with hv
    · by_contra hneg
      have hz : ∑ m ∈ Finset.range (R + 1), ∑' w : Fin 2 → ℤ, stopPre m (R + 1) w * holdPMF (v - w) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        have hfun : (fun w : Fin 2 → ℤ => stopPre m (R + 1) w * holdPMF (v - w)) = fun _ => 0 := by
          ext w
          by_cases hpre : stopPre m (R + 1) w = 0
          · simp [hpre]
          · have hw1 := (stopPre_support_nonneg hpre).2
            have h0 : holdPMF (v - w) = 0 := by unfold holdPMF; rw [if_neg (fun hh => by simp at hh; omega)]
            simp [h0]
        rw [hfun, tsum_zero]
      exact h hz
    · contradiction

/-- **Exact `Pascal`–`Stop` Equivalence (`firstThreeFrom R` vs `stopAt R`):**
    Under `geomPairTupleExpect M`, stopping at the first `3` at index `j ≥ R` and conditioning on the
    remaining `M - j` steps equals the `stopAt R` expectation! -/
theorem geomPairTupleExpect_firstThreeFrom_eq_stopAt (R M : ℕ) (hR : 1 ≤ R) (F : ℕ → ℕ → List ℕ → ℝ)
    (hF0 : ∀ j L cs, 0 ≤ F j L cs) (hF1 : ∀ j L cs, F j L cs ≤ 1) :
    geomPairTupleExpect M (fun cs =>
        match firstThreeFrom R cs with
        | none => 0
        | some j => F j (cs.take j).sum (cs.drop j)) =
      ∑ j ∈ Finset.Icc R M, ∑' L : ℕ,
        stopAt R ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L) := by
  induction M using Nat.strong_induction_on generalizing R F with
  | ind M ih =>
    simp only [firstThreeFrom]
    let F' : ℕ → ℕ → List ℕ → ℝ := fun j₀ L₀ rem =>
      if R ≤ j₀ then F j₀ L₀ rem
      else match firstThreeAfter (R - j₀ - 1) rem with
        | none => 0
        | some j' => F (j' + j₀) (L₀ + (rem.take j').sum) (rem.drop j')
    have hsplit : geomPairTupleExpect M (fun cs =>
          match firstThreeAfter (R - 1) cs with
          | none => 0
          | some j => F j (cs.take j).sum (cs.drop j)) =
        geomPairTupleExpect M (fun cs =>
          match firstThreeAfter 0 cs with
          | none => 0
          | some j₀ => F' j₀ (cs.take j₀).sum (cs.drop j₀)) := by
      refine geomPairTupleExpect_congr_len M _ _ fun cs _ _ => ?_
      rw [firstThreeAfter_step_one R hR cs]
      cases hm : firstThreeAfter 0 cs with
      | none => rfl
      | some j₀ =>
        dsimp only [F']
        by_cases hRj : R ≤ j₀
        · rw [if_pos hRj, if_pos hRj]
        · rw [if_neg hRj, if_neg hRj]
          cases hm2 : firstThreeAfter (R - j₀ - 1) (cs.drop j₀) with
          | none => simp
          | some j' =>
            simp only [Option.map_some]
            have hadd_take : (cs.take (j' + j₀)).sum = (cs.take j₀).sum + ((cs.drop j₀).take j').sum := by
              rw [add_comm j' j₀, List.take_add, List.sum_append]
            have hadd_drop : cs.drop (j' + j₀) = (cs.drop j₀).drop j' := by
              rw [add_comm j' j₀, List.drop_drop]
            rw [hadd_take, hadd_drop]
    have hF'0 : ∀ j₀ L₀ rem, 0 ≤ F' j₀ L₀ rem := fun j₀ L₀ rem => by
      dsimp [F']; split_ifs
      · exact hF0 _ _ _
      · cases firstThreeAfter (R - j₀ - 1) rem with
        | none => norm_num
        | some j' => exact hF0 _ _ _
    have hF'1 : ∀ j₀ L₀ rem, F' j₀ L₀ rem ≤ 1 := fun j₀ L₀ rem => by
      dsimp [F']; split_ifs
      · exact hF1 _ _ _
      · cases firstThreeAfter (R - j₀ - 1) rem with
        | none => norm_num
        | some j' => exact hF1 _ _ _
    rw [hsplit, firstThreeAfter_zero_eq_hold M F' hF'0 hF'1]
    have hsplit_sum : (∑ j₀ ∈ Finset.Icc 1 M, ∑' L₀ : ℕ,
          holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] * geomPairTupleExpect (M - j₀) (F' j₀ L₀)) =
        (∑ j₀ ∈ Finset.Icc R M, ∑' L₀ : ℕ, holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] * geomPairTupleExpect (M - j₀) (F j₀ L₀)) +
          (∑ j₀ ∈ Finset.Ico 1 (min R (M + 1)), ∑' L₀ : ℕ, holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] *
            ∑ j' ∈ Finset.Icc (R - j₀) (M - j₀), ∑' L' : ℕ,
              stopAt (R - j₀) ![((j' : ℤ)), ((L' : ℤ))] * geomPairTupleExpect ((M - j₀) - j') (F (j' + j₀) (L₀ + L'))) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun j₀ => R ≤ j₀)]
      congr 1
      · have hf_eq : (Finset.Icc 1 M).filter (fun j₀ => R ≤ j₀) = Finset.Icc R M := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; constructor <;> intro h <;> omega
        rw [hf_eq]
        refine Finset.sum_congr rfl fun j₀ hj₀ => tsum_congr fun L₀ => ?_
        have hRj : R ≤ j₀ := (Finset.mem_Icc.mp hj₀).1
        congr 1
        exact geomPairTupleExpect_congr_len (M - j₀) _ _ fun rem _ _ => by dsimp [F']; rw [if_pos hRj]
      · have hf_eq : (Finset.Icc 1 M).filter (fun j₀ => ¬ R ≤ j₀) = Finset.Ico 1 (min R (M + 1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; constructor <;> intro h <;> omega
        rw [hf_eq]
        refine Finset.sum_congr rfl fun j₀ hj₀ => tsum_congr fun L₀ => ?_
        have hj₀_bd := Finset.mem_Ico.mp hj₀
        have hj₀1 : 1 ≤ j₀ := hj₀_bd.1
        have hj₀R : j₀ < R := lt_min_iff.mp hj₀_bd.2 |>.1
        have hj₀M : j₀ ≤ M := Nat.lt_succ_iff.mp (lt_min_iff.mp hj₀_bd.2 |>.2)
        congr 1
        have hcon : geomPairTupleExpect (M - j₀) (F' j₀ L₀) =
            geomPairTupleExpect (M - j₀) (fun rem =>
              match firstThreeFrom (R - j₀) rem with
              | none => 0
              | some j' => F (j' + j₀) (L₀ + (rem.take j').sum) (rem.drop j')) :=
          geomPairTupleExpect_congr_len (M - j₀) _ _ fun rem _ _ => by dsimp [F']; rw [if_neg (by omega)]; rfl
        rw [hcon]
        exact ih (M - j₀) (by omega) (R - j₀) (by omega) (fun j' L' rem => F (j' + j₀) (L₀ + L') rem)
          (fun _ _ _ => hF0 _ _ _) (fun _ _ _ => hF1 _ _ _)
    rw [hsplit_sum]
    have hRHS_expand : (∑ j ∈ Finset.Icc R M, ∑' L : ℕ,
          stopAt R ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L)) =
        (∑ j ∈ Finset.Icc R M, ∑' L : ℕ, holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L)) +
          ∑ j ∈ Finset.Icc R M, ∑' L : ℕ,
            (∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
              holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0) *
              geomPairTupleExpect (M - j) (F j L) := by
      have hs_j : ∀ j ∈ Finset.Icc R M,
          (∑' L : ℕ, stopAt R ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L)) =
            (∑' L : ℕ, holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L)) +
            ∑' L : ℕ, (∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
              holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0) *
              geomPairTupleExpect (M - j) (F j L) := by
        intro j hj
        have hjR : (R : ℤ) ≤ (j : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hs_rec : ∀ L : ℕ, stopAt R ![((j : ℤ)), ((L : ℤ))] =
            holdPMF ![((j : ℤ)), ((L : ℤ))] +
              ∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
                holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0 := fun L => by
          rw [stopAt_rec_hold R hR ![((j : ℤ)), ((L : ℤ))]]; simp [hjR]
        have hs1 : Summable (fun L : ℕ => holdPMF ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L)) :=
          Summable.of_nonneg_of_le (fun L => mul_nonneg (holdPMF_nonneg _) (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _))
            (fun L => mul_le_of_le_one_right (holdPMF_nonneg _)
              (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩))
            (holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd (j : ℤ)))
        have hs_stop : Summable (fun L : ℕ => stopAt R ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L)) :=
          Summable.of_nonneg_of_le (fun L => mul_nonneg (stopAt_nonneg _ _) (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _))
            (fun L => mul_le_of_le_one_right (stopAt_nonneg _ _)
              (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩))
            ((stopAt_isDiscretePMF R).summable.comp_injective (vec2_inj_snd (j : ℤ)))
        have hs2 : Summable (fun L : ℕ =>
            (∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
              holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0) *
              geomPairTupleExpect (M - j) (F j L)) := by
          have hle_st : ∀ L : ℕ,
              (∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
                holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0) *
                geomPairTupleExpect (M - j) (F j L) ≤
              stopAt R ![((j : ℤ)), ((L : ℤ))] * geomPairTupleExpect (M - j) (F j L) := fun L => by
            refine mul_le_mul_of_nonneg_right ?_ (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _)
            rw [hs_rec L]; linarith [holdPMF_nonneg ![((j : ℤ)), ((L : ℤ))]]
          exact Summable.of_nonneg_of_le (fun L => mul_nonneg (tsum_nonneg fun w => by
              split_ifs; exact mul_nonneg (holdPMF_nonneg _) (stopAt_nonneg _ _); exact le_rfl)
            (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _)) hle_st hs_stop
        simp_rw [hs_rec, add_mul]
        exact hs1.tsum_add hs2
      rw [Finset.sum_congr rfl hs_j, Finset.sum_add_distrib]
    rw [hRHS_expand]
    congr 1
    -- For each `j₀ ∈ Ico 1 (min R (M + 1))` and `j ∈ Icc R M`, match the `L`-`L₀` convolution directly via `tsum_prod'`!
    let term : ℕ → ℕ → ℕ → ℕ → ℝ := fun j₀ L₀ j L' =>
      holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] *
        (stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L' : ℤ))] * geomPairTupleExpect (M - j) (F j (L₀ + L')))
    have hterm_nn : ∀ j₀ L₀ j L', 0 ≤ term j₀ L₀ j L' := fun j₀ L₀ j L' =>
      mul_nonneg (holdPMF_nonneg _) (mul_nonneg (stopAt_nonneg _ _) (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _))
    have hterm_sum_L' : ∀ j₀ L₀ j, Summable (fun L' : ℕ => term j₀ L₀ j L') := by
      intro j₀ L₀ j
      refine Summable.of_nonneg_of_le (fun L' => hterm_nn j₀ L₀ j L') (fun L' => ?_)
        (((stopAt_isDiscretePMF (R - j₀)).summable.comp_injective (vec2_inj_snd ((j - j₀ : ℕ) : ℤ))).mul_left
          (holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))]))
      dsimp [term]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (stopAt_nonneg _ _)
        (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩)) (holdPMF_nonneg _)
    have hterm_sum_L₀ : ∀ j₀ j, Summable (fun L₀ : ℕ => ∑' L' : ℕ, term j₀ L₀ j L') := by
      intro j₀ j
      refine Summable.of_nonneg_of_le (fun L₀ => tsum_nonneg fun L' => hterm_nn j₀ L₀ j L') (fun L₀ => ?_)
        ((holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd (j₀ : ℤ))).mul_right 1)
      have hs1 : ∑' L' : ℕ, stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L' : ℤ))] * geomPairTupleExpect (M - j) (F j (L₀ + L')) ≤ 1 := by
        have hcomp : Summable (fun L' : ℕ => stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L' : ℤ))]) :=
          (stopAt_isDiscretePMF (R - j₀)).summable.comp_injective (vec2_inj_snd ((j - j₀ : ℕ) : ℤ))
        have hle1 : (∑' L' : ℕ, stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L' : ℤ))]) ≤ ∑' v, stopAt (R - j₀) v :=
          tsum_comp_le_of_nonneg' (stopAt_nonneg _) (stopAt_isDiscretePMF (R - j₀)).summable
            (vec2_inj_snd ((j - j₀ : ℕ) : ℤ))
        refine le_trans (Summable.of_nonneg_of_le (fun L' => mul_nonneg (stopAt_nonneg _ _)
            (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _))
            (fun L' => mul_le_of_le_one_right (stopAt_nonneg _ _)
              (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩)) hcomp |>.tsum_le_tsum
            (fun L' => mul_le_of_le_one_right (stopAt_nonneg _ _)
              (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩)) hcomp) ?_
        exact hle1.trans_eq (stopAt_isDiscretePMF (R - j₀)).tsum_eq_one
      rw [show (fun L' : ℕ => term j₀ L₀ j L') = fun L' : ℕ => holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] *
          (stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L' : ℤ))] * geomPairTupleExpect (M - j) (F j (L₀ + L'))) by ext; rfl]
      rw [tsum_mul_left, mul_one]
      exact mul_le_of_le_one_right (holdPMF_nonneg _) hs1
    -- Express RHS over `(j, j₀, L, L₀)` and shift `L = L₀ + L'`!
    have hRHS_j : ∀ j ∈ Finset.Icc R M,
        (∑' L : ℕ, (∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
            holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0) *
            geomPairTupleExpect (M - j) (F j L)) =
        ∑ j₀ ∈ Finset.Ico 1 (min R (M + 1)), ∑' L₀ : ℕ, ∑' L' : ℕ, term j₀ L₀ j L' := by
      intro j hj
      have hjR : R ≤ j := (Finset.mem_Icc.mp hj).1
      have hjM : j ≤ M := (Finset.mem_Icc.mp hj).2
      have hmin : min R (M + 1) = R := min_eq_left (by omega)
      rw [hmin]
      have hterm_w : ∀ L : ℕ,
          (∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
            holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0) =
          ∑ j₀ ∈ Finset.Ico 1 R, ∑' L₀ : ℕ, holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] *
            if L₀ ≤ L then stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L - L₀ : ℕ) : ℤ)] else 0 := by
        intro L
        rw [tsum_hold_fib_eq _ fun w hw => by
          split_ifs with hw0
          · have h0 : holdPMF w = 0 := by unfold holdPMF; rw [if_neg hw]
            rw [h0, zero_mul]
          · rfl]
        have hs_fib : Summable (fun p : ℕ × ℕ =>
            if 1 ≤ (p.1 : ℤ) + 1 ∧ (p.1 : ℤ) + 1 < (R : ℤ) then
              holdPMF ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] *
                stopAt (R - (((p.1 : ℤ) + 1)).toNat) (![((j : ℤ)), ((L : ℤ))] - ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)])
            else 0) :=
          Summable.of_nonneg_of_le
            (fun p => by
              by_cases hp : 1 ≤ (p.1 : ℤ) + 1 ∧ (p.1 : ℤ) + 1 < (R : ℤ)
              · rw [if_pos hp]; exact mul_nonneg (holdPMF_nonneg _) (stopAt_nonneg _ _)
              · rw [if_neg hp])
            (fun p => by
              by_cases hp : 1 ≤ (p.1 : ℤ) + 1 ∧ (p.1 : ℤ) + 1 < (R : ℤ)
              · rw [if_pos hp]
                exact mul_le_of_le_one_right (holdPMF_nonneg _) (isDiscretePMF_le_one (stopAt_isDiscretePMF _) _)
              · rw [if_neg hp]; exact holdPMF_nonneg _)
            (summable_hold_fib holdPMF_isDiscretePMF.summable)
        have hcongr_fib : (∑' p : ℕ × ℕ,
            if 1 ≤ ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] 0 ∧ ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] 0 < (R : ℤ) then
              holdPMF ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] *
                stopAt (R - (![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] 0).toNat) (![((j : ℤ)), ((L : ℤ))] - ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)])
            else 0) =
            ∑' p : ℕ × ℕ,
              if 1 ≤ (p.1 : ℤ) + 1 ∧ (p.1 : ℤ) + 1 < (R : ℤ) then
                holdPMF ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] *
                  stopAt (R - ((p.1 : ℤ) + 1).toNat) (![((j : ℤ)), ((L : ℤ))] - ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)])
              else 0 := tsum_congr fun p => by
          by_cases hp : 1 ≤ (p.1 : ℤ) + 1 ∧ (p.1 : ℤ) + 1 < (R : ℤ)
          · rw [if_pos (by simpa using hp), if_pos hp]; simp only [Matrix.cons_val_zero]
          · rw [if_neg (by simpa using hp), if_neg hp]
        rw [hcongr_fib, hs_fib.tsum_prod' fun p => hs_fib.comp_injective (i := Prod.mk p) (fun _ _ h => (Prod.mk.inj h).2)]
        rw [tsum_eq_sum (s := Finset.range (R - 1)) fun a ha => by
          have ha' : ¬ ((a : ℤ) + 1 < (R : ℤ)) := by simp only [Finset.mem_range] at ha; omega
          rw [tsum_congr fun c => if_neg (fun h => ha' h.2), tsum_zero]]
        refine Finset.sum_bij (fun a _ => a + 1) (fun a ha => Finset.mem_Ico.mpr (by have := Finset.mem_range.mp ha; omega))
          (fun _ _ _ _ h => by omega) (fun j₀ hj₀ => by have ⟨h1, h2⟩ := Finset.mem_Ico.mp hj₀; exact ⟨j₀ - 1, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun a ha => ?_)
        have haR : 1 ≤ (a : ℤ) + 1 ∧ (a : ℤ) + 1 < (R : ℤ) := by have := Finset.mem_range.mp ha; omega
        simp only [haR, and_self, ↓reduceIte, show ((a : ℤ) + 1).toNat = a + 1 by omega]
        have hs_p2 : Summable (fun L₀ : ℕ => holdPMF ![((a + 1 : ℕ) : ℤ), ((L₀ : ℤ))] *
            if L₀ ≤ L then stopAt (R - (a + 1)) ![((j - (a + 1) : ℕ) : ℤ), ((L - L₀ : ℕ) : ℤ)] else 0) :=
          Summable.of_nonneg_of_le (fun L₀ => by split_ifs; exact mul_nonneg (holdPMF_nonneg _) (stopAt_nonneg _ _); exact mul_nonneg (holdPMF_nonneg _) le_rfl)
            (fun L₀ => by split_ifs; exact mul_le_of_le_one_right (holdPMF_nonneg _) (isDiscretePMF_le_one (stopAt_isDiscretePMF _) _); exact mul_le_of_le_one_right (holdPMF_nonneg _) zero_le_one)
            (holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd ((a + 1 : ℕ) : ℤ)))
        have hsub3 := ((hasSum_nat_add_iff' 3).mpr hs_p2.hasSum).tsum_eq
        have h0_lt3 : (∑ i ∈ Finset.range 3, holdPMF ![((a + 1 : ℕ) : ℤ), ((i : ℕ) : ℤ)] *
            (if i ≤ L then stopAt (R - (a + 1)) ![((j - (a + 1) : ℕ) : ℤ), ((L - i : ℕ) : ℤ)] else 0)) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hi3 : i < 3 := Finset.mem_range.mp hi
            have h0' : holdPMF ![((a + 1 : ℕ) : ℤ), ((i : ℕ) : ℤ)] = 0 := by
              unfold holdPMF; rw [if_neg (fun h => by simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h; omega)]
            rw [h0', zero_mul]
        rw [h0_lt3, sub_zero] at hsub3
        rw [← hsub3]
        refine tsum_congr fun p2 => ?_
        have hvec_eq : (![((j : ℤ)), ((L : ℤ))] - ![((a : ℤ) + 1), ((p2 : ℤ) + 3)]) =
            ![((j - (a + 1) : ℕ) : ℤ), (L : ℤ) - ((p2 + 3 : ℕ) : ℤ)] := by
          ext idx; fin_cases idx <;> simp <;> omega
        rw [hvec_eq, show ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) by push_cast; rfl,
          show ((p2 : ℤ) + 3) = ((p2 + 3 : ℕ) : ℤ) by push_cast; rfl]
        by_cases hL : p2 + 3 ≤ L
        · rw [if_pos (by omega), show (L : ℤ) - ((p2 + 3 : ℕ) : ℤ) = ((L - (p2 + 3) : ℕ) : ℤ) by omega]
        · rw [if_neg (by omega), mul_zero]
          have hstop_neg : stopAt (R - (a + 1)) ![((j - (a + 1) : ℕ) : ℤ), (L : ℤ) - ((p2 + 3 : ℕ) : ℤ)] = 0 := by
            by_contra hne
            have h1 := stopAt_support_coord1_nonneg hne
            simp at h1; omega
          rw [hstop_neg, mul_zero]
      have hsumm_j0 : ∀ L : ℕ, ∀ j₀ ∈ Finset.Ico 1 R, Summable (fun L₀ : ℕ =>
          (holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] *
            if L₀ ≤ L then stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L - L₀ : ℕ) : ℤ)] else 0) *
          geomPairTupleExpect (M - j) (F j L)) := by
        intro L j₀ _
        have hstop_ite_nn : ∀ L₀ : ℕ, 0 ≤ (if L₀ ≤ L then
            stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L - L₀ : ℕ) : ℤ)] else 0) := fun L₀ => by
          by_cases hL : L₀ ≤ L
          · rw [if_pos hL]; exact stopAt_nonneg _ _
          · rw [if_neg hL]
        have hstop_ite_le1 : ∀ L₀ : ℕ, (if L₀ ≤ L then
            stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L - L₀ : ℕ) : ℤ)] else 0) ≤ 1 := fun L₀ => by
          by_cases hL : L₀ ≤ L
          · rw [if_pos hL]; exact isDiscretePMF_le_one (stopAt_isDiscretePMF _) _
          · rw [if_neg hL]; exact zero_le_one
        exact Summable.of_nonneg_of_le
          (fun L₀ => mul_nonneg (mul_nonneg (holdPMF_nonneg _) (hstop_ite_nn L₀))
            (geomPairTupleExpect_nonneg fun _ _ _ => hF0 _ _ _))
          (fun L₀ => mul_le_of_le_one_right (mul_nonneg (holdPMF_nonneg _) (hstop_ite_nn L₀))
            (geomPairTupleExpect_le_const _ 1 zero_le_one _ fun _ _ _ => ⟨hF0 _ _ _, hF1 _ _ _⟩))
          (Summable.of_nonneg_of_le
            (fun L₀ => mul_nonneg (holdPMF_nonneg _) (hstop_ite_nn L₀))
            (fun L₀ => mul_le_of_le_one_right (holdPMF_nonneg _) (hstop_ite_le1 L₀))
            (holdPMF_isDiscretePMF.summable.comp_injective (vec2_inj_snd (j₀ : ℤ))))
      have hpull_L : ∀ L : ℕ,
          (∑' w : Fin 2 → ℤ, if 1 ≤ w 0 ∧ w 0 < (R : ℤ) then
            holdPMF w * stopAt (R - (w 0).toNat) (![((j : ℤ)), ((L : ℤ))] - w) else 0) *
            geomPairTupleExpect (M - j) (F j L) =
          ∑ j₀ ∈ Finset.Ico 1 R, ∑' L₀ : ℕ,
            if L₀ ≤ L then term j₀ L₀ j (L - L₀) else 0 := by
        intro L
        rw [hterm_w L, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₀ _ => ?_
        rw [← tsum_mul_right]
        refine tsum_congr fun L₀ => ?_
        dsimp [term]
        by_cases hL : L₀ ≤ L
        · rw [if_pos hL, if_pos hL, show L₀ + (L - L₀) = L by omega]; ring
        · rw [if_neg hL, if_neg hL, mul_zero, zero_mul]
      -- For each `j₀ ∈ Ico 1 R`, form `T₂ (L₀, L) = if L₀ ≤ L then term j₀ L₀ j (L - L₀) else 0`
      have hconv_j₀ : ∀ j₀ ∈ Finset.Ico 1 R,
          Summable (fun p : ℕ × ℕ => if p.1 ≤ p.2 then term j₀ p.1 j (p.2 - p.1) else 0) ∧
          (∑' L : ℕ, ∑' L₀ : ℕ, if L₀ ≤ L then term j₀ L₀ j (L - L₀) else 0) =
            ∑' L₀ : ℕ, ∑' L' : ℕ, term j₀ L₀ j L' := by
        intro j₀ _
        let T₂ : ℕ × ℕ → ℝ := fun p => if p.1 ≤ p.2 then term j₀ p.1 j (p.2 - p.1) else 0
        have hT₂_nn : ∀ p, 0 ≤ T₂ p := fun p => by dsimp [T₂]; split_ifs; exact hterm_nn _ _ _ _; exact le_rfl
        have hrow_L₀ : ∀ L₀ : ℕ, HasSum (fun L : ℕ => T₂ (L₀, L)) (∑' L' : ℕ, term j₀ L₀ j L') := by
          intro L₀
          rw [← hasSum_nat_add_iff' L₀]
          have h0 : ∑ i ∈ Finset.range L₀, T₂ (L₀, i) = 0 := Finset.sum_eq_zero fun i hi => by
            have : ¬ L₀ ≤ i := by have := Finset.mem_range.mp hi; omega
            dsimp [T₂]; rw [if_neg this]
          rw [h0, sub_zero]
          have hfn : (fun L' : ℕ => T₂ (L₀, L' + L₀)) = fun L' => term j₀ L₀ j L' := by
            ext L'; dsimp [T₂]; rw [if_pos (by omega), Nat.add_sub_cancel]
          rw [hfn]
          exact (hterm_sum_L' j₀ L₀ j).hasSum
        have hprod_T₂ : Summable T₂ := (summable_prod_of_nonneg hT₂_nn).mpr
          ⟨fun L₀ => (hrow_L₀ L₀).summable, by simpa [fun L₀ => (hrow_L₀ L₀).tsum_eq] using hterm_sum_L₀ j₀ j⟩
        refine ⟨hprod_T₂, ?_⟩
        have hswap1 := ((Equiv.prodComm _ _).summable_iff.mpr hprod_T₂).tsum_prod'
          fun L => ((Equiv.prodComm _ _).summable_iff.mpr hprod_T₂).comp_injective fun _ _ h => (Prod.mk.inj h).2
        have hswap2 := hprod_T₂.tsum_prod' fun L₀ => (hrow_L₀ L₀).summable
        calc (∑' L : ℕ, ∑' L₀ : ℕ, T₂ (L₀, L))
            = ∑' q : ℕ × ℕ, T₂ q.swap := hswap1.symm
          _ = ∑' p : ℕ × ℕ, T₂ p := (Equiv.prodComm ℕ ℕ).tsum_eq T₂
          _ = ∑' L₀ : ℕ, ∑' L : ℕ, T₂ (L₀, L) := hswap2
          _ = ∑' L₀ : ℕ, ∑' L' : ℕ, term j₀ L₀ j L' := tsum_congr fun L₀ => (hrow_L₀ L₀).tsum_eq
      have hs_outer_L : ∀ j₀ ∈ Finset.Ico 1 R,
          Summable (fun L : ℕ => ∑' L₀ : ℕ, if L₀ ≤ L then term j₀ L₀ j (L - L₀) else 0) := by
        intro j₀ hj₀
        have hs_swap : Summable (fun p : ℕ × ℕ => if p.2 ≤ p.1 then term j₀ p.2 j (p.1 - p.2) else 0) :=
          ((Equiv.prodComm ℕ ℕ).summable_iff.mpr (hconv_j₀ j₀ hj₀).1).congr fun _ => rfl
        exact ((summable_prod_of_nonneg fun p : ℕ × ℕ => by
          dsimp; split_ifs; exact hterm_nn _ _ _ _; exact le_rfl).mp hs_swap).2
      rw [tsum_congr hpull_L, tsum_finset_sum' (Finset.Ico 1 R) hs_outer_L]
      exact Finset.sum_congr rfl fun j₀ hj₀ => (hconv_j₀ j₀ hj₀).2
    rw [Finset.sum_congr rfl hRHS_j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₀ hj₀ => ?_
    have hj₀R : j₀ < R := lt_min_iff.mp (Finset.mem_Ico.mp hj₀).2 |>.1
    have hj₀M : j₀ ≤ M := Nat.lt_succ_iff.mp (lt_min_iff.mp (Finset.mem_Ico.mp hj₀).2 |>.2)
    have hsum_L₀ : ∀ j ∈ Finset.Icc R M, Summable (fun L₀ : ℕ => ∑' L' : ℕ, term j₀ L₀ j L') :=
      fun j _ => hterm_sum_L₀ j₀ j
    rw [← tsum_finset_sum' (Finset.Icc R M) hsum_L₀]
    refine tsum_congr fun L₀ => ?_
    have heq_f : ∀ j ∈ Finset.Icc R M, (∑' L' : ℕ, term j₀ L₀ j L') =
        holdPMF ![((j₀ : ℤ)), ((L₀ : ℤ))] * ∑' L' : ℕ,
          stopAt (R - j₀) ![((j - j₀ : ℕ) : ℤ), ((L' : ℤ))] * geomPairTupleExpect (M - j) (F j (L₀ + L')) := by
      intro j _; dsimp [term]; rw [← tsum_mul_left]
    rw [Finset.sum_congr rfl heq_f, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun j' _ => j' + j₀)
      (fun j' hj' => by have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj'; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a _ b _ h => by omega)
      (fun j hj => by have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj; exact ⟨j - j₀, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j' hj' => by
        have := Finset.mem_Icc.mp hj'
        rw [show j' + j₀ - j₀ = j' by omega, show M - (j' + j₀) = M - j₀ - j' by omega])

private theorem taoQ_le_sup_base (n J s r : ℕ) (hs : s ≤ r) (ξ : ZMod (3 ^ n)) :
    ∀ k l' : ℕ, taoQ n ξ J ((r - s) + k) l' ≤ sSup (Set.range (taoQ n ξ J (r - s))) := by
  let M : ℝ := sSup (Set.range (taoQ n ξ J (r - s)))
  have hbdd : BddAbove (Set.range (taoQ n ξ J (r - s))) := ⟨1, fun _ ⟨l', hl'⟩ => hl' ▸ (taoQ_bounds _ _ _ _ _).2⟩
  have hM0 : 0 ≤ M := le_trans (taoQ_bounds _ _ _ _ 0).1 (le_csSup hbdd ⟨0, rfl⟩)
  have hM1 : M ≤ 1 := csSup_le (Set.range_nonempty _) fun _ ⟨l', hl'⟩ => hl' ▸ (taoQ_bounds _ _ _ _ _).2
  intro k
  induction k with
  | zero => intro l'; exact le_csSup hbdd ⟨l', rfl⟩
  | @succ k ih =>
    intro l'
    rw [show (r - s) + (k + 1) = ((r - s) + k) + 1 by omega]
    unfold taoQ
    have hle : geomPairExpect (fun b =>
          geomPairFactor n (n - 2 * (J - ((r - s) + k + 1))) l' b ξ * taoQ n ξ J ((r - s) + k) (l' + b)) ≤
        geomPairExpect (fun _ => M) := by
      refine geomPairExpect_mono_of_bd M
        (fun b _ => mul_nonneg (geomPairFactor_nonneg _ _ _ _ _) (taoQ_bounds _ _ _ _ _).1)
        (fun b _ => ?_) (fun _ _ => le_rfl)
      have hb1 := geomPairFactor_le_one n (n - 2 * (J - ((r - s) + k + 1))) l' b ξ
      have hb0 := geomPairFactor_nonneg n (n - 2 * (J - ((r - s) + k + 1))) l' b ξ
      have hq0 := (taoQ_bounds n ξ J ((r - s) + k) (l' + b)).1
      exact (mul_le_mul hb1 (ih (l' + b)) hq0 zero_le_one).trans_eq (one_mul _)
    exact hle.trans_eq (geomPairExpect_const' M)

private theorem geomPairExpect_white_step_scaled {M r_rem : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hr0 : 0 ≤ r_rem) (hr1 : r_rem ≤ 1)
    {n k L : ℕ} (hk13 : 13 ≤ k) (hk : k ≤ n) (ξ : ZMod (3 ^ n))
    (hw : (3 : ℤ) ^ (k - 12) ≤ |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 2)))|)
    (rest ind : ℕ → ℝ)
    (hrest_bd : ∀ c, 2 ≤ c → 0 ≤ rest c ∧ rest c ≤ M)
    (hind_bd : ∀ c, 2 ≤ c → 0 ≤ ind c ∧ ind c ≤ M)
    (hrec : ∀ s : ℕ, rest (s + 2) ≤ r_rem + ind (s + 2)) :
    geomPairExpect (fun c => geomPairFactor n k L c ξ * rest c) ≤ whiteBeta * r_rem + geomPairExpect ind := by
  have hrw1 : geomPairExpect (fun c => geomPairFactor n k L c ξ * rest c) ≤
      geomPairExpect (fun c => (if c = 3 then whiteRho * r_rem else r_rem) + ind c) := by
    refine geomPairExpect_mono_of_bd (1 + M)
      (fun c _ => mul_nonneg (geomPairFactor_nonneg _ _ _ _ _) (hrest_bd c (by omega)).1)
      (fun c hc => ?_)
      (fun c hc => by
        have hindM := (hind_bd c hc).2
        split_ifs
        · have : whiteRho * r_rem ≤ 1 := mul_le_one₀ whiteRho_pos_lt_one.2.le hr0 hr1
          linarith
        · linarith)
    have hr := hrec (c - 2)
    rw [show c - 2 + 2 = c by omega] at hr
    have hf0 := geomPairFactor_nonneg n k L c ξ
    have hf1 := geomPairFactor_le_one n k L c ξ
    split_ifs with hc3
    · subst hc3
      have hrho := geomPairFactor_white_three_le hk13 hk ξ hw
      have hmul1 : geomPairFactor n k L 3 ξ * rest 3 ≤
          geomPairFactor n k L 3 ξ * r_rem + geomPairFactor n k L 3 ξ * ind 3 := by
        nlinarith [hf0]
      have hmul2 : geomPairFactor n k L 3 ξ * r_rem ≤ whiteRho * r_rem :=
        mul_le_mul_of_nonneg_right hrho hr0
      have hmul3 : geomPairFactor n k L 3 ξ * ind 3 ≤ ind 3 :=
        mul_le_of_le_one_left (hind_bd 3 hc).1 hf1
      linarith
    · exact (mul_le_of_le_one_left (hrest_bd c hc).1 hf1).trans hr
  refine le_trans hrw1 ?_
  rw [geomPairExpect_add_of_bd (max 1 M)
    (fun c _ => ⟨by split_ifs; exact mul_nonneg whiteRho_pos_lt_one.1.le hr0; exact hr0,
      by split_ifs; exact le_trans (mul_le_one₀ whiteRho_pos_lt_one.2.le hr0 hr1) (le_max_left _ _); exact le_trans hr1 (le_max_left _ _)⟩)
    (fun c hc => ⟨(hind_bd c hc).1, le_trans (hind_bd c hc).2 (le_max_right _ _)⟩)]
  have hconst_eq : geomPairExpect (fun c => if c = 3 then whiteRho * r_rem else r_rem) = whiteBeta * r_rem := by
    rw [geomPairExpect_eq_pascal_tsum]
    have hfn : (fun b : ℕ => pascalW b * (if b = 3 then whiteRho * r_rem else r_rem)) =
        fun b => (pascalW b * r_rem) - if b = 3 then (1 / 4 : ℝ) * (1 - whiteRho) * r_rem else 0 := by
      ext b; split_ifs with hb
      · subst hb; rw [pascalW_three]; ring
      · ring
    rw [hfn]
    have hs1 : HasSum (fun b => pascalW b * r_rem) r_rem := by
      simpa [mul_one] using hasSum_pascalW.mul_right r_rem
    have hs2 : HasSum (fun b : ℕ => if b = 3 then (1 / 4 : ℝ) * (1 - whiteRho) * r_rem else 0)
        ((1 / 4 : ℝ) * (1 - whiteRho) * r_rem) := hasSum_ite_eq 3 _
    rw [(hs1.sub hs2).tsum_eq]
    have hwb : whiteBeta = 1 - (1 / 4 : ℝ) * (1 - whiteRho) := by unfold whiteBeta; ring
    rw [hwb]; ring
  rw [hconst_eq]

/-- Unrolling `taoQ` by `s` steps into `geomPairTupleExpect s` bounding `whiteCount < R₀`. -/
theorem taoQ_le_pair_expect_tail (n J s r l R₀ : ℕ) (hs : s ≤ r) (hrJ : r ≤ J) (hJn : 2 * J ≤ n)
    (ξ : ZMod (3 ^ n)) :
    taoQ n ξ J r l ≤
      whiteBeta ^ R₀ * sSup (Set.range (taoQ n ξ J (r - s))) +
        geomPairTupleExpect s (fun cs =>
          if whiteCount n (2 * (J - r)) l ξ cs < R₀ then sSup (Set.range (taoQ n ξ J (r - s))) else 0) := by
  let M : ℝ := sSup (Set.range (taoQ n ξ J (r - s)))
  have hbdd : BddAbove (Set.range (taoQ n ξ J (r - s))) := ⟨1, fun _ ⟨l', hl'⟩ => hl' ▸ (taoQ_bounds _ _ _ _ _).2⟩
  have hM0 : 0 ≤ M := le_trans (taoQ_bounds _ _ _ _ 0).1 (le_csSup hbdd ⟨0, rfl⟩)
  have hM1 : M ≤ 1 := csSup_le (Set.range_nonempty _) fun _ ⟨l', hl'⟩ => hl' ▸ (taoQ_bounds _ _ _ _ _).2
  have hgen : ∀ (k_rem : ℕ) (l' R' : ℕ) (hk : k_rem ≤ s),
      taoQ n ξ J ((r - s) + k_rem) l' ≤
        M * whiteBeta ^ R' +
          M * geomPairTupleExpect k_rem (fun cs =>
            if whiteCount n (2 * (J - ((r - s) + k_rem))) l' ξ cs < R' then (1 : ℝ) else 0) := by
    intro k_rem
    induction k_rem with
    | zero =>
      intro l' R' _
      simp only [Nat.add_zero, geomPairTupleExpect, whiteCount]
      have hleM : taoQ n ξ J (r - s) l' ≤ M := le_csSup hbdd ⟨l', rfl⟩
      cases R' with
      | zero =>
        simp only [pow_zero, mul_one]
        have hleM : taoQ n ξ J (r - s) l' ≤ M := le_csSup hbdd ⟨l', rfl⟩
        simp only [Nat.not_lt_zero, ↓reduceIte, mul_zero, add_zero]
        exact hleM
      | succ R'' =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, mul_one]
        have hpos : 0 ≤ M * whiteBeta ^ (R'' + 1) := mul_nonneg hM0 (pow_nonneg whiteBeta_pos_lt_one.1.le _)
        linarith
    | @succ k ih =>
      intro l' R' hk
      cases R' with
      | zero =>
        simp only [pow_zero, mul_one]
        have hleM : taoQ n ξ J (r - s + (k + 1)) l' ≤ M := taoQ_le_sup_base n J s r hs ξ (k + 1) l'
        have hnn : 0 ≤ M * geomPairTupleExpect (k + 1) (fun cs =>
            if whiteCount n (2 * (J - ((r - s) + (k + 1)))) l' ξ cs < 0 then (1 : ℝ) else 0) :=
          mul_nonneg hM0 (geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
        linarith
      | @succ R'' =>
        have hr_cur : (r - s) + (k + 1) = ((r - s) + k) + 1 := by omega
        let t_cur : ℕ := 2 * (J - ((r - s) + (k + 1)))
        have hsub : (r - s) + k + 1 = (r - s) + (k + 1) := by omega
        have hrec_eq : taoQ n ξ J ((r - s) + (k + 1)) l' =
            geomPairExpect (fun b => geomPairFactor n (n - t_cur) l' b ξ * taoQ n ξ J ((r - s) + k) (l' + b)) := by
          conv_lhs => rw [hr_cur]; unfold taoQ
          dsimp [t_cur]
          simp only [hsub]
        rw [hrec_eq]
        let rest : ℕ → ℝ := fun b => taoQ n ξ J ((r - s) + k) (l' + b)
        let ind : ℕ → ℝ := fun b => M * geomPairTupleExpect k (fun cs =>
          if whiteCount n t_cur l' ξ (b :: cs) < R'' + 1 then (1 : ℝ) else 0)
        have hrest_bd : ∀ b, 2 ≤ b → 0 ≤ rest b ∧ rest b ≤ M := fun b _ =>
          ⟨(taoQ_bounds _ _ _ _ _).1, taoQ_le_sup_base n J s r hs ξ k (l' + b)⟩
        have hind_bd : ∀ b, 2 ≤ b → 0 ≤ ind b ∧ ind b ≤ M := fun b _ =>
          ⟨mul_nonneg hM0 (geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num),
           mul_le_of_le_one_right hM0 (geomPairTupleExpect_le_const k 1 zero_le_one _ fun _ _ _ => by split_ifs <;> norm_num)⟩
        have hind_exp : M * geomPairTupleExpect (k + 1) (fun cs =>
              if whiteCount n t_cur l' ξ cs < R'' + 1 then (1 : ℝ) else 0) =
            geomPairExpect ind := by
          simp only [geomPairTupleExpect]
          rw [← geomPairExpect_mul_left]
        rw [hind_exp]
        have hsub_t : t_cur + 2 = 2 * (J - ((r - s) + k)) := by dsimp [t_cur]; omega
        by_cases hw : isWhite n (n - t_cur) (l' + 2) ξ
        · refine le_trans (geomPairExpect_white_step_scaled hM0 hM1
              (mul_nonneg hM0 (pow_nonneg whiteBeta_pos_lt_one.1.le R''))
              (mul_le_of_le_one_right hM0 (pow_le_one₀ whiteBeta_pos_lt_one.1.le whiteBeta_pos_lt_one.2.le) |>.trans hM1)
              hw.2.1 hw.1 ξ hw.2.2 rest ind hrest_bd hind_bd fun u => ?_)
            (le_of_eq (by rw [pow_succ']; ring))
          have hstep := ih (l' + (u + 2)) R'' (by omega)
          rw [← hsub_t] at hstep
          have hwc : ∀ cs : List ℕ,
              (if whiteCount n (t_cur + 2) (l' + (u + 2)) ξ cs < R'' then (1 : ℝ) else 0) =
                (if whiteCount n t_cur l' ξ ((u + 2) :: cs) < R'' + 1 then (1 : ℝ) else 0) := fun cs => by
            simp only [whiteCount, if_pos hw]
            by_cases hc : whiteCount n (t_cur + 2) (l' + (u + 2)) ξ cs < R''
            · rw [if_pos hc, if_pos (by omega)]
            · rw [if_neg hc, if_neg (by omega)]
          have hcon : geomPairTupleExpect k (fun cs => if whiteCount n (t_cur + 2) (l' + (u + 2)) ξ cs < R'' then (1 : ℝ) else 0) =
              geomPairTupleExpect k (fun cs => if whiteCount n t_cur l' ξ ((u + 2) :: cs) < R'' + 1 then (1 : ℝ) else 0) :=
            geomPairTupleExpect_congr_len k _ _ fun cs _ _ => hwc cs
          rwa [hcon] at hstep
        · have hstep_mono : geomPairExpect (fun b => geomPairFactor n (n - t_cur) l' b ξ * rest b) ≤
              geomPairExpect (fun b => M * whiteBeta ^ (R'' + 1) + ind b) := by
            refine geomPairExpect_mono_of_bd (1 + M)
              (fun b _ => mul_nonneg (geomPairFactor_nonneg _ _ _ _ _) (hrest_bd b (by omega)).1)
              (fun b hb => ?_)
              (fun b hb => by
                have hleM : M * whiteBeta ^ (R'' + 1) ≤ 1 :=
                  (mul_le_of_le_one_right hM0 (pow_le_one₀ whiteBeta_pos_lt_one.1.le whiteBeta_pos_lt_one.2.le)).trans hM1
                linarith [(hind_bd b hb).2])
            have hstep := ih (l' + b) (R'' + 1) (by omega)
            rw [← hsub_t] at hstep
            have hwc : ∀ cs : List ℕ,
                (if whiteCount n (t_cur + 2) (l' + b) ξ cs < R'' + 1 then (1 : ℝ) else 0) =
                  (if whiteCount n t_cur l' ξ (b :: cs) < R'' + 1 then (1 : ℝ) else 0) := fun cs => by
              simp only [whiteCount, if_neg hw, zero_add]
            have hcon : geomPairTupleExpect k (fun cs => if whiteCount n (t_cur + 2) (l' + b) ξ cs < R'' + 1 then (1 : ℝ) else 0) =
                geomPairTupleExpect k (fun cs => if whiteCount n t_cur l' ξ (b :: cs) < R'' + 1 then (1 : ℝ) else 0) :=
              geomPairTupleExpect_congr_len k _ _ fun cs _ _ => hwc cs
            rw [hcon] at hstep
            calc geomPairFactor n (n - t_cur) l' b ξ * rest b
                ≤ 1 * rest b := mul_le_mul_of_nonneg_right (geomPairFactor_le_one _ _ _ _ _) (hrest_bd b hb).1
              _ = rest b := one_mul _
              _ ≤ M * whiteBeta ^ (R'' + 1) + ind b := hstep
          refine le_trans hstep_mono ?_
          rw [geomPairExpect_add_of_bd (max 1 M)
            (fun _ _ => ⟨mul_nonneg hM0 (pow_nonneg whiteBeta_pos_lt_one.1.le _),
              le_trans (mul_le_one₀ hM1 (pow_nonneg whiteBeta_pos_lt_one.1.le _)
                (pow_le_one₀ whiteBeta_pos_lt_one.1.le whiteBeta_pos_lt_one.2.le)) (le_max_left _ _)⟩)
            (fun b hb => ⟨(hind_bd b hb).1, le_trans (hind_bd b hb).2 (le_max_right _ _)⟩),
            geomPairExpect_const']
  have hres := hgen s l R₀ le_rfl
  rw [Nat.sub_add_cancel hs] at hres
  have hrw : M * whiteBeta ^ R₀ + M * geomPairTupleExpect s (fun cs => if whiteCount n (2 * (J - r)) l ξ cs < R₀ then (1 : ℝ) else 0) =
      whiteBeta ^ R₀ * M + geomPairTupleExpect s (fun cs => if whiteCount n (2 * (J - r)) l ξ cs < R₀ then M else 0) := by
    have heq : geomPairTupleExpect s (fun cs => if whiteCount n (2 * (J - r)) l ξ cs < R₀ then M else 0) =
        M * geomPairTupleExpect s (fun cs => if whiteCount n (2 * (J - r)) l ξ cs < R₀ then (1 : ℝ) else 0) := by
      rw [← geomPairTupleExpect_mul_const]
      refine geomPairTupleExpect_congr_len s _ _ fun cs _ _ => by split_ifs <;> ring
    rw [heq]; ring
  exact hres.trans_eq hrw

/-! ## 3. Vertical Concentration (`vertical_concentration_after_wall`) & Lemma 7.9 -/

/-- Centered representative at `(k, l)` without dependent proof argument. -/
def symRepAt (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℤ :=
  if hk : k ≤ n then symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) else 0

/-- 2-adic valuation of centered representative at `(k, l)`. -/
def pointVal2 (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℕ :=
  val2 (symRepAt n k l ξ).natAbs

/-- Right triangle wall `l + pointVal2 n k l ξ`. -/
def pointWall (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℕ :=
  l + pointVal2 n k l ξ

private theorem isBlack_iff_symRepAt {n k l : ℕ} {ξ : ZMod (3 ^ n)} :
    isBlack n k l ξ ↔ k ≤ n ∧ 13 ≤ k ∧ |symRepAt n k l ξ| < (3 : ℤ) ^ (k - 12) := by
  constructor
  · rintro ⟨hk, hk13, hlt⟩; refine ⟨hk, hk13, ?_⟩; simpa [symRepAt, hk] using hlt
  · rintro ⟨hk, hk13, hlt⟩; refine ⟨hk, hk13, ?_⟩; simpa [symRepAt, hk] using hlt

private theorem two_pow_shift_symRepAt_zmod {n k l t : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (ξ : ZMod (3 ^ n)) :
    (2 : ZMod (3 ^ k)) ^ t * ((symRepAt n k (l + t) ξ : ℤ) : ZMod (3 ^ k)) =
      ((symRepAt n k l ξ : ℤ) : ZMod (3 ^ k)) := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  simp only [symRepAt, dif_pos hk, symRep_zmod]
  have hhalf : projMod3Pow n k hk (halfMod3Pow n) = halfMod3Pow k := projMod3Pow_halfMod3Pow n k hk
  have hmul : (2 : ZMod (3 ^ k)) * halfMod3Pow k = 1 := two_mul_halfMod3Pow k
  calc (2 : ZMod (3 ^ k)) ^ t * projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + t))
      = (2 : ZMod (3 ^ k)) ^ t * (projMod3Pow n k hk ξ * (halfMod3Pow k) ^ (l + t)) := by
        rw [map_mul, map_pow, hhalf]
    _ = ((2 : ZMod (3 ^ k)) * halfMod3Pow k) ^ t * (projMod3Pow n k hk ξ * (halfMod3Pow k) ^ l) := by
        rw [mul_pow, pow_add]; ring
    _ = projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l) := by
        rw [hmul, one_pow, one_mul, map_mul, map_pow, hhalf]

/-- **Vertical Concentration After a Wall (`vertical_concentration_after_wall`):**
    If two black points `(k₁, l_wall + t₁)` and `(k₂, l_wall + t₂)` (`k₁ ≤ k₂ ≤ k₁ + H`, `1 ≤ t₁, t₂ ≤ T`)
    share the same odd wall residue `u` at `l_wall`, both have triangle width `val2 ≥ S` with `T + 2*H ≤ S`,
    and `|u| < 3^(k₁ - 12)`, then `3^(k₂ - k₁) < 2^T`, forcing `k₂ - k₁ < T`. -/
theorem vertical_concentration_after_wall {n k₁ k₂ l_wall t₁ t₂ T S H : ℕ}
    (hk₁15 : 15 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂n : k₂ ≤ n) (hH : k₂ - k₁ ≤ H)
    (ht₁1 : 1 ≤ t₁) (ht₁T : t₁ ≤ T) (ht₂1 : 1 ≤ t₂) (ht₂T : t₂ ≤ T)
    (hS_cond : T + 2 * H ≤ S)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (hb₁ : isBlack n k₁ (l_wall + t₁) ξ) (hb₂ : isBlack n k₂ (l_wall + t₂) ξ)
    (hS₁ : S ≤ pointVal2 n k₁ (l_wall + t₁) ξ) (hS₂ : S ≤ pointVal2 n k₂ (l_wall + t₂) ξ)
    (hu_odd : (symRepAt n k₁ l_wall ξ).natAbs % 2 = 1)
    (hu_eq : symRepAt n k₁ l_wall ξ = symRepAt n k₂ l_wall ξ)
    (hu_bd : |symRepAt n k₁ l_wall ξ| < (3 : ℤ) ^ (k₁ - 12)) :
    k₂ - k₁ < T := by
  have : NeZero (3 ^ k₁) := ⟨pow_ne_zero k₁ (by norm_num)⟩
  have : NeZero (3 ^ k₂) := ⟨pow_ne_zero k₂ (by norm_num)⟩
  set u := symRepAt n k₁ l_wall ξ
  set r₁ := symRepAt n k₁ (l_wall + t₁) ξ
  set r₂ := symRepAt n k₂ (l_wall + t₂) ξ
  have hk₁n : k₁ ≤ n := le_trans hk₁₂ hk₂n
  have hmod1 := two_pow_shift_symRepAt_zmod (by omega : 1 ≤ k₁) hk₁n ξ (l := l_wall) (t := t₁)
  have hmod2 := two_pow_shift_symRepAt_zmod (by omega : 1 ≤ k₂) hk₂n ξ (l := l_wall) (t := t₂)
  change ((2 : ZMod (3 ^ k₁)) ^ t₁ * (r₁ : ZMod (3 ^ k₁))) = (u : ZMod (3 ^ k₁)) at hmod1
  change ((2 : ZMod (3 ^ k₂)) ^ t₂ * (r₂ : ZMod (3 ^ k₂))) = ((symRepAt n k₂ l_wall ξ : ℤ) : ZMod (3 ^ k₂)) at hmod2
  rw [← hu_eq] at hmod2
  have hdvd1 : (3 : ℤ) ^ k₁ ∣ (2 : ℤ) ^ t₁ * r₁ - u := by
    have hz : (((2 : ℤ) ^ t₁ * r₁ - u : ℤ) : ZMod (3 ^ k₁)) = 0 := by
      push_cast; exact sub_eq_zero.mpr hmod1
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ t₁ * r₁ - u) (3 ^ k₁)).mp hz
  have hdvd2 : (3 : ℤ) ^ k₂ ∣ (2 : ℤ) ^ t₂ * r₂ - u := by
    have hz : (((2 : ℤ) ^ t₂ * r₂ - u : ℤ) : ZMod (3 ^ k₂)) = 0 := by
      push_cast; exact sub_eq_zero.mpr hmod2
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ t₂ * r₂ - u) (3 ^ k₂)).mp hz
  have h2S_dvd1 : (2 : ℤ) ^ S ∣ r₁ := by
    have hr1_ne : r₁ ≠ 0 := by
      simpa [r₁, symRepAt, hk₁n] using symRep_unit_ne_zero (by omega : 1 ≤ k₁) hk₁n hξ
    have hf := two_pow_val2_mul_oddPart r₁.natAbs (Int.natAbs_pos.mpr hr1_ne)
    exact Int.natCast_dvd.mpr ⟨2 ^ (pointVal2 n k₁ (l_wall + t₁) ξ - S) * oddPart r₁.natAbs, by
      have : pointVal2 n k₁ (l_wall + t₁) ξ = val2 r₁.natAbs := rfl
      calc r₁.natAbs = 2 ^ val2 r₁.natAbs * oddPart r₁.natAbs := hf.symm
        _ = 2 ^ (S + (pointVal2 n k₁ (l_wall + t₁) ξ - S)) * oddPart r₁.natAbs := by rw [← this, Nat.add_sub_cancel' hS₁]
        _ = 2 ^ S * (2 ^ (pointVal2 n k₁ (l_wall + t₁) ξ - S) * oddPart r₁.natAbs) := by rw [pow_add]; ring⟩
  have h2S_dvd2 : (2 : ℤ) ^ S ∣ r₂ := by
    have hr2_ne : r₂ ≠ 0 := by
      simpa [r₂, symRepAt, hk₂n] using symRep_unit_ne_zero (by omega : 1 ≤ k₂) hk₂n hξ
    have hf := two_pow_val2_mul_oddPart r₂.natAbs (Int.natAbs_pos.mpr hr2_ne)
    exact Int.natCast_dvd.mpr ⟨2 ^ (pointVal2 n k₂ (l_wall + t₂) ξ - S) * oddPart r₂.natAbs, by
      have : pointVal2 n k₂ (l_wall + t₂) ξ = val2 r₂.natAbs := rfl
      calc r₂.natAbs = 2 ^ val2 r₂.natAbs * oddPart r₂.natAbs := hf.symm
        _ = 2 ^ (S + (pointVal2 n k₂ (l_wall + t₂) ξ - S)) * oddPart r₂.natAbs := by rw [← this, Nat.add_sub_cancel' hS₂]
        _ = 2 ^ S * (2 ^ (pointVal2 n k₂ (l_wall + t₂) ξ - S) * oddPart r₂.natAbs) := by rw [pow_add]; ring⟩
  have hdvd3_diff : (3 : ℤ) ^ k₁ ∣ (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ := by
    have hk12_dvd : (3 : ℤ) ^ k₁ ∣ (3 : ℤ) ^ k₂ := pow_dvd_pow 3 hk₁₂
    have h2' := dvd_trans hk12_dvd hdvd2
    have hsub := dvd_sub hdvd1 h2'
    rwa [show ((2 : ℤ) ^ t₁ * r₁ - u) - ((2 : ℤ) ^ t₂ * r₂ - u) = (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ by ring] at hsub
  have hdvd2_diff : (2 : ℤ) ^ S ∣ (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ :=
    dvd_sub (dvd_mul_of_dvd_right h2S_dvd1 _) (dvd_mul_of_dvd_right h2S_dvd2 _)
  have hcop : IsCoprime ((2 : ℤ) ^ S) ((3 : ℤ) ^ k₁) :=
    (by decide : IsCoprime (2 : ℤ) 3).pow
  have hdvd_prod : (2 : ℤ) ^ S * (3 : ℤ) ^ k₁ ∣ (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ :=
    hcop.mul_dvd hdvd2_diff hdvd3_diff
  have hr1_bd := (isBlack_iff_symRepAt.mp hb₁).2.2
  have hr2_bd := (isBlack_iff_symRepAt.mp hb₂).2.2
  have hdiff_lt : |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂| < (2 : ℤ) ^ S * (3 : ℤ) ^ k₁ := by
    have h1 : |(2 : ℤ) ^ t₁ * r₁| ≤ (2 : ℤ) ^ T * |r₁| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht₁T) (abs_nonneg _)
    have h2 : |(2 : ℤ) ^ t₂ * r₂| ≤ (2 : ℤ) ^ T * |r₂| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht₂T) (abs_nonneg _)
    have htri := abs_sub ((2 : ℤ) ^ t₁ * r₁) ((2 : ℤ) ^ t₂ * r₂)
    have h3_le : (3 : ℤ) ^ (k₂ - 12) ≤ (2 : ℤ) ^ (2 * H) * (3 : ℤ) ^ (k₁ - 12) := by
      have hk_split : k₂ - 12 = (k₂ - k₁) + (k₁ - 12) := by omega
      rw [hk_split, pow_add]
      have h34 : (3 : ℤ) ^ (k₂ - k₁) ≤ (2 : ℤ) ^ (2 * H) := calc
        (3 : ℤ) ^ (k₂ - k₁) ≤ (4 : ℤ) ^ (k₂ - k₁) := pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ = (2 : ℤ) ^ (2 * (k₂ - k₁)) := by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
        _ ≤ (2 : ℤ) ^ (2 * H) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_right h34 (by positivity)
    have hsum_lt : |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂| <
        (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (2 * H)) * (3 : ℤ) ^ (k₁ - 12) := by
      nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) T]
    have hpow_2H : (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (2 * H)) ≤ 2 * (2 : ℤ) ^ S := by
      have h1_le : (1 : ℤ) ≤ (2 : ℤ) ^ (2 * H) := one_le_pow₀ (by norm_num)
      calc (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (2 * H))
          ≤ (2 : ℤ) ^ T * (2 * (2 : ℤ) ^ (2 * H)) := by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) T]
        _ = 2 * (2 : ℤ) ^ (T + 2 * H) := by rw [pow_add]; ring
        _ ≤ 2 * (2 : ℤ) ^ S := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hS_cond) (by norm_num)
    have h3_12 : (2 : ℤ) * (3 : ℤ) ^ (k₁ - 12) < (3 : ℤ) ^ k₁ := by
      have heq : (3 : ℤ) ^ k₁ = (3 : ℤ) ^ 12 * (3 : ℤ) ^ (k₁ - 12) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : 12 ≤ k₁)]
      rw [heq]
      nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (k₁ - 12), show (2 : ℤ) < (3 : ℤ) ^ 12 by norm_num]
    calc |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂|
        < (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (2 * H)) * (3 : ℤ) ^ (k₁ - 12) := hsum_lt
      _ ≤ (2 * (2 : ℤ) ^ S) * (3 : ℤ) ^ (k₁ - 12) := mul_le_mul_of_nonneg_right hpow_2H (by positivity)
      _ = (2 : ℤ) ^ S * (2 * (3 : ℤ) ^ (k₁ - 12)) := by ring
      _ < (2 : ℤ) ^ S * (3 : ℤ) ^ k₁ := mul_lt_mul_of_pos_left h3_12 (by positivity)
  have heq_zero : (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ = 0 := by
    by_contra hne
    have hdvd_abs : (2 : ℤ) ^ S * (3 : ℤ) ^ k₁ ∣ |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂| := by
      rcases abs_choice ((2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂) with hpos | hneg
      · exact hpos.symm ▸ hdvd_prod
      · exact hneg.symm ▸ hdvd_prod.neg_right
    have hle := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
    omega
  have heq_sides : (2 : ℤ) ^ t₁ * r₁ = (2 : ℤ) ^ t₂ * r₂ := sub_eq_zero.mp heq_zero
  obtain ⟨a₁, ha₁⟩ := hdvd1
  obtain ⟨a₂, ha₂⟩ := hdvd2
  have ha12 : a₁ = a₂ * (3 : ℤ) ^ (k₂ - k₁) := by
    have hk_eq : (3 : ℤ) ^ k₂ = (3 : ℤ) ^ k₁ * (3 : ℤ) ^ (k₂ - k₁) := by
      rw [← pow_add, Nat.add_sub_cancel' hk₁₂]
    have hmul : (3 : ℤ) ^ k₁ * a₁ = (3 : ℤ) ^ k₁ * (a₂ * (3 : ℤ) ^ (k₂ - k₁)) := by
      calc (3 : ℤ) ^ k₁ * a₁ = (2 : ℤ) ^ t₁ * r₁ - u := ha₁.symm
        _ = (2 : ℤ) ^ t₂ * r₂ - u := by rw [heq_sides]
        _ = (3 : ℤ) ^ k₂ * a₂ := ha₂
        _ = (3 : ℤ) ^ k₁ * (a₂ * (3 : ℤ) ^ (k₂ - k₁)) := by rw [hk_eq]; ring
    exact mul_left_cancel₀ (by positivity) hmul
  have ha1_ne : a₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ha₁
    have heven : ((2 : ℤ) ^ t₁ * r₁).natAbs % 2 = 0 := by
      have : (2 : ℤ) ∣ (2 : ℤ) ^ t₁ * r₁ := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) r₁
      obtain ⟨q, hq⟩ := this
      have : ((2 : ℤ) ^ t₁ * r₁).natAbs = 2 * q.natAbs := by rw [hq, Int.natAbs_mul]; norm_num
      omega
    have hu_e : u.natAbs % 2 = ((2 : ℤ) ^ t₁ * r₁).natAbs % 2 := by
      have : u = (2 : ℤ) ^ t₁ * r₁ := by linarith
      rw [this]
    omega
  have ha2_ne : a₂ ≠ 0 := fun h0 => ha1_ne (by rw [ha12, h0, zero_mul])
  have h3_le_a1 : (3 : ℤ) ^ (k₂ - k₁) ≤ |a₁| := by
    rw [ha12, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (k₂ - k₁))]
    have h1 : 1 ≤ |a₂| := Int.one_le_abs ha2_ne
    have h3pos : (0 : ℤ) < (3 : ℤ) ^ (k₂ - k₁) := by positivity
    nlinarith
  have ha1_lt : |a₁| < (2 : ℤ) ^ T := by
    have htri : |(2 : ℤ) ^ t₁ * r₁ - u| ≤ (2 : ℤ) ^ t₁ * |r₁| + |u| := by
      have := abs_sub ((2 : ℤ) ^ t₁ * r₁) u
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ t₁)] at this
      exact this
    have hm : (3 : ℤ) ^ k₁ * |a₁| < (3 : ℤ) ^ k₁ * (2 : ℤ) ^ T := by
      calc
        (3 : ℤ) ^ k₁ * |a₁| = |(3 : ℤ) ^ k₁ * a₁| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ k₁)]
        _ = |(2 : ℤ) ^ t₁ * r₁ - u| := by rw [ha₁]
        _ ≤ (2 : ℤ) ^ t₁ * |r₁| + |u| := htri
        _ < (2 : ℤ) ^ T * (3 : ℤ) ^ (k₁ - 12) + (3 : ℤ) ^ (k₁ - 12) := by
          have h1 : (2 : ℤ) ^ t₁ * |r₁| < (2 : ℤ) ^ T * (3 : ℤ) ^ (k₁ - 12) :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht₁T) (abs_nonneg _))
              (mul_lt_mul_of_pos_left hr1_bd (by positivity))
          linarith
        _ = ((2 : ℤ) ^ T + 1) * (3 : ℤ) ^ (k₁ - 12) := by ring
        _ ≤ (2 : ℤ) ^ T * (3 : ℤ) ^ 12 * (3 : ℤ) ^ (k₁ - 12) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (1 : ℤ) ≤ (2 : ℤ) ^ T := one_le_pow₀ (by norm_num)
          nlinarith [show (2 : ℤ) ≤ (3 : ℤ) ^ 12 by norm_num]
        _ = (3 : ℤ) ^ k₁ * (2 : ℤ) ^ T := by
          have hk_eq : (3 : ℤ) ^ k₁ = (3 : ℤ) ^ 12 * (3 : ℤ) ^ (k₁ - 12) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega : 12 ≤ k₁)]
          rw [hk_eq]; ring
    exact lt_of_mul_lt_mul_left hm (by positivity)
  have h3_lt_2 : (3 : ℤ) ^ (k₂ - k₁) < (2 : ℤ) ^ T := lt_of_le_of_lt h3_le_a1 ha1_lt
  by_contra hnot
  have h3T : (2 : ℤ) ^ T ≤ (3 : ℤ) ^ T := pow_le_pow_left₀ (by norm_num) (by norm_num) T
  have h3k : (3 : ℤ) ^ T ≤ (3 : ℤ) ^ (k₂ - k₁) := pow_le_pow_right₀ (by norm_num) (by omega)
  omega

/-! ### Wall Invariance, White-Moat Domination & Lemma 7.9 (`tao_lemma_7_9_many_triangles_white`) -/

private theorem projMod3Pow_comp' {n k₁ k₂ : ℕ} (hk₂₁ : k₂ ≤ k₁) (hk₁ : k₁ ≤ n) (z : ZMod (3 ^ n)) :
    ZMod.castHom (pow_dvd_pow 3 hk₂₁) (ZMod (3 ^ k₂)) (projMod3Pow n k₁ hk₁ z) =
      projMod3Pow n k₂ (le_trans hk₂₁ hk₁) z := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  conv_rhs => rw [← ZMod.natCast_zmod_val z]
  simp only [projMod3Pow, map_natCast]

private theorem two_pow_mul_odd_eq_cancel' {a b u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (heq : 2 ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  have hpow : ∀ e : ℕ, 1 ≤ 2 ^ e := fun e => Nat.one_le_pow e 2 (by decide)
  have hcop : ∀ e x : ℕ, x % 2 = 1 → Nat.Coprime (2 ^ e) x := fun e x hx =>
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hx)).pow_left e
  have had : 2 ^ a ∣ 2 ^ b := (hcop a v hv).dvd_of_dvd_mul_right ⟨u, heq.symm⟩
  have hbd : 2 ^ b ∣ 2 ^ a := (hcop b u hu).dvd_of_dvd_mul_right ⟨v, heq⟩
  have hpeq : 2 ^ a = 2 ^ b := Nat.dvd_antisymm had hbd
  have hab : a = b := (Nat.pow_right_injective (by decide : 1 < 2)) hpeq
  subst hab
  exact ⟨rfl, Nat.mul_left_cancel (hpow a) heq⟩

/-- Odd part of centered representative at `(k, l)`. -/
def oddPartAt (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℕ :=
  oddPart (symRepAt n k l ξ).natAbs

/-- Signed odd representative at wall `pointWall n k l ξ`. -/
def sgnUnitAt (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℤ :=
  if 0 ≤ symRepAt n k l ξ then (oddPartAt n k l ξ : ℤ) else -(oddPartAt n k l ξ : ℤ)

theorem isWhite_iff_symRepAt {n k l : ℕ} {ξ : ZMod (3 ^ n)} :
    isWhite n k l ξ ↔ k ≤ n ∧ 13 ≤ k ∧ (3 : ℤ) ^ (k - 12) ≤ |symRepAt n k l ξ| := by
  constructor
  · rintro ⟨hk, hk13, hle⟩; refine ⟨hk, hk13, ?_⟩; simpa [symRepAt, hk] using hle
  · rintro ⟨hk, hk13, hle⟩; refine ⟨hk, hk13, ?_⟩; simpa [symRepAt, hk] using hle

/-- **Arbitrary-Jump Same-Wall Formula:** if `15 ≤ k ≤ n`, `¬ 3 ∣ ξ.val`, `(k, l)` is black,
    and `c ≤ pointVal2 n k l ξ`, then stepping to `(k - 2, l + c)` preserves both `pointWall` and `oddPartAt`. -/
theorem symRep_same_wall_of_le_val2 {n k l c : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k l ξ)
    (hc : c ≤ pointVal2 n k l ξ) :
    symRepAt n (k - 2) (l + c) ξ =
        (2 : ℤ) ^ (pointVal2 n k l ξ - c) * sgnUnitAt n k l ξ ∧
      pointWall n (k - 2) (l + c) ξ = pointWall n k l ξ ∧
      oddPartAt n (k - 2) (l + c) ξ = oddPartAt n k l ξ := by
  have hk2_le : k - 2 ≤ n := by omega
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have : NeZero (3 ^ (k - 2)) := ⟨pow_ne_zero (k - 2) (by norm_num)⟩
  set r := symRepAt n k l ξ
  have hr_eq : r = symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) := by
    simp [r, symRepAt, hk]
  have hr_ne : r ≠ 0 := by rw [hr_eq]; exact symRep_unit_ne_zero (by omega) hk hξ
  have hr_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
  set d := pointVal2 n k l ξ
  set u := oddPartAt n k l ξ
  have hfact : 2 ^ d * u = r.natAbs := two_pow_val2_mul_oddPart r.natAbs hr_pos
  have hu_odd : u % 2 = 1 := oddPart_odd r.natAbs hr_pos
  set sgnU := sgnUnitAt n k l ξ
  have hsgn_mul : (2 : ℤ) ^ d * sgnU = r := by
    have hnat : ((2 ^ d * u : ℕ) : ℤ) = (r.natAbs : ℤ) := congrArg Nat.cast hfact
    dsimp [sgnU, sgnUnitAt, u, oddPartAt]
    change (2 : ℤ) ^ d * (if 0 ≤ r then (oddPart r.natAbs : ℤ) else -(oddPart r.natAbs : ℤ)) = r
    split_ifs with hr0
    · rw [Int.natAbs_of_nonneg hr0] at hnat; push_cast at hnat ⊢; exact hnat
    · have hrneg : r ≤ 0 := le_of_not_ge hr0
      have hneg : (r.natAbs : ℤ) = -r := Int.ofNat_natAbs_of_nonpos hrneg
      rw [hneg] at hnat
      have hu_eq : (oddPart r.natAbs : ℤ) = (u : ℤ) := rfl
      rw [hu_eq]; push_cast at hnat; linarith
  set r' : ℤ := (2 : ℤ) ^ (d - c) * sgnU
  have hr_split : (2 : ℤ) ^ c * r' = r := by
    dsimp [r']
    calc (2 : ℤ) ^ c * ((2 : ℤ) ^ (d - c) * sgnU)
        = ((2 : ℤ) ^ c * (2 : ℤ) ^ (d - c)) * sgnU := by ring
      _ = (2 : ℤ) ^ (c + (d - c)) * sgnU := by rw [← pow_add]
      _ = (2 : ℤ) ^ d * sgnU := by rw [Nat.add_sub_cancel' hc]
      _ = r := hsgn_mul
  have hz_eq : (r' : ZMod (3 ^ (k - 2))) =
      projMod3Pow n (k - 2) hk2_le (ξ * (halfMod3Pow n) ^ (l + c)) := by
    let ψ : ZMod (3 ^ k) →+* ZMod (3 ^ (k - 2)) :=
      ZMod.castHom (pow_dvd_pow 3 (by omega)) (ZMod (3 ^ (k - 2)))
    have hrz : (r : ZMod (3 ^ (k - 2))) =
        projMod3Pow n (k - 2) hk2_le (ξ * (halfMod3Pow n) ^ l) := by
      have h1 := congrArg ψ (symRep_zmod (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)))
      rw [projMod3Pow_comp' (by omega) hk, map_intCast, ← hr_eq] at h1
      exact h1
    have hmul_z : (2 : ZMod (3 ^ (k - 2))) ^ c * (r' : ZMod (3 ^ (k - 2))) = (r : ZMod (3 ^ (k - 2))) := by
      have h := congrArg (Int.cast : ℤ → ZMod (3 ^ (k - 2))) hr_split
      push_cast at h; exact h
    have hhalf := projMod3Pow_halfMod3Pow n (k - 2) hk2_le
    have hinv : (halfMod3Pow (k - 2)) ^ c * (2 : ZMod (3 ^ (k - 2))) ^ c = 1 := by
      rw [← mul_pow, mul_comm, two_mul_halfMod3Pow, one_pow]
    calc (r' : ZMod (3 ^ (k - 2)))
        = ((halfMod3Pow (k - 2)) ^ c * (2 : ZMod (3 ^ (k - 2))) ^ c) * (r' : ZMod (3 ^ (k - 2))) := by
          rw [hinv, one_mul]
      _ = (halfMod3Pow (k - 2)) ^ c * ((2 : ZMod (3 ^ (k - 2))) ^ c * (r' : ZMod (3 ^ (k - 2)))) :=
          mul_assoc _ _ _
      _ = (halfMod3Pow (k - 2)) ^ c * projMod3Pow n (k - 2) hk2_le (ξ * (halfMod3Pow n) ^ l) := by
          rw [hmul_z, hrz]
      _ = (halfMod3Pow (k - 2)) ^ c * (projMod3Pow n (k - 2) hk2_le ξ * (halfMod3Pow (k - 2)) ^ l) := by
          rw [map_mul, map_pow, hhalf]
      _ = projMod3Pow n (k - 2) hk2_le ξ * (halfMod3Pow (k - 2)) ^ (l + c) := by rw [pow_add]; ring
      _ = projMod3Pow n (k - 2) hk2_le (ξ * (halfMod3Pow n) ^ (l + c)) := by rw [map_mul, map_pow, hhalf]
  have h2small : 2 * |r'| < (3 ^ (k - 2) : ℤ) := by
    have hr_lt : |r| < (3 : ℤ) ^ (k - 12) := (isBlack_iff_symRepAt.mp hb).2.2
    have h2c : (1 : ℤ) ≤ (2 : ℤ) ^ c := one_le_pow₀ (by norm_num)
    have hr'_le : |r'| ≤ |r| := by
      have habs : |r| = (2 : ℤ) ^ c * |r'| := by
        rw [← hr_split, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [abs_nonneg r']
    have hk_eq : (3 : ℤ) ^ (k - 2) = 3 ^ 10 * (3 : ℤ) ^ (k - 12) := by
      rw [← pow_add, show 10 + (k - 12) = k - 2 by omega]
    have h3nn : (0 : ℤ) < (3 : ℤ) ^ (k - 12) := by positivity
    nlinarith
  have hsym_eq : symRepAt n (k - 2) (l + c) ξ = r' := by
    simp only [symRepAt, hk2_le, ↓reduceDIte]
    rw [← hz_eq]
    exact symRep_eq_of_abs_lt (3 ^ (k - 2)) r' h2small
  have hnat_eq : (symRepAt n (k - 2) (l + c) ξ).natAbs = 2 ^ (d - c) * u := by
    rw [hsym_eq]
    have hu_abs : sgnU.natAbs = u := by
      dsimp [sgnU, sgnUnitAt]; split_ifs <;> simp [u]
    have h2nat : ((2 : ℤ) ^ (d - c)).natAbs = 2 ^ (d - c) := by
      have hpow : (2 : ℤ) ^ (d - c) = ((2 ^ (d - c) : ℕ) : ℤ) := by push_cast; rfl
      rw [hpow]; exact Int.natAbs_natCast _
    dsimp [r']; rw [Int.natAbs_mul, hu_abs, h2nat]
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by omega
  have hnat_pos : 0 < (symRepAt n (k - 2) (l + c) ξ).natAbs := by
    rw [hnat_eq]; exact Nat.mul_pos (pow_pos (by decide) _) hu_pos
  have hf_next : 2 ^ pointVal2 n (k - 2) (l + c) ξ * oddPartAt n (k - 2) (l + c) ξ =
      2 ^ (d - c) * u := by
    rw [← hnat_eq]; exact two_pow_val2_mul_oddPart _ hnat_pos
  have hodd_next : oddPartAt n (k - 2) (l + c) ξ % 2 = 1 := oddPart_odd _ hnat_pos
  rcases two_pow_mul_odd_eq_cancel' hodd_next hu_odd hf_next with ⟨hdeq, hueq⟩
  refine ⟨hsym_eq, ?_, hueq⟩
  unfold pointWall; rw [hdeq]; omega

private theorem isWhite_of_wall_moat_step {n k l c : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k l ξ)
    (hc1 : pointVal2 n k l ξ + 1 ≤ c) (hc19 : c ≤ pointVal2 n k l ξ + 19) :
    isWhite n (k - 2) (l + c) ξ := by
  set d := pointVal2 n k l ξ
  set r := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
  have hd_eq : d = val2 r.natAbs := by simp [d, pointVal2, symRepAt, hk, r]
  have hrbd : |r| < (3 : ℤ) ^ (k - 12) := by simpa [symRepAt, hk, r] using (isBlack_iff_symRepAt.mp hb).2.2
  have hsmall : |r| < (3 : ℤ) ^ (k - 1) := lt_of_lt_of_le hrbd (pow_le_pow_right₀ (by norm_num) (by omega))
  have hcw := black_canonical_wall (n := n) (k := k) (l := l) (by omega) hk hξ hsmall
  have hwall_eq := hcw.2.2
  rw [← hd_eq] at hwall_eq
  set u := oddPart r.natAbs
  have hwall_odd : (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d)))).natAbs % 2 = 1 := by
    rw [hwall_eq]
    have hna : (if 0 ≤ r then (u : ℤ) else -(u : ℤ)).natAbs = u := by split_ifs <;> simp
    rw [hna]; exact hcw.1
  have hwall_bd : |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d)))| < (3 : ℤ) ^ (k - 12) := by
    rw [hwall_eq]
    have habs : |(if 0 ≤ r then (u : ℤ) else -(u : ℤ))| = (u : ℤ) := by split_ifs <;> simp
    rw [habs]
    have hfact := two_pow_val2_mul_oddPart r.natAbs (Int.natAbs_pos.mpr (symRep_unit_ne_zero (by omega) hk hξ))
    rw [← hd_eq] at hfact
    have h2p : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    have hunat : u ≤ r.natAbs := by rw [← hfact]; exact Nat.le_mul_of_pos_left u h2p
    have hule : (u : ℤ) ≤ |r| := by rw [← Int.natCast_natAbs]; exact_mod_cast hunat
    exact lt_of_le_of_lt hule hrbd
  have hwm := white_moat_right_of_wall hk15 hk (show 1 ≤ c - d by omega) (show c - d ≤ 19 by omega)
    ξ hwall_odd hwall_bd
  have hl_eq : l + d + (c - d) = l + c := by omega
  rw [hl_eq] at hwm
  exact ⟨by omega, by omega, by rwa [show k - 2 - 12 = k - 14 by omega]⟩

private theorem black_wall_exit_ge_twenty {n kj lj lj' : ℕ} (hk15 : 15 ≤ kj) (hkj : kj ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hblk1 : isBlack n kj lj ξ)
    (hblk2 : isBlack n (kj - 2) lj' ξ) (hgt : lj + pointVal2 n kj lj ξ < lj') :
    pointVal2 n kj lj ξ + 20 ≤ lj' - lj := by
  by_contra hnot
  have hc1 : pointVal2 n kj lj ξ + 1 ≤ lj' - lj := by omega
  have hc19 : lj' - lj ≤ pointVal2 n kj lj ξ + 19 := by omega
  have hw := isWhite_of_wall_moat_step hk15 hkj hξ hblk1 hc1 hc19
  rw [show lj + (lj' - lj) = lj' by omega] at hw
  exact not_isBlack_and_isWhite ξ ⟨hblk2, hw⟩

/-- **Single-Step White-Moat Domination:** skipping past the 19-unit white moat (`c ≥ d + 20`)
    has at most `1/2` the probability of landing inside `[d + 1, d + 19]`. -/
theorem geomPairExpect_moat_skip_le (d : ℕ) :
    2 * geomPairExpect (fun c => if d + 20 ≤ c then (1 : ℝ) else 0) ≤
      geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then (1 : ℝ) else 0) := by
  have hpt : ((d + 1 : ℝ) * (1 / 2 : ℝ) ^ (d + 2)) ≤
      geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then (1 : ℝ) else 0) := by
    unfold geomPairExpect
    have hs : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
        (if d + 1 ≤ s + 2 ∧ s + 2 ≤ d + 19 then (1 : ℝ) else 0)) := by
      refine Summable.of_nonneg_of_le (fun s => by split_ifs <;> positivity) (fun s => ?_)
        hasSum_pascalW_split_geom.summable
      have h1 : (if d + 1 ≤ s + 2 ∧ s + 2 ≤ d + 19 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have hle := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)))
      simpa using hle
    have hle := hs.le_tsum d fun s _ => by split_ifs <;> positivity
    simpa [show d + 1 ≤ d + 2 ∧ d + 2 ≤ d + 19 by omega] using hle
  have htail : geomPairExpect (fun c => if d + 20 ≤ c then (1 : ℝ) else 0) ≤
      80 * (1 / 2 : ℝ) ^ 18 * ((d + 1 : ℝ) * (1 / 2 : ℝ) ^ (d + 2)) := by
    unfold geomPairExpect
    have hs_tail : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
        (if d + 20 ≤ s + 2 then (1 : ℝ) else 0)) := by
      refine Summable.of_nonneg_of_le (fun s => by split_ifs <;> positivity) (fun s => ?_)
        hasSum_pascalW_split_geom.summable
      have h1 : (if d + 20 ≤ s + 2 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have hle := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)))
      simpa using hle
    have hshift :
        (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
            (if d + 20 ≤ s + 2 then (1 : ℝ) else 0)) =
          ∑' u : ℕ, (((u + d + 18 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (u + d + 18 + 2) := by
      rw [← hs_tail.sum_add_tsum_nat_add (d + 18)]
      have hzero : ∑ s ∈ Finset.range (d + 18), ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
          (if d + 20 ≤ s + 2 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun s hs => by
          have := Finset.mem_range.mp hs
          rw [if_neg (by omega : ¬ d + 20 ≤ s + 2), mul_zero]
      rw [hzero, zero_add]
      congr 1; funext u
      rw [if_pos (by omega : d + 20 ≤ u + (d + 18) + 2), mul_one,
        show u + (d + 18) = u + d + 18 by omega]
    rw [hshift]
    have hlin : ∀ u : ℕ, (((u + d + 18 : ℕ) : ℝ) + 1) ≤ (d + 1 : ℝ) * (20 * (3 / 2 : ℝ) ^ u) := by
      intro u
      have hu : (u : ℝ) + 19 ≤ 20 * (3 / 2 : ℝ) ^ u := by
        induction u with
        | zero => norm_num
        | succ u ih =>
          have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ u := one_le_pow₀ (by norm_num)
          rw [Nat.cast_succ, pow_succ']; linarith
      have hd1 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      push_cast; nlinarith
    have hdom_sum : Summable (fun u : ℕ =>
        ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * (3 / 4 : ℝ) ^ u) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hterm_le : ∀ u : ℕ,
        (((u + d + 18 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (u + d + 18 + 2) ≤
          ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * (3 / 4 : ℝ) ^ u := by
      intro u
      have h1 := mul_le_mul_of_nonneg_right (hlin u)
        (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (u + d + 18 + 2))
      refine le_trans h1 ?_
      have hpow_eq : (1 / 2 : ℝ) ^ (u + d + 18 + 2) = (1 / 2 : ℝ) ^ (d + 20) * (1 / 2 : ℝ) ^ u := by
        rw [show u + d + 18 + 2 = (d + 20) + u by omega, pow_add]
      have h34 : (3 / 2 : ℝ) ^ u * (1 / 2 : ℝ) ^ u = (3 / 4 : ℝ) ^ u := by rw [← mul_pow]; norm_num
      exact le_of_eq (calc
        ((d + 1 : ℝ) * (20 * (3 / 2 : ℝ) ^ u)) * (1 / 2 : ℝ) ^ (u + d + 18 + 2)
            = ((d + 1 : ℝ) * (20 * (3 / 2 : ℝ) ^ u)) * ((1 / 2 : ℝ) ^ (d + 20) * (1 / 2 : ℝ) ^ u) := by
              rw [hpow_eq]
        _ = ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * ((3 / 2 : ℝ) ^ u * (1 / 2 : ℝ) ^ u) := by ring
        _ = ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * (3 / 4 : ℝ) ^ u := by rw [h34])
    have hs_lhs : Summable (fun u : ℕ =>
        (((u + d + 18 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (u + d + 18 + 2)) :=
      Summable.of_nonneg_of_le (fun u => by positivity) hterm_le hdom_sum
    refine le_trans (hs_lhs.tsum_le_tsum hterm_le hdom_sum) ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have hsplit_half : (1 / 2 : ℝ) ^ (d + 20) = (1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ (d + 2) := by
      rw [show d + 20 = 18 + (d + 2) by omega, pow_add]
    rw [hsplit_half]; norm_num; ring_nf; exact le_rfl
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (d + 2)]

/-- Number of black-triangle right-wall exits `pointVal2 < c_j` along steps `j < cs.length - 1`. -/
def triangleExitCount (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | c₁ :: c₂ :: cs =>
    (if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ < c₁ then 1 else 0) +
      triangleExitCount n (t + 2) (L + c₁) ξ (c₂ :: cs)

/-- Number of wall-moat skips `c_j ≥ pointVal2 + 20` along black steps `j < cs.length - 1`. -/
def moatSkipCount (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | c₁ :: c₂ :: cs =>
    (if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ + 20 ≤ c₁ then 1 else 0) +
      moatSkipCount n (t + 2) (L + c₁) ξ (c₂ :: cs)

/-- Number of white indices `1 ≤ j < cs.length` (matched 1-to-1 by `1/2` steps in `moatMartingaleProd`). -/
def whiteTailCount (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | c₁ :: c₂ :: cs =>
    (if isWhite n (n - (t + 2)) (L + 2 + c₁) ξ then 1 else 0) +
      whiteTailCount n (t + 2) (L + c₁) ξ (c₂ :: cs)

private theorem whiteTailCount_le_whiteCount (n t L : ℕ) (ξ : ZMod (3 ^ n)) (l : List ℕ) :
    whiteTailCount n t L ξ l ≤ whiteCount n t L ξ l := by
  induction l generalizing t L with
  | nil => simp [whiteTailCount, whiteCount]
  | cons c₁ rest ih =>
    cases rest with
    | nil => simp [whiteTailCount, whiteCount]
    | cons c₂ cs =>
      have hwc1 : whiteCount n t L ξ (c₁ :: c₂ :: cs) =
          (if isWhite n (n - t) (L + 2) ξ then 1 else 0) +
            whiteCount n (t + 2) (L + c₁) ξ (c₂ :: cs) := rfl
      have hwc2 : whiteCount n (t + 2) (L + c₁) ξ (c₂ :: cs) =
          (if isWhite n (n - (t + 2)) (L + c₁ + 2) ξ then 1 else 0) +
            whiteCount n (t + 2 + 2) (L + c₁ + c₂) ξ cs := rfl
      cases cs with
      | nil =>
        simp only [whiteTailCount, hwc1, hwc2, whiteCount, add_zero]
        rw [show L + 2 + c₁ = L + c₁ + 2 by omega]; omega
      | cons c₃ cs' =>
        have hwt_eq : ∀ (t₀ L₀ : ℕ) (l₀ : List ℕ) (c₀ : ℕ),
            whiteTailCount n t₀ L₀ ξ (c₀ :: l₀) ≤ whiteCount n (t₀ + 2) (L₀ + c₀) ξ l₀ := by
          intro t₀ L₀ l₀
          induction l₀ generalizing t₀ L₀ with
          | nil => intro _; simp [whiteTailCount, whiteCount]
          | cons a₀ as₀ ihl =>
            intro c₀
            have hw_a : whiteCount n (t₀ + 2) (L₀ + c₀) ξ (a₀ :: as₀) =
                (if isWhite n (n - (t₀ + 2)) (L₀ + c₀ + 2) ξ then 1 else 0) +
                  whiteCount n (t₀ + 2 + 2) (L₀ + c₀ + a₀) ξ as₀ := rfl
            rw [whiteTailCount, hw_a, show L₀ + 2 + c₀ = L₀ + c₀ + 2 by omega]
            exact Nat.add_le_add_left (ihl (t₀ + 2) (L₀ + c₀) a₀) _
        have hsub : whiteTailCount n (t + 2) (L + c₁) ξ (c₂ :: c₃ :: cs') ≤
            whiteCount n (t + 2 + 2) (L + c₁ + c₂) ξ (c₃ :: cs') := by
          have h0 := hwt_eq (t + 2) (L + c₁) (c₃ :: cs') c₂
          simpa [whiteTailCount, show L + 2 + c₁ = L + c₁ + 2 by omega, hwc2] using h0
        simp only [whiteTailCount, hwc1]
        rw [show L + 2 + c₁ = L + c₁ + 2 by omega]
        calc (if isWhite n (n - (t + 2)) (L + c₁ + 2) ξ then 1 else 0) +
              whiteTailCount n (t + 2) (L + c₁) ξ (c₂ :: c₃ :: cs')
            ≤ (if isWhite n (n - (t + 2)) (L + c₁ + 2) ξ then 1 else 0) +
                whiteCount n (t + 2 + 2) (L + c₁ + c₂) ξ (c₃ :: cs') := Nat.add_le_add_left hsub _
          _ = whiteCount n (t + 2) (L + c₁) ξ (c₂ :: c₃ :: cs') := hwc2.symm
          _ ≤ (if isWhite n (n - t) (L + 2) ξ then 1 else 0) +
                whiteCount n (t + 2) (L + c₁) ξ (c₂ :: c₃ :: cs') := Nat.le_add_left _ _

/-- Pointwise `{2, 1/2, 1}` supermartingale multiplier for wall-moat skips along `List ℕ`. -/
def moatMartingaleProd (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℝ
  | [] => 1
  | [_] => 1
  | c₁ :: c₂ :: cs =>
    let stepMul : ℝ :=
      if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ + 20 ≤ c₁ then 2
      else if isWhite n (n - (t + 2)) (L + 2 + c₁) ξ then (1 / 2 : ℝ)
      else 1
    stepMul * moatMartingaleProd n (t + 2) (L + c₁) ξ (c₂ :: cs)

private theorem moatMartingaleProd_nonneg (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    0 ≤ moatMartingaleProd n t L ξ cs := by
  induction cs generalizing t L with
  | nil => simp [moatMartingaleProd]
  | cons c₁ rest ih =>
    cases rest with
    | nil => simp [moatMartingaleProd]
    | cons c₂ cs =>
      simp only [moatMartingaleProd]
      exact mul_nonneg (by split_ifs <;> norm_num) (ih (t + 2) (L + c₁))

private theorem moatMartingaleProd_le_two_pow (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    moatMartingaleProd n t L ξ cs ≤ (2 : ℝ) ^ cs.length := by
  induction cs generalizing t L with
  | nil => simp [moatMartingaleProd]
  | cons c₁ rest ih =>
    cases rest with
    | nil => simp [moatMartingaleProd]
    | cons c₂ cs =>
      simp only [moatMartingaleProd]
      have h1 : (if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ + 20 ≤ c₁ then (2 : ℝ)
          else if isWhite n (n - (t + 2)) (L + 2 + c₁) ξ then (1 / 2 : ℝ) else 1) ≤ 2 := by
        split_ifs <;> norm_num
      have h2 := ih (t + 2) (L + c₁)
      have hmul := mul_le_mul h1 h2 (moatMartingaleProd_nonneg _ _ _ _ _) (by norm_num)
      exact le_trans hmul (le_of_eq (by simp only [List.length_cons, pow_succ']))

theorem geomPairTupleExpect_moatMartingale_le_one (n t L m : ℕ) (htm : t + 2 * m + 15 ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    geomPairTupleExpect m (moatMartingaleProd n t L ξ) ≤ 1 := by
  induction m generalizing t L with
  | zero => simp [geomPairTupleExpect, moatMartingaleProd]
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, geomPairTupleExpect]
      exact le_of_eq (by simpa [moatMartingaleProd] using geomPairExpect_const_one)
    | succ m' =>
      set m₁ := m' + 1
      let stepFn : ℕ → ℝ := fun c =>
        if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ + 20 ≤ c then 2
        else if isWhite n (n - (t + 2)) (L + 2 + c) ξ then (1 / 2 : ℝ) else 1
      have hstep_bd : ∀ c, 2 ≤ c → 0 ≤ stepFn c ∧ stepFn c ≤ 2 := fun c _ => by
        dsimp [stepFn]; split_ifs <;> constructor <;> norm_num
      have hrec : ∀ c : ℕ, 2 ≤ c →
          geomPairTupleExpect m₁ (fun cs => moatMartingaleProd n t L ξ (c :: cs)) ≤ stepFn c := by
        intro c _
        have hcon : geomPairTupleExpect m₁ (fun cs => moatMartingaleProd n t L ξ (c :: cs)) =
            geomPairTupleExpect m₁ (fun cs => stepFn c * moatMartingaleProd n (t + 2) (L + c) ξ cs) := by
          refine geomPairTupleExpect_congr_len m₁ _ _ fun cs hlen _ => ?_
          cases cs with
          | nil => simp [m₁] at hlen
          | cons c₂ cs' => rfl
        rw [hcon, geomPairTupleExpect_mul_const]
        have hih := ih (t + 2) (L + c) (by omega)
        have hnn : 0 ≤ stepFn c := (hstep_bd c (by omega)).1
        nlinarith
      have hmono : geomPairTupleExpect (m₁ + 1) (moatMartingaleProd n t L ξ) ≤ geomPairExpect stepFn := by
        simp only [geomPairTupleExpect]
        refine geomPairExpect_mono_of_bd (2 ^ (m₁ + 1)) ?_ hrec ?_
        · intro c _
          refine geomPairTupleExpect_nonneg fun _ _ _ => moatMartingaleProd_nonneg _ _ _ _ _
        · intro c hc
          have h2pow : (2 : ℝ) ≤ 2 ^ (m₁ + 1) := by
            have : 1 ≤ m₁ + 1 := by omega
            exact_mod_cast Nat.le_self_pow (by omega : m₁ + 1 ≠ 0) 2
          exact le_trans (hstep_bd c hc).2 h2pow
      refine le_trans hmono ?_
      by_cases hb : isBlack n (n - t) (L + 2) ξ
      · set d := pointVal2 n (n - t) (L + 2) ξ
        have hk_le : n - t ≤ n := Nat.sub_le n t
        have hk15 : 15 ≤ n - t := by omega
        have hwhite_moat : ∀ c, d + 1 ≤ c → c ≤ d + 19 → isWhite n (n - (t + 2)) (L + 2 + c) ξ := by
          intro c hc1 hc19
          have hwm := isWhite_of_wall_moat_step hk15 hk_le hξ hb hc1 hc19
          rwa [show n - t - 2 = n - (t + 2) by omega, show L + 2 + c = L + 2 + c by rfl] at hwm
        have hstep_le : ∀ c, 2 ≤ c →
            stepFn c ≤ 1 + (if d + 20 ≤ c then (1 : ℝ) else 0) -
              (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0) := by
          intro c _
          dsimp [stepFn]
          by_cases h20 : d + 20 ≤ c
          · rw [if_pos (show isBlack n (n - t) (L + 2) ξ ∧ d + 20 ≤ c from ⟨hb, h20⟩),
              if_pos h20, if_neg (by omega : ¬ (d + 1 ≤ c ∧ c ≤ d + 19))]; norm_num
          · rw [if_neg (fun h => h20 h.2), if_neg h20]
            by_cases hm : d + 1 ≤ c ∧ c ≤ d + 19
            · rw [if_pos (hwhite_moat c hm.1 hm.2), if_pos hm]; norm_num
            · rw [if_neg hm]; split_ifs <;> norm_num
        have hmono2 : geomPairExpect stepFn ≤
            geomPairExpect (fun c => 1 + (if d + 20 ≤ c then (1 : ℝ) else 0) -
              (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0)) :=
          geomPairExpect_mono_of_bd 2 (fun c hc => (hstep_bd c hc).1) hstep_le
            (fun c _ => by split_ifs <;> norm_num)
        have hskip_bd : geomPairExpect (fun c => (1 : ℝ) + (if d + 20 ≤ c then (1 : ℝ) else 0)) =
            1 + geomPairExpect (fun c => if d + 20 ≤ c then (1 : ℝ) else 0) := by
          rw [geomPairExpect_add_of_bd 1 (fun _ _ => ⟨by norm_num, by norm_num⟩)
            (fun _ _ => by split_ifs <;> constructor <;> norm_num), geomPairExpect_const']
        have hadd_split :
            geomPairExpect (fun c => 1 + (if d + 20 ≤ c then (1 : ℝ) else 0)) =
              geomPairExpect (fun c => 1 + (if d + 20 ≤ c then (1 : ℝ) else 0) -
                  (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0)) +
                geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0) := by
          have heq : (fun c => (1 : ℝ) + (if d + 20 ≤ c then (1 : ℝ) else 0)) =
              fun c => (1 + (if d + 20 ≤ c then (1 : ℝ) else 0) -
                  (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0)) +
                (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0) := by
            ext c; ring
          rw [heq, geomPairExpect_add_of_bd 2
            (fun _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
            (fun _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
        have hhalf_eq : geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0) =
            (1 / 2 : ℝ) * geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then (1 : ℝ) else 0) := by
          rw [← geomPairExpect_mul_left]
          congr 1; funext c; split_ifs <;> ring
        have hmoat := geomPairExpect_moat_skip_le d
        linarith
      · have hle1 : ∀ c, 2 ≤ c → 0 ≤ stepFn c ∧ stepFn c ≤ 1 := fun c hc => by
          refine ⟨(hstep_bd c hc).1, ?_⟩
          dsimp [stepFn]
          rw [if_neg fun h => hb h.1]
          split_ifs <;> norm_num
        exact geomPairExpect_le_const 1 zero_le_one stepFn hle1

/-- **White-Moat Wall-Exit Tail (`whiteCount < R ∧ moatSkips ≥ R + B`):**
    bounded by `(1 / 2) ^ B` via the `{2, 1/2, 1}` supermartingale. -/
theorem geomPairTupleExpect_whiteLt_moat_tail (n t L m R B : ℕ) (htm : t + 2 * m + 15 ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    geomPairTupleExpect m (fun cs =>
        if whiteCount n t L ξ cs < R ∧ R + B ≤ moatSkipCount n t L ξ cs then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ B := by
  have hmart := geomPairTupleExpect_moatMartingale_le_one n t L m htm hξ
  have hprod_lb : ∀ (t' L' : ℕ) (l : List ℕ),
      (2 : ℝ) ^ (moatSkipCount n t' L' ξ l) *
          (1 / 2 : ℝ) ^ (whiteTailCount n t' L' ξ l) ≤
        moatMartingaleProd n t' L' ξ l := by
    intro t' L' l
    induction l generalizing t' L' with
    | nil => simp [moatMartingaleProd, moatSkipCount, whiteTailCount]
    | cons c₁ rest ih =>
      cases rest with
      | nil => simp [moatMartingaleProd, moatSkipCount, whiteTailCount]
      | cons c₂ cs' =>
        have ih' := ih (t' + 2) (L' + c₁)
        rw [moatSkipCount, whiteTailCount, moatMartingaleProd]
        set d' := pointVal2 n (n - t') (L' + 2) ξ
        by_cases hskip : isBlack n (n - t') (L' + 2) ξ ∧ d' + 20 ≤ c₁
        · rw [if_pos hskip, if_pos hskip]
          have hwt_le : whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') ≤
              (if isWhite n (n - (t' + 2)) (L' + 2 + c₁) ξ then 1 else 0) +
                whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') := Nat.le_add_left _ _
          have hhalf : (1 / 2 : ℝ) ^ ((if isWhite n (n - (t' + 2)) (L' + 2 + c₁) ξ then 1 else 0) +
              whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs')) ≤
              (1 / 2 : ℝ) ^ whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hwt_le
          rw [add_comm 1 (moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs')), pow_add, pow_one]
          calc (2 : ℝ) ^ moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') * 2 *
                (1 / 2 : ℝ) ^ ((if isWhite n (n - (t' + 2)) (L' + 2 + c₁) ξ then 1 else 0) +
                  whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs'))
              ≤ 2 * ((2 : ℝ) ^ moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') *
                  (1 / 2 : ℝ) ^ whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs')) := by
                nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs'))]
            _ ≤ 2 * moatMartingaleProd n (t' + 2) (L' + c₁) ξ (c₂ :: cs') := by nlinarith
        · rw [if_neg hskip, if_neg hskip, zero_add]
          by_cases hwn : isWhite n (n - (t' + 2)) (L' + 2 + c₁) ξ
          · rw [if_pos hwn, if_pos hwn, add_comm 1 _, pow_add, pow_one]
            calc (2 : ℝ) ^ moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') *
                  ((1 / 2 : ℝ) ^ whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') * (1 / 2))
                = (1 / 2 : ℝ) * ((2 : ℝ) ^ moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') *
                    (1 / 2 : ℝ) ^ whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs')) := by ring
              _ ≤ (1 / 2 : ℝ) * moatMartingaleProd n (t' + 2) (L' + c₁) ξ (c₂ :: cs') := by nlinarith
          · rw [if_neg hwn, if_neg hwn, zero_add, one_mul]
            exact ih'
  have hpoint : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
      (if whiteCount n t L ξ cs < R ∧ R + B ≤ moatSkipCount n t L ξ cs then (1 : ℝ) else 0) ≤
        (1 / 2 : ℝ) ^ B * moatMartingaleProd n t L ξ cs := by
    intro cs _ _
    by_cases hcond : whiteCount n t L ξ cs < R ∧ R + B ≤ moatSkipCount n t L ξ cs
    · rw [if_pos hcond]
      have hwt := le_trans (whiteTailCount_le_whiteCount n t L ξ cs) (Nat.le_of_lt hcond.1)
      have hhalf_ge : (1 / 2 : ℝ) ^ R ≤ (1 / 2 : ℝ) ^ whiteTailCount n t L ξ cs :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hwt
      have h2_ge : (2 : ℝ) ^ (R + B) ≤ (2 : ℝ) ^ moatSkipCount n t L ξ cs :=
        pow_le_pow_right₀ (by norm_num) hcond.2
      have hbase : (2 : ℝ) ^ (R + B) * (1 / 2 : ℝ) ^ R = (2 : ℝ) ^ B := by
        rw [pow_add]
        calc (2 : ℝ) ^ R * (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ R
            = ((2 : ℝ) * (1 / 2)) ^ R * (2 : ℝ) ^ B := by rw [mul_pow]; ring
          _ = (2 : ℝ) ^ B := by norm_num
      have hprod2 : (2 : ℝ) ^ B ≤ moatMartingaleProd n t L ξ cs := le_trans (hbase ▸
        mul_le_mul h2_ge hhalf_ge (by positivity) (by positivity)) (hprod_lb t L cs)
      have h12 : (1 / 2 : ℝ) ^ B * (2 : ℝ) ^ B = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) B]
    · rw [if_neg hcond]
      exact mul_nonneg (by positivity) (moatMartingaleProd_nonneg _ _ _ _ _)
  have hmono :
      geomPairTupleExpect m (fun cs =>
          if whiteCount n t L ξ cs < R ∧ R + B ≤ moatSkipCount n t L ξ cs then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m (fun cs => (1 / 2 : ℝ) ^ B * moatMartingaleProd n t L ξ cs) := by
    refine geomPairTupleExpect_mono_of_bd m ((2 : ℝ) ^ m) _ _
      (fun _ _ _ => by split_ifs <;> norm_num) hpoint fun cs hlen _ => ?_
    have h1 : (1 / 2 : ℝ) ^ B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 := moatMartingaleProd_le_two_pow n t L ξ cs
    rw [hlen] at h2
    exact (mul_le_mul h1 h2 (moatMartingaleProd_nonneg _ _ _ _ _) (by positivity)).trans_eq (one_mul _)
  rw [geomPairTupleExpect_mul_const] at hmono
  exact le_trans hmono (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) B])

/-- Every black wall exit `pointVal2 < c₁` lands either in the 19-unit white moat (forcing `isWhite`
    at the next step) or skips by `≥ pointVal2 + 20` (incrementing `moatSkipCount`). -/
theorem triangleExitCount_le_two_add_white_add_moat (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (cs : List ℕ) (htm : t + 2 * cs.length + 15 ≤ n) :
    triangleExitCount n t L ξ cs ≤ 2 + whiteCount n t L ξ cs + moatSkipCount n t L ξ cs := by
  have htail : ∀ (t' L' : ℕ) (l : List ℕ), t' + 2 * l.length + 15 ≤ n →
      triangleExitCount n t' L' ξ l ≤ whiteTailCount n t' L' ξ l + moatSkipCount n t' L' ξ l := by
    intro t' L' l htl
    induction l generalizing t' L' with
    | nil => simp [triangleExitCount, whiteTailCount, moatSkipCount]
    | cons c₁ rest ih =>
      cases rest with
      | nil => simp [triangleExitCount, whiteTailCount, moatSkipCount]
      | cons c₂ cs' =>
        have ih' := ih (t' + 2) (L' + c₁) (by simp only [List.length_cons] at htl ⊢; omega)
        rw [triangleExitCount, whiteTailCount, moatSkipCount]
        by_cases hex : isBlack n (n - t') (L' + 2) ξ ∧ pointVal2 n (n - t') (L' + 2) ξ < c₁
        · rw [if_pos hex]
          by_cases h20 : pointVal2 n (n - t') (L' + 2) ξ + 20 ≤ c₁
          · have hmoat : (if isBlack n (n - t') (L' + 2) ξ ∧
                pointVal2 n (n - t') (L' + 2) ξ + 20 ≤ c₁ then (1 : ℕ) else 0) = 1 :=
              if_pos ⟨hex.1, h20⟩
            rw [hmoat]; omega
          · have hk_le : n - t' ≤ n := Nat.sub_le n t'
            have hk15 : 15 ≤ n - t' := by simp only [List.length_cons] at htl; omega
            have hw : isWhite n (n - (t' + 2)) (L' + 2 + c₁) ξ := by
              have hwm := isWhite_of_wall_moat_step hk15 hk_le hξ hex.1
                (by omega : pointVal2 n (n - t') (L' + 2) ξ + 1 ≤ c₁)
                (by omega : c₁ ≤ pointVal2 n (n - t') (L' + 2) ξ + 19)
              rwa [show n - t' - 2 = n - (t' + 2) by omega] at hwm
            rw [if_pos hw, if_neg fun h => h20 h.2]
            omega
        · rw [if_neg hex, zero_add]
          omega
  exact le_trans (htail t L cs htm)
    (by have := whiteTailCount_le_whiteCount n t L ξ cs; omega)

/-- **Tao (2022), Lemma 7.9 (Many transitions force white steps or rare moat skips):**
    If `2 + 2 * R₀ + B ≤ K₀`, the probability that `whiteCount < R₀` while experiencing `≥ K₀`
    black-triangle wall exits is at most `(1 / 2) ^ B`. -/
theorem tao_lemma_7_9_many_triangles_white (n t L m R₀ K₀ B : ℕ)
    (htm : t + 2 * m + 15 ≤ n) (hK : 2 + 2 * R₀ + B ≤ K₀)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    geomPairTupleExpect m (fun cs =>
        if whiteCount n t L ξ cs < R₀ ∧ K₀ ≤ triangleExitCount n t L ξ cs then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ B := by
  have hmono :
      geomPairTupleExpect m (fun cs =>
          if whiteCount n t L ξ cs < R₀ ∧ K₀ ≤ triangleExitCount n t L ξ cs then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m (fun cs =>
          if whiteCount n t L ξ cs < R₀ ∧ R₀ + B ≤ moatSkipCount n t L ξ cs then (1 : ℝ) else 0) := by
    refine geomPairTupleExpect_mono_of_bd m 1 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun cs hlen _ => ?_)
      (fun _ _ _ => by split_ifs <;> norm_num)
    by_cases hcond : whiteCount n t L ξ cs < R₀ ∧ K₀ ≤ triangleExitCount n t L ξ cs
    · rw [if_pos hcond]
      have htri := triangleExitCount_le_two_add_white_add_moat n t L hξ cs (by rwa [hlen])
      have hmoat : whiteCount n t L ξ cs < R₀ ∧ R₀ + B ≤ moatSkipCount n t L ξ cs :=
        ⟨hcond.1, by omega⟩
      rw [if_pos hmoat]
    · rw [if_neg hcond]; split_ifs <;> norm_num
  exact le_trans hmono (geomPairTupleExpect_whiteLt_moat_tail n t L m R₀ B htm hξ)

/-! ## 4. Stop Local Limit, Strip Covering & Lemma 7.10 (`tao_lemma_7_10_large_triangles`) -/

private theorem geomPairTupleExpect_snoc (j : ℕ) (f : List ℕ → ℝ) :
    geomPairTupleExpect (j + 1) f =
      geomPairTupleExpect j (fun l => geomPairExpect (fun c => f (l ++ [c]))) := by
  induction j generalizing f with
  | zero => simp [geomPairTupleExpect]
  | succ j ih =>
    simp only [geomPairTupleExpect]
    congr 1; funext c₀
    exact ih (fun l => f (c₀ :: l))

private theorem geomPairTupleExpect_take (j m : ℕ) (hjm : j ≤ m) (f : List ℕ → ℝ) :
    geomPairTupleExpect m (fun cs => f (cs.take j)) = geomPairTupleExpect j f := by
  induction j generalizing m f with
  | zero => simp [geomPairTupleExpect, geomPairTupleExpect_const]
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m' =>
      simp only [geomPairTupleExpect, List.take_succ_cons]
      congr 1; funext c
      exact ih m' (by omega) (fun l => f (c :: l))

private theorem geomPairExpect_eq_three :
    geomPairExpect (fun c => if c = 3 then (1 : ℝ) else 0) = 1 / 4 := by
  rw [geomPairExpect_eq_pascal_tsum]
  have hfn : (fun b : ℕ => pascalW b * (if b = 3 then (1 : ℝ) else 0)) =
      fun b => if b = 3 then (1 / 4 : ℝ) else 0 := by
    ext b; by_cases hb : b = 3
    · subst hb; simp [pascalW]; norm_num
    · simp [hb]
  rw [hfn, tsum_ite_eq]

private theorem firstThreeAfter_append_single (l : List ℕ) (c : ℕ) :
    firstThreeAfter l.length (l ++ [c]) = if c = 3 then some (l.length + 1) else none := by
  induction l with
  | nil =>
    simp only [List.length_nil, List.nil_append, firstThreeAfter, zero_add]
    split_ifs with hc
    · rfl
    · simp [firstThreeAfter]
  | cons a l ih =>
    simp only [List.length_cons, List.cons_append, firstThreeAfter, ih]
    split_ifs <;> rfl

private theorem firstThreeFrom_succ_append_three {j : ℕ} {l : List ℕ} (hl : l.length = j) (c : ℕ) :
    firstThreeFrom (j + 1) (l ++ [c]) = if c = 3 then some (j + 1) else none := by
  simp only [firstThreeFrom, Nat.add_sub_cancel]
  simpa [hl] using firstThreeAfter_append_single l c

theorem geomPairTupleExpect_sum_eq_eq_four_stopAt (j L₀ : ℕ) :
    geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) =
      4 * stopAt (j + 1) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] := by
  let F : ℕ → ℕ → List ℕ → ℝ := fun _ L _ => if L = L₀ + 3 then 1 else 0
  have hst := geomPairTupleExpect_firstThreeFrom_eq_stopAt (j + 1) (j + 1) (Nat.succ_pos j) F
    (fun _ _ _ => by dsimp [F]; split_ifs <;> norm_num)
    (fun _ _ _ => by dsimp [F]; split_ifs <;> norm_num)
  have hlhs :
      geomPairTupleExpect (j + 1) (fun cs =>
        match firstThreeFrom (j + 1) cs with
        | none => 0
        | some k => F k (cs.take k).sum (cs.drop k)) =
      (1 / 4 : ℝ) * geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) := by
    rw [geomPairTupleExpect_snoc j]
    have hcon : geomPairTupleExpect j (fun l =>
          geomPairExpect (fun c =>
            match firstThreeFrom (j + 1) (l ++ [c]) with
            | none => 0
            | some k => F k ((l ++ [c]).take k).sum ((l ++ [c]).drop k))) =
        geomPairTupleExpect j (fun l => (1 / 4 : ℝ) * (if l.sum = L₀ then 1 else 0)) := by
      refine geomPairTupleExpect_congr_len j _ _ fun l hl _ => ?_
      have hcon1 : geomPairExpect (fun c =>
            match firstThreeFrom (j + 1) (l ++ [c]) with
            | none => 0
            | some k => F k ((l ++ [c]).take k).sum ((l ++ [c]).drop k)) =
          geomPairExpect (fun c => (if l.sum = L₀ then (1 : ℝ) else 0) *
            (if c = 3 then (1 : ℝ) else 0)) := by
        congr 1; funext c
        rw [firstThreeFrom_succ_append_three hl c]
        by_cases hc : c = 3
        · subst hc
          have hlen_eq : (l ++ [3]).length = j + 1 := by simp [hl]
          simp only [↓reduceIte, ← hlen_eq, List.take_length]
          dsimp [F]; simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
          by_cases hs : l.sum = L₀ <;> simp [hs]
        · simp [hc]
      rw [hcon1, geomPairExpect_mul_left, geomPairExpect_eq_three, mul_comm]
    rw [hcon, geomPairTupleExpect_mul_const]
  have hrhs :
      (∑ k ∈ Finset.Icc (j + 1) (j + 1), ∑' L : ℕ,
        stopAt (j + 1) ![(k : ℤ), (L : ℤ)] * geomPairTupleExpect (j + 1 - k) (F k L)) =
      stopAt (j + 1) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] := by
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]
    have hfn : (fun L : ℕ => stopAt (j + 1) ![((j + 1 : ℕ) : ℤ), (L : ℤ)] *
        geomPairTupleExpect 0 (F (j + 1) L)) =
        fun L => if L = L₀ + 3 then stopAt (j + 1) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] else 0 := by
      ext L; simp only [geomPairTupleExpect, F]
      by_cases hL : L = L₀ + 3
      · subst hL; simp
      · simp [hL]
    rw [hfn, tsum_ite_eq]
  rw [hlhs, hrhs] at hst
  linarith

theorem geomPairTupleExpect_sum_eq_le :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ j L₀ : ℕ,
        geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
          4 * C * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
            taoG (j + 1) (c * |(L₀ + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|)) ∧
      (∀ (j : ℕ) (Δ : ℝ), 0 ≤ Δ →
        geomPairTupleExpect j (fun l => if Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)| then (1 : ℝ) else 0) ≤
          4 * C * taoG (j + 1) (c * Δ)) := by
  obtain ⟨c, C, hc, hC, hpt, htail⟩ := tao_lemma_7_7_stop
  refine ⟨c, C, hc, hC, ?_, ?_⟩
  · intro j L₀
    rw [geomPairTupleExpect_sum_eq_eq_four_stopAt]
    have h1 := hpt (j + 1) ![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)]
    have hmax : max ((j + 1 : ℕ) : ℝ) 1 = ((j + 1 : ℕ) : ℝ) :=
      max_eq_left (by exact_mod_cast (by omega : 1 ≤ j + 1))
    have hv1 : ((![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] 1 : ℤ) : ℝ) = (L₀ + 3 : ℝ) := by
      simp [Matrix.cons_val_one]
    have hv0 : ((![((j + 1 : ℕ) : ℤ), ((L₀ + 3 : ℕ) : ℤ)] 0 : ℤ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by
      simp [Matrix.cons_val_zero]
    rw [hmax, hv1, hv0, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one] at h1
    push_cast at h1 ⊢
    linarith
  · intro j Δ hΔ
    let F : ℕ → ℕ → List ℕ → ℝ := fun _ L _ => if Δ ≤ |(L : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| then 1 else 0
    have hst := geomPairTupleExpect_firstThreeFrom_eq_stopAt (j + 1) (j + 1) (Nat.succ_pos j) F
      (fun _ _ _ => by dsimp [F]; split_ifs <;> norm_num)
      (fun _ _ _ => by dsimp [F]; split_ifs <;> norm_num)
    have hlhs :
        (1 / 4 : ℝ) * geomPairTupleExpect j (fun l =>
            if Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)| then (1 : ℝ) else 0) ≤
          geomPairTupleExpect (j + 1) (fun cs =>
            match firstThreeFrom (j + 1) cs with
            | none => 0
            | some k => F k (cs.take k).sum (cs.drop k)) := by
      rw [geomPairTupleExpect_snoc j]
      have hmul : (1 / 4 : ℝ) * geomPairTupleExpect j (fun l =>
            if Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)| then (1 : ℝ) else 0) =
          geomPairTupleExpect j (fun l => (1 / 4 : ℝ) *
            (if Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)| then 1 else 0)) :=
        (geomPairTupleExpect_mul_const j _ _).symm
      rw [hmul]
      refine geomPairTupleExpect_mono_of_bd j 1 _ _
        (fun l _ _ => by split_ifs <;> norm_num)
        (fun l hl _ => ?_)
        (fun l hl _ => ?_)
      · have heq_ex : geomPairExpect (fun c =>
              (if Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)| then (1 : ℝ) else 0) *
                (if c = 3 then 1 else 0)) =
            (1 / 4 : ℝ) * (if Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)| then 1 else 0) := by
          rw [geomPairExpect_mul_left, geomPairExpect_eq_three, mul_comm]
        rw [← heq_ex]
        refine geomPairExpect_mono_of_bd 1
          (fun c _ => mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
          (fun c _ => ?_)
          (fun c _ => ?_)
        · rw [firstThreeFrom_succ_append_three hl c]
          by_cases hc : c = 3
          · subst hc
            have hlen_eq : (l ++ [3]).length = j + 1 := by simp [hl]
            simp only [↓reduceIte, ← hlen_eq, List.take_length]
            dsimp [F]; simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, mul_one]
            by_cases hcond : Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)|
            · have hdiff : Δ ≤ |((l.sum + 3 : ℕ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| := by
                have hcast : ((l.sum + 3 : ℕ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ) =
                    ((l.sum : ℝ) - 4 * (j : ℝ)) - 1 := by push_cast; ring
                rw [hcast]
                have h := abs_sub_abs_le_abs_sub ((l.sum : ℝ) - 4 * (j : ℝ)) 1
                rw [abs_one] at h; linarith
              simp only [hcond, hdiff, ↓reduceIte, le_rfl]
            · simp only [hcond, ↓reduceIte]; split_ifs <;> norm_num
          · simp [hc]
        · rw [firstThreeFrom_succ_append_three hl c]
          by_cases hc : c = 3
          · subst hc; simp only [↓reduceIte]; dsimp [F]; split_ifs <;> norm_num
          · simp [hc]
      · refine le_trans ?_ (le_of_eq (geomPairExpect_const' (1 : ℝ)))
        refine geomPairExpect_mono_of_bd 1
          (fun c _ => by
            rw [firstThreeFrom_succ_append_three hl c]
            by_cases hc : c = 3
            · subst hc; simp only [↓reduceIte]; dsimp [F]; split_ifs <;> norm_num
            · simp [hc])
          (fun c _ => by
            rw [firstThreeFrom_succ_append_three hl c]
            by_cases hc : c = 3
            · subst hc; simp only [↓reduceIte]; dsimp [F]; split_ifs <;> norm_num
            · simp [hc])
          (fun _ _ => le_rfl)
    have hrhs_le :
        (∑ k ∈ Finset.Icc (j + 1) (j + 1), ∑' L : ℕ,
          stopAt (j + 1) ![(k : ℤ), (L : ℤ)] * geomPairTupleExpect (j + 1 - k) (F k L)) ≤
        C * taoG (j + 1) (c * Δ) := by
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]
      have hfn : (fun L : ℕ => stopAt (j + 1) ![((j + 1 : ℕ) : ℤ), (L : ℤ)] *
          geomPairTupleExpect 0 (F (j + 1) L)) =
          fun L : ℕ => if Δ ≤ |((L : ℤ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| then
            stopAt (j + 1) ![((j + 1 : ℕ) : ℤ), (L : ℤ)] else 0 := by
        ext L; simp only [geomPairTupleExpect, F]
        by_cases hL : Δ ≤ |((L : ℕ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|
        · have hL' : Δ ≤ |((L : ℤ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| := by simpa using hL
          simp [hL, hL']
        · have hL' : ¬ Δ ≤ |((L : ℤ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| := by simpa using hL
          simp [hL, hL']
      rw [hfn]
      let Gv : (Fin 2 → ℤ) → ℝ := fun v =>
        if Δ ≤ |(v 1 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| then stopAt (j + 1) v else 0
      have hGv_sum : Summable Gv :=
        Summable.of_nonneg_of_le
          (fun v => by dsimp [Gv]; split_ifs; exact stopAt_nonneg _ _; exact le_rfl)
          (fun v => by dsimp [Gv]; split_ifs; exact le_rfl; exact stopAt_nonneg _ _)
          (stopAt_isDiscretePMF (j + 1)).summable
      have hinj : Function.Injective (fun L : ℕ => ![((j + 1 : ℕ) : ℤ), (L : ℤ)]) := by
        intro a b hab
        have h1 : (a : ℤ) = (b : ℤ) := by
          have hc := congrFun hab 1
          simpa [Matrix.cons_val_one] using hc
        exact Int.ofNat.inj h1
      have hcomp_eq : (fun L : ℕ => if Δ ≤ |((L : ℤ) : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| then
            stopAt (j + 1) ![((j + 1 : ℕ) : ℤ), (L : ℤ)] else 0) =
          fun L : ℕ => Gv ![((j + 1 : ℕ) : ℤ), (L : ℤ)] := by
        ext L; dsimp [Gv]; simp [Matrix.cons_val_one]
      rw [hcomp_eq]
      have htsum_le : ∑' L : ℕ, Gv ![((j + 1 : ℕ) : ℤ), (L : ℤ)] ≤ ∑' v : Fin 2 → ℤ, Gv v :=
        tsum_comp_le_tsum_of_inj hGv_sum (fun v => by dsimp [Gv]; split_ifs; exact stopAt_nonneg _ _; exact le_rfl) hinj
      exact htsum_le.trans (htail (j + 1) Δ hΔ)
    have h4 : (4 : ℝ) * ((1 / 4 : ℝ) * geomPairTupleExpect j (fun l =>
        if Δ + 1 ≤ |(l.sum : ℝ) - 4 * (j : ℝ)| then (1 : ℝ) else 0)) ≤
        4 * (C * taoG (j + 1) (c * Δ)) := by linarith [hst, hlhs, hrhs_le]
    linarith

private theorem taoG_le_two (n : ℕ) (x : ℝ) : taoG n x ≤ 2 := by
  unfold taoG
  split_ifs
  · exact le_trans (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])) (by norm_num)
  · have h1 : Real.exp (-(x ^ 2 / (n : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])
    linarith

private theorem geomPairTupleExpect_finset_sum_le {α : Type*} (S : Finset α) (m : ℕ)
    (F : α → List ℕ → ℝ) (hF0 : ∀ a cs, 0 ≤ F a cs) (hF1 : ∀ a cs, F a cs ≤ 1) :
    geomPairTupleExpect m (fun cs => ∑ a ∈ S, F a cs) ≤
      ∑ a ∈ S, geomPairTupleExpect m (F a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [geomPairTupleExpect_const]
  | @insert a s has ih =>
    have hsum_bd : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
        0 ≤ (∑ b ∈ s, F b cs) ∧ (∑ b ∈ s, F b cs) ≤ (s.card + 1 : ℝ) := fun cs _ _ =>
      ⟨Finset.sum_nonneg fun b _ => hF0 b cs,
        le_trans (Finset.sum_le_card_nsmul _ _ 1 fun b _ => hF1 b cs) (by simp only [nsmul_eq_mul, mul_one]; linarith)⟩
    have ha_bd : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
        0 ≤ F a cs ∧ F a cs ≤ (s.card + 1 : ℝ) := fun cs _ _ =>
      ⟨hF0 a cs, le_trans (hF1 a cs) (by linarith [Nat.cast_nonneg (α := ℝ) s.card])⟩
    have hadd := geomPairTupleExpect_add_of_bd m (s.card + 1 : ℝ) (F a) (fun cs => ∑ b ∈ s, F b cs)
      ha_bd hsum_bd
    have hcon : geomPairTupleExpect m (fun cs => ∑ x ∈ insert a s, F x cs) =
        geomPairTupleExpect m (fun cs => F a cs + ∑ b ∈ s, F b cs) :=
      geomPairTupleExpect_congr_len m _ _ fun cs _ _ => Finset.sum_insert has
    rw [hcon, hadd, Finset.sum_insert has]
    linarith

/-- Uniform per-step jump upper bound `c ≤ C_max`. -/
def HasSmallJumps (C_max : ℕ) (cs : List ℕ) : Prop :=
  ∀ c ∈ cs, c ≤ C_max

private theorem wall_symRep_preserved {n k_x l_x j : ℕ} (hk15 : 15 ≤ k_x - 2 * j) (hk : k_x ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k_x l_x ξ)
    (hj_dx : 16 * j ≤ 5 * pointVal2 n k_x l_x ξ) :
    symRepAt n (k_x - 2 * j) (pointWall n k_x l_x ξ) ξ = sgnUnitAt n k_x l_x ξ ∧
      (symRepAt n (k_x - 2 * j) (pointWall n k_x l_x ξ) ξ).natAbs % 2 = 1 ∧
      |symRepAt n (k_x - 2 * j) (pointWall n k_x l_x ξ) ξ| < (3 : ℤ) ^ (k_x - 2 * j - 12) := by
  set d_x := pointVal2 n k_x l_x ξ
  set l_wall := pointWall n k_x l_x ξ
  set r := symRepAt n k_x l_x ξ
  set sgnU := sgnUnitAt n k_x l_x ξ
  have hr_ne : r ≠ 0 := by
    simp only [r, symRepAt, hk, ↓reduceDIte]
    exact symRep_unit_ne_zero (by omega) hk hξ
  have hr_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
  have hfact : 2 ^ d_x * oddPartAt n k_x l_x ξ = r.natAbs := two_pow_val2_mul_oddPart r.natAbs hr_pos
  have hu_odd : oddPartAt n k_x l_x ξ % 2 = 1 := oddPart_odd r.natAbs hr_pos
  have hsgn_mul : (2 : ℤ) ^ d_x * sgnU = r := by
    have hnat : ((2 ^ d_x * oddPart r.natAbs : ℕ) : ℤ) = (r.natAbs : ℤ) := congrArg Nat.cast hfact
    dsimp [sgnU, sgnUnitAt, oddPartAt]
    change (2 : ℤ) ^ d_x * (if 0 ≤ r then (oddPart r.natAbs : ℤ) else -(oddPart r.natAbs : ℤ)) = r
    split_ifs with hr0
    · rw [Int.natAbs_of_nonneg hr0] at hnat; push_cast at hnat ⊢; exact hnat
    · have hrneg : r ≤ 0 := le_of_not_ge hr0
      have hneg : (r.natAbs : ℤ) = -r := Int.ofNat_natAbs_of_nonpos hrneg
      rw [hneg] at hnat; push_cast at hnat; rw [mul_neg]; linarith
  have hpow32 : (3 : ℤ) ^ (2 * j) ≤ (2 : ℤ) ^ d_x := by
    have hnat : 3 ^ (2 * j) ≤ 2 ^ d_x := by
      refine (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp ?_
      calc (3 ^ (2 * j)) ^ 5 = (3 ^ 10) ^ j := by rw [← pow_mul, ← pow_mul, show 2 * j * 5 = 10 * j by ring]
        _ ≤ (2 ^ 16) ^ j := Nat.pow_le_pow_left (by decide : 3 ^ 10 ≤ 2 ^ 16) j
        _ = 2 ^ (16 * j) := by rw [← pow_mul]
        _ ≤ 2 ^ (5 * d_x) := Nat.pow_le_pow_right (by decide) hj_dx
        _ = (2 ^ d_x) ^ 5 := by rw [← pow_mul, mul_comm d_x 5]
    exact_mod_cast hnat
  have hr_bd : |r| < (3 : ℤ) ^ (k_x - 12) := (isBlack_iff_symRepAt.mp hb).2.2
  have hsgn_bd : |sgnU| < (3 : ℤ) ^ (k_x - 2 * j - 12) := by
    have hmul : (3 : ℤ) ^ (2 * j) * |sgnU| ≤ (2 : ℤ) ^ d_x * |sgnU| :=
      mul_le_mul_of_nonneg_right hpow32 (abs_nonneg _)
    have heq_r : (2 : ℤ) ^ d_x * |sgnU| = |r| := by
      calc (2 : ℤ) ^ d_x * |sgnU| = |(2 : ℤ) ^ d_x| * |sgnU| := by
              rw [abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) d_x)]
        _ = |(2 : ℤ) ^ d_x * sgnU| := (abs_mul _ _).symm
        _ = |r| := by rw [hsgn_mul]
    have hk_eq : (3 : ℤ) ^ (k_x - 12) = (3 : ℤ) ^ (2 * j) * (3 : ℤ) ^ (k_x - 2 * j - 12) := by
      rw [← pow_add, show 2 * j + (k_x - 2 * j - 12) = k_x - 12 by omega]
    have hlt : (3 : ℤ) ^ (2 * j) * |sgnU| < (3 : ℤ) ^ (2 * j) * (3 : ℤ) ^ (k_x - 2 * j - 12) := by
      linarith
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have h2sgn : 2 * |sgnU| < (3 : ℤ) ^ (k_x - 2 * j) := by
    have h1 : (3 : ℤ) ^ (k_x - 2 * j) = (3 : ℤ) ^ 12 * (3 : ℤ) ^ (k_x - 2 * j - 12) := by
      rw [← pow_add, show 12 + (k_x - 2 * j - 12) = k_x - 2 * j by omega]
    rw [h1]
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (k_x - 2 * j - 12),
      show (2 : ℤ) < (3 : ℤ) ^ 12 by norm_num]
  have hk2j_le : k_x - 2 * j ≤ n := by omega
  have : NeZero (3 ^ k_x) := ⟨pow_ne_zero k_x (by norm_num)⟩
  have : NeZero (3 ^ (k_x - 2 * j)) := ⟨pow_ne_zero (k_x - 2 * j) (by norm_num)⟩
  have hz_eq : (sgnU : ZMod (3 ^ (k_x - 2 * j))) =
      projMod3Pow n (k_x - 2 * j) hk2j_le (ξ * (halfMod3Pow n) ^ l_wall) := by
    let ψ : ZMod (3 ^ k_x) →+* ZMod (3 ^ (k_x - 2 * j)) :=
      ZMod.castHom (pow_dvd_pow 3 (by omega : k_x - 2 * j ≤ k_x)) (ZMod (3 ^ (k_x - 2 * j)))
    have hrz : (r : ZMod (3 ^ (k_x - 2 * j))) =
        projMod3Pow n (k_x - 2 * j) hk2j_le (ξ * (halfMod3Pow n) ^ l_x) := by
      have h1 := congrArg ψ (symRep_zmod (3 ^ k_x) (projMod3Pow n k_x hk (ξ * (halfMod3Pow n) ^ l_x)))
      rw [projMod3Pow_comp' (by omega) hk, map_intCast] at h1
      simpa [r, symRepAt, hk] using h1
    have hmul_z : (2 : ZMod (3 ^ (k_x - 2 * j))) ^ d_x * (sgnU : ZMod (3 ^ (k_x - 2 * j))) =
        (r : ZMod (3 ^ (k_x - 2 * j))) := by
      have h := congrArg (Int.cast : ℤ → ZMod (3 ^ (k_x - 2 * j))) hsgn_mul
      push_cast at h; exact h
    have hhalf := projMod3Pow_halfMod3Pow n (k_x - 2 * j) hk2j_le
    have hinv : (halfMod3Pow (k_x - 2 * j)) ^ d_x * (2 : ZMod (3 ^ (k_x - 2 * j))) ^ d_x = 1 := by
      rw [← mul_pow, mul_comm (halfMod3Pow (k_x - 2 * j)) 2, two_mul_halfMod3Pow (k_x - 2 * j), one_pow]
    have hlw : l_wall = l_x + d_x := rfl
    calc (sgnU : ZMod (3 ^ (k_x - 2 * j)))
        = ((halfMod3Pow (k_x - 2 * j)) ^ d_x * (2 : ZMod (3 ^ (k_x - 2 * j))) ^ d_x) *
            (sgnU : ZMod (3 ^ (k_x - 2 * j))) := by rw [hinv, one_mul]
      _ = (halfMod3Pow (k_x - 2 * j)) ^ d_x *
            ((2 : ZMod (3 ^ (k_x - 2 * j))) ^ d_x * (sgnU : ZMod (3 ^ (k_x - 2 * j)))) := mul_assoc _ _ _
      _ = (halfMod3Pow (k_x - 2 * j)) ^ d_x *
            projMod3Pow n (k_x - 2 * j) hk2j_le (ξ * (halfMod3Pow n) ^ l_x) := by rw [hmul_z, hrz]
      _ = (halfMod3Pow (k_x - 2 * j)) ^ d_x *
            (projMod3Pow n (k_x - 2 * j) hk2j_le ξ * (halfMod3Pow (k_x - 2 * j)) ^ l_x) := by
          rw [map_mul, map_pow, hhalf]
      _ = projMod3Pow n (k_x - 2 * j) hk2j_le ξ * (halfMod3Pow (k_x - 2 * j)) ^ l_wall := by
          rw [hlw, pow_add]; ring
      _ = projMod3Pow n (k_x - 2 * j) hk2j_le (ξ * (halfMod3Pow n) ^ l_wall) := by
          rw [map_mul, map_pow, hhalf]
  have hsym : symRepAt n (k_x - 2 * j) l_wall ξ = sgnU := by
    simp only [symRepAt, hk2j_le, ↓reduceDIte]
    rw [← hz_eq]
    exact symRep_eq_of_abs_lt (3 ^ (k_x - 2 * j)) sgnU h2sgn
  have hodd : sgnU.natAbs % 2 = 1 := by
    have hu_abs : sgnU.natAbs = oddPartAt n k_x l_x ξ := by
      dsimp [sgnU, sgnUnitAt]; split_ifs <;> simp
    rw [hu_abs]; exact hu_odd
  exact ⟨hsym, by rw [hsym]; exact hodd, by rw [hsym]; exact hsgn_bd⟩

private noncomputable def badStripSet (n k_x l_x T D_y j_lo j_hi : ℕ) (ξ : ZMod (3 ^ n)) : Finset ℕ :=
  (Finset.Icc j_lo j_hi).filter fun j =>
    ∃ t ∈ Finset.Icc 1 T,
      isBlack n (k_x - 2 * j) (pointWall n k_x l_x ξ + t) ξ ∧
        D_y ≤ pointVal2 n (k_x - 2 * j) (pointWall n k_x l_x ξ + t) ξ

private theorem badS_strip_diam_lt_T {n k_x l_x T D_y j_lo j_hi : ℕ} {ξ : ZMod (3 ^ n)}
    (hk : k_x ≤ n) (h2T : 2 * T ≤ D_y) (h8D : 8 ≤ D_y)
    (hstep : j_hi - j_lo ≤ D_y / 8)
    (hk15 : 15 ≤ k_x - 2 * j_hi) (hj_dx : 16 * j_hi ≤ 5 * pointVal2 n k_x l_x ξ)
    (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k_x l_x ξ)
    {j₁ j₂ : ℕ} (hj₁ : j₁ ∈ badStripSet n k_x l_x T D_y j_lo j_hi ξ)
    (hj₂ : j₂ ∈ badStripSet n k_x l_x T D_y j_lo j_hi ξ) (hj₁₂ : j₁ ≤ j₂) :
    j₂ - j₁ < T := by
  unfold badStripSet at hj₁ hj₂
  simp only [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
  rcases hj₁.2 with ⟨t₁, ht₁, hb₁, hS₁⟩
  rcases hj₂.2 with ⟨t₂, ht₂, hb₂, hS₂⟩
  set l_wall := pointWall n k_x l_x ξ
  have hw1 := wall_symRep_preserved (by omega : 15 ≤ k_x - 2 * j₂) hk hξ hb (by omega)
  have hw2 := wall_symRep_preserved (by omega : 15 ≤ k_x - 2 * j₁) hk hξ hb (by omega)
  have hvc := vertical_concentration_after_wall
    (k₁ := k_x - 2 * j₂) (k₂ := k_x - 2 * j₁) (l_wall := l_wall)
    (t₁ := t₂) (t₂ := t₁) (T := T) (S := D_y) (H := 2 * (D_y / 8))
    (by omega) (by omega) (by omega) (by omega)
    ht₂.1 ht₂.2 ht₁.1 ht₁.2 (by omega) hξ hb₂ hb₁ hS₂ hS₁
    hw1.2.1 (hw1.1.trans hw2.1.symm) hw1.2.2
  omega

section
open Classical

private def stripHitEv (n k_x l_x T C_max D_y j_lo j_hi : ℕ) (ξ : ZMod (3 ^ n)) (rem : List ℕ) : Prop :=
  HasSmallJumps C_max rem ∧
    ∃ j ∈ badStripSet n k_x l_x T D_y j_lo j_hi ξ,
      ∃ t ∈ Finset.Icc 1 T, (rem.take j).sum = pointVal2 n k_x l_x ξ + t

private theorem strip_hit_prob_le {n k_x l_x T C_max D_y m_rem j_lo j_hi : ℕ} {ξ : ZMod (3 ^ n)}
    (hk : k_x ≤ n) (h2T : 2 * T ≤ D_y) (h8D : 8 ≤ D_y)
    (hstep : j_hi - j_lo ≤ D_y / 8)
    (hjm : j_hi ≤ m_rem) (hm15 : 2 * m_rem + 15 ≤ k_x)
    (hj_lo_dx : pointVal2 n k_x l_x ξ / 8 ≤ j_lo)
    (hj_hi_dx : 16 * j_hi ≤ 5 * pointVal2 n k_x l_x ξ)
    (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k_x l_x ξ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hpt : ∀ j L₀ : ℕ, geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
      4 * C * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
        taoG (j + 1) (c * |(L₀ + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|)) :
    geomPairTupleExpect m_rem (fun rem =>
      if stripHitEv n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0) ≤
      8 * C * ((T * (C_max + 1) : ℕ) : ℝ) *
        ((((pointVal2 n k_x l_x ξ / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
  set d_x := pointVal2 n k_x l_x ξ
  set Bset := badStripSet n k_x l_x T D_y j_lo j_hi ξ
  by_cases hne : Bset.Nonempty
  · set j₀ := Bset.min' hne
    have hj₀_mem : j₀ ∈ Bset := Finset.min'_mem Bset hne
    have hj₀_bounds : j_lo ≤ j₀ ∧ j₀ ≤ j_hi := by
      have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀_mem).1
      exact h
    have hj₀_m : j₀ ≤ m_rem := le_trans hj₀_bounds.2 hjm
    let L_win : Finset ℕ := Finset.Icc (d_x + 1 - T * C_max) (d_x + T)
    have hL_card : L_win.card ≤ T * (C_max + 1) := by
      have hmul : T * (C_max + 1) = T * C_max + T := by ring
      rw [Nat.card_Icc]; omega
    have hmono :
        geomPairTupleExpect m_rem (fun rem =>
          if stripHitEv n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m_rem (fun rem => ∑ L₀ ∈ L_win,
          if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0) := by
      refine geomPairTupleExpect_mono_of_bd m_rem ((L_win.card + 1 : ℕ) : ℝ) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun rem hlen _ => ?_)
        (fun rem _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun L₀ _ => by split_ifs <;> norm_num)
          (by simp only [nsmul_eq_mul, mul_one]; push_cast; linarith))
      by_cases hcond : stripHitEv n k_x l_x T C_max D_y j_lo j_hi ξ rem
      · simp only [hcond, ↓reduceIte]
        rcases hcond with ⟨hsmall, j, hj_mem, t, ht_mem, hsum_j⟩
        have ht_bd := Finset.mem_Icc.mp ht_mem
        have hj_bd := Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1
        have hj₀_le_j : j₀ ≤ j := Finset.min'_le Bset j hj_mem
        have hj_diff_lt : j - j₀ < T :=
          badS_strip_diam_lt_T hk h2T h8D hstep (by omega) hj_hi_dx hξ hb hj₀_mem hj_mem hj₀_le_j
        have hdrop_le : ((rem.drop j₀).take (j - j₀)).sum ≤ T * C_max := by
          have hle_c : ∀ x ∈ (rem.drop j₀).take (j - j₀), x ≤ C_max := fun x hx =>
            hsmall x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
          have hs := List.sum_le_length_nsmul ((rem.drop j₀).take (j - j₀)) C_max hle_c
          have hlen_d : ((rem.drop j₀).take (j - j₀)).length ≤ T := by
            have := List.length_take_le (j - j₀) (rem.drop j₀); omega
          exact le_trans hs (by simpa [smul_eq_mul] using Nat.mul_le_mul_right C_max hlen_d)
        have htake_eq : (rem.take j).sum = (rem.take j₀).sum + ((rem.drop j₀).take (j - j₀)).sum := by
          have hsplit : rem.take j = rem.take j₀ ++ (rem.drop j₀).take (j - j₀) := by
            have h1 : rem.take (j₀ + (j - j₀)) = rem.take j₀ ++ (rem.drop j₀).take (j - j₀) :=
              List.take_add
            rwa [Nat.add_sub_cancel' hj₀_le_j] at h1
          rw [hsplit, List.sum_append]
        have hL₀_mem : (rem.take j₀).sum ∈ L_win := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h1_le : (1 : ℝ) ≤ if (rem.take j₀).sum = (rem.take j₀).sum then (1 : ℝ) else 0 := by simp
        exact le_trans h1_le (Finset.single_le_sum
          (f := fun L₀ => if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hL₀_mem)
      · simp only [hcond, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hsum_le :
        geomPairTupleExpect m_rem (fun rem => ∑ L₀ ∈ L_win,
          if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0) ≤
        ∑ L₀ ∈ L_win, geomPairTupleExpect m_rem (fun rem =>
          if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0) :=
      geomPairTupleExpect_finset_sum_le L_win m_rem _ (fun _ _ => by split_ifs <;> norm_num)
        (fun _ _ => by split_ifs <;> norm_num)
    have hterm_le : ∀ L₀ ∈ L_win,
        geomPairTupleExpect m_rem (fun rem => if (rem.take j₀).sum = L₀ then (1 : ℝ) else 0) ≤
          8 * C * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
      intro L₀ _
      rw [geomPairTupleExpect_take j₀ m_rem hj₀_m (fun l => if l.sum = L₀ then (1 : ℝ) else 0)]
      have h1 := hpt j₀ L₀
      have hG2 := taoG_le_two (j₀ + 1) (c * |(L₀ + 3 : ℝ) - 4 * ((j₀ + 1 : ℕ) : ℝ)|)
      have hj₀_ge : (((d_x / 8 : ℕ) : ℝ) + 1) ≤ (j₀ + 1 : ℝ) := by
        exact_mod_cast (by omega : d_x / 8 + 1 ≤ j₀ + 1)
      have hrpow_le : ((j₀ + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ≤ ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hj₀_ge (by norm_num)
      calc geomPairTupleExpect j₀ (fun l => if l.sum = L₀ then (1 : ℝ) else 0)
          ≤ 4 * C * ((j₀ + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * 2 := by
            refine le_trans h1 (mul_le_mul_of_nonneg_left hG2 (by positivity))
        _ = 8 * C * ((j₀ + 1 : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ 8 * C * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    have htot := le_trans (le_trans hmono hsum_le) (Finset.sum_le_card_nsmul _ _ _ hterm_le)
    simp only [nsmul_eq_mul] at htot
    refine le_trans htot ?_
    have hcard_r : (L_win.card : ℝ) ≤ ((T * (C_max + 1) : ℕ) : ℝ) := by exact_mod_cast hL_card
    calc (L_win.card : ℝ) * (8 * C * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))))
        ≤ ((T * (C_max + 1) : ℕ) : ℝ) * (8 * C * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = 8 * C * ((T * (C_max + 1) : ℕ) : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by ring
  · have hzero : geomPairTupleExpect m_rem (fun rem =>
        if stripHitEv n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0) = 0 := by
      have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
      have hcon : geomPairTupleExpect m_rem (fun rem =>
            if stripHitEv n k_x l_x T C_max D_y j_lo j_hi ξ rem then (1 : ℝ) else 0) =
          geomPairTupleExpect m_rem (fun _ => (0 : ℝ)) := by
        refine geomPairTupleExpect_congr_len m_rem _ _ fun rem _ _ => ?_
        have hnot : ¬ stripHitEv n k_x l_x T C_max D_y j_lo j_hi ξ rem :=
          fun ⟨_, j, hj, _⟩ => by rw [show badStripSet n k_x l_x T D_y j_lo j_hi ξ = ∅ from hemp] at hj; exact Finset.notMem_empty j hj
        simp [hnot]
      rw [hcon, geomPairTupleExpect_const]
    rw [hzero]
    positivity

private theorem window_strip_algebra (d_x T D_y L_cut K_c N_strips TC : ℕ) {C : ℝ}
    (hC : 0 < C) (hL1 : 1 ≤ L_cut) (hKc1 : 1 ≤ K_c) (hdx_pos : 1 ≤ d_x)
    (hN_bound : (N_strips : ℝ) ≤ 3 + 4 * ((K_c * L_cut * (Nat.sqrt (d_x + 1) + 1) : ℕ) : ℝ) / (D_y : ℝ)) :
    (N_strips : ℝ) * (8 * C * (TC : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) ≤
      256 * (K_c : ℝ) * C * (TC : ℝ) *
        (1 / Real.sqrt (d_x + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) := by
  have hrpow_dx : ((d_x / 8 : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 4 / Real.sqrt (d_x + 1 : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (d_x + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [le_div_iff₀ hsq_pos]
    have hsq16 : (d_x + 1 : ℝ) ≤ 16 * ((d_x / 8 : ℕ) + 1 : ℝ) := by
      have : d_x + 1 ≤ 16 * (d_x / 8 + 1) := by omega
      exact_mod_cast this
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_le : Real.sqrt (d_x + 1 : ℝ) ≤ 4 * Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ) := by
      calc Real.sqrt (d_x + 1 : ℝ) ≤ Real.sqrt (16 * ((d_x / 8 : ℕ) + 1 : ℝ)) := Real.sqrt_le_sqrt hsq16
        _ = 4 * Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ) := by rw [Real.sqrt_mul (by norm_num), h16]
    have hrp_eq : ((d_x / 8 : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
    rw [hrp_eq]
    calc (Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ))⁻¹ * Real.sqrt (d_x + 1 : ℝ)
        ≤ (Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ))⁻¹ * (4 * Real.sqrt ((d_x / 8 : ℕ) + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 4 := by
          rw [← mul_assoc, mul_comm _ 4, mul_assoc,
            inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), mul_one]
  have hsqrt_nat : ((Nat.sqrt (d_x + 1) : ℝ) + 1) ≤ 2 * Real.sqrt (d_x + 1 : ℝ) := by
    have h1 : 1 ≤ Real.sqrt (d_x + 1 : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d_x + 1))
    have h2 : (Nat.sqrt (d_x + 1) : ℝ) ≤ Real.sqrt (d_x + 1 : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le (d_x + 1))
    linarith
  have hΔ_div_sqrt : ((K_c * L_cut * (Nat.sqrt (d_x + 1) + 1) : ℕ) : ℝ) / Real.sqrt (d_x + 1 : ℝ) ≤
      2 * (K_c : ℝ) * (L_cut : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (d_x + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hsq_pos]
    push_cast
    calc (K_c : ℝ) * (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1)
        ≤ (K_c : ℝ) * (L_cut : ℝ) * (2 * Real.sqrt (d_x + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_nat (by positivity)
      _ = 2 * (K_c : ℝ) * (L_cut : ℝ) * Real.sqrt (d_x + 1 : ℝ) := by ring
  have hmid : 8 * C * (TC : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ≤
      32 * C * (TC : ℝ) / Real.sqrt (d_x + 1 : ℝ) := by
    calc 8 * C * (TC : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
        ≤ 8 * C * (TC : ℝ) * (4 / Real.sqrt (d_x + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_dx (by positivity)
      _ = 32 * C * (TC : ℝ) / Real.sqrt (d_x + 1 : ℝ) := by ring
  have h32_prod := mul_le_mul hN_bound hmid (by positivity) (by positivity)
  refine le_trans h32_prod ?_
  have hKc_r : (1 : ℝ) ≤ (K_c : ℝ) := by exact_mod_cast hKc1
  calc (3 + 4 * ((K_c * L_cut * (Nat.sqrt (d_x + 1) + 1) : ℕ) : ℝ) / (D_y : ℝ)) *
          (32 * C * (TC : ℝ) / Real.sqrt (d_x + 1 : ℝ))
      = 96 * C * (TC : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ)) +
          128 * C * (TC : ℝ) *
            ((((K_c * L_cut * (Nat.sqrt (d_x + 1) + 1) : ℕ) : ℝ) / Real.sqrt (d_x + 1 : ℝ)) / (D_y : ℝ)) := by
        ring
    _ ≤ 256 * (K_c : ℝ) * C * (TC : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ)) +
          128 * C * (TC : ℝ) * ((2 * (K_c : ℝ) * (L_cut : ℝ)) / (D_y : ℝ)) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hΔ_div_sqrt (by positivity)) (by positivity))
        have h96 : 96 * C ≤ 256 * (K_c : ℝ) * C := by nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h96 (by positivity)) (by positivity)
    _ = 256 * (K_c : ℝ) * C * (TC : ℝ) * (1 / Real.sqrt (d_x + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) := by
        ring

private theorem n_strips_real_le (j_min j_max Δ T D_y : ℕ) (h2T : 2 * T ≤ D_y) (h8D : 8 ≤ D_y)
    (hj_diff : j_max - j_min ≤ (2 * Δ + T) / 4 + 1) :
    (((j_max - j_min) / (D_y / 8 + 1) + 1 : ℕ) : ℝ) ≤ 3 + 4 * (Δ : ℝ) / (D_y : ℝ) := by
  set stepW := D_y / 8 + 1
  have hstep_ge : D_y ≤ 8 * stepW := by dsimp [stepW]; omega
  have hdiv_r : (((j_max - j_min) / stepW + 1 : ℕ) : ℝ) ≤
      1 + ((j_max - j_min : ℕ) : ℝ) / (stepW : ℝ) := by
    have hdiv : (((j_max - j_min) / stepW : ℕ) : ℝ) ≤ ((j_max - j_min : ℕ) : ℝ) / (stepW : ℝ) :=
      Nat.cast_div_le
    push_cast; linarith
  have hstep_pos : (0 : ℝ) < (stepW : ℝ) := by positivity
  have hDy_pos : (0 : ℝ) < (D_y : ℝ) := by positivity
  have hj_r : ((j_max - j_min : ℕ) : ℝ) ≤ (2 * (Δ : ℝ) + (T : ℝ)) / 4 + 1 := by
    have h1 : ((j_max - j_min : ℕ) : ℝ) ≤ (((2 * Δ + T) / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast hj_diff
    have h2 : (((2 * Δ + T) / 4 : ℕ) : ℝ) ≤ (2 * (Δ : ℝ) + (T : ℝ)) / 4 := by
      have : (4 : ℝ) * (((2 * Δ + T) / 4 : ℕ) : ℝ) ≤ 2 * (Δ : ℝ) + (T : ℝ) := by
        exact_mod_cast Nat.mul_div_le (2 * Δ + T) 4
      linarith
    push_cast at h1; linarith
  have hinv : (stepW : ℝ)⁻¹ ≤ 8 / (D_y : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hstep_pos hDy_pos]
    have : (D_y : ℝ) ≤ 8 * (stepW : ℝ) := by exact_mod_cast hstep_ge
    linarith
  have hterm1 : ((j_max - j_min : ℕ) : ℝ) / (stepW : ℝ) ≤ (4 * (Δ : ℝ) + 2 * (T : ℝ) + 8) / (D_y : ℝ) := by
    calc ((j_max - j_min : ℕ) : ℝ) / (stepW : ℝ)
        = ((j_max - j_min : ℕ) : ℝ) * (stepW : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((2 * (Δ : ℝ) + (T : ℝ)) / 4 + 1) * (8 / (D_y : ℝ)) :=
        mul_le_mul hj_r hinv (by positivity) (by positivity)
      _ = (4 * (Δ : ℝ) + 2 * (T : ℝ) + 8) / (D_y : ℝ) := by ring
  have h2_bound : (2 * (T : ℝ) + 8) / (D_y : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hDy_pos]
    have h1 : (2 * T : ℝ) ≤ (D_y : ℝ) := by exact_mod_cast h2T
    have h2 : (8 : ℝ) ≤ (D_y : ℝ) := by exact_mod_cast h8D
    linarith
  have hsplit_div : (4 * (Δ : ℝ) + 2 * (T : ℝ) + 8) / (D_y : ℝ) =
      4 * (Δ : ℝ) / (D_y : ℝ) + (2 * (T : ℝ) + 8) / (D_y : ℝ) := by ring
  linarith

/-- Event that a small-jump suffix `rem` after black point `(k_x, l_x)` hits a black large triangle
    (`pointVal2 ≥ D_y`) within `[l_wall + 1, l_wall + T]`. -/
def HitLargeTriangle (n k_x l_x T C_max D_y m_rem : ℕ) (ξ : ZMod (3 ^ n)) (rem : List ℕ) : Prop :=
  HasSmallJumps C_max rem ∧ ∃ j ≤ m_rem, ∃ t ∈ Finset.Icc 1 T,
    (rem.take j).sum = pointVal2 n k_x l_x ξ + t ∧
      isBlack n (k_x - 2 * j) (pointWall n k_x l_x ξ + t) ξ ∧
      D_y ≤ pointVal2 n (k_x - 2 * j) (pointWall n k_x l_x ξ + t) ξ

private theorem window_q_strip_bound (n k_x l_x T C_max D_y m_rem j_min j_max H_step stepW q : ℕ)
    {ξ : ZMod (3 ^ n)} {c C : ℝ}
    (hk : k_x ≤ n) (h2T : 2 * T ≤ D_y) (h8D : 8 ≤ D_y) (hHstep : H_step ≤ D_y / 8)
    (hm15 : 2 * m_rem + 15 ≤ k_x) (hj_min_dx : pointVal2 n k_x l_x ξ / 8 ≤ j_min)
    (hj_max_dx : 16 * j_max ≤ 5 * pointVal2 n k_x l_x ξ)
    (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k_x l_x ξ) (hc : 0 < c) (hC : 0 < C)
    (hpt : ∀ j L₀ : ℕ, geomPairTupleExpect j (fun l => if l.sum = L₀ then (1 : ℝ) else 0) ≤
      4 * C * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
        taoG (j + 1) (c * |(L₀ + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|)) :
    geomPairTupleExpect m_rem (fun rem =>
      if stripHitEv n k_x l_x T C_max D_y (j_min + q * stepW)
          (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ rem then (1 : ℝ) else 0) ≤
      8 * C * ((T * (C_max + 1) : ℕ) : ℝ) *
        ((((pointVal2 n k_x l_x ξ / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
  by_cases hle : j_min + q * stepW ≤ min (min (j_min + q * stepW + H_step) j_max) m_rem
  · refine strip_hit_prob_le (j_lo := j_min + q * stepW)
      (j_hi := min (min (j_min + q * stepW + H_step) j_max) m_rem)
      hk h2T h8D ?_ (min_le_right _ _) hm15 (by omega) ?_ hξ hb hc hC hpt
    · have : min (min (j_min + q * stepW + H_step) j_max) m_rem ≤ j_min + q * stepW + H_step :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      omega
    · have : min (min (j_min + q * stepW + H_step) j_max) m_rem ≤ j_max :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      omega
  · have hemp : badStripSet n k_x l_x T D_y (j_min + q * stepW)
        (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hmem := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      omega
    have hzero : geomPairTupleExpect m_rem (fun rem =>
        if stripHitEv n k_x l_x T C_max D_y (j_min + q * stepW)
            (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ rem then (1 : ℝ) else 0) = 0 := by
      refine (geomPairTupleExpect_congr_len m_rem _ _ fun rem _ _ => ?_).trans
        (geomPairTupleExpect_const m_rem 0)
      have hnot : ¬ stripHitEv n k_x l_x T C_max D_y (j_min + q * stepW)
          (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ rem :=
        fun ⟨_, j, hj, _⟩ => by rw [hemp] at hj; exact Finset.notMem_empty j hj
      have hnot' : ¬ stripHitEv n k_x l_x T C_max D_y (j_min + q * stepW)
          (min (j_min + q * stepW + H_step) (min j_max m_rem)) ξ rem := by
        simpa [min_assoc] using hnot
      simp [hnot']
    rw [hzero]; positivity

/-- **Tao (2022), Lemma 7.10 (Large triangles are rare shortly after a wall crossing):**
    For a wide enough initial triangle `d_x = pointVal2 n k_x l_x ξ`, hitting a large black triangle
    `pointVal2 ≥ D_y` inside `[l_wall + 1, l_wall + T]` under `geomPairTupleExpect` has probability
    bounded by `C₁ * T * (C_max + 1) * (1 / √(d_x + 1) + L_cut / D_y) + C₁ * ((d_x + 1) * T) * exp (-L_cut^2)`. -/
theorem tao_lemma_7_10_large_triangles :
    ∃ K_c : ℕ, ∃ C₁ : ℝ, 1 ≤ K_c ∧ 0 < C₁ ∧
      ∀ {n k_x l_x T C_max D_y L_cut m_rem : ℕ} {ξ : ZMod (3 ^ n)},
        k_x ≤ n → 2 * m_rem + 15 ≤ k_x → ¬ 3 ∣ ξ.val → isBlack n k_x l_x ξ →
        1 ≤ T → 2 ≤ C_max → 2 * T ≤ D_y → 8 ≤ D_y → 1 ≤ L_cut →
        4 * (K_c * L_cut * (Nat.sqrt (pointVal2 n k_x l_x ξ + 1) + 1)) + 4 * T ≤
          pointVal2 n k_x l_x ξ →
        geomPairTupleExpect m_rem (fun rem =>
            if HitLargeTriangle n k_x l_x T C_max D_y m_rem ξ rem then (1 : ℝ) else 0) ≤
          C₁ * ((T * (C_max + 1) : ℕ) : ℝ) *
              (1 / Real.sqrt (pointVal2 n k_x l_x ξ + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) +
            C₁ * (((pointVal2 n k_x l_x ξ + 1) * T : ℕ) : ℝ) *
              Real.exp (-((L_cut : ℝ) ^ 2)) := by
  obtain ⟨c, C, hc, hC, hpt, _⟩ := geomPairTupleExpect_sum_eq_le
  refine ⟨Nat.ceil (1 / c) + 1, 256 * ((Nat.ceil (1 / c) + 1 : ℕ) : ℝ) * C, by omega, by positivity, ?_⟩
  intro n k_x l_x T C_max D_y L_cut m_rem ξ hk hm15 hξ hb hT1 hC2 h2T h8D hL1 hdx_big
  classical
  set d_x := pointVal2 n k_x l_x ξ
  set l_wall := pointWall n k_x l_x ξ
  set K_c : ℕ := Nat.ceil (1 / c) + 1
  set Δ : ℕ := K_c * L_cut * (Nat.sqrt (d_x + 1) + 1)
  have hΔ_bd : 4 * Δ + 4 * T ≤ d_x := hdx_big
  set H_step : ℕ := D_y / 8
  have hH1 : 1 ≤ H_step := by omega
  set j_min : ℕ := (d_x - Δ) / 4
  set j_max : ℕ := (d_x + T + Δ) / 4
  have hj_min_dx : d_x / 8 ≤ j_min := by dsimp [j_min]; omega
  have hj_max_dx : 16 * j_max ≤ 5 * d_x := by dsimp [j_max]; omega
  set stepW : ℕ := H_step + 1
  set N_strips : ℕ := (j_max - j_min) / stepW + 1
  let stripEv : ℕ → List ℕ → Prop := fun q rem =>
    stripHitEv n k_x l_x T C_max D_y (j_min + q * stepW)
      (min (min (j_min + q * stepW + H_step) j_max) m_rem) ξ rem
  let P_win : List ℕ → Prop := fun rem => ∃ q ∈ Finset.range N_strips, stripEv q rem
  let tailEv : (ℕ × ℕ) → List ℕ → Prop := fun p rem =>
    p.1 ≤ m_rem ∧ (rem.take p.1).sum = d_x + p.2 ∧ (Δ : ℝ) < |(d_x + p.2 + 3 : ℝ) - 4 * ((p.1 + 1 : ℕ) : ℝ)|
  let TailIdx := Finset.range (d_x + 1) ×ˢ Finset.Icc 1 T
  let P_tail : List ℕ → Prop := fun rem => ∃ p ∈ TailIdx, tailEv p rem
  have hsplit :
      geomPairTupleExpect m_rem (fun rem =>
          if HitLargeTriangle n k_x l_x T C_max D_y m_rem ξ rem then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m_rem (fun rem => if P_win rem then 1 else 0) +
          geomPairTupleExpect m_rem (fun rem => if P_tail rem then 1 else 0) := by
    rw [← geomPairTupleExpect_add_of_bd m_rem 1 _ _
      (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)]
    refine geomPairTupleExpect_mono_of_bd m_rem 2 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun rem _ h2 => ?_)
      (fun _ _ _ => by split_ifs <;> norm_num)
    by_cases hhit : HitLargeTriangle n k_x l_x T C_max D_y m_rem ξ rem
    · simp only [hhit, ↓reduceIte]
      rcases hhit with ⟨hsmall, j, hjm, t, ht_mem, hsum_j, hblk_j, hDy_j⟩
      have ht_bd := Finset.mem_Icc.mp ht_mem
      have h2j_le_sum : 2 * j ≤ (rem.take j).sum := by
        have hlen_t : (rem.take j).length = j := List.length_take_of_le (by omega)
        have hs : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons a as ihl =>
            have ha := hl a List.mem_cons_self
            have has := ihl fun x hx => hl x (List.mem_cons_of_mem _ hx)
            simp only [List.length_cons, List.sum_cons]; omega
        have hle2 := hs (rem.take j) fun x hx => h2 x (List.mem_of_mem_take hx)
        rw [hlen_t] at hle2; exact hle2
      by_cases hwin_case : |(d_x + t + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)| ≤ (Δ : ℝ)
      · have hwin_nat : j_min ≤ j ∧ j ≤ j_max := by
          have h1 := (abs_le.mp hwin_case).1
          have h2r := (abs_le.mp hwin_case).2
          dsimp [j_min, j_max]; constructor
          · have h2z : ((d_x : ℤ) - (Δ : ℤ)) ≤ 4 * (j : ℤ) := by
              have : (d_x : ℝ) + (t : ℝ) + 3 - 4 * ((j : ℝ) + 1) ≤ (Δ : ℝ) := by
                push_cast at h2r; exact h2r
              have h1t : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_bd.1
              exact_mod_cast (by linarith : (d_x : ℝ) - (Δ : ℝ) ≤ 4 * (j : ℝ))
            omega
          · have h1z : 4 * (j : ℤ) ≤ (d_x : ℤ) + (T : ℤ) + (Δ : ℤ) := by
              have : -(Δ : ℝ) ≤ (d_x : ℝ) + (t : ℝ) + 3 - 4 * ((j : ℝ) + 1) := by
                push_cast at h1; exact h1
              have hT_r : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht_bd.2
              exact_mod_cast (by linarith : 4 * (j : ℝ) ≤ (d_x : ℝ) + (T : ℝ) + (Δ : ℝ))
            omega
        set q : ℕ := (j - j_min) / stepW
        have hq_mem : q ∈ Finset.range N_strips := Finset.mem_range.mpr (by
          dsimp [q, N_strips]; have : (j - j_min) / stepW ≤ (j_max - j_min) / stepW :=
            Nat.div_le_div_right (by omega)
          omega)
        have hj_in_strip : j ∈ Finset.Icc (j_min + q * stepW)
            (min (min (j_min + q * stepW + H_step) j_max) m_rem) := by
          have hdiv_rem := Nat.div_add_mod (j - j_min) stepW
          have hmod_lt : (j - j_min) % stepW < stepW := Nat.mod_lt _ (by dsimp [stepW]; omega)
          have hcomm : q * stepW = stepW * q := mul_comm q stepW
          refine Finset.mem_Icc.mpr ⟨by dsimp [q] at hdiv_rem hcomm ⊢; omega, ?_⟩
          refine le_min (le_min ?_ hwin_nat.2) hjm
          dsimp [q, stepW] at hdiv_rem hmod_lt hcomm ⊢; omega
        have hpwin : P_win rem :=
          ⟨q, hq_mem, hsmall, j, Finset.mem_filter.mpr ⟨hj_in_strip, t, ht_mem, hblk_j, hDy_j⟩,
            t, ht_mem, hsum_j⟩
        have hle1 : (1 : ℝ) ≤ if P_win rem then 1 else 0 := by simp [hpwin]
        linarith [show (0 : ℝ) ≤ if P_tail rem then 1 else 0 by split_ifs <;> norm_num]
      · push Not at hwin_case
        have hj_bd : j < d_x + 1 := by omega
        have hp_mem : (j, t) ∈ TailIdx := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj_bd, ht_mem⟩
        have hptail : P_tail rem := ⟨(j, t), hp_mem, hjm, hsum_j, hwin_case⟩
        have hle1 : (1 : ℝ) ≤ if P_tail rem then 1 else 0 := by simp [hptail]
        linarith [show (0 : ℝ) ≤ if P_win rem then 1 else 0 by split_ifs <;> norm_num]
    · simp only [hhit, ↓reduceIte]; split_ifs <;> norm_num
  have hKc1 : (1 : ℝ) ≤ (K_c : ℝ) := by exact_mod_cast (by omega : 1 ≤ K_c)
  have hwin_le : geomPairTupleExpect m_rem (fun rem => if P_win rem then (1 : ℝ) else 0) ≤
      256 * (K_c : ℝ) * C * ((T * (C_max + 1) : ℕ) : ℝ) *
        (1 / Real.sqrt (d_x + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) := by
    have h1 : geomPairTupleExpect m_rem (fun rem => if P_win rem then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m_rem (fun rem => ∑ q ∈ Finset.range N_strips,
          if stripEv q rem then (1 : ℝ) else 0) := by
      refine geomPairTupleExpect_mono_of_bd m_rem ((N_strips + 1 : ℕ) : ℝ) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun rem _ _ => ?_)
        (fun rem _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun q _ => by split_ifs <;> norm_num)
          (by simp only [Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; linarith))
      by_cases hw : P_win rem
      · simp only [hw, ↓reduceIte]
        rcases hw with ⟨q, hq, hsev⟩
        have h1 : (1 : ℝ) ≤ if stripEv q rem then 1 else 0 := by simp [hsev]
        exact le_trans h1 (Finset.single_le_sum
          (f := fun q => if stripEv q rem then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hq)
      · simp only [hw, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have h2 : geomPairTupleExpect m_rem (fun rem => ∑ q ∈ Finset.range N_strips,
          if stripEv q rem then (1 : ℝ) else 0) ≤
        ∑ q ∈ Finset.range N_strips, geomPairTupleExpect m_rem (fun rem => if stripEv q rem then 1 else 0) :=
      geomPairTupleExpect_finset_sum_le (Finset.range N_strips) m_rem _
        (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
    have hq_bd : ∀ q ∈ Finset.range N_strips,
        geomPairTupleExpect m_rem (fun rem => if stripEv q rem then (1 : ℝ) else 0) ≤
          8 * C * ((T * (C_max + 1) : ℕ) : ℝ) * ((((d_x / 8 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
      intro q _
      dsimp only [stripEv]
      exact window_q_strip_bound n k_x l_x T C_max D_y m_rem j_min j_max H_step stepW q
        hk h2T h8D (by dsimp [H_step]; omega) hm15 hj_min_dx hj_max_dx hξ hb hc hC hpt
    have hsum_q := le_trans (le_trans h1 h2) (Finset.sum_le_card_nsmul _ _ _ hq_bd)
    simp only [Finset.card_range, nsmul_eq_mul] at hsum_q
    refine le_trans hsum_q ?_
    have hdx_pos : 1 ≤ d_x := by dsimp [Δ] at hΔ_bd; omega
    have hN_bound := n_strips_real_le j_min j_max Δ T D_y h2T h8D (by dsimp [j_min, j_max]; omega)
    exact window_strip_algebra d_x T D_y L_cut K_c N_strips (T * (C_max + 1))
      hC hL1 (by dsimp [K_c]; omega) hdx_pos hN_bound
  -- Bound Tail part via union over `(j, t) ∈ TailIdx`
  have htail_le : geomPairTupleExpect m_rem (fun rem => if P_tail rem then (1 : ℝ) else 0) ≤
      256 * (K_c : ℝ) * C * (((d_x + 1) * T : ℕ) : ℝ) * Real.exp (-((L_cut : ℝ) ^ 2)) := by
    have h1 : geomPairTupleExpect m_rem (fun rem => if P_tail rem then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m_rem (fun rem => ∑ p ∈ TailIdx, if tailEv p rem then (1 : ℝ) else 0) := by
      refine geomPairTupleExpect_mono_of_bd m_rem ((TailIdx.card + 1 : ℕ) : ℝ) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun rem _ _ => ?_)
        (fun rem _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun p _ => by split_ifs <;> norm_num)
          (by simp only [nsmul_eq_mul, mul_one]; push_cast; linarith))
      by_cases hpt_c : P_tail rem
      · simp only [hpt_c, ↓reduceIte]
        rcases hpt_c with ⟨p, hp, hpev⟩
        have h1 : (1 : ℝ) ≤ if tailEv p rem then 1 else 0 := by simp [hpev]
        exact le_trans h1 (Finset.single_le_sum
          (f := fun p => if tailEv p rem then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hp)
      · simp only [hpt_c, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have h2 : geomPairTupleExpect m_rem (fun rem => ∑ p ∈ TailIdx, if tailEv p rem then (1 : ℝ) else 0) ≤
        ∑ p ∈ TailIdx, geomPairTupleExpect m_rem (fun rem => if tailEv p rem then 1 else 0) :=
      geomPairTupleExpect_finset_sum_le TailIdx m_rem _
        (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
    have htao_bd : ∀ j ≤ d_x, taoG (j + 1) (c * (Δ : ℝ)) ≤ 2 * Real.exp (-((L_cut : ℝ) ^ 2)) := by
      intro j hj
      have hcK : (1 : ℝ) ≤ c * (K_c : ℝ) := by
        have hceil : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
        have h1c : 1 / c ≤ (K_c : ℝ) := le_trans hceil (by exact_mod_cast (by dsimp [K_c]; omega : Nat.ceil (1 / c) ≤ K_c))
        exact (div_le_iff₀ hc).mp h1c |>.trans_eq (mul_comm (K_c : ℝ) c)
      set M : ℝ := (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1)
      have hM_nn : 0 ≤ M := by positivity
      have hcΔ_ge : M ≤ c * (Δ : ℝ) := by
        have hΔ_r : (Δ : ℝ) = (K_c : ℝ) * M := by dsimp [Δ, M]; push_cast; ring
        rw [hΔ_r, ← mul_assoc]
        exact le_mul_of_one_le_left hM_nn hcK
      have hL_le_M : (L_cut : ℝ) ≤ M := by
        have hs1 : (1 : ℝ) ≤ (Nat.sqrt (d_x + 1) : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ Nat.sqrt (d_x + 1) by positivity]
        dsimp [M]; exact le_mul_of_one_le_right (by positivity) hs1
      have hM_sq : (L_cut : ℝ) ^ 2 * ((j + 1 : ℝ)) ≤ M ^ 2 := by
        have hsqrt_gt : (d_x + 1 : ℝ) ≤ ((Nat.sqrt (d_x + 1) : ℝ) + 1) ^ 2 := by
          have : d_x + 1 ≤ (Nat.sqrt (d_x + 1) + 1) ^ 2 := by
            rw [sq]; exact (Nat.lt_succ_sqrt (d_x + 1)).le
          exact_mod_cast this
        have hj_r : (j + 1 : ℝ) ≤ (d_x + 1 : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ d_x + 1)
        calc (L_cut : ℝ) ^ 2 * (j + 1 : ℝ)
            ≤ (L_cut : ℝ) ^ 2 * (d_x + 1 : ℝ) := mul_le_mul_of_nonneg_left hj_r (by positivity)
          _ ≤ (L_cut : ℝ) ^ 2 * ((Nat.sqrt (d_x + 1) : ℝ) + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left hsqrt_gt (by positivity)
          _ = M ^ 2 := by dsimp [M]; ring
      have hsq_exp : (L_cut : ℝ) ^ 2 ≤ (c * (Δ : ℝ)) ^ 2 / (j + 1 : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have hMM : M ^ 2 ≤ (c * (Δ : ℝ)) ^ 2 := pow_le_pow_left₀ hM_nn hcΔ_ge 2
        linarith
      have habs_exp : (L_cut : ℝ) ^ 2 ≤ |c * (Δ : ℝ)| := by
        have hL_le_sq : (L_cut : ℝ) ≤ (L_cut : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (L_cut : ℝ) := by exact_mod_cast hL1
          nlinarith
        -- wait we need L_cut^2 ≤ c * Δ! Let's use the M^2 bound directly only if L_cut ≤ √(d_x+1), OR wait:
        -- Wait! Is L_cut^2 ≤ M = L_cut * (√(d_x+1)+1) ALWAYS TRUE?
        -- Only if L_cut ≤ √(d_x + 1) + 1!
        -- Wait: we KNOW 4 * Δ ≤ d_x and K_c ≥ 1, so L_cut * (√(d_x + 1) + 1) ≤ d_x!
        -- Wait if d_x ≥ 4 * L_cut * √(d_x + 1), dividing by 4 * √(d_x + 1) gives L_cut ≤ d_x / √(d_x+1) ≤ √(d_x + 1)!!
        have h_lt_sqrt : (L_cut : ℝ) ≤ (Nat.sqrt (d_x + 1) : ℝ) + 1 := by
          have h1 : 4 * (L_cut * (Nat.sqrt (d_x + 1) + 1)) ≤ 4 * Δ := by
            have hK1 : 1 ≤ K_c := by dsimp [K_c]; omega
            calc 4 * (L_cut * (Nat.sqrt (d_x + 1) + 1)) = 4 * (1 * L_cut * (Nat.sqrt (d_x + 1) + 1)) := by ring
              _ ≤ 4 * (K_c * L_cut * (Nat.sqrt (d_x + 1) + 1)) := by gcongr
              _ = 4 * Δ := rfl
          have h2 : L_cut * (Nat.sqrt (d_x + 1) + 1) ≤ d_x := by omega
          have h3 : (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1) ≤ (d_x + 1 : ℝ) := by
            have : (L_cut * (Nat.sqrt (d_x + 1) + 1) : ℕ) ≤ d_x + 1 := by omega
            exact_mod_cast this
          have h4 : (d_x + 1 : ℝ) ≤ ((Nat.sqrt (d_x + 1) : ℝ) + 1) ^ 2 := by
            have : d_x + 1 ≤ (Nat.sqrt (d_x + 1) + 1) ^ 2 := by
              rw [sq]; exact (Nat.lt_succ_sqrt (d_x + 1)).le
            exact_mod_cast this
          have hs_pos : (0 : ℝ) < (Nat.sqrt (d_x + 1) : ℝ) + 1 := by positivity
          have h5 : (L_cut : ℝ) * ((Nat.sqrt (d_x + 1) : ℝ) + 1) ≤
              ((Nat.sqrt (d_x + 1) : ℝ) + 1) * ((Nat.sqrt (d_x + 1) : ℝ) + 1) := by linarith
          exact le_of_mul_le_mul_right h5 hs_pos
        have hM_sq2 : (L_cut : ℝ) ^ 2 ≤ M := by
          dsimp [M]; rw [sq]; exact mul_le_mul_of_nonneg_left h_lt_sqrt (by positivity)
        have hcΔ_nn : 0 ≤ c * (Δ : ℝ) := by positivity
        rw [abs_of_nonneg hcΔ_nn]
        exact le_trans hM_sq2 hcΔ_ge
      unfold taoG
      rw [ite_eq_right (fun h => Nat.succ_ne_zero j h)]
      push_cast
      have he1 := Real.exp_le_exp.mpr (neg_le_neg hsq_exp)
      have he2 : Real.exp (-|c * (Δ : ℝ)|) ≤ Real.exp (-((L_cut : ℝ) ^ 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg habs_exp)
      linarith
    have hp_bd : ∀ p ∈ TailIdx,
        geomPairTupleExpect m_rem (fun rem => if tailEv p rem then (1 : ℝ) else 0) ≤
          256 * (K_c : ℝ) * C * Real.exp (-((L_cut : ℝ) ^ 2)) := by
      rintro ⟨j, t⟩ hp_mem
      simp only [TailIdx, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp_mem
      by_cases hjm : j ≤ m_rem
      · have hmono_p :
            geomPairTupleExpect m_rem (fun rem => if tailEv (j, t) rem then (1 : ℝ) else 0) ≤
              geomPairTupleExpect m_rem (fun rem => if (rem.take j).sum = d_x + t then (1 : ℝ) else 0) := by
          refine geomPairTupleExpect_mono_of_bd m_rem 1 _ _
            (fun _ _ _ => by split_ifs <;> norm_num)
            (fun rem _ _ => ?_)
            (fun _ _ _ => by split_ifs <;> norm_num)
          by_cases hev : tailEv (j, t) rem
          · simp [hev, hev.2.1]
          · simp [hev]; split_ifs <;> norm_num
        rw [geomPairTupleExpect_take j m_rem hjm (fun l => if l.sum = d_x + t then (1 : ℝ) else 0)] at hmono_p
        by_cases hgap : (Δ : ℝ) < |(d_x + t + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|
        · have hpt_jt := hpt j (d_x + t)
          have hrpow1 : ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ j + 1)) (by norm_num)
          have hG_mono : taoG (j + 1) (c * |(d_x + t + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|) ≤
              taoG (j + 1) (c * (Δ : ℝ)) := by
            refine taoG_mono_abs ?_
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left hgap.le hc.le
          have hG2 := htao_bd j (by omega)
          have hC_le : 8 * C ≤ 256 * (K_c : ℝ) * C := by nlinarith
          calc geomPairTupleExpect m_rem (fun rem => if tailEv (j, t) rem then (1 : ℝ) else 0)
              ≤ geomPairTupleExpect j (fun l => if l.sum = d_x + t then (1 : ℝ) else 0) := hmono_p
            _ ≤ 4 * C * ((j + 1 : ℝ) ^ (-(1 / 2 : ℝ))) *
                  taoG (j + 1) (c * |(d_x + t + 3 : ℝ) - 4 * ((j + 1 : ℕ) : ℝ)|) := by
                push_cast at hpt_jt ⊢; exact hpt_jt
            _ ≤ 4 * C * 1 * taoG (j + 1) (c * (Δ : ℝ)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow1 (by positivity)) hG_mono
                  (taoG_nonneg _ _) (by positivity)
            _ ≤ 4 * C * 1 * (2 * Real.exp (-((L_cut : ℝ) ^ 2))) :=
                mul_le_mul_of_nonneg_left hG2 (by positivity)
            _ = (8 * C) * Real.exp (-((L_cut : ℝ) ^ 2)) := by ring
            _ ≤ (256 * (K_c : ℝ) * C) * Real.exp (-((L_cut : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
        · have hzero : geomPairTupleExpect m_rem (fun rem => if tailEv (j, t) rem then (1 : ℝ) else 0) = 0 := by
            refine (geomPairTupleExpect_congr_len m_rem _ _ fun rem _ _ => ?_).trans
              (geomPairTupleExpect_const m_rem 0)
            have : ¬ tailEv (j, t) rem := fun h => hgap h.2.2
            simp [this]
          rw [hzero]; positivity
      · have hzero : geomPairTupleExpect m_rem (fun rem => if tailEv (j, t) rem then (1 : ℝ) else 0) = 0 := by
          refine (geomPairTupleExpect_congr_len m_rem _ _ fun rem _ _ => ?_).trans
            (geomPairTupleExpect_const m_rem 0)
          have : ¬ tailEv (j, t) rem := fun h => hjm h.1
          simp [this]
        rw [hzero]; positivity
    have hsum_p := le_trans (le_trans h1 h2) (Finset.sum_le_card_nsmul _ _ _ hp_bd)
    simp only [TailIdx, Finset.card_product, Finset.card_range, Nat.card_Icc, nsmul_eq_mul] at hsum_p
    have hcard_eq : (d_x + 1) * (T + 1 - 1) = (d_x + 1) * T := by simp
    rw [hcard_eq] at hsum_p
    push_cast at hsum_p ⊢
    linarith [hsum_p]
  linarith [hsplit, hwin_le, htail_le]

end

/-! ## 5. Epoch Wall Tracking, `Prop 7.8`, `Prop 7.3`, `Prop 7.1` & `Prop 1.17` -/

section

private theorem whiteCount_append (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs₁ cs₂ : List ℕ) :
    whiteCount n t L ξ (cs₁ ++ cs₂) =
      whiteCount n t L ξ cs₁ + whiteCount n (t + 2 * cs₁.length) (L + cs₁.sum) ξ cs₂ := by
  induction cs₁ generalizing t L with
  | nil => simp [whiteCount]
  | cons c cs₁ ih =>
    simp only [List.cons_append, List.length_cons, List.sum_cons]
    rw [show whiteCount n t L ξ (c :: (cs₁ ++ cs₂)) =
        (if isWhite n (n - t) (L + 2) ξ then 1 else 0) +
          whiteCount n (t + 2) (L + c) ξ (cs₁ ++ cs₂) from rfl]
    rw [show whiteCount n t L ξ (c :: cs₁) =
        (if isWhite n (n - t) (L + 2) ξ then 1 else 0) +
          whiteCount n (t + 2) (L + c) ξ cs₁ from rfl]
    rw [ih (t + 2) (L + c)]
    have ht_eq : t + 2 + 2 * cs₁.length = t + 2 * (cs₁.length + 1) := by omega
    have hl_eq : L + c + cs₁.sum = L + (c + cs₁.sum) := by omega
    rw [ht_eq, hl_eq, add_assoc]

theorem whiteCount_shift_L (n t L₀ L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    whiteCount n t (L₀ + L) ξ cs = whiteCount n t L (ξ * (halfMod3Pow n) ^ L₀) cs := by
  induction cs generalizing t L with
  | nil => rfl
  | cons c cs ih =>
    rw [show whiteCount n t (L₀ + L) ξ (c :: cs) =
        (if isWhite n (n - t) (L₀ + L + 2) ξ then 1 else 0) +
          whiteCount n (t + 2) (L₀ + L + c) ξ cs from rfl]
    rw [show whiteCount n t L (ξ * (halfMod3Pow n) ^ L₀) (c :: cs) =
        (if isWhite n (n - t) (L + 2) (ξ * (halfMod3Pow n) ^ L₀) then 1 else 0) +
          whiteCount n (t + 2) (L + c) (ξ * (halfMod3Pow n) ^ L₀) cs from rfl]
    have hw : isWhite n (n - t) (L₀ + L + 2) ξ ↔
        isWhite n (n - t) (L + 2) (ξ * (halfMod3Pow n) ^ L₀) := by
      have heq : ξ * (halfMod3Pow n) ^ (L₀ + L + 2) =
          (ξ * (halfMod3Pow n) ^ L₀) * (halfMod3Pow n) ^ (L + 2) := by
        rw [show L₀ + L + 2 = L₀ + (L + 2) by omega, pow_add, mul_assoc]
      simp only [isWhite, heq]
    have hc_eq : L₀ + L + c = L₀ + (L + c) := by omega
    have ih' := ih (t + 2) (L + c)
    rw [hc_eq]
    by_cases hwt : isWhite n (n - t) (L₀ + L + 2) ξ
    · have hwt' : isWhite n (n - t) (L + 2) (ξ * (halfMod3Pow n) ^ L₀) := hw.mp hwt
      simp only [hwt, hwt', ↓reduceIte, ih']
    · have hwt' : ¬ isWhite n (n - t) (L + 2) (ξ * (halfMod3Pow n) ^ L₀) := fun h => hwt (hw.mpr h)
      simp only [hwt, hwt', ↓reduceIte, ih']

theorem not_three_dvd_mul_halfMod3Pow {n L₀ : ℕ} (hn : 1 ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    ¬ 3 ∣ (ξ * (halfMod3Pow n) ^ L₀).val := by
  intro hdvd
  let φ : ZMod (3 ^ n) →+* ZMod 3 := ZMod.castHom (dvd_pow_self 3 (by omega : n ≠ 0)) (ZMod 3)
  have hval : φ ξ = (ξ.val : ZMod 3) := by
    change ZMod.castHom (dvd_pow_self 3 (by omega : n ≠ 0)) (ZMod 3) ξ = _
    rw [← ZMod.natCast_zmod_val ξ]; simp [map_natCast]
  have h0 : φ ξ * (φ (halfMod3Pow n)) ^ L₀ = 0 := by
    rw [← map_pow, ← map_mul, ← ZMod.natCast_zmod_val (ξ * (halfMod3Pow n) ^ L₀), map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ 3).mpr hdvd
  have hhalf2 : (2 : ZMod 3) * φ (halfMod3Pow n) = 1 := by
    have h1 := congrArg φ (two_mul_halfMod3Pow n)
    rw [map_mul, map_ofNat, map_one] at h1
    exact h1
  have hkill : φ ξ = 0 := by
    calc φ ξ = φ ξ * ((2 : ZMod 3) * φ (halfMod3Pow n)) ^ L₀ := by rw [hhalf2, one_pow, mul_one]
      _ = (φ ξ * (φ (halfMod3Pow n)) ^ L₀) * (2 : ZMod 3) ^ L₀ := by ring
      _ = 0 := by rw [h0, zero_mul]
  rw [hval] at hkill
  exact hξ ((ZMod.natCast_eq_zero_iff _ 3).mp hkill)

private theorem three_pow_le_two_pow_of_eight_le {a b : ℕ} (hab : 8 * a ≤ 5 * b) :
    3 ^ a ≤ 2 ^ b := by
  have h : (3 ^ a) ^ 5 ≤ (2 ^ b) ^ 5 := by
    calc (3 ^ a) ^ 5 = (3 ^ 5) ^ a := by rw [← pow_mul, mul_comm a 5, pow_mul]
      _ ≤ (2 ^ 8) ^ a := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) a
      _ = 2 ^ (8 * a) := by rw [← pow_mul]
      _ ≤ 2 ^ (5 * b) := Nat.pow_le_pow_right (by decide) hab
      _ = (2 ^ b) ^ 5 := by rw [← pow_mul, mul_comm b 5]
  exact (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp h

theorem black_pointVal2_five_lt_eight_k {n k l : ℕ} (hk13 : 13 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k l ξ) :
    5 * pointVal2 n k l ξ < 8 * k := by
  have hb_sym := (isBlack_iff_symRepAt.mp hb).2.2
  set r := symRepAt n k l ξ
  have hr_ne : r ≠ 0 := by
    dsimp [r, symRepAt]
    rw [dif_pos hk]
    exact symRep_unit_ne_zero (by omega) hk hξ
  have h2d_le : 2 ^ pointVal2 n k l ξ ≤ r.natAbs := by
    have hf := two_pow_val2_mul_oddPart r.natAbs (Int.natAbs_pos.mpr hr_ne)
    have hu_pos : 1 ≤ oddPart r.natAbs := Nat.pos_of_ne_zero fun h0 => by
      have : oddPart r.natAbs % 2 = 1 := oddPart_odd r.natAbs (Int.natAbs_pos.mpr hr_ne)
      omega
    change 2 ^ val2 r.natAbs ≤ r.natAbs
    calc 2 ^ val2 r.natAbs = 2 ^ val2 r.natAbs * 1 := (mul_one _).symm
      _ ≤ 2 ^ val2 r.natAbs * oddPart r.natAbs := Nat.mul_le_mul_left _ hu_pos
      _ = r.natAbs := hf
  have hlt3 : (2 : ℤ) ^ pointVal2 n k l ξ < (3 : ℤ) ^ k := by
    have h2z : (2 : ℤ) ^ pointVal2 n k l ξ ≤ |r| := by rw [Int.abs_eq_natAbs]; exact_mod_cast h2d_le
    exact lt_of_lt_of_le (lt_of_le_of_lt h2z hb_sym) (pow_le_pow_right₀ (by norm_num) (by omega))
  by_contra hnot
  have hge := three_pow_le_two_pow_of_eight_le (by omega : 8 * k ≤ 5 * pointVal2 n k l ξ)
  have hgez : (3 : ℤ) ^ k ≤ (2 : ℤ) ^ pointVal2 n k l ξ := by exact_mod_cast hge
  omega

private theorem geomPairTupleExpect_append_nonneg_mul (a b : ℕ) (B_F B_G M : ℝ)
    (F : List ℕ → ℝ) (G : List ℕ → List ℕ → ℝ)
    (hF : ∀ cs₁, cs₁.length = a → (∀ c ∈ cs₁, 2 ≤ c) → 0 ≤ F cs₁ ∧ F cs₁ ≤ B_F)
    (hG : ∀ cs₁ cs₂, cs₁.length = a → cs₂.length = b →
      (∀ c ∈ cs₁, 2 ≤ c) → (∀ c ∈ cs₂, 2 ≤ c) → 0 ≤ G cs₁ cs₂ ∧ G cs₁ cs₂ ≤ B_G)
    (hmul : ∀ cs₁, cs₁.length = a → (∀ c ∈ cs₁, 2 ≤ c) →
      geomPairTupleExpect b (fun cs₂ => G cs₁ cs₂) ≤ M)
    (hM0 : 0 ≤ M) :
    geomPairTupleExpect (a + b) (fun cs => F (cs.take a) * G (cs.take a) (cs.drop a)) ≤
      M * geomPairTupleExpect a F := by
  induction a generalizing F G with
  | zero =>
    simp only [zero_add, List.take_zero, List.drop_zero, geomPairTupleExpect]
    have hF0 := hF [] rfl fun _ hc => by simp at hc
    rw [geomPairTupleExpect_mul_const b (F []) (fun cs₂ => G [] cs₂)]
    calc F [] * geomPairTupleExpect b (fun cs₂ => G [] cs₂)
        ≤ F [] * M := mul_le_mul_of_nonneg_left (hmul [] rfl fun _ hc => by simp at hc) hF0.1
      _ = M * F [] := mul_comm _ _
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [geomPairTupleExpect]
    have hB_F : 0 ≤ B_F := by
      have hh := hF (List.replicate (a + 1) 2) (List.length_replicate) fun x hx => by simp at hx; omega
      exact le_trans hh.1 hh.2
    have hB_G : 0 ≤ B_G := by
      have hh := hG (List.replicate (a + 1) 2) (List.replicate b 2)
        (List.length_replicate) (List.length_replicate)
        (fun x hx => by simp at hx; omega) (fun x hx => by simp at hx; omega)
      exact le_trans hh.1 hh.2
    have hpt : ∀ c, 2 ≤ c →
        geomPairTupleExpect (a + b) (fun cs =>
          F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1))) ≤
        M * geomPairTupleExpect a (fun cs₁ => F (c :: cs₁)) := by
      intro c hc
      have hcon :
          geomPairTupleExpect (a + b) (fun cs =>
            F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1))) =
          geomPairTupleExpect (a + b) (fun cs => F (c :: cs.take a) * G (c :: cs.take a) (cs.drop a)) := by
        refine geomPairTupleExpect_congr_len (a + b) _ _ fun cs _ _ => ?_
        simp [List.take_succ_cons, List.drop_succ_cons]
      rw [hcon]
      exact ih (fun cs₁ => F (c :: cs₁)) (fun cs₁ cs₂ => G (c :: cs₁) cs₂)
        (fun cs₁ hlen h2 => hF (c :: cs₁) (by simp [hlen])
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]))
        (fun cs₁ cs₂ h1 h2 hc1 hc2 => hG (c :: cs₁) cs₂ (by simp [h1]) h2
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact hc1 x hm]) hc2)
        (fun cs₁ hlen h2 => hmul (c :: cs₁) (by simp [hlen])
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]))
    let B : ℝ := max (B_F * B_G) (M * B_F)
    have hmono :
        geomPairExpect (fun c => geomPairTupleExpect (a + b) (fun cs =>
          F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)))) ≤
        geomPairExpect (fun c => M * geomPairTupleExpect a (fun cs₁ => F (c :: cs₁))) := by
      refine geomPairExpect_mono_of_bd B
        (fun c hc => geomPairTupleExpect_nonneg fun cs hlen h2 => ?_)
        hpt (fun c hc => ?_)
      · have htlen : ((c :: cs).take (a + 1)).length = a + 1 := by simp; omega
        have hdlen : ((c :: cs).drop (a + 1)).length = b := by simp; omega
        have hc2 : ∀ x ∈ c :: cs, 2 ≤ x := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]
        exact mul_nonneg (hF ((c :: cs).take (a + 1)) htlen fun x hx => hc2 x (List.mem_of_mem_take hx)).1
          (hG ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)) htlen hdlen
            (fun x hx => hc2 x (List.mem_of_mem_take hx))
            (fun x hx => hc2 x (List.mem_of_mem_drop hx))).1
      · have h0 : 0 ≤ geomPairTupleExpect a (fun cs₁ => F (c :: cs₁)) :=
          geomPairTupleExpect_nonneg fun cs₁ hlen h2 =>
            (hF (c :: cs₁) (by simp [hlen])
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm])).1
        have h1 : geomPairTupleExpect a (fun cs₁ => F (c :: cs₁)) ≤ B_F :=
          geomPairTupleExpect_le_const a B_F hB_F _ fun cs₁ hlen h2 =>
            hF (c :: cs₁) (by simp [hlen])
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm])
        exact le_trans (mul_le_mul_of_nonneg_left h1 hM0) (le_max_right _ _)
    exact le_trans hmono (le_of_eq (geomPairExpect_mul_left M _))

private theorem geomPairTupleExpect_subslice (i t m : ℕ) (hit : i + t ≤ m) (Q : List ℕ → Prop) :
    geomPairTupleExpect m (fun cs => if Q ((cs.drop i).take t) then 1 else 0) =
      geomPairTupleExpect t (fun sub => if Q sub then 1 else 0) := by
  have htake : ∀ (a b : ℕ) (R : List ℕ → Prop),
      geomPairTupleExpect (a + b) (fun cs => if R (cs.take a) then 1 else 0) =
        geomPairTupleExpect a (fun cs => if R cs then 1 else 0) := by
    intro a b R
    induction a generalizing R with
    | zero =>
      simp only [zero_add, List.take_zero, geomPairTupleExpect]
      by_cases h : R []
      · simp only [h, ↓reduceIte]
        exact geomPairTupleExpect_const b 1
      · simp only [h, ↓reduceIte]
        exact geomPairTupleExpect_const b 0
    | succ a ih =>
      rw [Nat.succ_add]
      simp only [geomPairTupleExpect]
      have hcon : (fun c => geomPairTupleExpect (a + b) (fun cs => if R ((c :: cs).take (a + 1)) then (1 : ℝ) else 0)) =
          fun c => geomPairTupleExpect a (fun cs => if R (c :: cs) then (1 : ℝ) else 0) := by
        funext c
        have hcon1 : geomPairTupleExpect (a + b) (fun cs => if R ((c :: cs).take (a + 1)) then (1 : ℝ) else 0) =
            geomPairTupleExpect (a + b) (fun cs => if R (c :: cs.take a) then (1 : ℝ) else 0) :=
          geomPairTupleExpect_congr_len (a + b) _ _ fun _ _ _ => rfl
        rw [hcon1]
        exact ih (fun sub => R (c :: sub))
      rw [hcon]
  have hdrop : ∀ (j r : ℕ) (hjr : j ≤ r) (R : List ℕ → Prop),
      geomPairTupleExpect r (fun cs => if R (cs.drop j) then 1 else 0) =
        geomPairTupleExpect (r - j) (fun sub => if R sub then 1 else 0) := by
    intro j r hjr R
    induction j generalizing r R with
    | zero => simp
    | succ j ih =>
      cases r with
      | zero => omega
      | succ r =>
        simp only [geomPairTupleExpect]
        have hcon : (fun c => geomPairTupleExpect r (fun cs => if R ((c :: cs).drop (j + 1)) then (1 : ℝ) else 0)) =
            fun _ => geomPairTupleExpect (r - j) (fun sub => if R sub then (1 : ℝ) else 0) := by
          funext c
          have hcon1 : geomPairTupleExpect r (fun cs => if R ((c :: cs).drop (j + 1)) then (1 : ℝ) else 0) =
              geomPairTupleExpect r (fun cs => if R (cs.drop j) then (1 : ℝ) else 0) :=
            geomPairTupleExpect_congr_len r _ _ fun _ _ _ => rfl
          rw [hcon1]
          exact ih r (by omega) R
        rw [hcon, geomPairExpect_const']
        simp [Nat.succ_sub_succ]
  have hdrop_m : geomPairTupleExpect m (fun cs => if Q ((cs.drop i).take t) then 1 else 0) =
      geomPairTupleExpect (m - i) (fun sub => if Q (sub.take t) then 1 else 0) :=
    hdrop i m (by omega) (fun sub => Q (sub.take t))
  rw [hdrop_m, show m - i = t + (m - i - t) by omega]
  exact htake t (m - i - t) Q

private theorem one_sub_sq_sq_inv_le_exp {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ14 : δ ≤ 1 / 4) :
    ((1 - δ ^ 2) ^ 2)⁻¹ ≤ Real.exp (4 * δ ^ 2) := by
  have h1 : 0 < (1 - δ ^ 2) ^ 2 := by nlinarith
  have hinv : ((1 - δ ^ 2) ^ 2)⁻¹ ≤ 1 + 4 * δ ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ h1]
    set x : ℝ := δ ^ 2
    have hx0 : 0 ≤ x := sq_nonneg δ
    have hx16 : x ≤ 1 / 16 := by dsimp [x]; nlinarith
    have hpoly : (1 - x) ^ 2 * (1 + 4 * x) - 1 = x * (2 - 7 * x + 4 * x ^ 2) := by ring
    have hpos : 0 ≤ x * (2 - 7 * x + 4 * x ^ 2) := mul_nonneg hx0 (by nlinarith [sq_nonneg x])
    linarith
  exact le_trans hinv (by simpa [add_comm] using Real.add_one_le_exp (4 * δ ^ 2))

theorem geomPairTupleExpect_chernoff_dev (t D : ℕ) (ht : 1 ≤ t) :
    let δ : ℝ := min (1 / 4 : ℝ) ((D : ℝ) / (20 * (t : ℝ)))
    geomPairTupleExpect t (fun cs => if (D : ℝ) ≤ |(cs.sum : ℝ) - 4 * (t : ℝ)| then 1 else 0) ≤
      2 * Real.exp (-(D : ℝ) * δ / 10) := by
  intro δ
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hδ0 : 0 ≤ δ := le_min (by norm_num) (by positivity)
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδD : δ ≤ (D : ℝ) / (20 * (t : ℝ)) := min_le_right _ _
  have hupper :
      geomPairTupleExpect t (fun cs => if 4 * t + D ≤ cs.sum then (1 : ℝ) else 0) ≤
        Real.exp (-(D : ℝ) * δ / 10) := by
    have hmkv := geomPairTupleExpect_markov_exp t (fun cs => 4 * t + D ≤ cs.sum)
      (1 + δ) ((1 + δ) ^ (4 * t + D)) (by linarith) (by linarith) (pow_pos (by linarith) _)
      (fun cs _ _ hp => pow_le_pow_right₀ (by linarith) hp)
    have h1d_pos : 0 < 1 + δ := by linarith
    have h1s : 1 - δ ≠ 0 := by linarith
    have hrw1 : 2 - (1 + δ) = 1 - δ := by ring
    have hrhs_eq :
        ((1 + δ) ^ (4 * t + D))⁻¹ * ((1 + δ) ^ 2 / (2 - (1 + δ)) ^ 2) ^ t =
          (((1 - δ ^ 2) ^ 2)⁻¹) ^ t * ((1 + δ)⁻¹) ^ D := by
      rw [hrw1, pow_add, mul_inv, ← inv_pow, ← inv_pow]
      have hbase : ((1 + δ)⁻¹) ^ 4 * ((1 + δ) ^ 2 / (1 - δ) ^ 2) = ((1 - δ ^ 2) ^ 2)⁻¹ := by
        rw [show 1 - δ ^ 2 = (1 + δ) * (1 - δ) by ring, mul_pow]
        field_simp [h1d_pos.ne', h1s]
      calc ((1 + δ)⁻¹) ^ (4 * t) * ((1 + δ)⁻¹) ^ D * ((1 + δ) ^ 2 / (1 - δ) ^ 2) ^ t
          = (((1 + δ)⁻¹) ^ 4) ^ t * ((1 + δ) ^ 2 / (1 - δ) ^ 2) ^ t * ((1 + δ)⁻¹) ^ D := by
            rw [← pow_mul, mul_comm 4 t]; ring
        _ = (((1 + δ)⁻¹) ^ 4 * ((1 + δ) ^ 2 / (1 - δ) ^ 2)) ^ t * ((1 + δ)⁻¹) ^ D := by
            rw [← mul_pow]
        _ = (((1 - δ ^ 2) ^ 2)⁻¹) ^ t * ((1 + δ)⁻¹) ^ D := by rw [hbase]
    have hterm1 : (((1 - δ ^ 2) ^ 2)⁻¹) ^ t ≤ Real.exp (4 * (t : ℝ) * δ ^ 2) := by
      calc (((1 - δ ^ 2) ^ 2)⁻¹) ^ t ≤ (Real.exp (4 * δ ^ 2)) ^ t :=
            pow_le_pow_left₀ (by positivity) (one_sub_sq_sq_inv_le_exp hδ0 hδ14) t
        _ = Real.exp (4 * (t : ℝ) * δ ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hterm2 : ((1 + δ)⁻¹) ^ D ≤ Real.exp (-(D : ℝ) * δ / 2) := by
      have h1 : (1 + δ)⁻¹ ≤ 1 - δ / 2 := by rw [inv_le_iff_one_le_mul₀ h1d_pos]; nlinarith [sq_nonneg δ]
      have h2 : 1 - δ / 2 ≤ Real.exp (-δ / 2) := by linarith [Real.add_one_le_exp (-δ / 2)]
      calc ((1 + δ)⁻¹) ^ D ≤ (Real.exp (-δ / 2)) ^ D := pow_le_pow_left₀ (by positivity) (le_trans h1 h2) D
        _ = Real.exp (-(D : ℝ) * δ / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_mul : Real.exp (4 * (t : ℝ) * δ ^ 2) * Real.exp (-(D : ℝ) * δ / 2) ≤
        Real.exp (-(D : ℝ) * δ / 10) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h8t : 4 * (t : ℝ) * δ ≤ (D : ℝ) / 5 := by
        have := mul_le_mul_of_nonneg_left hδD (by positivity : 0 ≤ 4 * (t : ℝ))
        have hrw : 4 * (t : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) = (D : ℝ) / 5 := by
          field_simp [ht_pos.ne']; ring
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h8t hδ0]
    refine le_trans (by convert hmkv) ?_
    rw [hrhs_eq]
    exact le_trans (mul_le_mul hterm1 hterm2 (by positivity) (by positivity)) hexp_mul
  have hlower :
      geomPairTupleExpect t (fun cs => if cs.sum + D ≤ 4 * t then (1 : ℝ) else 0) ≤
        Real.exp (-(D : ℝ) * δ / 10) := by
    by_cases hD2t : 2 * t < D
    · have hzero : geomPairTupleExpect t (fun cs => if cs.sum + D ≤ 4 * t then (1 : ℝ) else 0) = 0 := by
        refine (geomPairTupleExpect_congr_len t _ _ fun cs hlen h2 => ?_).trans
          (geomPairTupleExpect_const t 0)
        have h2cs : 2 * t ≤ cs.sum := by
          have hsum_ge : ∀ l : List ℕ, (∀ c ∈ l, 2 ≤ c) → 2 * l.length ≤ l.sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons x xs ihl =>
              have hx := hl x (by simp)
              have hxs := ihl fun y hy => hl y (by simp [hy])
              simp; omega
          have := hsum_ge cs h2
          omega
        simp only [show ¬ cs.sum + D ≤ 4 * t by omega, ↓reduceIte]
      rw [hzero]; positivity
    · have hD_le : D ≤ 2 * t := Nat.not_lt.mp hD2t
      have h1d_pos : 0 < 1 - δ := by linarith
      have h1s : 1 + δ ≠ 0 := by linarith
      have hmkv := geomPairTupleExpect_markov_exp t (fun cs => cs.sum + D ≤ 4 * t)
        (1 - δ) ((1 - δ) ^ (4 * t - D)) h1d_pos (by linarith) (pow_pos h1d_pos _)
        (fun cs _ _ hp => pow_le_pow_of_le_one h1d_pos.le (by linarith) (by omega : cs.sum ≤ 4 * t - D))
      have hrw1 : 2 - (1 - δ) = 1 + δ := by ring
      have h4t_eq : 4 * t = (4 * t - D) + D := by omega
      have hrhs_eq :
          ((1 - δ) ^ (4 * t - D))⁻¹ * ((1 - δ) ^ 2 / (2 - (1 - δ)) ^ 2) ^ t =
            (((1 - δ ^ 2) ^ 2)⁻¹) ^ t * (1 - δ) ^ D := by
        rw [hrw1]
        have hpow_split : ((1 - δ) ^ (4 * t - D))⁻¹ * (1 - δ) ^ (4 * t) = (1 - δ) ^ D := by
          rw [show (1 - δ) ^ (4 * t) = (1 - δ) ^ (4 * t - D) * (1 - δ) ^ D by
            rw [← pow_add, ← h4t_eq]]
          field_simp [(pow_pos h1d_pos (4 * t - D)).ne']
        have heq1 : ((1 - δ) ^ 2 / (1 + δ) ^ 2) ^ t =
            (1 - δ) ^ (4 * t) * (((1 - δ ^ 2) ^ 2)⁻¹) ^ t := by
          have hbase : (1 - δ) ^ 2 / (1 + δ) ^ 2 = (1 - δ) ^ 4 * ((1 - δ ^ 2) ^ 2)⁻¹ := by
            rw [show (1 - δ ^ 2) = (1 - δ) * (1 + δ) by ring, mul_pow]
            field_simp [h1d_pos.ne', h1s]
          calc ((1 - δ) ^ 2 / (1 + δ) ^ 2) ^ t
              = ((1 - δ) ^ 4 * ((1 - δ ^ 2) ^ 2)⁻¹) ^ t := by rw [hbase]
            _ = ((1 - δ) ^ 4) ^ t * (((1 - δ ^ 2) ^ 2)⁻¹) ^ t := by rw [mul_pow]
            _ = (1 - δ) ^ (4 * t) * (((1 - δ ^ 2) ^ 2)⁻¹) ^ t := by rw [← pow_mul]
        have heq2 : ((1 - δ) ^ (4 * t - D))⁻¹ * ((1 - δ) ^ 2 / (1 + δ) ^ 2) ^ t =
            (((1 - δ ^ 2) ^ 2)⁻¹) ^ t * (1 - δ) ^ D := by
          rw [heq1, ← mul_assoc, hpow_split, mul_comm]
        exact heq2
      have hterm1 : (((1 - δ ^ 2) ^ 2)⁻¹) ^ t ≤ Real.exp (4 * (t : ℝ) * δ ^ 2) := by
        calc (((1 - δ ^ 2) ^ 2)⁻¹) ^ t ≤ (Real.exp (4 * δ ^ 2)) ^ t :=
              pow_le_pow_left₀ (by positivity) (one_sub_sq_sq_inv_le_exp hδ0 hδ14) t
          _ = Real.exp (4 * (t : ℝ) * δ ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hterm2 : (1 - δ) ^ D ≤ Real.exp (-(D : ℝ) * δ / 2) := by
        have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
        have h2 : Real.exp (-δ) ≤ Real.exp (-δ / 2) := by rw [Real.exp_le_exp]; linarith
        calc (1 - δ) ^ D ≤ (Real.exp (-δ / 2)) ^ D := pow_le_pow_left₀ h1d_pos.le (le_trans h1 h2) D
          _ = Real.exp (-(D : ℝ) * δ / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_mul : Real.exp (4 * (t : ℝ) * δ ^ 2) * Real.exp (-(D : ℝ) * δ / 2) ≤
          Real.exp (-(D : ℝ) * δ / 10) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h8t : 4 * (t : ℝ) * δ ≤ (D : ℝ) / 5 := by
          have := mul_le_mul_of_nonneg_left hδD (by positivity : 0 ≤ 4 * (t : ℝ))
          have hrw : 4 * (t : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) = (D : ℝ) / 5 := by
            field_simp [ht_pos.ne']; ring
          linarith
        nlinarith [mul_le_mul_of_nonneg_right h8t hδ0]
      refine le_trans (by convert hmkv) ?_
      rw [hrhs_eq]
      exact le_trans (mul_le_mul hterm1 hterm2 (by positivity) (by positivity)) hexp_mul
  have hmono :
      geomPairTupleExpect t (fun cs => if (D : ℝ) ≤ |(cs.sum : ℝ) - 4 * (t : ℝ)| then (1 : ℝ) else 0) ≤
        geomPairTupleExpect t (fun cs =>
          (if 4 * t + D ≤ cs.sum then (1 : ℝ) else 0) +
          (if cs.sum + D ≤ 4 * t then (1 : ℝ) else 0)) := by
    refine geomPairTupleExpect_mono_of_bd t 2 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun cs _ _ => ?_)
      (fun _ _ _ => by split_ifs <;> norm_num)
    by_cases h : (D : ℝ) ≤ |(cs.sum : ℝ) - 4 * (t : ℝ)|
    · simp only [h, ↓reduceIte]
      rcases le_or_gt (4 * t) cs.sum with hle | hlt
      · have h1 : 4 * t + D ≤ cs.sum := by
          have hsub : (cs.sum : ℝ) - 4 * (t : ℝ) = |(cs.sum : ℝ) - 4 * (t : ℝ)| :=
            (abs_of_nonneg (by linarith [show (4 * t : ℝ) ≤ cs.sum from by exact_mod_cast hle])).symm
          have hr : (4 * t + D : ℝ) ≤ cs.sum := by linarith
          exact_mod_cast hr
        simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
      · have h2 : cs.sum + D ≤ 4 * t := by
          have hsub : 4 * (t : ℝ) - (cs.sum : ℝ) = |(cs.sum : ℝ) - 4 * (t : ℝ)| := by
            have hlt_r : (cs.sum : ℝ) - 4 * (t : ℝ) < 0 := by linarith [show (cs.sum : ℝ) < 4 * t from by exact_mod_cast hlt]
            rw [abs_of_neg hlt_r]; ring
          have hr : (cs.sum + D : ℝ) ≤ 4 * t := by linarith
          exact_mod_cast hr
        simp only [h2, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  rw [geomPairTupleExpect_add_of_bd t 1 _ _
    (fun _ _ _ => by split_ifs <;> norm_num)
    (fun _ _ _ => by split_ifs <;> norm_num)] at hmono
  linarith

def SubintervalGood (L₂ m : ℕ) (cs : List ℕ) : Prop :=
  ∀ i t : ℕ, i + t ≤ m → L₂ ^ 3 ≤ t →
    |(((cs.drop i).take t).sum : ℝ) - 4 * (t : ℝ)| < (Nat.sqrt t : ℝ) * (L₂ : ℝ)

theorem subinterval_dev_all {C_max L₂ m : ℕ} {cs : List ℕ}
    (hsmall : HasSmallJumps C_max cs) (hsub : SubintervalGood L₂ m cs)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    |(((cs.drop i).take (j - i)).sum : ℝ) - 4 * ((j - i : ℕ) : ℝ)| ≤
      (Nat.sqrt (j - i) : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) := by
  by_cases hbig : L₂ ^ 3 ≤ j - i
  · have hlt := hsub i (j - i) (by omega) hbig
    have hnn : (0 : ℝ) ≤ ((C_max + 4) * L₂ ^ 3 : ℝ) := by positivity
    linarith
  · have hlt : j - i < L₂ ^ 3 := Nat.lt_of_not_ge hbig
    have hsum_le : ((cs.drop i).take (j - i)).sum ≤ (j - i) * C_max := by
      have hmem : ∀ c ∈ (cs.drop i).take (j - i), c ≤ C_max := fun c hc =>
        hsmall c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
      have hlen_sub : ((cs.drop i).take (j - i)).length ≤ j - i := by
        simp [List.length_take, List.length_drop]
      calc ((cs.drop i).take (j - i)).sum ≤ ((cs.drop i).take (j - i)).length * C_max :=
            List.sum_le_length_nsmul _ _ hmem
        _ ≤ (j - i) * C_max := Nat.mul_le_mul_right C_max hlen_sub
    have hsum_r : (((cs.drop i).take (j - i)).sum : ℝ) ≤ (L₂ : ℝ) ^ 3 * (C_max : ℝ) := by
      have h1 : (((cs.drop i).take (j - i)).sum : ℝ) ≤ ((j - i : ℕ) : ℝ) * (C_max : ℝ) := by exact_mod_cast hsum_le
      have h2r : ((j - i : ℕ) : ℝ) ≤ (L₂ : ℝ) ^ 3 := by exact_mod_cast hlt.le
      nlinarith [show (0 : ℝ) ≤ C_max by positivity]
    have h4_r : 4 * ((j - i : ℕ) : ℝ) ≤ 4 * (L₂ : ℝ) ^ 3 := by
      have h2r : ((j - i : ℕ) : ℝ) ≤ (L₂ : ℝ) ^ 3 := by exact_mod_cast hlt.le
      linarith
    have hsum_nn : (0 : ℝ) ≤ (((cs.drop i).take (j - i)).sum : ℝ) := by positivity
    have h4_nn : (0 : ℝ) ≤ 4 * ((j - i : ℕ) : ℝ) := by positivity
    have hsqrt_nn : (0 : ℝ) ≤ (Nat.sqrt (j - i) : ℝ) * (L₂ : ℝ) := by positivity
    have hmul_eq : ((C_max + 4) * L₂ ^ 3 : ℝ) = (L₂ : ℝ) ^ 3 * (C_max : ℝ) + 4 * (L₂ : ℝ) ^ 3 := by
      push_cast; ring
    have habs : |(((cs.drop i).take (j - i)).sum : ℝ) - 4 * ((j - i : ℕ) : ℝ)| ≤
        ((C_max + 4) * L₂ ^ 3 : ℝ) := by
      rw [abs_le, hmul_eq]
      constructor <;> linarith
    linarith

private theorem geomPairTupleExpect_subinterval_single_bad (i t m L₂ : ℕ)
    (hit : i + t ≤ m) (hL : 2 ≤ L₂) (htL : L₂ ^ 3 ≤ t) :
    geomPairTupleExpect m
        (fun cs => if (Nat.sqrt t : ℝ) * (L₂ : ℝ) ≤
            |(((cs.drop i).take t).sum : ℝ) - 4 * (t : ℝ)| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
  have ht4 : 4 ≤ t := by
    have h8 : 2 ^ 3 ≤ L₂ ^ 3 := Nat.pow_le_pow_left hL 3
    omega
  have ht1 : 1 ≤ t := by omega
  have hsub := geomPairTupleExpect_subslice i t m hit
    (fun ls => (Nat.sqrt t : ℝ) * (L₂ : ℝ) ≤ |(ls.sum : ℝ) - 4 * (t : ℝ)|)
  rw [hsub]
  set D : ℕ := Nat.sqrt t * L₂
  have hD_cast : (D : ℝ) = (Nat.sqrt t : ℝ) * (L₂ : ℝ) := by dsimp [D]; push_cast; rfl
  have hch := geomPairTupleExpect_chernoff_dev t D ht1
  dsimp only at hch
  rw [hD_cast] at hch
  have hle_exp : 2 * Real.exp (-(D : ℝ) * min (1 / 4 : ℝ) ((D : ℝ) / (20 * (t : ℝ))) / 10) ≤
      2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have hsq_ge : (t : ℝ) / 4 ≤ (Nat.sqrt t : ℝ) ^ 2 := by
      have hs1 : 1 ≤ Nat.sqrt t := Nat.sqrt_pos.mpr (by omega)
      have hlt_sq : t < (Nat.sqrt t + 1) ^ 2 := by have h := Nat.lt_succ_sqrt t; nlinarith
      have h2s : Nat.sqrt t + 1 ≤ 2 * Nat.sqrt t := by omega
      have hlt4 : t < 4 * (Nat.sqrt t) ^ 2 := by
        calc t < (Nat.sqrt t + 1) ^ 2 := hlt_sq
          _ ≤ (2 * Nat.sqrt t) ^ 2 := Nat.pow_le_pow_left h2s 2
          _ = 4 * (Nat.sqrt t) ^ 2 := by ring
      have hlt4_r : (t : ℝ) < 4 * (Nat.sqrt t : ℝ) ^ 2 := by exact_mod_cast hlt4
      linarith
    by_cases hsmall : (D : ℝ) ≤ 5 * (t : ℝ)
    · have hmin : min (1 / 4 : ℝ) ((D : ℝ) / (20 * (t : ℝ))) = (D : ℝ) / (20 * (t : ℝ)) := by
        refine min_eq_right ?_; rw [div_le_iff₀ (by positivity)]; linarith
      rw [hmin]
      have hD2 : (t : ℝ) / 4 * (L₂ : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
        rw [hD_cast]
        calc (t : ℝ) / 4 * (L₂ : ℝ) ^ 2 ≤ (Nat.sqrt t : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hsq_ge (by positivity)
          _ = ((Nat.sqrt t : ℝ) * (L₂ : ℝ)) ^ 2 := by ring
      have hdiv : ((L₂ : ℝ) ^ 2) / 800 ≤ (D : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) / 10 := by
        have hEq : (D : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) / 10 = (D : ℝ) ^ 2 / (200 * (t : ℝ)) := by ring
        rw [hEq, le_div_iff₀ (by positivity)]
        calc (L₂ : ℝ) ^ 2 / 800 * (200 * (t : ℝ)) = (t : ℝ) / 4 * (L₂ : ℝ) ^ 2 := by ring
          _ ≤ (D : ℝ) ^ 2 := hD2
      linarith
    · have hbig : 5 * (t : ℝ) < (D : ℝ) := lt_of_not_ge hsmall
      have hmin : min (1 / 4 : ℝ) ((D : ℝ) / (20 * (t : ℝ))) = 1 / 4 := by
        refine min_eq_left ?_; rw [le_div_iff₀ (by positivity)]; linarith
      rw [hmin]
      have hL2_le_t : (L₂ : ℝ) ^ 2 ≤ (t : ℝ) := by
        have h1 : L₂ ^ 2 ≤ L₂ ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast le_trans h1 htL
      linarith
  rw [hD_cast] at hle_exp
  exact le_trans (le_trans (le_of_eq rfl) hch) hle_exp

theorem geomPairTupleExpect_subinterval_bad_le (m L₂ : ℕ) (hL : 2 ≤ L₂) :
    geomPairTupleExpect m (fun cs => if SubintervalGood L₂ m cs then (0 : ℝ) else 1) ≤
      2 * ((m : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
  set S : Finset (ℕ × ℕ) :=
    (Finset.range m ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m ∧ L₂ ^ 3 ≤ p.2)
  let Q : (ℕ × ℕ) → List ℕ → Prop := fun p cs =>
    (Nat.sqrt p.2 : ℝ) * (L₂ : ℝ) ≤ |(((cs.drop p.1).take p.2).sum : ℝ) - 4 * (p.2 : ℝ)|
  have himp : ∀ cs : List ℕ, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
      ¬ SubintervalGood L₂ m cs → ∃ p ∈ S, Q p cs := by
    intro cs _ _ hnot
    simp only [SubintervalGood, not_forall, not_lt] at hnot
    rcases hnot with ⟨i, t, hit, htL, hbad⟩
    have ht1 : 1 ≤ t := by
      have h1 : 1 ≤ L₂ ^ 3 := Nat.one_le_pow 3 L₂ (by omega)
      omega
    refine ⟨(i, t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ⟨hit, htL⟩⟩, hbad⟩
  have hmono_u :
      geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m (fun cs => ∑ p ∈ S, if Q p cs then (1 : ℝ) else 0) := by
    refine geomPairTupleExpect_mono_of_bd m (S.card + 1 : ℝ) _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun cs hlen h2 => by
        by_cases hbad : ¬ SubintervalGood L₂ m cs
        · rcases himp cs hlen h2 hbad with ⟨p, hp, hq⟩
          simp only [hbad, ↓reduceIte]
          have h1s : (1 : ℝ) ≤ if Q p cs then 1 else 0 := by simp only [hq, ↓reduceIte, le_rfl]
          exact le_trans h1s (Finset.single_le_sum (f := fun p => if Q p cs then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hp)
        · simp only [hbad, ↓reduceIte]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (fun cs _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num)
        (by simp only [nsmul_eq_mul, mul_one]; linarith))
  have hunion :
      geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0) ≤
        ∑ p ∈ S, geomPairTupleExpect m (fun cs => if Q p cs then (1 : ℝ) else 0) :=
    le_trans hmono_u (geomPairTupleExpect_finset_sum_le S m (fun p cs => if Q p cs then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num))
  have hcongr : geomPairTupleExpect m (fun cs => if SubintervalGood L₂ m cs then (0 : ℝ) else 1) =
      geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0) :=
    geomPairTupleExpect_congr_len m _ _ fun cs _ _ => by by_cases h : SubintervalGood L₂ m cs <;> simp [h]
  rw [hcongr]
  have hterm : ∀ p ∈ S, geomPairTupleExpect m (fun cs => if Q p cs then (1 : ℝ) else 0) ≤
      2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := fun p hp => by
    rcases (Finset.mem_filter.mp hp).2 with ⟨hit, htL⟩
    exact geomPairTupleExpect_subinterval_single_bad p.1 p.2 m L₂ hit hL htL
  have hsum_bd : ∑ p ∈ S, geomPairTupleExpect m (fun cs => if Q p cs then (1 : ℝ) else 0) ≤
      (S.card : ℝ) * (2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800)) :=
    le_trans (Finset.sum_le_sum hterm) (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcard_le : S.card ≤ m ^ 2 := by
    let S' := (Finset.range m ×ˢ (Finset.Icc 1 m)).filter (fun p => p.1 + p.2 ≤ m ∧ L₂ ^ 3 ≤ p.2)
    have hsub : S ⊆ S' := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hm, hit, htL⟩
      rcases Finset.mem_product.mp hm with ⟨hp1, hp2⟩
      have hp2_1 : 1 ≤ p.2 := le_trans (Nat.one_le_pow 3 L₂ (by omega)) htL
      have hp2_m : p.2 ≤ m := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, Finset.mem_Icc.mpr ⟨hp2_1, hp2_m⟩⟩, hit, htL⟩
    have hc1 : S.card ≤ S'.card := Finset.card_le_card hsub
    have hc2 : S'.card ≤ (Finset.range m ×ˢ Finset.Icc 1 m).card := Finset.card_le_card (Finset.filter_subset _ _)
    have hc3 : (Finset.range m ×ˢ Finset.Icc 1 m).card = m ^ 2 := by
      rw [Finset.card_product, Finset.card_range, Nat.card_Icc]; simp [sq]
    omega
  have hcard_r : (S.card : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hcard_le
  calc geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0)
      ≤ ∑ p ∈ S, geomPairTupleExpect m (fun cs => if Q p cs then (1 : ℝ) else 0) := hunion
    _ ≤ (S.card : ℝ) * (2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800)) := hsum_bd
    _ ≤ ((m : ℝ) ^ 2) * (2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800)) :=
        mul_le_mul_of_nonneg_right hcard_r (by positivity)
    _ = 2 * ((m : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by ring

/-! ### Minimal Prefix-Free Wall Tracker (`EpochTrk`) & Tree Pigeonhole -/

private structure EpochTrk where
  curL : ℕ
  steps : ℕ
  curWall : Option ℕ
  epCount : ℕ

private def initEpochTrk (L₀ : ℕ) : EpochTrk :=
  { curL := L₀ + 2, steps := 0, curWall := none, epCount := 0 }

private def trkClear (st : EpochTrk) : Bool :=
  match st.curWall with
  | none => true
  | some w => decide (w < st.curL)

private def stepEpochTrk (n t_s : ℕ) (ξ : ZMod (3 ^ n)) (st : EpochTrk) (c : ℕ) : EpochTrk :=
  let clear := trkClear st
  let enter := clear && decide (isBlack n (n - (t_s + 2 * st.steps)) st.curL ξ)
  let curWall' :=
    if clear then
      if enter then some (pointWall n (n - (t_s + 2 * st.steps)) st.curL ξ) else none
    else st.curWall
  let epCount' := if enter then st.epCount + 1 else st.epCount
  { curL := st.curL + c, steps := st.steps + 1, curWall := curWall', epCount := epCount' }

private def runEpochTrk (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (pref : List ℕ) : EpochTrk :=
  pref.foldl (stepEpochTrk n t_s ξ) (initEpochTrk L₀)

def isEpochStartAt (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (z : ℕ) (pref : List ℕ) : Bool :=
  let st := runEpochTrk n t_s L₀ ξ pref
  trkClear st && decide (isBlack n (n - (t_s + 2 * st.steps)) st.curL ξ) && decide (st.epCount = z)

private theorem foldl_stepEpochTrk_steps_curL_mono (n t_s : ℕ) (ξ : ZMod (3 ^ n))
    (st : EpochTrk) (l : List ℕ) :
    (l.foldl (stepEpochTrk n t_s ξ) st).steps = st.steps + l.length ∧
      (l.foldl (stepEpochTrk n t_s ξ) st).curL = st.curL + l.sum ∧
      st.epCount ≤ (l.foldl (stepEpochTrk n t_s ξ) st).epCount := by
  induction l generalizing st with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons, List.length_cons, List.sum_cons]
    have h1 := ih (stepEpochTrk n t_s ξ st c)
    have hstep : (stepEpochTrk n t_s ξ st c).steps = st.steps + 1 := rfl
    have hcurL : (stepEpochTrk n t_s ξ st c).curL = st.curL + c := rfl
    have hep : st.epCount ≤ (stepEpochTrk n t_s ξ st c).epCount := by
      dsimp [stepEpochTrk]; split_ifs <;> omega
    omega

private theorem runEpochTrk_steps (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (pref : List ℕ) :
    (runEpochTrk n t_s L₀ ξ pref).steps = pref.length := by
  simpa [runEpochTrk, initEpochTrk] using (foldl_stepEpochTrk_steps_curL_mono n t_s ξ (initEpochTrk L₀) pref).1

private theorem runEpochTrk_curL (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (pref : List ℕ) :
    (runEpochTrk n t_s L₀ ξ pref).curL = L₀ + 2 + pref.sum := by
  simpa [runEpochTrk, initEpochTrk, add_assoc] using (foldl_stepEpochTrk_steps_curL_mono n t_s ξ (initEpochTrk L₀) pref).2.1

private theorem runEpochTrk_append (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (a b : List ℕ) :
    runEpochTrk n t_s L₀ ξ (a ++ b) = b.foldl (stepEpochTrk n t_s ξ) (runEpochTrk n t_s L₀ ξ a) :=
  List.foldl_append

theorem isEpochStartAt_unique (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (z : ℕ) (a b : List ℕ)
    (ha : isEpochStartAt n t_s L₀ ξ z a = true) (hb : b ≠ []) :
    isEpochStartAt n t_s L₀ ξ z (a ++ b) = false := by
  cases b with
  | nil => exact absurd rfl hb
  | cons c b' =>
    unfold isEpochStartAt at ha ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    rcases ha with ⟨⟨hclr, hblk⟩, hep⟩
    have hstep_ep : (stepEpochTrk n t_s ξ (runEpochTrk n t_s L₀ ξ a) c).epCount = z + 1 := by
      dsimp [stepEpochTrk]
      have hent : (trkClear (runEpochTrk n t_s L₀ ξ a) &&
          decide (isBlack n (n - (t_s + 2 * (runEpochTrk n t_s L₀ ξ a).steps))
            (runEpochTrk n t_s L₀ ξ a).curL ξ)) = true := by simp [hclr, hblk]
      simp [hent, hep]
    have hmono := (foldl_stepEpochTrk_steps_curL_mono n t_s ξ
      (stepEpochTrk n t_s ξ (runEpochTrk n t_s L₀ ξ a) c) b').2.2
    rw [runEpochTrk_append, List.foldl_cons]
    have hgt : z < (b'.foldl (stepEpochTrk n t_s ξ)
        (stepEpochTrk n t_s ξ (runEpochTrk n t_s L₀ ξ a) c)).epCount := by omega
    simp [Nat.ne_of_gt hgt]

private def epochCount (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) : ℕ :=
  (runEpochTrk n t_s L₀ ξ cs).epCount

private theorem runEpochTrk_epCount_mono {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    {i j : ℕ} (hij : i ≤ j) :
    (runEpochTrk n t_s L₀ ξ (cs.take i)).epCount ≤
      (runEpochTrk n t_s L₀ ξ (cs.take j)).epCount := by
  have hsplit : cs.take j = cs.take i ++ (cs.take j).drop i := by
    have h := (List.take_append_drop i (cs.take j)).symm
    rwa [List.take_take, Nat.min_eq_left hij] at h
  rw [hsplit, runEpochTrk_append]
  exact (foldl_stepEpochTrk_steps_curL_mono n t_s ξ _ _).2.2

private theorem exists_epochStartStep {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} (cs : List ℕ)
    {z : ℕ} (hz : z < epochCount n t_s L₀ ξ cs) :
    ∃ j < cs.length, isEpochStartAt n t_s L₀ ξ z (cs.take j) = true := by
  have hP : ∃ k ≤ cs.length, z < (runEpochTrk n t_s L₀ ξ (cs.take k)).epCount :=
    ⟨cs.length, le_rfl, by simpa [epochCount] using hz⟩
  let S := (Finset.range (cs.length + 1)).filter
    fun k => z < (runEpochTrk n t_s L₀ ξ (cs.take k)).epCount
  have hne : S.Nonempty := ⟨cs.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by simpa [epochCount] using hz⟩⟩
  let k := S.min' hne
  have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
  have hk_lt : k ≤ cs.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1)
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hzero : (runEpochTrk n t_s L₀ ξ (cs.take k)).epCount = 0 := by
      rw [hk0, List.take_zero]
      rfl
    have hlt := hk_mem.2
    rw [hzero] at hlt
    omega
  let j := k - 1
  have hj_lt : j < cs.length := by omega
  have hj_le : (runEpochTrk n t_s L₀ ξ (cs.take j)).epCount ≤ z := by
    by_contra hgt
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.not_le.mp hgt⟩
    have := Finset.min'_le S j hj_mem
    omega
  have htake_k : cs.take k = cs.take j ++ [cs[j]] := by
    have h := List.take_succ_eq_append_getElem (i := j) (l := cs) hj_lt
    simpa [j, show j + 1 = k by omega] using h
  have hstep_ep : (stepEpochTrk n t_s ξ (runEpochTrk n t_s L₀ ξ (cs.take j)) cs[j]).epCount =
      (runEpochTrk n t_s L₀ ξ (cs.take j)).epCount +
        (if trkClear (runEpochTrk n t_s L₀ ξ (cs.take j)) &&
            decide (isBlack n (n - (t_s + 2 * (runEpochTrk n t_s L₀ ξ (cs.take j)).steps))
              (runEpochTrk n t_s L₀ ξ (cs.take j)).curL ξ)
          then 1 else 0) := by
    dsimp [stepEpochTrk]; split_ifs <;> omega
  have hinc : (runEpochTrk n t_s L₀ ξ (cs.take k)).epCount =
      (stepEpochTrk n t_s ξ (runEpochTrk n t_s L₀ ξ (cs.take j)) cs[j]).epCount := by
    rw [htake_k, runEpochTrk_append]; rfl
  have h_eq : (runEpochTrk n t_s L₀ ξ (cs.take j)).epCount = z := by
    have := hk_mem.2
    rw [hinc, hstep_ep] at this
    split_ifs at this <;> omega
  have hent_true : (trkClear (runEpochTrk n t_s L₀ ξ (cs.take j)) &&
      decide (isBlack n (n - (t_s + 2 * (runEpochTrk n t_s L₀ ξ (cs.take j)).steps))
        (runEpochTrk n t_s L₀ ξ (cs.take j)).curL ξ)) = true := by
    have := hk_mem.2
    rw [hinc, hstep_ep] at this
    by_contra hnot
    simp only [Bool.not_eq_true] at hnot
    simp [hnot] at this
    omega
  refine ⟨j, hj_lt, ?_⟩
  unfold isEpochStartAt
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hent_true
  exact ⟨hent_true, h_eq⟩

private noncomputable def epochStartStep (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  if h : z < epochCount n t_s L₀ ξ cs then Classical.choose (exists_epochStartStep cs h) else cs.length

private theorem epochStartStep_spec {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ} {z : ℕ}
    (hz : z < epochCount n t_s L₀ ξ cs) :
    epochStartStep n t_s L₀ ξ cs z < cs.length ∧
      isEpochStartAt n t_s L₀ ξ z (cs.take (epochStartStep n t_s L₀ ξ cs z)) = true := by
  simp only [epochStartStep, hz, ↓reduceDIte]
  exact Classical.choose_spec (exists_epochStartStep cs hz)

private def epochWidth (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  let s := epochStartStep n t_s L₀ ξ cs z
  pointVal2 n (n - (t_s + 2 * s)) (L₀ + 2 + (cs.take s).sum) ξ

private def epochWall (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  let s := epochStartStep n t_s L₀ ξ cs z
  pointWall n (n - (t_s + 2 * s)) (L₀ + 2 + (cs.take s).sum) ξ

private noncomputable def epochEndStep (n t_s L₀ : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (z : ℕ) : ℕ :=
  let s := epochStartStep n t_s L₀ ξ cs z
  let w := epochWall n t_s L₀ ξ cs z
  let E := (Finset.range (cs.length + 1)).filter
    fun j => s < j ∧ (w < L₀ + 2 + (cs.take j).sum ∨ j = cs.length)
  if h : E.Nonempty then E.min' h else cs.length

private theorem epochEndStep_bounds {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ} {z : ℕ}
    (hz : z < epochCount n t_s L₀ ξ cs) :
    epochStartStep n t_s L₀ ξ cs z < epochEndStep n t_s L₀ ξ cs z ∧
      epochEndStep n t_s L₀ ξ cs z ≤ cs.length ∧
      (∀ j, epochStartStep n t_s L₀ ξ cs z < j → j < epochEndStep n t_s L₀ ξ cs z →
        L₀ + 2 + (cs.take j).sum ≤ epochWall n t_s L₀ ξ cs z) ∧
      (epochEndStep n t_s L₀ ξ cs z < cs.length →
        epochWall n t_s L₀ ξ cs z < L₀ + 2 + (cs.take (epochEndStep n t_s L₀ ξ cs z)).sum) := by
  have hs_lt := (epochStartStep_spec hz).1
  unfold epochEndStep
  dsimp only
  set s := epochStartStep n t_s L₀ ξ cs z
  set w := epochWall n t_s L₀ ξ cs z
  set E := (Finset.range (cs.length + 1)).filter
    fun j => s < j ∧ (w < L₀ + 2 + (cs.take j).sum ∨ j = cs.length)
  have hlen_mem : cs.length ∈ E :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs_lt, Or.inr rfl⟩
  have hne : E.Nonempty := ⟨cs.length, hlen_mem⟩
  simp only [hne, ↓reduceDIte]
  have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem E hne)
  have hmin_lt : s < E.min' hne := hmin_mem.2.1
  have hmin_le : E.min' hne ≤ cs.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmin_mem.1)
  refine ⟨hmin_lt, hmin_le, ?_, ?_⟩
  · intro j hlj hjlt
    by_contra hnot
    have hj_mem : j ∈ E := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hlj, Or.inl (Nat.not_le.mp hnot)⟩
    have := Finset.min'_le E j hj_mem
    omega
  · intro hlt
    rcases hmin_mem.2.2 with hw | heq
    · exact hw
    · omega

private theorem runEpochTrk_during_epoch {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ} {z : ℕ}
    (hz : z < epochCount n t_s L₀ ξ cs) :
    ∀ j, epochStartStep n t_s L₀ ξ cs z < j → j ≤ epochEndStep n t_s L₀ ξ cs z →
      (runEpochTrk n t_s L₀ ξ (cs.take j)).curWall = some (epochWall n t_s L₀ ξ cs z) ∧
        (runEpochTrk n t_s L₀ ξ (cs.take j)).epCount = z + 1 := by
  have hspec := epochStartStep_spec hz
  have heb := epochEndStep_bounds hz
  set s := epochStartStep n t_s L₀ ξ cs z
  set w := epochWall n t_s L₀ ξ cs z
  intro j hlt hjle
  obtain ⟨d, rfl⟩ : ∃ d, j = s + 1 + d := ⟨j - (s + 1), by omega⟩
  induction d with
  | zero =>
    have htake : cs.take (s + 1) = cs.take s ++ [cs[s]] :=
      List.take_succ_eq_append_getElem hspec.1
    rw [htake, runEpochTrk_append, List.foldl_cons, List.foldl_nil]
    have hst := hspec.2
    unfold isEpochStartAt at hst
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
    dsimp [stepEpochTrk]
    simp only [hst.1.1, hst.1.2, decide_true, Bool.and_self, ↓reduceIte, hst.2]
    have hweq : pointWall n (n - (t_s + 2 * (runEpochTrk n t_s L₀ ξ (cs.take s)).steps))
        (runEpochTrk n t_s L₀ ξ (cs.take s)).curL ξ = w := by
      dsimp [w, epochWall]
      rw [runEpochTrk_steps, runEpochTrk_curL, List.length_take_of_le hspec.1.le]
    exact ⟨by simp only [hweq], trivial⟩
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    have hs1d_lt : s + 1 + d < cs.length := by omega
    have htake : cs.take (s + 1 + (d + 1)) = cs.take (s + 1 + d) ++ [cs[s + 1 + d]] :=
      List.take_succ_eq_append_getElem hs1d_lt
    rw [htake, runEpochTrk_append, List.foldl_cons, List.foldl_nil]
    have hw_le : L₀ + 2 + (cs.take (s + 1 + d)).sum ≤ w := heb.2.2.1 _ (by omega) (by omega)
    have hclr : trkClear (runEpochTrk n t_s L₀ ξ (cs.take (s + 1 + d))) = false := by
      dsimp [trkClear]
      rw [ih'.1, runEpochTrk_curL]
      simp [Nat.not_lt.mpr hw_le]
    dsimp [stepEpochTrk]
    simp [hclr, ih'.1, ih'.2]

private theorem epoch_order {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ} {x y : ℕ}
    (hxy : x < y) (hy : y < epochCount n t_s L₀ ξ cs) :
    epochEndStep n t_s L₀ ξ cs x ≤ epochStartStep n t_s L₀ ξ cs y := by
  have hx := lt_trans hxy hy
  have hdur := runEpochTrk_during_epoch hx
  have hsy := epochStartStep_spec hy
  have hsy_ep : (runEpochTrk n t_s L₀ ξ (cs.take (epochStartStep n t_s L₀ ξ cs y))).epCount = y := by
    have h := hsy.2; unfold isEpochStartAt at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  by_contra hlt
  have h_le : epochStartStep n t_s L₀ ξ cs y < epochEndStep n t_s L₀ ξ cs x := Nat.lt_of_not_ge hlt
  have hsx_lt_sy : epochStartStep n t_s L₀ ξ cs x < epochStartStep n t_s L₀ ξ cs y := by
    by_contra hnot
    have h_le2 : epochStartStep n t_s L₀ ξ cs y ≤ epochStartStep n t_s L₀ ξ cs x := Nat.not_lt.mp hnot
    have hm := runEpochTrk_epCount_mono (n := n) (t_s := t_s) (L₀ := L₀) (ξ := ξ) (cs := cs) h_le2
    have hx_ep : (runEpochTrk n t_s L₀ ξ (cs.take (epochStartStep n t_s L₀ ξ cs x))).epCount = x := by
      have h := (epochStartStep_spec hx).2; unfold isEpochStartAt at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
    rw [hsy_ep, hx_ep] at hm
    omega
  have hst_sy := hsy.2
  unfold isEpochStartAt at hst_sy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_sy
  have hdur_w := (hdur _ hsx_lt_sy h_le.le).1
  have hw_le : L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs y)).sum ≤ epochWall n t_s L₀ ξ cs x :=
    (epochEndStep_bounds hx).2.2.1 _ hsx_lt_sy h_le
  have hclr_f : trkClear (runEpochTrk n t_s L₀ ξ (cs.take (epochStartStep n t_s L₀ ξ cs y))) = false := by
    dsimp [trkClear]
    rw [hdur_w, runEpochTrk_curL]
    simp [Nat.not_lt.mpr hw_le]
  rw [hst_sy.1.1] at hclr_f
  cases hclr_f

private theorem epoch_width_step_bound {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (h2 : ∀ c ∈ cs, 2 ≤ c) {z : ℕ} (hz : z < epochCount n t_s L₀ ξ cs) :
    epochEndStep n t_s L₀ ξ cs z - epochStartStep n t_s L₀ ξ cs z ≤ epochWidth n t_s L₀ ξ cs z + 1 := by
  have heb := epochEndStep_bounds hz
  set s := epochStartStep n t_s L₀ ξ cs z
  set e := epochEndStep n t_s L₀ ξ cs z
  set w := epochWall n t_s L₀ ξ cs z
  set d := epochWidth n t_s L₀ ξ cs z
  have he1_le : s ≤ e - 1 := by omega
  have he1_lt : e - 1 < e := by omega
  have hsum_drop : ∀ i j, i ≤ j → j ≤ cs.length → 2 * (j - i) ≤ (cs.take j).sum - (cs.take i).sum := by
    intro i j hij hj
    have htake : cs.take j = cs.take i ++ ((cs.take j).drop i) := by
      have h := (List.take_append_drop i (cs.take j)).symm
      rwa [List.take_take, Nat.min_eq_left hij] at h
    have hs := congrArg List.sum htake
    rw [List.sum_append] at hs
    have hdrop_len : ((cs.take j).drop i).length = j - i := by
      simp [List.length_drop, List.length_take, Nat.min_eq_left hj]
    have hge2 : ∀ l : List ℕ, (∀ c ∈ l, 2 ≤ c) → 2 * l.length ≤ l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        have ha := hl a (by simp)
        have hl' := ih fun y hy => hl y (by simp [hy])
        simp; omega
    have hsub := hge2 ((cs.take j).drop i) fun c hc => h2 c (List.mem_of_mem_take (List.mem_of_mem_drop hc))
    omega
  have hs1 := hsum_drop s (e - 1) he1_le (by omega)
  by_cases he1_eq : e - 1 = s
  · omega
  · have hs_lt_e1 : s < e - 1 := by omega
    have hw_e1 := heb.2.2.1 (e - 1) hs_lt_e1 he1_lt
    have hw_eq : w = L₀ + 2 + (cs.take s).sum + d := rfl
    omega

private theorem whiteCount_drop_eq {n t L : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ} {j : ℕ} (hj : j ≤ cs.length) :
    whiteCount n t L ξ cs =
      whiteCount n t L ξ (cs.take j) + whiteCount n (t + 2 * j) (L + (cs.take j).sum) ξ (cs.drop j) := by
  conv_lhs => rw [← List.take_append_drop j cs]
  rw [whiteCount_append, List.length_take_of_le hj]

private theorem whiteCount_cons_step {n t L : ℕ} {ξ : ZMod (3 ^ n)} (c : ℕ) (cs : List ℕ) :
    whiteCount n t L ξ (c :: cs) =
      (if isWhite n (n - t) (L + 2) ξ then 1 else 0) + whiteCount n (t + 2) (L + c) ξ cs := rfl

private theorem whiteCount_idx_ge {n t L : ℕ} {ξ : ZMod (3 ^ n)} (cs : List ℕ)
    (W : Finset ℕ) (hW : ∀ i ∈ W, i < cs.length ∧ isWhite n (n - (t + 2 * i)) (L + 2 + (cs.take i).sum) ξ) :
    W.card ≤ whiteCount n t L ξ cs := by
  induction cs generalizing t L W with
  | nil =>
    have h0 : W = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      have := (hW i hi).1; simp at this
    subst h0; simp [whiteCount]
  | cons c cs ih =>
    let W' : Finset ℕ := (W.filter (0 < ·)).image (· - 1)
    have hW'_spec : ∀ j ∈ W', j < cs.length ∧
        isWhite n (n - (t + 2 + 2 * j)) (L + c + 2 + (cs.take j).sum) ξ := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      rcases Finset.mem_filter.mp hi with ⟨hiW, hi0⟩
      have hsp := hW i hiW
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨by simpa using hsp.1, ?_⟩
      have htw := hsp.2
      rw [show t + 2 * (j + 1) = t + 2 + 2 * j by omega,
        List.take_succ_cons, List.sum_cons,
        show L + 2 + (c + (cs.take j).sum) = L + c + 2 + (cs.take j).sum by omega] at htw
      exact htw
    have ih' := ih (t := t + 2) (L := L + c) W' hW'_spec
    have hcard_split : W.card ≤ (if 0 ∈ W then 1 else 0) + W'.card := by
      have himg : (W'.image (· + 1)).card ≤ W'.card := Finset.card_image_le
      by_cases h0 : 0 ∈ W
      · have hsub : W ⊆ insert 0 (W'.image (· + 1)) := fun i hi => by
          cases i with
          | zero => simp
          | succ j =>
            refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr
              ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 (W'.image (· + 1)))
        simp only [h0, ↓reduceIte]; omega
      · have hsub2 : W ⊆ W'.image (· + 1) := fun i hi => by
          cases i with
          | zero => exact absurd hi h0
          | succ j =>
            exact Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr
              ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩
        have h1 := Finset.card_le_card hsub2
        simp only [h0, ↓reduceIte, zero_add]; omega
    exact le_trans hcard_split (by
      by_cases h0 : 0 ∈ W
      · have h0_white : isWhite n (n - t) (L + 2) ξ := by
          have := (hW 0 h0).2; simpa using this
        simp only [h0, ↓reduceIte, whiteCount_cons_step, h0_white]; omega
      · simp only [h0, ↓reduceIte, zero_add, whiteCount_cons_step]
        split_ifs <;> omega)

private theorem triangleExitCount_idx_ge {n t L : ℕ} {ξ : ZMod (3 ^ n)} (cs : List ℕ)
    (T : Finset ℕ) (hT : ∀ i ∈ T, ∃ h : i + 1 < cs.length,
      isBlack n (n - (t + 2 * i)) (L + 2 + (cs.take i).sum) ξ ∧
        pointVal2 n (n - (t + 2 * i)) (L + 2 + (cs.take i).sum) ξ < cs[i]) :
    T.card ≤ triangleExitCount n t L ξ cs := by
  induction cs generalizing t L T with
  | nil =>
    have h0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      rcases hT i hi with ⟨h, _⟩; simp at h
    subst h0; simp [triangleExitCount]
  | cons c cs ih =>
    cases cs with
    | nil =>
      have h0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
        rcases hT i hi with ⟨h, _⟩; simp at h
      subst h0; simp [triangleExitCount]
    | cons c₂ rest =>
      let T' : Finset ℕ := (T.filter (0 < ·)).image (· - 1)
      have hT'_spec : ∀ j ∈ T', ∃ h : j + 1 < (c₂ :: rest).length,
          isBlack n (n - (t + 2 + 2 * j)) (L + c + 2 + ((c₂ :: rest).take j).sum) ξ ∧
            pointVal2 n (n - (t + 2 + 2 * j)) (L + c + 2 + ((c₂ :: rest).take j).sum) ξ <
              (c₂ :: rest)[j] := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        rcases Finset.mem_filter.mp hi with ⟨hiT, hi0⟩
        rcases hT i hiT with ⟨hi_len, hblk, hpv⟩
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        refine ⟨by simpa using hi_len, ?_⟩
        rw [show t + 2 * (j + 1) = t + 2 + 2 * j by omega,
          List.take_succ_cons, List.sum_cons,
          show L + 2 + (c + ((c₂ :: rest).take j).sum) = L + c + 2 + ((c₂ :: rest).take j).sum by omega] at hblk hpv
        exact ⟨hblk, hpv⟩
      have ih' := ih (t := t + 2) (L := L + c) T' hT'_spec
      have htec : triangleExitCount n t L ξ (c :: c₂ :: rest) =
          (if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ < c then 1 else 0) +
            triangleExitCount n (t + 2) (L + c) ξ (c₂ :: rest) := rfl
      by_cases h0 : 0 ∈ T
      · rcases hT 0 h0 with ⟨_, hblk0, hpv0⟩
        have h0' : isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ < c := by
          simpa using ⟨hblk0, hpv0⟩
        have hsub : T ⊆ insert 0 (T'.image (· + 1)) := fun i hi => by
          cases i with
          | zero => simp
          | succ j =>
            refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr
              ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩)
        have hc1 : T.card ≤ 1 + (T'.image (· + 1)).card :=
          (Finset.card_le_card hsub).trans (by have := Finset.card_insert_le 0 (T'.image (· + 1)); omega)
        have hc2 : (T'.image (· + 1)).card ≤ T'.card := Finset.card_image_le
        simp only [htec, h0'.1, h0'.2, and_self, ↓reduceIte]; omega
      · have hsub : T ⊆ T'.image (· + 1) := fun i hi => by
          cases i with
          | zero => exact absurd hi h0
          | succ j =>
            exact Finset.mem_image.mpr ⟨j, Finset.mem_image.mpr
              ⟨j + 1, Finset.mem_filter.mpr ⟨hi, Nat.zero_lt_succ j⟩, rfl⟩, rfl⟩
        have hc1 : T.card ≤ T'.card := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [htec]
        split_ifs <;> omega

private theorem epochCount_le_one_add_white_add_tri {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ¬ 3 ∣ ξ.val) (cs : List ℕ) (htm : t_s + 2 * cs.length + 15 ≤ n) :
    epochCount n t_s L₀ ξ cs ≤ 1 + whiteCount n t_s L₀ ξ cs + triangleExitCount n t_s L₀ ξ cs := by
  set ec := epochCount n t_s L₀ ξ cs
  rcases le_or_gt ec 1 with hec1 | hec_gt1
  · omega
  · have h_choice : ∀ z < ec - 1,
        (∃ i, epochStartStep n t_s L₀ ξ cs z ≤ i ∧ i < epochEndStep n t_s L₀ ξ cs z ∧
          isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ) ∨
        (let e := epochEndStep n t_s L₀ ξ cs z
         ∃ h : (e - 1) + 1 < cs.length,
           isBlack n (n - (t_s + 2 * (e - 1))) (L₀ + 2 + (cs.take (e - 1)).sum) ξ ∧
             pointVal2 n (n - (t_s + 2 * (e - 1))) (L₀ + 2 + (cs.take (e - 1)).sum) ξ < cs[e - 1]) := by
      intro z hz
      have hz_ec : z < ec := by omega
      have hsp := epochStartStep_spec hz_ec
      have heb := epochEndStep_bounds hz_ec
      have hord := epoch_order (show z < z + 1 by omega) (show z + 1 < ec by omega)
      have hsy_lt := (epochStartStep_spec (show z + 1 < ec by omega)).1
      set s := epochStartStep n t_s L₀ ξ cs z
      set e := epochEndStep n t_s L₀ ξ cs z
      set w := epochWall n t_s L₀ ξ cs z
      have he_lt_len : e < cs.length := by omega
      by_cases hexw : ∃ i, s ≤ i ∧ i < e ∧ isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
      · exact Or.inl hexw
      · right
        have hall_blk : ∀ j, s ≤ j → j < e →
            isBlack n (n - (t_s + 2 * j)) (L₀ + 2 + (cs.take j).sum) ξ ∧
              pointWall n (n - (t_s + 2 * j)) (L₀ + 2 + (cs.take j).sum) ξ = w := by
          intro j hsj hje
          obtain ⟨d, rfl⟩ : ∃ d, j = s + d := ⟨j - s, by omega⟩
          induction d with
          | zero =>
            have hst := hsp.2; unfold isEpochStartAt at hst
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
            rw [Nat.add_zero]
            have hsteps : (runEpochTrk n t_s L₀ ξ (cs.take s)).steps = s :=
              (runEpochTrk_steps n t_s L₀ ξ (cs.take s)).trans (List.length_take_of_le hsp.1.le)
            have hcurL : (runEpochTrk n t_s L₀ ξ (cs.take s)).curL = L₀ + 2 + (cs.take s).sum :=
              runEpochTrk_curL n t_s L₀ ξ (cs.take s)
            have hb_s := hst.1.2
            rw [hsteps, hcurL] at hb_s
            exact ⟨hb_s, rfl⟩
          | succ d ih =>
            have ih' := ih (by omega) (by omega)
            have hnot_w : ¬ isWhite n (n - (t_s + 2 * (s + (d + 1)))) (L₀ + 2 + (cs.take (s + (d + 1))).sum) ξ :=
              fun hw => hexw ⟨s + (d + 1), by omega, hje, hw⟩
            have hk_le : n - (t_s + 2 * (s + d)) ≤ n := Nat.sub_le _ _
            have hk15 : 15 ≤ n - (t_s + 2 * (s + d)) := by omega
            have hk2_13 : 13 ≤ n - (t_s + 2 * (s + (d + 1))) := by omega
            have hblk_next : isBlack n (n - (t_s + 2 * (s + (d + 1)))) (L₀ + 2 + (cs.take (s + (d + 1))).sum) ξ :=
              (isBlack_or_isWhite hk2_13 (Nat.sub_le _ _) ξ).resolve_right hnot_w
            have hsd_lt : s + d < cs.length := by have := heb.2.1; omega
            have hs_take : cs.take (s + d + 1) = cs.take (s + d) ++ [cs[s + d]] :=
              List.take_succ_eq_append_getElem hsd_lt
            have hs_take' : cs.take (s + (d + 1)) = cs.take (s + d) ++ [cs[s + d]] := by
              simpa [Nat.add_assoc] using hs_take
            have hsum_next : L₀ + 2 + (cs.take (s + (d + 1))).sum =
                (L₀ + 2 + (cs.take (s + d)).sum) + cs[s + d] := by
              rw [hs_take', List.sum_append, List.sum_singleton]; omega
            have hw_next : L₀ + 2 + (cs.take (s + (d + 1))).sum ≤ w := heb.2.2.1 (s + (d + 1)) (by omega) hje
            have hc_le_pv : cs[s + d] ≤ pointVal2 n (n - (t_s + 2 * (s + d))) (L₀ + 2 + (cs.take (s + d)).sum) ξ := by
              have hpw : pointWall n (n - (t_s + 2 * (s + d))) (L₀ + 2 + (cs.take (s + d)).sum) ξ = w := ih'.2
              dsimp [pointWall] at hpw
              omega
            have hsame := symRep_same_wall_of_le_val2 hk15 hk_le hξ ih'.1 hc_le_pv
            refine ⟨hblk_next, ?_⟩
            rw [show n - (t_s + 2 * (s + (d + 1))) = n - (t_s + 2 * (s + d)) - 2 by omega, hsum_next]
            exact hsame.2.1.trans ih'.2
        have hb_e1 := hall_blk (e - 1) (by omega) (by omega)
        have he1_take : cs.take e = cs.take (e - 1) ++ [cs[e - 1]] := by
          have := List.take_succ_eq_append_getElem (i := e - 1) (l := cs) (by omega)
          simpa [show e - 1 + 1 = e by omega] using this
        have hlt_w := heb.2.2.2 he_lt_len
        rw [he1_take, List.sum_append, List.sum_singleton] at hlt_w
        have hpw_eq : pointWall n (n - (t_s + 2 * (e - 1))) (L₀ + 2 + (cs.take (e - 1)).sum) ξ = w := hb_e1.2
        dsimp [pointWall] at hpw_eq
        have hpv_lt : pointVal2 n (n - (t_s + 2 * (e - 1))) (L₀ + 2 + (cs.take (e - 1)).sum) ξ < cs[e - 1] := by
          omega
        exact ⟨by have := heb.1; omega, hb_e1.1, hpv_lt⟩
    let Z_w := (Finset.range (ec - 1)).filter fun z =>
      ∃ i, epochStartStep n t_s L₀ ξ cs z ≤ i ∧ i < epochEndStep n t_s L₀ ξ cs z ∧
        isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
    let Z_t := (Finset.range (ec - 1)) \ Z_w
    have hsplit_card : ec - 1 ≤ Z_w.card + Z_t.card := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
        (fun z => ∃ i, epochStartStep n t_s L₀ ξ cs z ≤ i ∧ i < epochEndStep n t_s L₀ ξ cs z ∧
          isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ)
        (Finset.range (ec - 1)))
      dsimp only [Z_t, Z_w]
      rw [Finset.card_range] at hc
      omega
    let pickW : ℕ → ℕ := fun z =>
      if h : z ∈ Z_w then Classical.choose (Finset.mem_filter.mp h).2 else 0
    have hpickW_inj : ∀ z₁ ∈ Z_w, ∀ z₂ ∈ Z_w, pickW z₁ = pickW z₂ → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 := Classical.choose_spec (Finset.mem_filter.mp hz₁).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp hz₂).2
      simp only [pickW, hz₁, hz₂, ↓reduceDIte] at heq
      rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
      · have hz2 : z₂ < ec := by
          have hr := Finset.mem_range.mp (Finset.mem_filter.mp hz₂).1
          omega
        have := epoch_order hlt hz2
        omega
      · rfl
      · have hz1 : z₁ < ec := by
          have hr := Finset.mem_range.mp (Finset.mem_filter.mp hz₁).1
          omega
        have := epoch_order hgt hz1
        omega
    let W := Z_w.image pickW
    have hW_card : Z_w.card = W.card := (Finset.card_image_of_injOn hpickW_inj).symm
    have hW_le : W.card ≤ whiteCount n t_s L₀ ξ cs := by
      refine whiteCount_idx_ge cs W fun i hi => ?_
      rcases Finset.mem_image.mp hi with ⟨z, hz, rfl⟩
      have hsp := Classical.choose_spec (Finset.mem_filter.mp hz).2
      have hz_ec : z < ec := by have := (Finset.mem_range.mp (Finset.mem_filter.mp hz).1); omega
      have heb := epochEndStep_bounds hz_ec
      simp only [pickW, hz, ↓reduceDIte]
      exact ⟨by omega, hsp.2.2⟩
    let pickT : ℕ → ℕ := fun z => epochEndStep n t_s L₀ ξ cs z - 1
    have hpickT_inj : ∀ z₁ ∈ Z_t, ∀ z₂ ∈ Z_t, pickT z₁ = pickT z₂ → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hz₁' : z₁ < ec - 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hz₁).1
      have hz₂' : z₂ < ec - 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hz₂).1
      have hb1 := epochEndStep_bounds (by omega : z₁ < ec)
      have hb2 := epochEndStep_bounds (by omega : z₂ < ec)
      rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
      · have hord := epoch_order hlt (by omega : z₂ < ec)
        dsimp [pickT] at heq; omega
      · rfl
      · have hord := epoch_order hgt (by omega : z₁ < ec)
        dsimp [pickT] at heq; omega
    let T := Z_t.image pickT
    have hT_card : Z_t.card = T.card := (Finset.card_image_of_injOn hpickT_inj).symm
    have hT_le : T.card ≤ triangleExitCount n t_s L₀ ξ cs := by
      refine triangleExitCount_idx_ge cs T fun i hi => ?_
      rcases Finset.mem_image.mp hi with ⟨z, hz, rfl⟩
      have hz_sdiff := Finset.mem_sdiff.mp hz
      have hz' : z < ec - 1 := Finset.mem_range.mp hz_sdiff.1
      have hnz : z ∉ Z_w := hz_sdiff.2
      rcases h_choice z hz' with hex | htri
      · exact absurd (Finset.mem_filter.mpr ⟨hz_sdiff.1, hex⟩) hnz
      · exact htri
    omega

private theorem epochStartStep_eq_of_isStart {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    {z j : ℕ} (hj : j < cs.length) (hstart : isEpochStartAt n t_s L₀ ξ z (cs.take j) = true) :
    z < epochCount n t_s L₀ ξ cs ∧ epochStartStep n t_s L₀ ξ cs z = j := by
  have htake : cs.take (j + 1) = cs.take j ++ [cs[j]] := List.take_succ_eq_append_getElem hj
  have hst : isEpochStartAt n t_s L₀ ξ z (cs.take j) = true := hstart
  unfold isEpochStartAt at hst
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
  have hinc : (runEpochTrk n t_s L₀ ξ (cs.take (j + 1))).epCount = z + 1 := by
    rw [htake, runEpochTrk_append, List.foldl_cons, List.foldl_nil]
    dsimp [stepEpochTrk]
    have hent : (trkClear (runEpochTrk n t_s L₀ ξ (cs.take j)) &&
        decide (isBlack n (n - (t_s + 2 * (runEpochTrk n t_s L₀ ξ (cs.take j)).steps))
          (runEpochTrk n t_s L₀ ξ (cs.take j)).curL ξ)) = true := by simp [hst.1.1, hst.1.2]
    rw [if_pos hent, hst.2]
  have hmono := runEpochTrk_epCount_mono (n := n) (t_s := t_s) (L₀ := L₀) (ξ := ξ) (cs := cs) (show j + 1 ≤ cs.length by omega)
  have hz_ec : z < epochCount n t_s L₀ ξ cs := by
    change z < (runEpochTrk n t_s L₀ ξ cs).epCount
    rw [← List.take_length (l := cs)]
    omega
  refine ⟨hz_ec, ?_⟩
  have hsp := epochStartStep_spec hz_ec
  set s := epochStartStep n t_s L₀ ξ cs z
  rcases lt_trichotomy s j with hlt | rfl | hgt
  · have htake_j : cs.take j = cs.take s ++ (cs.take j).drop s := by
      have h := (List.take_append_drop s (cs.take j)).symm
      rwa [List.take_take, Nat.min_eq_left hlt.le] at h
    have hne : (cs.take j).drop s ≠ [] := by
      intro hemp; have hl := congrArg List.length hemp
      simp [List.length_drop, List.length_take] at hl; omega
    have hf := isEpochStartAt_unique n t_s L₀ ξ z (cs.take s) ((cs.take j).drop s) hsp.2 hne
    rw [← htake_j, hstart] at hf; cases hf
  · rfl
  · have htake_s : cs.take s = cs.take j ++ (cs.take s).drop j := by
      have h := (List.take_append_drop j (cs.take s)).symm
      rwa [List.take_take, Nat.min_eq_left hgt.le] at h
    have hne : (cs.take s).drop j ≠ [] := by
      intro hemp; have hl := congrArg List.length hemp
      simp [List.length_drop, List.length_take] at hl; omega
    have hf := isEpochStartAt_unique n t_s L₀ ξ z (cs.take j) ((cs.take s).drop j) hstart hne
    rw [← htake_s, hsp.2] at hf; cases hf

private theorem runEpochTrk_not_clear_spec {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (k : ℕ) (hk : k ≤ cs.length) (hnclr : trkClear (runEpochTrk n t_s L₀ ξ (cs.take k)) = false) :
    0 < (runEpochTrk n t_s L₀ ξ (cs.take k)).epCount ∧
      let z := (runEpochTrk n t_s L₀ ξ (cs.take k)).epCount - 1
      z < epochCount n t_s L₀ ξ cs ∧
        (runEpochTrk n t_s L₀ ξ (cs.take k)).curWall = some (epochWall n t_s L₀ ξ cs z) ∧
        epochStartStep n t_s L₀ ξ cs z < k ∧
        k ≤ epochEndStep n t_s L₀ ξ cs z := by
  induction k with
  | zero => simp [runEpochTrk, initEpochTrk, trkClear] at hnclr
  | succ k ih =>
    have hk_lt : k < cs.length := by omega
    have htake : cs.take (k + 1) = cs.take k ++ [cs[k]] := List.take_succ_eq_append_getElem hk_lt
    set st := runEpochTrk n t_s L₀ ξ (cs.take k)
    rw [htake, runEpochTrk_append, List.foldl_cons, List.foldl_nil] at hnclr
    change trkClear (stepEpochTrk n t_s ξ st cs[k]) = false at hnclr
    have hst_steps : st.steps = k := (runEpochTrk_steps n t_s L₀ ξ (cs.take k)).trans (List.length_take_of_le (by omega))
    have hst_curL : st.curL = L₀ + 2 + (cs.take k).sum := runEpochTrk_curL n t_s L₀ ξ (cs.take k)
    by_cases hclr : trkClear st = true
    · by_cases hblk : isBlack n (n - (t_s + 2 * st.steps)) st.curL ξ
      · have hent : (trkClear st && decide (isBlack n (n - (t_s + 2 * st.steps)) st.curL ξ)) = true := by
          simp [hclr, hblk]
        have his : isEpochStartAt n t_s L₀ ξ st.epCount (cs.take k) = true := by
          unfold isEpochStartAt; simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hclr, hblk⟩, rfl⟩
        rcases epochStartStep_eq_of_isStart hk_lt his with ⟨hz_ec, hsz_eq⟩
        have hstep_ep : (stepEpochTrk n t_s ξ st cs[k]).epCount = st.epCount + 1 := by
          dsimp [stepEpochTrk]; simp [hent]
        have hstep_wall : (stepEpochTrk n t_s ξ st cs[k]).curWall =
            some (pointWall n (n - (t_s + 2 * st.steps)) st.curL ξ) := by
          dsimp [stepEpochTrk]; simp only [hclr, hblk, decide_true, Bool.and_self, ↓reduceIte]
        have hw_eq : pointWall n (n - (t_s + 2 * st.steps)) st.curL ξ =
            epochWall n t_s L₀ ξ cs st.epCount := by
          dsimp [epochWall]; rw [hsz_eq, hst_steps, hst_curL]
        have hle_w : (stepEpochTrk n t_s ξ st cs[k]).curL ≤ epochWall n t_s L₀ ξ cs st.epCount := by
          dsimp [trkClear] at hnclr
          rw [hstep_wall, hw_eq] at hnclr
          simp only [decide_eq_false_iff_not, not_lt] at hnclr
          exact hnclr
        have hcurL_next : (stepEpochTrk n t_s ξ st cs[k]).curL = L₀ + 2 + (cs.take (k + 1)).sum := by
          rw [htake, List.sum_append, List.sum_singleton]
          dsimp [stepEpochTrk]; omega
        have heb := epochEndStep_bounds hz_ec
        have hk1_le_e : k + 1 ≤ epochEndStep n t_s L₀ ξ cs st.epCount := by
          by_contra hnot
          have he_eq_k : epochEndStep n t_s L₀ ξ cs st.epCount = k := by omega
          have hw_lt := heb.2.2.2 (by rw [he_eq_k]; exact hk_lt)
          rw [he_eq_k] at hw_lt
          have hmono_sum : (cs.take k).sum ≤ (cs.take (k + 1)).sum := by
            rw [htake, List.sum_append, List.sum_singleton]; omega
          omega
        rw [htake, runEpochTrk_append, List.foldl_cons, List.foldl_nil]
        change 0 < (stepEpochTrk n t_s ξ st cs[k]).epCount ∧ _
        rw [hstep_ep, Nat.add_sub_cancel]
        exact ⟨Nat.zero_lt_succ _, hz_ec, hstep_wall.trans (congrArg some hw_eq),
          by omega, hk1_le_e⟩
      · have hstep_wall : (stepEpochTrk n t_s ξ st cs[k]).curWall = none := by
          dsimp [stepEpochTrk]; simp [hclr, hblk]
        have : trkClear (stepEpochTrk n t_s ξ st cs[k]) = true := by
          dsimp [trkClear]; rw [hstep_wall]
        rw [this] at hnclr; cases hnclr
    · have hclr_f : trkClear st = false := Bool.eq_false_iff.mpr hclr
      rcases ih (by omega) hclr_f with ⟨hep0, hz_ec, hw_st, hs_lt, hk_le⟩
      have hstep_eq : (stepEpochTrk n t_s ξ st cs[k]).epCount = st.epCount ∧
          (stepEpochTrk n t_s ξ st cs[k]).curWall = st.curWall := by
        dsimp [stepEpochTrk]; simp [hclr_f]
      have heb := epochEndStep_bounds hz_ec
      have hcurL_next : (stepEpochTrk n t_s ξ st cs[k]).curL = L₀ + 2 + (cs.take (k + 1)).sum := by
        rw [htake, List.sum_append, List.sum_singleton]
        dsimp [stepEpochTrk]; omega
      have hle_w : L₀ + 2 + (cs.take (k + 1)).sum ≤ epochWall n t_s L₀ ξ cs (st.epCount - 1) := by
        dsimp [trkClear] at hnclr
        rw [hstep_eq.2, hw_st, hcurL_next] at hnclr
        simp only [decide_eq_false_iff_not, not_lt] at hnclr
        exact hnclr
      have hk1_le_e : k + 1 ≤ epochEndStep n t_s L₀ ξ cs (st.epCount - 1) := by
        by_contra hnot
        have he_eq_k : epochEndStep n t_s L₀ ξ cs (st.epCount - 1) = k := by omega
        have hw_lt := heb.2.2.2 (by rw [he_eq_k]; exact hk_lt)
        rw [he_eq_k] at hw_lt
        have hmono_sum : (cs.take k).sum ≤ (cs.take (k + 1)).sum := by
          rw [htake, List.sum_append, List.sum_singleton]; omega
        omega
      rw [htake, runEpochTrk_append, List.foldl_cons, List.foldl_nil]
      change 0 < (stepEpochTrk n t_s ξ st cs[k]).epCount ∧ _
      rw [hstep_eq.1, hstep_eq.2]
      exact ⟨hep0, hz_ec, hw_st, by omega, hk1_le_e⟩

private theorem epoch_interval_covering {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (htm : t_s + 2 * cs.length + 15 ≤ n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ cs.length) :
    b - a ≤ whiteCount n t_s L₀ ξ cs +
      ∑ z ∈ (Finset.range (epochCount n t_s L₀ ξ cs)).filter
          (fun z => a < epochEndStep n t_s L₀ ξ cs z ∧ epochStartStep n t_s L₀ ξ cs z < b),
        (epochEndStep n t_s L₀ ξ cs z - epochStartStep n t_s L₀ ξ cs z) := by
  let I := Finset.Ico a b
  let Iw := I.filter fun i => isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
  let Ie := I \ Iw
  let Z := (Finset.range (epochCount n t_s L₀ ξ cs)).filter
    fun z => a < epochEndStep n t_s L₀ ξ cs z ∧ epochStartStep n t_s L₀ ξ cs z < b
  have hI_card : b - a = Iw.card + Ie.card := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
      (fun i => isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ) I)
    dsimp only [Ie, Iw]
    rw [Nat.card_Ico] at hc
    omega
  have hIw_le : Iw.card ≤ whiteCount n t_s L₀ ξ cs := by
    refine whiteCount_idx_ge cs Iw fun i hi => ?_
    rcases Finset.mem_filter.mp hi with ⟨hiI, hiw⟩
    have hib := Finset.mem_Ico.mp hiI
    exact ⟨by omega, hiw⟩
  have hie_sub : Ie ⊆ Z.biUnion (fun z => Finset.Ico (epochStartStep n t_s L₀ ξ cs z) (epochEndStep n t_s L₀ ξ cs z)) := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiI, hinw⟩
    have hib := Finset.mem_Ico.mp hiI
    have hi_len : i < cs.length := by omega
    have hinw' : ¬ isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ :=
      fun hw => hinw (Finset.mem_filter.mpr ⟨hiI, hw⟩)
    have hblk : isBlack n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ :=
      (isBlack_or_isWhite (by omega) (Nat.sub_le _ _) ξ).resolve_right hinw'
    set st := runEpochTrk n t_s L₀ ξ (cs.take i)
    have hsteps : st.steps = i := (runEpochTrk_steps n t_s L₀ ξ (cs.take i)).trans (List.length_take_of_le (by omega))
    have hcurL : st.curL = L₀ + 2 + (cs.take i).sum := runEpochTrk_curL n t_s L₀ ξ (cs.take i)
    by_cases hclr : trkClear st = true
    · have his : isEpochStartAt n t_s L₀ ξ st.epCount (cs.take i) = true := by
        unfold isEpochStartAt
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hclr, by rw [hsteps, hcurL]; exact hblk⟩, rfl⟩
      rcases epochStartStep_eq_of_isStart hi_len his with ⟨hz_ec, hsz_eq⟩
      have heb := epochEndStep_bounds hz_ec
      refine Finset.mem_biUnion.mpr ⟨st.epCount, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hz_ec, by omega, by omega⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    · have hclr_f : trkClear st = false := Bool.eq_false_iff.mpr hclr
      rcases runEpochTrk_not_clear_spec i (by omega) hclr_f with ⟨_, hz_ec, hwall, hs_lt, hi_le⟩
      set z := st.epCount - 1
      by_cases hi_eq_e : i = epochEndStep n t_s L₀ ξ cs z
      · have heb := epochEndStep_bounds hz_ec
        have hw_lt := heb.2.2.2 (by omega : epochEndStep n t_s L₀ ξ cs z < cs.length)
        rw [← hi_eq_e] at hw_lt
        exfalso
        dsimp [trkClear] at hclr_f
        rw [hwall, hcurL] at hclr_f
        simp [hw_lt] at hclr_f
      · refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hz_ec, by omega, by omega⟩, Finset.mem_Ico.mpr ⟨hs_lt.le, by omega⟩⟩
  have hIe_le : Ie.card ≤ ∑ z ∈ Z, (epochEndStep n t_s L₀ ξ cs z - epochStartStep n t_s L₀ ξ cs z) := by
    calc Ie.card ≤ (Z.biUnion fun z => Finset.Ico (epochStartStep n t_s L₀ ξ cs z)
            (epochEndStep n t_s L₀ ξ cs z)).card := Finset.card_le_card hie_sub
      _ ≤ ∑ z ∈ Z, (Finset.Ico (epochStartStep n t_s L₀ ξ cs z) (epochEndStep n t_s L₀ ξ cs z)).card :=
          Finset.card_biUnion_le
      _ = ∑ z ∈ Z, (epochEndStep n t_s L₀ ξ cs z - epochStartStep n t_s L₀ ξ cs z) := by
          refine Finset.sum_congr rfl fun z _ => Nat.card_Ico ..
  dsimp only [Z] at hIe_le
  omega

private theorem sum_take_sub_eq_sum_ico (cs : List ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ cs.length) :
    (cs.take a).sum ≤ (cs.take b).sum ∧
      (cs.take b).sum - (cs.take a).sum = ∑ i ∈ Finset.Ico a b, cs[i]! := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    have hlt : a + d < cs.length := by omega
    have htake : cs.take (a + d + 1) = cs.take (a + d) ++ [cs[a + d]] :=
      List.take_succ_eq_append_getElem hlt
    have hs1 : (cs.take (a + d)).sum ≤ (cs.take (a + d + 1)).sum := by
      rw [htake, List.sum_append, List.sum_singleton]; omega
    rw [show a + (d + 1) = a + d + 1 by omega]
    refine ⟨le_trans ih'.1 hs1, ?_⟩
    rw [htake, List.sum_append, List.sum_singleton, Finset.sum_Ico_succ_top (by omega)]
    rw [getElem!_pos cs (a + d) hlt]
    omega

private theorem finset_sum_biUnion_le_nat {α β : Type*} [DecidableEq α] (S : Finset β)
    (F : β → Finset α) (g : α → ℕ) :
    ∑ x ∈ S.biUnion F, g x ≤ ∑ b ∈ S, ∑ x ∈ F b, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    have hunion : ∑ x ∈ F b ∪ s.biUnion F, g x ≤ ∑ x ∈ F b, g x + ∑ x ∈ s.biUnion F, g x := by
      have hss := Finset.sum_sdiff (Finset.subset_union_left (s₁ := F b) (s₂ := s.biUnion F)) (f := g)
      have hsub1 : (F b ∪ s.biUnion F) \ F b ⊆ s.biUnion F := by
        intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hu, hnf⟩
        rcases Finset.mem_union.mp hu with hfb | hs; exact absurd hfb hnf; exact hs
      have hsle : ∑ x ∈ (F b ∪ s.biUnion F) \ F b, g x ≤ ∑ x ∈ s.biUnion F, g x :=
        Finset.sum_le_sum_of_subset hsub1
      omega
    omega

private theorem epoch_gap_step_sum_bound {n t_s L₀ C_max : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (htm : t_s + 2 * cs.length + 15 ≤ n) (hsmall : HasSmallJumps C_max cs)
    {x y : ℕ} (hxy : x < y) (hy : y < epochCount n t_s L₀ ξ cs) :
    epochWall n t_s L₀ ξ cs x < L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs y)).sum ∧
      L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs y)).sum - epochWall n t_s L₀ ξ cs x ≤
        (1 + whiteCount n t_s L₀ ξ cs + (y - x)) * C_max +
          ∑ z ∈ Finset.Ioo x y, epochWidth n t_s L₀ ξ cs z := by
  have hx := lt_trans hxy hy
  have hord_xy := epoch_order hxy hy
  have hebx := epochEndStep_bounds hx
  have heby := epochEndStep_bounds hy
  have hsy_lt := (epochStartStep_spec hy).1
  set ex := epochEndStep n t_s L₀ ξ cs x
  set sy := epochStartStep n t_s L₀ ξ cs y
  set wx := epochWall n t_s L₀ ξ cs x
  have hex_lt_len : ex < cs.length := by omega
  have hwx_lt_ex : wx < L₀ + 2 + (cs.take ex).sum := hebx.2.2.2 hex_lt_len
  have hico_xy := sum_take_sub_eq_sum_ico cs hord_xy (by omega)
  have hex_le_sy : (cs.take ex).sum ≤ (cs.take sy).sum := hico_xy.1
  have hwx_lt_sy : wx < L₀ + 2 + (cs.take sy).sum := by omega
  have he1_take : cs.take ex = cs.take (ex - 1) ++ [cs[ex - 1]] := by
    have := List.take_succ_eq_append_getElem (i := ex - 1) (l := cs) (by omega)
    simpa [show ex - 1 + 1 = ex by omega] using this
  have hcs_ex_le : cs[ex - 1] ≤ C_max := hsmall _ (List.getElem_mem _)
  have hex1_le_wx : L₀ + 2 + (cs.take (ex - 1)).sum ≤ wx := by
    by_cases hcase : ex - 1 = epochStartStep n t_s L₀ ξ cs x
    · rw [hcase]; change L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs x)).sum ≤
        (L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs x)).sum) + epochWidth n t_s L₀ ξ cs x; omega
    · exact hebx.2.2.1 (ex - 1) (by omega) (by omega)
  have h_exit_x : L₀ + 2 + (cs.take ex).sum - wx ≤ C_max := by
    rw [he1_take, List.sum_append, List.sum_singleton] at hwx_lt_ex ⊢; omega
  let I := Finset.Ico ex sy
  let Iw := I.filter fun i => isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ
  let Ie := I \ Iw
  let Z := Finset.Ioo x y
  have hie_sub : Ie ⊆ Z.biUnion (fun z => Finset.Ico (epochStartStep n t_s L₀ ξ cs z) (epochEndStep n t_s L₀ ξ cs z)) := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiI, hinw⟩
    have hib := Finset.mem_Ico.mp hiI
    have hi_len : i < cs.length := by omega
    have hinw' : ¬ isWhite n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ :=
      fun hw => hinw (Finset.mem_filter.mpr ⟨hiI, hw⟩)
    have hblk : isBlack n (n - (t_s + 2 * i)) (L₀ + 2 + (cs.take i).sum) ξ :=
      (isBlack_or_isWhite (by omega) (Nat.sub_le _ _) ξ).resolve_right hinw'
    set st := runEpochTrk n t_s L₀ ξ (cs.take i)
    have hsteps : st.steps = i := (runEpochTrk_steps n t_s L₀ ξ (cs.take i)).trans (List.length_take_of_le (by omega))
    have hcurL : st.curL = L₀ + 2 + (cs.take i).sum := runEpochTrk_curL n t_s L₀ ξ (cs.take i)
    by_cases hclr : trkClear st = true
    · have his : isEpochStartAt n t_s L₀ ξ st.epCount (cs.take i) = true := by
        unfold isEpochStartAt; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hclr, by rw [hsteps, hcurL]; exact hblk⟩, rfl⟩
      rcases epochStartStep_eq_of_isStart hi_len his with ⟨hz_ec, hsz_eq⟩
      have heb := epochEndStep_bounds hz_ec
      have hx_lt_z : x < st.epCount := by
        by_contra hzx
        have hzx_le : st.epCount ≤ x := Nat.not_lt.mp hzx
        rcases eq_or_lt_of_le hzx_le with rfl | hltz
        · have := hebx.1; omega
        · have := epoch_order hltz hx; have := hebx.1; omega
      have hz_lt_y : st.epCount < y := by
        by_contra hyz
        have hyz_le : y ≤ st.epCount := Nat.not_lt.mp hyz
        rcases eq_or_lt_of_le hyz_le with rfl | hltz
        · omega
        · have := epoch_order hltz hz_ec; have := heby.1; omega
      exact Finset.mem_biUnion.mpr ⟨st.epCount, Finset.mem_Ioo.mpr ⟨hx_lt_z, hz_lt_y⟩,
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    · have hclr_f : trkClear st = false := Bool.eq_false_iff.mpr hclr
      rcases runEpochTrk_not_clear_spec i (by omega) hclr_f with ⟨_, hz_ec, hwall, hs_lt, hi_le⟩
      set z := st.epCount - 1
      have hne_e : i ≠ epochEndStep n t_s L₀ ξ cs z := by
        intro h_eq
        have heb := epochEndStep_bounds hz_ec
        have hw_lt := heb.2.2.2 (by omega)
        rw [← h_eq] at hw_lt
        dsimp [trkClear] at hclr_f; rw [hwall, hcurL] at hclr_f
        simp [hw_lt] at hclr_f
      have hx_lt_z : x < z := by
        by_contra hzx
        have hzx_le : z ≤ x := Nat.not_lt.mp hzx
        rcases eq_or_lt_of_le hzx_le with rfl | hltz
        · omega
        · have := epoch_order hltz hx; omega
      have hz_lt_y : z < y := by
        by_contra hyz
        have hyz_le : y ≤ z := Nat.not_lt.mp hyz
        rcases eq_or_lt_of_le hyz_le with rfl | hltz
        · omega
        · have := epoch_order hltz hz_ec; have := heby.1; omega
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_Ioo.mpr ⟨hx_lt_z, hz_lt_y⟩,
        Finset.mem_Ico.mpr ⟨hs_lt.le, by omega⟩⟩
  have hIw_sum : ∑ i ∈ Iw, cs[i]! ≤ whiteCount n t_s L₀ ξ cs * C_max := by
    have hIw_le : Iw.card ≤ whiteCount n t_s L₀ ξ cs :=
      whiteCount_idx_ge cs Iw fun i hi => by
        have hm := Finset.mem_filter.mp hi
        have hib := Finset.mem_Ico.mp hm.1
        exact ⟨by omega, hm.2⟩
    have hle_c : ∑ i ∈ Iw, cs[i]! ≤ ∑ _i ∈ Iw, C_max := Finset.sum_le_sum fun i hi => by
      have hib := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      rw [getElem!_pos cs i (by omega)]
      exact hsmall _ (List.getElem_mem _)
    rw [Finset.sum_const, smul_eq_mul] at hle_c
    exact le_trans hle_c (Nat.mul_le_mul_right C_max hIw_le)
  have hz_sum : ∀ z ∈ Z,
      ∑ i ∈ Finset.Ico (epochStartStep n t_s L₀ ξ cs z) (epochEndStep n t_s L₀ ξ cs z), cs[i]! ≤
        epochWidth n t_s L₀ ξ cs z + C_max := by
    intro z hz
    have hz_oo := Finset.mem_Ioo.mp hz
    have hz_ec : z < epochCount n t_s L₀ ξ cs := lt_trans hz_oo.2 hy
    have heb := epochEndStep_bounds hz_ec
    have he_lt_len : epochEndStep n t_s L₀ ξ cs z < cs.length := by
      have := epoch_order hz_oo.2 hy; omega
    rw [← (sum_take_sub_eq_sum_ico cs heb.1.le heb.2.1).2]
    set sz := epochStartStep n t_s L₀ ξ cs z
    set ez := epochEndStep n t_s L₀ ξ cs z
    have he1_take : cs.take ez = cs.take (ez - 1) ++ [cs[ez - 1]] := by
      have := List.take_succ_eq_append_getElem (i := ez - 1) (l := cs) (by omega)
      simpa [show ez - 1 + 1 = ez by omega] using this
    have hcs_ez_le : cs[ez - 1] ≤ C_max := hsmall _ (List.getElem_mem _)
    have hez1_le_w : (cs.take (ez - 1)).sum ≤ (cs.take sz).sum + epochWidth n t_s L₀ ξ cs z := by
      by_cases hcase : ez - 1 = sz
      · rw [hcase]; omega
      · have := heb.2.2.1 (ez - 1) (by omega) (by omega)
        have hweq : epochWall n t_s L₀ ξ cs z = L₀ + 2 + (cs.take sz).sum + epochWidth n t_s L₀ ξ cs z := rfl
        omega
    rw [he1_take, List.sum_append, List.sum_singleton]
    omega
  have hIe_sum : ∑ i ∈ Ie, cs[i]! ≤
      ∑ z ∈ Z, (epochWidth n t_s L₀ ξ cs z + C_max) := by
    calc ∑ i ∈ Ie, cs[i]! ≤
          ∑ i ∈ Z.biUnion (fun z => Finset.Ico (epochStartStep n t_s L₀ ξ cs z)
            (epochEndStep n t_s L₀ ξ cs z)), cs[i]! :=
          Finset.sum_le_sum_of_subset hie_sub
      _ ≤ ∑ z ∈ Z, ∑ i ∈ Finset.Ico (epochStartStep n t_s L₀ ξ cs z)
            (epochEndStep n t_s L₀ ξ cs z), cs[i]! :=
          finset_sum_biUnion_le_nat Z _ _
      _ ≤ ∑ z ∈ Z, (epochWidth n t_s L₀ ξ cs z + C_max) := Finset.sum_le_sum hz_sum
  have hI_split : ∑ i ∈ I, cs[i]! = ∑ i ∈ Iw, cs[i]! + ∑ i ∈ Ie, cs[i]! := by
    have hdisj : Disjoint Iw Ie := disjoint_sdiff_self_right
    have hunion : Iw ∪ Ie = I := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    rw [← hunion, Finset.sum_union hdisj]
  have hZ_sum_eq : ∑ z ∈ Z, (epochWidth n t_s L₀ ξ cs z + C_max) =
      (∑ z ∈ Z, epochWidth n t_s L₀ ξ cs z) + Z.card * C_max := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hZ_card : Z.card ≤ y - x := by
    dsimp [Z]; rw [Nat.card_Ioo]; omega
  have hI_eq := hico_xy.2
  have hle_total : (cs.take sy).sum - (cs.take ex).sum ≤
      (whiteCount n t_s L₀ ξ cs + (y - x)) * C_max + ∑ z ∈ Z, epochWidth n t_s L₀ ξ cs z := by
    have hc1 : Z.card * C_max ≤ (y - x) * C_max := Nat.mul_le_mul_right C_max hZ_card
    nlinarith [hI_eq, hI_split, hIw_sum, hIe_sum, hZ_sum_eq, hc1]
  refine ⟨hwx_lt_sy, ?_⟩
  have hadd_sum : L₀ + 2 + (cs.take sy).sum - wx =
      (L₀ + 2 + (cs.take ex).sum - wx) + ((cs.take sy).sum - (cs.take ex).sum) := by
    omega
  rw [hadd_sum]
  calc (L₀ + 2 + (cs.take ex).sum - wx) + ((cs.take sy).sum - (cs.take ex).sum)
      ≤ C_max + ((whiteCount n t_s L₀ ξ cs + (y - x)) * C_max + ∑ z ∈ Z, epochWidth n t_s L₀ ξ cs z) :=
        Nat.add_le_add h_exit_x hle_total
    _ = (1 + whiteCount n t_s L₀ ξ cs + (y - x)) * C_max + ∑ z ∈ Z, epochWidth n t_s L₀ ξ cs z := by ring

private def epochGap (n t_s L₀ C_max : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (x y : ℕ) : ℕ :=
  (L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs y)).sum - epochWall n t_s L₀ ξ cs x) / C_max + 1

private theorem epochGap_spec {n t_s L₀ C_max : ℕ} {ξ : ZMod (3 ^ n)} {cs : List ℕ}
    (hC1 : 1 ≤ C_max) (htm : t_s + 2 * cs.length + 15 ≤ n) (hsmall : HasSmallJumps C_max cs)
    {x y : ℕ} (hxy : x < y) (hy : y < epochCount n t_s L₀ ξ cs) :
    L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs y)).sum - epochWall n t_s L₀ ξ cs x ≤
        C_max * epochGap n t_s L₀ C_max ξ cs x y ∧
      epochGap n t_s L₀ C_max ξ cs x y ≤
        2 + whiteCount n t_s L₀ ξ cs + epochCount n t_s L₀ ξ cs +
          ∑ z ∈ Finset.Ioo x y, epochWidth n t_s L₀ ξ cs z := by
  have hgb := epoch_gap_step_sum_bound htm hsmall hxy hy
  set gap := L₀ + 2 + (cs.take (epochStartStep n t_s L₀ ξ cs y)).sum - epochWall n t_s L₀ ξ cs x
  have hlt_div : gap < (gap / C_max + 1) * C_max := by
    have h := Nat.lt_div_mul_add (a := gap) (by omega : 0 < C_max)
    ring_nf at h ⊢; omega
  have hle_div : (gap / C_max) * C_max ≤ gap := by
    have := Nat.div_mul_le_self gap C_max; omega
  have h_quot : gap / C_max ≤ 1 + whiteCount n t_s L₀ ξ cs + (y - x) +
      ∑ z ∈ Finset.Ioo x y, epochWidth n t_s L₀ ξ cs z := by
    set S := 1 + whiteCount n t_s L₀ ξ cs + (y - x)
    set W := ∑ z ∈ Finset.Ioo x y, epochWidth n t_s L₀ ξ cs z
    have hW_le : W ≤ W * C_max := Nat.le_mul_of_pos_right W hC1
    have h_mul : (gap / C_max) * C_max ≤ (S + W) * C_max := by
      calc (gap / C_max) * C_max ≤ gap := hle_div
        _ ≤ S * C_max + W := hgb.2
        _ ≤ S * C_max + W * C_max := by omega
        _ = (S + W) * C_max := by ring
    exact (Nat.mul_le_mul_right_iff hC1).mp h_mul
  refine ⟨by dsimp [epochGap]; rw [mul_comm C_max]; exact hlt_div.le, ?_⟩
  dsimp [epochGap, gap] at h_quot ⊢
  have hy_le : y - x ≤ epochCount n t_s L₀ ξ cs := by omega
  omega

def fTree : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fTree (n + 1) + fTree (n / 2)

theorem sixteen_mul_fTree_ge_sq : ∀ u : ℕ, u ^ 2 ≤ 16 * fTree u := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => simp [fTree]
    | m + 14 =>
      let n : ℕ := m + 12
      have h1 := ih (n + 1) (by omega)
      have h2 := ih (n / 2) (by omega)
      have hdiv : 2 * n + 3 ≤ (n / 2) ^ 2 := by
        have hq : n ≤ 2 * (n / 2) + 1 := by omega
        have hn12 : 12 ≤ n := by dsimp [n]; omega
        nlinarith
      change (n + 2) ^ 2 ≤ 16 * fTree (n + 2)
      simp only [fTree]
      have hmax : (n / 2) ^ 2 ≤ 16 * max 1 (fTree (n / 2)) :=
        le_trans h2 (Nat.mul_le_mul_left 16 (le_max_right 1 _))
      nlinarith

def treeThresh (B u : ℕ) : ℕ :=
  B ^ (u + 1)

def AbstractLogGoodPair (B C_max S_log : ℕ) (d : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (x y : ℕ) : Prop :=
  x < y ∧ B ^ 2 ≤ d x ∧ 4 * C_max * S_log * G x y ≤ Nat.sqrt (d x) ∧
    4 * C_max * S_log * G x y ≤ d y

theorem abstract_binary_tree_dichotomy (K_gap C_max S_log : ℕ)
    (hK : 1 ≤ K_gap) (hC : 1 ≤ C_max) (hS : 1 ≤ S_log)
    (d : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (q_ep : ℕ) (hq : q_ep ≤ K_gap)
    (hG_bd : ∀ a b, a < b → b ≤ q_ep → G a b ≤ K_gap + ∑ j ∈ Finset.Ioo a b, d j) :
    ∀ u l r : ℕ, l < r → r ≤ q_ep →
      (∀ x y, l ≤ x → x < y → y ≤ r → ¬ AbstractLogGoodPair (8 * K_gap * C_max * S_log) C_max S_log d G x y) →
      (treeThresh (8 * K_gap * C_max * S_log) u) ^ 2 ≤ d l →
      treeThresh (8 * K_gap * C_max * S_log) u ≤ d r →
      fTree u ≤ r - l := by
  set B : ℕ := 8 * K_gap * C_max * S_log
  have hB8 : 8 ≤ B := by
    have hKCS : 1 ≤ K_gap * C_max * S_log := Nat.mul_pos (Nat.mul_pos hK hC) hS
    change 8 ≤ 8 * K_gap * C_max * S_log
    nlinarith
  have hB1 : 1 ≤ B := by omega
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro l r hlt hrq hno hdl hdr
    rcases u with _ | _ | n
    · simp [fTree]
    · simp [fTree]; omega
    · have hc_ex : ∃ c ∈ Finset.Ioo l r, treeThresh B (n + 1) ≤ d c := by
        by_contra hnone
        push Not at hnone
        have hsum_le : ∑ j ∈ Finset.Ioo l r, d j ≤ (Finset.Ioo l r).card * treeThresh B (n + 1) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun j hj => Nat.le_of_lt (hnone j hj)
        have hcard : (Finset.Ioo l r).card ≤ K_gap := by rw [Nat.card_Ioo]; omega
        have hT1 : 1 ≤ treeThresh B (n + 1) := Nat.one_le_pow _ _ hB1
        have hGlr : G l r ≤ 2 * K_gap * treeThresh B (n + 1) := by
          have h1 := hG_bd l r hlt hrq
          have h2 : (Finset.Ioo l r).card * treeThresh B (n + 1) ≤ K_gap * treeThresh B (n + 1) :=
            Nat.mul_le_mul_right _ hcard
          nlinarith
        have hmul_le : 4 * C_max * S_log * G l r ≤ treeThresh B (n + 2) := by
          have h3 : 4 * C_max * S_log * G l r ≤ 4 * C_max * S_log * (2 * K_gap * treeThresh B (n + 1)) :=
            Nat.mul_le_mul_left _ hGlr
          have hBeq : treeThresh B (n + 2) = B * treeThresh B (n + 1) := by simp [treeThresh, pow_succ']
          have hrw : 4 * C_max * S_log * (2 * K_gap * treeThresh B (n + 1)) =
              (8 * K_gap * C_max * S_log) * treeThresh B (n + 1) := by ring
          rw [hrw] at h3
          simpa [B, hBeq] using h3
        have hdl_sqrt : treeThresh B (n + 2) ≤ Nat.sqrt (d l) := by
          rw [Nat.le_sqrt]; simpa [sq] using hdl
        have hB2_le : B ^ 2 ≤ d l := by
          have hp : B ≤ treeThresh B (n + 2) := by
            simpa [treeThresh] using Nat.pow_le_pow_right hB1 (show 1 ≤ n + 3 by omega)
          exact le_trans (Nat.pow_le_pow_left hp 2) hdl
        exact hno l r le_rfl hlt le_rfl ⟨hlt, hB2_le, le_trans hmul_le hdl_sqrt, le_trans hmul_le hdr⟩
      rcases hc_ex with ⟨c, hc_mem, hdc⟩
      have hlc : l < c := (Finset.mem_Ioo.mp hc_mem).1
      have hcr : c < r := (Finset.mem_Ioo.mp hc_mem).2
      have hT_mono : treeThresh B (n + 1) ≤ treeThresh B (n + 2) := Nat.pow_le_pow_right hB1 (by omega)
      have hdl_sub : (treeThresh B (n + 1)) ^ 2 ≤ d l := le_trans (Nat.pow_le_pow_left hT_mono 2) hdl
      have hf1 : fTree (n + 1) ≤ c - l :=
        ih (n + 1) (by omega) l c hlc (by omega)
          (fun x y hx hxy hy => hno x y hx hxy (by omega)) hdl_sub hdc
      have hT_half : (treeThresh B (n / 2)) ^ 2 ≤ treeThresh B (n + 1) := by
        simp only [treeThresh, ← pow_mul]
        exact Nat.pow_le_pow_right hB1 (by omega)
      have hdc_sub : (treeThresh B (n / 2)) ^ 2 ≤ d c := le_trans hT_half hdc
      have hdr_sub : treeThresh B (n / 2) ≤ d r :=
        le_trans (Nat.pow_le_pow_right hB1 (by omega)) hdr
      have hf2 : fTree (n / 2) ≤ r - c :=
        ih (n / 2) (by omega) c r hcr hrq
          (fun x y hx hxy hy => hno x y (by omega) hxy hy) hdc_sub hdr_sub
      simp only [fTree]; omega

theorem abstract_good_pair_exists (K_gap C_max S_log : ℕ)
    (hK : 1 ≤ K_gap) (hC : 1 ≤ C_max) (hS : 1 ≤ S_log)
    (d : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (q_ep u : ℕ)
    (hl_lt_r : 0 < q_ep) (hq : q_ep ≤ K_gap)
    (hG_bd : ∀ a b, a < b → b ≤ q_ep → G a b ≤ K_gap + ∑ j ∈ Finset.Ioo a b, d j)
    (hu : 16 * K_gap < u ^ 2)
    (l r : ℕ) (hlr : l < r) (hrq : r ≤ q_ep)
    (hdl : (treeThresh (8 * K_gap * C_max * S_log) u) ^ 2 ≤ d l)
    (hdr : treeThresh (8 * K_gap * C_max * S_log) u ≤ d r) :
    ∃ x y, l ≤ x ∧ x < y ∧ y ≤ r ∧ AbstractLogGoodPair (8 * K_gap * C_max * S_log) C_max S_log d G x y := by
  by_contra hnone
  push Not at hnone
  have hf := abstract_binary_tree_dichotomy K_gap C_max S_log hK hC hS d G q_ep hq hG_bd u l r hlr hrq hnone hdl hdr
  have h16 := sixteen_mul_fTree_ge_sq u
  have hrl : r - l ≤ K_gap := by omega
  nlinarith

theorem stage_pigeonhole_good_pair {N t_s L₀ m_s k_s R_stage B_skip C_max S_log L₂ u_star : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    {cs : List ℕ} (hlen : cs.length = m_s) (h2 : ∀ c ∈ cs, 2 ≤ c)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200)
    (hk_big : 20000 ≤ k_s)
    (hL2 : 2 ≤ L₂) (hC1 : 1 ≤ C_max) (hS1 : 1 ≤ S_log)
    (h_white : whiteCount N t_s L₀ ξ cs < R_stage)
    (h_tri : triangleExitCount N t_s L₀ ξ cs < 2 + 2 * R_stage + B_skip)
    (h_small : HasSmallJumps C_max cs)
    (h_sub : SubintervalGood L₂ m_s cs)
    (K_ep B : ℕ)
    (hKep_eq : K_ep = 4 + 4 * R_stage + B_skip)
    (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hu_gt : 32 * K_ep < u_star ^ 2)
    (hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200)
    (hdev_thresh : (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100) :
    ∃ x y, x < y ∧ y < epochCount N t_s L₀ ξ cs ∧ epochCount N t_s L₀ ξ cs ≤ K_ep ∧
      AbstractLogGoodPair B C_max S_log (epochWidth N t_s L₀ ξ cs)
        (epochGap N t_s L₀ C_max ξ cs) x y := by
  have htm : t_s + 2 * cs.length + 15 ≤ N := by omega
  have hKep_ge : 4 ≤ K_ep := by omega
  have hec_le : epochCount N t_s L₀ ξ cs ≤ 1 + whiteCount N t_s L₀ ξ cs + triangleExitCount N t_s L₀ ξ cs :=
    epochCount_le_one_add_white_add_tri hξ cs htm
  have hec_le_K : epochCount N t_s L₀ ξ cs ≤ K_ep := by omega
  let W₀ : ℕ := treeThresh B u_star
  have hKm : K_ep * W₀ ^ 2 + K_ep ≤ m_s / 200 := by
    dsimp [W₀]; linarith [hm_thresh]
  let A_l : ℕ := m_s / 100
  have hAl_le : A_l ≤ cs.length := by omega
  have hcov_l := @epoch_interval_covering N t_s L₀ ξ cs htm 0 A_l (Nat.zero_le A_l) hAl_le
  let S_l := (Finset.range (epochCount N t_s L₀ ξ cs)).filter
    fun z => 0 < epochEndStep N t_s L₀ ξ cs z ∧ epochStartStep N t_s L₀ ξ cs z < A_l
  have hex_l : ∃ l ∈ S_l, W₀ ^ 2 ≤ epochWidth N t_s L₀ ξ cs l := by
    by_contra hnot
    push Not at hnot
    have hsum_le : ∑ z ∈ S_l, (epochEndStep N t_s L₀ ξ cs z - epochStartStep N t_s L₀ ξ cs z) ≤
        S_l.card * W₀ ^ 2 := by
      calc ∑ z ∈ S_l, (epochEndStep N t_s L₀ ξ cs z - epochStartStep N t_s L₀ ξ cs z)
          ≤ ∑ z ∈ S_l, (epochWidth N t_s L₀ ξ cs z + 1) := Finset.sum_le_sum fun z hz =>
            epoch_width_step_bound h2 (Finset.mem_range.mp (Finset.mem_filter.mp hz).1)
        _ ≤ ∑ _z ∈ S_l, W₀ ^ 2 := Finset.sum_le_sum fun z hz => by have := hnot z hz; omega
        _ = S_l.card * W₀ ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    have hSl_card : S_l.card ≤ K_ep := le_trans (Finset.card_le_card (Finset.filter_subset _ _))
      (by simpa using hec_le_K)
    have h2m : S_l.card * W₀ ^ 2 ≤ K_ep * W₀ ^ 2 := Nat.mul_le_mul_right _ hSl_card
    have hR_le : R_stage ≤ K_ep := by omega
    dsimp only [A_l, S_l] at hcov_l hsum_le h2m
    omega
  rcases hex_l with ⟨l, hl_mem, hdl⟩
  have hl_ec : l < epochCount N t_s L₀ ξ cs := Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1
  have hl_s_lt : epochStartStep N t_s L₀ ξ cs l < A_l := (Finset.mem_filter.mp hl_mem).2.2
  have hdev_r : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m_s),
      |(((cs.drop i).take (j - i)).sum : ℝ) - 4 * ((j - i : ℕ) : ℝ)| ≤ (k_s : ℝ) / 100 := by
    intro i j hij hj
    have hda := subinterval_dev_all h_small h_sub hij hj
    have hsq_le : (Nat.sqrt (j - i) : ℝ) ≤ (Nat.sqrt m_s : ℝ) :=
      by exact_mod_cast Nat.sqrt_le_sqrt (by omega : j - i ≤ m_s)
    have hL2_nn : (0 : ℝ) ≤ (L₂ : ℝ) := by positivity
    nlinarith
  set sl := epochStartStep N t_s L₀ ξ cs l
  have hst_l := (epochStartStep_spec hl_ec).2
  have hblk_l : isBlack N (N - (t_s + 2 * sl)) (L₀ + 2 + (cs.take sl).sum) ξ := by
    unfold isEpochStartAt at hst_l
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_l
    have hsteps : (runEpochTrk N t_s L₀ ξ (cs.take sl)).steps = sl :=
      (runEpochTrk_steps N t_s L₀ ξ (cs.take sl)).trans
        (List.length_take_of_le (epochStartStep_spec hl_ec).1.le)
    have hcurL : (runEpochTrk N t_s L₀ ξ (cs.take sl)).curL = L₀ + 2 + (cs.take sl).sum :=
      runEpochTrk_curL N t_s L₀ ξ (cs.take sl)
    have hb := hst_l.1.2
    rw [hsteps, hcurL] at hb
    exact hb
  set kl := N - (t_s + 2 * sl)
  set Ll := L₀ + 2 + (cs.take sl).sum
  have hkl_13 : 13 ≤ kl := by omega
  have hkl_le : kl ≤ N := by omega
  have h5dl := black_pointVal2_five_lt_eight_k hkl_13 hkl_le hξ hblk_l
  set j_r : ℕ := (99 * m_s) / 100
  have hjr_le : j_r ≤ cs.length := by omega
  have hwl_lt_jr : epochWall N t_s L₀ ξ cs l < L₀ + 2 + (cs.take j_r).sum := by
    have hdev_sl := hdev_r (Nat.zero_le sl) (by omega)
    have hdev_jr := hdev_r (Nat.zero_le j_r) (by omega)
    simp only [List.drop_zero, Nat.sub_zero] at hdev_sl hdev_jr
    have hsl_sum_r : ((cs.take sl).sum : ℝ) ≤ 4 * (sl : ℝ) + (k_s : ℝ) / 100 := by
      linarith [(abs_le.mp hdev_sl).2]
    have hjr_sum_r : 4 * (j_r : ℝ) - (k_s : ℝ) / 100 ≤ ((cs.take j_r).sum : ℝ) := by
      linarith [(abs_le.mp hdev_jr).1]
    have hsl_r : (sl : ℝ) ≤ (k_s : ℝ) / 200 := by
      have h1 : 200 * sl ≤ k_s := by omega
      exact_mod_cast (by linarith [show (200 : ℝ) * (sl : ℝ) ≤ (k_s : ℝ) from by exact_mod_cast h1])
    have hdl_r : (pointVal2 N kl Ll ξ : ℝ) ≤ (8 * (k_s : ℝ)) / 5 := by
      have h1 : 5 * pointVal2 N kl Ll ξ ≤ 8 * k_s := by omega
      have h1r : 5 * (pointVal2 N kl Ll ξ : ℝ) ≤ 8 * (k_s : ℝ) := by exact_mod_cast h1
      linarith
    have hjr_r : 4 * (j_r : ℝ) ≥ 1.94 * (k_s : ℝ) := by
      have h1 : 194 * k_s ≤ 400 * j_r := by omega
      have h1r : 194 * (k_s : ℝ) ≤ 400 * (j_r : ℝ) := by exact_mod_cast h1
      linarith
    have hlt_r : ((cs.take sl).sum : ℝ) + (pointVal2 N kl Ll ξ : ℝ) < ((cs.take j_r).sum : ℝ) := by
      have hk_pos : (0 : ℝ) < k_s := by exact_mod_cast (by omega : 0 < k_s)
      linarith
    have hlt_nat : (cs.take sl).sum + pointVal2 N kl Ll ξ < (cs.take j_r).sum := by exact_mod_cast hlt_r
    change Ll + pointVal2 N kl Ll ξ < L₀ + 2 + (cs.take j_r).sum
    omega
  have hsl_lt_jr : sl < j_r := by dsimp [j_r, A_l] at hl_s_lt ⊢; omega
  have hel_le_jr : epochEndStep N t_s L₀ ξ cs l ≤ j_r := by
    unfold epochEndStep; dsimp only
    set w := epochWall N t_s L₀ ξ cs l
    set E := (Finset.range (cs.length + 1)).filter fun j =>
      sl < j ∧ (w < L₀ + 2 + (cs.take j).sum ∨ j = cs.length)
    have hjr_mem : j_r ∈ E := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hsl_lt_jr, Or.inl hwl_lt_jr⟩
    have hne : E.Nonempty := ⟨j_r, hjr_mem⟩
    simp only [hne, ↓reduceDIte]
    exact Finset.min'_le E j_r hjr_mem
  have hcov_r := @epoch_interval_covering N t_s L₀ ξ cs htm (epochEndStep N t_s L₀ ξ cs l) cs.length
    (by omega) (show cs.length ≤ cs.length from le_rfl)
  let S_r := (Finset.range (epochCount N t_s L₀ ξ cs)).filter
    fun z => epochEndStep N t_s L₀ ξ cs l < epochEndStep N t_s L₀ ξ cs z ∧
      epochStartStep N t_s L₀ ξ cs z < cs.length
  have hex_r : ∃ r ∈ S_r, W₀ ≤ epochWidth N t_s L₀ ξ cs r := by
    by_contra hnot
    push Not at hnot
    have hsum_le : ∑ z ∈ S_r, (epochEndStep N t_s L₀ ξ cs z - epochStartStep N t_s L₀ ξ cs z) ≤
        S_r.card * W₀ := by
      calc ∑ z ∈ S_r, (epochEndStep N t_s L₀ ξ cs z - epochStartStep N t_s L₀ ξ cs z)
          ≤ ∑ z ∈ S_r, (epochWidth N t_s L₀ ξ cs z + 1) := Finset.sum_le_sum fun z hz =>
            epoch_width_step_bound h2 (Finset.mem_range.mp (Finset.mem_filter.mp hz).1)
        _ ≤ ∑ _z ∈ S_r, W₀ := Finset.sum_le_sum fun z hz => by have := hnot z hz; omega
        _ = S_r.card * W₀ := by rw [Finset.sum_const, smul_eq_mul]
    have hSr_card : S_r.card ≤ K_ep := le_trans (Finset.card_le_card (Finset.filter_subset _ _))
      (by simpa using hec_le_K)
    have hW_le_W2 : W₀ ≤ W₀ ^ 2 := Nat.le_self_pow (by decide) W₀
    have h2m : S_r.card * W₀ ≤ K_ep * W₀ ^ 2 := Nat.mul_le_mul hSr_card hW_le_W2
    have hR_le : R_stage ≤ K_ep := by omega
    dsimp only [S_r] at hcov_r hsum_le h2m
    dsimp only [j_r] at hel_le_jr
    omega
  rcases hex_r with ⟨r, hr_mem, hdr⟩
  have hr_ec : r < epochCount N t_s L₀ ξ cs := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
  have hel_lt_er : epochEndStep N t_s L₀ ξ cs l < epochEndStep N t_s L₀ ξ cs r :=
    (Finset.mem_filter.mp hr_mem).2.1
  have hl_lt_r : l < r := by
    by_contra hnot
    rcases eq_or_lt_of_le (Nat.not_lt.mp hnot) with rfl | hrl
    · exact Nat.lt_irrefl _ hel_lt_er
    · have := epoch_order hrl hl_ec
      have := (epochEndStep_bounds hl_ec).1
      omega
  have hKgap_eq : B = 8 * (2 * K_ep) * C_max * S_log := by rw [hB_eq]; ring
  have hG_bd : ∀ a b, a < b → b ≤ epochCount N t_s L₀ ξ cs - 1 →
      epochGap N t_s L₀ C_max ξ cs a b ≤ 2 * K_ep + ∑ j ∈ Finset.Ioo a b, epochWidth N t_s L₀ ξ cs j := by
    intro a b hab hb
    have hb_ec : b < epochCount N t_s L₀ ξ cs := by omega
    have hgs := epochGap_spec hC1 htm h_small hab hb_ec
    omega
  dsimp only [W₀] at hdl hdr
  rw [hKgap_eq] at hdl hdr ⊢
  rcases abstract_good_pair_exists (2 * K_ep) C_max S_log (by omega) hC1 hS1
    (epochWidth N t_s L₀ ξ cs) (epochGap N t_s L₀ C_max ξ cs) (epochCount N t_s L₀ ξ cs - 1) u_star
    (by omega) (by omega) hG_bd (by omega : 16 * (2 * K_ep) < u_star ^ 2) l r hl_lt_r (by omega) hdl hdr with
    ⟨x, y, _, hxy, hy_le, hgood⟩
  exact ⟨x, y, hxy, by omega, hec_le_K, hgood⟩

/-! ### Stage Probability Bound, `Prop 7.3`, `Prop 7.8`, `Prop 7.1` & `Prop 1.17` -/

noncomputable def kc710 : ℕ :=
  Classical.choose tao_lemma_7_10_large_triangles

noncomputable def c1_710 : ℝ :=
  Classical.choose (Classical.choose_spec tao_lemma_7_10_large_triangles)

private theorem kc710_ge_one : 1 ≤ kc710 :=
  (Classical.choose_spec (Classical.choose_spec tao_lemma_7_10_large_triangles)).1

theorem c1_710_pos : 0 < c1_710 :=
  (Classical.choose_spec (Classical.choose_spec tao_lemma_7_10_large_triangles)).2.1

private theorem h710_spec :
    ∀ {n k_x l_x T C_max D_y L_cut m_rem : ℕ} {ξ : ZMod (3 ^ n)},
      k_x ≤ n → 2 * m_rem + 15 ≤ k_x → ¬ 3 ∣ ξ.val → isBlack n k_x l_x ξ →
      1 ≤ T → 2 ≤ C_max → 2 * T ≤ D_y → 8 ≤ D_y → 1 ≤ L_cut →
      4 * (kc710 * L_cut * (Nat.sqrt (pointVal2 n k_x l_x ξ + 1) + 1)) + 4 * T ≤
        pointVal2 n k_x l_x ξ →
      geomPairTupleExpect m_rem (fun rem =>
          if HitLargeTriangle n k_x l_x T C_max D_y m_rem ξ rem then (1 : ℝ) else 0) ≤
        c1_710 * ((T * (C_max + 1) : ℕ) : ℝ) *
            (1 / Real.sqrt (pointVal2 n k_x l_x ξ + 1 : ℝ) + (L_cut : ℝ) / (D_y : ℝ)) +
          c1_710 * (((pointVal2 n k_x l_x ξ + 1) * T : ℕ) : ℝ) *
            Real.exp (-((L_cut : ℝ) ^ 2)) :=
  (Classical.choose_spec (Classical.choose_spec tao_lemma_7_10_large_triangles)).2.2

private def PairBadCond (N t_s L₀ m_s C_max S_log L₂ K_ep B : ℕ) (ξ : ZMod (3 ^ N))
    (x y M_gap D_y : ℕ) (cs : List ℕ) : Prop :=
  x < y ∧ y < epochCount N t_s L₀ ξ cs ∧ epochCount N t_s L₀ ξ cs ≤ K_ep ∧
    HasSmallJumps C_max cs ∧ SubintervalGood L₂ m_s cs ∧
    AbstractLogGoodPair B C_max S_log (epochWidth N t_s L₀ ξ cs)
      (epochGap N t_s L₀ C_max ξ cs) x y ∧
    1 ≤ M_gap ∧ epochGap N t_s L₀ C_max ξ cs x y ≤ M_gap ∧
    (M_gap = 1 ∨ M_gap < 2 * epochGap N t_s L₀ C_max ξ cs x y) ∧
    D_y ≤ epochWidth N t_s L₀ ξ cs y ∧ epochWidth N t_s L₀ ξ cs y < 2 * D_y

private theorem epochStartStep_append_eq {n t_s L₀ : ℕ} {ξ : ZMod (3 ^ n)} (z : ℕ)
    (pref rem : List ℕ) (hz : z < epochCount n t_s L₀ ξ (pref ++ rem))
    (hrem_ne : rem ≠ [])
    (hstop : isEpochStartAt n t_s L₀ ξ z pref = true) :
    epochStartStep n t_s L₀ ξ (pref ++ rem) z = pref.length := by
  have hlt : pref.length < (pref ++ rem).length := by
    cases rem with
    | nil => exact absurd rfl hrem_ne
    | cons _ _ => simp
  have htake : (pref ++ rem).take pref.length = pref := by simp
  exact (epochStartStep_eq_of_isStart hlt (by rwa [htake])).2

private theorem eight_mul_le_two_pow {L : ℕ} (hL : 10 ≤ L) : 8 * L ≤ 2 ^ L := by
  have h1 : 8 * L ≤ L ^ 2 := by nlinarith only [hL]
  have hpow : ∀ n : ℕ, 10 ≤ n → n ^ 2 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have hsq : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith only [hn]
      calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := hsq
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ']
  exact le_trans h1 (hpow L hL)

private theorem stage_pair_pref_strip_bound
    {N t_s L₀ m_s k_s C_max S_log L₂ K_ep B : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hL2 : max 1000 kc710 ≤ L₂) (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_ge : 4 ≤ K_ep) (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hk_lt_log : k_s < 2 ^ (Nat.log 2 k_s + 1)) (hL2_log : L₂ = Nat.log 2 k_s + 2)
    {x y M_gap D_y : ℕ} {pref : List ℕ} (hpref_len : pref.length ≤ m_s)
    (hstop : isEpochStartAt N t_s L₀ ξ x pref = true) :
    geomPairTupleExpect (m_s - pref.length)
        (fun rem =>
          if (∀ c ∈ pref ++ rem, 2 ≤ c) ∧
              PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y (pref ++ rem)
          then (1 : ℝ) else 0) ≤
      4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
        c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
  let Q_rem : List ℕ → Prop := fun rem =>
    (∀ c ∈ pref ++ rem, 2 ≤ c) ∧
      PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y (pref ++ rem)
  have hS1 : 1 ≤ S_log := by rw [hS_eq]; exact Nat.one_le_pow 14 L₂ (by omega)
  have hC2 : 2 ≤ C_max := by omega
  have hrhs_nn : 0 ≤ 4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
      c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
    have := c1_710_pos; positivity
  by_cases hex : ∃ rem : List ℕ, rem.length = m_s - pref.length ∧ (∀ c ∈ rem, 2 ≤ c) ∧ Q_rem rem
  swap
  · have hzero : geomPairTupleExpect (m_s - pref.length) (fun rem => if Q_rem rem then (1 : ℝ) else 0) = 0 := by
      refine (geomPairTupleExpect_congr_len (m_s - pref.length) _ _ fun rem hrl hr2 => ?_).trans
        (geomPairTupleExpect_const _ 0)
      have hn : ¬ Q_rem rem := fun hq => hex ⟨rem, hrl, hr2, hq⟩
      simp only [hn, ↓reduceIte]
    linarith
  rcases hex with ⟨rem₀, hrem0_len, _, ⟨_, hbad0⟩⟩
  rcases hbad0 with ⟨hxy, hy_ec0, _, _, _, hgood0, hM1, hgap0, hM2, hDy_lo0, hDy_hi0⟩
  set cs₀ := pref ++ rem₀
  have hcs0_len : cs₀.length = m_s := by simp [cs₀, hrem0_len, hpref_len]
  have hkt_N : t_s + 2 * m_s + 15 ≤ N := by omega
  have htm0 : t_s + 2 * cs₀.length + 15 ≤ N := by rw [hcs0_len]; exact hkt_N
  set s_x := pref.length
  have hx_lt_cs0 : epochStartStep N t_s L₀ ξ cs₀ x < cs₀.length :=
    (epochStartStep_spec (lt_trans hxy hy_ec0)).1
  have hrem0_ne : rem₀ ≠ [] := by
    intro hnil
    have hcs0_sx : cs₀.length = s_x := by simp [cs₀, hnil, s_x]
    have htake : cs₀.take s_x = cs₀ := by simp [cs₀, hnil, s_x]
    rcases lt_or_eq_of_le (show epochStartStep N t_s L₀ ξ cs₀ x ≤ s_x by omega) with hlt | heq
    · have htake_s : cs₀.take s_x =
          cs₀.take (epochStartStep N t_s L₀ ξ cs₀ x) ++ (cs₀.take s_x).drop (epochStartStep N t_s L₀ ξ cs₀ x) := by
        have h := (List.take_append_drop (epochStartStep N t_s L₀ ξ cs₀ x) (cs₀.take s_x)).symm
        rwa [List.take_take, Nat.min_eq_left hlt.le] at h
      have hne : (cs₀.take s_x).drop (epochStartStep N t_s L₀ ξ cs₀ x) ≠ [] := by
        intro he; have hl := congrArg List.length he
        simp [List.length_drop, List.length_take] at hl; omega
      have hf := isEpochStartAt_unique N t_s L₀ ξ x _ _ (epochStartStep_spec (lt_trans hxy hy_ec0)).2 hne
      rw [← htake_s, htake] at hf
      have hst' : isEpochStartAt N t_s L₀ ξ x cs₀ = true := by simpa [cs₀, hnil] using hstop
      rw [hst'] at hf; cases hf
    · omega
  have hsx_eq0 : epochStartStep N t_s L₀ ξ cs₀ x = s_x :=
    epochStartStep_append_eq x pref rem₀ (lt_trans hxy hy_ec0) hrem0_ne hstop
  set k_x := N - (t_s + 2 * s_x)
  set l_x := L₀ + 2 + pref.sum
  have hst_x : isEpochStartAt N t_s L₀ ξ x pref = true := hstop
  have hblk_x : isBlack N k_x l_x ξ := by
    unfold isEpochStartAt at hst_x
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_x
    have hb := hst_x.1.2
    rw [runEpochTrk_steps, runEpochTrk_curL] at hb
    exact hb
  set d_x := pointVal2 N k_x l_x ξ
  have hdx_eq0 : epochWidth N t_s L₀ ξ cs₀ x = d_x := by
    dsimp [epochWidth]
    have htk : cs₀.take s_x = pref := by simp [cs₀, s_x]
    rw [hsx_eq0, htk]
  have hB2_dx : B ^ 2 ≤ d_x := by rw [← hdx_eq0]; exact hgood0.2.1
  have hB_le_sq_dx : B ≤ Nat.sqrt d_x := Nat.le_sqrt.mpr (by simpa [sq] using hB2_dx)
  have hMgap_dx : 2 * C_max * S_log * M_gap ≤ Nat.sqrt d_x := by
    rw [← hdx_eq0]
    have h4le : 4 * C_max * S_log * epochGap N t_s L₀ C_max ξ cs₀ x y ≤
        Nat.sqrt (epochWidth N t_s L₀ ξ cs₀ x) := hgood0.2.2.1
    rcases hM2 with rfl | hlt
    · have h1 : 1 ≤ epochGap N t_s L₀ C_max ξ cs₀ x y := Nat.le_add_left 1 _
      calc 2 * C_max * S_log * 1 ≤ 4 * C_max * S_log * 1 :=
            Nat.mul_le_mul_right 1 (Nat.mul_le_mul_right S_log (by omega : 2 * C_max ≤ 4 * C_max))
        _ ≤ 4 * C_max * S_log * epochGap N t_s L₀ C_max ξ cs₀ x y := Nat.mul_le_mul_left _ h1
        _ ≤ Nat.sqrt (epochWidth N t_s L₀ ξ cs₀ x) := h4le
    · calc 2 * C_max * S_log * M_gap ≤ 2 * C_max * S_log * (2 * epochGap N t_s L₀ C_max ξ cs₀ x y) :=
            Nat.mul_le_mul_left _ hlt.le
        _ = 4 * C_max * S_log * epochGap N t_s L₀ C_max ξ cs₀ x y := by ring
        _ ≤ Nat.sqrt (epochWidth N t_s L₀ ξ cs₀ x) := h4le
  have hMgap_Dy : C_max * S_log * M_gap ≤ D_y := by
    have h4le : 4 * C_max * S_log * epochGap N t_s L₀ C_max ξ cs₀ x y ≤ epochWidth N t_s L₀ ξ cs₀ y :=
      hgood0.2.2.2
    rcases hM2 with rfl | hlt
    · have h1 : 1 ≤ epochGap N t_s L₀ C_max ξ cs₀ x y := Nat.le_add_left 1 _
      have h2w : 4 * (C_max * S_log * 1) < 2 * D_y := by
        calc 4 * (C_max * S_log * 1) = 4 * C_max * S_log * 1 := by ring
          _ ≤ 4 * C_max * S_log * epochGap N t_s L₀ C_max ξ cs₀ x y := Nat.mul_le_mul_left _ h1
          _ ≤ epochWidth N t_s L₀ ξ cs₀ y := h4le
          _ < 2 * D_y := hDy_hi0
      omega
    · have h2w : 2 * (C_max * S_log * M_gap) < 2 * D_y := by
        calc 2 * (C_max * S_log * M_gap) ≤ 4 * C_max * S_log * epochGap N t_s L₀ C_max ξ cs₀ x y := by
              nlinarith [hlt.le]
          _ ≤ epochWidth N t_s L₀ ξ cs₀ y := h4le
          _ < 2 * D_y := hDy_hi0
      omega
  set T : ℕ := C_max * M_gap
  have hT1 : 1 ≤ T := Nat.mul_pos (by omega) hM1
  have hS2 : 2 ≤ S_log := by
    rw [hS_eq]; exact le_trans (by omega : 2 ≤ L₂) (Nat.le_self_pow (by decide : 14 ≠ 0) L₂)
  have h2T : 2 * T ≤ D_y := by
    calc 2 * T = M_gap * (C_max * 2) := by dsimp [T]; ring
      _ ≤ M_gap * (C_max * S_log) := Nat.mul_le_mul_left M_gap (Nat.mul_le_mul_left C_max hS2)
      _ = C_max * S_log * M_gap := by ring
      _ ≤ D_y := hMgap_Dy
  have h8T : 8 ≤ T := le_trans (by omega : 8 ≤ C_max) (Nat.le_mul_of_pos_right C_max hM1)
  have h8D : 8 ≤ D_y := le_trans (by omega : 8 ≤ 2 * T) h2T
  have hL_pos : 1 ≤ L₂ := by omega
  have hsq_dx_ge : 8 * kc710 * L₂ + 1 ≤ Nat.sqrt d_x := by
    have hkc : kc710 ≤ L₂ := by omega
    have hB_ge : 512 * L₂ ^ 15 ≤ B := by
      rw [hB_eq, hC_eq, hS_eq]
      have h64 : 64 ≤ 16 * K_ep := by omega
      calc 512 * L₂ ^ 15 = 64 * (8 * L₂ * L₂ ^ 14) := by ring
        _ ≤ (16 * K_ep) * (8 * L₂ * L₂ ^ 14) := Nat.mul_le_mul_right _ h64
        _ = 16 * K_ep * (8 * L₂) * L₂ ^ 14 := by ring
    have h1 : 8 * kc710 * L₂ + 1 ≤ 8 * L₂ ^ 2 + 1 := by
      have hmul : kc710 * L₂ ≤ L₂ * L₂ := Nat.mul_le_mul_right L₂ hkc
      calc 8 * kc710 * L₂ + 1 = 8 * (kc710 * L₂) + 1 := by ring
        _ ≤ 8 * (L₂ * L₂) + 1 := by omega
        _ = 8 * L₂ ^ 2 + 1 := by ring
    have hL2_pow : 8 * L₂ ^ 2 + 1 ≤ 512 * L₂ ^ 15 := by
      have h2_15 : L₂ ^ 2 ≤ L₂ ^ 15 := Nat.pow_le_pow_right hL_pos (by omega : 2 ≤ 15)
      have h1_15 : 1 ≤ L₂ ^ 15 := Nat.one_le_pow 15 L₂ hL_pos
      calc 8 * L₂ ^ 2 + 1 ≤ 8 * L₂ ^ 15 + L₂ ^ 15 :=
            Nat.add_le_add (Nat.mul_le_mul_left 8 h2_15) h1_15
        _ = 9 * L₂ ^ 15 := by ring
        _ ≤ 512 * L₂ ^ 15 := Nat.mul_le_mul_right _ (by decide)
    exact le_trans h1 (le_trans hL2_pow (le_trans hB_ge hB_le_sq_dx))
  have hdx_big : 4 * (kc710 * L₂ * (Nat.sqrt (d_x + 1) + 1)) + 4 * T ≤ d_x := by
    have hsq1 : Nat.sqrt (d_x + 1) ≤ Nat.sqrt d_x + 1 := by
      by_contra hnot
      have hge : Nat.sqrt d_x + 2 ≤ Nat.sqrt (d_x + 1) := by omega
      have hsq : (Nat.sqrt d_x + 2) ^ 2 ≤ Nat.sqrt (d_x + 1) ^ 2 := Nat.pow_le_pow_left hge 2
      have h1 : Nat.sqrt (d_x + 1) ^ 2 ≤ d_x + 1 := by simpa [sq] using Nat.sqrt_le (d_x + 1)
      have h2 : d_x < (Nat.sqrt d_x + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt d_x
      have hex : (Nat.sqrt d_x + 1) ^ 2 + 2 * Nat.sqrt d_x + 3 = (Nat.sqrt d_x + 2) ^ 2 := by ring
      omega
    have hdx_pos : 2 ≤ Nat.sqrt d_x := by
      have h16 : 2 ≤ 16 * K_ep * C_max * S_log := by
        rw [mul_assoc (16 * K_ep) C_max S_log]
        exact le_trans (by omega : 2 ≤ 16 * K_ep)
          (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega : 0 < C_max) hS1))
      exact le_trans (hB_eq ▸ h16) hB_le_sq_dx
    have hsq2 : Nat.sqrt (d_x + 1) + 1 ≤ 2 * Nat.sqrt d_x := by omega
    have hterm1 : 4 * (kc710 * L₂ * (Nat.sqrt (d_x + 1) + 1)) ≤ 8 * kc710 * L₂ * Nat.sqrt d_x := by
      have := Nat.mul_le_mul_left (4 * (kc710 * L₂)) hsq2
      linarith
    have hterm2 : 4 * T ≤ Nat.sqrt d_x := by
      calc 4 * T = 4 * C_max * M_gap := by dsimp [T]; ring
        _ ≤ (2 * C_max * S_log) * M_gap :=
            Nat.mul_le_mul_right M_gap
              (by calc 4 * C_max = 2 * C_max * 2 := by ring
                    _ ≤ 2 * C_max * S_log := Nat.mul_le_mul_left _ hS2)
        _ ≤ Nat.sqrt d_x := hMgap_dx
    have hsq_sq : Nat.sqrt d_x * Nat.sqrt d_x ≤ d_x := Nat.sqrt_le d_x
    calc 4 * (kc710 * L₂ * (Nat.sqrt (d_x + 1) + 1)) + 4 * T
        ≤ (8 * kc710 * L₂ + 1) * Nat.sqrt d_x := by linarith [show 8 * kc710 * L₂ * Nat.sqrt d_x + Nat.sqrt d_x = (8 * kc710 * L₂ + 1) * Nat.sqrt d_x by ring]
      _ ≤ Nat.sqrt d_x * Nat.sqrt d_x := Nat.mul_le_mul_right _ hsq_dx_ge
      _ ≤ d_x := hsq_sq
  have hk_x_le : k_x ≤ N := Nat.sub_le _ _
  have hm_rem_le : 2 * (m_s - s_x) + 15 ≤ k_x := by omega
  have h710 := h710_spec hk_x_le hm_rem_le hξ hblk_x hT1 hC2 h2T h8D hL_pos hdx_big
  have himp_hit : ∀ rem : List ℕ, rem.length = m_s - s_x → (∀ c ∈ rem, 2 ≤ c) → Q_rem rem →
      HitLargeTriangle N k_x l_x T C_max D_y (m_s - s_x) ξ rem := by
    intro rem hrl _ ⟨_, hbad⟩
    rcases hbad with ⟨hxy', hy_ec', _, hsm', _, _, _, hgap', _, hDy_lo', _⟩
    set cs := pref ++ rem
    have hcs_len : cs.length = m_s := by simp [cs, hrl, hpref_len, s_x]
    have hrem_ne : rem ≠ [] := by
      intro hnil
      have hcs_sx : cs.length = s_x := by simp [cs, hnil, s_x]
      have hx_lt := (epochStartStep_spec (lt_trans hxy' hy_ec')).1
      have htake : cs.take s_x = cs := by simp [cs, hnil, s_x]
      rcases lt_or_eq_of_le (show epochStartStep N t_s L₀ ξ cs x ≤ s_x by simp [cs, hnil, s_x] at hx_lt ⊢; omega) with hlt | heq
      · have htake_s : cs.take s_x =
            cs.take (epochStartStep N t_s L₀ ξ cs x) ++ (cs.take s_x).drop (epochStartStep N t_s L₀ ξ cs x) := by
          have h := (List.take_append_drop (epochStartStep N t_s L₀ ξ cs x) (cs.take s_x)).symm
          rwa [List.take_take, Nat.min_eq_left hlt.le] at h
        have hne : (cs.take s_x).drop (epochStartStep N t_s L₀ ξ cs x) ≠ [] := by
          intro he; have hl := congrArg List.length he
          simp [List.length_drop, List.length_take] at hl; omega
        have hf := isEpochStartAt_unique N t_s L₀ ξ x _ _ (epochStartStep_spec (lt_trans hxy' hy_ec')).2 hne
        rw [← htake_s, htake] at hf
        have hst' : isEpochStartAt N t_s L₀ ξ x cs = true := by simpa [cs, hnil] using hstop
        rw [hst'] at hf; cases hf
      · omega
    have hsx_eq : epochStartStep N t_s L₀ ξ cs x = s_x :=
      epochStartStep_append_eq x pref rem (lt_trans hxy' hy_ec') hrem_ne hstop
    set sy := epochStartStep N t_s L₀ ξ cs y
    have hsy_lt : sy < cs.length := (epochStartStep_spec hy_ec').1
    have hord := epoch_order hxy' hy_ec'
    have hex := (epochEndStep_bounds (lt_trans hxy' hy_ec')).1
    have hsx_lt_sy : s_x < sy := by omega
    have htm : t_s + 2 * cs.length + 15 ≤ N := by rw [hcs_len]; exact hkt_N
    have hgb := epoch_gap_step_sum_bound htm hsm' hxy' hy_ec'
    have hgs := epochGap_spec (by omega : 1 ≤ C_max) htm hsm' hxy' hy_ec'
    have hsmall_rem : HasSmallJumps C_max rem := fun c hc => hsm' c (List.mem_append_right pref hc)
    set j := sy - s_x
    set t := L₀ + 2 + (cs.take sy).sum - pointWall N k_x l_x ξ
    have hw_eq : epochWall N t_s L₀ ξ cs x = pointWall N k_x l_x ξ := by
      dsimp [epochWall]; rw [hsx_eq]; simp [cs, s_x, k_x, l_x]
    have ht_lo : 1 ≤ t := by
      dsimp [t]; rw [← hw_eq]; exact Nat.sub_pos_of_lt hgb.1
    have ht_hi : t ≤ T := by
      dsimp [t]; rw [← hw_eq]
      calc L₀ + 2 + (cs.take sy).sum - epochWall N t_s L₀ ξ cs x
          ≤ C_max * epochGap N t_s L₀ C_max ξ cs x y := hgs.1
        _ ≤ C_max * M_gap := Nat.mul_le_mul_left C_max hgap'
    have htake_sy : cs.take sy = pref ++ rem.take j := by
      have hsy_add : sy = pref.length + j := by dsimp [j, s_x]; omega
      rw [hsy_add]
      dsimp [cs]
      simp [List.take_append]
    have hsum_j : (rem.take j).sum = d_x + t := by
      have hsum_sy : (cs.take sy).sum = pref.sum + (rem.take j).sum := by
        rw [htake_sy, List.sum_append]
      have hpw : pointWall N k_x l_x ξ = l_x + d_x := rfl
      have hlt_pw : pointWall N k_x l_x ξ < L₀ + 2 + (cs.take sy).sum := by rw [← hw_eq]; exact hgb.1
      dsimp [t, l_x] at *; omega
    have hst_y := (epochStartStep_spec hy_ec').2
    have hblk_y : isBlack N (k_x - 2 * j) (pointWall N k_x l_x ξ + t) ξ := by
      unfold isEpochStartAt at hst_y
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_y
      have hb := hst_y.1.2
      rw [runEpochTrk_steps, runEpochTrk_curL, List.length_take_of_le hsy_lt.le] at hb
      have hk_eq : N - (t_s + 2 * sy) = k_x - 2 * j := by dsimp [k_x, j]; omega
      have hl_eq : L₀ + 2 + (cs.take sy).sum = pointWall N k_x l_x ξ + t := by
        have hlt_pw : pointWall N k_x l_x ξ < L₀ + 2 + (cs.take sy).sum := by rw [← hw_eq]; exact hgb.1
        dsimp [t]; omega
      rwa [hk_eq, hl_eq] at hb
    have hDy_j : D_y ≤ pointVal2 N (k_x - 2 * j) (pointWall N k_x l_x ξ + t) ξ := by
      have hk_eq : N - (t_s + 2 * sy) = k_x - 2 * j := by dsimp [k_x, j]; omega
      have hl_eq : L₀ + 2 + (cs.take sy).sum = pointWall N k_x l_x ξ + t := by
        have hlt_pw : pointWall N k_x l_x ξ < L₀ + 2 + (cs.take sy).sum := by rw [← hw_eq]; exact hgb.1
        dsimp [t]; omega
      dsimp [epochWidth] at hDy_lo'
      rwa [hk_eq, hl_eq] at hDy_lo'
    exact ⟨hsmall_rem, j, by omega, t, Finset.mem_Icc.mpr ⟨ht_lo, ht_hi⟩, hsum_j, hblk_y, hDy_j⟩
  have hmono : geomPairTupleExpect (m_s - s_x) (fun rem => if Q_rem rem then (1 : ℝ) else 0) ≤
      geomPairTupleExpect (m_s - s_x) (fun rem =>
        if HitLargeTriangle N k_x l_x T C_max D_y (m_s - s_x) ξ rem then (1 : ℝ) else 0) :=
    geomPairTupleExpect_mono_of_bd (m_s - s_x) 1 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun rem hrl hr2 => by
        by_cases hq : Q_rem rem
        · have hh := himp_hit rem hrl hr2 hq
          simp only [hq, hh, ↓reduceIte, le_rfl]
        · simp only [hq, ↓reduceIte]; split_ifs <;> norm_num)
      (fun _ _ _ => by split_ifs <;> norm_num)
  have hterm1 : c1_710 * ((T * (C_max + 1) : ℕ) : ℝ) *
        (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ)) ≤
      4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (d_x + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hnat_sq_r : ((2 * C_max * S_log * M_gap : ℕ) : ℝ) ≤ Real.sqrt (d_x + 1 : ℝ) := by
      have hle_d : (2 * C_max * S_log * M_gap : ℝ) ≤ (Nat.sqrt d_x : ℝ) := by exact_mod_cast hMgap_dx
      have hsq_d : (Nat.sqrt d_x : ℝ) ≤ Real.sqrt (d_x + 1 : ℝ) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hnat : Nat.sqrt d_x ^ 2 ≤ d_x + 1 := by
          calc Nat.sqrt d_x ^ 2 ≤ d_x := by simpa [sq] using Nat.sqrt_le d_x
            _ ≤ d_x + 1 := Nat.le_succ d_x
        exact_mod_cast hnat
      exact le_trans (by push_cast at hle_d ⊢; exact hle_d) hsq_d
    have hinv1 : 1 / Real.sqrt (d_x + 1 : ℝ) ≤ 1 / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ)) := by
      have hden_pos : (0 : ℝ) < (C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0 < C_max) hS1) hM1
      have h2le : (C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ) ≤ Real.sqrt (d_x + 1 : ℝ) := by
        have h2 := hnat_sq_r
        push_cast at h2
        linarith
      exact div_le_div_of_nonneg_left (by norm_num) hden_pos h2le
    have hDy_pos : (0 : ℝ) < (D_y : ℝ) := by exact_mod_cast (by omega : 0 < D_y)
    have hden_pos : (0 : ℝ) < (C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0 < C_max) hS1) hM1
    have hinv2 : (L₂ : ℝ) / (D_y : ℝ) ≤ (L₂ : ℝ) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ)) := by
      have hMD : (C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ) ≤ (D_y : ℝ) := by exact_mod_cast hMgap_Dy
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hMD
    have hC1_le : ((C_max + 1 : ℕ) : ℝ) ≤ 2 * (C_max : ℝ) := by
      exact_mod_cast (by omega : C_max + 1 ≤ 2 * C_max)
    have hL1_r : (1 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hL_pos
    have hcancel : (T : ℝ) * (2 * (C_max : ℝ)) *
          ((1 + (L₂ : ℝ)) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ))) ≤
        4 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by
      have hT_r : (T : ℝ) = (C_max : ℝ) * (M_gap : ℝ) := by dsimp [T]; push_cast; ring
      have hCne : (C_max : ℝ) ≠ 0 := by positivity
      have hMne : (M_gap : ℝ) ≠ 0 := by positivity
      have hSne : (S_log : ℝ) ≠ 0 := by positivity
      rw [hT_r]
      have halg : (C_max : ℝ) * (M_gap : ℝ) * (2 * (C_max : ℝ)) *
            ((1 + (L₂ : ℝ)) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ))) =
          2 * (1 + (L₂ : ℝ)) * (C_max : ℝ) / (S_log : ℝ) := by
        field_simp [hCne, hMne, hSne]
      rw [halg]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h2L : 2 * (1 + (L₂ : ℝ)) ≤ 4 * (L₂ : ℝ) := by linarith only [hL1_r]
      calc 2 * (1 + (L₂ : ℝ)) * (C_max : ℝ) ≤ (4 * (L₂ : ℝ)) * (C_max : ℝ) :=
            mul_le_mul_of_nonneg_right h2L (by positivity)
        _ = 4 * ((L₂ : ℝ) * (C_max : ℝ)) := by ring
    have hcomb : ((T * (C_max + 1) : ℕ) : ℝ) *
          (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ)) ≤
        (T : ℝ) * (2 * (C_max : ℝ)) *
          ((1 + (L₂ : ℝ)) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ))) := by
      have hp : ((T * (C_max + 1) : ℕ) : ℝ) ≤ (T : ℝ) * (2 * (C_max : ℝ)) := by
        calc ((T * (C_max + 1) : ℕ) : ℝ) = (T : ℝ) * ((C_max + 1 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (T : ℝ) * (2 * (C_max : ℝ)) := mul_le_mul_of_nonneg_left hC1_le (by positivity)
      have hs : 1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ) ≤
          (1 + (L₂ : ℝ)) / ((C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ)) := by
        rw [add_div]; exact add_le_add hinv1 hinv2
      exact mul_le_mul hp hs (by positivity) (by positivity)
    calc c1_710 * ((T * (C_max + 1) : ℕ) : ℝ) *
          (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ))
        = c1_710 * (((T * (C_max + 1) : ℕ) : ℝ) *
            (1 / Real.sqrt (d_x + 1 : ℝ) + (L₂ : ℝ) / (D_y : ℝ))) := by ring
      _ ≤ c1_710 * (4 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_trans hcomb hcancel) c1_710_pos.le
      _ = 4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by ring
  have hterm2 : c1_710 * (((d_x + 1) * T : ℕ) : ℝ) * Real.exp (-((L₂ : ℝ) ^ 2)) ≤
      c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
    have hk_x13 : 13 ≤ k_x := by omega
    have h5dx := black_pointVal2_five_lt_eight_k hk_x13 hk_x_le hξ hblk_x
    have h2ks : 2 * k_s < 2 ^ L₂ := by
      have h := Nat.mul_lt_mul_of_pos_left hk_lt_log (by decide : 0 < 2)
      rw [← pow_succ', show Nat.log 2 k_s + 1 + 1 = L₂ by omega] at h
      exact h
    have hdx_lt_2L2 : d_x + 1 ≤ 2 ^ L₂ := by
      have : 5 * d_x < 8 * k_s := by omega
      omega
    have hT_le_2L2 : T ≤ 2 ^ L₂ := by
      rcases hM2 with rfl | hlt
      · have hC_le : 8 * L₂ ≤ 2 ^ L₂ := eight_mul_le_two_pow (by omega)
        dsimp [T]; rw [hC_eq]; omega
      · have hT_dx : T ≤ d_x := by
          calc T = C_max * M_gap := rfl
            _ ≤ (2 * C_max * S_log) * M_gap :=
                Nat.mul_le_mul_right M_gap
                  (calc C_max ≤ 2 * C_max * 1 := by omega
                    _ ≤ 2 * C_max * S_log := Nat.mul_le_mul_left _ hS1)
            _ = 2 * C_max * S_log * M_gap := by ring
            _ ≤ Nat.sqrt d_x := hMgap_dx
            _ ≤ d_x := Nat.sqrt_le_self d_x
        omega
    have hprod_le : (d_x + 1) * T ≤ 2 ^ (2 * L₂) := by
      calc (d_x + 1) * T ≤ 2 ^ L₂ * 2 ^ L₂ := Nat.mul_le_mul hdx_lt_2L2 hT_le_2L2
        _ = 2 ^ (2 * L₂) := by rw [← pow_add, two_mul]
    have hprod_r : (((d_x + 1) * T : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * L₂) := by exact_mod_cast hprod_le
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_r c1_710_pos.le)
      (Real.exp_pos _).le
  have hcomb710 := le_trans (le_trans hmono h710) (add_le_add hterm1 hterm2)
  exact hcomb710

private theorem stage_pair_strip_bound
    {N t_s L₀ m_s k_s C_max S_log L₂ K_ep B : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hL2 : max 1000 kc710 ≤ L₂) (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_ge : 4 ≤ K_ep) (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hk_lt_log : k_s < 2 ^ (Nat.log 2 k_s + 1)) (hL2_log : L₂ = Nat.log 2 k_s + 2)
    (x y M_gap D_y : ℕ) :
    geomPairTupleExpect m_s
        (fun cs => if PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs then (1 : ℝ) else 0) ≤
      4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
        c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := by
  let stop : List ℕ → Bool := isEpochStartAt N t_s L₀ ξ x
  let P : List ℕ → Prop := fun cs =>
    (∀ c ∈ cs, 2 ≤ c) ∧ PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs
  have huniq : ∀ a b, stop a = true → b ≠ [] → stop (a ++ b) = false :=
    fun a b ha hb => isEpochStartAt_unique N t_s L₀ ξ x a b ha hb
  have hS1 : 1 ≤ S_log := by rw [hS_eq]; exact Nat.one_le_pow 14 L₂ (by omega)
  have hstop_le := geomPairTupleExpect_prefix_stopping_le m_s stop P huniq
    (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
      c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)))
    (by have := c1_710_pos; positivity)
    fun pref hplen _ hst => by
      convert stage_pair_pref_strip_bound hξ hkt hms_eq hk_big hL2 hC_eq hS_eq
        hKep_ge hB_eq hk_lt_log hL2_log hplen hst
  have hcongr :
      geomPairTupleExpect m_s
          (fun cs => if PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs then (1 : ℝ) else 0) =
        geomPairTupleExpect m_s (fun cs => if P cs ∧ ∃ j ≤ m_s, stop (cs.take j) = true then 1 else 0) := by
    refine geomPairTupleExpect_congr_len m_s _ _ fun cs hlen h2 => ?_
    by_cases hbad : PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs
    · have hx_ec : x < epochCount N t_s L₀ ξ cs := lt_trans hbad.1 hbad.2.1
      have hsp := epochStartStep_spec hx_ec
      have hj : ∃ j ≤ m_s, stop (cs.take j) = true := ⟨epochStartStep N t_s L₀ ξ cs x, by omega, hsp.2⟩
      have hPcs : P cs := ⟨h2, hbad⟩
      simp only [hbad, hPcs, hj, and_self, ↓reduceIte]
    · simp [P, hbad]
  rw [hcongr]
  convert hstop_le

private theorem geomPairTupleExpect_add_four_le {m : ℕ} (P₁ P₂ P₃ P₄ P : List ℕ → Prop)
    (himp : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → P cs → P₁ cs ∨ P₂ cs ∨ P₃ cs ∨ P₄ cs) :
    geomPairTupleExpect m (fun cs => if P cs then (1 : ℝ) else 0) ≤
      geomPairTupleExpect m (fun cs => if P₁ cs then (1 : ℝ) else 0) +
      geomPairTupleExpect m (fun cs => if P₂ cs then (1 : ℝ) else 0) +
      geomPairTupleExpect m (fun cs => if P₃ cs then (1 : ℝ) else 0) +
      geomPairTupleExpect m (fun cs => if P₄ cs then (1 : ℝ) else 0) := by
  have h01 : ∀ Q : List ℕ → Prop, ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
      (0 : ℝ) ≤ (if Q cs then 1 else 0) ∧ (if Q cs then (1 : ℝ) else 0) ≤ 1 := fun Q _ _ _ => by
    split_ifs <;> constructor <;> norm_num
  have hmono :
      geomPairTupleExpect m (fun cs => if P cs then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m (fun cs =>
          ((if P₁ cs then (1 : ℝ) else 0) + (if P₂ cs then 1 else 0)) +
          ((if P₃ cs then (1 : ℝ) else 0) + (if P₄ cs then 1 else 0))) := by
    refine geomPairTupleExpect_mono_of_bd m 4 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun cs hlen h2 => by
        by_cases hp : P cs
        · rcases himp cs hlen h2 hp with h | h | h | h <;>
            simp only [hp, h, ↓reduceIte] <;> split_ifs <;> norm_num
        · simp only [hp, ↓reduceIte]; split_ifs <;> norm_num)
      (fun _ _ _ => by split_ifs <;> norm_num)
  have h12 := geomPairTupleExpect_add_of_bd m 1
    (fun cs => if P₁ cs then (1 : ℝ) else 0) (fun cs => if P₂ cs then (1 : ℝ) else 0)
    (h01 P₁) (h01 P₂)
  have h34 := geomPairTupleExpect_add_of_bd m 1
    (fun cs => if P₃ cs then (1 : ℝ) else 0) (fun cs => if P₄ cs then (1 : ℝ) else 0)
    (h01 P₃) (h01 P₄)
  have h1234 := geomPairTupleExpect_add_of_bd m 2
    (fun cs => (if P₁ cs then (1 : ℝ) else 0) + (if P₂ cs then 1 else 0))
    (fun cs => (if P₃ cs then (1 : ℝ) else 0) + (if P₄ cs then 1 else 0))
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
  linarith

theorem stage_whiteCount_prob_bound
    {N t_s L₀ m_s k_s R_stage B_skip C_max S_log L₂ u_star K_ep B : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hR1 : 1 ≤ R_stage) (hB1 : 1 ≤ B_skip)
    (hL2_eq : L₂ = Nat.log 2 k_s + 2) (hL2_big : max 1000 kc710 ≤ L₂)
    (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_eq : K_ep = 4 + 4 * R_stage + B_skip)
    (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hu_gt : 32 * K_ep < u_star ^ 2)
    (hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200)
    (hdev_thresh : (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100) :
    geomPairTupleExpect m_s
        (fun cs => if whiteCount N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) ≤
      (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) +
        2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) +
        (1 / 2 : ℝ) ^ B_skip +
        (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
          (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
            c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) := by
  have hk_lt_log : k_s < 2 ^ (Nat.log 2 k_s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k_s
  have hkt_N : t_s + 2 * m_s + 15 ≤ N := by omega
  have hC1 : 1 ≤ C_max := by omega
  have hS1 : 1 ≤ S_log := by rw [hS_eq]; exact Nat.one_le_pow 14 L₂ (by omega)
  have hKep_ge : 4 ≤ K_ep := by omega
  let Idx := (Finset.range K_ep ×ˢ Finset.range K_ep) ×ˢ (Finset.range L₂ ×ˢ Finset.range L₂)
  let P₁ : List ℕ → Prop := fun cs => ∃ c ∈ cs, C_max < c
  let P₂ : List ℕ → Prop := fun cs => ¬ SubintervalGood L₂ m_s cs
  let P₃ : List ℕ → Prop := fun cs =>
    whiteCount N t_s L₀ ξ cs < R_stage ∧ 2 + 2 * R_stage + B_skip ≤ triangleExitCount N t_s L₀ ξ cs
  let PairEv : (ℕ × ℕ) × (ℕ × ℕ) → List ℕ → Prop := fun idx cs =>
    PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ idx.1.1 idx.1.2 (2 ^ idx.2.1) (2 ^ idx.2.2) cs
  let P₄ : List ℕ → Prop := fun cs => ∃ idx ∈ Idx, PairEv idx cs
  have himp : ∀ cs, cs.length = m_s → (∀ c ∈ cs, 2 ≤ c) →
      whiteCount N t_s L₀ ξ cs < R_stage → P₁ cs ∨ P₂ cs ∨ P₃ cs ∨ P₄ cs := by
    intro cs hlen h2 hwc
    by_cases hsm : HasSmallJumps C_max cs
    swap
    · left; simp only [HasSmallJumps, not_forall, not_le] at hsm
      rcases hsm with ⟨c, hc, hgt⟩; exact ⟨c, hc, hgt⟩
    by_cases hsg : SubintervalGood L₂ m_s cs
    swap
    · right; left; exact hsg
    by_cases htri : 2 + 2 * R_stage + B_skip ≤ triangleExitCount N t_s L₀ ξ cs
    · right; right; left; exact ⟨hwc, htri⟩
    right; right; right
    have htri_lt : triangleExitCount N t_s L₀ ξ cs < 2 + 2 * R_stage + B_skip := Nat.lt_of_not_ge htri
    rcases stage_pigeonhole_good_pair hξ hlen h2 hkt hms_eq hk_big (by omega) hC1 hS1
      hwc htri_lt hsm hsg K_ep B hKep_eq hB_eq hu_gt hm_thresh hdev_thresh with
      ⟨x, y, hxy, hy_ec, hec_K, hgood⟩
    set g := epochGap N t_s L₀ C_max ξ cs x y
    have hg_pos : 1 ≤ g := Nat.le_add_left 1 _
    have hgb := epoch_gap_step_sum_bound (by rw [hlen]; exact hkt_N) hsm hxy hy_ec
    have hg_ks : g ≤ k_s := by
      have hsy_lt := (epochStartStep_spec hy_ec).1
      have hwx_eq : epochWall N t_s L₀ ξ cs x =
          L₀ + 2 + (cs.take (epochStartStep N t_s L₀ ξ cs x)).sum + epochWidth N t_s L₀ ξ cs x := rfl
      have hsy_sum : (cs.take (epochStartStep N t_s L₀ ξ cs y)).sum ≤ cs.sum := by
        conv_rhs => rw [← List.take_append_drop (epochStartStep N t_s L₀ ξ cs y) cs]
        rw [List.sum_append]; omega
      have hcs_sum : cs.sum ≤ 2 * k_s := by
        have hdev_all := subinterval_dev_all hsm hsg (Nat.zero_le m_s) le_rfl
        simp only [List.drop_zero, Nat.sub_zero] at hdev_all
        rw [List.take_of_length_le hlen.le] at hdev_all
        have h_up : (cs.sum : ℝ) ≤ 4 * (m_s : ℝ) + (k_s : ℝ) / 100 := by
          have hlo_hi := abs_le.mp hdev_all
          linarith [hlo_hi.2, hdev_thresh]
        have h4m : 4 * (m_s : ℝ) ≤ (198 : ℝ) / 100 * (k_s : ℝ) := by
          have hnat : 200 * m_s ≤ 99 * k_s := by omega
          have hr : (200 : ℝ) * (m_s : ℝ) ≤ 99 * (k_s : ℝ) := by exact_mod_cast hnat
          linarith
        have hk_r : (20000 : ℝ) ≤ (k_s : ℝ) := by exact_mod_cast hk_big
        have hk2_cast : ((2 * k_s : ℕ) : ℝ) = 2 * (k_s : ℝ) := by push_cast; ring
        have hsum_r : (cs.sum : ℝ) ≤ ((2 * k_s : ℕ) : ℝ) := by rw [hk2_cast]; linarith
        exact_mod_cast hsum_r
      set num := L₀ + 2 + (cs.take (epochStartStep N t_s L₀ ξ cs y)).sum - epochWall N t_s L₀ ξ cs x
      have hnum_le : num ≤ 2 * k_s := by
        have hsub : num ≤ (cs.take (epochStartStep N t_s L₀ ξ cs y)).sum := by dsimp [num]; omega
        exact le_trans hsub (le_trans hsy_sum hcs_sum)
      have hdiv_le : num / C_max ≤ k_s := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < C_max)]
        have hC2 : 2 ≤ C_max := by omega
        calc num ≤ 2 * k_s := hnum_le
          _ ≤ C_max * k_s := Nat.mul_le_mul_right k_s hC2
          _ ≤ C_max * k_s + (C_max - 1) := Nat.le_add_right _ _
      change num / C_max + 1 ≤ k_s
      by_cases hdiv_lt : num / C_max < k_s
      · omega
      · exfalso
        have h3k : 3 * k_s ≤ C_max * k_s := Nat.mul_le_mul_right k_s (by omega)
        have hnum_lt : num < C_max * k_s := by omega
        rw [mul_comm C_max k_s] at hnum_lt
        exact hdiv_lt ((Nat.div_lt_iff_lt_mul (by omega : 0 < C_max)).mpr hnum_lt)
    have hg_lt_2 : g < 2 ^ (Nat.log 2 k_s + 1) := lt_of_le_of_lt hg_ks hk_lt_log
    set b_g := Nat.log 2 g
    have hb_g_le : b_g ≤ Nat.log 2 k_s := Nat.log_mono_right hg_ks
    set a_gap := if g ≤ 2 ^ b_g then b_g else b_g + 1
    have ha_gap_lt : a_gap < L₂ := by dsimp [a_gap]; split_ifs <;> omega
    have hg_le_M : g ≤ 2 ^ a_gap := by
      dsimp [a_gap]; split_ifs with hle
      · exact hle
      · exact (Nat.lt_pow_succ_log_self (by decide) g).le
    have hM_lt : 2 ^ a_gap = 1 ∨ 2 ^ a_gap < 2 * g := by
      have hpow_le : 2 ^ b_g ≤ g := Nat.pow_log_le_self 2 (by omega)
      dsimp [a_gap]; split_ifs with hle
      · rw [le_antisymm hpow_le hle]
        by_cases hg1 : g = 1
        · left; exact hg1
        · right; omega
      · rw [pow_succ']; right; omega
    set sy := epochStartStep N t_s L₀ ξ cs y
    have hsy_lt : sy < m_s := by rw [← hlen]; exact (epochStartStep_spec hy_ec).1
    have hst_y := (epochStartStep_spec hy_ec).2
    have hblk_y : isBlack N (N - (t_s + 2 * sy)) (L₀ + 2 + (cs.take sy).sum) ξ := by
      unfold isEpochStartAt at hst_y; simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_y
      have hsteps : (runEpochTrk N t_s L₀ ξ (cs.take sy)).steps = sy :=
        (runEpochTrk_steps N t_s L₀ ξ (cs.take sy)).trans (List.length_take_of_le (epochStartStep_spec hy_ec).1.le)
      have hcurL : (runEpochTrk N t_s L₀ ξ (cs.take sy)).curL = L₀ + 2 + (cs.take sy).sum :=
        runEpochTrk_curL N t_s L₀ ξ (cs.take sy)
      have hb := hst_y.1.2; rw [hsteps, hcurL] at hb; exact hb
    have h5wy := black_pointVal2_five_lt_eight_k (by omega) (Nat.sub_le _ _) hξ hblk_y
    have hwy_lt_2k : epochWidth N t_s L₀ ξ cs y < 2 * k_s := by
      change pointVal2 N (N - (t_s + 2 * sy)) (L₀ + 2 + (cs.take sy).sum) ξ < 2 * k_s
      omega
    have hwy_lt_2L2 : epochWidth N t_s L₀ ξ cs y < 2 ^ L₂ := by
      calc epochWidth N t_s L₀ ξ cs y < 2 * k_s := hwy_lt_2k
        _ < 2 * 2 ^ (Nat.log 2 k_s + 1) := by omega
        _ = 2 ^ L₂ := by rw [← pow_succ', show Nat.log 2 k_s + 1 + 1 = L₂ by omega]
    have hwy_pos : 1 ≤ epochWidth N t_s L₀ ξ cs y := by
      have h1 : 4 * C_max * S_log * g ≤ epochWidth N t_s L₀ ξ cs y := hgood.2.2.2
      have h2 : 1 ≤ 4 * C_max * S_log * g := Nat.mul_pos (Nat.mul_pos (by omega) hS1) hg_pos
      omega
    set a_y := Nat.log 2 (epochWidth N t_s L₀ ξ cs y)
    have ha_y_lt : a_y < L₂ := by
      by_contra hnot
      have h2ge : 2 ^ L₂ ≤ 2 ^ a_y := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_le : 2 ^ a_y ≤ epochWidth N t_s L₀ ξ cs y := Nat.pow_log_le_self 2 (by omega)
      omega
    have hDy_lo : 2 ^ a_y ≤ epochWidth N t_s L₀ ξ cs y := Nat.pow_log_le_self 2 (by omega)
    have hDy_hi : epochWidth N t_s L₀ ξ cs y < 2 * 2 ^ a_y := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (epochWidth N t_s L₀ ξ cs y)
      rw [pow_succ'] at h; exact h
    have hx_K : x < K_ep := Nat.lt_of_lt_of_le (lt_trans hxy hy_ec) hec_K
    have hy_K : y < K_ep := Nat.lt_of_lt_of_le hy_ec hec_K
    exact ⟨((x, y), (a_gap, a_y)),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hx_K, Finset.mem_range.mpr hy_K⟩,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha_gap_lt, Finset.mem_range.mpr ha_y_lt⟩⟩,
      hxy, hy_ec, hec_K, hsm, hsg, hgood, Nat.one_le_pow a_gap 2 (by decide), hg_le_M, hM_lt, hDy_lo, hDy_hi⟩
  have hsum4 := geomPairTupleExpect_add_four_le P₁ P₂ P₃ P₄
    (fun cs => whiteCount N t_s L₀ ξ cs < R_stage) himp
  have hb1 : geomPairTupleExpect m_s (fun cs => if P₁ cs then (1 : ℝ) else 0) ≤
      (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) :=
    geomPairTupleExpect_exists_jump_gt_le m_s C_max
  have hb2 : geomPairTupleExpect m_s (fun cs => if P₂ cs then (1 : ℝ) else 0) ≤
      2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
    have h0 := geomPairTupleExpect_subinterval_bad_le m_s L₂ (by omega)
    have hc : geomPairTupleExpect m_s (fun cs => if P₂ cs then (1 : ℝ) else 0) =
        geomPairTupleExpect m_s (fun cs => if SubintervalGood L₂ m_s cs then (0 : ℝ) else 1) :=
      geomPairTupleExpect_congr_len m_s _ _ fun cs _ _ => by by_cases h : SubintervalGood L₂ m_s cs <;> simp [P₂, h]
    rw [hc]; exact h0
  have hb3 : geomPairTupleExpect m_s (fun cs => if P₃ cs then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ B_skip :=
    tao_lemma_7_9_many_triangles_white N t_s L₀ m_s R_stage (2 + 2 * R_stage + B_skip) B_skip
      hkt_N le_rfl hξ
  have hb4 : geomPairTupleExpect m_s (fun cs => if P₄ cs then (1 : ℝ) else 0) ≤
      (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
        (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
          c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) := by
    have hmono_u :
        geomPairTupleExpect m_s (fun cs => if P₄ cs then (1 : ℝ) else 0) ≤
          geomPairTupleExpect m_s (fun cs => ∑ idx ∈ Idx, if PairEv idx cs then (1 : ℝ) else 0) :=
      geomPairTupleExpect_mono_of_bd m_s (Idx.card + 1 : ℝ) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun cs _ _ => by
          by_cases hp : P₄ cs
          · have hmem_ex : ∃ idx ∈ Idx, PairEv idx cs := hp
            obtain ⟨idx, hmem, hev⟩ := hmem_ex
            simp only [hp, ↓reduceIte]
            have h1s : (1 : ℝ) ≤ if PairEv idx cs then 1 else 0 := by simp only [hev, ↓reduceIte, le_rfl]
            exact le_trans h1s (Finset.single_le_sum (f := fun i => if PairEv i cs then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hmem)
          · simp only [hp, ↓reduceIte]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        (fun cs _ _ => le_trans (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> norm_num)
          (by simp only [nsmul_eq_mul, mul_one]; linarith))
    have hu := le_trans hmono_u (geomPairTupleExpect_finset_sum_le Idx m_s
      (fun idx cs => if PairEv idx cs then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num))
    have hpt : ∀ idx ∈ Idx, geomPairTupleExpect m_s (fun cs => if PairEv idx cs then (1 : ℝ) else 0) ≤
        4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
          c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)) := fun idx _ =>
      stage_pair_strip_bound hξ hkt hms_eq hk_big hL2_big hC_eq hS_eq hKep_ge hB_eq hk_lt_log hL2_eq
        idx.1.1 idx.1.2 (2 ^ idx.2.1) (2 ^ idx.2.2)
    have hsum_le : ∑ idx ∈ Idx, geomPairTupleExpect m_s (fun cs => if PairEv idx cs then (1 : ℝ) else 0) ≤
        (Idx.card : ℝ) * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
          c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) :=
      le_trans (Finset.sum_le_sum hpt) (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard : (Idx.card : ℝ) = (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 := by
      dsimp [Idx]; simp only [Finset.card_product, Finset.card_range]; push_cast; ring
    rw [hcard] at hsum_le
    exact le_trans hu hsum_le
  have h1' : geomPairTupleExpect m_s (fun cs => @ite ℝ (P₁ cs) (Classical.propDecidable _) 1 0) ≤
      (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) := by convert hb1
  have h2' : geomPairTupleExpect m_s (fun cs => @ite ℝ (P₂ cs) (Classical.propDecidable _) 1 0) ≤
      2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by convert hb2
  have h3' : geomPairTupleExpect m_s (fun cs => @ite ℝ (P₃ cs) (Classical.propDecidable _) 1 0) ≤
      (1 / 2 : ℝ) ^ B_skip := by convert hb3
  have h4' : geomPairTupleExpect m_s (fun cs => @ite ℝ (P₄ cs) (Classical.propDecidable _) 1 0) ≤
      (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
        (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
          c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) := by convert hb4
  have hlhs : geomPairTupleExpect m_s (fun cs => if whiteCount N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) =
      geomPairTupleExpect m_s (fun cs => @ite ℝ (whiteCount N t_s L₀ ξ cs < R_stage) (Classical.propDecidable _) 1 0) :=
    geomPairTupleExpect_congr_len m_s _ _ fun _ _ _ => by split_ifs <;> rfl
  rw [hlhs]
  exact le_trans hsum4 (add_le_add (add_le_add (add_le_add h1' h2') h3') h4')

/-- **Tao (2022), Proposition 7.3 (`jeo-prop` — Renewal process encounters many white points):**
    High-probability white-step count bound inside an epoch stage. -/
theorem tao_proposition_7_3
    {N t_s L₀ m_s k_s R_stage B_skip C_max S_log L₂ u_star K_ep B : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hR1 : 1 ≤ R_stage) (hB1 : 1 ≤ B_skip)
    (hL2_eq : L₂ = Nat.log 2 k_s + 2) (hL2_big : max 1000 kc710 ≤ L₂)
    (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_eq : K_ep = 4 + 4 * R_stage + B_skip)
    (hB_eq : B = 16 * K_ep * C_max * S_log)
    (hu_gt : 32 * K_ep < u_star ^ 2)
    (hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200)
    (hdev_thresh : (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100) :
    geomPairTupleExpect m_s
        (fun cs => if whiteCount N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) ≤
      (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) +
        2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) +
        (1 / 2 : ℝ) ^ B_skip +
        (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
          (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
            c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) :=
  stage_whiteCount_prob_bound hξ hkt hms_eq hk_big hR1 hB1 hL2_eq hL2_big hC_eq hS_eq
    hKep_eq hB_eq hu_gt hm_thresh hdev_thresh

private theorem pow_eight_le_two_pow {L : ℕ} (hL : 64 ≤ L) : L ^ 8 ≤ 2 ^ (L - 2) := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ L hL ih =>
    have h12 : 12 * (L + 1) ≤ 13 * L := by omega
    have hpow : (12 * (L + 1)) ^ 8 ≤ (13 * L) ^ 8 := Nat.pow_le_pow_left h12 8
    have h13 : (13 : ℕ) ^ 8 < 2 * 12 ^ 8 := by decide
    have hsub : L + 1 - 2 = (L - 2) + 1 := by omega
    have hstep : 12 ^ 8 * (L + 1) ^ 8 ≤ 12 ^ 8 * 2 ^ (L + 1 - 2) := by
      calc 12 ^ 8 * (L + 1) ^ 8 = (12 * (L + 1)) ^ 8 := by ring
        _ ≤ (13 * L) ^ 8 := hpow
        _ = 13 ^ 8 * L ^ 8 := by ring
        _ ≤ (2 * 12 ^ 8) * L ^ 8 := Nat.mul_le_mul_right _ h13.le
        _ ≤ (2 * 12 ^ 8) * 2 ^ (L - 2) := Nat.mul_le_mul_left _ ih
        _ = 12 ^ 8 * 2 ^ ((L - 2) + 1) := by rw [pow_succ']; ring
        _ = 12 ^ 8 * 2 ^ (L + 1 - 2) := by rw [hsub]
    exact Nat.le_of_mul_le_mul_left hstep (by decide)

private theorem stage_prob_rhs_le_inv_two_pow
    {m_s k_s L₂ R_stage B_skip C_max S_log K_ep P_exp t : ℕ}
    (hms_le : m_s ≤ k_s) (hk_lt : k_s < 2 ^ (Nat.log 2 k_s + 1))
    (hL2_eq : L₂ = Nat.log 2 k_s + 2) (hL2_big : 100000000 ≤ L₂)
    (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_L2 : K_ep ≤ L₂) (ht_B : t ≤ B_skip) (ht4_le : t ^ 4 ≤ L₂)
    (htP : 2 ^ (P_exp + 24 + Nat.ceil c1_710) + 4 * R_stage + 40 ≤ t) :
    (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) +
        2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) +
        (1 / 2 : ℝ) ^ B_skip +
        (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
          (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
            c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤
      (1 / 2 : ℝ) ^ (P_exp + 1) := by
  have hk_lt_2L2 : k_s < 2 ^ (L₂ - 1) := by
    have h1 : Nat.log 2 k_s + 1 = L₂ - 1 := by omega
    rw [← h1]; exact hk_lt
  have hms_lt : (m_s : ℝ) ≤ (2 : ℝ) ^ L₂ := by
    have h2 : 2 ^ (L₂ - 1) ≤ 2 ^ L₂ := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast le_trans hms_le (le_trans hk_lt_2L2.le h2)
  have ht_le_L2 : t ≤ L₂ := le_trans (Nat.le_self_pow (by decide) t) ht4_le
  have hPL2 : P_exp + 24 ≤ L₂ := by
    have h1 : P_exp + 24 ≤ P_exp + 24 + Nat.ceil c1_710 := Nat.le_add_right _ _
    have h2 : P_exp + 24 + Nat.ceil c1_710 < 2 ^ (P_exp + 24 + Nat.ceil c1_710) := Nat.lt_two_pow_self
    omega
  have ht1_bd : (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have h45 : (4 / 5 : ℝ) ^ C_max ≤ (1 / 2 : ℝ) ^ (2 * L₂) := by
      rw [hC_eq, show 8 * L₂ = 4 * (2 * L₂) by ring, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hm4 : (m_s : ℝ) * 4 ≤ (2 : ℝ) ^ (L₂ + 2) := by
      calc (m_s : ℝ) * 4 ≤ (2 : ℝ) ^ L₂ * 4 := mul_le_mul_of_nonneg_right hms_lt (by norm_num)
        _ = (2 : ℝ) ^ (L₂ + 2) := by rw [pow_add]; norm_num
    have hexp_gap : P_exp + 3 ≤ L₂ - 2 := by omega
    have h2eq : 2 * L₂ = (L₂ + 2) + (L₂ - 2) := by omega
    have hbd1 : (2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (2 * L₂) = (1 / 2 : ℝ) ^ (L₂ - 2) := by
      have hcancel : (2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (L₂ + 2) = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (2 * L₂)
          = (2 : ℝ) ^ (L₂ + 2) * ((1 / 2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (L₂ - 2)) := by
            rw [h2eq, pow_add]; ring
        _ = ((2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (L₂ + 2)) * (1 / 2 : ℝ) ^ (L₂ - 2) := by ring
        _ = (1 / 2 : ℝ) ^ (L₂ - 2) := by rw [hcancel, one_mul]
    calc (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) = ((m_s : ℝ) * 4) * (4 / 5 : ℝ) ^ C_max := by ring
      _ ≤ (2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (2 * L₂) := mul_le_mul hm4 h45 (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ (L₂ - 2) := hbd1
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_gap
  have hexp_half : Real.exp (-((L₂ : ℝ) ^ 2) / 800) ≤ (1 / 2 : ℝ) ^ (4 * L₂) := by
    have hL2_exp : 4 * (L₂ : ℝ) ≤ (L₂ : ℝ) ^ 2 / 800 := by
      have h3200 : (3200 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast (by omega : 3200 ≤ L₂)
      have hL0 : (0 : ℝ) ≤ (L₂ : ℝ) := by positivity
      nlinarith
    have h2exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hm1 : Real.exp (-1) ≤ 1 / 2 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2exp
    calc Real.exp (-((L₂ : ℝ) ^ 2) / 800) ≤ Real.exp (-(4 * (L₂ : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (((4 * L₂ : ℕ) : ℝ) * (-1)) := by push_cast; ring_nf
      _ = (Real.exp (-1)) ^ (4 * L₂) := Real.exp_nat_mul (-1) (4 * L₂)
      _ ≤ (1 / 2 : ℝ) ^ (4 * L₂) := pow_le_pow_left₀ (Real.exp_pos (-1)).le hm1 (4 * L₂)
  have ht2_bd : 2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have hm2 : 2 * (m_s : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * L₂ + 1) := by
      have hsq : (m_s : ℝ) ^ 2 ≤ ((2 : ℝ) ^ L₂) ^ 2 := pow_le_pow_left₀ (by positivity) hms_lt 2
      calc 2 * (m_s : ℝ) ^ 2 ≤ 2 * ((2 : ℝ) ^ L₂) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = (2 : ℝ) ^ (2 * L₂ + 1) := by rw [← pow_mul, mul_comm L₂ 2, pow_succ']
    have hexp_gap : P_exp + 3 ≤ 2 * L₂ - 1 := by omega
    have h4eq : 4 * L₂ = (2 * L₂ + 1) + (2 * L₂ - 1) := by omega
    have hbd1 : (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (4 * L₂) = (1 / 2 : ℝ) ^ (2 * L₂ - 1) := by
      have hcancel : (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (2 * L₂ + 1) = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (4 * L₂)
          = (2 : ℝ) ^ (2 * L₂ + 1) * ((1 / 2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (2 * L₂ - 1)) := by
            rw [h4eq, pow_add]; ring
        _ = ((2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (2 * L₂ + 1)) * (1 / 2 : ℝ) ^ (2 * L₂ - 1) := by ring
        _ = (1 / 2 : ℝ) ^ (2 * L₂ - 1) := by rw [hcancel, one_mul]
    calc 2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800)
        ≤ (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (4 * L₂) := mul_le_mul hm2 hexp_half (Real.exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) ^ (2 * L₂ - 1) := hbd1
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_gap
  have ht3_bd : (1 / 2 : ℝ) ^ B_skip ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have h1 : P_exp + 3 < 2 ^ (P_exp + 24 + Nat.ceil c1_710) :=
      lt_of_lt_of_le (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hc1_le_ceil : c1_710 ≤ (Nat.ceil c1_710 : ℝ) := Nat.le_ceil c1_710
  have hceil_pow : Nat.ceil c1_710 + 1 ≤ 2 ^ (Nat.ceil c1_710) := by
    have := Nat.lt_two_pow_self (n := Nat.ceil c1_710); omega
  have ht4a_bd : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) ≤
      (1 / 2 : ℝ) ^ (P_exp + 4) := by
    have hL2_r : (0 : ℝ) < L₂ := Nat.cast_pos.mpr (by omega)
    have hKep_r : (K_ep : ℝ) ≤ L₂ := by exact_mod_cast hKep_L2
    have hc1_nat_r : c1_710 ≤ ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hnum : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ))) ≤
        32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6 := by
      have hsq : (K_ep : ℝ) ^ 2 ≤ (L₂ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hKep_r 2
      have hC_r : (C_max : ℝ) = 8 * (L₂ : ℝ) := by rw [hC_eq]; push_cast; ring
      have hc1_pos := c1_710_pos
      rw [hC_r]
      calc (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (8 * (L₂ : ℝ))))
          ≤ (L₂ : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * ((L₂ : ℝ) * (8 * (L₂ : ℝ)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsq (by positivity))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1_nat_r (by norm_num)) (by positivity))
              (by positivity) (by positivity)
        _ = 32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6 := by ring
    have hS_r : (S_log : ℝ) = (L₂ : ℝ) ^ 14 := by rw [hS_eq]; push_cast; ring
    have hdiv : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) ≤
        32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) / (L₂ : ℝ) ^ 8 := by
      rw [show (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) =
          ((K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)))) / (S_log : ℝ) by ring,
        hS_r, div_le_div_iff₀ (pow_pos hL2_r 14) (pow_pos hL2_r 8)]
      calc _ ≤ (32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6) * (L₂ : ℝ) ^ 8 :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = 32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 14 := by ring
    have h2pow_L : (32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (P_exp + 4) ≤ (L₂ : ℝ) ^ 8 := by
      have h1 : 32 * (Nat.ceil c1_710 + 1) * 2 ^ (P_exp + 4) ≤ 2 ^ (P_exp + 24 + Nat.ceil c1_710) := by
        calc 32 * (Nat.ceil c1_710 + 1) * 2 ^ (P_exp + 4)
            ≤ 2 ^ 5 * 2 ^ (Nat.ceil c1_710) * 2 ^ (P_exp + 4) := by
              gcongr; decide
          _ = 2 ^ (P_exp + 9 + Nat.ceil c1_710) := by rw [← pow_add, ← pow_add]; congr 1; omega
          _ ≤ 2 ^ (P_exp + 24 + Nat.ceil c1_710) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (P_exp + 24 + Nat.ceil c1_710) ≤ L₂ := by
        have ha : 2 ^ (P_exp + 24 + Nat.ceil c1_710) ≤ t := by omega
        exact le_trans ha ht_le_L2
      have h3 : L₂ ≤ L₂ ^ 8 := Nat.le_self_pow (by decide) L₂
      exact_mod_cast le_trans h1 (le_trans h2 h3)
    have hdiv2 : 32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) / (L₂ : ℝ) ^ 8 ≤ (1 / 2 : ℝ) ^ (P_exp + 4) := by
      have hcancel : (2 : ℝ) ^ (P_exp + 4) * (1 / 2 : ℝ) ^ (P_exp + 4) = 1 := by rw [← mul_pow]; norm_num
      rw [div_le_iff₀ (pow_pos hL2_r 8)]
      calc 32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ)
          = (32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (P_exp + 4) * (1 / 2 : ℝ) ^ (P_exp + 4)) := by
            rw [hcancel, mul_one]
        _ = (32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (P_exp + 4)) * (1 / 2 : ℝ) ^ (P_exp + 4) := by ring
        _ ≤ (L₂ : ℝ) ^ 8 * (1 / 2 : ℝ) ^ (P_exp + 4) := mul_le_mul_of_nonneg_right h2pow_L (by positivity)
        _ = (1 / 2 : ℝ) ^ (P_exp + 4) * (L₂ : ℝ) ^ 8 := by ring
    exact le_trans hdiv hdiv2
  have ht4b_bd : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤
      (1 / 2 : ℝ) ^ (P_exp + 4) := by
    have hKL_le : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 ≤ (2 : ℝ) ^ L₂ := by
      have h1 : K_ep ^ 2 * L₂ ^ 2 ≤ L₂ ^ 4 := by
        have hsq : K_ep ^ 2 ≤ L₂ ^ 2 := Nat.pow_le_pow_left hKep_L2 2
        nlinarith [Nat.pow_le_pow_left (by omega : 10 ≤ L₂) 2]
      have h4_8 : L₂ ^ 4 ≤ L₂ ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
      have hpow := pow_eight_le_two_pow (by omega : 64 ≤ L₂)
      have h2m : 2 ^ (L₂ - 2) ≤ 2 ^ L₂ := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast le_trans (le_trans h1 h4_8) (le_trans hpow h2m)
    have hc1_2L2 : c1_710 ≤ (2 : ℝ) ^ L₂ := by
      have h1 : Nat.ceil c1_710 + 1 ≤ t := by
        have := Nat.lt_two_pow_self (n := P_exp + 24 + Nat.ceil c1_710)
        omega
      have h2 : Nat.ceil c1_710 + 1 ≤ 2 ^ L₂ :=
        le_trans h1 (le_trans ht_le_L2 (Nat.lt_two_pow_self.le))
      have h2r : ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L₂ := by exact_mod_cast h2
      push_cast at h2r; linarith
    have hexp_sq : Real.exp (-((L₂ : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ (5 * L₂) := by
      have hL_le : 5 * (L₂ : ℝ) ≤ (L₂ : ℝ) ^ 2 := by
        have : (5 : ℝ) ≤ L₂ := by exact_mod_cast (by omega : 5 ≤ L₂)
        nlinarith [show (0 : ℝ) ≤ L₂ by positivity]
      have h2exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hm1 : Real.exp (-1) ≤ 1 / 2 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2exp
      calc Real.exp (-((L₂ : ℝ) ^ 2)) ≤ Real.exp (-(5 * (L₂ : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-1)) ^ (5 * L₂) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ (1 / 2 : ℝ) ^ (5 * L₂) := pow_le_pow_left₀ (Real.exp_pos (-1)).le hm1 (5 * L₂)
    have h4L2_eq : 5 * L₂ = (4 * L₂) + L₂ := by omega
    have hbd_pow : (2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (5 * L₂) = (1 / 2 : ℝ) ^ L₂ := by
      have hcancel : (2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (4 * L₂) = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (5 * L₂)
          = (2 : ℝ) ^ (4 * L₂) * ((1 / 2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ L₂) := by rw [h4L2_eq, pow_add]
        _ = ((2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (4 * L₂)) * (1 / 2 : ℝ) ^ L₂ := by ring
        _ = (1 / 2 : ℝ) ^ L₂ := by rw [hcancel, one_mul]
    have hprod_2 : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * c1_710 * (2 : ℝ) ^ (2 * L₂) ≤ (2 : ℝ) ^ (4 * L₂) := by
      calc (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * c1_710 * (2 : ℝ) ^ (2 * L₂)
          ≤ (2 : ℝ) ^ L₂ * (2 : ℝ) ^ L₂ * (2 : ℝ) ^ (2 * L₂) := by
            have h1 := mul_le_mul hKL_le hc1_2L2 c1_710_pos.le (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 : ℝ) ^ (4 * L₂) := by rw [← pow_add, ← pow_add, show L₂ + L₂ + 2 * L₂ = 4 * L₂ by omega]
    calc (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)))
        = ((K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * c1_710 * (2 : ℝ) ^ (2 * L₂)) * Real.exp (-((L₂ : ℝ) ^ 2)) := by ring
      _ ≤ (2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (5 * L₂) := mul_le_mul hprod_2 hexp_sq (Real.exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) ^ L₂ := hbd_pow
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 4) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht4_bd :
      (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
          (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
            c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤
        (1 / 2 : ℝ) ^ (P_exp + 3) := by
    rw [mul_add]
    have hsum : (1 / 2 : ℝ) ^ (P_exp + 4) + (1 / 2 : ℝ) ^ (P_exp + 4) = (1 / 2 : ℝ) ^ (P_exp + 3) := by
      rw [show P_exp + 4 = (P_exp + 3) + 1 by omega, pow_succ']; norm_num; ring
    linarith
  have hsum_4 : 4 * ((1 / 2 : ℝ) ^ (P_exp + 3)) = (1 / 2 : ℝ) ^ (P_exp + 1) := by
    rw [show P_exp + 3 = (P_exp + 1) + 2 by omega, pow_add]; norm_num; ring
  linarith

theorem stage_whiteCount_le_inv_two_pow
    {N t_s L₀ m_s k_s R_stage P_exp : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hR1 : 1 ≤ R_stage)
    (ht_req : max (100 + kc710) (2 ^ (P_exp + 24 + Nat.ceil c1_710) + 4 * R_stage + 40) ≤
      Nat.sqrt (Nat.sqrt (Nat.log 2 k_s + 2))) :
    geomPairTupleExpect m_s
        (fun cs => if whiteCount N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ (P_exp + 1) := by
  let L₂ : ℕ := Nat.log 2 k_s + 2
  let t : ℕ := Nat.sqrt (Nat.sqrt L₂)
  let B_skip : ℕ := Nat.sqrt L₂
  let C_max : ℕ := 8 * L₂
  let S_log : ℕ := L₂ ^ 14
  let K_ep : ℕ := 4 + 4 * R_stage + B_skip
  let B : ℕ := 16 * K_ep * C_max * S_log
  let u_star : ℕ := 13 * t
  have ht100 : 100 + kc710 ≤ t := le_trans (le_max_left _ _) ht_req
  have htP : 2 ^ (P_exp + 24 + Nat.ceil c1_710) + 4 * R_stage + 40 ≤ t := le_trans (le_max_right _ _) ht_req
  have ht2_le : t ^ 2 ≤ B_skip := by simpa [t, B_skip, sq] using Nat.sqrt_le (Nat.sqrt L₂)
  have hBskip_le : B_skip ^ 2 ≤ L₂ := by simpa [B_skip, sq] using Nat.sqrt_le L₂
  have ht4_le : t ^ 4 ≤ L₂ := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ ≤ B_skip ^ 2 := Nat.pow_le_pow_left ht2_le 2
      _ ≤ L₂ := hBskip_le
  have hL2_100 : 100000000 ≤ L₂ := by have h1 : 100 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
  have hL2_kc : max 1000 kc710 ≤ L₂ := by
    have ht_L2 : t ≤ L₂ := le_trans (Nat.le_self_pow (by decide) t) ht4_le
    omega
  have hk_ne : k_s ≠ 0 := by intro hk0; subst hk0; simp [L₂] at hL2_100
  have h2pow_k : 2 ^ (L₂ - 2) ≤ k_s := by change 2 ^ Nat.log 2 k_s ≤ k_s; exact Nat.pow_log_le_self 2 hk_ne
  have hpow8_k : L₂ ^ 8 ≤ k_s := le_trans (pow_eight_le_two_pow (by omega)) h2pow_k
  have hk_big : 20000 ≤ k_s := by have h1 : 100 ^ 8 ≤ L₂ ^ 8 := Nat.pow_le_pow_left (by omega) 8; omega
  have hL2_hi : L₂ ≤ 16 * t ^ 4 := by
    have hlt1 : B_skip < (t + 1) ^ 2 := by simpa [t, B_skip, sq] using Nat.lt_succ_sqrt (Nat.sqrt L₂)
    have hlt2 : L₂ < (B_skip + 1) ^ 2 := by simpa [B_skip, sq] using Nat.lt_succ_sqrt L₂
    have hbt : B_skip + 1 ≤ (2 * t) ^ 2 := le_trans hlt1 (Nat.pow_le_pow_left (by omega) 2)
    have hL : L₂ ≤ ((2 * t) ^ 2) ^ 2 := le_trans hlt2.le (Nat.pow_le_pow_left hbt 2)
    linarith [show ((2 * t) ^ 2) ^ 2 = 16 * t ^ 4 by ring]
  have hL2_t8 : L₂ ≤ t ^ 8 := by
    have h16 : 16 ≤ t ^ 4 := by have h1 : 2 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
    calc L₂ ≤ 16 * t ^ 4 := hL2_hi
      _ ≤ t ^ 4 * t ^ 4 := Nat.mul_le_mul_right _ h16
      _ = t ^ 8 := by ring
  have hBskip_4t2 : B_skip ≤ 4 * t ^ 2 := by
    have hlt1 : B_skip < (t + 1) ^ 2 := by simpa [t, B_skip, sq] using Nat.lt_succ_sqrt (Nat.sqrt L₂)
    have hsq : (t + 1) ^ 2 ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
    omega
  have hKep_5t2 : K_ep ≤ 5 * t ^ 2 := by
    have hpow24 : 4 ≤ 2 ^ (P_exp + 24 + Nat.ceil c1_710) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    have h4R : 4 + 4 * R_stage ≤ t := by omega
    have htt2 : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
    change 4 + 4 * R_stage + B_skip ≤ 5 * t ^ 2
    omega
  have hu_gt : 32 * K_ep < u_star ^ 2 := by
    have hu2 : u_star ^ 2 = 169 * t ^ 2 := by dsimp [u_star]; ring
    have h1 : 1 ≤ t ^ 2 := by nlinarith
    omega
  have hKep_L2 : K_ep ≤ L₂ := by
    have h5t2 : 5 * t ^ 2 ≤ t ^ 4 := by nlinarith
    omega
  have hB_le : B ≤ t ^ 136 := by
    have hB1 : B ≤ 128 * L₂ ^ 16 := by
      dsimp [B, C_max, S_log]
      calc 16 * K_ep * (8 * L₂) * L₂ ^ 14 = 128 * K_ep * L₂ ^ 15 := by ring
        _ ≤ 128 * L₂ * L₂ ^ 15 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 128 hKep_L2)
        _ = 128 * L₂ ^ 16 := by ring
    have hB2 : 128 * L₂ ^ 16 ≤ L₂ ^ 17 := by
      calc 128 * L₂ ^ 16 ≤ L₂ * L₂ ^ 16 := Nat.mul_le_mul_right _ (by omega)
        _ = L₂ ^ 17 := by ring
    calc B ≤ L₂ ^ 17 := le_trans hB1 hB2
      _ ≤ (t ^ 8) ^ 17 := Nat.pow_le_pow_left hL2_t8 17
      _ = t ^ 136 := by ring
  have hB1 : 1 ≤ B := by
    have hK1 : 1 ≤ K_ep := by omega
    have hC1 : 1 ≤ C_max := by omega
    have hS1 : 1 ≤ S_log := Nat.one_le_pow 14 L₂ (by omega)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK1) hC1) hS1
  have hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200 := by
    have htree : treeThresh B u_star ^ 2 ≤ t ^ (3808 * t) := by
      dsimp [treeThresh, u_star]
      have h1 : B ^ (13 * t + 1) ≤ B ^ (14 * t) := Nat.pow_le_pow_right hB1 (by omega)
      calc (B ^ (13 * t + 1)) ^ 2 ≤ (B ^ (14 * t)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = B ^ (28 * t) := by ring
        _ ≤ (t ^ 136) ^ (28 * t) := Nat.pow_le_pow_left hB_le (28 * t)
        _ = t ^ (3808 * t) := by ring
    have hKep_t3 : K_ep ≤ t ^ 3 := by
      calc K_ep ≤ 5 * t ^ 2 := hKep_5t2
        _ ≤ t * t ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = t ^ 3 := by ring
    have hprod_le : K_ep * (treeThresh B u_star ^ 2 + 1) ≤ t ^ (3816 * t) := by
      have h1 : 1 ≤ t ^ (3808 * t) := Nat.one_le_pow _ t (by omega)
      have h2 : treeThresh B u_star ^ 2 + 1 ≤ 2 * t ^ (3808 * t) := by omega
      have h3 : 2 * t ^ (3808 * t) ≤ t * t ^ (3808 * t) := Nat.mul_le_mul_right _ (by omega)
      calc K_ep * (treeThresh B u_star ^ 2 + 1) ≤ t ^ 3 * (t * t ^ (3808 * t)) := Nat.mul_le_mul hKep_t3 (le_trans h2 h3)
        _ = t ^ (3808 * t + 4) := by ring
        _ ≤ t ^ (3816 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have ht_2pow : t ≤ 2 ^ t := (Nat.lt_two_pow_self (n := t)).le
    have hpow_2 : t ^ (3816 * t) ≤ 2 ^ (3816 * t ^ 2) := by
      calc t ^ (3816 * t) ≤ (2 ^ t) ^ (3816 * t) := Nat.pow_le_pow_left ht_2pow (3816 * t)
        _ = 2 ^ (3816 * t ^ 2) := by ring
    have hexp_le : 3816 * t ^ 2 + 20 ≤ L₂ - 2 := by
      have h1 : 3816 * t ^ 2 + 22 ≤ t ^ 4 := by nlinarith
      omega
    have h2pow_mul : 2 ^ 20 * 2 ^ (3816 * t ^ 2) ≤ k_s := by
      rw [← pow_add, show 20 + 3816 * t ^ 2 = 3816 * t ^ 2 + 20 by omega]
      exact le_trans (Nat.pow_le_pow_right (by decide) hexp_le) h2pow_k
    have hmul_k : 2 ^ 20 * (K_ep * (treeThresh B u_star ^ 2 + 1)) ≤ k_s :=
      le_trans (Nat.mul_le_mul_left _ (le_trans hprod_le hpow_2)) h2pow_mul
    omega
  have hdev_thresh :
      (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100 := by
    have hsq_nat : 200 * (Nat.sqrt m_s * L₂) ≤ k_s := by
      have hm_le_k : m_s ≤ k_s := by omega
      have hms_sq : (Nat.sqrt m_s) ^ 2 ≤ k_s := le_trans (by simpa [sq] using Nat.sqrt_le m_s) hm_le_k
      have h4L2 : 40000 * L₂ ^ 2 ≤ k_s := by
        have h1 : 40000 * L₂ ^ 2 ≤ L₂ ^ 8 := by
          have hL40 : 40000 ≤ L₂ ^ 6 := by have ha : 100 ^ 6 ≤ L₂ ^ 6 := Nat.pow_le_pow_left (by omega) 6; omega
          calc 40000 * L₂ ^ 2 ≤ L₂ ^ 6 * L₂ ^ 2 := Nat.mul_le_mul_right _ hL40
            _ = L₂ ^ 8 := by ring
        exact le_trans h1 hpow8_k
      have hsq : (200 * (Nat.sqrt m_s * L₂)) ^ 2 ≤ k_s ^ 2 := by
        calc (200 * (Nat.sqrt m_s * L₂)) ^ 2 = (Nat.sqrt m_s) ^ 2 * (40000 * L₂ ^ 2) := by ring
          _ ≤ k_s * k_s := Nat.mul_le_mul hms_sq h4L2
          _ = k_s ^ 2 := by ring
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
    have hc_nat : 200 * ((C_max + 4) * L₂ ^ 3) ≤ k_s := by
      have h1 : 200 * ((C_max + 4) * L₂ ^ 3) ≤ 2400 * L₂ ^ 4 := by
        have hC : C_max + 4 ≤ 12 * L₂ := by dsimp [C_max]; omega
        calc 200 * ((C_max + 4) * L₂ ^ 3) ≤ 200 * ((12 * L₂) * L₂ ^ 3) :=
              Nat.mul_le_mul_left 200 (Nat.mul_le_mul_right _ hC)
          _ = 2400 * L₂ ^ 4 := by ring
      have h2 : 2400 * L₂ ^ 4 ≤ L₂ ^ 8 := by
        have ha : 2400 ≤ L₂ ^ 4 := by have hb : 100 ^ 4 ≤ L₂ ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
        calc 2400 * L₂ ^ 4 ≤ L₂ ^ 4 * L₂ ^ 4 := Nat.mul_le_mul_right _ ha
          _ = L₂ ^ 8 := by ring
      exact le_trans (le_trans h1 h2) hpow8_k
    have hsq_r : (200 : ℝ) * ((Nat.sqrt m_s : ℝ) * (L₂ : ℝ)) ≤ (k_s : ℝ) := by exact_mod_cast hsq_nat
    have hc_r : (200 : ℝ) * ((C_max + 4 : ℝ) * (L₂ : ℝ) ^ 3) ≤ (k_s : ℝ) := by exact_mod_cast hc_nat
    linarith
  have hmain := stage_whiteCount_prob_bound (L₀ := L₀) hξ hkt hms_eq hk_big hR1
    (Nat.sqrt_pos.mpr (by omega)) rfl hL2_kc rfl rfl rfl rfl hu_gt hm_thresh hdev_thresh
  have hlt_log : k_s < 2 ^ (Nat.log 2 k_s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k_s
  have ht_B : t ≤ B_skip := le_trans (Nat.le_self_pow (by decide) t) ht2_le
  have hrhs := stage_prob_rhs_le_inv_two_pow (m_s := m_s) (k_s := k_s) (L₂ := L₂)
    (R_stage := R_stage) (B_skip := B_skip) (C_max := C_max)
    (S_log := S_log) (K_ep := K_ep) (P_exp := P_exp) (t := t)
    (by omega) hlt_log rfl hL2_100 rfl rfl hKep_L2 ht_B ht4_le htP
  exact le_trans hmain hrhs

def stageK (N : ℕ) : ℕ → ℕ
  | 0 => N
  | s + 1 => stageK N s - 2 * ((99 * stageK N s) / 200)

def stageM (N s : ℕ) : ℕ := (99 * stageK N s) / 200

def stageT (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => stageT N s + 2 * stageM N s

def stageSumM (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => stageSumM N s + stageM N s

private theorem stageT_eq_two_mul_stageSumM (N s : ℕ) : stageT N s = 2 * stageSumM N s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [stageT, stageSumM]; omega

private theorem stageT_add_stageK (N s : ℕ) : stageT N s + stageK N s = N := by
  induction s with
  | zero => simp [stageT, stageK]
  | succ s ih =>
    simp only [stageT, stageK, stageM]
    have h2m : 2 * ((99 * stageK N s) / 200) ≤ stageK N s := by omega
    omega

private theorem stageK_two_dvd (J s : ℕ) : 2 ∣ stageK (2 * J) s := by
  induction s with
  | zero => simp [stageK]
  | succ s ih =>
    rcases ih with ⟨r, hr⟩
    simp only [stageK]
    rw [hr]
    exact ⟨r - (99 * (2 * r)) / 200, by omega⟩

private theorem N_le_hundred_pow_mul_stageK (N s : ℕ) : N ≤ 100 ^ s * stageK N s := by
  induction s with
  | zero => simp [stageK]
  | succ s ih =>
    have hstep : stageK N s ≤ 100 * stageK N (s + 1) := by
      simp only [stageK]
      have h100 : 100 * (2 * ((99 * stageK N s) / 200)) ≤ 99 * stageK N s := by omega
      omega
    calc N ≤ 100 ^ s * stageK N s := ih
      _ ≤ 100 ^ s * (100 * stageK N (s + 1)) := Nat.mul_le_mul_left _ hstep
      _ = 100 ^ (s + 1) * stageK N (s + 1) := by ring

def taoQSup (n : ℕ) (ξ : ZMod (3 ^ n)) (J r : ℕ) : ℝ :=
  sSup (Set.range (taoQ n ξ J r))

def taoQMon (n : ℕ) (ξ : ZMod (3 ^ n)) (J q m : ℕ) : ℝ :=
  taoQSup n ξ J (stageK (2 * J) (q - m) / 2)

private theorem taoQSup_nonneg (n : ℕ) (ξ : ZMod (3 ^ n)) (J r : ℕ) :
    0 ≤ taoQSup n ξ J r := by
  have hbdd : BddAbove (Set.range (taoQ n ξ J r)) :=
    ⟨1, fun _ ⟨l', hl'⟩ => hl' ▸ (taoQ_bounds n ξ J r l').2⟩
  exact le_trans (taoQ_bounds n ξ J r 0).1 (le_csSup hbdd ⟨0, rfl⟩)

/-- **Tao (2022), Proposition 7.8 ("Monotonicity"):**
    Across dyadic scales above the quantitative stage threshold (via `stopAt` / Lemma 7.7,
    Lemma 7.9, and Lemma 7.10), `taoQMon n ξ J q m` is exponentially contracting and hence
    monotone nonincreasing in `m`: `taoQMon n ξ J q m ≤ taoQMon n ξ J q (m - 1)`. -/
theorem tao_proposition_7_8_mono
    {n J A R_stage q m : ℕ} {ξ : ZMod (3 ^ n)}
    (hJn : n = 2 * J) (hξ : ¬ 3 ∣ ξ.val) (hR1 : 1 ≤ R_stage)
    (hwb : whiteBeta ^ R_stage ≤ (1 / 2 : ℝ) ^ (32 * A + 33))
    (hm1 : 1 ≤ m) (hmq : m ≤ q)
    (hreq : max (100 + kc710) (2 ^ (32 * A + 56 + Nat.ceil c1_710) + 4 * R_stage + 40) ≤
      Nat.sqrt (Nat.sqrt (Nat.log 2 (stageK (2 * J) (q - m)) + 2))) :
    taoQMon n ξ J q m ≤ (1 / 2 : ℝ) ^ (32 * A + 32) * taoQMon n ξ J q (m - 1) ∧
      taoQMon n ξ J q m ≤ taoQMon n ξ J q (m - 1) := by
  set idx := q - m
  have hidx_succ : q - (m - 1) = idx + 1 := by omega
  set k_s := stageK (2 * J) idx
  set m_s := stageM (2 * J) idx
  set r := k_s / 2
  have hk_even : 2 * r = k_s := by
    have := stageK_two_dvd J idx
    omega
  have hm_eq : m_s = (99 * k_s) / 200 := rfl
  have h2m_le_k : 2 * m_s ≤ k_s := by rw [hm_eq]; omega
  have hms_le_r : m_s ≤ r := by omega
  have hk_le_2J : k_s ≤ 2 * J := by
    have := stageT_add_stageK (2 * J) idx
    omega
  have hrJ : r ≤ J := by omega
  have hr_next : r - m_s = stageK (2 * J) (idx + 1) / 2 := by
    change k_s / 2 - m_s = (k_s - 2 * m_s) / 2
    omega
  have hpt : ∀ l : ℕ, taoQ n ξ J r l ≤
      (1 / 2 : ℝ) ^ (32 * A + 32) * taoQSup n ξ J (r - m_s) := by
    intro l
    have htail := taoQ_le_pair_expect_tail n J m_s r l R_stage hms_le_r hrJ (by omega) ξ
    let M : ℝ := taoQSup n ξ J (r - m_s)
    have hM0 : 0 ≤ M := taoQSup_nonneg n ξ J (r - m_s)
    have hcongr_const :
        geomPairTupleExpect m_s (fun cs =>
            if whiteCount n (2 * (J - r)) l ξ cs < R_stage then M else 0) =
          M * geomPairTupleExpect m_s (fun cs =>
            if whiteCount n (2 * (J - r)) l ξ cs < R_stage then (1 : ℝ) else 0) := by
      have hfn : (fun cs : List ℕ =>
            if whiteCount n (2 * (J - r)) l ξ cs < R_stage then M else 0) =
          fun cs => M * (if whiteCount n (2 * (J - r)) l ξ cs < R_stage then (1 : ℝ) else 0) := by
        ext cs; split_ifs <;> ring
      rw [hfn, geomPairTupleExpect_mul_const]
    have hts : 2 * (J - r) + k_s = n := by omega
    have hwc_shift : ∀ cs : List ℕ,
        whiteCount n (2 * (J - r)) l ξ cs =
          whiteCount n (2 * (J - r)) 0 (ξ * (halfMod3Pow n) ^ l) cs := fun cs => by
      simpa using whiteCount_shift_L n (2 * (J - r)) l 0 ξ cs
    have hks_pos : 0 < k_s := by
      by_contra h0
      have hks0 : k_s = 0 := by omega
      have h100 : 100 ≤ Nat.sqrt (Nat.sqrt (Nat.log 2 k_s + 2)) :=
        le_trans (by omega : 100 ≤ 100 + kc710) (le_trans (le_max_left _ _) hreq)
      rw [hks0] at h100
      rw [Nat.log_zero_right] at h100
      have hsq_le2 : Nat.sqrt (Nat.sqrt (0 + 2)) ≤ 2 :=
        le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)
      omega
    have hn1 : 1 ≤ n := by omega
    have hξ' : ¬ 3 ∣ (ξ * (halfMod3Pow n) ^ l).val := not_three_dvd_mul_halfMod3Pow hn1 hξ
    have hst := stage_whiteCount_le_inv_two_pow (L₀ := 0) (P_exp := 32 * A + 32) hξ'
      hts hm_eq hR1 (by simpa [Nat.add_assoc] using hreq)
    have hwc_eq :
        geomPairTupleExpect m_s (fun cs =>
            if whiteCount n (2 * (J - r)) l ξ cs < R_stage then (1 : ℝ) else 0) =
          geomPairTupleExpect m_s (fun cs =>
            if whiteCount n (2 * (J - r)) 0 (ξ * (halfMod3Pow n) ^ l) cs < R_stage then (1 : ℝ) else 0) :=
      geomPairTupleExpect_congr_len m_s _ _ fun cs _ _ => by simp only [hwc_shift cs]
    rw [hwc_eq] at hcongr_const
    have hterm2 : geomPairTupleExpect m_s (fun cs =>
          if whiteCount n (2 * (J - r)) l ξ cs < R_stage then M else 0) ≤
        M * (1 / 2 : ℝ) ^ (32 * A + 33) := by
      rw [hcongr_const]
      exact mul_le_mul_of_nonneg_left hst hM0
    have hterm1 : whiteBeta ^ R_stage * M ≤ (1 / 2 : ℝ) ^ (32 * A + 33) * M :=
      mul_le_mul_of_nonneg_right hwb hM0
    have hcomb : taoQ n ξ J r l ≤ ((1 / 2 : ℝ) ^ (32 * A + 33) + (1 / 2 : ℝ) ^ (32 * A + 33)) * M := by
      have hsum : whiteBeta ^ R_stage * M + M * (1 / 2 : ℝ) ^ (32 * A + 33) =
          (whiteBeta ^ R_stage + (1 / 2 : ℝ) ^ (32 * A + 33)) * M := by ring
      have hsub1 := le_trans htail (add_le_add hterm1 hterm2)
      linarith
    have hhalf2 : (1 / 2 : ℝ) ^ (32 * A + 33) + (1 / 2 : ℝ) ^ (32 * A + 33) =
        (1 / 2 : ℝ) ^ (32 * A + 32) := by
      rw [show 32 * A + 33 = (32 * A + 32) + 1 by omega, pow_succ']; ring
    rw [hhalf2] at hcomb
    exact hcomb
  have hsup : taoQSup n ξ J r ≤ (1 / 2 : ℝ) ^ (32 * A + 32) * taoQSup n ξ J (r - m_s) := by
    dsimp [taoQSup]
    exact csSup_le (Set.range_nonempty _) fun _ ⟨l, hl⟩ => hl ▸ hpt l
  have hm_eq_mon : taoQMon n ξ J q m = taoQSup n ξ J r := rfl
  have hm1_eq_mon : taoQMon n ξ J q (m - 1) = taoQSup n ξ J (r - m_s) := by
    dsimp [taoQMon]; rw [hidx_succ, ← hr_next]
  rw [hm_eq_mon, hm1_eq_mon]
  have hpow1 : (1 / 2 : ℝ) ^ (32 * A + 32) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hM_nn : 0 ≤ taoQSup n ξ J (r - m_s) := taoQSup_nonneg n ξ J (r - m_s)
  exact ⟨hsup, le_trans hsup (mul_le_of_le_one_left hM_nn hpow1)⟩

private theorem stage_nat_exponent_ineq {A P_exp q g E_low : ℕ}
    (hP : P_exp = 32 * A + 32)
    (hE : E_low ≤ 16 * A * (q + 1)) (h4g : 4 * g ≤ q) (hq : 4 ≤ q) :
    E_low + g ≤ P_exp * (q - g) := by
  have hg_lt : g ≤ q + 1 := by omega
  have h2qm : q + 1 ≤ 2 * (q - g) := by omega
  have h1 : E_low + g ≤ (16 * A + 1) * (q + 1) := by nlinarith
  have h2 : (16 * A + 1) * (q + 1) ≤ 16 * (A + 1) * (q + 1) := by nlinarith
  have h3 : 16 * (A + 1) * (q + 1) ≤ P_exp * (q - g) := by
    have hP_eq : P_exp = 16 * (A + 1) * 2 := by omega
    calc 16 * (A + 1) * (q + 1) ≤ 16 * (A + 1) * (2 * (q - g)) := Nat.mul_le_mul_left (16 * (A + 1)) h2qm
      _ = P_exp * (q - g) := by rw [hP_eq]; ring
  exact le_trans (le_trans h1 h2) h3

private theorem stage_nat_kr_ineq {A K1 R_stage q E_low : ℕ}
    (hR : R_stage = 128 * K1 * (A + 1) + 1)
    (hE : E_low ≤ 16 * A * (q + 1)) (hq : 4 ≤ q) :
    K1 * E_low ≤ ((q + 1) / 4) * R_stage := by
  have hq8 : q + 1 ≤ 8 * ((q + 1) / 4) := by omega
  calc K1 * E_low ≤ K1 * (16 * A * (q + 1)) := Nat.mul_le_mul_left K1 hE
    _ ≤ K1 * (16 * A * (8 * ((q + 1) / 4))) := Nat.mul_le_mul_left K1 (Nat.mul_le_mul_left (16 * A) hq8)
    _ = ((q + 1) / 4) * (128 * K1 * A) := by ring
    _ ≤ ((q + 1) / 4) * R_stage := by
        refine Nat.mul_le_mul_left ((q + 1) / 4) ?_
        have : 128 * K1 * A ≤ 128 * K1 * (A + 1) + 1 := by nlinarith
        omega

def stageFactor (N s L : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) (cs_s : List ℕ) : ℝ :=
  if whiteCount N (stageT N s) L ξ cs_s < R_stage then W else 1 / 2

def stageProd (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) : ℕ → List ℕ → ℝ
  | 0, _ => 1
  | s + 1, cs =>
      stageProd N ξ R_stage W s (cs.take (stageSumM N s)) *
        stageFactor N s ((cs.take (stageSumM N s)).sum) ξ R_stage W (cs.drop (stageSumM N s))

def stageGoodCount (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | s + 1, cs =>
      stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) +
        (if R_stage ≤ whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
            (cs.drop (stageSumM N s)) then 1 else 0)

private theorem stageGoodCount_le (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage s : ℕ) (cs : List ℕ) :
    stageGoodCount N ξ R_stage s cs ≤ s := by
  induction s generalizing cs with
  | zero => exact le_rfl
  | succ s ih =>
    simp only [stageGoodCount]
    have h1 := ih (cs.take (stageSumM N s))
    split_ifs <;> omega

private theorem stageGoodCount_mul_R_le_whiteCount (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage s : ℕ)
    (cs : List ℕ) (hlen : stageSumM N s ≤ cs.length) :
    stageGoodCount N ξ R_stage s cs * R_stage ≤ whiteCount N 0 0 ξ cs := by
  induction s generalizing cs with
  | zero => simp [stageGoodCount]
  | succ s ih =>
    have hsm_le : stageSumM N s ≤ stageSumM N (s + 1) := by simp [stageSumM]
    have hs_len : stageSumM N s ≤ (cs.take (stageSumM N s)).length := by simp; omega
    have ih' := ih (cs.take (stageSumM N s)) hs_len
    have hp_len : (cs.take (stageSumM N s)).length = stageSumM N s := by simp; omega
    have hsplit : whiteCount N 0 0 ξ cs =
        whiteCount N 0 0 ξ (cs.take (stageSumM N s)) +
          whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ (cs.drop (stageSumM N s)) := by
      conv_lhs => rw [← List.take_append_drop (stageSumM N s) cs]
      rw [whiteCount_append, hp_len, zero_add, zero_add, stageT_eq_two_mul_stageSumM]
    rw [hsplit]
    simp only [stageGoodCount]
    split_ifs with hR
    · calc (stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) + 1) * R_stage
          = stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) * R_stage + R_stage := by ring
        _ ≤ whiteCount N 0 0 ξ (cs.take (stageSumM N s)) +
              whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ (cs.drop (stageSumM N s)) :=
            Nat.add_le_add ih' hR
    · calc (stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) + 0) * R_stage
          = stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) * R_stage := by ring
        _ ≤ whiteCount N 0 0 ξ (cs.take (stageSumM N s)) +
              whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ (cs.drop (stageSumM N s)) :=
            le_trans ih' (Nat.le_add_right _ _)

private theorem stageProd_eq_pow (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) (s : ℕ)
    (cs : List ℕ) :
    stageProd N ξ R_stage W s cs =
      W ^ (s - stageGoodCount N ξ R_stage s cs) *
        (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs) := by
  induction s generalizing cs with
  | zero => simp [stageProd, stageGoodCount]
  | succ s ih =>
    simp only [stageProd, stageGoodCount, stageFactor]
    rw [ih (cs.take (stageSumM N s))]
    set g := stageGoodCount N ξ R_stage s (cs.take (stageSumM N s))
    have hg_le : g ≤ s := stageGoodCount_le N ξ R_stage s (cs.take (stageSumM N s))
    by_cases hR : R_stage ≤ whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
        (cs.drop (stageSumM N s))
    · have hnot : ¬ whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
          (cs.drop (stageSumM N s)) < R_stage := by omega
      simp only [hR, hnot, ↓reduceIte]
      rw [show (s + 1) - (g + 1) = s - g by omega, pow_succ]
      ring
    · have hlt : whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
          (cs.drop (stageSumM N s)) < R_stage := by omega
      simp only [hR, hlt, ↓reduceIte, add_zero]
      rw [show (s + 1) - g = (s - g) + 1 by omega, pow_succ]
      ring

private theorem stageProd_bounds (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) (hW1 : 1 ≤ W)
    (s : ℕ) (cs : List ℕ) :
    0 ≤ stageProd N ξ R_stage W s cs ∧ stageProd N ξ R_stage W s cs ≤ W ^ s := by
  rw [stageProd_eq_pow]
  have h1 : 0 ≤ W ^ (s - stageGoodCount N ξ R_stage s cs) := pow_nonneg (by linarith) _
  have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs) := by positivity
  refine ⟨mul_nonneg h1 h2, ?_⟩
  have ha : W ^ (s - stageGoodCount N ξ R_stage s cs) ≤ W ^ s := pow_le_pow_right₀ hW1 (Nat.sub_le s _)
  have hb : (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc W ^ (s - stageGoodCount N ξ R_stage s cs) * (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs)
      ≤ W ^ s * 1 := mul_le_mul ha hb h2 (pow_nonneg (by linarith) s)
    _ = W ^ s := mul_one _

private theorem stageProd_expect_le_one
    {N R_stage P_exp q : ℕ} {ξ : ZMod (3 ^ N)} (hN1 : 1 ≤ N) (hξ : ¬ 3 ∣ ξ.val)
    (hR1 : 1 ≤ R_stage)
    (hq : ∀ s < q, max (100 + kc710) (2 ^ (P_exp + 24 + Nat.ceil c1_710) + 4 * R_stage + 40) ≤
      Nat.sqrt (Nat.sqrt (Nat.log 2 (stageK N s) + 2))) :
    geomPairTupleExpect (stageSumM N q) (stageProd N ξ R_stage ((2 : ℝ) ^ P_exp) q) ≤ 1 := by
  let W : ℝ := (2 : ℝ) ^ P_exp
  have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
  induction q with
  | zero => simp only [stageSumM, stageProd, geomPairTupleExpect]; exact le_rfl
  | succ q ih =>
    have ih' := ih fun s hs => hq s (Nat.lt_succ_of_lt hs)
    have hlast := hq q (Nat.lt_succ_self q)
    simp only [stageSumM]
    have heq :
        geomPairTupleExpect (stageSumM N q + stageM N q) (stageProd N ξ R_stage W (q + 1)) =
          geomPairTupleExpect (stageSumM N q + stageM N q) (fun cs =>
            stageProd N ξ R_stage W q (cs.take (stageSumM N q)) *
              stageFactor N q ((cs.take (stageSumM N q)).sum) ξ R_stage W
                (cs.drop (stageSumM N q))) := rfl
    rw [heq]
    have happ := geomPairTupleExpect_append_nonneg_mul (stageSumM N q) (stageM N q)
      (W ^ q) W 1 (stageProd N ξ R_stage W q)
      (fun cs₁ cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂)
      (fun cs₁ _ _ => stageProd_bounds N ξ R_stage W hW1 q cs₁)
      (fun cs₁ cs₂ _ _ _ _ => by dsimp only [stageFactor]; split_ifs <;> constructor <;> linarith)
      (fun cs₁ _ _ => by
        have hwhite_shift : ∀ cs₂ : List ℕ,
            whiteCount N (stageT N q) cs₁.sum ξ cs₂ =
              whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ := fun cs₂ => by
          simpa using whiteCount_shift_L N (stageT N q) cs₁.sum 0 ξ cs₂
        have hξ' : ¬ 3 ∣ (ξ * (halfMod3Pow N) ^ cs₁.sum).val := not_three_dvd_mul_halfMod3Pow hN1 hξ
        have hst := stage_whiteCount_le_inv_two_pow (L₀ := 0) hξ' (stageT_add_stageK N q) rfl hR1 hlast
        have hrewrite :
            geomPairTupleExpect (stageM N q) (fun cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂) =
              1 / 2 + (W - 1 / 2) * geomPairTupleExpect (stageM N q) (fun cs₂ =>
                if whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage
                then (1 : ℝ) else 0) := by
          have hcon :
              geomPairTupleExpect (stageM N q) (fun cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂) =
                geomPairTupleExpect (stageM N q) (fun cs₂ =>
                  1 / 2 + (W - 1 / 2) * (if whiteCount N (stageT N q) 0
                    (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage then (1 : ℝ) else 0)) := by
            refine geomPairTupleExpect_congr_len (stageM N q) _ _ fun cs₂ _ _ => ?_
            dsimp only [stageFactor]; rw [hwhite_shift cs₂]; split_ifs <;> ring
          rw [hcon]
          have hadd := geomPairTupleExpect_add_of_bd (stageM N q) W
            (fun _ => (1 / 2 : ℝ))
            (fun cs₂ => (W - 1 / 2) * (if whiteCount N (stageT N q) 0
              (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage then (1 : ℝ) else 0))
            (fun _ _ _ => ⟨by norm_num, by linarith⟩)
            (fun _ _ _ => by split_ifs <;> constructor <;> linarith)
          rw [hadd, geomPairTupleExpect_const (stageM N q) (1 / 2), geomPairTupleExpect_mul_const]
        rw [hrewrite]
        have hW_sub : 0 ≤ W - 1 / 2 := by linarith
        have hmul_le :
            (W - 1 / 2) * geomPairTupleExpect (stageM N q) (fun cs₂ =>
              if whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage
              then (1 : ℝ) else 0) ≤ (W - 1 / 2) * (1 / 2 : ℝ) ^ (P_exp + 1) :=
          mul_le_mul_of_nonneg_left hst hW_sub
        have hW_half : (W - 1 / 2) * (1 / 2 : ℝ) ^ (P_exp + 1) ≤ 1 / 2 := by
          have hW_eq : W * (1 / 2 : ℝ) ^ (P_exp + 1) = 1 / 2 := by
            dsimp [W]; rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
          nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (P_exp + 1) by positivity]
        linarith)
      (by norm_num)
    exact le_trans happ (by linarith)

/-- **Tao (2022), Proposition 7.1 (`key` — Paired geometric upper bound):**
    Bounds `‖syracIterShiftChar‖` by `whiteBeta ^ R` plus the probability of fewer than `R` white steps. -/
theorem tao_proposition_7_1 (n t L m rem R : ℕ) (htm : t + 2 * m ≤ n) (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftChar n t L (2 * m + rem) ξ‖ ≤
      whiteBeta ^ R +
        geomPairTupleExpect m (fun cs => if whiteCount n t L ξ cs < R then 1 else 0) :=
  norm_syracIterChar_shift_le_pair_expect n t L m rem R htm ξ

private theorem geomTupleExpect_const_c (m : ℕ) (c : ℂ) :
    geomTupleExpect m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [geomTupleExpect]
    simp_rw [ih]
    unfold geomExpect
    have hmul : (fun r : ℕ => (1 / 2 : ℂ) ^ (r + 1) * c) =
        fun r : ℕ => c * (1 / 2 : ℂ) ^ (r + 1) := by funext r; ring
    rw [hmul, tsum_mul_left]
    have hsum_real : (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1)) = 1 := by
      have hsh : (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1)) = fun r => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
        funext r; rw [pow_succ']
      rw [hsh, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hsum_c : (∑' r : ℕ, (1 / 2 : ℂ) ^ (r + 1)) = 1 := by
      have hcm : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
      have hc : (fun r : ℕ => (((1 / 2 : ℝ) ^ (r + 1) : ℝ) : ℂ)) = fun r => (1 / 2 : ℂ) ^ (r + 1) := by
        funext r; rw [Complex.ofReal_pow, hcm]
      rw [← hc, ← Complex.ofReal_tsum, hsum_real, Complex.ofReal_one]
    rw [hsum_c, mul_one]

private theorem geomTupleExpect_append_c (a b : ℕ) (G : List ℕ → ℂ) :
    geomTupleExpect (a + b) G =
      geomTupleExpect a (fun l₁ => geomTupleExpect b (fun l₂ => G (l₁ ++ l₂))) := by
  induction a generalizing G with
  | zero => simp only [zero_add, List.nil_append, geomTupleExpect]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [geomTupleExpect]
    unfold geomExpect
    congr 1; funext r; congr 1
    exact ih (fun l => G ((r + 1) :: l))

theorem syracIterCharAt_eq_of_le {N m : ℕ} (hNm : N ≤ m) (ξ : ZMod (3 ^ N)) :
    syracIterCharAt N m ξ = syracIterChar N ξ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hNm
  unfold syracIterCharAt syracIterChar
  rw [geomTupleExpect_append_c N r _]
  refine geomTupleExpect_congr_len N _ _ fun l₁ hl₁ => ?_
  have hcongr :
      (fun l₂ : List ℕ =>
        stdChar (3 ^ N) (ξ * syracIterOffset (halfMod3Pow N) (l₁ ++ l₂))) =
      fun _ => stdChar (3 ^ N) (ξ * syracIterOffset (halfMod3Pow N) l₁) := by
    funext l₂
    rw [syracIterOffset_append, hl₁]
    have h3z : ((3 : ZMod (3 ^ N)) ^ N) = 0 := by
      norm_cast; rw [ZMod.natCast_self]
    simp [h3z]
  rw [hcongr]
  exact geomTupleExpect_const_c r (stdChar (3 ^ N) (ξ * syracIterOffset (halfMod3Pow N) l₁))

/-- **Tao (2022), Proposition 1.17 (`f-decay` — All-level Fourier decay):**
    For every `A : ℕ`, `‖syracIterCharAt N m ξ‖ ≤ C_out * N ^ (-A)` uniformly across all scales
    `1 ≤ N ≤ m` and all primitive frequencies `¬ 3 ∣ ξ.val`. -/
theorem tao_proposition_1_17 : AllLevelFourierDecay := by
  intro A
  obtain ⟨K_β, hK_β_le⟩ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one whiteBeta_pos_lt_one.1.le whiteBeta_pos_lt_one.2).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.exists_forall_of_atTop
  set K1 : ℕ := max 1 K_β
  have hK1_le : whiteBeta ^ K1 ≤ 1 / 2 := hK_β_le K1 (le_max_right _ _)
  set R_stage : ℕ := 128 * K1 * (A + 1) + 1
  set P_exp : ℕ := 32 * A + 32
  set T_req : ℕ := max (100 + kc710) (2 ^ (P_exp + 24 + Nat.ceil c1_710) + 4 * R_stage + 40)
  set L_cut : ℕ := 2 * (T_req ^ 4 + 2)
  set N₀ : ℕ := 2 ^ (16 * L_cut + 64)
  let C_out : ℝ := max 1 ((N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) + 2)
  refine ⟨C_out, by positivity, ?_⟩
  intro N m hN1 hNm ξ hξ
  rw [syracIterCharAt_eq_of_le hNm ξ, ← syracIterShiftChar_zero_zero N ξ]
  by_cases hN_small : N < N₀
  · have h1 : ‖syracIterShiftChar N 0 0 N ξ‖ ≤ 1 := by
      have h0 := tao_proposition_7_1 N 0 0 0 N 0 (by omega) ξ
      rw [Nat.mul_zero, Nat.zero_add] at h0
      have hwc0 : ¬ whiteCount N 0 0 ξ [] < 0 := Nat.not_lt_zero _
      simp only [pow_zero, geomPairTupleExpect, hwc0, ↓reduceIte, add_zero] at h0
      exact h0
    have hN_r : (N : ℝ) ≤ N₀ := by exact_mod_cast hN_small.le
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hpowA : (N : ℝ) ^ (A : ℝ) ≤ (N₀ : ℝ) ^ A := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hN_pos.le hN_r A
    have hrpow : (1 : ℝ) ≤ (N₀ : ℝ) ^ A * (N : ℝ) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hN_pos _)]
      exact hpowA
    have hmax : (N₀ : ℝ) ^ A ≤ C_out :=
      le_trans (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (32 * A + 1) + 2 by positivity]) (le_max_right _ _)
    calc ‖syracIterShiftChar N 0 0 N ξ‖ ≤ 1 := h1
      _ ≤ (N₀ : ℝ) ^ A * (N : ℝ) ^ (-(A : ℝ)) := hrpow
      _ ≤ C_out * (N : ℝ) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg hN_pos.le _)
  · have hN_ge : N₀ ≤ N := Nat.not_lt.mp hN_small
    set q : ℕ := (Nat.log 2 N) / 16
    have hlog_ge : 16 * L_cut + 64 ≤ Nat.log 2 N := by
      by_contra hnot
      have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
      have h2 : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ (16 * L_cut + 64) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hq_ge : 4 ≤ q := by dsimp [q]; omega
    have hLcut_le_q : L_cut ≤ q := by dsimp [q]; omega
    have hstage_req : ∀ s < q, T_req ≤ Nat.sqrt (Nat.sqrt (Nat.log 2 (stageK N s) + 2)) := by
      intro s hs
      have hN_k : 2 ^ (7 * q + L_cut) ≤ 2 ^ (7 * q) * stageK N s := by
        have h100 : 100 ^ s ≤ 2 ^ (7 * q) := by
          calc 100 ^ s ≤ (2 ^ 7) ^ s := Nat.pow_le_pow_left (by decide : 100 ≤ 2 ^ 7) s
            _ = 2 ^ (7 * s) := by rw [← pow_mul]
            _ ≤ 2 ^ (7 * q) := Nat.pow_le_pow_right (by decide) (by omega)
        have h7qL : 7 * q + L_cut ≤ Nat.log 2 N := by dsimp [q] at hLcut_le_q ⊢; omega
        calc 2 ^ (7 * q + L_cut) ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) h7qL
          _ ≤ N := Nat.pow_log_le_self 2 (by omega)
          _ ≤ 100 ^ s * stageK N s := N_le_hundred_pow_mul_stageK N s
          _ ≤ 2 ^ (7 * q) * stageK N s := Nat.mul_le_mul_right _ h100
      rw [pow_add] at hN_k
      have h2L_k : 2 ^ L_cut ≤ stageK N s := Nat.le_of_mul_le_mul_left hN_k (pow_pos (by decide) (7 * q))
      have hLcut_log : L_cut ≤ Nat.log 2 (stageK N s) := by
        by_contra hnot
        have hlt : stageK N s < 2 ^ (Nat.log 2 (stageK N s) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (stageK N s)
        have h2 : 2 ^ (Nat.log 2 (stageK N s) + 1) ≤ 2 ^ L_cut :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hT4 : T_req ^ 4 ≤ Nat.log 2 (stageK N s) + 2 := by dsimp [L_cut] at hLcut_log; omega
      have hT2 : T_req ^ 2 ≤ Nat.sqrt (Nat.log 2 (stageK N s) + 2) :=
        Nat.le_sqrt.mpr (by calc T_req ^ 2 * T_req ^ 2 = T_req ^ 4 := by ring
          _ ≤ Nat.log 2 (stageK N s) + 2 := hT4)
      exact Nat.le_sqrt.mpr (by calc T_req * T_req = T_req ^ 2 := by ring
        _ ≤ Nat.sqrt (Nat.log 2 (stageK N s) + 2) := hT2)
    let W : ℝ := (2 : ℝ) ^ P_exp
    have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
    let m_tot : ℕ := stageSumM N q
    let rem : ℕ := N - 2 * m_tot
    have hm_tot_le : 2 * m_tot ≤ N := by
      rw [← stageT_eq_two_mul_stageSumM N q]; have := stageT_add_stageK N q; omega
    have hN_split : 2 * m_tot + rem = N := by omega
    let R_total : ℕ := ((q + 1) / 4) * R_stage
    have htri := tao_proposition_7_1 N 0 0 m_tot rem R_total (by omega) ξ
    rw [hN_split] at htri
    have hexp_one : geomPairTupleExpect m_tot (stageProd N ξ R_stage W q) ≤ 1 :=
      stageProd_expect_le_one hN1 hξ (by omega) hstage_req
    let E_low : ℕ := A * (Nat.log 2 N + 1)
    have h_Elow_le : E_low ≤ 16 * A * (q + 1) := by
      have hlog_lt : Nat.log 2 N + 1 ≤ 16 * (q + 1) := by dsimp [q]; omega
      calc E_low = A * (Nat.log 2 N + 1) := rfl
        _ ≤ A * (16 * (q + 1)) := Nat.mul_le_mul_left A hlog_lt
        _ = 16 * A * (q + 1) := by ring
    have h_pt_markov : ∀ cs, cs.length = m_tot → (∀ c ∈ cs, 2 ≤ c) →
        (if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ E_low * stageProd N ξ R_stage W q cs := by
      intro cs hlen _
      by_cases hwc : whiteCount N 0 0 ξ cs < R_total
      · simp only [hwc, ↓reduceIte]
        have hgd : stageGoodCount N ξ R_stage q cs * R_stage ≤ whiteCount N 0 0 ξ cs :=
          stageGoodCount_mul_R_le_whiteCount N ξ R_stage q cs (le_of_eq hlen.symm)
        have hgd_lt : stageGoodCount N ξ R_stage q cs < (q + 1) / 4 := by
          by_contra hnot
          have h1 : ((q + 1) / 4) * R_stage ≤ stageGoodCount N ξ R_stage q cs * R_stage :=
            Nat.mul_le_mul_right R_stage (Nat.not_lt.mp hnot)
          omega
        set g := stageGoodCount N ξ R_stage q cs
        have h4g : 4 * g ≤ q := by omega
        have hexp_nat : E_low + g ≤ P_exp * (q - g) :=
          stage_nat_exponent_ineq rfl h_Elow_le h4g hq_ge
        have h2pow : (2 : ℝ) ^ (E_low + g) ≤ (2 : ℝ) ^ (P_exp * (q - g)) :=
          pow_le_pow_right₀ (by norm_num) hexp_nat
        rw [stageProd_eq_pow]
        change (1 : ℝ) ≤ (1 / 2 : ℝ) ^ E_low * (W ^ (q - g) * (1 / 2 : ℝ) ^ g)
        have hW_eq : W ^ (q - g) = (2 : ℝ) ^ (P_exp * (q - g)) := by dsimp [W]; rw [← pow_mul]
        rw [hW_eq, show (1 / 2 : ℝ) ^ E_low = ((2 : ℝ) ^ E_low)⁻¹ by simp [one_div],
          show (1 / 2 : ℝ) ^ g = ((2 : ℝ) ^ g)⁻¹ by simp [one_div]]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (E_low + g) := by positivity
        rw [show ((2 : ℝ) ^ E_low)⁻¹ * ((2 : ℝ) ^ (P_exp * (q - g)) * ((2 : ℝ) ^ g)⁻¹) =
            (2 : ℝ) ^ (P_exp * (q - g)) / (2 : ℝ) ^ (E_low + g) by rw [pow_add]; ring]
        exact (one_le_div hpos).mpr h2pow
      · simp only [hwc, ↓reduceIte]
        exact mul_nonneg (by positivity) (stageProd_bounds N ξ R_stage W hW1 q cs).1
    have hmarkov_mono :
        geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ E_low * geomPairTupleExpect m_tot (stageProd N ξ R_stage W q) := by
      have h1 :
          geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
            geomPairTupleExpect m_tot (fun cs => (1 / 2 : ℝ) ^ E_low * stageProd N ξ R_stage W q cs) :=
        geomPairTupleExpect_mono_of_bd m_tot (W ^ q) _ _
          (fun _ _ _ => by split_ifs <;> norm_num)
          h_pt_markov
          (fun cs _ _ => le_trans (mul_le_mul_of_nonneg_left (stageProd_bounds N ξ R_stage W hW1 q cs).2 (by positivity))
            (mul_le_of_le_one_left (pow_nonneg (by linarith) q) (pow_le_one₀ (by norm_num) (by norm_num))))
      rw [geomPairTupleExpect_mul_const] at h1; exact h1
    have hmarkov_le :
        geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ E_low := le_trans hmarkov_mono (mul_le_of_le_one_right (by positivity) hexp_one)
    have hKR_le : K1 * E_low ≤ R_total := stage_nat_kr_ineq rfl h_Elow_le hq_ge
    have hbeta_le : whiteBeta ^ R_total ≤ (1 / 2 : ℝ) ^ E_low := by
      calc whiteBeta ^ R_total ≤ whiteBeta ^ (K1 * E_low) :=
            pow_le_pow_of_le_one whiteBeta_pos_lt_one.1.le whiteBeta_pos_lt_one.2.le hKR_le
        _ = (whiteBeta ^ K1) ^ E_low := by rw [pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ E_low := pow_le_pow_left₀ (pow_nonneg whiteBeta_pos_lt_one.1.le K1) hK1_le E_low
    have hhalf_rpow : (1 / 2 : ℝ) ^ E_low ≤ (N : ℝ) ^ (-(A : ℝ)) := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hN_lt : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide) N
      have h_inv : (1 / 2 : ℝ) ^ (Nat.log 2 N + 1) ≤ (N : ℝ)⁻¹ := by
        rw [show (1 / 2 : ℝ) ^ (Nat.log 2 N + 1) = ((2 : ℝ) ^ (Nat.log 2 N + 1))⁻¹ by simp [one_div]]
        exact inv_anti₀ hN_pos hN_lt.le
      calc (1 / 2 : ℝ) ^ E_low = ((1 / 2 : ℝ) ^ (Nat.log 2 N + 1)) ^ A := by
            dsimp [E_low]; rw [mul_comm, pow_mul]
        _ ≤ ((N : ℝ)⁻¹) ^ A := pow_le_pow_left₀ (by positivity) h_inv A
        _ = (N : ℝ) ^ (-(A : ℝ)) := by rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast, inv_pow]
    have h2_le_Cout : (2 : ℝ) ≤ C_out := by
      have h0 : (0 : ℝ) ≤ (N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) := by positivity
      exact le_trans (by linarith) (le_max_right _ _)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    calc ‖syracIterShiftChar N 0 0 N ξ‖
        ≤ whiteBeta ^ R_total +
            geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) := htri
      _ ≤ (1 / 2 : ℝ) ^ E_low + (1 / 2 : ℝ) ^ E_low := add_le_add hbeta_le hmarkov_le
      _ ≤ (N : ℝ) ^ (-(A : ℝ)) + (N : ℝ) ^ (-(A : ℝ)) := add_le_add hhalf_rpow hhalf_rpow
      _ = 2 * (N : ℝ) ^ (-(A : ℝ)) := by ring
      _ ≤ C_out * (N : ℝ) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_right h2_le_Cout (Real.rpow_nonneg hN_pos.le _)

end

#print axioms tao_lemma_7_9_many_triangles_white
#print axioms tao_lemma_7_10_large_triangles
#print axioms tao_proposition_7_8_mono
#print axioms tao_proposition_7_3
#print axioms tao_proposition_7_1
#print axioms tao_proposition_1_17

end
end CollatzAnalytic


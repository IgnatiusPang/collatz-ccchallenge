/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.LogarithmicDensity
import CollatzLean.TaoSyracuseWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean

noncomputable section

/-!
# Tao (2022), Section 3: First-Passage Stabilization & Logarithmic-Averaging Reduction

Implements Milestone `M1` of the Tao (2019) (`tao2019` in `references.md`) formalization pipeline:

1. **Tightness Reduction (`taoTightness_implies_taoAlmostBoundedOrbits`):**
   Reduces `TaoAlmostBoundedOrbits` (`∀ f → ∞`) to fixed-threshold logarithmic tightness `TaoTightness`.
2. **All-`ℕ` Collatz to Odd-`ℕ` Syracuse Reduction (`oddSyracuseTightness_implies_taoTightness`):**
   Groups `[1, N]` by `(2^a, oddPart n)` with `∑ 2^(-a) ≤ 2` to reduce `TaoTightness` to odd
   `iterSyracuse` trajectories (`OddSyracuseTightness`).
3. **First-Passage Semigroup & Data-Processing Inequality (`passOpt_bind`, `optTvDist_bind_passOpt_le`):**
   Formalizes the truncated first-passage operator `passOpt B : ℕ → Option ℕ`, its compositional
   semigroup law for `B₀ ≤ B₁`, and `ℓ¹` total-variation contraction under coarsening.
4. **Log-Shell Stabilization (`firstPassageStabilization_implies_taoAlmostBoundedOrbits`):**
   Derives `TaoAlmostBoundedOrbits` unconditionally from `SyracuseFirstPassageStabilization`
   (Tao Proposition 1.11) via geometric shell telescoping `x_j = x₀ ^ (α ^ j)`.
-/

/-! ## 1. Fixed-Threshold Tightness & Odd Syracuse Reduction -/

/-- Predicate asserting that the Collatz orbit of `n` enters `[0, B]`. -/
def CollatzReachesLe (B n : ℕ) : Prop :=
  ∃ k, iterCollatz k n ≤ B

section
open Classical

/-- Fixed-threshold logarithmic tightness across `[1, N]`. -/
def TaoTightness : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B N₀ : ℕ, ∀ N ≥ N₀,
    (logWeight (fun n => ¬ CollatzReachesLe B n) N : ℝ) ≤ ε * (harmonic N : ℝ)

/-- Odd-only Syracuse threshold tightness across odd integers in `[1, N]`. -/
def OddSyracuseTightness : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B N₀ : ℕ, ∀ N ≥ N₀,
    (logWeight (fun n => n % 2 = 1 ∧ ¬ ∃ t, iterSyracuse t n ≤ B) N : ℝ) ≤
      ε * (harmonic N : ℝ)

theorem iterSyracuse_embeds (t n : ℕ) (hodd : n % 2 = 1) :
    ∃ k, iterCollatz k n = iterSyracuse t n := by
  induction t generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨k₁, _, hk₁⟩ := syracuseStep_embeds n hodd
    obtain ⟨k₂, hk₂⟩ := ih (syracuseStep n) (syracuseStep_odd n)
    refine ⟨k₁ + k₂, ?_⟩
    rw [iterCollatz_add, hk₁]
    simpa [iterSyracuse_add, iterSyracuse] using hk₂

private theorem logWeight_real_eq_sum (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    (logWeight P N : ℝ) =
      ∑ i ∈ Finset.range N, if P (i + 1) then ((i + 1 : ℕ) : ℝ)⁻¹ else 0 := by
  unfold logWeight
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : P (i + 1) <;> simp [h]

private theorem logWeight_mono_pred (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ n, P n → Q n) (N : ℕ) :
    logWeight P N ≤ logWeight Q N := by
  unfold logWeight
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : P (i + 1)
  · have hq : Q (i + 1) := hPQ (i + 1) hp
    simp [hp, hq]
  · simp only [hp, ↓reduceIte]
    by_cases hq : Q (i + 1)
    · simp only [hq, ↓reduceIte]; positivity
    · simp [hq]

/-- Fixed-threshold `TaoTightness` implies `TaoAlmostBoundedOrbits` for every `f → +∞`. -/
theorem taoTightness_implies_taoAlmostBoundedOrbits (hT : TaoTightness) :
    TaoAlmostBoundedOrbits := by
  intro f hf ε hε
  obtain ⟨B, N₁, hN₁⟩ := hT (ε / 2) (by linarith)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf B)
  let P : ℕ → Prop := fun n => ¬ ∃ k, iterCollatz k n ≤ f n
  let Q : ℕ → Prop := fun n => ¬ CollatzReachesLe B n
  have hterm_bad : ∀ i : ℕ, M₀ ≤ i →
      (if P (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) ≤
        (if Q (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) := by
    intro i hi
    by_cases hp : P (i + 1)
    · have hB_le : B ≤ f (i + 1) := hM₀ (i + 1) (by omega)
      have hq : Q (i + 1) := by
        rintro ⟨k, hk⟩
        exact hp ⟨k, le_trans hk hB_le⟩
      simp [hp, hq]
    · simp only [hp, ↓reduceIte]
      by_cases hq : Q (i + 1)
      · simp only [hq, ↓reduceIte]; positivity
      · simp only [hq, ↓reduceIte, le_rfl]
  have hpref : ∀ N : ℕ, (logWeight P N : ℝ) ≤ (harmonic M₀ : ℝ) + (logWeight Q N : ℝ) := by
    intro N
    have hsplit_le : logWeight P N ≤ harmonic M₀ + logWeight Q N := by
      rcases Nat.le_total N M₀ with hNM | hMN
      · have h1 : logWeight P N ≤ harmonic N := logWeight_le_harmonic P N
        have h2 : harmonic N ≤ harmonic M₀ := by
          rw [← logWeight_true N, ← logWeight_true M₀]
          unfold logWeight
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) ?_
          intro _ _ _; positivity
        have h3 : 0 ≤ logWeight Q N := logWeight_nonneg Q N
        linarith
      · have hsplit : N = M₀ + (N - M₀) := by omega
        have hsum1 :
            ∑ i ∈ Finset.range M₀, (if P (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) ≤
              harmonic M₀ := by
          rw [← logWeight_true M₀]
          exact logWeight_mono_pred P (fun _ => True) (fun _ _ => trivial) M₀
        have hsum2 :
            ∑ j ∈ Finset.range (N - M₀), (if P (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) ≤
              logWeight Q N := by
          have h1 :
              ∑ j ∈ Finset.range (N - M₀), (if P (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) ≤
                ∑ j ∈ Finset.range (N - M₀),
                  (if Q (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) :=
            Finset.sum_le_sum fun j _ => hterm_bad (M₀ + j) (by omega)
          have hnn : 0 ≤ ∑ i ∈ Finset.range M₀, (if Q (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) := by
            refine Finset.sum_nonneg fun i _ => ?_
            by_cases h : Q (i + 1) <;> simp [h]; positivity
          have hQ_eq :
              (∑ i ∈ Finset.range M₀, (if Q (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0)) +
                ∑ j ∈ Finset.range (N - M₀), (if Q (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) =
                logWeight Q N := by
            unfold logWeight
            conv_rhs => rw [hsplit, Finset.sum_range_add]
          linarith
        have hP_eq :
            logWeight P N =
              (∑ i ∈ Finset.range M₀, (if P (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0)) +
                ∑ j ∈ Finset.range (N - M₀),
                  (if P (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) := by
          unfold logWeight
          conv_lhs => rw [hsplit, Finset.sum_range_add]
        linarith
    exact_mod_cast hsplit_le
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp tendsto_harmonic_atTop (2 * (harmonic M₀ : ℝ) / ε))
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h1 := hpref N
  have h2 := hN₁ N (le_trans (le_max_left _ _) hN)
  have h3 : (harmonic M₀ : ℝ) ≤ (ε / 2) * (harmonic N : ℝ) := by
    have hhm := hN₂ N (le_trans (le_max_right _ _) hN)
    calc
      (harmonic M₀ : ℝ) = (ε / 2) * (2 * (harmonic M₀ : ℝ) / ε) := by field_simp
      _ ≤ (ε / 2) * (harmonic N : ℝ) := mul_le_mul_of_nonneg_left hhm (by linarith)
  linarith

private theorem nat_lt_two_pow_succ_self (a : ℕ) : a < 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.pow_succ]
    omega

private theorem inv_two_pow_geom_sum_le_two (N : ℕ) :
    ∑ a ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ a ≤ 2 := by
  have hident :
      ∑ a ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ a = 2 - (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      rw [pow_succ]
      ring
  rw [hident]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

/-- Reduction from all-`ℕ` `Collatz` trajectories to odd-`ℕ` `iterSyracuse` trajectories. -/
theorem oddSyracuseTightness_implies_taoTightness (hOdd : OddSyracuseTightness) :
    TaoTightness := by
  classical
  intro ε hε
  obtain ⟨B, N₀, hN₀⟩ := hOdd (ε / 2) (by linarith)
  refine ⟨B, N₀, fun N hN => ?_⟩
  let Bad : ℕ → Prop := fun n => ¬ CollatzReachesLe B n
  let OddBad : ℕ → Prop := fun m => m % 2 = 1 ∧ ¬ ∃ t, iterSyracuse t m ≤ B
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 N).filter OddBad ×ˢ Finset.range (N + 1)
  let g : ℕ → ℕ × ℕ := fun i =>
    (oddPart (i + 1), Classical.choose (oddPart_pow_two_mul (i + 1) (by omega)))
  have hg_mem : ∀ i ∈ (Finset.range N).filter (fun i => Bad (i + 1)), g i ∈ pairs := by
    intro i hi
    have hi_lt : i < N := (Finset.mem_filter.mp hi).1 |> Finset.mem_range.mp
    have hi_bad : Bad (i + 1) := (Finset.mem_filter.mp hi).2
    have hn_pos : 1 ≤ i + 1 := by omega
    have ha := Classical.choose_spec (oddPart_pow_two_mul (i + 1) hn_pos)
    set m := oddPart (i + 1)
    set a := Classical.choose (oddPart_pow_two_mul (i + 1) hn_pos)
    have hm_pos : 1 ≤ m := oddPart_pos (i + 1) hn_pos
    have hm_odd : m % 2 = 1 := oddPart_odd (i + 1) hn_pos
    have hm_le : m ≤ N := by
      have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
      nlinarith [ha]
    have ha_le : a ≤ N := by
      by_contra hgt
      have haN : N + 1 ≤ a := by omega
      have h2N : 2 ^ (N + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) haN
      have hNlt := nat_lt_two_pow_succ_self (N + 1)
      have hprod : 2 ^ a ≤ i + 1 := by nlinarith [ha, hm_pos]
      omega
    have hm_bad : ¬ ∃ t, iterSyracuse t m ≤ B := by
      rintro ⟨t, ht⟩
      obtain ⟨k₀, hk₀⟩ := oddPart_embeds_collatz (i + 1) hn_pos
      obtain ⟨k₁, hk₁⟩ := iterSyracuse_embeds t m hm_odd
      apply hi_bad
      refine ⟨k₀ + k₁, ?_⟩
      rw [iterCollatz_add, hk₀]
      change iterCollatz k₁ m ≤ B
      rw [hk₁]
      exact ht
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, ⟨hm_odd, hm_bad⟩⟩, Finset.mem_range.mpr ?_⟩
    change a < N + 1
    omega
  have hg_inj : Set.InjOn g ↑((Finset.range N).filter (fun i => Bad (i + 1))) := by
    intro i₁ _ i₂ _ hEq
    have ha₁ := Classical.choose_spec (oddPart_pow_two_mul (i₁ + 1) (by omega))
    have ha₂ := Classical.choose_spec (oddPart_pow_two_mul (i₂ + 1) (by omega))
    have hmul : 2 ^ (g i₁).2 * (g i₁).1 = 2 ^ (g i₂).2 * (g i₂).1 := by
      rw [hEq]
    have h12 : i₁ + 1 = i₂ + 1 := by
      calc
        i₁ + 1 = 2 ^ (g i₁).2 * (g i₁).1 := ha₁.symm
        _ = 2 ^ (g i₂).2 * (g i₂).1 := hmul
        _ = i₂ + 1 := ha₂
    omega
  have hg_term : ∀ i ∈ (Finset.range N).filter (fun i => Bad (i + 1)),
      ((i + 1 : ℕ) : ℝ)⁻¹ = ((g i).1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (g i).2 := by
    intro i _
    have ha := Classical.choose_spec (oddPart_pow_two_mul (i + 1) (by omega))
    have hcast : ((i + 1 : ℕ) : ℝ) = (2 : ℝ) ^ (g i).2 * ((g i).1 : ℝ) := by
      exact_mod_cast ha.symm
    rw [hcast]
    have hm_ne : ((g i).1 : ℝ) ≠ 0 := by
      have hp := oddPart_pos (i + 1) (by omega)
      exact_mod_cast (by omega : oddPart (i + 1) ≠ 0)
    have hpow_inv : ((2 : ℝ) ^ (g i).2 * ((g i).1 : ℝ))⁻¹ =
        ((g i).1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (g i).2 := by
      rw [mul_inv, one_div, inv_pow, mul_comm]
    exact hpow_inv
  have hsum_le :
      (logWeight Bad N : ℝ) ≤
        ∑ p ∈ pairs, (p.1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ p.2 := by
    rw [logWeight_real_eq_sum]
    have hflt :
        ∑ i ∈ Finset.range N, (if Bad (i + 1) then ((i + 1 : ℕ) : ℝ)⁻¹ else 0) =
          ∑ i ∈ (Finset.range N).filter (fun i => Bad (i + 1)), ((i + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
    rw [hflt]
    calc
      ∑ i ∈ (Finset.range N).filter (fun i => Bad (i + 1)), ((i + 1 : ℕ) : ℝ)⁻¹
          = ∑ i ∈ (Finset.range N).filter (fun i => Bad (i + 1)),
              ((g i).1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (g i).2 :=
            Finset.sum_congr rfl hg_term
      _ ≤ ∑ p ∈ pairs, (p.1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ p.2 := by
            let s := (Finset.range N).filter (fun i => Bad (i + 1))
            change ∑ i ∈ s, ((g i).1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (g i).2 ≤
              ∑ p ∈ pairs, (p.1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ p.2
            have himg : Finset.image g s ⊆ pairs := by
              intro p hp
              rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
              exact hg_mem i hi
            have heq_img :
                ∑ p ∈ Finset.image g s, (p.1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ p.2 =
                  ∑ i ∈ s, ((g i).1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (g i).2 :=
              Finset.sum_image (fun x hx y hy => hg_inj hx hy)
            rw [← heq_img]
            exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
  have hprod_sum :
      ∑ p ∈ pairs, (p.1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ p.2 =
        (∑ m ∈ (Finset.Icc 1 N).filter OddBad, (m : ℝ)⁻¹) *
          ∑ a ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ a := by
    dsimp [pairs]
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  have hodd_sum :
      ∑ m ∈ (Finset.Icc 1 N).filter OddBad, (m : ℝ)⁻¹ = (logWeight OddBad N : ℝ) := by
    rw [logWeight_real_eq_sum, Finset.sum_filter]
    have hbij :
        ∑ i ∈ Finset.range N, (if OddBad (i + 1) then ((i + 1 : ℕ) : ℝ)⁻¹ else 0) =
          ∑ m ∈ Finset.Icc 1 N, if OddBad m then (m : ℝ)⁻¹ else 0 := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        have := Finset.mem_range.mp hi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i₁ _ i₂ _ h; omega
      · intro m hm
        have hm' := Finset.mem_Icc.mp hm
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    exact hbij.symm
  have hlw_nn : 0 ≤ (logWeight OddBad N : ℝ) := by exact_mod_cast logWeight_nonneg OddBad N
  have hodd_bd := hN₀ N hN
  calc
    (logWeight Bad N : ℝ) ≤ (logWeight OddBad N : ℝ) * ∑ a ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ a := by
          rw [← hodd_sum, ← hprod_sum]
          exact hsum_le
    _ ≤ (logWeight OddBad N : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left (inv_two_pow_geom_sum_le_two N) hlw_nn
    _ ≤ ((ε / 2) * (harmonic N : ℝ)) * 2 := mul_le_mul_of_nonneg_right hodd_bd (by norm_num)
    _ = ε * (harmonic N : ℝ) := by ring

/-! ## 2. First-Passage Operator `passOpt` & Total-Variation Contraction -/

/-- First Syracuse iterate `iterSyracuse t n` entering `[0, B]`, or `none` if the orbit
    stays strictly above `B` forever. -/
noncomputable def passOpt (B n : ℕ) : Option ℕ :=
  open Classical in
  if h : ∃ t, iterSyracuse t n ≤ B then some (iterSyracuse (Nat.find h) n) else none

theorem passOpt_eq_none_iff (B n : ℕ) :
    passOpt B n = none ↔ ¬ ∃ t, iterSyracuse t n ≤ B := by
  classical
  unfold passOpt
  split_ifs with h <;> simp [h]

theorem passOpt_some_le {B n y : ℕ} (h : passOpt B n = some y) : y ≤ B := by
  classical
  unfold passOpt at h
  split_ifs at h with hex
  cases h
  exact Nat.find_spec hex

/-- **First-Passage Semigroup Law (`B₀ ≤ B₁`):** stopping at `[0, B₀]` factors cleanly through
    first stopping at `[0, B₁]` and then continuing to `[0, B₀]`. -/
theorem passOpt_bind {B₀ B₁ : ℕ} (hB : B₀ ≤ B₁) (n : ℕ) :
    passOpt B₀ n = (passOpt B₁ n).bind (passOpt B₀) := by
  classical
  by_cases h0 : ∃ t, iterSyracuse t n ≤ B₀
  · have h1 : ∃ t, iterSyracuse t n ≤ B₁ := by
      obtain ⟨t, ht⟩ := h0
      exact ⟨t, le_trans ht hB⟩
    let t₀ := Nat.find h0
    let t₁ := Nat.find h1
    have ht₀_spec : iterSyracuse t₀ n ≤ B₀ := Nat.find_spec h0
    have ht₁_le_t₀ : t₁ ≤ t₀ := by
      exact Nat.find_min' h1 (le_trans ht₀_spec hB)
    have hsplit : t₀ = t₁ + (t₀ - t₁) := (Nat.add_sub_cancel' ht₁_le_t₀).symm
    have h0_sub : ∃ s, iterSyracuse s (iterSyracuse t₁ n) ≤ B₀ := by
      refine ⟨t₀ - t₁, ?_⟩
      rw [← iterSyracuse_add, ← hsplit]
      exact ht₀_spec
    let s₀ := Nat.find h0_sub
    have hs₀_spec : iterSyracuse s₀ (iterSyracuse t₁ n) ≤ B₀ := Nat.find_spec h0_sub
    have ht₀_le_sum : t₀ ≤ t₁ + s₀ := by
      refine Nat.find_min' h0 ?_
      rw [iterSyracuse_add]
      exact hs₀_spec
    have hs₀_le_diff : s₀ ≤ t₀ - t₁ := by
      refine Nat.find_min' h0_sub ?_
      rw [← iterSyracuse_add, ← hsplit]
      exact ht₀_spec
    have hs₀_eq : s₀ = t₀ - t₁ := by omega
    have hLHS : passOpt B₀ n = some (iterSyracuse t₀ n) := by
      unfold passOpt
      simp [h0, t₀]
    have hP1 : passOpt B₁ n = some (iterSyracuse t₁ n) := by
      unfold passOpt
      simp [h1, t₁]
    have hP01 : passOpt B₀ (iterSyracuse t₁ n) = some (iterSyracuse s₀ (iterSyracuse t₁ n)) := by
      unfold passOpt
      simp [h0_sub, s₀]
    rw [hLHS, hP1, Option.bind_some, hP01, hs₀_eq, ← iterSyracuse_add, ← hsplit]
  · have hRHS_none : (passOpt B₁ n).bind (passOpt B₀) = none := by
      by_cases h1 : ∃ t, iterSyracuse t n ≤ B₁
      · let t₁ := Nat.find h1
        have hP1 : passOpt B₁ n = some (iterSyracuse t₁ n) := by
          unfold passOpt
          simp [h1, t₁]
        have hnot01 : ¬ ∃ s, iterSyracuse s (iterSyracuse t₁ n) ≤ B₀ := by
          rintro ⟨s, hs⟩
          apply h0
          refine ⟨t₁ + s, ?_⟩
          rw [iterSyracuse_add]
          exact hs
        rw [hP1, Option.bind_some]
        exact (passOpt_eq_none_iff B₀ (iterSyracuse t₁ n)).mpr hnot01
      · have hP1 : passOpt B₁ n = none := (passOpt_eq_none_iff B₁ n).mpr h1
        rw [hP1]
        rfl
    rw [(passOpt_eq_none_iff B₀ n).mpr h0, hRHS_none]

/-- Finite-range pushforward distribution of a weight function `μ` on `supp` under `passOpt B`. -/
def passDist (B : ℕ) (μ : ℕ → ℝ) (supp : Finset ℕ) : Option ℕ → ℝ
  | none => ∑ n ∈ supp, if passOpt B n = none then μ n else 0
  | some y => ∑ n ∈ supp, if passOpt B n = some y then μ n else 0

/-- Truncated `ℓ¹` total-variation distance on `Option ℕ` supported on `{none} ∪ some [0..B]`. -/
def optTvDist (B : ℕ) (P Q : Option ℕ → ℝ) : ℝ :=
  |P none - Q none| + ∑ y ∈ Finset.Icc 0 B, |P (some y) - Q (some y)|

theorem optTvDist_triangle (B : ℕ) (P Q R : Option ℕ → ℝ) :
    optTvDist B P R ≤ optTvDist B P Q + optTvDist B Q R := by
  unfold optTvDist
  have hnone : |P none - R none| ≤ |P none - Q none| + |Q none - R none| :=
    abs_sub_le (P none) (Q none) (R none)
  have hsum :
      ∑ y ∈ Finset.Icc 0 B, |P (some y) - R (some y)| ≤
        ∑ y ∈ Finset.Icc 0 B, |P (some y) - Q (some y)| +
          ∑ y ∈ Finset.Icc 0 B, |Q (some y) - R (some y)| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => abs_sub_le (P (some y)) (Q (some y)) (R (some y))
  linarith

theorem abs_sub_none_le_optTvDist (B : ℕ) (P Q : Option ℕ → ℝ) :
    |P none - Q none| ≤ optTvDist B P Q := by
  unfold optTvDist
  have hnn : 0 ≤ ∑ y ∈ Finset.Icc 0 B, |P (some y) - Q (some y)| :=
    Finset.sum_nonneg fun y _ => abs_nonneg _
  linarith

/-- Pushforward of an `Option ℕ` signed measure supported on `{none} ∪ some [0..B₁]` along
    `passOpt B₀`. -/
def bindPass (B₀ B₁ : ℕ) (P : Option ℕ → ℝ) : Option ℕ → ℝ
  | none => P none + ∑ y ∈ Finset.Icc 0 B₁, if passOpt B₀ y = none then P (some y) else 0
  | some z => ∑ y ∈ Finset.Icc 0 B₁, if passOpt B₀ y = some z then P (some y) else 0

theorem passDist_bind_eq {B₀ B₁ : ℕ} (hB : B₀ ≤ B₁) (μ : ℕ → ℝ) (supp : Finset ℕ) :
    ∀ o : Option ℕ, passDist B₀ μ supp o = bindPass B₀ B₁ (passDist B₁ μ supp) o
  | none => by
    unfold passDist bindPass
    have hpart : ∀ n ∈ supp,
        (if passOpt B₀ n = none then μ n else 0) =
          (if passOpt B₁ n = none then μ n else 0) +
            ∑ y ∈ Finset.Icc 0 B₁,
              if passOpt B₀ y = none then (if passOpt B₁ n = some y then μ n else 0) else 0 := by
      intro n _
      rw [passOpt_bind hB n]
      cases h1 : passOpt B₁ n with
      | none => simp
      | some y =>
        have hy_le : y ≤ B₁ := passOpt_some_le h1
        have hy_mem : y ∈ Finset.Icc 0 B₁ := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hy_le⟩
        simp only [Option.bind_some, Option.some.injEq]
        have hsum_single :
            (∑ y' ∈ Finset.Icc 0 B₁,
              if passOpt B₀ y' = none then (if y = y' then μ n else 0) else 0) =
              if passOpt B₀ y = none then μ n else 0 := by
          rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'ne
            simp [Ne.symm hy'ne]
          · intro hnot
            exact absurd hy_mem hnot
        rw [hsum_single]
        simp
    calc
      ∑ n ∈ supp, (if passOpt B₀ n = none then μ n else 0)
          = ∑ n ∈ supp, ((if passOpt B₁ n = none then μ n else 0) +
              ∑ y ∈ Finset.Icc 0 B₁,
                if passOpt B₀ y = none then (if passOpt B₁ n = some y then μ n else 0) else 0) :=
            Finset.sum_congr rfl hpart
      _ = (∑ n ∈ supp, if passOpt B₁ n = none then μ n else 0) +
            ∑ n ∈ supp, ∑ y ∈ Finset.Icc 0 B₁,
              if passOpt B₀ y = none then (if passOpt B₁ n = some y then μ n else 0) else 0 :=
            Finset.sum_add_distrib
      _ = (∑ n ∈ supp, if passOpt B₁ n = none then μ n else 0) +
            ∑ y ∈ Finset.Icc 0 B₁, ∑ n ∈ supp,
              if passOpt B₀ y = none then (if passOpt B₁ n = some y then μ n else 0) else 0 := by
            congr 1
            exact Finset.sum_comm
      _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases h0 : passOpt B₀ y = none <;> simp [h0]
  | some z => by
    unfold passDist bindPass
    have hpart : ∀ n ∈ supp,
        (if passOpt B₀ n = some z then μ n else 0) =
          ∑ y ∈ Finset.Icc 0 B₁,
            if passOpt B₀ y = some z then (if passOpt B₁ n = some y then μ n else 0) else 0 := by
      intro n _
      rw [passOpt_bind hB n]
      cases h1 : passOpt B₁ n with
      | none => simp
      | some y =>
        have hy_le : y ≤ B₁ := passOpt_some_le h1
        have hy_mem : y ∈ Finset.Icc 0 B₁ := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hy_le⟩
        simp only [Option.bind_some, Option.some.injEq]
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'ne
          simp [Ne.symm hy'ne]
        · intro hnot
          exact absurd hy_mem hnot
    calc
      ∑ n ∈ supp, (if passOpt B₀ n = some z then μ n else 0)
          = ∑ n ∈ supp, ∑ y ∈ Finset.Icc 0 B₁,
              if passOpt B₀ y = some z then (if passOpt B₁ n = some y then μ n else 0) else 0 :=
            Finset.sum_congr rfl hpart
      _ = ∑ y ∈ Finset.Icc 0 B₁, ∑ n ∈ supp,
              if passOpt B₀ y = some z then (if passOpt B₁ n = some y then μ n else 0) else 0 :=
            Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hz : passOpt B₀ y = some z <;> simp [hz]

/-- **Data-Processing Inequality (`optTvDist_bind_passOpt_le`):** coarsening a stopping threshold
    from `B₁` down to `B₀` (`B₀ ≤ B₁`) can only contract total-variation distance. -/
theorem optTvDist_bind_passOpt_le (B₀ B₁ : ℕ) (P Q : Option ℕ → ℝ) :
    optTvDist B₀ (bindPass B₀ B₁ P) (bindPass B₀ B₁ Q) ≤ optTvDist B₁ P Q := by
  unfold optTvDist bindPass
  have hnone :
      |(P none + ∑ y ∈ Finset.Icc 0 B₁, if passOpt B₀ y = none then P (some y) else 0) -
        (Q none + ∑ y ∈ Finset.Icc 0 B₁, if passOpt B₀ y = none then Q (some y) else 0)| ≤
        |P none - Q none| +
          ∑ y ∈ Finset.Icc 0 B₁,
            if passOpt B₀ y = none then |P (some y) - Q (some y)| else 0 := by
    have hsub :
        (P none + ∑ y ∈ Finset.Icc 0 B₁, if passOpt B₀ y = none then P (some y) else 0) -
          (Q none + ∑ y ∈ Finset.Icc 0 B₁, if passOpt B₀ y = none then Q (some y) else 0) =
          (P none - Q none) +
            ∑ y ∈ Finset.Icc 0 B₁,
              if passOpt B₀ y = none then (P (some y) - Q (some y)) else 0 := by
      have hite :
          (∑ y ∈ Finset.Icc 0 B₁, if passOpt B₀ y = none then P (some y) else 0) -
            (∑ y ∈ Finset.Icc 0 B₁, if passOpt B₀ y = none then Q (some y) else 0) =
            ∑ y ∈ Finset.Icc 0 B₁,
              if passOpt B₀ y = none then (P (some y) - Q (some y)) else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : passOpt B₀ y = none <;> simp [h]
      linarith
    rw [hsub]
    refine le_trans (abs_add_le _ _) ?_
    refine add_le_add le_rfl ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases h : passOpt B₀ y = none <;> simp [h]
  have hsome :
      ∑ z ∈ Finset.Icc 0 B₀,
          |(∑ y ∈ Finset.Icc 0 B₁, if passOpt B₀ y = some z then P (some y) else 0) -
            (∑ y ∈ Finset.Icc 0 B₁, if passOpt B₀ y = some z then Q (some y) else 0)| ≤
        ∑ z ∈ Finset.Icc 0 B₀, ∑ y ∈ Finset.Icc 0 B₁,
          if passOpt B₀ y = some z then |P (some y) - Q (some y)| else 0 := by
    refine Finset.sum_le_sum fun z _ => ?_
    have hsub :
        (∑ y ∈ Finset.Icc 0 B₁, if passOpt B₀ y = some z then P (some y) else 0) -
          (∑ y ∈ Finset.Icc 0 B₁, if passOpt B₀ y = some z then Q (some y) else 0) =
          ∑ y ∈ Finset.Icc 0 B₁,
            if passOpt B₀ y = some z then (P (some y) - Q (some y)) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : passOpt B₀ y = some z <;> simp [h]
    rw [hsub]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases h : passOpt B₀ y = some z <;> simp [h]
  have hswap :
      (∑ z ∈ Finset.Icc 0 B₀, ∑ y ∈ Finset.Icc 0 B₁,
        if passOpt B₀ y = some z then |P (some y) - Q (some y)| else 0) =
        ∑ y ∈ Finset.Icc 0 B₁, ∑ z ∈ Finset.Icc 0 B₀,
          if passOpt B₀ y = some z then |P (some y) - Q (some y)| else 0 :=
    Finset.sum_comm
  have hfib :
      ∑ y ∈ Finset.Icc 0 B₁,
          ((if passOpt B₀ y = none then |P (some y) - Q (some y)| else 0) +
            ∑ z ∈ Finset.Icc 0 B₀,
              if passOpt B₀ y = some z then |P (some y) - Q (some y)| else 0) =
        ∑ y ∈ Finset.Icc 0 B₁, |P (some y) - Q (some y)| := by
    refine Finset.sum_congr rfl fun y _ => ?_
    cases hy : passOpt B₀ y with
    | none => simp
    | some w =>
      have hw_mem : w ∈ Finset.Icc 0 B₀ :=
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, passOpt_some_le hy⟩
      simp only [reduceCtorEq, ↓reduceIte, zero_add, Option.some.injEq]
      rw [Finset.sum_eq_single w]
      · simp
      · intro z _ hzne
        simp [Ne.symm hzne]
      · intro hnot
        exact absurd hw_mem hnot
  have htot :
      (∑ y ∈ Finset.Icc 0 B₁, if passOpt B₀ y = none then |P (some y) - Q (some y)| else 0) +
        (∑ z ∈ Finset.Icc 0 B₀, ∑ y ∈ Finset.Icc 0 B₁,
          if passOpt B₀ y = some z then |P (some y) - Q (some y)| else 0) =
        ∑ y ∈ Finset.Icc 0 B₁, |P (some y) - Q (some y)| := by
    rw [hswap, ← Finset.sum_add_distrib]
    exact hfib
  linarith

/-! ## 3. Logarithmic Odd Shells & Tao Proposition 1.11 Reduction -/

/-- Odd integers in the multiplicative slab `[⌈y⌉₊, ⌈y^α⌉₊)`. -/
def oddShell (y α : ℝ) : Finset ℕ :=
  (Finset.Ico ⌈y⌉₊ ⌈y ^ α⌉₊).filter (fun n => n % 2 = 1)

/-- Total harmonic weight of `oddShell y α`. -/
def oddShellWeight (y α : ℝ) : ℝ :=
  ∑ n ∈ oddShell y α, (n : ℝ)⁻¹

/-- Normalized log-uniform probability distribution on `oddShell y α`. -/
def oddShellPMF (y α : ℝ) (n : ℕ) : ℝ :=
  if n ∈ oddShell y α then (n : ℝ)⁻¹ / oddShellWeight y α else 0

theorem oddShell_pos {y α : ℝ} (hy : 2 ≤ y) {n : ℕ} (hn : n ∈ oddShell y α) :
    1 ≤ n := by
  have hge : ⌈y⌉₊ ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
  have h2 : 2 ≤ ⌈y⌉₊ := Nat.le_ceil y |> fun h => by exact_mod_cast le_trans hy h
  omega

theorem oddShellWeight_pos {y α : ℝ} (hy : 2 ≤ y) (hgap : ⌈y⌉₊ + 2 ≤ ⌈y ^ α⌉₊) :
    0 < oddShellWeight y α := by
  let n₀ : ℕ := if ⌈y⌉₊ % 2 = 1 then ⌈y⌉₊ else ⌈y⌉₊ + 1
  have hn₀_mem : n₀ ∈ oddShell y α := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩ <;> dsimp [n₀] <;> split_ifs <;> omega
  have hpos_term : 0 < (n₀ : ℝ)⁻¹ := by
    have hn1 : 1 ≤ n₀ := oddShell_pos hy hn₀_mem
    positivity
  unfold oddShellWeight
  exact lt_of_lt_of_le hpos_term
    (Finset.single_le_sum (f := fun n : ℕ => (n : ℝ)⁻¹) (fun n _ => by positivity) hn₀_mem)

/-- Tao's Proposition 1.11 (`SyracuseFirstPassageStabilization`):
    first-passage survival and `ℓ¹` total-variation stability across logarithmic odd shells
    `[x^α, x^(α^2)]`. -/
def SyracuseFirstPassageStabilization : Prop :=
  ∃ (α c C X₀ : ℝ), 1 < α ∧ 0 < c ∧ 0 < C ∧ 4 ≤ X₀ ∧
    ∀ x : ℝ, X₀ ≤ x →
      passDist ⌊x⌋₊ (oddShellPMF (x ^ α) α) (oddShell (x ^ α) α) none ≤
        C * (Real.log x) ^ (-c) ∧
      optTvDist ⌊x⌋₊
        (passDist ⌊x⌋₊ (oddShellPMF (x ^ α) α) (oddShell (x ^ α) α))
        (passDist ⌊x⌋₊ (oddShellPMF (x ^ (α ^ 2)) α) (oddShell (x ^ (α ^ 2)) α)) ≤
        C * (Real.log x) ^ (-c)

private theorem rpow_alpha_succ_of_one_lt {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 < α) (j : ℕ) :
    (x₀ ^ (α ^ (j : ℝ))) ^ α = x₀ ^ (α ^ ((j + 1 : ℕ) : ℝ)) := by
  rw [← Real.rpow_mul hx₀.le]
  congr 1
  have hα_pos : 0 < α := by linarith
  have h1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [h1, Real.rpow_add hα_pos, Real.rpow_one]

private theorem rpow_alpha_sq_of_one_lt {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 < α) (j : ℕ) :
    (x₀ ^ (α ^ (j : ℝ))) ^ (α ^ 2) = x₀ ^ (α ^ ((j + 2 : ℕ) : ℝ)) := by
  rw [← Real.rpow_mul hx₀.le]
  congr 1
  have hα_pos : 0 < α := by linarith
  have h2 : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
  rw [h2, Real.rpow_add hα_pos, Real.rpow_two]

private theorem geom_alpha_pow_sum_bound (α c : ℝ) (hα : 1 < α) (hc : 0 < c) (j : ℕ) :
    ∑ r ∈ Finset.range j, (α ^ (-c)) ^ r ≤ (1 - α ^ (-c))⁻¹ := by
  have hr_nn : 0 ≤ α ^ (-c) := Real.rpow_nonneg (by linarith) _
  have hr_lt : α ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith)
  have hts : Summable (fun r : ℕ => (α ^ (-c)) ^ r) :=
    summable_geometric_of_lt_one hr_nn hr_lt
  have hle : ∑ r ∈ Finset.range j, (α ^ (-c)) ^ r ≤ ∑' r : ℕ, (α ^ (-c)) ^ r :=
    hts.sum_le_tsum (Finset.range j) (fun _ _ => pow_nonneg hr_nn _)
  simpa [tsum_geometric_of_lt_one hr_nn hr_lt] using hle

private theorem one_add_mul_le_rpow_nat (α : ℝ) (hα : 1 < α) (k : ℕ) :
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
      push_cast
      nlinarith
    exact le_trans hexp hmul

/-! **Tao Proposition 1.11 ⇒ `TaoAlmostBoundedOrbits`:**
    telescopes first-passage distributions across `x_j = x₀ ^ (α ^ j)` to establish
    `OddSyracuseTightness`, hence `TaoTightness` and `TaoAlmostBoundedOrbits`. -/
/-- Stabilization of odd Syracuse first passage implies odd-only threshold tightness. -/
theorem firstPassageStabilization_implies_oddSyracuseTightness
    (hStab : SyracuseFirstPassageStabilization) : OddSyracuseTightness := by
  intro ε hε
  obtain ⟨α, c, C, X₀, hα, hc, hC, hX₀, hprop⟩ := hStab
  have hα_pos : 0 < α := by linarith
  have hr_nn : 0 ≤ α ^ (-c) := Real.rpow_nonneg hα_pos.le _
  have hr_lt : α ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith)
  let M_geo : ℝ := 1 + (1 - α ^ (-c))⁻¹
  have hM_pos : 0 < M_geo := by
    have hinv_pos : 0 < (1 - α ^ (-c))⁻¹ := inv_pos.mpr (by linarith)
    linarith
  let δ : ℝ := ε / (4 * α)
  have hδ_pos : 0 < δ := by positivity
  let target : ℝ := δ / (C * M_geo)
  have htarget_pos : 0 < target := by positivity
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp (tendsto_rpow_neg_atTop hc) target htarget_pos
  let L₀ : ℝ := max (max (Real.log X₀) 4) (max L₁ (4 / (α - 1)))
  have hL₀_ge4 : 4 ≤ L₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL₀_ge_logX : Real.log X₀ ≤ L₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL₀_ge_L₁ : L₁ ≤ L₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL₀_gap : 4 / (α - 1) ≤ L₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  let x₀ : ℝ := Real.exp L₀
  have hx₀_ge_X₀ : X₀ ≤ x₀ := by
    have hX₀_pos : 0 < X₀ := by linarith
    simpa [x₀, Real.exp_log hX₀_pos] using Real.exp_le_exp.mpr hL₀_ge_logX
  have hx₀_gt_one : 1 < x₀ := by
    dsimp [x₀]
    rw [Real.one_lt_exp_iff]
    linarith
  have hx₀_pos : 0 < x₀ := by linarith
  have hx₀_ge_4 : 4 ≤ x₀ := by linarith
  have hlog_x₀ : Real.log x₀ = L₀ := Real.log_exp L₀
  have hlog_pow_le : (Real.log x₀) ^ (-c) ≤ target := by
    rw [hlog_x₀]
    have hdist := hL₁ L₀ hL₀_ge_L₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hdist
    exact le_of_lt hdist
  let x_j : ℕ → ℝ := fun j => x₀ ^ (α ^ (j : ℝ))
  let B : ℕ := ⌊x₀⌋₊
  have hx_j_0 : x_j 0 = x₀ := by simp [x_j]
  have hx_j_ge_x₀ : ∀ j : ℕ, x₀ ≤ x_j j := by
    intro j
    have hpow1 : 1 ≤ α ^ (j : ℝ) := by
      rw [Real.rpow_natCast]
      exact one_le_pow₀ hα.le
    calc
      x₀ = x₀ ^ (1 : ℝ) := (Real.rpow_one x₀).symm
      _ ≤ x₀ ^ (α ^ (j : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx₀_gt_one.le hpow1
  have hx_j_ge_X₀ : ∀ j : ℕ, X₀ ≤ x_j j := fun j => le_trans hx₀_ge_X₀ (hx_j_ge_x₀ j)
  have hx_j_mono : ∀ j : ℕ, x_j j ≤ x_j (j + 1) := by
    intro j
    have hx_pos : 0 < x_j j := lt_of_lt_of_le (by linarith) (hx_j_ge_x₀ j)
    have hx_gt1 : 1 ≤ x_j j := by linarith [hx_j_ge_x₀ j]
    dsimp [x_j]
    rw [← rpow_alpha_succ_of_one_lt hx₀_pos hα j]
    calc
      x₀ ^ α ^ (j : ℝ) = (x₀ ^ α ^ (j : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (x₀ ^ α ^ (j : ℝ)) ^ α := Real.rpow_le_rpow_of_exponent_le hx_gt1 hα.le
  have hB_le_floor : ∀ j : ℕ, B ≤ ⌊x_j j⌋₊ := fun j => Nat.floor_mono (hx_j_ge_x₀ j)
  let P : ℕ → Option ℕ → ℝ :=
    fun j => passDist B (oddShellPMF (x_j (j + 1)) α) (oddShell (x_j (j + 1)) α)
  have hstep_tv : ∀ r : ℕ, optTvDist B (P r) (P (r + 1)) ≤ C * (Real.log x₀) ^ (-c) * (α ^ (-c)) ^ r := by
    intro r
    let B₁ := ⌊x_j r⌋₊
    have hB_le : B ≤ B₁ := hB_le_floor r
    have hP_r : P r = bindPass B B₁ (passDist B₁ (oddShellPMF (x_j (r + 1)) α) (oddShell (x_j (r + 1)) α)) := by
      funext o
      exact passDist_bind_eq hB_le _ _ o
    have hP_r1 : P (r + 1) = bindPass B B₁ (passDist B₁ (oddShellPMF (x_j (r + 2)) α) (oddShell (x_j (r + 2)) α)) := by
      funext o
      exact passDist_bind_eq hB_le _ _ o
    rw [hP_r, hP_r1]
    have hdp := optTvDist_bind_passOpt_le B B₁
      (passDist B₁ (oddShellPMF (x_j (r + 1)) α) (oddShell (x_j (r + 1)) α))
      (passDist B₁ (oddShellPMF (x_j (r + 2)) α) (oddShell (x_j (r + 2)) α))
    have hstab_r := (hprop (x_j r) (hx_j_ge_X₀ r)).2
    have hr1_eq : (x_j r) ^ α = x_j (r + 1) := rpow_alpha_succ_of_one_lt hx₀_pos hα r
    have hr2_eq : (x_j r) ^ (α ^ 2) = x_j (r + 2) := rpow_alpha_sq_of_one_lt hx₀_pos hα r
    rw [hr1_eq, hr2_eq] at hstab_r
    have hlog_r : Real.log (x_j r) = α ^ (r : ℝ) * Real.log x₀ := by
      dsimp [x_j]
      exact Real.log_rpow hx₀_pos _
    have hlog_neg : (Real.log (x_j r)) ^ (-c) = (Real.log x₀) ^ (-c) * (α ^ (-c)) ^ r := by
      rw [hlog_r, Real.mul_rpow (Real.rpow_nonneg hα_pos.le _) (by rw [hlog_x₀]; linarith)]
      have hpow_comm : (α ^ (r : ℝ)) ^ (-c) = (α ^ (-c)) ^ r := by
        rw [← Real.rpow_mul hα_pos.le, mul_comm (r : ℝ) (-c), Real.rpow_mul hα_pos.le, Real.rpow_natCast]
      rw [hpow_comm, mul_comm]
    calc
      optTvDist B
          (bindPass B B₁ (passDist B₁ (oddShellPMF (x_j (r + 1)) α) (oddShell (x_j (r + 1)) α)))
          (bindPass B B₁ (passDist B₁ (oddShellPMF (x_j (r + 2)) α) (oddShell (x_j (r + 2)) α)))
          ≤ optTvDist B₁
              (passDist B₁ (oddShellPMF (x_j (r + 1)) α) (oddShell (x_j (r + 1)) α))
              (passDist B₁ (oddShellPMF (x_j (r + 2)) α) (oddShell (x_j (r + 2)) α)) := hdp
      _ ≤ C * (Real.log (x_j r)) ^ (-c) := hstab_r
      _ = C * (Real.log x₀) ^ (-c) * (α ^ (-c)) ^ r := by rw [hlog_neg]; ring
  have hP0_none : P 0 none ≤ C * (Real.log x₀) ^ (-c) := by
    have h0 := (hprop x₀ hx₀_ge_X₀).1
    have h1 : x₀ ^ α = x_j 1 := by
      simp [x_j]
    simpa [P, B, h1] using h0
  have hPj_tv : ∀ j : ℕ, optTvDist B (P 0) (P j) ≤ ∑ r ∈ Finset.range j, optTvDist B (P r) (P (r + 1)) := by
    intro j
    induction j with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      unfold optTvDist
      simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      exact le_trans (optTvDist_triangle B (P 0) (P j) (P (j + 1))) (add_le_add ih le_rfl)
  have hPj_none : ∀ j : ℕ, P j none ≤ δ := by
    intro j
    have hdiff : P j none ≤ P 0 none + optTvDist B (P 0) (P j) := by
      have hab := abs_sub_none_le_optTvDist B (P 0) (P j)
      linarith [(abs_le.mp hab).1]
    have hsum_step :
        ∑ r ∈ Finset.range j, optTvDist B (P r) (P (r + 1)) ≤
          C * (Real.log x₀) ^ (-c) * (1 - α ^ (-c))⁻¹ := by
      calc
        ∑ r ∈ Finset.range j, optTvDist B (P r) (P (r + 1))
            ≤ ∑ r ∈ Finset.range j, C * (Real.log x₀) ^ (-c) * (α ^ (-c)) ^ r :=
              Finset.sum_le_sum fun r _ => hstep_tv r
        _ = C * (Real.log x₀) ^ (-c) * ∑ r ∈ Finset.range j, (α ^ (-c)) ^ r := by
              rw [← Finset.mul_sum]
        _ ≤ C * (Real.log x₀) ^ (-c) * (1 - α ^ (-c))⁻¹ :=
              mul_le_mul_of_nonneg_left (geom_alpha_pow_sum_bound α c hα hc j)
                (mul_nonneg hC.le (Real.rpow_nonneg (by rw [hlog_x₀]; linarith) _))
    have hCM : C * (Real.log x₀) ^ (-c) * M_geo ≤ δ := by
      have hmul := mul_le_mul_of_nonneg_left hlog_pow_le (mul_nonneg hC.le hM_pos.le)
      have heq : C * M_geo * target = δ := by
        dsimp [target]
        have hne : C * M_geo ≠ 0 := by positivity
        field_simp
      calc
        C * (Real.log x₀) ^ (-c) * M_geo = C * M_geo * (Real.log x₀) ^ (-c) := by ring
        _ ≤ C * M_geo * target := hmul
        _ = δ := heq
    have htot : P 0 none + optTvDist B (P 0) (P j) ≤ C * (Real.log x₀) ^ (-c) * M_geo := by
      have : C * (Real.log x₀) ^ (-c) * M_geo =
          C * (Real.log x₀) ^ (-c) + C * (Real.log x₀) ^ (-c) * (1 - α ^ (-c))⁻¹ := by
        dsimp [M_geo]; ring
      linarith [hP0_none, hPj_tv j, hsum_step]
    exact le_trans hdiff (le_trans htot hCM)
  have hshell_bad : ∀ j : ℕ,
      (∑ n ∈ oddShell (x_j (j + 1)) α, if ¬ ∃ t, iterSyracuse t n ≤ B then (n : ℝ)⁻¹ else 0) ≤
        δ * oddShellWeight (x_j (j + 1)) α := by
    intro j
    have hy2 : 2 ≤ x_j (j + 1) := by linarith [hx_j_ge_x₀ (j + 1)]
    have hdiff_gap : ⌈x_j (j + 1)⌉₊ + 2 ≤ ⌈x_j (j + 2)⌉₊ := by
      have hlog_j1 : 4 / (α - 1) ≤ Real.log (x_j (j + 1)) := by
        rw [show Real.log (x_j (j + 1)) = α ^ ((j + 1 : ℕ) : ℝ) * Real.log x₀ from by
          dsimp [x_j]; exact Real.log_rpow hx₀_pos _]
        have h1 : 1 ≤ α ^ ((j + 1 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; exact one_le_pow₀ hα.le
        rw [hlog_x₀]
        nlinarith [hL₀_gap, show 0 ≤ 4 / (α - 1) by positivity]
      have h_mul_sub : 4 ≤ (α - 1) * Real.log (x_j (j + 1)) := by
        have hpos_a : 0 < α - 1 := by linarith
        have := mul_le_mul_of_nonneg_left hlog_j1 hpos_a.le
        have hcancel : (α - 1) * (4 / (α - 1)) = 4 := by field_simp
        linarith
      have hx_diff : 4 ≤ x_j (j + 2) - x_j (j + 1) := by
        have hlog_eq : Real.log (x_j (j + 1) ^ (α - 1)) = (α - 1) * Real.log (x_j (j + 1)) :=
          Real.log_rpow (by linarith [hx_j_ge_x₀ (j + 1)]) _
        have hexp4 : (4 : ℝ) + 1 ≤ x_j (j + 1) ^ (α - 1) := by
          have hexp_ge : Real.exp 4 ≤ Real.exp ((α - 1) * Real.log (x_j (j + 1))) :=
            Real.exp_le_exp.mpr h_mul_sub
          rw [← hlog_eq, Real.exp_log (Real.rpow_pos_of_pos (by linarith [hx_j_ge_x₀ (j + 1)]) _)] at hexp_ge
          have h1e : 5 ≤ Real.exp 4 := by
            have := Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)
            linarith
          linarith
        have hprod : x_j (j + 2) = x_j (j + 1) * x_j (j + 1) ^ (α - 1) := by
          dsimp [x_j]
          rw [← rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1)]
          have hpx : 0 < x₀ ^ α ^ ((j + 1 : ℕ) : ℝ) := by
            have := hx_j_ge_x₀ (j + 1)
            dsimp [x_j] at this
            linarith
          calc
            (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) ^ α
                = (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) + (α - 1)) := by congr 1; ring
            _ = (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) ^ (1 : ℝ) * (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) ^ (α - 1) :=
                  Real.rpow_add hpx _ _
            _ = (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) * (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) ^ (α - 1) := by
                  rw [Real.rpow_one]
        nlinarith [hx_j_ge_x₀ (j + 1)]
      have hc1 : (⌈x_j (j + 1)⌉₊ : ℝ) < x_j (j + 1) + 1 := Nat.ceil_lt_add_one (by linarith)
      have hc2 : x_j (j + 2) ≤ (⌈x_j (j + 2)⌉₊ : ℝ) := Nat.le_ceil _
      have hreal : (⌈x_j (j + 1)⌉₊ : ℝ) + 2 ≤ (⌈x_j (j + 2)⌉₊ : ℝ) := by linarith
      exact_mod_cast hreal
    have hgap' : ⌈x_j (j + 1)⌉₊ + 2 ≤ ⌈(x_j (j + 1)) ^ α⌉₊ := by
      rwa [rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1)]
    have hw_pos : 0 < oddShellWeight (x_j (j + 1)) α := oddShellWeight_pos hy2 hgap'
    have hP_eq :
        P j none * oddShellWeight (x_j (j + 1)) α =
          ∑ n ∈ oddShell (x_j (j + 1)) α, if ¬ ∃ t, iterSyracuse t n ≤ B then (n : ℝ)⁻¹ else 0 := by
      dsimp [P, passDist, oddShellPMF]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hnone : passOpt B n = none
      · have hnot : ¬ ∃ t, iterSyracuse t n ≤ B := (passOpt_eq_none_iff B n).mp hnone
        have hw_ne : oddShellWeight (x_j (j + 1)) α ≠ 0 := ne_of_gt hw_pos
        simp [hnone, hn, hnot]
        field_simp
      · have hex : ∃ t, iterSyracuse t n ≤ B := by
          by_contra hc_not
          exact hnone ((passOpt_eq_none_iff B n).mpr hc_not)
        simp [hnone, hex]
    rw [← hP_eq]
    exact mul_le_mul_of_nonneg_right (hPj_none j) hw_pos.le
  let C_pref : ℝ := (harmonic ⌈x_j 1⌉₊ : ℝ) + 2 * δ
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp tendsto_harmonic_atTop (4 * C_pref / ε))
  refine ⟨B, max (⌈x_j 1⌉₊ + 1) (max N₂ 2), fun N hN => ?_⟩
  have hN_ge_x1 : ⌈x_j 1⌉₊ + 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_N₂ : N₂ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_ge_2 : 2 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hx1_lt_N : x_j 1 < (N : ℝ) := by
    have h1 : x_j 1 ≤ (⌈x_j 1⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈x_j 1⌉₊ : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hN_ge_x1
    linarith
  have hex_gt : ∃ k : ℕ, (N : ℝ) < x_j (k + 1) := by
    let M_k : ℕ := Nat.ceil (((N : ℝ) / L₀) / (α - 1)) + 1
    refine ⟨M_k, ?_⟩
    have h1 : (N : ℝ) < (M_k : ℝ) * (α - 1) * L₀ := by
      have hpos1 : 0 < α - 1 := by linarith
      have hpos2 : 0 < L₀ := by linarith
      have hceil : ((N : ℝ) / L₀) / (α - 1) < (M_k : ℝ) := by
        have := Nat.le_ceil (((N : ℝ) / L₀) / (α - 1))
        dsimp [M_k]; push_cast; linarith
      calc
        (N : ℝ) = (((N : ℝ) / L₀) / (α - 1)) * (α - 1) * L₀ := by field_simp
        _ < (M_k : ℝ) * (α - 1) * L₀ := by
              nlinarith [mul_pos hpos1 hpos2]
    have h2 : (M_k : ℝ) * (α - 1) * L₀ < α ^ ((M_k + 1 : ℕ) : ℝ) * L₀ := by
      have hmk := one_add_mul_le_rpow_nat α hα (M_k + 1)
      have hposL : 0 < L₀ := by linarith
      have hlt : (M_k : ℝ) * (α - 1) < α ^ ((M_k + 1 : ℕ) : ℝ) := by
        push_cast at hmk ⊢
        linarith
      exact mul_lt_mul_of_pos_right hlt hposL
    have hlog_lt : Real.log (N : ℝ) < Real.log (x_j (M_k + 1)) := by
      have hN_le_log : Real.log (N : ℝ) ≤ (N : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < N)
        linarith
      have hlog_x : Real.log (x_j (M_k + 1)) = α ^ ((M_k + 1 : ℕ) : ℝ) * L₀ := by
        dsimp [x_j]
        rw [Real.log_rpow hx₀_pos, hlog_x₀]
      linarith
    exact (Real.log_lt_log_iff (by positivity) (by linarith [hx_j_ge_x₀ (M_k + 1)])).mp hlog_lt
  classical
  let k₀ := Nat.find hex_gt
  have hk₀_gt : (N : ℝ) < x_j (k₀ + 1) := Nat.find_spec hex_gt
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0, zero_add] at hk₀_gt
    linarith [hx1_lt_N, hk₀_gt]
  let J := k₀
  have hxJ_le_N : x_j J ≤ (N : ℝ) := by
    by_contra hgt
    have hmin := Nat.find_min hex_gt (show J - 1 < k₀ by omega)
    rw [show J - 1 + 1 = J by omega] at hmin
    exact hmin (not_le.mp hgt)
  have hN_lt_ceil : N < ⌈x_j (J + 1)⌉₊ := by
    have h1 : (N : ℝ) < (⌈x_j (J + 1)⌉₊ : ℝ) := lt_of_lt_of_le hk₀_gt (Nat.le_ceil _)
    exact_mod_cast h1
  let OddBad : ℕ → Prop := fun n => n % 2 = 1 ∧ ¬ ∃ t, iterSyracuse t n ≤ B
  have hdisj_sum :
      (logWeight OddBad N : ℝ) ≤
        (harmonic ⌈x_j 1⌉₊ : ℝ) +
          δ * (harmonic ⌈x_j (J + 1)⌉₊ : ℝ) := by
    have hrewrite : ∀ M : ℕ,
        (logWeight OddBad M : ℝ) =
          ∑ n ∈ Finset.Ico 1 (M + 1), if OddBad n then (n : ℝ)⁻¹ else 0 := by
      intro M
      rw [logWeight_real_eq_sum]
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        have := Finset.mem_range.mp hi
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i₁ _ i₂ _ h; omega
      · intro n hn
        have := Finset.mem_Ico.mp hn
        exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hN_le_pred : N + 1 ≤ ⌈x_j (J + 1)⌉₊ := hN_lt_ceil
    have hmonoN :
        (logWeight OddBad N : ℝ) ≤
          ∑ n ∈ Finset.Ico 1 ⌈x_j (J + 1)⌉₊, if OddBad n then (n : ℝ)⁻¹ else 0 := by
      rw [hrewrite N]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hN_le_pred) ?_
      intro n _ _
      by_cases h : OddBad n
      · simp only [h, ↓reduceIte]; positivity
      · simp [h]
    have hceil_mono : ∀ r : ℕ, ⌈x_j r⌉₊ ≤ ⌈x_j (r + 1)⌉₊ :=
      fun r => Nat.ceil_mono (hx_j_mono r)
    have hpref1 : 1 ≤ ⌈x_j 1⌉₊ := by
      have := Nat.le_ceil (x_j 1)
      have hx1 : (1 : ℝ) ≤ x_j 1 := by linarith [hx_j_ge_x₀ 1]
      exact_mod_cast le_trans hx1 this
    have hle_1_J1 : ⌈x_j 1⌉₊ ≤ ⌈x_j (J + 1)⌉₊ := by
      have hstep : ∀ d : ℕ, ⌈x_j 1⌉₊ ≤ ⌈x_j (1 + d)⌉₊ := by
        intro d
        induction d with
        | zero => simp
        | succ d ihd => exact le_trans ihd (hceil_mono _)
      simpa [Nat.add_comm] using hstep J
    have hblocks :
        ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (J + 1)⌉₊, (if OddBad n then (n : ℝ)⁻¹ else 0) =
          ∑ j ∈ Finset.range J,
            ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊,
              if OddBad n then (n : ℝ)⁻¹ else 0 := by
      have hgen : ∀ K : ℕ, 1 ≤ K →
          ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (K + 1)⌉₊, (if OddBad n then (n : ℝ)⁻¹ else 0) =
            ∑ j ∈ Finset.range K,
              ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊,
                if OddBad n then (n : ℝ)⁻¹ else 0 := by
        intro K hK
        induction K with
        | zero => omega
        | succ K ih =>
          rcases Nat.eq_or_lt_of_le hK with h1 | hgt
          · have hk0 : K = 0 := by omega
            subst hk0; simp
          · rw [Finset.sum_range_succ, ← ih (by omega)]
            have hle1 : ⌈x_j 1⌉₊ ≤ ⌈x_j (K + 1)⌉₊ := by
              clear ih hK hgt
              induction K with
              | zero => exact le_rfl
              | succ K ihk => exact le_trans ihk (hceil_mono (K + 1))
            exact (Finset.sum_Ico_consecutive _ hle1 (hceil_mono (K + 1))).symm
      exact hgen J hk₀_pos
    have hsplit_ico :
        ∑ n ∈ Finset.Ico 1 ⌈x_j (J + 1)⌉₊, (if OddBad n then (n : ℝ)⁻¹ else 0) =
          (∑ n ∈ Finset.Ico 1 ⌈x_j 1⌉₊, if OddBad n then (n : ℝ)⁻¹ else 0) +
            ∑ j ∈ Finset.range J,
              ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊,
                if OddBad n then (n : ℝ)⁻¹ else 0 := by
      rw [← hblocks, Finset.sum_Ico_consecutive _ hpref1 hle_1_J1]
    have hpref_harm :
        (∑ n ∈ Finset.Ico 1 ⌈x_j 1⌉₊, if OddBad n then (n : ℝ)⁻¹ else 0) ≤
          (harmonic ⌈x_j 1⌉₊ : ℝ) := by
      rw [← logWeight_true ⌈x_j 1⌉₊, logWeight_real_eq_sum]
      calc
        ∑ n ∈ Finset.Ico 1 ⌈x_j 1⌉₊, (if OddBad n then (n : ℝ)⁻¹ else 0)
            ≤ ∑ n ∈ Finset.Ico 1 ⌈x_j 1⌉₊, (n : ℝ)⁻¹ := by
              refine Finset.sum_le_sum fun n _ => ?_
              by_cases h : OddBad n
              · simp [h]
              · simp only [h, ↓reduceIte]; positivity
        _ ≤ ∑ n ∈ Finset.Ico 1 (⌈x_j 1⌉₊ + 1), if True then (n : ℝ)⁻¹ else 0 := by
              simp only [↓reduceIte]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
                (fun _ _ _ => by positivity)
        _ = ∑ i ∈ Finset.range ⌈x_j 1⌉₊, if True then ((i + 1 : ℕ) : ℝ)⁻¹ else 0 := by
              refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
              · intro n hn
                have := Finset.mem_Ico.mp hn
                exact Finset.mem_range.mpr (by omega)
              · intro n₁ hn₁ n₂ hn₂ h
                have h1 := (Finset.mem_Ico.mp hn₁).1
                have h2 := (Finset.mem_Ico.mp hn₂).1
                omega
              · intro i hi
                have hi' := Finset.mem_range.mp hi
                exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro n hn
                have h1 := (Finset.mem_Ico.mp hn).1
                simp only [↓reduceIte]
                rw [show n - 1 + 1 = n by omega]
    have hshell_rewrite : ∀ j : ℕ,
        (∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊,
          if OddBad n then (n : ℝ)⁻¹ else 0) =
          ∑ n ∈ oddShell (x_j (j + 1)) α,
            if ¬ ∃ t, iterSyracuse t n ≤ B then (n : ℝ)⁻¹ else 0 := by
      intro j
      have hr2 : (x_j (j + 1)) ^ α = x_j (j + 2) := rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1)
      dsimp [oddShell, OddBad]
      rw [hr2, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases ho : n % 2 = 1 <;> by_cases hb : ¬ ∃ t, iterSyracuse t n ≤ B <;> simp [ho, hb]
    have hw_sum :
        (∑ j ∈ Finset.range J, oddShellWeight (x_j (j + 1)) α) ≤
          (harmonic ⌈x_j (J + 1)⌉₊ : ℝ) := by
      have hshell_le : ∀ j : ℕ,
          oddShellWeight (x_j (j + 1)) α ≤
            ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊, (n : ℝ)⁻¹ := by
        intro j
        have hr2 : (x_j (j + 1)) ^ α = x_j (j + 2) := rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1)
        dsimp [oddShellWeight, oddShell]
        rw [hr2]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
      have hblock_all :
          (∑ j ∈ Finset.range J,
            ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊, (n : ℝ)⁻¹) =
            ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (J + 1)⌉₊, (n : ℝ)⁻¹ := by
        have hgen : ∀ K : ℕ, 1 ≤ K →
            (∑ j ∈ Finset.range K,
              ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊, (n : ℝ)⁻¹) =
              ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (K + 1)⌉₊, (n : ℝ)⁻¹ := by
          intro K hK
          induction K with
          | zero => omega
          | succ K ih =>
            rcases Nat.eq_or_lt_of_le hK with h1 | hgt
            · have hk0 : K = 0 := by omega
              subst hk0; simp
            · rw [Finset.sum_range_succ, ih (by omega)]
              have hle1 : ⌈x_j 1⌉₊ ≤ ⌈x_j (K + 1)⌉₊ := by
                clear ih hK hgt
                induction K with
                | zero => exact le_rfl
                | succ K ihk => exact le_trans ihk (hceil_mono (K + 1))
              exact Finset.sum_Ico_consecutive _ hle1 (hceil_mono (K + 1))
        exact hgen J hk₀_pos
      calc
        ∑ j ∈ Finset.range J, oddShellWeight (x_j (j + 1)) α
            ≤ ∑ j ∈ Finset.range J,
                ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊, (n : ℝ)⁻¹ :=
              Finset.sum_le_sum fun j _ => hshell_le j
        _ = ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (J + 1)⌉₊, (n : ℝ)⁻¹ := hblock_all
        _ ≤ ∑ n ∈ Finset.Ico 1 (⌈x_j (J + 1)⌉₊ + 1), (n : ℝ)⁻¹ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico hpref1 (by omega)) (fun _ _ _ => by positivity)
        _ = (harmonic ⌈x_j (J + 1)⌉₊ : ℝ) := by
              rw [← logWeight_true ⌈x_j (J + 1)⌉₊, logWeight_real_eq_sum]
              refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
              · intro n hn
                have := Finset.mem_Ico.mp hn
                exact Finset.mem_range.mpr (by omega)
              · intro n₁ hn₁ n₂ hn₂ h
                have h1 := (Finset.mem_Ico.mp hn₁).1
                have h2 := (Finset.mem_Ico.mp hn₂).1
                omega
              · intro i hi
                have := Finset.mem_range.mp hi
                exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro n hn
                have h1 := (Finset.mem_Ico.mp hn).1
                simp [show n - 1 + 1 = n by omega]
    have hsum_shells_bd :
        (∑ j ∈ Finset.range J,
          ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊,
            if OddBad n then (n : ℝ)⁻¹ else 0) ≤
          δ * (harmonic ⌈x_j (J + 1)⌉₊ : ℝ) := by
      calc
        (∑ j ∈ Finset.range J,
          ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊,
            if OddBad n then (n : ℝ)⁻¹ else 0)
            = ∑ j ∈ Finset.range J,
                ∑ n ∈ oddShell (x_j (j + 1)) α,
                  if ¬ ∃ t, iterSyracuse t n ≤ B then (n : ℝ)⁻¹ else 0 :=
              Finset.sum_congr rfl fun j _ => hshell_rewrite j
        _ ≤ ∑ j ∈ Finset.range J, δ * oddShellWeight (x_j (j + 1)) α :=
              Finset.sum_le_sum fun j _ => hshell_bad j
        _ = δ * ∑ j ∈ Finset.range J, oddShellWeight (x_j (j + 1)) α := by
              rw [← Finset.mul_sum]
        _ ≤ δ * (harmonic ⌈x_j (J + 1)⌉₊ : ℝ) :=
              mul_le_mul_of_nonneg_left hw_sum hδ_pos.le
    linarith [hmonoN, hsplit_ico, hpref_harm, hsum_shells_bd]
  have hharm_ceil_le : (harmonic ⌈x_j (J + 1)⌉₊ : ℝ) ≤ 2 + α * (harmonic N : ℝ) := by
    have hxJ1_ge2 : 2 ≤ x_j (J + 1) := by linarith [hx_j_ge_x₀ (J + 1)]
    have hc_pos : (0 : ℝ) < (⌈x_j (J + 1)⌉₊ : ℝ) := by
      have := Nat.le_ceil (x_j (J + 1))
      linarith
    have hc_lt : (⌈x_j (J + 1)⌉₊ : ℝ) ≤ 2 * x_j (J + 1) := by
      have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x_j (J + 1))
      linarith
    have hlog_c : Real.log (⌈x_j (J + 1)⌉₊ : ℝ) ≤ Real.log 2 + Real.log (x_j (J + 1)) := by
      calc
        Real.log (⌈x_j (J + 1)⌉₊ : ℝ) ≤ Real.log (2 * x_j (J + 1)) :=
          Real.log_le_log hc_pos hc_lt
        _ = Real.log 2 + Real.log (x_j (J + 1)) :=
          Real.log_mul (by norm_num) (by linarith)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog_x : Real.log (x_j (J + 1)) = α * Real.log (x_j J) := by
      dsimp [x_j]
      rw [← rpow_alpha_succ_of_one_lt hx₀_pos hα J]
      exact Real.log_rpow (by linarith [hx_j_ge_x₀ J]) α
    have hlog_J_le_N : Real.log (x_j J) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by linarith [hx_j_ge_x₀ J]) hxJ_le_N
    have hlogN_le_harm : Real.log (N : ℝ) ≤ (harmonic N : ℝ) := by
      simpa [Nat.floor_natCast] using log_le_harmonic_floor (N : ℝ) (Nat.cast_nonneg N)
    have h1 := harmonic_le_one_add_log ⌈x_j (J + 1)⌉₊
    linarith [mul_le_mul_of_nonneg_left (le_trans hlog_J_le_N hlogN_le_harm) hα_pos.le]
  have hδ_mul : δ * (harmonic ⌈x_j (J + 1)⌉₊ : ℝ) ≤ 2 * δ + (ε / 4) * (harmonic N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hharm_ceil_le hδ_pos.le
    have heq_eps : δ * (α * (harmonic N : ℝ)) = (ε / 4) * (harmonic N : ℝ) := by
      dsimp [δ]
      have hα_ne : α ≠ 0 := ne_of_gt hα_pos
      field_simp
    linarith
  have hCpref_le : C_pref ≤ (ε / 4) * (harmonic N : ℝ) := by
    have hhm := hN₂ N hN_ge_N₂
    have hmul := mul_le_mul_of_nonneg_left hhm (by linarith : 0 ≤ ε / 4)
    have hcancel : (ε / 4) * (4 * C_pref / ε) = C_pref := by
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      field_simp
    linarith
  dsimp [C_pref] at hCpref_le
  have hharm_nn : (0 : ℝ) ≤ (harmonic N : ℝ) := by
    exact_mod_cast (harmonic_pos_of_pos (by omega : 1 ≤ N)).le
  exact le_trans hdisj_sum (by linarith [hδ_mul, hCpref_le, mul_nonneg hε.le hharm_nn])

theorem firstPassageStabilization_implies_taoAlmostBoundedOrbits
    (hStab : SyracuseFirstPassageStabilization) : TaoAlmostBoundedOrbits :=
  taoTightness_implies_taoAlmostBoundedOrbits
    (oddSyracuseTightness_implies_taoTightness
      (firstPassageStabilization_implies_oddSyracuseTightness hStab))

end

/-! ## 4. Non-Vacuity Above `2^27` -/

/-- Explicit `> 2^27` non-vacuity witness for `passOpt_bind` (`B₀ = 2^27 ≤ B₁ = 2^28`) and
    `oddShellWeight_pos`. -/
example :
    2 ^ 27 < 2 ^ 28 + 1 ∧
    passOpt (2 ^ 27) (2 ^ 28 + 1) = (passOpt (2 ^ 28) (2 ^ 28 + 1)).bind (passOpt (2 ^ 27)) ∧
    0 < oddShellWeight (2 ^ 28 : ℝ) (31 / 30 : ℝ) := by
  refine ⟨by decide, passOpt_bind (by decide) (2 ^ 28 + 1), oddShellWeight_pos (by norm_num) ?_⟩
  set X : ℝ := (2 ^ 28 : ℝ)
  have h1 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by dsimp [X]; norm_num)
  have hpow : X + 4 ≤ X ^ (31 / 30 : ℝ) := by
    have h32 : (3 / 2 : ℝ) ^ (30 : ℝ) ≤ X := by
      dsimp [X]
      rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hroot : (3 / 2 : ℝ) ≤ X ^ (1 / 30 : ℝ) := by
      calc
        (3 / 2 : ℝ) = ((3 / 2 : ℝ) ^ (30 : ℝ)) ^ (1 / 30 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
        _ ≤ X ^ (1 / 30 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h32 (by norm_num)
    have hsplit : X ^ (31 / 30 : ℝ) = X * X ^ (1 / 30 : ℝ) := by
      calc
        X ^ (31 / 30 : ℝ) = X ^ ((1 : ℝ) + (1 / 30 : ℝ)) := by congr 1; norm_num
        _ = X ^ (1 : ℝ) * X ^ (1 / 30 : ℝ) := Real.rpow_add (by dsimp [X]; norm_num) _ _
        _ = X * X ^ (1 / 30 : ℝ) := by rw [Real.rpow_one]
    have hX1 : (8 : ℝ) ≤ X := by dsimp [X]; norm_num
    nlinarith
  have hc2 : X ^ (31 / 30 : ℝ) ≤ (⌈X ^ (31 / 30 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hreal : (⌈X⌉₊ : ℝ) + 2 ≤ (⌈X ^ (31 / 30 : ℝ)⌉₊ : ℝ) :=
    le_trans (add_le_add_left h1.le 2) (le_trans (by linarith : X + 1 + 2 ≤ X + 4) (le_trans hpow hc2))
  have hnat : ⌈X⌉₊ + 2 ≤ ⌈X ^ (31 / 30 : ℝ)⌉₊ := by exact_mod_cast hreal
  simpa [X] using hnat

end

end CollatzSynthesis

/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.Parity
import CollatzLean.TerrasDensity
import CollatzSynthesis.SmoothContinuationBarrier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
# Chamberland (1996): Continuous Extension of the `3x + 1` Problem to the Real Line

Formalization matching exact lemma and theorem numbering of Marc Chamberland,
*"A Continuous Extension of the 3x + 1 Problem to the Real Line"*,
*Dynamics of Continuous, Discrete and Impulsive Systems* **2** (1996), 495–509
(`references.md` key `chamberland1996-dcdis`, archived locally in `dist/papers/chamberland1996.pdf`):

- **`chamberlandF_mapsTo_nonneg` (§1, p. 2):** `ℝ⁺ = [0, ∞)` is invariant under `chamberlandF`.
- **`chamberland_lemma_2_1` (Lemma 2.1, pp. 5–7):** Negative Schwarzian derivative `Sf < 0` on
  `[0, ∞)` (where `f' ≠ 0`), critical non-degeneracy `f'(x) = 0 → f''(x) ≠ 0`, and sharpness
  `Sf (-1 / 10) > 0`.
- **`chamberland_lemma_2_2` (Lemma 2.2, p. 7):** Complete classification of nonnegative fixed points
  `μ₀ = 0 < μ₁ < μ₂ < …` with `n - 1 < μ_n < n` and `μ_n = n - 1/2 + O(1/n)`, plus complete
  classification of all nonnegative critical points `c_n ∈ (μ_n, μ_{n+1})` (`n ≥ 1`) with
  `c_n = n - (2/(π² n))((-1)^n - 1/2) + O(1/n²)`.
- **`chamberland_theorem_3_1` (Theorem 3.1, p. 8):** Invariance of `I₁ = [0, μ₁]`, attracting fixed
  point `0`, repelling fixed point `μ₁`, and `f^k(x) → 0` for all `x ∈ [0, μ₁)`.
- **`chamberland_theorem_3_2` & `chamberland_theorem_3_2_measure_zero` (Theorem 3.2, pp. 8–9):**
  Invariance of `I₂ = [μ₁, μ₃]`, exact critical set `{c₁, c₂}`, attracting `2`-cycles `A₁ = {1, 2}`
  and `A₂ ⊂ (7/6, 6/5) × (2, μ₃)` with unconditional `ω(c₁) = A₂` and `ω(c₂) = A₁`, plus the
  Lebesgue-measure-zero basin partition parameterized on the general bimodal Singer/Blokh–Lyubich
  statement `SingerBlokhLyubichOnI2` (`SingerBlokhLyubichBimodal`, zero custom axioms).
- **`chamberland_theorem_3_3` (Theorem 3.3, p. 9):** Every periodic cycle of `shortcutStep` on `ℤ⁺`
  is an attracting periodic orbit of `chamberlandF`.
- **`chamberland_theorem_4_2` (Theorem 4.2, p. 12):** Period-`3` orbit `{z, f(z), f²(z)} ⊂ (μ₃, μ₅)`
  and uncountability of the bounded unstable set `U_f^0` (proved directly via Cantor coding on a
  disjoint compact horseshoe in `[3, 5]`).
- **`chamberland_theorem_4_3` (Theorem 4.3, p. 13):** For every `ε > 0`,
  `(1, ∞) ⊂ ⋃_{x ∈ (μ₃, μ₃ + ε)} Orb(x)` (where `Orb(x) = {f^k(x) | k ≥ 1}`).
- **`chamberland_theorem_4_4` (Theorem 4.4, p. 13):** Existence of a monotonically increasing
  divergent trajectory in `U_f^∞` (hence `U_f^∞` is infinite).
- **`chamberland_theorem_6_1` (Theorem 6.1, p. 16):** Every `g : [0, ∞) → [0, ∞)` continuous on
  `[0, ∞)` interpolating `shortcutStep` on `ℤ⁺` has a minimal `3`-cycle, a bi-infinite homoclinic
  orbit to `M = max {x ≤ 3 | g(x) = x}`, and a monotonically increasing divergent trajectory.
-/

namespace CollatzSynthesis.Chamberland1996

open Filter Topology CollatzLean

/-! ## 1. Chamberland Map, Periodic Trig Helpers & Exact Derivatives -/

/-- Chamberland's smooth continuation `f(x) = x + 1/4 - (2x + 1)/4 * cos(π x)`. -/
noncomputable def chamberlandF (x : ℝ) : ℝ := chamberlandStep x

/-- First derivative `f'(x) = 1 - cos(π x)/2 + π (2x + 1)/4 * sin(π x)`. -/
noncomputable def chamberlandF' (x : ℝ) : ℝ :=
  1 - Real.cos (Real.pi * x) / 2 + Real.pi * (2 * x + 1) / 4 * Real.sin (Real.pi * x)

/-- Second derivative `f''(x) = π sin(π x) + π² (2x + 1)/4 * cos(π x)`. -/
noncomputable def chamberlandF'' (x : ℝ) : ℝ :=
  Real.pi * Real.sin (Real.pi * x) + Real.pi ^ 2 * (2 * x + 1) / 4 * Real.cos (Real.pi * x)

/-- Third derivative `f'''(x) = (3π²/2) cos(π x) - π³ (2x + 1)/4 * sin(π x)`. -/
noncomputable def chamberlandF''' (x : ℝ) : ℝ :=
  3 * Real.pi ^ 2 / 2 * Real.cos (Real.pi * x) -
    Real.pi ^ 3 * (2 * x + 1) / 4 * Real.sin (Real.pi * x)

/-- Schwarzian derivative `Sf(x) = f'''(x)/f'(x) - (3/2)(f''(x)/f'(x))²`. -/
noncomputable def schwarzianDeriv (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv (deriv g)) x / deriv g x -
    (3 / 2 : ℝ) * (deriv (deriv g) x / deriv g x) ^ 2

lemma chamberlandF_eq (x : ℝ) :
    chamberlandF x = x + 1 / 4 - (2 * x + 1) / 4 * Real.cos (Real.pi * x) := by
  unfold chamberlandF chamberlandStep
  have hcos : Real.cos (Real.pi * x) = 2 * Real.cos (Real.pi * x / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (Real.pi * x / 2)
    rw [show 2 * (Real.pi * x / 2) = Real.pi * x by ring] at h
    exact h
  have hsin : Real.sin (Real.pi * x / 2) ^ 2 = 1 - Real.cos (Real.pi * x / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi * x / 2)]
  rw [hcos, hsin]
  ring

lemma chamberlandF_nat (n : ℕ) : chamberlandF n = (shortcutStep n : ℝ) := chamberlandStep_nat n

lemma continuous_chamberlandF : Continuous chamberlandF := chamberlandStep_continuous

lemma continuous_chamberlandF' : Continuous chamberlandF' := by
  unfold chamberlandF'
  exact ((continuous_const.sub ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const 2)).add
    (((continuous_const.mul ((continuous_const.mul continuous_id).add continuous_const)).div_const 4).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))))

lemma chamberlandF_ge_half {x : ℝ} (hx : 0 ≤ x) : x / 2 ≤ chamberlandF x := by
  rw [chamberlandF_eq]
  have hx2p_nn : 0 ≤ (2 * x + 1) / 4 := by linarith
  nlinarith [Real.cos_le_one (Real.pi * x), hx2p_nn]

/-- Invariance of `ℝ⁺ = [0, ∞)` under `chamberlandF` (Chamberland 1996, §1, p. 2). -/
theorem chamberlandF_mapsTo_nonneg : Set.MapsTo chamberlandF (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
  fun x hx => le_trans (by linarith [Set.mem_Ici.mp hx]) (chamberlandF_ge_half hx)

private lemma cos_add_nat_two_pi (x : ℝ) (k : ℕ) :
    Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_two_pi, ih]

private lemma sin_add_nat_two_pi (x : ℝ) (k : ℕ) :
    Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_two_pi, ih]

private lemma cos_nat_two_pi (k : ℕ) : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
  have h := cos_add_nat_two_pi 0 k
  rwa [zero_add, Real.cos_zero] at h

private lemma sin_nat_two_pi (k : ℕ) : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
  have h := sin_add_nat_two_pi 0 k
  rwa [zero_add, Real.sin_zero] at h

lemma hasDerivAt_chamberlandF (x : ℝ) :
    HasDerivAt chamberlandF (chamberlandF' x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t + 1 / 4) 1 x := (hasDerivAt_id' x).add_const (1 / 4 : ℝ)
  have h2a : HasDerivAt (fun t : ℝ => (2 * t + 1) / 4) (2 * 1 / 4) x :=
    (((hasDerivAt_id' x).const_mul (2 : ℝ)).add_const (1 : ℝ)).div_const (4 : ℝ)
  have h2b : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
      (-Real.sin (Real.pi * x) * (Real.pi * 1)) x :=
    ((hasDerivAt_id' x).const_mul Real.pi).cos
  have hfun : chamberlandF =
      (fun t : ℝ => t + 1 / 4) - (fun t : ℝ => (2 * t + 1) / 4) * (fun t : ℝ => Real.cos (Real.pi * t)) :=
    funext chamberlandF_eq
  rw [hfun]
  exact (h1.sub (h2a.mul h2b)).congr_deriv (by unfold chamberlandF'; ring)

lemma hasDerivAt_chamberlandF' (x : ℝ) :
    HasDerivAt chamberlandF' (chamberlandF'' x) x := by
  have hin : HasDerivAt (fun t : ℝ => Real.pi * t) (Real.pi * 1) x :=
    (hasDerivAt_id' x).const_mul Real.pi
  have h1 : HasDerivAt (fun t : ℝ => 1 - Real.cos (Real.pi * t) / 2)
      (0 - (-Real.sin (Real.pi * x) * (Real.pi * 1)) / 2) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hin.cos.div_const 2)
  have hlin : HasDerivAt (fun t : ℝ => Real.pi * (2 * t + 1) / 4) (Real.pi * (2 * 1) / 4) x :=
    ((((hasDerivAt_id' x).const_mul (2 : ℝ)).add_const (1 : ℝ)).const_mul Real.pi).div_const 4
  have hfun : chamberlandF' =
      (fun t : ℝ => 1 - Real.cos (Real.pi * t) / 2) +
        (fun t : ℝ => Real.pi * (2 * t + 1) / 4) * (fun t : ℝ => Real.sin (Real.pi * t)) := rfl
  rw [hfun]
  exact (h1.add (hlin.mul hin.sin)).congr_deriv (by unfold chamberlandF''; ring)

lemma hasDerivAt_chamberlandF'' (x : ℝ) :
    HasDerivAt chamberlandF'' (chamberlandF''' x) x := by
  have hin : HasDerivAt (fun t : ℝ => Real.pi * t) (Real.pi * 1) x :=
    (hasDerivAt_id' x).const_mul Real.pi
  have h1 : HasDerivAt (fun t : ℝ => Real.pi * Real.sin (Real.pi * t))
      (Real.pi * (Real.cos (Real.pi * x) * (Real.pi * 1))) x := hin.sin.const_mul Real.pi
  have hlin : HasDerivAt (fun t : ℝ => Real.pi ^ 2 * (2 * t + 1) / 4)
      (Real.pi ^ 2 * (2 * 1) / 4) x :=
    ((((hasDerivAt_id' x).const_mul (2 : ℝ)).add_const (1 : ℝ)).const_mul (Real.pi ^ 2)).div_const 4
  have hfun : chamberlandF'' =
      (fun t : ℝ => Real.pi * Real.sin (Real.pi * t)) +
        (fun t : ℝ => Real.pi ^ 2 * (2 * t + 1) / 4) * (fun t : ℝ => Real.cos (Real.pi * t)) := rfl
  rw [hfun]
  exact (h1.add (hlin.mul hin.cos)).congr_deriv (by unfold chamberlandF'''; ring)

@[simp]
lemma deriv_chamberlandF (x : ℝ) : deriv chamberlandF x = chamberlandF' x :=
  (hasDerivAt_chamberlandF x).deriv

@[simp]
lemma deriv2_chamberlandF (x : ℝ) : deriv (deriv chamberlandF) x = chamberlandF'' x := by
  rw [show deriv chamberlandF = chamberlandF' from funext deriv_chamberlandF]
  exact (hasDerivAt_chamberlandF' x).deriv

@[simp]
lemma deriv3_chamberlandF (x : ℝ) : deriv (deriv (deriv chamberlandF)) x = chamberlandF''' x := by
  rw [show deriv (deriv chamberlandF) = chamberlandF'' from funext deriv2_chamberlandF]
  exact (hasDerivAt_chamberlandF'' x).deriv

/-! ## 2. Lemma 2.1: Negative Schwarzian Derivative `Sf < 0` on `ℝ⁺` -/

private lemma schwarzian_num_eq (x : ℝ) :
    2 * chamberlandF' x * chamberlandF''' x - 3 * (chamberlandF'' x) ^ 2 =
      -(Real.pi ^ 2 / 16) *
        ((Real.pi * (2 * x + 1)) ^ 2 * (2 + Real.cos (Real.pi * x) ^ 2) +
          8 * (Real.pi * (2 * x + 1)) * Real.sin (Real.pi * x) * (Real.cos (Real.pi * x) + 1) +
          48 - 48 * Real.cos (Real.pi * x) - 24 * Real.cos (Real.pi * x) ^ 2) := by
  unfold chamberlandF' chamberlandF'' chamberlandF'''
  have hsc : Real.sin (Real.pi * x) ^ 2 = 1 - Real.cos (Real.pi * x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  ring_nf
  rw [show Real.sin (Real.pi * x) ^ 2 = 1 - Real.cos (Real.pi * x) ^ 2 from hsc]
  ring

private lemma schwarzian_num_neg_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    2 * chamberlandF' x * chamberlandF''' x - 3 * (chamberlandF'' x) ^ 2 < 0 := by
  rw [schwarzian_num_eq]
  set u := Real.pi * (2 * x + 1)
  set c := Real.cos (Real.pi * x)
  set s := Real.sin (Real.pi * x)
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hc_lo : -1 ≤ c := Real.neg_one_le_cos _
  have hc_hi : c ≤ 1 := Real.cos_le_one _
  have hs_lo : -1 ≤ s := Real.neg_one_le_sin _
  have hs_hi : s ≤ 1 := Real.sin_le_one _
  have hbracket_pos : 0 < u ^ 2 * (2 + c ^ 2) + 8 * u * s * (c + 1) + 48 - 48 * c - 24 * c ^ 2 := by
    by_cases hx1 : x ≤ 1
    · have hs_nn : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
      have hterm_nn : 0 ≤ 8 * u * s * (c + 1) := by
        have hu_pos : 0 ≤ u := by dsimp [u]; positivity
        have hc1_nn : 0 ≤ c + 1 := by linarith
        positivity
      have hu_ge : Real.pi ≤ u := by dsimp [u]; nlinarith
      have hsq_ge : Real.pi ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith) hu_ge
      have h2c : 0 ≤ 2 + c ^ 2 := by positivity
      have hu_term : Real.pi ^ 2 * (2 + c ^ 2) ≤ u ^ 2 * (2 + c ^ 2) :=
        mul_le_mul_of_nonneg_right hsq_ge h2c
      have hconc : (1 - c) * (c * (24 - Real.pi ^ 2) + (48 - Real.pi ^ 2)) ≥ 0 := by
        have h1c : 0 ≤ 1 - c := by linarith
        have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d4]
        have hlin : 0 < c * (24 - Real.pi ^ 2) + (48 - Real.pi ^ 2) := by nlinarith
        exact mul_nonneg h1c hlin.le
      have hpoly : 3 * Real.pi ^ 2 - 24 ≤ Real.pi ^ 2 * (2 + c ^ 2) + 48 - 48 * c - 24 * c ^ 2 := by
        nlinarith
      have h3pi : 0 < 3 * Real.pi ^ 2 - 24 := by nlinarith
      linarith
    · have hx_gt : 1 < x := lt_of_not_ge hx1
      have hu_gt : 3 * Real.pi < u := by dsimp [u]; nlinarith
      have hu_num : 9.4245 < u := by linarith
      have hsc_bd : -2 ≤ s * (c + 1) := by nlinarith
      have h8us : -16 * u ≤ 8 * u * s * (c + 1) := by
        have hu_pos : 0 < u := by linarith
        nlinarith
      have hc2_ge : 2 * u ^ 2 ≤ u ^ 2 * (2 + c ^ 2) := by
        have : 0 ≤ u ^ 2 * c ^ 2 := by positivity
        linarith
      have hquad : 0 < 2 * u ^ 2 - 16 * u - 24 := by nlinarith [sq_nonneg (u - 4)]
      have hc_poly : -24 ≤ 48 - 48 * c - 24 * c ^ 2 := by nlinarith [sq_nonneg (c + 1)]
      linarith
  have hpi_sq_pos : 0 < Real.pi ^ 2 / 16 := by positivity
  nlinarith

/-- **Chamberland (1996) Lemma 2.1 (pp. 5–7):**
`chamberlandF` has negative Schwarzian derivative `Sf < 0` everywhere on `[0, ∞)` where
`f' x ≠ 0`, satisfies `f'(x) = 0 → f''(x) ≠ 0` on `[0, ∞)`, and the domain bound is sharp
into the negative half-line (`0 < Sf (-1 / 10)`). -/
theorem chamberland_lemma_2_1 :
    (∀ x : ℝ, 0 ≤ x → deriv chamberlandF x ≠ 0 → schwarzianDeriv chamberlandF x < 0) ∧
    (∀ x : ℝ, 0 ≤ x → deriv chamberlandF x = 0 → deriv (deriv chamberlandF) x ≠ 0) ∧
    0 < schwarzianDeriv chamberlandF (-1 / 10 : ℝ) := by
  have hneg : ∀ x : ℝ, 0 ≤ x → deriv chamberlandF x ≠ 0 → schwarzianDeriv chamberlandF x < 0 := by
    intro x hx hne
    unfold schwarzianDeriv
    rw [deriv3_chamberlandF, deriv2_chamberlandF, deriv_chamberlandF]
    have hne' : chamberlandF' x ≠ 0 := by simpa using hne
    have hfp2 : 0 < chamberlandF' x ^ 2 := sq_pos_of_ne_zero hne'
    have hnum := schwarzian_num_neg_of_nonneg hx
    have hdiv :
        chamberlandF''' x / chamberlandF' x - (3 / 2 : ℝ) * (chamberlandF'' x / chamberlandF' x) ^ 2 =
          (2 * chamberlandF' x * chamberlandF''' x - 3 * chamberlandF'' x ^ 2) /
            (2 * chamberlandF' x ^ 2) := by
      field_simp [hne']
    rw [hdiv]
    exact div_neg_of_neg_of_pos hnum (by positivity)
  have hnondeg : ∀ x : ℝ, 0 ≤ x → deriv chamberlandF x = 0 → deriv (deriv chamberlandF) x ≠ 0 := by
    intro x hx h0 h2
    rw [deriv_chamberlandF] at h0
    rw [deriv2_chamberlandF] at h2
    have hnum := schwarzian_num_neg_of_nonneg hx
    rw [h0, h2] at hnum
    linarith
  refine ⟨hneg, hnondeg, ?_⟩
  unfold schwarzianDeriv
  rw [deriv3_chamberlandF, deriv2_chamberlandF, deriv_chamberlandF]
  set x₀ : ℝ := -1 / 10
  set t : ℝ := Real.pi / 10
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_lt : t < 0.3142 := by dsimp [t]; linarith [Real.pi_lt_d4]
  have ht_gt : 0.3141 < t := by dsimp [t]; linarith [Real.pi_gt_d4]
  have hc_cos : Real.cos (Real.pi * x₀) = Real.cos t := by
    rw [show Real.pi * x₀ = -t by dsimp [x₀, t]; ring, Real.cos_neg]
  have hs_sin : Real.sin (Real.pi * x₀) = -Real.sin t := by
    rw [show Real.pi * x₀ = -t by dsimp [x₀, t]; ring, Real.sin_neg]
  have hc_lo : 0.95 < Real.cos t := by
    have := Real.one_sub_sq_div_two_le_cos (x := t); nlinarith
  have hc_hi : Real.cos t < 0.953 := by
    have ht2_sq : (t / 2) ^ 2 < 0.025 := by nlinarith
    have ht2_cube : (t / 2) ^ 3 < 0.004 := by nlinarith
    have hsin2 : t / 2 - (t / 2) ^ 3 / 6 < Real.sin (t / 2) := Real.sin_gt_sub_cube (by positivity)
    have hsin_nn : (0.156 : ℝ) < Real.sin (t / 2) := by linarith
    have hsq : (0.156 : ℝ) ^ 2 < Real.sin (t / 2) ^ 2 := by nlinarith
    have hcos_id : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    linarith
  have hs_lo : 0.308 < Real.sin t := by
    have := Real.sin_gt_sub_cube ht_pos
    have htsq : t ^ 2 < 0.1 := by nlinarith
    have htcube : t ^ 3 < 0.032 := by nlinarith
    linarith
  have hs_hi : Real.sin t ≤ 0.3142 := (Real.sin_le ht_pos.le).trans ht_lt.le
  have hfp_pos : 0 < chamberlandF' x₀ := by
    unfold chamberlandF'
    rw [hc_cos, hs_sin, show 2 * x₀ + 1 = 4 / 5 by dsimp [x₀]; norm_num]
    nlinarith [Real.pi_lt_d4]
  have hnum_pos : 0 < 2 * chamberlandF' x₀ * chamberlandF''' x₀ - 3 * chamberlandF'' x₀ ^ 2 := by
    rw [schwarzian_num_eq, hc_cos, hs_sin, show 2 * x₀ + 1 = 4 / 5 by dsimp [x₀]; norm_num]
    set u := Real.pi * (4 / 5 : ℝ)
    have hu_lo : 2.513 < u := by dsimp [u]; linarith [Real.pi_gt_d4]
    have hu_hi : u < 2.5133 := by dsimp [u]; linarith [Real.pi_lt_d4]
    have hpi_sq_pos : 0 < Real.pi ^ 2 / 16 := by positivity
    have hc_sq_lo : 0.9025 < Real.cos t ^ 2 := by nlinarith
    have hc_sq_hi : Real.cos t ^ 2 < 0.9083 := by nlinarith
    have hu_sq_hi : u ^ 2 < 6.317 := by nlinarith
    have htermA : u ^ 2 * (2 + Real.cos t ^ 2) < 18.372 := by
      have : 2 + Real.cos t ^ 2 < 2.9083 := by linarith
      nlinarith
    have htermB : 8 * u * (-Real.sin t) * (Real.cos t + 1) < -12.07 := by
      have h1 : 0.774 < u * Real.sin t := by nlinarith
      have h2 : 1.509 < (u * Real.sin t) * (Real.cos t + 1) := by nlinarith
      linarith
    have hbr_neg :
        u ^ 2 * (2 + Real.cos t ^ 2) + 8 * u * (-Real.sin t) * (Real.cos t + 1) +
          48 - 48 * Real.cos t - 24 * Real.cos t ^ 2 < 0 := by linarith
    nlinarith
  have hdiv :
      chamberlandF''' x₀ / chamberlandF' x₀ - (3 / 2 : ℝ) * (chamberlandF'' x₀ / chamberlandF' x₀) ^ 2 =
        (2 * chamberlandF' x₀ * chamberlandF''' x₀ - 3 * chamberlandF'' x₀ ^ 2) /
          (2 * chamberlandF' x₀ ^ 2) := by
    field_simp [hfp_pos.ne']
  rw [hdiv]
  exact div_pos hnum_pos (by positivity)

/-! ## 3. Lemma 2.2: Fixed Points `μ_n` & Critical Points `c_n` -/

lemma chamberlandF_fixed_iff {x : ℝ} (_hx : 0 ≤ x) :
    chamberlandF x = x ↔ (2 * x + 1) * Real.cos (Real.pi * x) = 1 := by
  rw [chamberlandF_eq]
  constructor <;> intro h <;> linarith

private lemma exists_unique_fixed_odd (k : ℕ) :
    ∃ μ : ℝ, μ ∈ Set.Ioo ((2 * k : ℝ)) ((2 * k : ℝ) + 1 / 2) ∧
      chamberlandF μ = μ ∧
      ∀ y ∈ Set.Icc ((2 * k : ℝ)) ((2 * k : ℝ) + 1), chamberlandF y = y →
        y = μ ∨ (k = 0 ∧ y = 0) := by
  set a : ℝ := (2 * k : ℝ)
  set m : ℝ := a + 1 / 2
  set b : ℝ := a + 1
  let h : ℝ → ℝ := fun x => Real.cos (Real.pi * x) - (2 * x + 1)⁻¹
  let h' : ℝ → ℝ := fun x => -Real.pi * Real.sin (Real.pi * x) + 2 / (2 * x + 1) ^ 2
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hden_cont : ContinuousOn (fun x : ℝ => (2 * x + 1)⁻¹) (Set.Icc a m) :=
    ContinuousOn.inv₀ (((continuous_const.mul continuous_id).add continuous_const).continuousOn)
      fun x hx => by
        have hx0 : 0 ≤ x := le_trans ha_nn hx.1
        exact (by positivity : (0 : ℝ) < 2 * x + 1).ne'
  have hcont : ContinuousOn h (Set.Icc a m) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.sub hden_cont
  have hderiv_h : ∀ x ∈ Set.Icc a m, HasDerivAt h (h' x) x := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans ha_nn hx.1
    have h2x1 : 2 * x + 1 ≠ 0 := by positivity
    have hc : HasDerivAt (fun t => Real.cos (Real.pi * t)) (-Real.sin (Real.pi * x) * (Real.pi * 1)) x :=
      ((hasDerivAt_id' x).const_mul Real.pi).cos
    have hi : HasDerivAt (fun t => (2 * t + 1)⁻¹) (-(2 * 1) / (2 * x + 1) ^ 2) x :=
      (((hasDerivAt_id' x).const_mul (2 : ℝ)).add_const (1 : ℝ)).inv h2x1
    exact (hc.sub hi).congr_deriv (by dsimp [h']; ring)
  have hanti_h' : StrictAntiOn h' (Set.Icc a m) := by
    intro x hx y hy hxy
    have hsin_lt : Real.sin (Real.pi * x) < Real.sin (Real.pi * y) := by
      have sx : Real.sin (Real.pi * x) = Real.sin (Real.pi * (x - a)) := by
        rw [show Real.pi * x = Real.pi * (x - a) + (k : ℝ) * (2 * Real.pi) by dsimp [a]; ring,
          sin_add_nat_two_pi]
      have sy : Real.sin (Real.pi * y) = Real.sin (Real.pi * (y - a)) := by
        rw [show Real.pi * y = Real.pi * (y - a) + (k : ℝ) * (2 * Real.pi) by dsimp [a]; ring,
          sin_add_nat_two_pi]
      rw [sx, sy]
      refine Real.strictMonoOn_sin ?_ ?_ (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a) Real.pi_pos)
      · refine ⟨?_, ?_⟩
        · have := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx.1); linarith [Real.pi_pos]
        · dsimp [m] at hx; nlinarith [hx.2, Real.pi_pos]
      · refine ⟨?_, ?_⟩
        · have := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hy.1); linarith [Real.pi_pos]
        · dsimp [m] at hy; nlinarith [hy.2, Real.pi_pos]
    have hinv_lt : 2 / (2 * y + 1) ^ 2 < 2 / (2 * x + 1) ^ 2 := by
      have hx0 : 0 ≤ x := le_trans ha_nn hx.1
      have hy0 : 0 ≤ y := le_trans ha_nn hy.1
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    dsimp [h']
    nlinarith [Real.pi_pos]
  have hcos_a : Real.cos (Real.pi * a) = 1 := by
    rw [show Real.pi * a = (k : ℝ) * (2 * Real.pi) by dsimp [a]; ring, cos_nat_two_pi]
  have hcos_m : Real.cos (Real.pi * m) = 0 := by
    rw [show Real.pi * m = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by dsimp [m, a]; ring,
      cos_add_nat_two_pi, Real.cos_pi_div_two]
  have hm_neg : h m < 0 := by
    dsimp [h]; rw [hcos_m, zero_sub, neg_lt_zero, inv_pos]
    dsimp [m]; linarith [ha_nn]
  have hex : ∃ μ ∈ Set.Ioo a m, h μ = 0 := by
    by_cases hk0 : k = 0
    · subst hk0
      have hq_pos : 0 < h (1 / 4) := by
        dsimp [h]
        rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]
        norm_num
        have hsq2 : (4 : ℝ) / 3 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      obtain ⟨μ, hμ_icc, hμ_eq⟩ := intermediate_value_Icc' (by dsimp [m, a]; norm_num)
        (hcont.mono (Set.Icc_subset_Icc (by dsimp [a]; norm_num) le_rfl))
        ⟨hm_neg.le, hq_pos.le⟩
      have hμ_ne1 : μ ≠ 1 / 4 := fun h1 => by rw [h1] at hμ_eq; linarith
      have hμ_nem : μ ≠ m := fun h1 => by rw [h1] at hμ_eq; linarith
      have hgt0 : (0 : ℝ) < μ := lt_of_lt_of_le (by norm_num) hμ_icc.1
      exact ⟨μ, ⟨by dsimp [a]; simpa using hgt0, lt_of_le_of_ne hμ_icc.2 hμ_nem⟩, hμ_eq⟩
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have ha_pos : 0 < h a := by
        dsimp [h]; rw [hcos_a]
        have : (2 * a + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by dsimp [a]; linarith)
        linarith
      obtain ⟨μ, hμ_icc, hμ_eq⟩ := intermediate_value_Icc' (by dsimp [m]; linarith : a ≤ m)
        hcont ⟨hm_neg.le, ha_pos.le⟩
      have hμ_nea : μ ≠ a := fun h1 => by rw [h1] at hμ_eq; linarith
      have hμ_nem : μ ≠ m := fun h1 => by rw [h1] at hμ_eq; linarith
      exact ⟨μ, ⟨lt_of_le_of_ne hμ_icc.1 hμ_nea.symm, lt_of_le_of_ne hμ_icc.2 hμ_nem⟩, hμ_eq⟩
  obtain ⟨μ, hμ_ioo, hμ_zero⟩ := hex
  have hμ_fix : chamberlandF μ = μ := by
    have hμ0 : 0 ≤ μ := le_trans ha_nn hμ_ioo.1.le
    refine (chamberlandF_fixed_iff hμ0).mpr ?_
    dsimp [h] at hμ_zero
    have h2μ : 2 * μ + 1 ≠ 0 := by linarith
    have : Real.cos (Real.pi * μ) = (2 * μ + 1)⁻¹ := by linarith
    rw [this, mul_inv_cancel₀ h2μ]
  refine ⟨μ, hμ_ioo, hμ_fix, fun y hy hy_fix => ?_⟩
  have hy0 : 0 ≤ y := le_trans ha_nn hy.1
  have hy_mem_am : y ∈ Set.Icc a m := by
    by_contra hnot
    have hym : m < y := lt_of_not_ge fun hle => hnot ⟨hy.1, hle⟩
    have hcos_nonpos : Real.cos (Real.pi * y) ≤ 0 := by
      have heq : Real.cos (Real.pi * y) = Real.cos (Real.pi * (y - a)) := by
        rw [show Real.pi * y = Real.pi * (y - a) + (k : ℝ) * (2 * Real.pi) by dsimp [a]; ring,
          cos_add_nat_two_pi]
      rw [heq]
      have hya_lo : 1 / 2 < y - a := by dsimp [m] at hym; linarith
      have hya_hi : y - a ≤ 1 := by dsimp [b, a] at hy; linarith [hy.2]
      apply Real.cos_nonpos_of_pi_div_two_le_of_le
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    have hprod : (2 * y + 1) * Real.cos (Real.pi * y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hcos_nonpos
    linarith [(chamberlandF_fixed_iff hy0).mp hy_fix]
  have hy_h0 : h y = 0 := by
    dsimp [h]
    have h2y : 2 * y + 1 ≠ 0 := by linarith
    have : (2 * y + 1) * Real.cos (Real.pi * y) = 1 := (chamberlandF_fixed_iff hy0).mp hy_fix
    field_simp [h2y]
    linarith
  by_cases hy0_eq : k = 0 ∧ y = 0
  · exact Or.inr hy0_eq
  · left
    by_contra hne
    have no_three_roots : ∀ u v w : ℝ, u ∈ Set.Icc a m → v ∈ Set.Icc a m → w ∈ Set.Icc a m →
        u < v → v < w → h u ≥ 0 → h v = 0 → h w = 0 → False := by
      intro u v w hu _ hw huv hvw hu_ge hv0 hw0
      obtain ⟨ξ₂, hξ2_mem, hξ2_zero⟩ := exists_deriv_eq_zero hvw
        (hcont.mono (Set.Icc_subset_Icc (by linarith [hu.1, huv]) hw.2)) (by rw [hv0, hw0])
      have hξ2_h' : h' ξ₂ = 0 := by
        have hd := hderiv_h ξ₂ ⟨le_trans (hu.1.trans huv.le) hξ2_mem.1.le, le_trans hξ2_mem.2.le hw.2⟩
        rw [hd.deriv] at hξ2_zero; exact hξ2_zero
      obtain ⟨ξ₁, hξ1_mem, hξ1_slope⟩ := exists_deriv_eq_slope h huv
        (hcont.mono (Set.Icc_subset_Icc hu.1 (by linarith [hw.2, hvw])))
        (fun z hz => (hderiv_h z ⟨le_trans hu.1 hz.1.le, le_trans hz.2.le (by linarith [hw.2, hvw])⟩).differentiableAt.differentiableWithinAt)
      have hξ1_h' : h' ξ₁ ≤ 0 := by
        have hd := hderiv_h ξ₁ ⟨le_trans hu.1 hξ1_mem.1.le, le_trans hξ1_mem.2.le (by linarith [hw.2, hvw])⟩
        rw [hd.deriv] at hξ1_slope
        rw [hv0, zero_sub] at hξ1_slope
        have : -h u / (v - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith
      have hlt_h' := hanti_h' ⟨le_trans hu.1 hξ1_mem.1.le, le_trans hξ1_mem.2.le (by linarith [hw.2, hvw])⟩
        ⟨le_trans (hu.1.trans huv.le) hξ2_mem.1.le, le_trans hξ2_mem.2.le hw.2⟩ (lt_trans hξ1_mem.2 hξ2_mem.1)
      linarith
    have hy_gt_a : a < y := by
      rcases eq_or_lt_of_le hy_mem_am.1 with rfl | hgt
      · rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact absurd ⟨rfl, by simp [a]⟩ hy0_eq
        · have : 0 < h a := by
            dsimp [h]; rw [hcos_a]
            have : (2 * a + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by dsimp [a]; linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hkpos])
            linarith
          linarith
      · exact hgt
    have ha_ge : 0 ≤ h a := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · dsimp [h, a]; simp
      · dsimp [h]; rw [hcos_a]
        have : (2 * a + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by dsimp [a]; linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hkpos])
        linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact no_three_roots a y μ ⟨le_rfl, (by dsimp [m]; linarith)⟩ hy_mem_am
        ⟨hμ_ioo.1.le, hμ_ioo.2.le⟩ hy_gt_a hlt ha_ge hy_h0 hμ_zero
    · exact no_three_roots a μ y ⟨le_rfl, (by dsimp [m]; linarith)⟩
        ⟨hμ_ioo.1.le, hμ_ioo.2.le⟩ hy_mem_am hμ_ioo.1 hgt ha_ge hμ_zero hy_h0

private lemma exists_unique_fixed_even (k : ℕ) (hk : 1 ≤ k) :
    ∃ μ : ℝ, μ ∈ Set.Ioo ((2 * k : ℝ) - 1 / 2) ((2 * k : ℝ)) ∧
      chamberlandF μ = μ ∧
      ∀ y ∈ Set.Icc ((2 * k : ℝ) - 1) ((2 * k : ℝ)), chamberlandF y = y → y = μ := by
  set a : ℝ := (2 * k : ℝ) - 1
  set m : ℝ := (2 * k : ℝ) - 1 / 2
  set b : ℝ := (2 * k : ℝ)
  let g : ℝ → ℝ := fun x => (2 * x + 1) * Real.cos (Real.pi * x) - 1
  have hb_ge2 : (2 : ℝ) ≤ b := by dsimp [b]; exact_mod_cast (by omega : 2 ≤ 2 * k)
  have ha_nn : 0 ≤ a := by dsimp [a, b] at *; linarith
  have hcont : ContinuousOn g (Set.Icc m b) :=
    ((((continuous_const.mul continuous_id).add continuous_const).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub continuous_const).continuousOn
  have hcos_m : Real.cos (Real.pi * m) = 0 := by
    rw [show Real.pi * m = -Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by dsimp [m]; ring,
      cos_add_nat_two_pi, show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have hcos_b : Real.cos (Real.pi * b) = 1 := by
    rw [show Real.pi * b = (k : ℝ) * (2 * Real.pi) by dsimp [b]; ring, cos_nat_two_pi]
  have hm_neg : g m < 0 := by dsimp [g]; rw [hcos_m]; norm_num
  have hb_pos : 0 < g b := by dsimp [g]; rw [hcos_b]; linarith
  have hm_lt_b : m < b := by dsimp [m, b]; linarith
  have hstrict_mono : StrictMonoOn g (Set.Icc m b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc m b) hcont
    intro x hx
    rw [interior_Icc] at hx
    have ha' : HasDerivAt (fun t => 2 * t + 1) (2 * 1) x :=
      ((hasDerivAt_id' x).const_mul (2 : ℝ)).add_const (1 : ℝ)
    have hcb : HasDerivAt (fun t => Real.cos (Real.pi * t)) (-Real.sin (Real.pi * x) * (Real.pi * 1)) x :=
      ((hasDerivAt_id' x).const_mul Real.pi).cos
    have hd : HasDerivAt (fun t => (2 * t + 1) * Real.cos (Real.pi * t) - 1)
        (2 * 1 * Real.cos (Real.pi * x) + (2 * x + 1) * (-Real.sin (Real.pi * x) * (Real.pi * 1))) x :=
      (ha'.mul hcb).sub_const 1
    have hg_eq : g = fun t => (2 * t + 1) * Real.cos (Real.pi * t) - 1 := rfl
    rw [hg_eq, hd.deriv]
    have hxb1 : -(1 / 2 : ℝ) < x - b := by dsimp [m, b] at hx; linarith [hx.1]
    have hxb2 : x - b < 0 := by dsimp [b] at hx; linarith [hx.2]
    have hx_sin : Real.sin (Real.pi * x) < 0 := by
      have heq : Real.sin (Real.pi * x) = Real.sin (Real.pi * (x - b)) := by
        rw [show Real.pi * x = Real.pi * (x - b) + (k : ℝ) * (2 * Real.pi) by dsimp [b]; ring,
          sin_add_nat_two_pi]
      rw [heq]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos hxb2)
        (by nlinarith [Real.pi_pos])
    have hx_cos : 0 < Real.cos (Real.pi * x) := by
      have heq : Real.cos (Real.pi * x) = Real.cos (Real.pi * (x - b)) := by
        rw [show Real.pi * x = Real.pi * (x - b) + (k : ℝ) * (2 * Real.pi) by dsimp [b]; ring,
          cos_add_nat_two_pi]
      rw [heq]
      apply Real.cos_pos_of_mem_Ioo
      exact ⟨by nlinarith [Real.pi_pos], lt_trans (mul_neg_of_pos_of_neg Real.pi_pos hxb2) (by positivity)⟩
    have hx_pos : 0 < 2 * x + 1 := by dsimp [m, b] at *; linarith [hx.1]
    have hterm : 0 < -(Real.pi * (2 * x + 1) * Real.sin (Real.pi * x)) := by
      rw [show -(Real.pi * (2 * x + 1) * Real.sin (Real.pi * x)) =
        (Real.pi * (2 * x + 1)) * (-Real.sin (Real.pi * x)) by ring]
      exact mul_pos (mul_pos Real.pi_pos hx_pos) (neg_pos.mpr hx_sin)
    linarith [mul_pos two_pos hx_cos]
  obtain ⟨μ, hμ_icc, hμ_zero⟩ := intermediate_value_Icc hm_lt_b.le hcont ⟨hm_neg.le, hb_pos.le⟩
  have hμ_nem : μ ≠ m := fun h1 => by rw [h1] at hμ_zero; linarith
  have hμ_neb : μ ≠ b := fun h1 => by rw [h1] at hμ_zero; linarith
  have hμ_ioo : μ ∈ Set.Ioo m b := ⟨lt_of_le_of_ne hμ_icc.1 hμ_nem.symm, lt_of_le_of_ne hμ_icc.2 hμ_neb⟩
  have hμ_fix : chamberlandF μ = μ := by
    have hμ0 : 0 ≤ μ := by dsimp [m, b] at *; linarith [hμ_ioo.1]
    exact (chamberlandF_fixed_iff hμ0).mpr (by dsimp [g] at hμ_zero; linarith)
  refine ⟨μ, hμ_ioo, hμ_fix, fun y hy hy_fix => ?_⟩
  have hy0 : 0 ≤ y := le_trans ha_nn hy.1
  have hyg : g y = 0 := by dsimp [g]; linarith [(chamberlandF_fixed_iff hy0).mp hy_fix]
  have hy_mb : y ∈ Set.Icc m b := by
    by_contra hnot
    have hym : y < m := lt_of_not_ge fun hle => hnot ⟨hle, hy.2⟩
    have hcos_nonpos : Real.cos (Real.pi * y) ≤ 0 := by
      have heq : Real.cos (Real.pi * y) = Real.cos (Real.pi * (y - b)) := by
        rw [show Real.pi * y = Real.pi * (y - b) + (k : ℝ) * (2 * Real.pi) by dsimp [b]; ring,
          cos_add_nat_two_pi]
      rw [heq, ← Real.cos_neg]
      have hyb1 : -(1 : ℝ) ≤ y - b := by dsimp [a, b] at hy; linarith [hy.1]
      have hyb2 : y - b ≤ -(1 / 2 : ℝ) := by dsimp [m, b] at hym; linarith
      apply Real.cos_nonpos_of_pi_div_two_le_of_le
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    have hprod : (2 * y + 1) * Real.cos (Real.pi * y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hcos_nonpos
    dsimp [g] at hyg
    linarith
  exact hstrict_mono.injOn hy_mb hμ_icc (by rw [hyg, hμ_zero])

/-- Chamberland's nonnegative fixed points `μ₀ = 0 < μ₁ < μ₂ < …`. -/
noncomputable def chamberlandMu : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if h : Even (n + 1) then
      Classical.choose (exists_unique_fixed_even ((n + 1) / 2) (by
        rcases h with ⟨r, hr⟩; omega))
    else
      Classical.choose (exists_unique_fixed_odd (n / 2))

private lemma chamberlandMu_succ_odd {k : ℕ} :
    chamberlandMu (2 * k + 1) = Classical.choose (exists_unique_fixed_odd k) := by
  unfold chamberlandMu
  have hne : ¬ Even (2 * k + 1) := by intro ⟨r, hr⟩; omega
  simp only [hne, ↓reduceDIte, show 2 * k / 2 = k by omega]

private lemma chamberlandMu_succ_even {k : ℕ} (hk : 1 ≤ k) :
    chamberlandMu (2 * k) = Classical.choose (exists_unique_fixed_even k hk) := by
  have hm : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
  rcases hm with ⟨m, hm⟩
  rw [hm]
  unfold chamberlandMu
  have hev : Even (m + 1) := ⟨k, by omega⟩
  simp only [hev, ↓reduceDIte]
  have hk_eq : (m + 1) / 2 = k := by omega
  revert hk
  rw [← hk_eq]
  intro _
  rfl

lemma chamberlandMu_spec (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) - 1 < chamberlandMu n ∧ chamberlandMu n < n) ∧
    chamberlandF (chamberlandMu n) = chamberlandMu n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    rw [show k + k = 2 * k by omega, chamberlandMu_succ_even hk]
    have hs := Classical.choose_spec (exists_unique_fixed_even k hk)
    exact ⟨⟨by push_cast; linarith [hs.1.1], by push_cast; exact hs.1.2⟩, hs.2.1⟩
  · rw [chamberlandMu_succ_odd]
    have hs := Classical.choose_spec (exists_unique_fixed_odd k)
    exact ⟨⟨by push_cast at *; linarith [hs.1.1], by push_cast; linarith [hs.1.2]⟩, hs.2.1⟩

lemma chamberlandMu_half_mem (n : ℕ) (hn : 1 ≤ n) :
    (n % 2 = 1 → chamberlandMu n ∈ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) - 1 / 2)) ∧
    (n % 2 = 0 → chamberlandMu n ∈ Set.Ioo ((n : ℝ) - 1 / 2) (n : ℝ)) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [show k + k = 2 * k by omega, chamberlandMu_succ_even hk]
    have hs := Classical.choose_spec (exists_unique_fixed_even k hk)
    push_cast; exact hs.1
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    rw [chamberlandMu_succ_odd]
    have hs := Classical.choose_spec (exists_unique_fixed_odd k)
    push_cast; exact ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩

lemma chamberlandMu_strictMono : StrictMono chamberlandMu := by
  intro a b hab
  cases a with
  | zero =>
    have := (chamberlandMu_spec b hab).1.1
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hab
    rw [show chamberlandMu 0 = 0 from rfl]; linarith
  | succ a =>
    have ha_lt := (chamberlandMu_spec (a + 1) (by omega)).1.2
    have hb_gt := (chamberlandMu_spec b (by omega)).1.1
    have hle : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) - 1 := by
      have : ((a + 1 : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
    linarith

lemma chamberlandMu_exhaustive {x : ℝ} (hx : 0 ≤ x) (hfix : chamberlandF x = x) :
    ∃ n : ℕ, x = chamberlandMu n := by
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [hx0]; rfl⟩
  · set m : ℕ := Nat.floor x
    have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx
    have hx_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hs := Classical.choose_spec (exists_unique_fixed_odd k)
      have hm_eq : (m : ℝ) = (2 * k : ℝ) := by rw [hk]; push_cast; ring
      have hy_eq := hs.2.2 x ⟨by linarith, by linarith⟩ hfix
      rcases hy_eq with hmu | ⟨_, hx_z⟩
      · exact ⟨2 * k + 1, by rw [chamberlandMu_succ_odd, hmu]⟩
      · exact absurd hx_z hx0
    · have hk1 : 1 ≤ k + 1 := by omega
      have hs := Classical.choose_spec (exists_unique_fixed_even (k + 1) hk1)
      have hm_eq : (m : ℝ) = (2 * k + 1 : ℝ) := by rw [hk]; push_cast; ring
      have hx_mem : x ∈ Set.Icc ((2 * ((k + 1 : ℕ) : ℝ)) - 1) ((2 * ((k + 1 : ℕ) : ℝ))) := by
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      exact ⟨2 * (k + 1), by rw [chamberlandMu_succ_even hk1, hs.2.2 x hx_mem hfix]⟩

private lemma chamberlandMu_asym (n : ℕ) (hn : 1 ≤ n) :
    |chamberlandMu n - ((n : ℝ) - 1 / 2)| ≤ 1 / (Real.pi * n) := by
  set μ := chamberlandMu n
  have hspec := chamberlandMu_spec n hn
  have h2mu_pos : 0 < 2 * μ + 1 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [hspec.1.1]
  have hcos : Real.cos (Real.pi * μ) = 1 / (2 * μ + 1) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hfix := (chamberlandF_fixed_iff (by linarith [hspec.1.1])).mp hspec.2
    exact eq_div_of_mul_eq h2mu_pos.ne' (by linarith [hfix])
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h02 : chamberlandF (1 / 5 : ℝ) < (1 / 5 : ℝ) := by
      rw [chamberlandF_eq, show Real.pi * (1 / 5 : ℝ) = Real.pi / 5 by ring, Real.cos_pi_div_five]
      have hsq5 : (2.23 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have h05 : (1 / 2 : ℝ) < chamberlandF (1 / 2 : ℝ) := by
      rw [chamberlandF_eq, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      norm_num
    obtain ⟨r, hr_icc, hr_fix⟩ := intermediate_value_Icc (by norm_num : (1 / 5 : ℝ) ≤ 1 / 2)
      ((continuous_chamberlandF.sub continuous_id).continuousOn)
      (⟨by linarith, by linarith⟩ :
        (0 : ℝ) ∈ Set.Icc (chamberlandF (1 / 5) - 1 / 5) (chamberlandF (1 / 2) - 1 / 2))
    have hr_fix' : chamberlandF r = r := by dsimp at hr_fix; linarith
    have hs := Classical.choose_spec (exists_unique_fixed_odd 0)
    have huniq := hs.2.2 r ⟨by norm_num; linarith [hr_icc.1], by norm_num; linarith [hr_icc.2]⟩ hr_fix'
    have hr_eq_mu1 : r = chamberlandMu 1 := by
      rcases huniq with h | ⟨_, h0⟩
      · rw [show (1 : ℕ) = 2 * 0 + 1 by decide, chamberlandMu_succ_odd]; exact h
      · exfalso; linarith [hr_icc.1]
    have habs : |chamberlandMu 1 - ((1 : ℕ) - 1 / 2 : ℝ)| ≤ 3 / 10 := by
      rw [← hr_eq_mu1]
      norm_num
      rw [abs_le]
      constructor <;> linarith [hr_icc.1, hr_icc.2]
    have h310 : (3 / 10 : ℝ) ≤ 1 / (Real.pi * (1 : ℕ)) := by
      rw [Nat.cast_one, mul_one, le_div_iff₀ Real.pi_pos]
      nlinarith [Real.pi_lt_d4]
    exact habs.trans h310
  · set δ : ℝ := μ - ((n : ℝ) - 1 / 2)
    have hδ_bd : |δ| ≤ 1 / 2 := by
      rw [abs_le]; exact ⟨by dsimp [δ]; linarith [hspec.1.1], by dsimp [δ]; linarith [hspec.1.2]⟩
    have hcos_sin : |Real.cos (Real.pi * μ)| = |Real.sin (Real.pi * δ)| := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have heq : Real.pi * μ = (Real.pi * δ - Real.pi / 2) + (k : ℝ) * (2 * Real.pi) := by
          dsimp [δ]; push_cast; ring
        rw [heq, cos_add_nat_two_pi, Real.cos_sub_pi_div_two]
      · have heq : Real.pi * μ = (Real.pi * δ + Real.pi / 2) + (k : ℝ) * (2 * Real.pi) := by
          dsimp [δ]; push_cast; ring
        rw [heq, cos_add_nat_two_pi, Real.cos_add_pi_div_two, abs_neg]
    have hsin_abs_eq : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
      rcases le_or_gt 0 δ with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hpos)
          (by nlinarith [Real.pi_pos, hδ_bd, abs_of_nonneg hpos])
      · rw [abs_of_neg hneg, show Real.pi * δ = -(Real.pi * (-δ)) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith))
          (by nlinarith [Real.pi_pos, hδ_bd, abs_of_neg hneg])
    have hsin_lb : 2 * |δ| ≤ Real.sin (Real.pi * |δ|) := by
      have hmul := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg δ)) (by nlinarith [Real.pi_pos])
      have : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by field_simp [Real.pi_ne_zero]
      linarith
    have h2n1_ge3 : (3 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hcos_abs : |Real.cos (Real.pi * μ)| ≤ 1 / (2 * (n : ℝ) - 1) := by
      rw [hcos, abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [hspec.1.1])
    have hsin_le_13 : Real.sin (Real.pi * |δ|) ≤ 1 / 3 := by
      rw [← hsin_abs_eq, ← hcos_sin]
      exact hcos_abs.trans (one_div_le_one_div_of_le (by norm_num) h2n1_ge3)
    have hpiδ_lt_1 : Real.pi * |δ| ≤ 1 := by
      have : 2 * |δ| ≤ 1 / 3 := hsin_lb.trans hsin_le_13
      nlinarith [Real.pi_lt_d4, abs_nonneg δ]
    have hsin_gt : (5 / 6 : ℝ) * (Real.pi * |δ|) ≤ Real.sin (Real.pi * |δ|) := by
      rcases eq_or_lt_of_le (mul_nonneg Real.pi_pos.le (abs_nonneg δ)) with h0 | hpos
      · rw [← h0]; norm_num
      · have hsub := Real.sin_gt_sub_cube hpos
        have htsq : (Real.pi * |δ|) ^ 2 ≤ 1 := by nlinarith
        have hcub : (Real.pi * |δ|) ^ 3 / 6 ≤ (1 / 6 : ℝ) * (Real.pi * |δ|) := by nlinarith
        linarith
    have h56 : (5 / 6 : ℝ) * (Real.pi * |δ|) ≤ (5 / 6 : ℝ) / (n : ℝ) := by
      have hdiv : 1 / (2 * (n : ℝ) - 1) ≤ (5 / 6 : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by exact_mod_cast (by omega : 0 < n))]
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      exact hsin_gt.trans ((hsin_abs_eq ▸ hcos_sin ▸ hcos_abs).trans hdiv)
    have hpi_n_pos : 0 < Real.pi * (n : ℝ) := mul_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < n))
    rw [le_div_iff₀ hpi_n_pos]
    have hn_posR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : Real.pi * |δ| ≤ 1 / (n : ℝ) := by
      rw [show (5 / 6 : ℝ) / (n : ℝ) = (5 / 6 : ℝ) * (1 / (n : ℝ)) by ring] at h56
      linarith
    have := mul_le_mul_of_nonneg_right h1 hn_posR.le
    rw [one_div_mul_cancel hn_posR.ne'] at this
    nlinarith

private lemma chamberlandF'_mu_sign (n : ℕ) (hn : 1 ≤ n) :
    (n % 2 = 1 → 1 / 2 < chamberlandF' (chamberlandMu n)) ∧
    (n % 2 = 0 → chamberlandF' (chamberlandMu n) < 0) := by
  have hspec := chamberlandMu_spec n hn
  have h2mu_pos : 0 < 2 * chamberlandMu n + 1 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [hspec.1.1]
  have hcos : Real.cos (Real.pi * chamberlandMu n) = 1 / (2 * chamberlandMu n + 1) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hfix := (chamberlandF_fixed_iff (by linarith [hspec.1.1])).mp hspec.2
    exact eq_div_of_mul_eq h2mu_pos.ne' (by linarith [hfix])
  constructor
  · intro hodd
    have hmem := (chamberlandMu_half_mem n hn).1 hodd
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hsin_pos : 0 < Real.sin (Real.pi * chamberlandMu (2 * k + 1)) := by
      have heq : Real.sin (Real.pi * chamberlandMu (2 * k + 1)) =
          Real.sin (Real.pi * (chamberlandMu (2 * k + 1) - (2 * k : ℝ))) := by
        rw [show Real.pi * chamberlandMu (2 * k + 1) =
            Real.pi * (chamberlandMu (2 * k + 1) - (2 * k : ℝ)) + (k : ℝ) * (2 * Real.pi) by ring,
          sin_add_nat_two_pi]
      rw [heq]
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by push_cast at hmem; linarith [hmem.1]))
        (by push_cast at hmem; nlinarith [hmem.2, Real.pi_pos])
    unfold chamberlandF'
    rw [hcos]
    have hc_le : 1 / (2 * chamberlandMu (2 * k + 1) + 1) / 2 < 1 / 2 := by
      have : 1 < 2 * chamberlandMu (2 * k + 1) + 1 := by
        have := hspec.1.1; push_cast at this; linarith
      linarith [div_lt_one h2mu_pos |>.mpr this]
    have hterm : 0 < Real.pi * (2 * chamberlandMu (2 * k + 1) + 1) / 4 *
        Real.sin (Real.pi * chamberlandMu (2 * k + 1)) := by
      have := Real.pi_pos; positivity
    linarith
  · intro heven
    have hmem := (chamberlandMu_half_mem n hn).2 heven
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have hk : 1 ≤ k := by omega
    have h2mu_ge4 : (4 : ℝ) < 2 * chamberlandMu (2 * k) + 1 := by
      have hk2 : (2 : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : 2 ≤ 2 * k)
      push_cast at hmem; linarith [hmem.1]
    have hcos_le : Real.cos (Real.pi * chamberlandMu (2 * k)) < 1 / 4 := by
      rw [hcos, div_lt_iff₀ h2mu_pos]; linarith
    have hcos_pos : 0 < Real.cos (Real.pi * chamberlandMu (2 * k)) := by rw [hcos]; positivity
    have hsin_neg : Real.sin (Real.pi * chamberlandMu (2 * k)) < 0 := by
      have heq : Real.sin (Real.pi * chamberlandMu (2 * k)) =
          Real.sin (Real.pi * (chamberlandMu (2 * k) - (2 * k : ℝ))) := by
        rw [show Real.pi * chamberlandMu (2 * k) =
            Real.pi * (chamberlandMu (2 * k) - (2 * k : ℝ)) + (k : ℝ) * (2 * Real.pi) by ring,
          sin_add_nat_two_pi]
      rw [heq]
      refine Real.sin_neg_of_neg_of_neg_pi_lt
        (mul_neg_of_pos_of_neg Real.pi_pos (by push_cast at hmem; linarith [hmem.2]))
        (by push_cast at hmem; nlinarith [hmem.1, Real.pi_pos])
    have hsin_sq : 15 / 16 < Real.sin (Real.pi * chamberlandMu (2 * k)) ^ 2 := by
      have hsq : Real.cos (Real.pi * chamberlandMu (2 * k)) ^ 2 < 1 / 16 := by nlinarith
      linarith [Real.sin_sq_add_cos_sq (Real.pi * chamberlandMu (2 * k))]
    have hsin_lt : Real.sin (Real.pi * chamberlandMu (2 * k)) < -(3 / 4 : ℝ) := by nlinarith
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    unfold chamberlandF'
    have hterm_neg :
        Real.pi * (2 * chamberlandMu (2 * k) + 1) / 4 * Real.sin (Real.pi * chamberlandMu (2 * k)) <
          -(9 / 4 : ℝ) := by
      have hfac : (3 : ℝ) < Real.pi * (2 * chamberlandMu (2 * k) + 1) / 4 := by nlinarith
      nlinarith
    nlinarith

private lemma crit_even_ge12 {k : ℕ} (hk12 : 12 ≤ 2 * k) :
    ∃ cn : ℝ, chamberlandMu (2 * k) < cn ∧ cn < chamberlandMu (2 * k + 1) ∧
      deriv chamberlandF cn = 0 ∧
      |cn - (((2 * k : ℕ) : ℝ) - 2 / (Real.pi ^ 2 * (2 * k : ℕ)) * ((-1 : ℝ) ^ (2 * k) - 1 / 2))| ≤
        242 / ((2 * k : ℕ) : ℝ) ^ 2 := by
  set N : ℝ := ((2 * k : ℕ) : ℝ)
  have hn_pos : (0 : ℝ) < N := by dsimp [N]; exact_mod_cast (by omega : 0 < 2 * k)
  have hN12 : (12 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hk12
  have heven1 : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
  set asym : ℝ := N - 1 / (Real.pi ^ 2 * N)
  set lo : ℝ := asym - 1 / (4 * N ^ 2)
  set hi : ℝ := asym + 1 / (4 * N ^ 2)
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hmu_lt_lo : chamberlandMu (2 * k) < lo := by
    have hN_eq : N = ((2 * k : ℕ) : ℝ) := rfl
    have h1 : chamberlandMu (2 * k) ≤ N - 1 / 2 + 1 / (Real.pi * N) := by
      have := (abs_le.mp (chamberlandMu_asym (2 * k) (by omega))).2; linarith
    have hpiN : 1 / (Real.pi * N) ≤ 1 / 36 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h1_asy : 1 / (Real.pi ^ 2 * N) ≤ 1 / 108 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h1_4n2 : 1 / (4 * N ^ 2) ≤ 1 / 576 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    dsimp [lo, asym]; linarith
  have hhi_lt_N : hi < N := by
    dsimp [hi, asym]
    have : 1 / (4 * N ^ 2) < 1 / (Real.pi ^ 2 * N) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpi2 : Real.pi ^ 2 < 10 := by nlinarith
      nlinarith
    linarith
  have hlo_lt_hi : lo < hi := by
    dsimp [lo, hi]
    have : 0 < 1 / (4 * N ^ 2) := by positivity
    linarith
  have hfp_lo : chamberlandF' lo < 0 := by
    set s : ℝ := N - lo
    have hs_eq : s = 1 / (Real.pi ^ 2 * N) + 1 / (4 * N ^ 2) := by dsimp [s, lo, asym]; ring
    have hs_pos : 0 < s := by rw [hs_eq]; positivity
    have hpis_le : Real.pi * s ≤ 1 / N := by
      have h3 : 1 / Real.pi + Real.pi / (4 * N) ≤ 1 := by
        have ha : 1 / Real.pi ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith only [hpi_gt])
        have hb : Real.pi / (4 * N) ≤ 4 / 48 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hpi_lt, hN12]
        linarith only [ha, hb]
      have heq : Real.pi * s = (1 / Real.pi + Real.pi / (4 * N)) / N := by
        rw [hs_eq]; field_simp [Real.pi_ne_zero, hn_pos.ne']
      rw [heq]; exact div_le_div_of_nonneg_right h3 hn_pos.le
    have hsin_eq : Real.sin (Real.pi * lo) = -Real.sin (Real.pi * s) := by
      rw [show Real.pi * lo = -Real.pi * s + (k : ℝ) * (2 * Real.pi) by dsimp [s, N]; push_cast; ring,
        sin_add_nat_two_pi, neg_mul, Real.sin_neg]
    have hcos_eq : Real.cos (Real.pi * lo) = Real.cos (Real.pi * s) := by
      rw [show Real.pi * lo = -Real.pi * s + (k : ℝ) * (2 * Real.pi) by dsimp [s, N]; push_cast; ring,
        cos_add_nat_two_pi, neg_mul, Real.cos_neg]
    have hsin_lb := Real.sin_gt_sub_cube (mul_pos Real.pi_pos hs_pos)
    have hsq_le : (Real.pi * s) ^ 2 ≤ 1 / N ^ 2 := by
      have := mul_self_le_mul_self (mul_pos Real.pi_pos hs_pos).le hpis_le
      simpa [sq, one_div] using this
    have hsin_bd : (1 - 1 / (6 * N ^ 2) : ℝ) * (Real.pi * s) < Real.sin (Real.pi * s) := by
      have hsq_div6 : (Real.pi * s) ^ 2 / 6 ≤ 1 / (6 * N ^ 2) :=
        (div_le_div_of_nonneg_right hsq_le (by norm_num)).trans_eq (by ring)
      have hcub : (Real.pi * s) ^ 3 / 6 ≤ (1 / (6 * N ^ 2)) * (Real.pi * s) := by
        rw [show (Real.pi * s) ^ 3 / 6 = ((Real.pi * s) ^ 2 / 6) * (Real.pi * s) by ring]
        exact mul_le_mul_of_nonneg_right hsq_div6 (mul_pos Real.pi_pos hs_pos).le
      linarith only [hsin_lb, hcub]
    unfold chamberlandF'
    rw [hcos_eq, hsin_eq, show lo = N - s by dsimp [s]; ring]
    have hcos_lb : 1 - (Real.pi * s) ^ 2 / 2 ≤ Real.cos (Real.pi * s) := Real.one_sub_sq_div_two_le_cos
    have herr_ub : (Real.pi * s) ^ 2 / 4 ≤ 1 / (2 * N) := by
      have h4 : (Real.pi * s) ^ 2 / 4 ≤ 1 / (4 * N ^ 2) :=
        (div_le_div_of_nonneg_right hsq_le (by norm_num)).trans_eq (by ring)
      exact h4.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hN12]))
    have hfac_lb : Real.pi * N / 2 + Real.pi / 5 ≤ Real.pi * (2 * (N - s) + 1) / 4 := by
      have hpis_ub : Real.pi * s ≤ 1 / 12 := hpis_le.trans (one_div_le_one_div_of_le (by norm_num) hN12)
      have h2s : 2 * s ≤ 1 / 10 := by nlinarith only [hpis_ub, hpi_gt, hs_pos]
      have h1 : N / 2 + 1 / 5 ≤ (2 * (N - s) + 1) / 4 := by linarith only [h2s]
      have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      linarith only [h2]
    have hpis_lb : Real.pi * s = 1 / (Real.pi * N) + Real.pi / (4 * N ^ 2) := by
      rw [hs_eq]; field_simp [Real.pi_ne_zero]
    have hprod1 : (Real.pi * N / 2 + Real.pi / 5) * (Real.pi * s) =
        1 / 2 + Real.pi ^ 2 / (8 * N) + 1 / (5 * N) + Real.pi ^ 2 / (20 * N ^ 2) := by
      rw [hpis_lb]; field_simp [Real.pi_ne_zero, hn_pos.ne']; ring
    have hfac_pos : 0 < Real.pi * (2 * (N - s) + 1) / 4 := by
      have hpis_ub : Real.pi * s ≤ 1 / 12 := hpis_le.trans (one_div_le_one_div_of_le (by norm_num) hN12)
      have hs_ub : s ≤ 1 / 20 := by nlinarith only [hpis_ub, hpi_gt, hs_pos]
      have h2ns : 0 < 2 * (N - s) + 1 := by linarith only [hN12, hs_ub]
      exact div_pos (mul_pos Real.pi_pos h2ns) (by norm_num)
    have h16_pos : (0 : ℝ) ≤ 1 - 1 / (6 * N ^ 2) := by
      have : 1 / (6 * N ^ 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hN12])
      linarith only [this]
    have hmul1 : (Real.pi * N / 2 + Real.pi / 5) * ((1 - 1 / (6 * N ^ 2) : ℝ) * (Real.pi * s)) <
        Real.pi * (2 * (N - s) + 1) / 4 * Real.sin (Real.pi * s) := by
      have hmul_a : (Real.pi * N / 2 + Real.pi / 5) * ((1 - 1 / (6 * N ^ 2) : ℝ) * (Real.pi * s)) ≤
          Real.pi * (2 * (N - s) + 1) / 4 * ((1 - 1 / (6 * N ^ 2) : ℝ) * (Real.pi * s)) :=
        mul_le_mul_of_nonneg_right hfac_lb (mul_nonneg h16_pos (mul_pos Real.pi_pos hs_pos).le)
      have hmul_b : Real.pi * (2 * (N - s) + 1) / 4 * ((1 - 1 / (6 * N ^ 2) : ℝ) * (Real.pi * s)) <
          Real.pi * (2 * (N - s) + 1) / 4 * Real.sin (Real.pi * s) :=
        mul_lt_mul_of_pos_left hsin_bd hfac_pos
      exact lt_of_le_of_lt hmul_a hmul_b
    have hlow_sum : 1 / 2 + Real.pi ^ 2 / (8 * N) + 1 / (5 * N) ≤ (Real.pi * N / 2 + Real.pi / 5) * (Real.pi * s) := by
      rw [hprod1]
      have hnn : 0 ≤ Real.pi ^ 2 / (20 * N ^ 2) := by positivity
      linarith only [hnn]
    have hprod_lb := mul_le_mul_of_nonneg_left hlow_sum h16_pos
    have hsplit : (1 - 1 / (6 * N ^ 2) : ℝ) * (1 / 2 + Real.pi ^ 2 / (8 * N) + 1 / (5 * N)) =
        1 / 2 + (Real.pi ^ 2 / 8 + 1 / 5) / N -
          (1 / (12 * N ^ 2) + (Real.pi ^ 2 / 8 + 1 / 5) / (6 * N ^ 3)) := by ring
    have hmain_pi : (1.4 : ℝ) / N ≤ (Real.pi ^ 2 / 8 + 1 / 5) / N :=
      div_le_div_of_nonneg_right (by nlinarith only [hpi_gt]) hn_pos.le
    have herr_all : 1 / (12 * N ^ 2) + (Real.pi ^ 2 / 8 + 1 / 5) / (6 * N ^ 3) ≤ 1 / (5 * N) := by
      have hA : 1 / (12 * N ^ 2) ≤ 1 / (10 * N) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith only [hN12])
      have hB : (Real.pi ^ 2 / 8 + 1 / 5) / (6 * N ^ 3) ≤ 1 / (10 * N) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpi2 : Real.pi ^ 2 < 10 := by nlinarith only [hpi_lt, Real.pi_pos]
        have hsum_lt : Real.pi ^ 2 / 8 + 1 / 5 < 2 := by linarith only [hpi2]
        have hN2 : 144 ≤ N ^ 2 := by nlinarith only [hN12]
        have hN3 : 144 * N ≤ N ^ 3 := by nlinarith only [hN2, hn_pos]
        nlinarith only [hsum_lt, hN3, hn_pos]
      have hsum10 : 1 / (10 * N) + 1 / (10 * N) = 1 / (5 * N) := by ring
      linarith only [hA, hB, hsum10]
    have hterm_sin : 1 / 2 + 1 / (2 * N) < Real.pi * (2 * (N - s) + 1) / 4 * Real.sin (Real.pi * s) := by
      have hlin : 1 / (2 * N) < (1.4 : ℝ) / N - 1 / (5 * N) := by
        rw [show (1.4 : ℝ) / N - 1 / (5 * N) = (6 / 5 : ℝ) / N by ring,
          div_lt_div_iff₀ (by positivity) hn_pos]
        linarith only [hn_pos]
      have hassoc : (Real.pi * N / 2 + Real.pi / 5) * ((1 - 1 / (6 * N ^ 2) : ℝ) * (Real.pi * s)) =
          (1 - 1 / (6 * N ^ 2) : ℝ) * ((Real.pi * N / 2 + Real.pi / 5) * (Real.pi * s)) := by ring
      rw [hsplit] at hprod_lb
      rw [hassoc] at hmul1
      linarith only [hmul1, hprod_lb, hmain_pi, herr_all, hlin]
    linarith only [hcos_lb, herr_ub, hterm_sin]
  have hfp_hi : 0 < chamberlandF' hi := by
    set s : ℝ := N - hi
    have hs_eq : s = 1 / (Real.pi ^ 2 * N) - 1 / (4 * N ^ 2) := by dsimp [s, hi, asym]; ring
    have hs_pos : 0 < s := by
      rw [hs_eq, sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpi2 : Real.pi ^ 2 < 10 := by nlinarith only [hpi_lt, Real.pi_pos]
      nlinarith only [hpi2, hN12]
    have hsin_eq : Real.sin (Real.pi * hi) = -Real.sin (Real.pi * s) := by
      rw [show Real.pi * hi = -Real.pi * s + (k : ℝ) * (2 * Real.pi) by dsimp [s, N]; push_cast; ring,
        sin_add_nat_two_pi, neg_mul, Real.sin_neg]
    have hcos_eq : Real.cos (Real.pi * hi) = Real.cos (Real.pi * s) := by
      rw [show Real.pi * hi = -Real.pi * s + (k : ℝ) * (2 * Real.pi) by dsimp [s, N]; push_cast; ring,
        cos_add_nat_two_pi, neg_mul, Real.cos_neg]
    have hsin_ub : Real.sin (Real.pi * s) ≤ Real.pi * s :=
      Real.sin_le (mul_nonneg Real.pi_pos.le hs_pos.le)
    have hcos_ub : Real.cos (Real.pi * s) ≤ 1 := Real.cos_le_one _
    unfold chamberlandF'
    rw [hcos_eq, hsin_eq, show hi = N - s by dsimp [s]; ring]
    have hfac_ub : Real.pi * (2 * (N - s) + 1) / 4 ≤ Real.pi * N / 2 + Real.pi / 4 := by
      have h1 : (2 * (N - s) + 1) / 4 ≤ N / 2 + 1 / 4 := by linarith only [hs_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      linarith only [h2]
    have hpis_eq : Real.pi * s = 1 / (Real.pi * N) - Real.pi / (4 * N ^ 2) := by
      rw [hs_eq]; field_simp [Real.pi_ne_zero]
    have hprod : (Real.pi * N / 2 + Real.pi / 4) * (Real.pi * s) =
        1 / 2 - Real.pi ^ 2 / (8 * N) + 1 / (4 * N) - Real.pi ^ 2 / (16 * N ^ 2) := by
      rw [hpis_eq]; field_simp [Real.pi_ne_zero, hn_pos.ne']; ring
    have hfac_pos : 0 ≤ Real.pi * (2 * (N - s) + 1) / 4 := by
      have hs_ub : s ≤ 1 / 20 := by
        rw [hs_eq]
        have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith only [hpi_gt]
        have h1 : 1 / (Real.pi ^ 2 * N) ≤ 1 / 108 :=
          one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hpi2, hN12])
        have h2 : 0 ≤ 1 / (4 * N ^ 2) := by positivity
        linarith only [h1, h2]
      have h2ns : 0 ≤ 2 * (N - s) + 1 := by linarith only [hN12, hs_ub]
      exact div_nonneg (mul_nonneg Real.pi_pos.le h2ns) (by norm_num)
    have hmul_le := mul_le_mul hfac_ub hsin_ub (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by have : Real.pi * s ≤ 1 / 30 := by
            rw [hpis_eq]
            have h37 : 1 / (Real.pi * N) ≤ 1 / 37 :=
              one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hpi_gt, hN12])
            have hpos4 : 0 < Real.pi / (4 * N ^ 2) := by positivity
            linarith only [h37, hpos4]
          linarith only [this, Real.pi_gt_three])) (by positivity)
    have hgap : 1 / (4 * N) < Real.pi ^ 2 / (8 * N) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h9 : 9 < Real.pi ^ 2 := by nlinarith only [hpi_gt]
      nlinarith only [h9, hn_pos]
    have h16 : 0 < Real.pi ^ 2 / (16 * N ^ 2) := by positivity
    linarith only [hcos_ub, hmul_le, hprod, hgap, h16]
  obtain ⟨cn, hcn_icc, hcn_zero⟩ := intermediate_value_Icc hlo_lt_hi.le
    continuous_chamberlandF'.continuousOn
    (⟨hfp_lo.le, hfp_hi.le⟩ : (0 : ℝ) ∈ Set.Icc (chamberlandF' lo) (chamberlandF' hi))
  have hn_lt_mu : N < chamberlandMu (2 * k + 1) := by
    have hspec := (chamberlandMu_spec (2 * k + 1) (by omega)).1.1
    dsimp [N]; push_cast at hspec ⊢; linarith only [hspec]
  refine ⟨cn, lt_of_lt_of_le hmu_lt_lo hcn_icc.1, (lt_of_le_of_lt hcn_icc.2 hhi_lt_N).trans hn_lt_mu,
    by rw [deriv_chamberlandF]; exact hcn_zero, ?_⟩
  rw [show N - 2 / (Real.pi ^ 2 * N) * ((-1 : ℝ) ^ (2 * k) - 1 / 2) = asym by
    rw [heven1]; dsimp [asym]; ring, abs_le]
  have h14 : 1 / (4 * N ^ 2) ≤ 242 / N ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hN2 : 0 < N ^ 2 := by positivity
    nlinarith only [hN2]
  exact ⟨by dsimp [lo] at hcn_icc; linarith only [hcn_icc.1, h14],
    by dsimp [hi] at hcn_icc; linarith only [hcn_icc.2, h14]⟩

private lemma crit_odd_ge12 {k : ℕ} (hk12 : 12 ≤ 2 * k + 1) :
    ∃ cn : ℝ, chamberlandMu (2 * k + 1) < cn ∧ cn < chamberlandMu (2 * k + 2) ∧
      deriv chamberlandF cn = 0 ∧
      |cn - (((2 * k + 1 : ℕ) : ℝ) - 2 / (Real.pi ^ 2 * (2 * k + 1 : ℕ)) *
        ((-1 : ℝ) ^ (2 * k + 1) - 1 / 2))| ≤ 242 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
  set N : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  have hn_pos : (0 : ℝ) < N := by dsimp [N]; exact_mod_cast (by omega : 0 < 2 * k + 1)
  have hN12 : (12 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hk12
  have hodd1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
  set asym : ℝ := N + 3 / (Real.pi ^ 2 * N)
  set lo : ℝ := asym - 1 / (4 * N ^ 2)
  set hi : ℝ := asym + 1 / (4 * N ^ 2)
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hn_lt_lo : N < lo := by
    dsimp [lo, asym]
    have : 1 / (4 * N ^ 2) < 3 / (Real.pi ^ 2 * N) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpi2 : Real.pi ^ 2 < 10 := by nlinarith
      nlinarith
    linarith
  have hhi_lt_mid : hi < N + 1 / 2 := by
    dsimp [hi, asym]
    have h1 : 3 / (Real.pi ^ 2 * N) ≤ 1 / 36 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : 1 / (4 * N ^ 2) ≤ 1 / 576 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hlo_lt_hi : lo < hi := by
    dsimp [lo, hi]
    have : 0 < 1 / (4 * N ^ 2) := by positivity
    linarith
  have hfp_lo : 0 < chamberlandF' lo := by
    set t : ℝ := lo - N
    have ht_eq : t = 3 / (Real.pi ^ 2 * N) - 1 / (4 * N ^ 2) := by dsimp [t, lo, asym]; ring
    have ht_pos : 0 < t := by linarith
    have hsin_eq : Real.sin (Real.pi * lo) = -Real.sin (Real.pi * t) := by
      rw [show Real.pi * lo = (Real.pi * t + Real.pi) + (k : ℝ) * (2 * Real.pi) by
            dsimp [t, N]; push_cast; ring,
        sin_add_nat_two_pi, Real.sin_add_pi]
    have hcos_eq : Real.cos (Real.pi * lo) = -Real.cos (Real.pi * t) := by
      rw [show Real.pi * lo = (Real.pi * t + Real.pi) + (k : ℝ) * (2 * Real.pi) by
            dsimp [t, N]; push_cast; ring,
        cos_add_nat_two_pi, Real.cos_add_pi]
    have hsin_ub := Real.sin_le (mul_nonneg Real.pi_pos.le ht_pos.le)
    have hcos_lb : 1 - (Real.pi * t) ^ 2 / 2 ≤ Real.cos (Real.pi * t) := Real.one_sub_sq_div_two_le_cos
    have hpit_ub : Real.pi * t ≤ 1 / 12 := by
      rw [ht_eq, mul_sub]
      have h1 : Real.pi * (3 / (Real.pi ^ 2 * N)) = 3 / (Real.pi * N) := by field_simp [Real.pi_ne_zero]
      have h2 : 3 / (Real.pi * N) ≤ 1 / 12 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have h3 : 0 < Real.pi * (1 / (4 * N ^ 2)) := by positivity
      linarith
    unfold chamberlandF'
    rw [hcos_eq, hsin_eq, show lo = N + t by dsimp [t]; ring]
    have hfac_ub : Real.pi * (2 * (N + t) + 1) / 4 ≤ Real.pi * N / 2 + Real.pi / 3 := by
      have h3t : 3 * t ≤ Real.pi * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
      have ht12 : t ≤ 1 / 12 := by linarith
      have h1 : (2 * (N + t) + 1) / 4 ≤ N / 2 + 1 / 3 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      linarith
    have hpit_eq : Real.pi * t = 3 / (Real.pi * N) - Real.pi / (4 * N ^ 2) := by
      rw [ht_eq]; field_simp [Real.pi_ne_zero]
    have hprod : (Real.pi * N / 2 + Real.pi / 3) * (Real.pi * t) =
        3 / 2 - Real.pi ^ 2 / (8 * N) + 1 / N - Real.pi ^ 2 / (12 * N ^ 2) := by
      rw [hpit_eq]; field_simp [Real.pi_ne_zero, hn_pos.ne']; ring
    have hfac_pos : 0 ≤ Real.pi * (2 * (N + t) + 1) / 4 := by
      have : 0 ≤ N + t := by linarith
      nlinarith [Real.pi_pos]
    have hsin_nn : 0 ≤ Real.sin (Real.pi * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos Real.pi_pos ht_pos).le (by linarith [Real.pi_gt_three])
    have hmul_le : Real.pi * (2 * (N + t) + 1) / 4 * Real.sin (Real.pi * t) ≤
        (Real.pi * N / 2 + Real.pi / 3) * (Real.pi * t) :=
      mul_le_mul hfac_ub hsin_ub hsin_nn (by positivity)
    have hpit_ub2 : Real.pi * t ≤ 1 / N := by
      have h3 : 3 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith only [hpi_gt])
      have heq : Real.pi * t = (3 / Real.pi - Real.pi / (4 * N)) / N := by
        rw [ht_eq]; field_simp [Real.pi_ne_zero, hn_pos.ne']
      have hpos : 0 < Real.pi / (4 * N) := by positivity
      rw [heq]; exact div_le_div_of_nonneg_right (by linarith only [h3, hpos]) hn_pos.le
    have herr_sq : (Real.pi * t) ^ 2 / 4 ≤ 1 / (40 * N) := by
      have h1 : (Real.pi * t) ^ 2 ≤ 1 / N ^ 2 := by
        have := mul_self_le_mul_self (mul_pos Real.pi_pos ht_pos).le hpit_ub2
        simpa [sq, one_div] using this
      have h2 : (Real.pi * t) ^ 2 / 4 ≤ 1 / (4 * N ^ 2) :=
        (div_le_div_of_nonneg_right h1 (by norm_num)).trans_eq (by ring)
      exact h2.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hN12]))
    have hgap : 1 / N + 1 / (40 * N) < Real.pi ^ 2 / (8 * N) := by
      rw [show 1 / N + 1 / (40 * N) = (41 / 40 : ℝ) / N by ring,
          div_lt_div_iff₀ hn_pos (by positivity)]
      have : 9 < Real.pi ^ 2 := by nlinarith only [hpi_gt]
      nlinarith only [this, hn_pos]
    have hpi2_nn : 0 ≤ Real.pi ^ 2 / (12 * N ^ 2) := by positivity
    linarith only [hcos_lb, herr_sq, hmul_le, hprod, hgap, hpi2_nn]
  have hfp_hi : chamberlandF' hi < 0 := by
    set t : ℝ := hi - N
    have ht_eq : t = 3 / (Real.pi ^ 2 * N) + 1 / (4 * N ^ 2) := by dsimp [t, hi, asym]; ring
    have ht_pos : 0 < t := by rw [ht_eq]; positivity
    have hpit_le2 : Real.pi * t ≤ 1.1 / N := by
      have h3 : 3 / Real.pi + Real.pi / (4 * N) ≤ 1.1 := by
        have ha : 3 / Real.pi ≤ 3 / 3.1415 := by
          rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; linarith only [hpi_gt]
        have hb : Real.pi / (4 * N) ≤ 3.1416 / 48 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hpi_lt, hN12]
        linarith only [ha, hb]
      have heq : Real.pi * t = (3 / Real.pi + Real.pi / (4 * N)) / N := by
        rw [ht_eq]; field_simp [Real.pi_ne_zero, hn_pos.ne']
      rw [heq]; exact div_le_div_of_nonneg_right h3 hn_pos.le
    have hsin_eq : Real.sin (Real.pi * hi) = -Real.sin (Real.pi * t) := by
      rw [show Real.pi * hi = (Real.pi * t + Real.pi) + (k : ℝ) * (2 * Real.pi) by
            dsimp [t, N]; push_cast; ring,
        sin_add_nat_two_pi, Real.sin_add_pi]
    have hcos_eq : Real.cos (Real.pi * hi) = -Real.cos (Real.pi * t) := by
      rw [show Real.pi * hi = (Real.pi * t + Real.pi) + (k : ℝ) * (2 * Real.pi) by
            dsimp [t, N]; push_cast; ring,
        cos_add_nat_two_pi, Real.cos_add_pi]
    have hsin_lb := Real.sin_gt_sub_cube (mul_pos Real.pi_pos ht_pos)
    have hsq_le : (Real.pi * t) ^ 2 ≤ 2 / N ^ 2 := by
      have hle : (Real.pi * t) ^ 2 ≤ (1.1 / N) ^ 2 := by
        have := mul_self_le_mul_self (mul_pos Real.pi_pos ht_pos).le hpit_le2
        simpa [sq] using this
      have h11 : (1.1 / N) ^ 2 ≤ 2 / N ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hN2 : 0 < N ^ 2 := by positivity
        nlinarith only [hN2]
      exact hle.trans h11
    have hsin_bd : (1 - 1 / (3 * N ^ 2) : ℝ) * (Real.pi * t) < Real.sin (Real.pi * t) := by
      have hsq_div6 : (Real.pi * t) ^ 2 / 6 ≤ 1 / (3 * N ^ 2) :=
        (div_le_div_of_nonneg_right hsq_le (by norm_num)).trans_eq (by ring)
      have hcub : (Real.pi * t) ^ 3 / 6 ≤ (1 / (3 * N ^ 2)) * (Real.pi * t) := by
        rw [show (Real.pi * t) ^ 3 / 6 = ((Real.pi * t) ^ 2 / 6) * (Real.pi * t) by ring]
        exact mul_le_mul_of_nonneg_right hsq_div6 (mul_pos Real.pi_pos ht_pos).le
      linarith only [hsin_lb, hcub]
    unfold chamberlandF'
    rw [hcos_eq, hsin_eq, show hi = N + t by dsimp [t]; ring]
    have hcos_ub : Real.cos (Real.pi * t) ≤ 1 := Real.cos_le_one (Real.pi * t)
    have hfac_lb : Real.pi * N / 2 + Real.pi / 4 ≤ Real.pi * (2 * (N + t) + 1) / 4 := by
      have h1 : N / 2 + 1 / 4 ≤ (2 * (N + t) + 1) / 4 := by linarith only [ht_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      linarith only [h2]
    have hpit_eq : Real.pi * t = 3 / (Real.pi * N) + Real.pi / (4 * N ^ 2) := by
      rw [ht_eq]; field_simp [Real.pi_ne_zero]
    have hprod : (Real.pi * N / 2 + Real.pi / 4) * (Real.pi * t) =
        3 / 2 + Real.pi ^ 2 / (8 * N) + 3 / (4 * N) + Real.pi ^ 2 / (16 * N ^ 2) := by
      rw [hpit_eq]; field_simp [Real.pi_ne_zero, hn_pos.ne']; ring
    have hfac_pos : 0 < Real.pi * N / 2 + Real.pi / 4 := by positivity
    have h13_pos : (0 : ℝ) ≤ 1 - 1 / (3 * N ^ 2) := by
      have : 1 / (3 * N ^ 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hN12])
      linarith only [this]
    have hmul_a : (Real.pi * N / 2 + Real.pi / 4) * ((1 - 1 / (3 * N ^ 2) : ℝ) * (Real.pi * t)) <
        (Real.pi * N / 2 + Real.pi / 4) * Real.sin (Real.pi * t) :=
      mul_lt_mul_of_pos_left hsin_bd hfac_pos
    have hsin_nn : 0 ≤ Real.sin (Real.pi * t) :=
      le_trans (mul_nonneg h13_pos (mul_pos Real.pi_pos ht_pos).le) hsin_bd.le
    have hmul_b : (Real.pi * N / 2 + Real.pi / 4) * Real.sin (Real.pi * t) ≤
        Real.pi * (2 * (N + t) + 1) / 4 * Real.sin (Real.pi * t) :=
      mul_le_mul_of_nonneg_right hfac_lb hsin_nn
    have hmul : (Real.pi * N / 2 + Real.pi / 4) * ((1 - 1 / (3 * N ^ 2) : ℝ) * (Real.pi * t)) <
        Real.pi * (2 * (N + t) + 1) / 4 * Real.sin (Real.pi * t) := lt_of_lt_of_le hmul_a hmul_b
    have hlow_sum : 3 / 2 + Real.pi ^ 2 / (8 * N) + 3 / (4 * N) ≤ (Real.pi * N / 2 + Real.pi / 4) * (Real.pi * t) := by
      rw [hprod]
      have hnn : 0 ≤ Real.pi ^ 2 / (16 * N ^ 2) := by positivity
      linarith only [hnn]
    have hprod_lb := mul_le_mul_of_nonneg_left hlow_sum h13_pos
    have hsplit : (1 - 1 / (3 * N ^ 2) : ℝ) * (3 / 2 + Real.pi ^ 2 / (8 * N) + 3 / (4 * N)) =
        3 / 2 + (Real.pi ^ 2 / 8 + 3 / 4) / N -
          (1 / (2 * N ^ 2) + (Real.pi ^ 2 / 8 + 3 / 4) / (3 * N ^ 3)) := by ring
    have hmain_pi : (1.9 : ℝ) / N ≤ (Real.pi ^ 2 / 8 + 3 / 4) / N :=
      div_le_div_of_nonneg_right (by nlinarith only [hpi_gt]) hn_pos.le
    have herr_all : 1 / (2 * N ^ 2) + (Real.pi ^ 2 / 8 + 3 / 4) / (3 * N ^ 3) ≤ 1 / N := by
      have hA : 1 / (2 * N ^ 2) ≤ 1 / (2 * N) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith only [hN12])
      have hB : (Real.pi ^ 2 / 8 + 3 / 4) / (3 * N ^ 3) ≤ 1 / (2 * N) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpi2 : Real.pi ^ 2 < 10 := by nlinarith only [hpi_lt, Real.pi_pos]
        have hsum_lt : Real.pi ^ 2 / 8 + 3 / 4 < 2.1 := by linarith only [hpi2]
        have hN2 : 144 ≤ N ^ 2 := by nlinarith only [hN12]
        have hN3 : 144 * N ≤ N ^ 3 := by nlinarith only [hN2, hn_pos]
        nlinarith only [hsum_lt, hN3, hn_pos]
      have hsum2 : 1 / (2 * N) + 1 / (2 * N) = 1 / N := by ring
      linarith only [hA, hB, hsum2]
    have hlin : (0 : ℝ) < (1.9 : ℝ) / N - 1 / N := by
      rw [show (1.9 : ℝ) / N - 1 / N = (0.9 : ℝ) / N by ring]; positivity
    have hneg_mul : Real.pi * (2 * (N + t) + 1) / 4 * -Real.sin (Real.pi * t) =
        -(Real.pi * (2 * (N + t) + 1) / 4 * Real.sin (Real.pi * t)) := by ring
    have hassoc : (Real.pi * N / 2 + Real.pi / 4) * ((1 - 1 / (3 * N ^ 2) : ℝ) * (Real.pi * t)) =
        (1 - 1 / (3 * N ^ 2) : ℝ) * ((Real.pi * N / 2 + Real.pi / 4) * (Real.pi * t)) := by ring
    rw [hsplit] at hprod_lb
    rw [hassoc] at hmul
    linarith only [hcos_ub, hmul, hprod_lb, hmain_pi, herr_all, hlin, hneg_mul]
  obtain ⟨cn, hcn_icc, hcn_zero⟩ := intermediate_value_Icc' hlo_lt_hi.le
    continuous_chamberlandF'.continuousOn
    (⟨hfp_hi.le, hfp_lo.le⟩ : (0 : ℝ) ∈ Set.Icc (chamberlandF' hi) (chamberlandF' lo))
  have hmu_lt_n := (chamberlandMu_spec (2 * k + 1) (by omega)).1.2
  have hmid_lt_mu : N + 1 / 2 < chamberlandMu (2 * k + 2) := by
    have := (chamberlandMu_half_mem (2 * k + 2) (by omega)).2 (by omega)
    dsimp [N]; push_cast at this ⊢; linarith [this.1]
  refine ⟨cn, hmu_lt_n.trans (lt_of_lt_of_le hn_lt_lo hcn_icc.1),
    (lt_of_le_of_lt hcn_icc.2 hhi_lt_mid).trans hmid_lt_mu,
    by rw [deriv_chamberlandF]; exact hcn_zero, ?_⟩
  rw [show N - 2 / (Real.pi ^ 2 * N) * ((-1 : ℝ) ^ (2 * k + 1) - 1 / 2) = asym by
    rw [hodd1]; dsimp [asym]; ring, abs_le]
  have h14 : 1 / (4 * N ^ 2) ≤ 242 / N ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hN2 : 0 < N ^ 2 := by positivity
    nlinarith only [hN2]
  exact ⟨by dsimp [lo] at hcn_icc; linarith only [hcn_icc.1, h14],
    by dsimp [hi] at hcn_icc; linarith only [hcn_icc.2, h14]⟩

private lemma exists_crit_point (n : ℕ) (hn : 1 ≤ n) :
    ∃ cn : ℝ, chamberlandMu n < cn ∧ cn < chamberlandMu (n + 1) ∧ deriv chamberlandF cn = 0 ∧
      |cn - ((n : ℝ) - 2 / (Real.pi ^ 2 * n) * ((-1 : ℝ) ^ n - 1 / 2))| ≤ 242 / (n : ℝ) ^ 2 := by
  have hmu_n := chamberlandMu_spec n hn
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    by_cases h12 : 2 * k < 12
    · have hfp_mu := (chamberlandF'_mu_sign (2 * k) (by omega)).2 (by omega)
      have hfp_n : chamberlandF' ((2 * k : ℕ) : ℝ) = 1 / 2 := by
        unfold chamberlandF'
        rw [show Real.pi * ((2 * k : ℕ) : ℝ) = (k : ℝ) * (2 * Real.pi) by push_cast; ring,
          cos_nat_two_pi, sin_nat_two_pi]; norm_num
      obtain ⟨cn, hcn_icc, hcn_zero⟩ := intermediate_value_Icc hmu_n.1.2.le
        continuous_chamberlandF'.continuousOn
        (⟨hfp_mu.le, by linarith⟩ :
          (0 : ℝ) ∈ Set.Icc (chamberlandF' (chamberlandMu (2 * k))) (chamberlandF' ((2 * k : ℕ) : ℝ)))
      have hcn_ne1 : cn ≠ chamberlandMu (2 * k) := fun h => by rw [h] at hcn_zero; linarith
      have hcn_ne2 : cn ≠ ((2 * k : ℕ) : ℝ) := fun h => by rw [h] at hcn_zero; linarith
      have hcn_lt_n : cn < ((2 * k : ℕ) : ℝ) := lt_of_le_of_ne hcn_icc.2 hcn_ne2
      have hn_lt_mu : ((2 * k : ℕ) : ℝ) < chamberlandMu (2 * k + 1) := by
        have := (chamberlandMu_spec (2 * k + 1) (by omega)).1.1; push_cast at this ⊢; linarith
      refine ⟨cn, lt_of_le_of_ne hcn_icc.1 (Ne.symm hcn_ne1), hcn_lt_n.trans hn_lt_mu,
        by rw [deriv_chamberlandF]; exact hcn_zero, ?_⟩
      set N : ℝ := ((2 * k : ℕ) : ℝ)
      have hN_ge2 : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by omega : 2 ≤ 2 * k)
      have hN_le11 : N ≤ 11 := by dsimp [N]; exact_mod_cast (by omega : 2 * k ≤ 11)
      have hpow1 : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
      have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hasym_bd : |2 / (Real.pi ^ 2 * N) * ((-1 : ℝ) ^ (2 * k) - 1 / 2)| ≤ 1 := by
        rw [hpow1, show 2 / (Real.pi ^ 2 * N) * (1 - 1 / 2 : ℝ) = 1 / (Real.pi ^ 2 * N) by ring,
          abs_of_pos (by positivity), div_le_one (by positivity)]
        nlinarith
      have h1 : |cn - N| ≤ 1 := by
        dsimp [N]; rw [abs_le]; constructor <;> linarith [hcn_icc.1, hmu_n.1.1, hcn_icc.2]
      have h2_le : (2 : ℝ) ≤ 242 / N ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      calc
        |cn - (N - 2 / (Real.pi ^ 2 * N) * ((-1 : ℝ) ^ (2 * k) - 1 / 2))|
            = |(cn - N) + 2 / (Real.pi ^ 2 * N) * ((-1 : ℝ) ^ (2 * k) - 1 / 2)| := by ring_nf
        _ ≤ |cn - N| + |2 / (Real.pi ^ 2 * N) * ((-1 : ℝ) ^ (2 * k) - 1 / 2)| := abs_add_le _ _
        _ ≤ 2 := by linarith
        _ ≤ 242 / N ^ 2 := h2_le
    · exact crit_even_ge12 (Nat.le_of_not_lt h12)
  · by_cases h12 : 2 * k + 1 < 12
    · have hfp_n : chamberlandF' ((2 * k + 1 : ℕ) : ℝ) = 3 / 2 := by
        unfold chamberlandF'
        rw [show Real.pi * ((2 * k + 1 : ℕ) : ℝ) = Real.pi + (k : ℝ) * (2 * Real.pi) by push_cast; ring,
          cos_add_nat_two_pi, sin_add_nat_two_pi, Real.cos_pi, Real.sin_pi]; norm_num
      have hfp_mid : chamberlandF' (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) < 0 := by
        unfold chamberlandF'
        rw [show Real.pi * (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) =
            (Real.pi / 2 + Real.pi) + (k : ℝ) * (2 * Real.pi) by push_cast; ring,
          cos_add_nat_two_pi, sin_add_nat_two_pi, Real.cos_add_pi, Real.sin_add_pi,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        have hpi3 : 3 < Real.pi := Real.pi_gt_three
        have hge3 : (3 : ℝ) ≤ 2 * (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) + 1 := by push_cast; linarith
        nlinarith only [hpi3, hge3]
      obtain ⟨cn, hcn_icc, hcn_zero⟩ := intermediate_value_Icc'
        (by linarith : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) + 1 / 2)
        continuous_chamberlandF'.continuousOn
        (⟨hfp_mid.le, by linarith⟩ :
          (0 : ℝ) ∈ Set.Icc (chamberlandF' (((2 * k + 1 : ℕ) : ℝ) + 1 / 2))
            (chamberlandF' ((2 * k + 1 : ℕ) : ℝ)))
      have hcn_ne1 : cn ≠ ((2 * k + 1 : ℕ) : ℝ) := fun h => by rw [h] at hcn_zero; linarith
      have hcn_ne2 : cn ≠ ((2 * k + 1 : ℕ) : ℝ) + 1 / 2 := fun h => by rw [h] at hcn_zero; linarith
      have hn_lt_cn : ((2 * k + 1 : ℕ) : ℝ) < cn := lt_of_le_of_ne hcn_icc.1 hcn_ne1.symm
      have hcn_lt_mid : cn < ((2 * k + 1 : ℕ) : ℝ) + 1 / 2 := lt_of_le_of_ne hcn_icc.2 hcn_ne2
      have hmid_lt_mu : ((2 * k + 1 : ℕ) : ℝ) + 1 / 2 < chamberlandMu (2 * k + 2) := by
        have := (chamberlandMu_half_mem (2 * k + 2) (by omega)).2 (by omega)
        push_cast at this ⊢; linarith [this.1]
      refine ⟨cn, hmu_n.1.2.trans hn_lt_cn, hcn_lt_mid.trans hmid_lt_mu,
        by rw [deriv_chamberlandF]; exact hcn_zero, ?_⟩
      set N : ℝ := ((2 * k + 1 : ℕ) : ℝ)
      have hN_ge1 : (1 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
      have hN_le11 : N ≤ 11 := by dsimp [N]; exact_mod_cast (by omega : 2 * k + 1 ≤ 11)
      have hpow1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
      have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hasym_bd : |2 / (Real.pi ^ 2 * N) * ((-1 : ℝ) ^ (2 * k + 1) - 1 / 2)| ≤ 1 / 2 := by
        rw [hpow1, show 2 / (Real.pi ^ 2 * N) * (-1 - 1 / 2 : ℝ) = -(3 / (Real.pi ^ 2 * N)) by ring,
          abs_neg, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
        nlinarith
      have h1 : |cn - N| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hcn_icc.1, hcn_icc.2]
      have h2_le : (2 : ℝ) ≤ 242 / N ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      calc
        |cn - (N - 2 / (Real.pi ^ 2 * N) * ((-1 : ℝ) ^ (2 * k + 1) - 1 / 2))|
            = |(cn - N) + 2 / (Real.pi ^ 2 * N) * ((-1 : ℝ) ^ (2 * k + 1) - 1 / 2)| := by ring_nf
        _ ≤ |cn - N| + |2 / (Real.pi ^ 2 * N) * ((-1 : ℝ) ^ (2 * k + 1) - 1 / 2)| := abs_add_le _ _
        _ ≤ 2 := by linarith
        _ ≤ 242 / N ^ 2 := h2_le
    · exact crit_odd_ge12 (Nat.le_of_not_lt h12)

private lemma chamberlandF'_pos_on_even_Icc (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc ((2 * k : ℕ) : ℝ) ((2 * k + 1 : ℕ) : ℝ)) :
    (1 / 2 : ℝ) ≤ chamberlandF' x := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x) := by
    have heq : Real.sin (Real.pi * x) = Real.sin (Real.pi * (x - (2 * k : ℝ))) := by
      rw [show Real.pi * x = Real.pi * (x - (2 * k : ℝ)) + (k : ℝ) * (2 * Real.pi) by ring,
        sin_add_nat_two_pi]
    rw [heq]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by push_cast at hx; linarith [hx.1]))
      (by push_cast at hx; nlinarith [hx.2, Real.pi_pos])
  have hterm_nn : 0 ≤ Real.pi * (2 * x + 1) / 4 * Real.sin (Real.pi * x) := by
    have := Real.pi_pos; positivity
  unfold chamberlandF'
  linarith [Real.cos_le_one (Real.pi * x)]

private lemma chamberlandF'_strictAnti_odd_half (k : ℕ) :
    StrictAntiOn chamberlandF' (Set.Icc ((2 * k + 1 : ℕ) : ℝ) (((2 * k + 1 : ℕ) : ℝ) + 1 / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_chamberlandF'.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_chamberlandF' x).deriv]
  set t : ℝ := x - ((2 * k + 1 : ℕ) : ℝ)
  have ht0 : 0 < t := by dsimp [t]; linarith [hx.1]
  have ht12 : t < 1 / 2 := by dsimp [t]; linarith [hx.2]
  have hsin_neg : Real.sin (Real.pi * x) < 0 := by
    have heq : Real.sin (Real.pi * x) = -Real.sin (Real.pi * t) := by
      rw [show Real.pi * x = (Real.pi * t + Real.pi) + (k : ℝ) * (2 * Real.pi) by
            dsimp [t]; push_cast; ring,
        sin_add_nat_two_pi, Real.sin_add_pi]
    rw [heq, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (by nlinarith [ht12, Real.pi_pos])
  have hcos_neg : Real.cos (Real.pi * x) < 0 := by
    have heq : Real.cos (Real.pi * x) = -Real.cos (Real.pi * t) := by
      rw [show Real.pi * x = (Real.pi * t + Real.pi) + (k : ℝ) * (2 * Real.pi) by
            dsimp [t]; push_cast; ring,
        cos_add_nat_two_pi, Real.cos_add_pi]
    rw [heq, neg_lt_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht0, Real.pi_pos], by nlinarith [ht12, Real.pi_pos]⟩
  have hx_pos : 0 < 2 * x + 1 := by
    have : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
    linarith [hx.1]
  have h1 : Real.pi * Real.sin (Real.pi * x) < 0 := mul_neg_of_pos_of_neg Real.pi_pos hsin_neg
  have h2 : Real.pi ^ 2 * (2 * x + 1) / 4 * Real.cos (Real.pi * x) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hcos_neg
  unfold chamberlandF''
  linarith

private lemma chamberlandF''_strictMono_half_even (k : ℕ) :
    StrictMonoOn chamberlandF'' (Set.Icc (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) ((2 * k + 2 : ℕ) : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (hasDerivAt_chamberlandF'' x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_chamberlandF'' x).deriv]
  set s : ℝ := ((2 * k + 2 : ℕ) : ℝ) - x
  have hs0 : 0 < s := by dsimp [s]; linarith [hx.2]
  have hs12 : s < 1 / 2 := by dsimp [s]; push_cast at hx ⊢; linarith [hx.1]
  have hcos_pos : 0 < Real.cos (Real.pi * x) := by
    have heq : Real.cos (Real.pi * x) = Real.cos (Real.pi * s) := by
      rw [show Real.pi * x = -(Real.pi * s) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by
            dsimp [s]; push_cast; ring,
        cos_add_nat_two_pi, Real.cos_neg]
    rw [heq]
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hs0, Real.pi_pos], by nlinarith [hs12, Real.pi_pos]⟩
  have hsin_neg : Real.sin (Real.pi * x) < 0 := by
    have heq : Real.sin (Real.pi * x) = -Real.sin (Real.pi * s) := by
      rw [show Real.pi * x = -(Real.pi * s) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by
            dsimp [s]; push_cast; ring,
        sin_add_nat_two_pi, Real.sin_neg]
    rw [heq, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0) (by nlinarith [hs12, Real.pi_pos])
  have hx_pos : 0 < 2 * x + 1 := by
    have : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
    linarith [hx.1]
  have h1 : 0 < 3 * Real.pi ^ 2 / 2 * Real.cos (Real.pi * x) := by positivity
  have h2 : 0 < -(Real.pi ^ 3 * (2 * x + 1) / 4 * Real.sin (Real.pi * x)) := by
    rw [neg_pos]
    exact mul_neg_of_pos_of_neg (by positivity) hsin_neg
  unfold chamberlandF'''
  linarith

private lemma chamberlandF'_odd_half_neg (k : ℕ) :
    chamberlandF' (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) < 0 := by
  unfold chamberlandF'
  rw [show Real.pi * (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) =
      (Real.pi / 2 + Real.pi) + (k : ℝ) * (2 * Real.pi) by push_cast; ring,
    cos_add_nat_two_pi, sin_add_nat_two_pi, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hge3 : (3 : ℝ) ≤ 2 * (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) + 1 := by push_cast; linarith
  nlinarith only [hpi3, hge3]

private lemma chamberlandF'_unique_root_half_even (k : ℕ) {u v : ℝ}
    (hu : u ∈ Set.Icc (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) ((2 * k + 2 : ℕ) : ℝ))
    (hv : v ∈ Set.Icc (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) ((2 * k + 2 : ℕ) : ℝ))
    (hu0 : chamberlandF' u = 0) (hv0 : chamberlandF' v = 0) : u = v := by
  by_contra hne
  wlog huv : u < v generalizing u v with h
  · exact h hv hu hv0 hu0 (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp huv) (Ne.symm hne))
  have hmid_neg := chamberlandF'_odd_half_neg k
  have hmid_lt_u : ((2 * k + 1 : ℕ) : ℝ) + 1 / 2 < u :=
    lt_of_le_of_ne hu.1 (fun h1 => by rw [← h1] at hu0; linarith)
  obtain ⟨ξ₁, hξ1_mem, hξ1_slope⟩ := exists_deriv_eq_slope chamberlandF' hmid_lt_u
    continuous_chamberlandF'.continuousOn
    (fun z _ => (hasDerivAt_chamberlandF' z).differentiableAt.differentiableWithinAt)
  rw [(hasDerivAt_chamberlandF' ξ₁).deriv, hu0, zero_sub] at hξ1_slope
  have hξ1_pos : 0 < chamberlandF'' ξ₁ := by
    rw [hξ1_slope]
    exact div_pos (by linarith) (sub_pos.mpr hmid_lt_u)
  obtain ⟨ξ₂, hξ2_mem, hξ2_zero⟩ := exists_deriv_eq_zero huv
    continuous_chamberlandF'.continuousOn (by rw [hu0, hv0])
  rw [(hasDerivAt_chamberlandF' ξ₂).deriv] at hξ2_zero
  have hξ1_icc : ξ₁ ∈ Set.Icc (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) ((2 * k + 2 : ℕ) : ℝ) :=
    ⟨hξ1_mem.1.le, (hξ1_mem.2.trans huv).le.trans hv.2⟩
  have hξ2_icc : ξ₂ ∈ Set.Icc (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) ((2 * k + 2 : ℕ) : ℝ) :=
    ⟨hu.1.trans hξ2_mem.1.le, hξ2_mem.2.le.trans hv.2⟩
  have hlt := (chamberlandF''_strictMono_half_even k) hξ1_icc hξ2_icc (lt_trans hξ1_mem.2 hξ2_mem.1)
  linarith

/-- Chamberland's nonnegative critical points `c₁ < c₂ < c₃ < …` (`n ≥ 1`). -/
noncomputable def chamberlandCrit (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then Classical.choose (exists_crit_point n hn) else 0

lemma chamberlandCrit_spec (n : ℕ) (hn : 1 ≤ n) :
    chamberlandMu n < chamberlandCrit n ∧ chamberlandCrit n < chamberlandMu (n + 1) ∧
    deriv chamberlandF (chamberlandCrit n) = 0 ∧
    |chamberlandCrit n - ((n : ℝ) - 2 / (Real.pi ^ 2 * n) * ((-1 : ℝ) ^ n - 1 / 2))| ≤
      242 / (n : ℝ) ^ 2 := by
  simpa [chamberlandCrit, hn] using Classical.choose_spec (exists_crit_point n hn)

lemma chamberlandCrit_half_mem (n : ℕ) (hn : 1 ≤ n) :
    (n % 2 = 1 → chamberlandCrit n ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1 / 2)) ∧
    (n % 2 = 0 → chamberlandCrit n ∈ Set.Ioo ((n : ℝ) - 1 / 2) (n : ℝ)) := by
  have hspec := chamberlandCrit_spec n hn
  have hfp : chamberlandF' (chamberlandCrit n) = 0 := by
    rw [← deriv_chamberlandF]; exact hspec.2.2.1
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    refine ⟨fun h => by omega, fun _ => ?_⟩
    have hmu_lo := ((chamberlandMu_half_mem (2 * k) (by omega)).2 (by omega)).1
    have hmu_hi := (chamberlandMu_spec (2 * k + 1) (by omega)).1.2
    have hlt_n : chamberlandCrit (2 * k) < ((2 * k : ℕ) : ℝ) := by
      by_contra hge
      push Not at hge
      have hpos := chamberlandF'_pos_on_even_Icc k ⟨hge, hspec.2.1.le.trans hmu_hi.le⟩
      linarith
    exact ⟨lt_trans (by push_cast at hmu_lo ⊢; linarith) hspec.1, hlt_n⟩
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    have hmu_lo := (chamberlandMu_spec (2 * k + 1) (by omega)).1.1
    have hmu_hi := (chamberlandMu_spec (2 * k + 2) (by omega)).1.2
    have hgt_n : ((2 * k + 1 : ℕ) : ℝ) < chamberlandCrit (2 * k + 1) := by
      by_contra hle
      push Not at hle
      have hlo : ((2 * k : ℕ) : ℝ) ≤ chamberlandCrit (2 * k + 1) := by
        have h := hmu_lo; push_cast at h ⊢; linarith [h, hspec.1]
      have hpos := chamberlandF'_pos_on_even_Icc k ⟨hlo, hle⟩
      linarith
    have hlt_mid : chamberlandCrit (2 * k + 1) < ((2 * k + 1 : ℕ) : ℝ) + 1 / 2 := by
      by_contra hge
      push Not at hge
      have h2_mem_lo : ((2 * k + 1 : ℕ) : ℝ) + 1 / 2 < chamberlandCrit (2 * k + 2) := by
        have := ((chamberlandMu_half_mem (2 * k + 2) (by omega)).2 (by omega)).1
        have hlt := (chamberlandCrit_spec (2 * k + 2) (by omega)).1
        push_cast at this ⊢; linarith
      have h2_lt_n : chamberlandCrit (2 * k + 2) < ((2 * k + 2 : ℕ) : ℝ) := by
        by_contra hge2
        push Not at hge2
        have hmu3 := (chamberlandMu_spec (2 * k + 3) (by omega)).1.2
        have h2lt : chamberlandCrit (2 * k + 2) < chamberlandMu (2 * k + 3) :=
          (chamberlandCrit_spec (2 * k + 2) (by omega)).2.1
        have hlo2 : ((2 * (k + 1) : ℕ) : ℝ) ≤ chamberlandCrit (2 * k + 2) := by
          push_cast at hge2 ⊢; linarith
        have hhi2 : chamberlandCrit (2 * k + 2) ≤ ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
          have hmu3' : chamberlandMu (2 * k + 3) < ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
            push_cast at hmu3 ⊢; linarith
          linarith
        have hpos := chamberlandF'_pos_on_even_Icc (k + 1) ⟨hlo2, hhi2⟩
        have hfp2 : chamberlandF' (chamberlandCrit (2 * k + 2)) = 0 := by
          rw [← deriv_chamberlandF]; exact (chamberlandCrit_spec (2 * k + 2) (by omega)).2.2.1
        linarith
      have h2_fp : chamberlandF' (chamberlandCrit (2 * k + 2)) = 0 := by
        rw [← deriv_chamberlandF]; exact (chamberlandCrit_spec (2 * k + 2) (by omega)).2.2.1
      have hc1_icc : chamberlandCrit (2 * k + 1) ∈
          Set.Icc (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) ((2 * k + 2 : ℕ) : ℝ) :=
        ⟨hge, hspec.2.1.le.trans hmu_hi.le⟩
      have hc2_icc : chamberlandCrit (2 * k + 2) ∈
          Set.Icc (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) ((2 * k + 2 : ℕ) : ℝ) :=
        ⟨h2_mem_lo.le, h2_lt_n.le⟩
      have heq := chamberlandF'_unique_root_half_even k hc1_icc hc2_icc hfp h2_fp
      have hlt_c := lt_trans hspec.2.1 (chamberlandCrit_spec (2 * k + 2) (by omega)).1
      linarith
    exact ⟨hgt_n, hlt_mid⟩

lemma chamberlandCrit_strictMono : StrictMono (fun n : ℕ => chamberlandCrit (n + 1)) := by
  intro a b hab
  have ha_lt := (chamberlandCrit_spec (a + 1) (by omega)).2.1
  have hb_gt := (chamberlandCrit_spec (b + 1) (by omega)).1
  have hmono := chamberlandMu_strictMono.monotone (by omega : a + 2 ≤ b + 1)
  linarith

lemma chamberlandCrit_exhaustive {x : ℝ} (hx : 0 ≤ x) (hcrit : deriv chamberlandF x = 0) :
    ∃ n : ℕ, x = chamberlandCrit (n + 1) := by
  have hfp : chamberlandF' x = 0 := by rw [← deriv_chamberlandF]; exact hcrit
  set m : ℕ := Nat.floor x
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx
  have hx_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm_eq : (m : ℝ) = ((2 * k : ℕ) : ℝ) := by rw [hk]; push_cast; ring
    have hlo : ((2 * k : ℕ) : ℝ) ≤ x := by rw [hm_eq] at hm_le; exact hm_le
    have hhi : x ≤ ((2 * k + 1 : ℕ) : ℝ) := by
      rw [hm_eq] at hx_lt; push_cast at hx_lt ⊢; linarith
    have hpos := chamberlandF'_pos_on_even_Icc k ⟨hlo, hhi⟩
    linarith
  · have hm_eq : (m : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by rw [hk]
    rw [hm_eq] at hm_le hx_lt
    by_cases hx_mid : x ≤ ((2 * k + 1 : ℕ) : ℝ) + 1 / 2
    · have hc_mem := (chamberlandCrit_half_mem (2 * k + 1) (by omega)).1 (by omega)
      have hc_fp : chamberlandF' (chamberlandCrit (2 * k + 1)) = 0 := by
        rw [← deriv_chamberlandF]; exact (chamberlandCrit_spec (2 * k + 1) (by omega)).2.2.1
      have hinj := (chamberlandF'_strictAnti_odd_half k).injOn
        ⟨hm_le, hx_mid⟩ ⟨hc_mem.1.le, hc_mem.2.le⟩ (by rw [hfp, hc_fp])
      exact ⟨2 * k, hinj⟩
    · have hc_mem := (chamberlandCrit_half_mem (2 * k + 2) (by omega)).2 (by omega)
      have hc_fp : chamberlandF' (chamberlandCrit (2 * k + 2)) = 0 := by
        rw [← deriv_chamberlandF]; exact (chamberlandCrit_spec (2 * k + 2) (by omega)).2.2.1
      have hx_icc : x ∈ Set.Icc (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) ((2 * k + 2 : ℕ) : ℝ) :=
        ⟨le_of_not_ge hx_mid, by push_cast at hx_lt ⊢; linarith⟩
      have hc_icc : chamberlandCrit (2 * k + 2) ∈
          Set.Icc (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) ((2 * k + 2 : ℕ) : ℝ) :=
        ⟨by push_cast at hc_mem ⊢; linarith [hc_mem.1], by push_cast at hc_mem ⊢; linarith [hc_mem.2]⟩
      exact ⟨2 * k + 1, chamberlandF'_unique_root_half_even k hx_icc hc_icc hfp hc_fp⟩

/-- **Chamberland (1996) Lemma 2.2 (p. 7):**
1. The fixed points of `chamberlandF` on `[0, ∞)` are `0 = μ₀ < μ₁ < μ₂ < …`, with
   `n - 1 < μ_n < n` and `|μ_n - (n - 1/2)| ≤ 1 / (π n)` (`= O(1 / n)`).
2. The critical points of `chamberlandF` on `[0, ∞)` are `c₁ < c₂ < c₃ < …`, with
   `c_n ∈ (μ_n, μ_{n+1})` for all `n ≥ 1` and
   `c_n = n - (2 / (π² n)) ((-1)^n - 1/2) + O(1 / n²)`. -/
theorem chamberland_lemma_2_2 :
    (chamberlandMu 0 = 0 ∧ StrictMono chamberlandMu ∧
      {x : ℝ | 0 ≤ x ∧ chamberlandF x = x} = Set.range chamberlandMu ∧
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) - 1 < chamberlandMu n ∧ chamberlandMu n < n) ∧
      (∀ n : ℕ, 1 ≤ n → |chamberlandMu n - ((n : ℝ) - 1 / 2)| ≤ 1 / (Real.pi * n))) ∧
    (∃ c : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n →
        chamberlandMu n < c n ∧ c n < chamberlandMu (n + 1) ∧ deriv chamberlandF (c n) = 0) ∧
      StrictMono (fun n => c (n + 1)) ∧
      {x : ℝ | 0 ≤ x ∧ deriv chamberlandF x = 0} = Set.range (fun n : ℕ => c (n + 1)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        |c n - ((n : ℝ) - 2 / (Real.pi ^ 2 * n) * ((-1 : ℝ) ^ n - 1 / 2))| ≤ C / (n : ℝ) ^ 2) := by
  refine ⟨⟨rfl, chamberlandMu_strictMono, ?_, fun n hn => (chamberlandMu_spec n hn).1, chamberlandMu_asym⟩,
    chamberlandCrit, fun n hn => ⟨(chamberlandCrit_spec n hn).1, (chamberlandCrit_spec n hn).2.1,
      (chamberlandCrit_spec n hn).2.2.1⟩, chamberlandCrit_strictMono, ?_,
    242, by norm_num, fun n hn => (chamberlandCrit_spec n hn).2.2.2⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨hx0, hfix⟩; exact (chamberlandMu_exhaustive hx0 hfix).imp fun _ h => h.symm
    · rintro ⟨n, rfl⟩
      cases n with
      | zero => exact ⟨le_rfl, by simp [chamberlandMu, chamberlandF_eq]⟩
      | succ n =>
        have hs := chamberlandMu_spec (n + 1) (by omega)
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
        exact ⟨by linarith [hs.1.1], hs.2⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨hx0, hcrit⟩; exact (chamberlandCrit_exhaustive hx0 hcrit).imp fun _ h => h.symm
    · rintro ⟨n, rfl⟩
      have hs := chamberlandCrit_spec (n + 1) (by omega)
      have hmu_nn : 0 ≤ chamberlandMu (n + 1) := by
        have := (chamberlandMu_spec (n + 1) (by omega)).1.1
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
        linarith
      exact ⟨le_trans hmu_nn hs.1.le, hs.2.2.1⟩

/-! ## 4. Theorems 3.1, 3.2, 3.3: Dynamics on `I₁`, `I₂`, and Integer Cycles -/

private lemma chamberlandF_strictMono_I1 :
    StrictMonoOn chamberlandF (Set.Icc 0 (chamberlandMu 1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (chamberlandMu 1)) continuous_chamberlandF.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [deriv_chamberlandF]
  have hmu1_half : chamberlandMu 1 < 1 / 2 := by
    have := (chamberlandMu_half_mem 1 le_rfl).1 rfl; norm_num at this; exact this.2
  have hcos_lt : Real.cos (Real.pi * x) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨(mul_pos Real.pi_pos hx.1).le, by nlinarith [hx.2, hmu1_half, Real.pi_pos]⟩ (mul_pos Real.pi_pos hx.1)
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [hx.2, hmu1_half, Real.pi_pos])
  have hterm : 0 < Real.pi * (2 * x + 1) / 4 * Real.sin (Real.pi * x) := by
    have := Real.pi_pos; have := hx.1; positivity
  unfold chamberlandF'; linarith

private lemma chamberlandF_lt_self_Ioo_mu1 {x : ℝ} (hx : x ∈ Set.Ioo 0 (chamberlandMu 1)) :
    chamberlandF x < x := by
  have hmu1_half : chamberlandMu 1 < 1 / 2 := by
    have := (chamberlandMu_half_mem 1 le_rfl).1 rfl; norm_num at this; exact this.2
  have hmu1_pos : 0 < chamberlandMu 1 := by
    have := (chamberlandMu_half_mem 1 le_rfl).1 rfl; norm_num at this; exact this.1
  have h0_fix : chamberlandF 0 = 0 := by rw [chamberlandF_eq]; norm_num
  have hmu1_fix : chamberlandF (chamberlandMu 1) = chamberlandMu 1 := (chamberlandMu_spec 1 le_rfl).2
  have hmono' : StrictMonoOn chamberlandF' (Set.Icc 0 (chamberlandMu 1)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (chamberlandMu 1)) continuous_chamberlandF'.continuousOn
    intro z hz
    rw [interior_Icc] at hz
    rw [(hasDerivAt_chamberlandF' z).deriv]
    have hsin_pos : 0 < Real.sin (Real.pi * z) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hz.1) (by nlinarith [hz.2, hmu1_half, Real.pi_pos])
    have hcos_pos : 0 < Real.cos (Real.pi * z) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by have := mul_pos Real.pi_pos hz.1; linarith [Real.pi_pos],
         by nlinarith [hz.2, hmu1_half, Real.pi_pos]⟩
    unfold chamberlandF''
    have h1 : 0 < Real.pi * Real.sin (Real.pi * z) := mul_pos Real.pi_pos hsin_pos
    have h2 : 0 < Real.pi ^ 2 * (2 * z + 1) / 4 * Real.cos (Real.pi * z) := by
      have := Real.pi_pos; have := hz.1; positivity
    linarith
  by_contra hge
  push Not at hge
  obtain ⟨ξ₁, hξ1_mem, hξ1_slope⟩ := exists_deriv_eq_slope chamberlandF hx.1
    continuous_chamberlandF.continuousOn
    (fun z _ => (hasDerivAt_chamberlandF z).differentiableAt.differentiableWithinAt)
  obtain ⟨ξ₂, hξ2_mem, hξ2_slope⟩ := exists_deriv_eq_slope chamberlandF hx.2
    continuous_chamberlandF.continuousOn
    (fun z _ => (hasDerivAt_chamberlandF z).differentiableAt.differentiableWithinAt)
  rw [deriv_chamberlandF, h0_fix, sub_zero, sub_zero] at hξ1_slope
  rw [deriv_chamberlandF, hmu1_fix] at hξ2_slope
  have hslope1 : 1 ≤ chamberlandF' ξ₁ := by
    rw [hξ1_slope, le_div_iff₀ hx.1]; linarith
  have hslope2 : chamberlandF' ξ₂ ≤ 1 := by
    rw [hξ2_slope, div_le_one (sub_pos.mpr hx.2)]; linarith
  have hlt := hmono' ⟨hξ1_mem.1.le, (hξ1_mem.2.trans hx.2).le⟩
    ⟨(hx.1.trans hξ2_mem.1).le, hξ2_mem.2.le⟩ (lt_trans hξ1_mem.2 hξ2_mem.1)
  linarith

/-- **Chamberland (1996) Theorem 3.1 (p. 8):**
`I₁ = [0, μ₁]` is invariant under `chamberlandF`, `0` is an attracting fixed point
(`|f'(0)| = 1/2 < 1`), `μ₁` is repelling (`1 < f'(μ₁)`), and every `x ∈ [0, μ₁)` is attracted
to `0` (`f^k(x) → 0`). -/
theorem chamberland_theorem_3_1 :
    Set.MapsTo chamberlandF (Set.Icc 0 (chamberlandMu 1)) (Set.Icc 0 (chamberlandMu 1)) ∧
    |deriv chamberlandF 0| < 1 ∧
    1 < deriv chamberlandF (chamberlandMu 1) ∧
    ∀ x ∈ Set.Ico 0 (chamberlandMu 1),
      Tendsto (fun k : ℕ => chamberlandF^[k] x) atTop (nhds 0) := by
  have hmu1_spec := chamberlandMu_spec 1 le_rfl
  have hmu1_pos : 0 < chamberlandMu 1 := by
    have := (chamberlandMu_half_mem 1 le_rfl).1 rfl; norm_num at this; exact this.1
  have h0_fix : chamberlandF 0 = 0 := by rw [chamberlandF_eq]; norm_num
  have hmaps : Set.MapsTo chamberlandF (Set.Icc 0 (chamberlandMu 1)) (Set.Icc 0 (chamberlandMu 1)) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hx.1 with rfl | hpos
      · rw [h0_fix]
      · exact (chamberlandF_strictMono_I1 ⟨le_rfl, hmu1_pos.le⟩ hx hpos).le.trans' h0_fix.symm.le
    · rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · rw [hmu1_spec.2]
      · exact (chamberlandF_strictMono_I1 hx ⟨hmu1_pos.le, le_rfl⟩ hlt).le.trans hmu1_spec.2.le
  have hfp0 : |deriv chamberlandF 0| < 1 := by
    rw [deriv_chamberlandF, chamberlandF']; norm_num
  have hfpmu1 : 1 < deriv chamberlandF (chamberlandMu 1) := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope chamberlandF hmu1_pos
      continuous_chamberlandF.continuousOn
      (fun x _ => (hasDerivAt_chamberlandF x).differentiableAt.differentiableWithinAt)
    rw [hmu1_spec.2, h0_fix, sub_zero, div_self hmu1_pos.ne'] at hslope
    have hmu1_half : chamberlandMu 1 < 1 / 2 := by
      have := (chamberlandMu_half_mem 1 le_rfl).1 rfl; norm_num at this; exact this.2
    have hmono' : StrictMonoOn chamberlandF' (Set.Icc 0 (chamberlandMu 1)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (chamberlandMu 1)) continuous_chamberlandF'.continuousOn
      intro z hz
      rw [interior_Icc] at hz
      rw [(hasDerivAt_chamberlandF' z).deriv]
      have hsin_pos : 0 < Real.sin (Real.pi * z) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hz.1) (by nlinarith [hz.2, hmu1_half, Real.pi_pos])
      have hcos_pos : 0 < Real.cos (Real.pi * z) :=
        Real.cos_pos_of_mem_Ioo ⟨by have := mul_pos Real.pi_pos hz.1; linarith [Real.pi_pos],
          by nlinarith [hz.2, hmu1_half, Real.pi_pos]⟩
      unfold chamberlandF''
      have h1 : 0 < Real.pi * Real.sin (Real.pi * z) := mul_pos Real.pi_pos hsin_pos
      have h2 : 0 < Real.pi ^ 2 * (2 * z + 1) / 4 * Real.cos (Real.pi * z) := by
        have := Real.pi_pos; have := hz.1; positivity
      linarith
    rw [deriv_chamberlandF] at hslope ⊢
    exact lt_of_eq_of_lt hslope.symm (hmono' ⟨hξ.1.le, hξ.2.le⟩ ⟨hmu1_pos.le, le_rfl⟩ hξ.2)
  refine ⟨hmaps, hfp0, hfpmu1, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp [Function.iterate_fixed h0_fix]
  · have hmem : ∀ k : ℕ, chamberlandF^[k] x ∈ Set.Ico 0 (chamberlandMu 1) := by
      intro k
      induction k with
      | zero => exact hx
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hstep := hmaps ⟨ih.1, ih.2.le⟩
        refine ⟨hstep.1, ?_⟩
        by_contra hge
        have hlt := chamberlandF_strictMono_I1 ⟨ih.1, ih.2.le⟩ ⟨hmu1_pos.le, le_rfl⟩ ih.2
        linarith [hmu1_spec.2]
    have hanti : Antitone (fun k : ℕ => chamberlandF^[k] x) := by
      refine antitone_nat_of_succ_le fun k => ?_
      rw [Function.iterate_succ_apply']
      rcases eq_or_lt_of_le (hmem k).1 with h0 | hpos
      · rw [← h0, h0_fix]
      · exact (chamberlandF_lt_self_Ioo_mu1 ⟨hpos, (hmem k).2⟩).le
    have hbdd : BddBelow (Set.range fun k : ℕ => chamberlandF^[k] x) :=
      ⟨0, fun _ ⟨k, hk⟩ => hk ▸ (hmem k).1⟩
    have htend := tendsto_atTop_ciInf hanti hbdd
    set L := ⨅ k : ℕ, chamberlandF^[k] x
    have hL_ge0 : 0 ≤ L := le_ciInf fun k => (hmem k).1
    have hL_lt : L < chamberlandMu 1 := lt_of_le_of_lt (ciInf_le hbdd 0) hx.2
    have htend_shift : Tendsto (fun k : ℕ => chamberlandF (chamberlandF^[k] x)) atTop (nhds L) := by
      have heq : (fun k : ℕ => chamberlandF (chamberlandF^[k] x)) = (fun k : ℕ => chamberlandF^[k + 1] x) := by
        ext k; rw [Function.iterate_succ_apply']
      rw [heq]
      exact htend.comp (tendsto_add_atTop_nat 1)
    have htend_comp : Tendsto (fun k : ℕ => chamberlandF (chamberlandF^[k] x)) atTop (nhds (chamberlandF L)) :=
      continuous_chamberlandF.continuousAt.tendsto.comp htend
    have hL_fix : chamberlandF L = L :=
      tendsto_nhds_unique htend_comp htend_shift
    have hL_eq0 : L = 0 := by
      obtain ⟨n, hn⟩ := chamberlandMu_exhaustive hL_ge0 hL_fix
      cases n with
      | zero => rw [hn]; rfl
      | succ n =>
        have := chamberlandMu_strictMono.monotone (by omega : 1 ≤ n + 1)
        linarith
    rwa [hL_eq0] at htend

private lemma mu3_bounds : (12 / 5 : ℝ) < chamberlandMu 3 ∧ chamberlandMu 3 < 5 / 2 := by
  have hcos125 : Real.cos (Real.pi * (12 / 5 : ℝ)) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [show Real.pi * (12 / 5 : ℝ) = 2 * (Real.pi / 5) + (1 : ℕ) * (2 * Real.pi) by ring,
      cos_add_nat_two_pi, Real.cos_two_mul]
  have h125_lt : chamberlandF (12 / 5 : ℝ) < 12 / 5 := by
    rw [chamberlandF_eq, hcos125, Real.cos_pi_div_five]
    have hsq5 : (2.23 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have h25_gt : (5 / 2 : ℝ) < chamberlandF (5 / 2 : ℝ) := by
    rw [chamberlandF_eq, show Real.pi * (5 / 2 : ℝ) = Real.pi / 2 + (1 : ℕ) * (2 * Real.pi) by ring,
      cos_add_nat_two_pi, Real.cos_pi_div_two]
    norm_num
  obtain ⟨r, hr_icc, hr_fix⟩ := intermediate_value_Icc (by norm_num : (12 / 5 : ℝ) ≤ 5 / 2)
    ((continuous_chamberlandF.sub continuous_id).continuousOn)
    (⟨by linarith, by linarith⟩ :
      (0 : ℝ) ∈ Set.Icc (chamberlandF (12 / 5) - 12 / 5) (chamberlandF (5 / 2) - 5 / 2))
  have hr_fix' : chamberlandF r = r := by dsimp at hr_fix; linarith
  have hs := Classical.choose_spec (exists_unique_fixed_odd 1)
  have huniq := hs.2.2 r ⟨by norm_num; linarith [hr_icc.1], by norm_num; linarith [hr_icc.2]⟩ hr_fix'
  have hr_eq : r = chamberlandMu 3 := by
    rcases huniq with h | ⟨habs, _⟩
    · rw [show (3 : ℕ) = 2 * 1 + 1 by decide, chamberlandMu_succ_odd]; exact h
    · omega
  rw [← hr_eq]
  exact ⟨lt_of_le_of_ne hr_icc.1 (fun h => by rw [← h] at hr_fix'; linarith),
    lt_of_le_of_ne hr_icc.2 (fun h => by rw [h] at hr_fix'; linarith)⟩

private lemma chamberlandF_mapsTo_I2 :
    Set.MapsTo chamberlandF (Set.Icc (chamberlandMu 1) (chamberlandMu 3))
      (Set.Icc (chamberlandMu 1) (chamberlandMu 3)) := by
  intro x hx
  have hmu1_bd := (chamberlandMu_half_mem 1 le_rfl).1 rfl
  have hmu3_bd := mu3_bounds
  have hmu1_lt_half : chamberlandMu 1 < 1 / 2 := by norm_num at hmu1_bd; exact hmu1_bd.2
  have hmu1_pos : 0 < chamberlandMu 1 := by norm_num at hmu1_bd; exact hmu1_bd.1
  have hx2p_nn : 0 ≤ (2 * x + 1) / 4 := by linarith [hx.1, hmu1_pos]
  have hlo : x / 2 ≤ chamberlandF x := by
    rw [chamberlandF_eq]; nlinarith [Real.cos_le_one (Real.pi * x), hx2p_nn]
  refine ⟨?_, ?_⟩
  · by_cases hx1 : x ≤ 1
    · rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · rw [(chamberlandMu_spec 1 le_rfl).2]
      · by_cases hx_half : x ≤ 1 / 2
        · have hmono_half : StrictMonoOn chamberlandF (Set.Icc 0 (1 / 2 : ℝ)) := by
            apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2 : ℝ)) continuous_chamberlandF.continuousOn
            intro z hz
            rw [interior_Icc] at hz
            rw [deriv_chamberlandF]
            have hcos_lt : Real.cos (Real.pi * z) < 1 := by
              rw [← Real.cos_zero]
              exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
                ⟨(mul_pos Real.pi_pos hz.1).le, by nlinarith [hz.2, Real.pi_pos]⟩ (mul_pos Real.pi_pos hz.1)
            have hsin_pos : 0 < Real.sin (Real.pi * z) :=
              Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hz.1) (by nlinarith [hz.2, Real.pi_pos])
            unfold chamberlandF'
            have : 0 < Real.pi * (2 * z + 1) / 4 * Real.sin (Real.pi * z) := by
              have := Real.pi_pos; have := hz.1; positivity
            linarith
          exact (hmono_half ⟨hmu1_pos.le, hmu1_lt_half.le⟩ ⟨hx.1.trans' hmu1_pos.le, hx_half⟩ hgt).le.trans'
            (chamberlandMu_spec 1 le_rfl).2.symm.le
        · have hcos_np : Real.cos (Real.pi * x) ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [not_le.mp hx_half, Real.pi_pos])
              (by nlinarith [Real.pi_pos])
          rw [chamberlandF_eq]
          have : 0 ≤ -(2 * x + 1) / 4 * Real.cos (Real.pi * x) :=
            mul_nonneg_of_nonpos_of_nonpos (by linarith [hmu1_pos, hx.1]) hcos_np
          nlinarith
    · linarith [not_le.mp hx1]
  · by_cases hx1 : x ≤ 1
    · have h12 : chamberlandF x ≤ 2 := by
        rw [chamberlandF_eq]; nlinarith [Real.neg_one_le_cos (Real.pi * x), hx2p_nn]
      linarith
    · by_cases hx32 : x ≤ 3 / 2
      · set t : ℝ := x - 1
        have ht_nn : 0 ≤ t := by dsimp [t]; linarith [not_le.mp hx1]
        have ht_le : t ≤ 1 / 2 := by dsimp [t]; linarith
        have hcos_eq : Real.cos (Real.pi * x) = -Real.cos (Real.pi * t) := by
          rw [show Real.pi * x = Real.pi * t + Real.pi by dsimp [t]; ring, Real.cos_add_pi]
        have hcos_ub : Real.cos (Real.pi * t) ≤ 1 - 2 / Real.pi ^ 2 * (Real.pi * t) ^ 2 :=
          Real.cos_le_one_sub_mul_cos_sq
            (by rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le ht_nn)]; nlinarith [Real.pi_pos])
        have hcos_sim : Real.cos (Real.pi * t) ≤ 1 - 2 * t ^ 2 := by
          have : 2 / Real.pi ^ 2 * (Real.pi * t) ^ 2 = 2 * t ^ 2 := by field_simp [Real.pi_ne_zero]
          linarith
        rw [chamberlandF_eq, hcos_eq, show x = 1 + t by dsimp [t]; ring]
        have hcalc : (1 + t) + 1 / 4 - (2 * (1 + t) + 1) / 4 * (-Real.cos (Real.pi * t)) ≤
            2 + 3 / 2 * t - 3 / 2 * t ^ 2 - t ^ 3 := by
          have hmul_c := mul_le_mul_of_nonneg_left hcos_sim (by linarith only [ht_nn] : 0 ≤ (2 * (1 + t) + 1) / 4)
          have h1 : (1 + t) + 1 / 4 - (2 * (1 + t) + 1) / 4 * (-Real.cos (Real.pi * t)) =
              (1 + t) + 1 / 4 + (2 * (1 + t) + 1) / 4 * Real.cos (Real.pi * t) := by ring
          have h2 : (1 + t) + 1 / 4 + (2 * (1 + t) + 1) / 4 * (1 - 2 * t ^ 2) =
              2 + 3 / 2 * t - 3 / 2 * t ^ 2 - t ^ 3 := by ring
          linarith only [h1, h2, hmul_c]
        have hpoly : 2 + 3 / 2 * t - 3 / 2 * t ^ 2 - t ^ 3 ≤ 19 / 8 := by
          have hsq : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
          have hcub : 0 ≤ t ^ 3 := pow_nonneg ht_nn 3
          nlinarith only [hsq, hcub]
        linarith only [hcalc, hpoly, hmu3_bd.1]
      · by_cases hx2 : x ≤ 2
        · have hcos_nn : 0 ≤ Real.cos (Real.pi * x) := by
            have hlo_pi : 3 * Real.pi / 2 ≤ Real.pi * x := by nlinarith only [hx32, Real.pi_pos]
            have hhi_pi : Real.pi * x ≤ 2 * Real.pi := by nlinarith only [hx2, Real.pi_pos]
            have hneg_pi : -(Real.pi / 2) ≤ Real.pi * x - 2 * Real.pi := by linarith only [hlo_pi]
            have hle_zero : Real.pi * x - 2 * Real.pi ≤ 0 := by linarith only [hhi_pi]
            have hsh := Real.cos_nonneg_of_mem_Icc ⟨hneg_pi, by linarith only [hle_zero, Real.pi_pos]⟩
            rwa [← cos_add_nat_two_pi (Real.pi * x - 2 * Real.pi) 1,
              show (Real.pi * x - 2 * Real.pi) + (1 : ℕ) * (2 * Real.pi) = Real.pi * x by push_cast; ring] at hsh
          have hx_le : chamberlandF x ≤ 9 / 4 := by
            rw [chamberlandF_eq]
            have hmul : 0 ≤ (2 * x + 1) / 4 * Real.cos (Real.pi * x) := mul_nonneg hx2p_nn hcos_nn
            linarith only [hmul, hx2]
          linarith only [hx_le, hmu3_bd.1]
        · have hfx_le_x : chamberlandF x ≤ x := by
            by_contra hgt
            push Not at hgt
            have hf2 : chamberlandF 2 = 1 := by simpa [shortcutStep] using chamberlandF_nat 2
            obtain ⟨z, hz_icc, hz_fix⟩ := intermediate_value_Icc (by linarith [not_le.mp hx2] : (2 : ℝ) ≤ x)
              ((continuous_chamberlandF.sub continuous_id).continuousOn)
              (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (chamberlandF 2 - 2) (chamberlandF x - x))
            have hz_fix' : chamberlandF z = z := by dsimp at hz_fix; linarith
            have hz_lt : z < chamberlandMu 3 := lt_of_le_of_lt hz_icc.2 (by
              rcases eq_or_lt_of_le hx.2 with rfl | hlt
              · exfalso; rw [(chamberlandMu_spec 3 (by decide)).2] at hgt; exact lt_irrefl _ hgt
              · exact hlt)
            obtain ⟨m, rfl⟩ := chamberlandMu_exhaustive (by linarith [hz_icc.1]) hz_fix'
            have hm_lt3 : m < 3 := by
              by_contra h3
              linarith [chamberlandMu_strictMono.monotone (by omega : 3 ≤ m)]
            have hm_le2 : chamberlandMu m ≤ 2 := by
              cases m with
              | zero => simp [chamberlandMu]
              | succ m =>
                have := (chamberlandMu_spec (m + 1) (by omega)).1.2
                have : ((m + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : m + 1 ≤ 2)
                linarith
            rcases eq_or_lt_of_le hz_icc.1 with h2 | _
            · rw [h2] at hf2; linarith [hz_fix']
            · linarith
          exact hfx_le_x.trans hx.2

private lemma chamberlandF_iter_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t => chamberlandF^[k] t)
      (∏ i ∈ Finset.range k, chamberlandF' (chamberlandF^[i] x)) x := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Function.iterate_zero]
    exact hasDerivAt_id' x
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_comm]
    have hcomp := (hasDerivAt_chamberlandF (chamberlandF^[k] x)).comp x ih
    have hfun : (fun t => chamberlandF^[k + 1] t) = chamberlandF ∘ chamberlandF^[k] :=
      funext fun t => Function.iterate_succ_apply' chamberlandF k t
    rw [hfun]
    exact hcomp

/-- Basin of attraction of a `2`-cycle `{p, g p}` inside `[a, b]`: all `x ∈ [a, b]` whose even/odd
iterates converge to `{p, g p}`. -/
def chamberlandTwoCycleBasin (g : ℝ → ℝ) (a b p : ℝ) : Set ℝ :=
  {x ∈ Set.Icc a b |
    (Tendsto (fun k : ℕ => g^[2 * k] x) atTop (nhds p) ∧
      Tendsto (fun k : ℕ => g^[2 * k + 1] x) atTop (nhds (g p))) ∨
    (Tendsto (fun k : ℕ => g^[2 * k] x) atTop (nhds (g p)) ∧
      Tendsto (fun k : ℕ => g^[2 * k + 1] x) atTop (nhds p))}

/-- General bimodal negative-Schwarzian interval theorem (Singer 1978, Theorem 2.1; Blokh–Lyubich
1989, Theorem 2.2): for any `C³` bimodal map `g : [a, b] → [a, b]` with negative Schwarzian
derivative, non-degenerate critical points `c₁ < c₂`, repelling fixed endpoints `a, b`, and two
attracting `2`-cycles `{p₁, g p₁}`, `{p₂, g p₂}` attracting `c₂` and `c₁` respectively, their
basins cover `[a, b]` up to a Lebesgue-null set and exhaust all non-repelling periodic orbits in
`[a, b]`. -/
def SingerBlokhLyubichBimodal : Prop :=
  ∀ (g : ℝ → ℝ) (a b c₁ c₂ p₁ p₂ : ℝ),
    a < b →
    Continuous g →
    Differentiable ℝ g →
    Differentiable ℝ (deriv g) →
    Differentiable ℝ (deriv (deriv g)) →
    Set.MapsTo g (Set.Icc a b) (Set.Icc a b) →
    (∀ x ∈ Set.Icc a b, deriv g x ≠ 0 → schwarzianDeriv g x < 0) →
    (∀ x ∈ Set.Icc a b, deriv g x = 0 → deriv (deriv g) x ≠ 0) →
    (g a = a ∧ 1 < deriv g a ∧ g b = b ∧ 1 < deriv g b) →
    (c₁ ∈ Set.Ioo a b ∧ c₂ ∈ Set.Ioo a b ∧ c₁ < c₂ ∧
      {x ∈ Set.Icc a b | deriv g x = 0} = {c₁, c₂}) →
    (p₁ ∈ Set.Ioo a b ∧ g p₁ ∈ Set.Ioo a b ∧ g^[2] p₁ = p₁ ∧ g p₁ ≠ p₁ ∧
      |deriv (fun t => g^[2] t) p₁| < 1) →
    (p₂ ∈ Set.Ioo a b ∧ g p₂ ∈ Set.Ioo a b ∧ g^[2] p₂ = p₂ ∧ g p₂ ≠ p₂ ∧
      |deriv (fun t => g^[2] t) p₂| < 1) →
    ({p₁, g p₁} : Set ℝ) ≠ {p₂, g p₂} →
    c₂ ∈ chamberlandTwoCycleBasin g a b p₁ →
    c₁ ∈ chamberlandTwoCycleBasin g a b p₂ →
    MeasureTheory.volume
      (Set.Icc a b \ (chamberlandTwoCycleBasin g a b p₁ ∪ chamberlandTwoCycleBasin g a b p₂)) = 0 ∧
    ∀ q ∈ Set.Icc a b, (∃ m : ℕ, 1 ≤ m ∧ g^[m] q = q ∧ |deriv (fun t => g^[m] t) q| ≤ 1) →
      q = p₁ ∨ q = g p₁ ∨ q = p₂ ∨ q = g p₂

/-- Name-preserved specialization alias for Chamberland (1996) Theorem 3.2's cited
Singer + Blokh–Lyubich dynamical systems hypothesis on `I₂ = [μ₁, μ₃]` (zero custom axioms). -/
abbrev SingerBlokhLyubichOnI2 : Prop := SingerBlokhLyubichBimodal

private lemma second_two_cycle_pt :
    ∃ a₂ ∈ Set.Ioo (7 / 6 : ℝ) (6 / 5), chamberlandF^[2] a₂ = a₂ := by
  have hsq3_lo : 1.732 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_hi : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq5_lo : 2.236 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq5_hi : √5 < 2.2361 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hf76_eq : chamberlandF (7 / 6 : ℝ) = 17 / 12 + 5 * √3 / 12 := by
    rw [chamberlandF_eq, show Real.pi * (7 / 6 : ℝ) = Real.pi / 6 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_six]; ring
  have hf76_lo : 2.138 < chamberlandF (7 / 6 : ℝ) := by rw [hf76_eq]; linarith
  have hf76_hi : chamberlandF (7 / 6 : ℝ) < 2.139 := by rw [hf76_eq]; linarith
  have hf65_eq : chamberlandF (6 / 5 : ℝ) = 29 / 20 + 17 * (1 + √5) / 80 := by
    rw [chamberlandF_eq, show Real.pi * (6 / 5 : ℝ) = Real.pi / 5 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_five]; ring
  have hf65_lo : 2.137 < chamberlandF (6 / 5 : ℝ) := by rw [hf65_eq]; linarith
  have hf65_hi : chamberlandF (6 / 5 : ℝ) < 2.138 := by rw [hf65_eq]; linarith
  have hff_val : ∀ y : ℝ, 2.137 ≤ y → y ≤ 2.139 →
      1.168 < chamberlandF y ∧ chamberlandF y < 1.198 := by
    intro y hy1 hy2
    set u : ℝ := Real.pi * (y - 2)
    have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hu_lo : 0.430 < u := by dsimp [u]; nlinarith
    have hu_hi : u < 0.437 := by dsimp [u]; nlinarith
    have hcos_eq : Real.cos (Real.pi * y) = Real.cos u := by
      rw [show Real.pi * y = u + (1 : ℕ) * (2 * Real.pi) by dsimp [u]; ring, cos_add_nat_two_pi]
    have hcos_lo : 0.904 < Real.cos u := by
      have := Real.one_sub_sq_div_two_le_cos (x := u); nlinarith
    have hcos_hi : Real.cos u < 0.910 := by
      have hu2_sq : (u / 2) ^ 2 < 0.05 := by nlinarith
      have hu2_cube : (u / 2) ^ 3 < 0.012 := by nlinarith
      have hsin2 : u / 2 - (u / 2) ^ 3 / 6 < Real.sin (u / 2) := Real.sin_gt_sub_cube (by linarith)
      have hsin_lb : (0.213 : ℝ) < Real.sin (u / 2) := by linarith
      have hsq : (0.213 : ℝ) ^ 2 < Real.sin (u / 2) ^ 2 := by nlinarith
      have hcos_id : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
        have := Real.cos_two_mul (u / 2)
        rw [show 2 * (u / 2) = u by ring] at this
        linarith [Real.sin_sq_add_cos_sq (u / 2)]
      linarith
    rw [chamberlandF_eq, hcos_eq]
    constructor <;> nlinarith
  have hff76 : (7 / 6 : ℝ) < chamberlandF^[2] (7 / 6 : ℝ) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    exact lt_trans (by norm_num)
      (hff_val _ (by linarith only [hf76_lo]) (by linarith only [hf76_hi])).1
  have hff65 : chamberlandF^[2] (6 / 5 : ℝ) < (6 / 5 : ℝ) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    exact lt_trans
      (hff_val _ (by linarith only [hf65_lo]) (by linarith only [hf65_hi])).2 (by norm_num)
  have hcont2 : Continuous (fun t : ℝ => chamberlandF^[2] t - t) :=
    (continuous_chamberlandF.comp continuous_chamberlandF).sub continuous_id
  obtain ⟨a₂, ha₂_icc, ha₂_zero⟩ := intermediate_value_Icc' (by norm_num : (7 / 6 : ℝ) ≤ 6 / 5)
    hcont2.continuousOn
    (⟨by linarith, by linarith⟩ :
      (0 : ℝ) ∈ Set.Icc (chamberlandF^[2] (6 / 5) - 6 / 5) (chamberlandF^[2] (7 / 6) - 7 / 6))
  have ha₂_fix2 : chamberlandF^[2] a₂ = a₂ := by
    change chamberlandF^[2] a₂ - a₂ = 0 at ha₂_zero
    linarith only [ha₂_zero]
  exact ⟨a₂, ⟨lt_of_le_of_ne ha₂_icc.1 (fun h => by rw [← h] at ha₂_fix2; linarith),
    lt_of_le_of_ne ha₂_icc.2 (fun h => by rw [h] at ha₂_fix2; linarith)⟩, ha₂_fix2⟩

private lemma second_two_cycle_image {a₂ : ℝ} (ha₂ : a₂ ∈ Set.Icc (7 / 6 : ℝ) (6 / 5)) :
    2 < chamberlandF a₂ ∧ chamberlandF a₂ < 2.20 := by
  have hsq3_lo : 1.732 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_hi : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq5_lo : 2.236 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq5_hi : √5 < 2.2361 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set t : ℝ := Real.pi * (a₂ - 1)
  have ht_lo : Real.pi / 6 ≤ t := by
    dsimp [t]
    calc Real.pi / 6 = Real.pi * (7 / 6 - 1) := by ring
      _ ≤ Real.pi * (a₂ - 1) := mul_le_mul_of_nonneg_left (by linarith only [ha₂.1]) Real.pi_pos.le
  have ht_hi : t ≤ Real.pi / 5 := by
    dsimp [t]
    calc Real.pi * (a₂ - 1) ≤ Real.pi * (6 / 5 - 1) :=
          mul_le_mul_of_nonneg_left (by linarith only [ha₂.2]) Real.pi_pos.le
      _ = Real.pi / 5 := by ring
  have hcos_eq : Real.cos (Real.pi * a₂) = -Real.cos t := by
    rw [show Real.pi * a₂ = t + Real.pi by dsimp [t]; ring, Real.cos_add_pi]
  have hcos_t_lo : (1 + √5) / 4 ≤ Real.cos t := by
    rw [← Real.cos_pi_div_five]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos, ht_lo])
      (by linarith [Real.pi_pos]) ht_hi
  have hcos_t_hi : Real.cos t ≤ √3 / 2 := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos, ht_hi]) ht_lo
  constructor
  · rw [chamberlandF_eq, hcos_eq]
    have h1 : 0.809 ≤ Real.cos t := by linarith only [hcos_t_lo, hsq5_lo]
    have h2 : (10 / 12 : ℝ) ≤ (2 * a₂ + 1) / 4 := by linarith only [ha₂.1]
    have h3 : (10 / 12 : ℝ) * 0.809 ≤ (2 * a₂ + 1) / 4 * Real.cos t :=
      mul_le_mul h2 h1 (by norm_num) (by linarith only [ha₂.1])
    linarith only [ha₂.1, h3]
  · rw [chamberlandF_eq, hcos_eq]
    have h1 : Real.cos t ≤ 0.867 := by linarith only [hcos_t_hi, hsq3_hi]
    have h2 : (2 * a₂ + 1) / 4 ≤ 17 / 20 := by linarith only [ha₂.2]
    have h3 : (2 * a₂ + 1) / 4 * Real.cos t ≤ (17 / 20 : ℝ) * 0.867 :=
      mul_le_mul h2 h1 (by linarith only [hcos_t_lo, hsq5_lo]) (by norm_num)
    linarith only [ha₂.2, h3]

private lemma second_two_cycle_fp_a2 {a₂ : ℝ} (ha₂ : a₂ ∈ Set.Icc (7 / 6 : ℝ) (6 / 5)) :
    |chamberlandF' a₂| ≤ 1 / 5 := by
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsq3_hi : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq5_lo : 2.236 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  set t : ℝ := Real.pi * (a₂ - 1)
  have ht_lo : Real.pi / 6 ≤ t := by
    dsimp [t]
    calc Real.pi / 6 = Real.pi * (7 / 6 - 1) := by ring
      _ ≤ Real.pi * (a₂ - 1) := mul_le_mul_of_nonneg_left (by linarith only [ha₂.1]) Real.pi_pos.le
  have ht_hi : t ≤ Real.pi / 5 := by
    dsimp [t]
    calc Real.pi * (a₂ - 1) ≤ Real.pi * (6 / 5 - 1) :=
          mul_le_mul_of_nonneg_left (by linarith only [ha₂.2]) Real.pi_pos.le
      _ = Real.pi / 5 := by ring
  have hcos_eq : Real.cos (Real.pi * a₂) = -Real.cos t := by
    rw [show Real.pi * a₂ = t + Real.pi by dsimp [t]; ring, Real.cos_add_pi]
  have hsin_eq : Real.sin (Real.pi * a₂) = -Real.sin t := by
    rw [show Real.pi * a₂ = t + Real.pi by dsimp [t]; ring, Real.sin_add_pi]
  have hcos_t_lo : (1 + √5) / 4 ≤ Real.cos t := by
    rw [← Real.cos_pi_div_five]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [Real.pi_pos, ht_lo])
      (by linarith only [Real.pi_pos]) ht_hi
  have hcos_t_hi : Real.cos t ≤ √3 / 2 := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [Real.pi_pos])
      (by linarith only [Real.pi_pos, ht_hi]) ht_lo
  have hcos_num_lo : 0.809 ≤ Real.cos t := by linarith only [hcos_t_lo, hsq5_lo]
  have hcos_num_hi : Real.cos t ≤ 0.867 := by linarith only [hcos_t_hi, hsq3_hi]
  have hsin_lo : 1 / 2 ≤ Real.sin t := by
    have h1 := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
      ⟨by linarith only [Real.pi_pos, ht_lo], by linarith only [Real.pi_pos, ht_hi]⟩ ht_lo
    rw [Real.sin_pi_div_six] at h1; exact h1
  have hsin_hi : Real.sin t ≤ 0.59 := by
    have hsq : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith only [Real.sin_sq_add_cos_sq t]
    have hc2 : 0.654 < Real.cos t ^ 2 := by nlinarith only [hcos_num_lo]
    have hsin_sq : Real.sin t ^ 2 < 0.346 := by linarith only [hsq, hc2]
    have hs_nn : 0 ≤ Real.sin t := by linarith only [hsin_lo]
    nlinarith only [hsin_sq, hs_nn]
  have hfac_lo : 3.1415 * (10 / 3) / 4 ≤ Real.pi * (2 * a₂ + 1) / 4 :=
    div_le_div_of_nonneg_right
      (mul_le_mul hpi_gt.le (by linarith only [ha₂.1]) (by norm_num) Real.pi_pos.le) (by norm_num)
  have hfac_hi : Real.pi * (2 * a₂ + 1) / 4 ≤ 3.1416 * (17 / 5) / 4 :=
    div_le_div_of_nonneg_right
      (mul_le_mul hpi_lt.le (by linarith only [ha₂.2]) (by linarith only [ha₂.1]) (by norm_num))
      (by norm_num)
  have hprod_lo : (3.1415 * (10 / 3) / 4 : ℝ) * (1 / 2) ≤
      Real.pi * (2 * a₂ + 1) / 4 * Real.sin t :=
    mul_le_mul hfac_lo hsin_lo (by norm_num) (by linarith only [hfac_lo])
  have hprod_hi : Real.pi * (2 * a₂ + 1) / 4 * Real.sin t ≤
      (3.1416 * (17 / 5) / 4 : ℝ) * 0.59 :=
    mul_le_mul hfac_hi hsin_hi (by linarith only [hsin_lo]) (by norm_num)
  have hval : chamberlandF' a₂ =
      1 + Real.cos t / 2 - Real.pi * (2 * a₂ + 1) / 4 * Real.sin t := by
    unfold chamberlandF'
    rw [hcos_eq, hsin_eq]
    ring
  rw [hval, abs_le]
  exact ⟨by linarith only [hcos_num_lo, hprod_hi], by linarith only [hcos_num_hi, hprod_lo]⟩

private lemma second_two_cycle_fp_fa2 {a₂ : ℝ}
    (hlo : 2 < chamberlandF a₂) (hhi : chamberlandF a₂ < 2.20) :
    |chamberlandF' (chamberlandF a₂)| < 4 := by
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  set u : ℝ := Real.pi * (chamberlandF a₂ - 2)
  have hu_nn : 0 ≤ u := mul_nonneg Real.pi_pos.le (by linarith only [hlo])
  have hu_hi : u < 0.63 := by
    have hsub : chamberlandF a₂ - 2 ≤ 0.20 := by linarith only [hhi]
    have hmul : Real.pi * (chamberlandF a₂ - 2) ≤ 3.1416 * 0.20 :=
      mul_le_mul hpi_lt.le hsub (by linarith only [hlo]) (by norm_num)
    dsimp [u]
    linarith only [hmul]
  have hcos_eq' : Real.cos (Real.pi * chamberlandF a₂) = Real.cos u := by
    rw [show Real.pi * chamberlandF a₂ = u + (1 : ℕ) * (2 * Real.pi) by dsimp [u]; ring,
      cos_add_nat_two_pi]
  have hsin_eq' : Real.sin (Real.pi * chamberlandF a₂) = Real.sin u := by
    rw [show Real.pi * chamberlandF a₂ = u + (1 : ℕ) * (2 * Real.pi) by dsimp [u]; ring,
      sin_add_nat_two_pi]
  have hsin_u : Real.sin u ≤ 0.63 := (Real.sin_le hu_nn).trans hu_hi.le
  have hsin_nn : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu_nn (by linarith only [hu_hi, hpi_gt])
  have hfac_hi : Real.pi * (2 * chamberlandF a₂ + 1) / 4 ≤ 4.25 := by
    have h2f : 2 * chamberlandF a₂ + 1 ≤ 5.40 := by linarith only [hhi]
    have h2f_nn : 0 ≤ 2 * chamberlandF a₂ + 1 := by linarith only [hlo]
    have hmul : Real.pi * (2 * chamberlandF a₂ + 1) ≤ 3.1416 * 5.40 :=
      mul_le_mul hpi_lt.le h2f h2f_nn (by norm_num)
    linarith only [hmul]
  have hprod_hi : Real.pi * (2 * chamberlandF a₂ + 1) / 4 * Real.sin u ≤ 4.25 * 0.63 :=
    mul_le_mul hfac_hi hsin_u hsin_nn (by norm_num)
  have hprod_nn : 0 ≤ Real.pi * (2 * chamberlandF a₂ + 1) / 4 * Real.sin u :=
    mul_nonneg
      (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith only [hlo])) (by norm_num))
      hsin_nn
  have hcos_nn : 0 ≤ Real.cos u :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hu_nn, hpi_gt], by linarith only [hu_hi, hpi_gt]⟩
  unfold chamberlandF'
  rw [hcos_eq', hsin_eq', abs_lt]
  constructor <;> linarith only [hcos_nn, Real.cos_le_one u, hprod_hi, hprod_nn]

private lemma exists_second_attracting_two_cycle :
    ∃ a₂ ∈ Set.Ioo (7 / 6 : ℝ) (6 / 5),
      chamberlandF a₂ ∈ Set.Ioo 2 (chamberlandMu 3) ∧
      chamberlandF^[2] a₂ = a₂ ∧ chamberlandF a₂ ≠ a₂ ∧
      |deriv (fun t => chamberlandF^[2] t) a₂| < 1 := by
  obtain ⟨a₂, ha₂_ioo, ha₂_fix2⟩ := second_two_cycle_pt
  obtain ⟨hfa₂_lo, hfa₂_hi⟩ := second_two_cycle_image ⟨ha₂_ioo.1.le, ha₂_ioo.2.le⟩
  have hfa₂_mu3 : chamberlandF a₂ < chamberlandMu 3 := by linarith only [hfa₂_hi, mu3_bounds.1]
  have hfp_a2 : |chamberlandF' a₂| ≤ 1 / 5 := second_two_cycle_fp_a2 ⟨ha₂_ioo.1.le, ha₂_ioo.2.le⟩
  have hfp_fa2 : |chamberlandF' (chamberlandF a₂)| < 4 := second_two_cycle_fp_fa2 hfa₂_lo hfa₂_hi
  have hderiv_lt1 : |deriv (fun z => chamberlandF^[2] z) a₂| < 1 := by
    rw [(chamberlandF_iter_deriv 2 a₂).deriv, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Function.iterate_zero, Function.iterate_one, id_eq, abs_mul]
    have hmul : |chamberlandF' a₂| * |chamberlandF' (chamberlandF a₂)| < (1 / 5 : ℝ) * 4 :=
      calc
        |chamberlandF' a₂| * |chamberlandF' (chamberlandF a₂)|
            ≤ (1 / 5 : ℝ) * |chamberlandF' (chamberlandF a₂)| :=
                mul_le_mul_of_nonneg_right hfp_a2 (abs_nonneg _)
        _ < (1 / 5 : ℝ) * 4 := mul_lt_mul_of_pos_left hfp_fa2 (by norm_num)
    linarith only [hmul]
  exact ⟨a₂, ha₂_ioo, ⟨hfa₂_lo, hfa₂_mu3⟩, ha₂_fix2, by linarith only [ha₂_ioo.2, hfa₂_lo], hderiv_lt1⟩

private lemma crit1_mem_Ioo :
    chamberlandCrit 1 ∈ Set.Ioo (7 / 6 : ℝ) (1183 / 1000) := by
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsq3_lo : 1.732 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hfp76 : 0 < chamberlandF' (7 / 6 : ℝ) := by
    unfold chamberlandF'
    rw [show Real.pi * (7 / 6 : ℝ) = Real.pi / 6 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_six, Real.sin_pi_div_six]
    nlinarith [hsq3_lo, hpi_lt]
  have hfp1183 : chamberlandF' (1183 / 1000 : ℝ) < 0 := by
    set t : ℝ := Real.pi * (183 / 1000 : ℝ)
    have ht_lo : 0.5748 < t := by dsimp [t]; nlinarith [hpi_gt]
    have ht_hi : t < 0.5750 := by dsimp [t]; nlinarith [hpi_lt]
    have ht_pos : 0 < t := by linarith
    have hcos_eq : Real.cos (Real.pi * (1183 / 1000 : ℝ)) = -Real.cos t := by
      rw [show Real.pi * (1183 / 1000 : ℝ) = t + Real.pi by dsimp [t]; ring, Real.cos_add_pi]
    have hsin_eq : Real.sin (Real.pi * (1183 / 1000 : ℝ)) = -Real.sin t := by
      rw [show Real.pi * (1183 / 1000 : ℝ) = t + Real.pi by dsimp [t]; ring, Real.sin_add_pi]
    have hsin_lo : 0.542 < Real.sin t := by
      have h1 := Real.sin_gt_sub_cube ht_pos
      have htsq : t ^ 2 < 0.331 := by nlinarith
      have htcub : t ^ 3 < 0.191 := by nlinarith
      linarith
    have hcos_hi : Real.cos t < 0.840 := by
      have h1 := Real.sin_gt_sub_cube (by linarith : 0 < t / 2)
      have ht2sq : (t / 2) ^ 2 < 0.083 := by nlinarith
      have ht2cub : (t / 2) ^ 3 < 0.024 := by nlinarith
      have hsin2 : 0.283 < Real.sin (t / 2) := by linarith
      have hsq : 0.283 ^ 2 < Real.sin (t / 2) ^ 2 := by nlinarith
      have hcos_id : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have := Real.cos_two_mul (t / 2)
        rw [show 2 * (t / 2) = t by ring] at this
        linarith [Real.sin_sq_add_cos_sq (t / 2)]
      linarith
    unfold chamberlandF'
    rw [hcos_eq, hsin_eq]
    nlinarith [hpi_gt, hsin_lo, hcos_hi]
  obtain ⟨r, hr_icc, hr_zero⟩ := intermediate_value_Icc' (by norm_num : (7 / 6 : ℝ) ≤ 1183 / 1000)
    continuous_chamberlandF'.continuousOn
    (⟨hfp1183.le, hfp76.le⟩ :
      (0 : ℝ) ∈ Set.Icc (chamberlandF' (1183 / 1000)) (chamberlandF' (7 / 6)))
  have hc1_mem := (chamberlandCrit_half_mem 1 le_rfl).1 rfl
  have hc1_fp : chamberlandF' (chamberlandCrit 1) = 0 := by
    rw [← deriv_chamberlandF]; exact (chamberlandCrit_spec 1 le_rfl).2.2.1
  have hr_eq : r = chamberlandCrit 1 := (chamberlandF'_strictAnti_odd_half 0).injOn
    ⟨by norm_num; linarith [hr_icc.1], by norm_num; linarith [hr_icc.2]⟩
    ⟨by norm_num at hc1_mem ⊢; linarith [hc1_mem.1], by norm_num at hc1_mem ⊢; linarith [hc1_mem.2]⟩
    (by rw [hr_zero, hc1_fp])
  rw [← hr_eq]
  exact ⟨lt_of_le_of_ne hr_icc.1 (fun h => by rw [← h] at hr_zero; linarith),
    lt_of_le_of_ne hr_icc.2 (fun h => by rw [h] at hr_zero; linarith)⟩

private lemma crit1_in_A2_basin {a₂ : ℝ} (ha₂ : a₂ ∈ Set.Ioo (7 / 6 : ℝ) (6 / 5))
    (ha₂_fix : chamberlandF^[2] a₂ = a₂) :
    chamberlandCrit 1 ∈
      chamberlandTwoCycleBasin chamberlandF (chamberlandMu 1) (chamberlandMu 3) a₂ := by
  have hc1_ioo := crit1_mem_Ioo
  have hc1_765 : chamberlandCrit 1 ∈ Set.Icc (7 / 6 : ℝ) (6 / 5) :=
    ⟨hc1_ioo.1.le, hc1_ioo.2.le.trans (by norm_num)⟩
  have hmaps2 : Set.MapsTo (fun t => chamberlandF^[2] t)
      (Set.Icc (7 / 6 : ℝ) (6 / 5)) (Set.Icc (7 / 6 : ℝ) (6 / 5)) := by
    intro x hx
    have hsq3_lo : 1.732 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq3_hi : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq5_lo : 2.236 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hf76_eq : chamberlandF (7 / 6 : ℝ) = 17 / 12 + 5 * √3 / 12 := by
      rw [chamberlandF_eq, show Real.pi * (7 / 6 : ℝ) = Real.pi / 6 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_six]; ring
    have hf76_lo : 2.138 < chamberlandF (7 / 6 : ℝ) := by rw [hf76_eq]; linarith
    have hf76_hi : chamberlandF (7 / 6 : ℝ) < 2.1384 := by rw [hf76_eq]; linarith
    have hf65_lo : 2.1376 < chamberlandF (6 / 5 : ℝ) := by
      rw [chamberlandF_eq, show Real.pi * (6 / 5 : ℝ) = Real.pi / 5 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_five]
      linarith
    have hfp76_ub : chamberlandF' (7 / 6 : ℝ) < 1 / 8 := by
      have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
      unfold chamberlandF'
      rw [show Real.pi * (7 / 6 : ℝ) = Real.pi / 6 + Real.pi by ring,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_six, Real.sin_pi_div_six]
      nlinarith [hsq3_hi, hpi_gt]
    have hc1_fp : chamberlandF' (chamberlandCrit 1) = 0 := by
      rw [← deriv_chamberlandF]; exact (chamberlandCrit_spec 1 le_rfl).2.2.1
    have hanti_1_32 : StrictAntiOn chamberlandF' (Set.Icc (1 : ℝ) (3 / 2)) := by
      convert chamberlandF'_strictAnti_odd_half 0 using 2 <;> norm_num
    have hc1_132 : chamberlandCrit 1 ∈ Set.Icc (1 : ℝ) (3 / 2) := by
      norm_num; exact ⟨by linarith [hc1_ioo.1], by linarith [hc1_ioo.2]⟩
    have h76_132 : (7 / 6 : ℝ) ∈ Set.Icc (1 : ℝ) (3 / 2) := by norm_num
    have hmono_left : MonotoneOn chamberlandF (Set.Icc (7 / 6 : ℝ) (chamberlandCrit 1)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_chamberlandF.continuousOn
        (fun z _ => (hasDerivAt_chamberlandF z).differentiableAt.differentiableWithinAt)
      intro z hz
      rw [interior_Icc] at hz
      rw [deriv_chamberlandF, ← hc1_fp]
      exact hanti_1_32.antitoneOn ⟨by linarith [hz.1], by linarith [hz.2, hc1_ioo.2]⟩ hc1_132 hz.2.le
    have hanti_right : AntitoneOn chamberlandF (Set.Icc (chamberlandCrit 1) (6 / 5 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) continuous_chamberlandF.continuousOn
        (fun z _ => (hasDerivAt_chamberlandF z).differentiableAt.differentiableWithinAt)
      intro z hz
      rw [interior_Icc] at hz
      rw [deriv_chamberlandF, ← hc1_fp]
      exact hanti_1_32.antitoneOn hc1_132 ⟨by linarith [hz.1, hc1_ioo.1], by linarith [hz.2]⟩ hz.1.le
    have hfc1_ub : chamberlandF (chamberlandCrit 1) ≤ 2.1405 := by
      obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_deriv_eq_slope chamberlandF hc1_ioo.1
        continuous_chamberlandF.continuousOn
        (fun z _ => (hasDerivAt_chamberlandF z).differentiableAt.differentiableWithinAt)
      rw [deriv_chamberlandF] at hξ_slope
      have hfp_xi : chamberlandF' ξ < 1 / 8 := by
        have hlt := hanti_1_32 h76_132
          ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2, hc1_ioo.2]⟩ hξ_mem.1
        linarith
      have hdiff : chamberlandF (chamberlandCrit 1) - chamberlandF (7 / 6) =
          chamberlandF' ξ * (chamberlandCrit 1 - 7 / 6) := by
        rw [hξ_slope, div_mul_cancel₀ _ (sub_ne_zero.mpr hc1_ioo.1.ne')]
      have hsub_le : chamberlandCrit 1 - 7 / 6 ≤ 1183 / 1000 - 7 / 6 := by linarith [hc1_ioo.2]
      have hpos_xi : 0 ≤ chamberlandF' ξ := by
        rw [← hc1_fp]
        exact hanti_1_32.antitoneOn ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2, hc1_ioo.2]⟩
          hc1_132 hξ_mem.2.le
      nlinarith
    have hfx_bounds : 2.137 ≤ chamberlandF x ∧ chamberlandF x ≤ 2.1405 := by
      by_cases hxc : x ≤ chamberlandCrit 1
      · exact ⟨by linarith [hf76_lo, hmono_left ⟨by norm_num, hc1_ioo.1.le⟩ ⟨hx.1, hxc⟩ hx.1],
          (hmono_left ⟨hx.1, hxc⟩ ⟨hc1_ioo.1.le, le_rfl⟩ hxc).trans hfc1_ub⟩
      · have hcx : chamberlandCrit 1 ≤ x := (not_le.mp hxc).le
        exact ⟨by linarith [hf65_lo, hanti_right ⟨hcx, hx.2⟩ ⟨hc1_765.2, by norm_num⟩ hx.2],
          (hanti_right ⟨le_rfl, hc1_765.2⟩ ⟨hcx, hx.2⟩ hcx).trans hfc1_ub⟩
    set y := chamberlandF x
    set u : ℝ := Real.pi * (y - 2)
    have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hu_lo : 0.430 < u := by dsimp [u]; nlinarith [hfx_bounds.1]
    have hu_hi : u < 0.442 := by dsimp [u]; nlinarith [hfx_bounds.2]
    have hcos_eq : Real.cos (Real.pi * y) = Real.cos u := by
      rw [show Real.pi * y = u + (1 : ℕ) * (2 * Real.pi) by dsimp [u]; ring, cos_add_nat_two_pi]
    have hcos_lo : 0.9023 < Real.cos u := by
      have := Real.one_sub_sq_div_two_le_cos (x := u); nlinarith
    have hcos_hi : Real.cos u < 0.910 := by
      have hu2_sq : (u / 2) ^ 2 < 0.05 := by nlinarith
      have hu2_cube : (u / 2) ^ 3 < 0.012 := by nlinarith
      have hsin2 : u / 2 - (u / 2) ^ 3 / 6 < Real.sin (u / 2) := Real.sin_gt_sub_cube (by linarith)
      have hsin_lb : (0.213 : ℝ) < Real.sin (u / 2) := by linarith
      have hsq : (0.213 : ℝ) ^ 2 < Real.sin (u / 2) ^ 2 := by nlinarith
      have hcos_id : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
        have := Real.cos_two_mul (u / 2)
        rw [show 2 * (u / 2) = u by ring] at this
        linarith [Real.sin_sq_add_cos_sq (u / 2)]
      linarith
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    change 7 / 6 ≤ chamberlandF y ∧ chamberlandF y ≤ 6 / 5
    rw [chamberlandF_eq, hcos_eq]
    constructor <;> nlinarith [hfx_bounds.1, hfx_bounds.2]
  have hcontract : ∀ x ∈ Set.Icc (7 / 6 : ℝ) (6 / 5),
      |chamberlandF^[2] x - a₂| ≤ (4 / 5 : ℝ) * |x - a₂| := by
    intro x hx
    rcases eq_or_ne x a₂ with rfl | hne
    · rw [ha₂_fix, sub_self, abs_zero, mul_zero]
    · have hderiv_bd : ∀ z ∈ Set.Icc (7 / 6 : ℝ) (6 / 5),
          |deriv (fun t => chamberlandF^[2] t) z| ≤ 4 / 5 := by
        intro z hz
        rw [(chamberlandF_iter_deriv 2 z).deriv, Finset.prod_range_succ, Finset.prod_range_one]
        simp only [Function.iterate_zero, Function.iterate_one, id_eq, abs_mul]
        have hz1 := second_two_cycle_fp_a2 hz
        have hfz := second_two_cycle_image hz
        have hz2 := second_two_cycle_fp_fa2 hfz.1 hfz.2
        calc
          |chamberlandF' z| * |chamberlandF' (chamberlandF z)|
              ≤ (1 / 5 : ℝ) * |chamberlandF' (chamberlandF z)| :=
                  mul_le_mul_of_nonneg_right hz1 (abs_nonneg _)
          _ ≤ (1 / 5 : ℝ) * 4 := mul_le_mul_of_nonneg_left hz2.le (by norm_num)
          _ = 4 / 5 := by norm_num
      have hmvt : ∀ u v : ℝ, u ∈ Set.Icc (7 / 6 : ℝ) (6 / 5) →
          v ∈ Set.Icc (7 / 6 : ℝ) (6 / 5) → u < v →
          |chamberlandF^[2] u - chamberlandF^[2] v| ≤ (4 / 5 : ℝ) * |u - v| := by
        intro u v hu hv huv
        obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_deriv_eq_slope (fun t => chamberlandF^[2] t) huv
          ((continuous_chamberlandF.comp continuous_chamberlandF).continuousOn)
          (fun t _ => (chamberlandF_iter_deriv 2 t).differentiableAt.differentiableWithinAt)
        have hξ_icc : ξ ∈ Set.Icc (7 / 6 : ℝ) (6 / 5) :=
          ⟨hu.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hv.2⟩
        have hbd := hderiv_bd ξ hξ_icc
        rw [hξ_slope, abs_div] at hbd
        have hvu_pos : 0 < |v - u| := abs_pos.mpr (sub_ne_zero.mpr huv.ne')
        rw [div_le_iff₀ hvu_pos] at hbd
        rw [abs_sub_comm u v, abs_sub_comm (chamberlandF^[2] u) (chamberlandF^[2] v)]
        exact hbd
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · nth_rw 1 [← ha₂_fix]
        exact hmvt x a₂ hx ⟨ha₂.1.le, ha₂.2.le⟩ hlt
      · nth_rw 1 [← ha₂_fix]
        simpa [abs_sub_comm] using hmvt a₂ x ⟨ha₂.1.le, ha₂.2.le⟩ hx hgt
  have horb_bd : ∀ k : ℕ, chamberlandF^[2 * k] (chamberlandCrit 1) ∈ Set.Icc (7 / 6 : ℝ) (6 / 5) ∧
      |chamberlandF^[2 * k] (chamberlandCrit 1) - a₂| ≤ (4 / 5 : ℝ) ^ k * |chamberlandCrit 1 - a₂| := by
    intro k
    induction k with
    | zero => simpa using hc1_765
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply]
      refine ⟨hmaps2 ih.1, ?_⟩
      have hstep := hcontract (chamberlandF^[2 * k] (chamberlandCrit 1)) ih.1
      calc
        |chamberlandF^[2] (chamberlandF^[2 * k] (chamberlandCrit 1)) - a₂|
            ≤ (4 / 5 : ℝ) * |chamberlandF^[2 * k] (chamberlandCrit 1) - a₂| := hstep
        _ ≤ (4 / 5 : ℝ) * ((4 / 5 : ℝ) ^ k * |chamberlandCrit 1 - a₂|) :=
              mul_le_mul_of_nonneg_left ih.2 (by norm_num)
        _ = (4 / 5 : ℝ) ^ (k + 1) * |chamberlandCrit 1 - a₂| := by rw [pow_succ']; ring
  have htend_even : Tendsto (fun k : ℕ => chamberlandF^[2 * k] (chamberlandCrit 1)) atTop (nhds a₂) := by
    rw [Metric.tendsto_atTop]
    have hpow0 : Tendsto (fun k : ℕ => (4 / 5 : ℝ) ^ k * |chamberlandCrit 1 - a₂|) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (4 / 5 : ℝ) < 1)).mul_const
        |chamberlandCrit 1 - a₂|
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow0) ε hε
    refine ⟨N, fun k hk => ?_⟩
    have hkN := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hkN
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (horb_bd k).2 hkN
  have htend_odd : Tendsto (fun k : ℕ => chamberlandF^[2 * k + 1] (chamberlandCrit 1))
      atTop (nhds (chamberlandF a₂)) := by
    have heq : (fun k : ℕ => chamberlandF^[2 * k + 1] (chamberlandCrit 1)) =
        (fun k : ℕ => chamberlandF (chamberlandF^[2 * k] (chamberlandCrit 1))) := by
      ext k; rw [Function.iterate_succ_apply']
    rw [heq]
    exact (continuous_chamberlandF.continuousAt (x := a₂)).tendsto.comp htend_even
  have hc1_I2 : chamberlandCrit 1 ∈ Set.Icc (chamberlandMu 1) (chamberlandMu 3) :=
    ⟨(chamberlandCrit_spec 1 le_rfl).1.le,
     (chamberlandCrit_spec 1 le_rfl).2.1.le.trans (chamberlandMu_strictMono.monotone (by decide : 2 ≤ 3))⟩
  exact ⟨hc1_I2, Or.inl ⟨htend_even, htend_odd⟩⟩

private lemma crit2_mem_Ioo :
    chamberlandCrit 2 ∈ Set.Ioo (39 / 20 : ℝ) (49 / 25) := by
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hfp3920 : chamberlandF' (39 / 20 : ℝ) < 0 := by
    set s : ℝ := Real.pi / 20
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hs_lo : 0.157 < s := by dsimp [s]; linarith
    have hs_hi : s < 0.1571 := by dsimp [s]; linarith
    have hcos_eq : Real.cos (Real.pi * (39 / 20 : ℝ)) = Real.cos s := by
      rw [show Real.pi * (39 / 20 : ℝ) = -s + (1 : ℕ) * (2 * Real.pi) by dsimp [s]; ring,
        cos_add_nat_two_pi, Real.cos_neg]
    have hsin_eq : Real.sin (Real.pi * (39 / 20 : ℝ)) = -Real.sin s := by
      rw [show Real.pi * (39 / 20 : ℝ) = -s + (1 : ℕ) * (2 * Real.pi) by dsimp [s]; ring,
        sin_add_nat_two_pi, Real.sin_neg]
    have hcos_lb : 0.987 < Real.cos s := by
      have := Real.one_sub_sq_div_two_le_cos (x := s); nlinarith
    have hsin_lb : 0.156 < Real.sin s := by
      have := Real.sin_gt_sub_cube hs_pos
      have hssq : s ^ 2 < 0.025 := by nlinarith
      have hscub : s ^ 3 < 0.004 := by nlinarith
      linarith
    unfold chamberlandF'
    rw [hcos_eq, hsin_eq]
    nlinarith [hpi_gt]
  have hfp4925 : 0 < chamberlandF' (49 / 25 : ℝ) := by
    set s : ℝ := Real.pi / 25
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hs_hi : s ≤ 0.1257 := by dsimp [s]; linarith
    have hcos_eq : Real.cos (Real.pi * (49 / 25 : ℝ)) = Real.cos s := by
      rw [show Real.pi * (49 / 25 : ℝ) = -s + (1 : ℕ) * (2 * Real.pi) by dsimp [s]; ring,
        cos_add_nat_two_pi, Real.cos_neg]
    have hsin_eq : Real.sin (Real.pi * (49 / 25 : ℝ)) = -Real.sin s := by
      rw [show Real.pi * (49 / 25 : ℝ) = -s + (1 : ℕ) * (2 * Real.pi) by dsimp [s]; ring,
        sin_add_nat_two_pi, Real.sin_neg]
    have hsin_ub : Real.sin s ≤ 0.1257 := (Real.sin_le hs_pos.le).trans hs_hi
    unfold chamberlandF'
    rw [hcos_eq, hsin_eq]
    nlinarith [Real.cos_le_one s, hpi_lt]
  obtain ⟨r, hr_icc, hr_zero⟩ := intermediate_value_Icc (by norm_num : (39 / 20 : ℝ) ≤ 49 / 25)
    continuous_chamberlandF'.continuousOn
    (⟨hfp3920.le, hfp4925.le⟩ :
      (0 : ℝ) ∈ Set.Icc (chamberlandF' (39 / 20)) (chamberlandF' (49 / 25)))
  have hc2_mem := (chamberlandCrit_half_mem 2 (by decide)).2 rfl
  have hc2_fp : chamberlandF' (chamberlandCrit 2) = 0 := by
    rw [← deriv_chamberlandF]; exact (chamberlandCrit_spec 2 (by decide)).2.2.1
  have hr_eq : r = chamberlandCrit 2 := chamberlandF'_unique_root_half_even 0
    ⟨by norm_num; linarith [hr_icc.1], by norm_num; linarith [hr_icc.2]⟩
    ⟨by norm_num at hc2_mem ⊢; linarith [hc2_mem.1], by norm_num at hc2_mem ⊢; linarith [hc2_mem.2]⟩
    hr_zero hc2_fp
  rw [← hr_eq]
  exact ⟨lt_of_le_of_ne hr_icc.1 (fun h => by rw [← h] at hr_zero; linarith),
    lt_of_le_of_ne hr_icc.2 (fun h => by rw [h] at hr_zero; linarith)⟩

private lemma crit2_in_A1_basin :
    chamberlandCrit 2 ∈
      chamberlandTwoCycleBasin chamberlandF (chamberlandMu 1) (chamberlandMu 3) 1 := by
  have hc2_ioo := crit2_mem_Ioo
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hc2_fp : chamberlandF' (chamberlandCrit 2) = 0 := by
    rw [← deriv_chamberlandF]; exact (chamberlandCrit_spec 2 (by decide)).2.2.1
  have hfp_nonneg_c2_2 : ∀ y ∈ Set.Icc (49 / 25 : ℝ) 2, 0 ≤ chamberlandF' y := by
    intro y hy
    by_contra hneg
    push Not at hneg
    have hfp2 : chamberlandF' (2 : ℝ) = 1 / 2 := by
      unfold chamberlandF'
      rw [show Real.pi * 2 = (1 : ℕ) * (2 * Real.pi) by ring, cos_nat_two_pi, sin_nat_two_pi]; norm_num
    obtain ⟨r, hr_icc, hr_zero⟩ := intermediate_value_Icc hy.2 continuous_chamberlandF'.continuousOn
      (⟨hneg.le, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (chamberlandF' y) (chamberlandF' 2))
    have hc2_mem := (chamberlandCrit_half_mem 2 (by decide)).2 rfl
    have heq := chamberlandF'_unique_root_half_even 0
      ⟨by norm_num; linarith [hy.1, hr_icc.1], by norm_num; linarith [hr_icc.2]⟩
      ⟨by norm_num at hc2_mem ⊢; linarith [hc2_mem.1], by norm_num at hc2_mem ⊢; linarith [hc2_mem.2]⟩
      hr_zero hc2_fp
    linarith [hc2_ioo.2, hy.1, hr_icc.1]
  have hfc2_mem : chamberlandF (chamberlandCrit 2) ∈ Set.Icc (39 / 40 : ℝ) 1 := by
    have hlo : (39 / 40 : ℝ) ≤ chamberlandF (chamberlandCrit 2) := by
      have h1 := chamberlandF_ge_half (by linarith [hc2_ioo.1] : 0 ≤ chamberlandCrit 2)
      linarith [hc2_ioo.1]
    have hhi : chamberlandF (chamberlandCrit 2) ≤ 1 := by
      have hf2 : chamberlandF 2 = 1 := by simpa [shortcutStep] using chamberlandF_nat 2
      have hc2_mem := (chamberlandCrit_half_mem 2 (by decide)).2 rfl
      have hmono_c2_2 : MonotoneOn chamberlandF (Set.Icc (chamberlandCrit 2) 2) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_chamberlandF.continuousOn
          (fun z _ => (hasDerivAt_chamberlandF z).differentiableAt.differentiableWithinAt)
        intro z hz
        rw [interior_Icc] at hz
        rw [deriv_chamberlandF]
        by_cases hz49 : 49 / 25 ≤ z
        · exact hfp_nonneg_c2_2 z ⟨hz49, hz.2.le⟩
        · by_contra hneg
          push Not at hneg
          have hfp2 : chamberlandF' (2 : ℝ) = 1 / 2 := by
            unfold chamberlandF'
            rw [show Real.pi * 2 = (1 : ℕ) * (2 * Real.pi) by ring, cos_nat_two_pi, sin_nat_two_pi]
            norm_num
          obtain ⟨r, hr_icc, hr_zero⟩ := intermediate_value_Icc hz.2.le continuous_chamberlandF'.continuousOn
            (⟨hneg.le, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (chamberlandF' z) (chamberlandF' 2))
          have heq := chamberlandF'_unique_root_half_even 0
            ⟨by norm_num at hc2_mem ⊢; linarith [hc2_mem.1, hz.1, hr_icc.1], hr_icc.2⟩
            ⟨by norm_num at hc2_mem ⊢; linarith [hc2_mem.1], by norm_num at hc2_mem ⊢; linarith [hc2_mem.2]⟩
            hr_zero hc2_fp
          have hz_eq : z = chamberlandCrit 2 := by linarith [hz.1, hr_icc.1]
          rw [hz_eq, hc2_fp] at hneg
          exact lt_irrefl (0 : ℝ) hneg
      exact (hmono_c2_2 ⟨le_rfl, hc2_ioo.2.le.trans (by norm_num)⟩
        ⟨hc2_ioo.2.le.trans (by norm_num), le_rfl⟩ (hc2_ioo.2.le.trans (by norm_num))).trans hf2.le
    exact ⟨hlo, hhi⟩
  have hmaps2 : Set.MapsTo (fun t => chamberlandF^[2] t)
      (Set.Icc (39 / 40 : ℝ) 1) (Set.Icc (39 / 40 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (39 / 40 : ℝ) 1, |chamberlandF^[2] t - 1| ≤ (9 / 10 : ℝ) * |t - 1| := by
    have hstep_ft : ∀ t ∈ Set.Icc (39 / 40 : ℝ) 1,
        chamberlandF t ∈ Set.Icc (49 / 25 : ℝ) 2 ∧ 0 ≤ chamberlandF' t ∧ chamberlandF' t ≤ 1.7 := by
      intro t ht
      set s : ℝ := 1 - t
      have hs_nn : 0 ≤ s := by dsimp [s]; linarith [ht.2]
      have hs_ub : s ≤ 1 / 40 := by dsimp [s]; linarith [ht.1]
      have hcos_eq : Real.cos (Real.pi * t) = -Real.cos (Real.pi * s) := by
        rw [show Real.pi * t = -(Real.pi * s) + Real.pi by dsimp [s]; ring, Real.cos_add_pi, Real.cos_neg]
      have hsin_eq : Real.sin (Real.pi * t) = Real.sin (Real.pi * s) := by
        rw [show Real.pi * t = -(Real.pi * s) + Real.pi by dsimp [s]; ring, Real.sin_add_pi, Real.sin_neg, neg_neg]
      have hpis_nn : 0 ≤ Real.pi * s := mul_nonneg Real.pi_pos.le hs_nn
      have hpis_ub : Real.pi * s ≤ 0.07855 := by nlinarith [hpi_lt, hs_ub]
      have hcos_lb : 0.9969 < Real.cos (Real.pi * s) := by
        have := Real.one_sub_sq_div_two_le_cos (x := Real.pi * s)
        nlinarith [hpis_nn]
      have hsin_nn : 0 ≤ Real.sin (Real.pi * s) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hpis_nn (by linarith [hpis_ub, Real.pi_gt_three])
      have hsin_ub : Real.sin (Real.pi * s) ≤ 0.079 :=
        (Real.sin_le hpis_nn).trans (by linarith [hpis_ub])
      have hft_lo : 49 / 25 ≤ chamberlandF t := by
        rw [chamberlandF_eq, hcos_eq, mul_neg, sub_neg_eq_add]
        have hmul := mul_le_mul (by linarith [ht.1] : (2 * (39 / 40 : ℝ) + 1) / 4 ≤ (2 * t + 1) / 4)
          hcos_lb.le (by norm_num) (by linarith [ht.1])
        linarith [ht.1, hmul]
      have hft_hi : chamberlandF t ≤ 2 := by
        rw [chamberlandF_eq, hcos_eq]
        have hcos_le1 : Real.cos (Real.pi * s) ≤ 1 := Real.cos_le_one _
        nlinarith [ht.2, hcos_le1]
      have hfp_lo : 0 ≤ chamberlandF' t := by
        unfold chamberlandF'
        rw [hcos_eq, hsin_eq]
        have : 0 ≤ Real.pi * (2 * t + 1) / 4 * Real.sin (Real.pi * s) := by
          have := Real.pi_pos; have := ht.1; positivity
        nlinarith [Real.cos_le_one (Real.pi * s)]
      have hfp_hi : chamberlandF' t ≤ 1.7 := by
        unfold chamberlandF'
        rw [hcos_eq, hsin_eq]
        have hfac : Real.pi * (2 * t + 1) / 4 ≤ 3.1416 * 3 / 4 := by nlinarith [ht.2, hpi_lt]
        have hmul := mul_le_mul hfac hsin_ub hsin_nn (by norm_num)
        nlinarith [Real.cos_le_one (Real.pi * s)]
      exact ⟨⟨hft_lo, hft_hi⟩, hfp_lo, hfp_hi⟩
    have hstep_fy : ∀ y ∈ Set.Icc (49 / 25 : ℝ) 2, 0 ≤ chamberlandF' y ∧ chamberlandF' y ≤ 0.51 := by
      intro y hy
      refine ⟨hfp_nonneg_c2_2 y hy, ?_⟩
      set s : ℝ := 2 - y
      have hs_nn : 0 ≤ s := by dsimp [s]; linarith [hy.2]
      have hs_ub : s ≤ 1 / 25 := by dsimp [s]; linarith [hy.1]
      have hcos_eq : Real.cos (Real.pi * y) = Real.cos (Real.pi * s) := by
        rw [show Real.pi * y = -(Real.pi * s) + (1 : ℕ) * (2 * Real.pi) by dsimp [s]; ring,
          cos_add_nat_two_pi, Real.cos_neg]
      have hsin_eq : Real.sin (Real.pi * y) = -Real.sin (Real.pi * s) := by
        rw [show Real.pi * y = -(Real.pi * s) + (1 : ℕ) * (2 * Real.pi) by dsimp [s]; ring,
          sin_add_nat_two_pi, Real.sin_neg]
      have hpis_nn : 0 ≤ Real.pi * s := mul_nonneg Real.pi_pos.le hs_nn
      have hpis_ub : Real.pi * s ≤ 0.126 := by nlinarith [hpi_lt, hs_ub]
      have hcos_lb : 0.99 < Real.cos (Real.pi * s) := by
        have := Real.one_sub_sq_div_two_le_cos (x := Real.pi * s)
        nlinarith [hpis_nn]
      have hsin_nn : 0 ≤ Real.sin (Real.pi * s) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hpis_nn (by linarith [hpis_ub, Real.pi_gt_three])
      have hterm : 0 ≤ Real.pi * (2 * y + 1) / 4 * Real.sin (Real.pi * s) := by
        have := Real.pi_pos; have := hy.1; positivity
      unfold chamberlandF'
      rw [hcos_eq, hsin_eq]
      linarith
    have hderiv2_bd : ∀ t ∈ Set.Icc (39 / 40 : ℝ) 1,
        0 ≤ deriv (fun z => chamberlandF^[2] z) t ∧
        deriv (fun z => chamberlandF^[2] z) t ≤ 9 / 10 := by
      intro t ht
      rw [(chamberlandF_iter_deriv 2 t).deriv, Finset.prod_range_succ, Finset.prod_range_one]
      simp only [Function.iterate_zero, Function.iterate_one, id_eq]
      obtain ⟨hft_mem, hfp_lo, hfp_hi⟩ := hstep_ft t ht
      obtain ⟨hfy_lo, hfy_hi⟩ := hstep_fy (chamberlandF t) hft_mem
      exact ⟨mul_nonneg hfp_lo hfy_lo, by nlinarith⟩
    have hf2_1 : chamberlandF^[2] 1 = 1 := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      have hf1 : chamberlandF 1 = 2 := by simpa [shortcutStep] using chamberlandF_nat 1
      have hf2 : chamberlandF 2 = 1 := by simpa [shortcutStep] using chamberlandF_nat 2
      rw [hf1, hf2]
    have hcontract : ∀ t ∈ Set.Icc (39 / 40 : ℝ) 1,
        |chamberlandF^[2] t - 1| ≤ (9 / 10 : ℝ) * |t - 1| := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [hf2_1, sub_self, abs_zero, mul_zero]
      · obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_deriv_eq_slope (fun z => chamberlandF^[2] z) hlt
          ((continuous_chamberlandF.comp continuous_chamberlandF).continuousOn)
          (fun z _ => (chamberlandF_iter_deriv 2 z).differentiableAt.differentiableWithinAt)
        have hbd := hderiv2_bd ξ ⟨ht.1.trans hξ_mem.1.le, hξ_mem.2.le⟩
        rw [hf2_1] at hξ_slope
        have hsub_pos : 0 < 1 - t := sub_pos.mpr hlt
        have heq : chamberlandF^[2] t - 1 = -deriv (fun z => chamberlandF^[2] z) ξ * (1 - t) := by
          rw [hξ_slope]; field_simp [hsub_pos.ne']; ring
        rw [heq, abs_mul, abs_neg, abs_of_nonneg hbd.1, abs_of_nonneg hsub_pos.le, abs_sub_comm t 1,
          abs_of_nonneg hsub_pos.le]
        exact mul_le_mul_of_nonneg_right hbd.2 hsub_pos.le
    refine ⟨fun t ht => ?_, hcontract⟩
    have hmono : MonotoneOn (fun z => chamberlandF^[2] z) (Set.Icc (39 / 40 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (continuous_chamberlandF.comp continuous_chamberlandF).continuousOn
        (fun z _ => (chamberlandF_iter_deriv 2 z).differentiableAt.differentiableWithinAt)
      intro z hz
      rw [interior_Icc] at hz
      exact (hderiv2_bd z ⟨hz.1.le, hz.2.le⟩).1
    have hle1 : chamberlandF^[2] t ≤ 1 := by
      rw [← hf2_1]
      exact hmono ht ⟨by norm_num, le_rfl⟩ ht.2
    have hge : (39 / 40 : ℝ) ≤ chamberlandF^[2] t := by
      have hc := hcontract t ht
      rw [abs_of_nonpos (by linarith [hle1]), abs_of_nonpos (by linarith [ht.2])] at hc
      linarith [ht.1]
    exact ⟨hge, hle1⟩
  have horb_bd : ∀ k : ℕ, chamberlandF^[2 * k] (chamberlandF (chamberlandCrit 2)) ∈ Set.Icc (39 / 40 : ℝ) 1 ∧
      |chamberlandF^[2 * k] (chamberlandF (chamberlandCrit 2)) - 1| ≤
        (9 / 10 : ℝ) ^ k * |chamberlandF (chamberlandCrit 2) - 1| := by
    intro k
    induction k with
    | zero => simpa using hfc2_mem
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply]
      refine ⟨hmaps2.1 ih.1, ?_⟩
      have hstep := hmaps2.2 (chamberlandF^[2 * k] (chamberlandF (chamberlandCrit 2))) ih.1
      calc
        |chamberlandF^[2] (chamberlandF^[2 * k] (chamberlandF (chamberlandCrit 2))) - 1|
            ≤ (9 / 10 : ℝ) * |chamberlandF^[2 * k] (chamberlandF (chamberlandCrit 2)) - 1| := hstep
        _ ≤ (9 / 10 : ℝ) * ((9 / 10 : ℝ) ^ k * |chamberlandF (chamberlandCrit 2) - 1|) :=
              mul_le_mul_of_nonneg_left ih.2 (by norm_num)
        _ = (9 / 10 : ℝ) ^ (k + 1) * |chamberlandF (chamberlandCrit 2) - 1| := by rw [pow_succ']; ring
  have htend_fc2_even :
      Tendsto (fun k : ℕ => chamberlandF^[2 * k] (chamberlandF (chamberlandCrit 2))) atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    have hpow0 : Tendsto (fun k : ℕ => (9 / 10 : ℝ) ^ k * |chamberlandF (chamberlandCrit 2) - 1|)
        atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (9 / 10 : ℝ) < 1)).mul_const
        |chamberlandF (chamberlandCrit 2) - 1|
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow0) ε hε
    refine ⟨N, fun k hk => ?_⟩
    have hkN := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hkN
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (horb_bd k).2 hkN
  have htend_odd : Tendsto (fun k : ℕ => chamberlandF^[2 * k + 1] (chamberlandCrit 2)) atTop (nhds 1) := by
    have heq : (fun k : ℕ => chamberlandF^[2 * k + 1] (chamberlandCrit 2)) =
        (fun k : ℕ => chamberlandF^[2 * k] (chamberlandF (chamberlandCrit 2))) := by
      ext k
      rw [show 2 * k + 1 = 2 * k + 1 by rfl, Function.iterate_add_apply, Function.iterate_one]
    rw [heq]
    exact htend_fc2_even
  have htend_even : Tendsto (fun k : ℕ => chamberlandF^[2 * k] (chamberlandCrit 2))
      atTop (nhds (chamberlandF 1)) := by
    have hf1 : chamberlandF 1 = 2 := by simpa [shortcutStep] using chamberlandF_nat 1
    have hshift : Tendsto (fun k : ℕ => chamberlandF^[2 * (k + 1)] (chamberlandCrit 2))
        atTop (nhds (chamberlandF 1)) := by
      have heq : (fun k : ℕ => chamberlandF^[2 * (k + 1)] (chamberlandCrit 2)) =
          (fun k : ℕ => chamberlandF (chamberlandF^[2 * k + 1] (chamberlandCrit 2))) := by
        ext k
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply']
      rw [heq]
      exact (continuous_chamberlandF.continuousAt (x := 1)).tendsto.comp htend_odd
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  have hc2_I2 : chamberlandCrit 2 ∈ Set.Icc (chamberlandMu 1) (chamberlandMu 3) :=
    ⟨(chamberlandMu_strictMono.monotone (by decide : 1 ≤ 2)).trans (chamberlandCrit_spec 2 (by decide)).1.le,
     (chamberlandCrit_spec 2 (by decide)).2.1.le⟩
  exact ⟨hc2_I2, Or.inr ⟨htend_even, htend_odd⟩⟩

private lemma I2_crit_set :
    {x ∈ Set.Icc (chamberlandMu 1) (chamberlandMu 3) | deriv chamberlandF x = 0} =
      {chamberlandCrit 1, chamberlandCrit 2} := by
  have hmu1_pos : 0 < chamberlandMu 1 := by
    have := (chamberlandMu_half_mem 1 le_rfl).1 rfl; norm_num at this; exact this.1
  ext x
  simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx1, hx3⟩, hcrit⟩
    obtain ⟨n, rfl⟩ := chamberlandCrit_exhaustive (le_trans hmu1_pos.le hx1) hcrit
    have hn_lt3 : n + 1 < 3 := by
      by_contra hge
      have hmu_le : chamberlandMu 3 ≤ chamberlandMu (n + 1) :=
        chamberlandMu_strictMono.monotone (by omega)
      linarith [(chamberlandCrit_spec (n + 1) (by omega)).1]
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨(chamberlandCrit_spec 1 le_rfl).1.le,
        (chamberlandCrit_spec 1 le_rfl).2.1.le.trans (chamberlandMu_strictMono.monotone (by decide : 2 ≤ 3))⟩,
        (chamberlandCrit_spec 1 le_rfl).2.2.1⟩
    · exact ⟨⟨(chamberlandMu_strictMono.monotone (by decide : 1 ≤ 2)).trans
        (chamberlandCrit_spec 2 (by decide)).1.le,
        (chamberlandCrit_spec 2 (by decide)).2.1.le⟩,
        (chamberlandCrit_spec 2 (by decide)).2.2.1⟩

private lemma chamberlandF'_mu3_gt_one : 1 < deriv chamberlandF (chamberlandMu 3) := by
  have hmu3 := mu3_bounds
  have hspec := chamberlandMu_spec 3 (by decide)
  have hcos : Real.cos (Real.pi * chamberlandMu 3) = 1 / (2 * chamberlandMu 3 + 1) := by
    have hfix := (chamberlandF_fixed_iff (by linarith [hmu3.1])).mp hspec.2
    exact eq_div_of_mul_eq (by linarith [hmu3.1]) (by linarith [hfix])
  have hcos_lt : Real.cos (Real.pi * chamberlandMu 3) < 1 / 5 := by
    rw [hcos, div_lt_iff₀ (by linarith [hmu3.1])]
    linarith [hmu3.1]
  have hcos_pos : 0 < Real.cos (Real.pi * chamberlandMu 3) := by
    rw [hcos]; exact div_pos one_pos (by linarith [hmu3.1])
  have hsin_pos : 0 < Real.sin (Real.pi * chamberlandMu 3) := by
    have heq : Real.sin (Real.pi * chamberlandMu 3) =
        Real.sin (Real.pi * (chamberlandMu 3 - 2)) := by
      rw [show Real.pi * chamberlandMu 3 =
          Real.pi * (chamberlandMu 3 - 2) + (1 : ℕ) * (2 * Real.pi) by ring,
        sin_add_nat_two_pi]
    rw [heq]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith [hmu3.1]))
      (by nlinarith [hmu3.2, Real.pi_pos])
  have hsin_gt : (4 / 5 : ℝ) < Real.sin (Real.pi * chamberlandMu 3) := by
    have hsq : Real.cos (Real.pi * chamberlandMu 3) ^ 2 < 1 / 25 := by nlinarith
    have hssq : (16 / 25 : ℝ) < Real.sin (Real.pi * chamberlandMu 3) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * chamberlandMu 3)]
    nlinarith
  rw [deriv_chamberlandF]
  unfold chamberlandF'
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hfac : (3 : ℝ) * (2 * (12 / 5 : ℝ) + 1) / 4 ≤ Real.pi * (2 * chamberlandMu 3 + 1) / 4 := by
    nlinarith [hmu3.1, hpi3]
  nlinarith [hfac, hsin_gt, hcos_lt]

/-- **Chamberland (1996) Theorem 3.2 (pp. 8–9):**
Unconditional invariance of `I₂ = [μ₁, μ₃]`, exact critical set `{c₁, c₂}`, existence of the
two distinct attracting `2`-cycles `A₁ = {1, 2}` (`|(f^2)'(1)| = 3/4 < 1`) and
`A₂ = {a₂, f(a₂)}` (`a₂ ∈ (7/6, 6/5)`, `f(a₂) ∈ (2, μ₃)`, `|(f^2)'(a₂)| < 1`), and
unconditional convergence of the critical orbits `ω(c₁) = A₂` and `ω(c₂) = A₁`. -/
theorem chamberland_theorem_3_2 :
    Set.MapsTo chamberlandF (Set.Icc (chamberlandMu 1) (chamberlandMu 3))
      (Set.Icc (chamberlandMu 1) (chamberlandMu 3)) ∧
    {x ∈ Set.Icc (chamberlandMu 1) (chamberlandMu 3) | deriv chamberlandF x = 0} =
      {chamberlandCrit 1, chamberlandCrit 2} ∧
    (chamberlandF 1 = 2 ∧ chamberlandF 2 = 1 ∧ |deriv (fun t => chamberlandF^[2] t) 1| = 3 / 4) ∧
    chamberlandCrit 2 ∈
      chamberlandTwoCycleBasin chamberlandF (chamberlandMu 1) (chamberlandMu 3) 1 ∧
    ∃ a₂ ∈ Set.Ioo (7 / 6 : ℝ) (6 / 5),
      chamberlandF a₂ ∈ Set.Ioo 2 (chamberlandMu 3) ∧
      chamberlandF^[2] a₂ = a₂ ∧ chamberlandF a₂ ≠ a₂ ∧
      |deriv (fun t => chamberlandF^[2] t) a₂| < 1 ∧
      chamberlandCrit 1 ∈
        chamberlandTwoCycleBasin chamberlandF (chamberlandMu 1) (chamberlandMu 3) a₂ := by
  refine ⟨chamberlandF_mapsTo_I2, I2_crit_set, ⟨?_, ?_, ?_⟩, crit2_in_A1_basin, ?_⟩
  · simpa [shortcutStep] using chamberlandF_nat 1
  · simpa [shortcutStep] using chamberlandF_nat 2
  · rw [(chamberlandF_iter_deriv 2 1).deriv, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Function.iterate_zero, Function.iterate_one, id_eq]
    rw [show chamberlandF 1 = 2 by simpa [shortcutStep] using chamberlandF_nat 1]
    have hf1 : chamberlandF' 1 = 3 / 2 := by
      unfold chamberlandF'; rw [mul_one, Real.cos_pi, Real.sin_pi]; norm_num
    have hf2 : chamberlandF' 2 = 1 / 2 := by
      unfold chamberlandF'
      rw [show Real.pi * 2 = (1 : ℕ) * (2 * Real.pi) by ring, cos_nat_two_pi, sin_nat_two_pi]; norm_num
    rw [hf1, hf2]; norm_num
  · obtain ⟨a₂, ha₂_ioo, hfa₂_ioo, ha₂_fix, ha₂_ne, hderiv⟩ := exists_second_attracting_two_cycle
    exact ⟨a₂, ha₂_ioo, hfa₂_ioo, ha₂_fix, ha₂_ne, hderiv, crit1_in_A2_basin ha₂_ioo ha₂_fix⟩

/-- **Chamberland (1996) Theorem 3.2 Lebesgue Measure-Zero Partition (Conditional on Singer + Blokh–Lyubich):**
Explicitly parameterized on the general bimodal theorem `SingerBlokhLyubichOnI2` (zero custom
axioms), discharging all analytic, Schwarzian, endpoint, critical-point, and critical-orbit
hypotheses directly for `chamberlandF` on `I₂ = [μ₁, μ₃]`. -/
theorem chamberland_theorem_3_2_measure_zero (hsbl : SingerBlokhLyubichOnI2) :
    ∃ a₂ ∈ Set.Ioo (7 / 6 : ℝ) (6 / 5),
      chamberlandF^[2] a₂ = a₂ ∧
      let Ω₁ := chamberlandTwoCycleBasin chamberlandF (chamberlandMu 1) (chamberlandMu 3) 1
      let Ω₂ := chamberlandTwoCycleBasin chamberlandF (chamberlandMu 1) (chamberlandMu 3) a₂
      let Γ := Set.Icc (chamberlandMu 1) (chamberlandMu 3) \ (Ω₁ ∪ Ω₂)
      Set.Icc (chamberlandMu 1) (chamberlandMu 3) = Ω₁ ∪ Ω₂ ∪ Γ ∧
      Disjoint Ω₁ Ω₂ ∧ Disjoint Ω₁ Γ ∧ Disjoint Ω₂ Γ ∧
      MeasureTheory.volume Γ = 0 ∧
      ∀ q ∈ Set.Icc (chamberlandMu 1) (chamberlandMu 3),
        (∃ m : ℕ, 1 ≤ m ∧ chamberlandF^[m] q = q ∧ |deriv (fun t => chamberlandF^[m] t) q| ≤ 1) →
        q = 1 ∨ q = 2 ∨ q = a₂ ∨ q = chamberlandF a₂ := by
  obtain ⟨hmaps, hcrit_set, ⟨hf1, hf2, hA1_deriv⟩, hc2_bas, a₂, ha₂_ioo, hfa₂_ioo, ha₂_fix, ha₂_ne,
    hA2_deriv, hc1_bas⟩ := chamberland_theorem_3_2
  have hmu1_pos : 0 < chamberlandMu 1 := by
    have := (chamberlandMu_half_mem 1 le_rfl).1 rfl; norm_num at this; exact this.1
  have hmu1_lt3 : chamberlandMu 1 < chamberlandMu 3 := chamberlandMu_strictMono (by decide : 1 < 3)
  have hmu1_lt_1 : chamberlandMu 1 < 1 := (chamberlandMu_spec 1 le_rfl).1.2
  have h2_lt_mu3 : 2 < chamberlandMu 3 := by linarith [mu3_bounds.1]
  have h1_I2 : (1 : ℝ) ∈ Set.Ioo (chamberlandMu 1) (chamberlandMu 3) := ⟨hmu1_lt_1, by linarith⟩
  have h2_I2 : (2 : ℝ) ∈ Set.Ioo (chamberlandMu 1) (chamberlandMu 3) := ⟨by linarith, h2_lt_mu3⟩
  have ha2_I2 : a₂ ∈ Set.Ioo (chamberlandMu 1) (chamberlandMu 3) :=
    ⟨hmu1_lt_1.trans (by linarith [ha₂_ioo.1]), (by linarith [ha₂_ioo.2] : a₂ < 2).trans h2_lt_mu3⟩
  have hfa2_I2 : chamberlandF a₂ ∈ Set.Ioo (chamberlandMu 1) (chamberlandMu 3) :=
    ⟨(hmu1_lt_1.trans (by norm_num : (1 : ℝ) < 2)).trans hfa₂_ioo.1, hfa₂_ioo.2⟩
  have hc1_I2 : chamberlandCrit 1 ∈ Set.Ioo (chamberlandMu 1) (chamberlandMu 3) :=
    ⟨(chamberlandCrit_spec 1 le_rfl).1,
     (chamberlandCrit_spec 1 le_rfl).2.1.trans (chamberlandMu_strictMono (by decide : 2 < 3))⟩
  have hc2_I2 : chamberlandCrit 2 ∈ Set.Ioo (chamberlandMu 1) (chamberlandMu 3) :=
    ⟨(chamberlandMu_strictMono (by decide : 1 < 2)).trans (chamberlandCrit_spec 2 (by decide)).1,
     (chamberlandCrit_spec 2 (by decide)).2.1⟩
  have hdiff1 : Differentiable ℝ chamberlandF := fun x => (hasDerivAt_chamberlandF x).differentiableAt
  have hdiff2 : Differentiable ℝ (deriv chamberlandF) := by
    rw [show deriv chamberlandF = chamberlandF' from funext deriv_chamberlandF]
    exact fun x => (hasDerivAt_chamberlandF' x).differentiableAt
  have hdiff3 : Differentiable ℝ (deriv (deriv chamberlandF)) := by
    rw [show deriv (deriv chamberlandF) = chamberlandF'' from funext deriv2_chamberlandF]
    exact fun x => (hasDerivAt_chamberlandF'' x).differentiableAt
  have hlem21 := chamberland_lemma_2_1
  have hthm31 := chamberland_theorem_3_1
  have hset_ne : ({1, chamberlandF 1} : Set ℝ) ≠ {a₂, chamberlandF a₂} := by
    intro h
    have hmem : (1 : ℝ) ∈ ({a₂, chamberlandF a₂} : Set ℝ) := h ▸ Set.mem_insert 1 _
    rcases hmem with h1a | h1fa
    · linarith [ha₂_ioo.1, h1a]
    · rw [Set.mem_singleton_iff] at h1fa
      linarith [hfa₂_ioo.1, h1fa]
  have hsbl_inst := hsbl chamberlandF (chamberlandMu 1) (chamberlandMu 3)
    (chamberlandCrit 1) (chamberlandCrit 2) 1 a₂
    hmu1_lt3 continuous_chamberlandF hdiff1 hdiff2 hdiff3 hmaps
    (fun x hx hne => hlem21.1 x (le_trans hmu1_pos.le hx.1) hne)
    (fun x hx h0 => hlem21.2.1 x (le_trans hmu1_pos.le hx.1) h0)
    ⟨(chamberlandMu_spec 1 le_rfl).2, hthm31.2.2.1, (chamberlandMu_spec 3 (by decide)).2,
      chamberlandF'_mu3_gt_one⟩
    ⟨hc1_I2, hc2_I2, chamberlandCrit_strictMono (by decide : 0 < 1), hcrit_set⟩
    ⟨h1_I2, by simpa [hf1] using h2_I2,
      by simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hf1, hf2],
      by linarith [hf1], by
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hA1_deriv ⊢
        linarith [hA1_deriv]⟩
    ⟨ha2_I2, hfa2_I2, ha₂_fix, ha₂_ne, hA2_deriv⟩
    hset_ne hc2_bas hc1_bas
  refine ⟨a₂, ha₂_ioo, ha₂_fix, ?_⟩
  dsimp only
  set Ω₁ := chamberlandTwoCycleBasin chamberlandF (chamberlandMu 1) (chamberlandMu 3) 1
  set Ω₂ := chamberlandTwoCycleBasin chamberlandF (chamberlandMu 1) (chamberlandMu 3) a₂
  set Γ := Set.Icc (chamberlandMu 1) (chamberlandMu 3) \ (Ω₁ ∪ Ω₂)
  have hsub1 : Ω₁ ⊆ Set.Icc (chamberlandMu 1) (chamberlandMu 3) := fun _ hx => hx.1
  have hsub2 : Ω₂ ⊆ Set.Icc (chamberlandMu 1) (chamberlandMu 3) := fun _ hx => hx.1
  have hpart : Set.Icc (chamberlandMu 1) (chamberlandMu 3) = Ω₁ ∪ Ω₂ ∪ Γ := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ Ω₁ ∪ Ω₂
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    · rintro ((hx | hx) | ⟨hx, _⟩)
      · exact hsub1 hx
      · exact hsub2 hx
      · exact hx
  have hdisj12 : Disjoint Ω₁ Ω₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx1.2 with ⟨h1e, _⟩ | ⟨h1e, _⟩ <;> rcases hx2.2 with ⟨h2e, _⟩ | ⟨h2e, _⟩
    · have := tendsto_nhds_unique h1e h2e; linarith [ha₂_ioo.1]
    · have := tendsto_nhds_unique h1e h2e; linarith [hfa₂_ioo.1]
    · have := tendsto_nhds_unique h1e h2e; rw [hf1] at this; linarith [ha₂_ioo.2]
    · have := tendsto_nhds_unique h1e h2e; rw [hf1] at this; linarith [hfa₂_ioo.1]
  have hdisj1G : Disjoint Ω₁ Γ := Set.disjoint_left.mpr fun _ hx1 hxG => hxG.2 (Or.inl hx1)
  have hdisj2G : Disjoint Ω₂ Γ := Set.disjoint_left.mpr fun _ hx2 hxG => hxG.2 (Or.inr hx2)
  refine ⟨hpart, hdisj12, hdisj1G, hdisj2G, hsbl_inst.1, fun q hq hex => ?_⟩
  rcases hsbl_inst.2 q hq hex with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by rwa [hf1] at h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- **Chamberland (1996) Theorem 3.3 (p. 9):**
Every cycle of `shortcutStep` on `ℤ⁺` (`m ≥ 1`, `k ≥ 1`, `iterShortcut k m = m`) is an
attracting periodic orbit of `chamberlandF` with `0 < (f^k)'(m) = 3^A / 2^k < 1`. -/
theorem chamberland_theorem_3_3 (m k : ℕ) (_hm : 1 ≤ m) (hk : 1 ≤ k)
    (hcyc : iterShortcut k m = m) :
    chamberlandF^[k] (m : ℝ) = (m : ℝ) ∧
    0 < deriv (fun t : ℝ => chamberlandF^[k] t) (m : ℝ) ∧
    deriv (fun t : ℝ => chamberlandF^[k] t) (m : ℝ) < 1 := by
  have hiter : ∀ j : ℕ, chamberlandF^[j] (m : ℝ) = (iterShortcut j m : ℝ) := by
    intro j
    induction j with
    | zero => simp [iterShortcut]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, chamberlandF_nat, iterShortcut_add j 1 m]; rfl
  have hcos_int : ∀ n : ℕ, Real.cos (Real.pi * (n : ℝ)) = if n % 2 = 0 then 1 else -1 := by
    intro n
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
      simp only [hpar, ↓reduceIte]
      rw [show Real.pi * ((2 * q : ℕ) : ℝ) = (q : ℝ) * (2 * Real.pi) by push_cast; ring, cos_nat_two_pi]
    · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
      have hmod : (2 * q + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]
      rw [show Real.pi * ((2 * q + 1 : ℕ) : ℝ) = Real.pi + (q : ℝ) * (2 * Real.pi) by push_cast; ring,
        cos_add_nat_two_pi, Real.cos_pi]
  have hf'_int : ∀ n : ℕ, chamberlandF' (n : ℝ) = if n % 2 = 0 then (1 / 2 : ℝ) else 3 / 2 := by
    intro n
    unfold chamberlandF'
    rw [show Real.pi * (n : ℝ) = (n : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi n, mul_zero, add_zero,
      mul_comm (n : ℝ) Real.pi, hcos_int n]
    split_ifs <;> norm_num
  refine ⟨by rw [hiter k, hcyc], ?_, ?_⟩
  · rw [(chamberlandF_iter_deriv k (m : ℝ)).deriv]
    refine Finset.prod_pos fun i _ => ?_
    rw [hiter i, hf'_int]
    split_ifs <;> norm_num
  · rw [(chamberlandF_iter_deriv k (m : ℝ)).deriv]
    have hprod_eq :
        ∏ i ∈ Finset.range k, chamberlandF' (chamberlandF^[i] (m : ℝ)) =
          (3 : ℝ) ^ oddShortcutCount k m / (2 : ℝ) ^ k := by
      have hterm : ∀ j : ℕ,
          ∏ i ∈ Finset.range j, chamberlandF' (chamberlandF^[i] (m : ℝ)) =
            (3 : ℝ) ^ oddShortcutCount j m / (2 : ℝ) ^ j := by
        intro j
        induction j with
        | zero => simp [oddShortcutCount]
        | succ j ih =>
          rw [Finset.prod_range_succ, ih, hiter j, hf'_int]
          have hS : oddShortcutCount (j + 1) m =
              oddShortcutCount j m + if iterShortcut j m % 2 = 1 then 1 else 0 := rfl
          rcases Nat.mod_two_eq_zero_or_one (iterShortcut j m) with hpar | hpar
          · have hS0 : oddShortcutCount (j + 1) m = oddShortcutCount j m := by
              rw [hS]; simp [hpar]
            have hf0 : (if iterShortcut j m % 2 = 0 then (1 / 2 : ℝ) else 3 / 2) = 1 / 2 := by
              simp [hpar]
            rw [hS0, hf0, pow_succ (2 : ℝ) j]; ring
          · have hS1 : oddShortcutCount (j + 1) m = oddShortcutCount j m + 1 := by
              rw [hS]; simp [hpar]
            have hf1 : (if iterShortcut j m % 2 = 0 then (1 / 2 : ℝ) else 3 / 2) = 3 / 2 := by
              simp [hpar]
            rw [hS1, hf1, pow_add, pow_one, pow_succ (2 : ℝ) j]; ring
      exact hterm k
    rw [hprod_eq, div_lt_one (by positivity)]
    have hdrift : ∀ j : ℕ,
        3 ^ oddShortcutCount j m * m + (if 1 ≤ oddShortcutCount j m then 1 else 0) ≤
          2 ^ j * iterShortcut j m := by
      intro j
      induction j with
      | zero => simp [iterShortcut, oddShortcutCount]
      | succ j ih =>
        have hS : oddShortcutCount (j + 1) m =
            oddShortcutCount j m + if iterShortcut j m % 2 = 1 then 1 else 0 := rfl
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
        have hstep : iterShortcut (j + 1) m = shortcutStep (iterShortcut j m) := by
          rw [iterShortcut_add j 1 m]; rfl
        rw [hpow, hstep]
        rcases Nat.mod_two_eq_zero_or_one (iterShortcut j m) with hpar | hpar
        · have hS0 : oddShortcutCount (j + 1) m = oddShortcutCount j m := by
            rw [hS]; simp [hpar]
          have hs : shortcutStep (iterShortcut j m) = iterShortcut j m / 2 := by
            unfold shortcutStep; simp [hpar]
          rw [hS0, hs]
          have h2y : 2 * (iterShortcut j m / 2) = iterShortcut j m := by omega
          rw [Nat.mul_comm 2 (2 ^ j), Nat.mul_assoc (2 ^ j) 2, h2y]
          exact ih
        · have hS1 : oddShortcutCount (j + 1) m = oddShortcutCount j m + 1 := by
            rw [hS]; simp [hpar]
          have hs : shortcutStep (iterShortcut j m) = (3 * iterShortcut j m + 1) / 2 := by
            unfold shortcutStep; simp [hpar]
          rw [hS1, hs]
          have h2y : 2 * ((3 * iterShortcut j m + 1) / 2) = 3 * iterShortcut j m + 1 := by omega
          rw [Nat.mul_comm 2 (2 ^ j), Nat.mul_assoc (2 ^ j) 2, h2y, Nat.pow_add, Nat.pow_one]
          have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          have hif1 : (if 1 ≤ oddShortcutCount j m + 1 then 1 else 0) = 1 :=
            ite_eq_left_iff.mpr (fun h => absurd (Nat.succ_le_succ (Nat.zero_le _)) h)
          rw [hif1]
          have hmul3 :
              3 * (3 ^ oddShortcutCount j m * m + if 1 ≤ oddShortcutCount j m then 1 else 0) ≤
                3 * (2 ^ j * iterShortcut j m) :=
            Nat.mul_le_mul_left 3 ih
          calc
            3 ^ oddShortcutCount j m * 3 * m + 1
                = 3 * (3 ^ oddShortcutCount j m * m) + 1 := by ring
            _ ≤ 3 * (3 ^ oddShortcutCount j m * m + if 1 ≤ oddShortcutCount j m then 1 else 0) + 1 := by omega
            _ ≤ 3 * (2 ^ j * iterShortcut j m) + 2 ^ j := by omega
            _ = 2 ^ j * (3 * iterShortcut j m + 1) := by ring
    have hdk := hdrift k
    rw [hcyc] at hdk
    rcases Nat.eq_zero_or_pos (oddShortcutCount k m) with h0 | hpos
    · rw [h0, pow_zero]
      exact one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hk)
    · have hif : (if 1 ≤ oddShortcutCount k m then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr (fun h => absurd (Nat.succ_le_of_lt hpos) h)
      rw [hif] at hdk
      exact_mod_cast Nat.lt_of_mul_lt_mul_right (by omega : 3 ^ oddShortcutCount k m * m < 2 ^ k * m)

/-! ## 5. Theorems 4.2, 4.3, 4.4, & 6.1: Chaos, Dense Expansion, Divergent Orbits & General Interpolations -/

/-- Predicate `IsAttractedToPeriodic g x`: `x` converges along all residue classes `m * p + j` to
a periodic orbit `{g^[j] z | j < p}` of `g`. -/
def IsAttractedToPeriodic (g : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ (p : ℕ) (z : ℝ), 1 ≤ p ∧ g^[p] z = z ∧
    ∀ j : ℕ, Tendsto (fun m : ℕ => g^[m * p + j] x) atTop (nhds (g^[j] z))

/-- Chamberland's residual set `R_f = {x ∈ [μ₃, ∞) | ∀ k, μ₃ ≤ f^k(x)}` (Paper §3, p. 9). -/
def chamberlandRf : Set ℝ :=
  {x : ℝ | chamberlandMu 3 ≤ x ∧ ∀ k : ℕ, chamberlandMu 3 ≤ chamberlandF^[k] x}

/-- Predicate that `z ∈ R_f` generates an attracting periodic orbit of period `p ≥ 1` in `I₃`. -/
def IsAttractingPeriodicInI3 (p : ℕ) (z : ℝ) : Prop :=
  1 ≤ p ∧ z ∈ chamberlandRf ∧ chamberlandF^[p] z = z ∧
    |deriv (fun t : ℝ => chamberlandF^[p] t) z| < 1

/-- Chamberland's stable set `S_f ⊆ R_f`: complete basins of attraction of all attracting
periodic orbits of `chamberlandF` in `I₃ = [μ₃, ∞)` (Paper §3, p. 9). -/
def chamberlandSf : Set ℝ :=
  {x ∈ chamberlandRf | ∃ (p : ℕ) (z : ℝ), IsAttractingPeriodicInI3 p z ∧
    ∀ j : ℕ, Tendsto (fun m : ℕ => chamberlandF^[m * p + j] x) atTop (nhds (chamberlandF^[j] z))}

/-- Chamberland's unstable set `U_f = R_f \ S_f` (Paper §3, p. 9). -/
def chamberlandUf : Set ℝ := chamberlandRf \ chamberlandSf

/-- Chamberland's bounded unstable set `U_f^0 = {x ∈ U_f | orbit is bounded}` (Paper §3, p. 11). -/
def chamberlandUf0 : Set ℝ :=
  {x ∈ chamberlandUf | BddAbove (Set.range fun k : ℕ => chamberlandF^[k] x)}

/-- Chamberland's unbounded/divergent set `U_f^∞ = {x ∈ R_f | limsup f^k(x) = ∞}`
(Paper §3, p. 11). -/
def chamberlandUfInf : Set ℝ :=
  {x ∈ chamberlandRf | ¬ BddAbove (Set.range fun k : ℕ => chamberlandF^[k] x)}

private lemma bddAbove_of_isAttractedToPeriodic {g : ℝ → ℝ} {x : ℝ}
    (hatt : IsAttractedToPeriodic g x) :
    BddAbove (Set.range fun k : ℕ => g^[k] x) := by
  rcases hatt with ⟨p, z, hp, _, hconv⟩
  have hbdd_j : ∀ j : ℕ, ∃ B : ℝ, ∀ m : ℕ, g^[m * p + j] x ≤ B := fun j => by
    obtain ⟨B, hB⟩ := (hconv j).bddAbove_range
    exact ⟨B, fun m => hB ⟨m, rfl⟩⟩
  choose B hB using hbdd_j
  refine ⟨(Finset.range p).sup' ⟨0, Finset.mem_range.mpr hp⟩ B, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hdiv : (k / p) * p + k % p = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k p
  have hmod : k % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt k hp)
  calc
    g^[k] x = g^[(k / p) * p + k % p] x := by rw [hdiv]
    _ ≤ B (k % p) := hB (k % p) (k / p)
    _ ≤ (Finset.range p).sup' ⟨0, Finset.mem_range.mpr hp⟩ B := Finset.le_sup' B hmod

lemma chamberlandUfInf_subset_Uf : chamberlandUfInf ⊆ chamberlandUf := by
  intro x ⟨hxR, hnot_bdd⟩
  refine ⟨hxR, fun hxS => hnot_bdd ?_⟩
  rcases hxS with ⟨_, p, z, ⟨hp, _, hfix, _⟩, hconv⟩
  exact bddAbove_of_isAttractedToPeriodic ⟨p, z, hp, hfix, hconv⟩

lemma chamberlandUf_eq_union : chamberlandUf = chamberlandUf0 ∪ chamberlandUfInf := by
  ext x
  constructor
  · intro hx
    by_cases hbdd : BddAbove (Set.range fun k : ℕ => chamberlandF^[k] x)
    · exact Or.inl ⟨hx, hbdd⟩
    · exact Or.inr ⟨hx.1, hbdd⟩
  · rintro (⟨hxU, _⟩ | hxInf)
    · exact hxU
    · exact chamberlandUfInf_subset_Uf hxInf

lemma chamberlandUf0_disjoint_UfInf : Disjoint chamberlandUf0 chamberlandUfInf :=
  Set.disjoint_left.mpr fun _ hx0 hxInf => hxInf.2 hx0.2

lemma chamberlandMu3_mem_Uf0 : chamberlandMu 3 ∈ chamberlandUf0 := by
  have hmu3_fix : chamberlandF (chamberlandMu 3) = chamberlandMu 3 :=
    (chamberlandMu_spec 3 (by decide)).2
  have hmu3_R : chamberlandMu 3 ∈ chamberlandRf :=
    ⟨le_rfl, fun k => by rw [Function.iterate_fixed hmu3_fix k]⟩
  have hmu3_notS : chamberlandMu 3 ∉ chamberlandSf := by
    rintro ⟨_, p, z, ⟨hp, _, hfix, hderiv⟩, hconv⟩
    have hconst : (fun m : ℕ => chamberlandF^[m * p + 0] (chamberlandMu 3)) =
        fun _ => chamberlandMu 3 := by
      ext m; exact Function.iterate_fixed hmu3_fix (m * p + 0)
    have htend := hconv 0
    rw [hconst, Function.iterate_zero, id_eq] at htend
    have hz_eq : z = chamberlandMu 3 := tendsto_nhds_unique htend tendsto_const_nhds
    rw [hz_eq] at hderiv
    have hderiv_p : deriv (fun t : ℝ => chamberlandF^[p] t) (chamberlandMu 3) =
        (deriv chamberlandF (chamberlandMu 3)) ^ p := by
      rw [(chamberlandF_iter_deriv p (chamberlandMu 3)).deriv, deriv_chamberlandF]
      have hconst_prod :
          ∏ i ∈ Finset.range p, chamberlandF' (chamberlandF^[i] (chamberlandMu 3)) =
            ∏ _i ∈ Finset.range p, chamberlandF' (chamberlandMu 3) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Function.iterate_fixed hmu3_fix i]
      rw [hconst_prod, Finset.prod_const, Finset.card_range]
    rw [hderiv_p, abs_pow] at hderiv
    have hgt1 : 1 < |deriv chamberlandF (chamberlandMu 3)| :=
      lt_of_lt_of_le chamberlandF'_mu3_gt_one (le_abs_self _)
    have hpow_gt1 : 1 < |deriv chamberlandF (chamberlandMu 3)| ^ p :=
      one_lt_pow₀ hgt1 (Nat.ne_of_gt hp)
    linarith
  exact ⟨⟨hmu3_R, hmu3_notS⟩,
    ⟨chamberlandMu 3, fun _ ⟨k, hk⟩ => by dsimp only at hk; rw [← hk, Function.iterate_fixed hmu3_fix k]⟩⟩

private lemma continuous_iter {g : ℝ → ℝ} (hg : Continuous g) (k : ℕ) :
    Continuous (fun x => g^[k] x) := by
  induction k with
  | zero => simp only [Function.iterate_zero]; exact continuous_id
  | succ k ih =>
    have heq : (fun x => g^[k + 1] x) = g ∘ (fun x => g^[k] x) := by
      ext x; rw [Function.iterate_succ_apply', Function.comp_apply]
    rw [heq]
    exact hg.comp ih

private lemma continuousOn_iter {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici (0 : ℝ)))
    (hmaps : Set.MapsTo g (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ))) (k : ℕ) :
    ContinuousOn (fun x => g^[k] x) (Set.Ici (0 : ℝ)) := by
  induction k with
  | zero => exact continuousOn_id
  | succ k ih =>
    have heq : (fun x => g^[k + 1] x) = g ∘ (fun x => g^[k] x) := by
      ext x; rw [Function.iterate_succ_apply', Function.comp_apply]
    rw [heq]
    exact hg.comp ih (fun x hx => hmaps.iterate k hx)

private lemma ivt_preimage_Icc {g : ℝ → ℝ} {a b c d : ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hab : a ≤ b) (_hcd : c ≤ d)
    (hcross : (g a ≤ c ∧ d ≤ g b) ∨ (g b ≤ c ∧ d ≤ g a)) :
    Set.Icc c d ⊆ g '' Set.Icc a b := by
  intro y hy
  rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_Icc hab hg ⟨h1.trans hy.1, hy.2.trans h2⟩
  · exact intermediate_value_Icc' hab hg ⟨hy.1.trans' h1, h2.trans' hy.2⟩

/-- Existence of a genuine period-`3` orbit `{z, f(z), f²(z)} ⊂ (μ₃, μ₅)` (Chamberland 1996, p. 12). -/
private lemma exists_three_cycle_in_mu3_mu5 :
    ∃ z ∈ Set.Ioo (chamberlandMu 3) (chamberlandMu 5),
      chamberlandF z ∈ Set.Ioo (chamberlandMu 3) (chamberlandMu 5) ∧
      chamberlandF^[2] z ∈ Set.Ioo (chamberlandMu 3) (chamberlandMu 5) ∧
      chamberlandF^[3] z = z ∧ chamberlandF z ≠ z ∧ chamberlandF^[2] z ≠ z := by
  have hmu3_lt_83 : chamberlandMu 3 < 8 / 3 := by linarith [mu3_bounds.2]
  have hmu5_gt_442 : (4.42 : ℝ) < chamberlandMu 5 := by
    have hasym := (abs_le.mp (chamberlandMu_asym 5 (by decide))).1
    have hpi3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hinv : 1 / (Real.pi * (5 : ℕ)) ≤ 1 / 15 :=
      one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith)
    push_cast at hasym
    linarith
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hf83_eq : chamberlandF (8 / 3 : ℝ) = 89 / 24 := by
    rw [chamberlandF_eq, show Real.pi * (8 / 3 : ℝ) = Real.pi / 3 + Real.pi / 3 + 2 * Real.pi by ring]
    have hcos : Real.cos (Real.pi / 3 + Real.pi / 3 + 2 * Real.pi) = -1 / 2 := by
      rw [Real.cos_add_two_pi, show Real.pi / 3 + Real.pi / 3 = 2 * (Real.pi / 3) by ring,
        Real.cos_two_mul, Real.cos_pi_div_three]
      norm_num
    rw [hcos]; norm_num
  have hf8924_bounds : (8 / 3 : ℝ) < chamberlandF (89 / 24 : ℝ) ∧ chamberlandF (89 / 24 : ℝ) < 3 := by
    set u : ℝ := Real.pi * (7 / 24 : ℝ)
    have hu_lo : 0.916 < u := by dsimp [u]; nlinarith
    have hu_hi : u < 0.917 := by dsimp [u]; nlinarith
    have hcos_eq : Real.cos (Real.pi * (89 / 24 : ℝ)) = Real.cos u := by
      rw [show Real.pi * (89 / 24 : ℝ) = -u + (2 : ℕ) * (2 * Real.pi) by dsimp [u]; ring,
        cos_add_nat_two_pi, Real.cos_neg]
    have hcos_hi : Real.cos u < 0.612 := by
      have hsin2 := Real.sin_gt_sub_cube (by linarith : 0 < u / 2)
      have hsq : (u / 2) ^ 2 < 0.211 := by nlinarith
      have hcub : (u / 2) ^ 3 < 0.097 := by nlinarith
      have hsin_lb : 0.441 < Real.sin (u / 2) := by linarith
      have hsin_sq : 0.441 ^ 2 < Real.sin (u / 2) ^ 2 := by nlinarith
      have hcos_id : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
        have := Real.cos_two_mul (u / 2)
        rw [show 2 * (u / 2) = u by ring] at this
        linarith [Real.sin_sq_add_cos_sq (u / 2)]
      linarith
    have hcos_lo : 0.579 < Real.cos u := by
      have := Real.one_sub_sq_div_two_le_cos (x := u); nlinarith
    rw [chamberlandF_eq, hcos_eq]
    constructor <;> nlinarith
  have hmono_23 : StrictMonoOn chamberlandF (Set.Icc (2 : ℝ) 3) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_chamberlandF.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [deriv_chamberlandF]
    have hpos := chamberlandF'_pos_on_even_Icc 1 (x := x)
      ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
    linarith
  have hf3_83 : (8 / 3 : ℝ) < chamberlandF^[3] (8 / 3 : ℝ) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hf83_eq]
    have hlt : chamberlandF (8 / 3 : ℝ) < chamberlandF (chamberlandF (89 / 24 : ℝ)) :=
      hmono_23 ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hf8924_bounds.1], hf8924_bounds.2.le⟩ hf8924_bounds.1
    linarith [hf83_eq]
  have hf114_bounds : 4.14 < chamberlandF (11 / 4 : ℝ) ∧ chamberlandF (11 / 4 : ℝ) < 4.16 := by
    have hsq2_lo : 1.414 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq2_hi : √2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have heq : chamberlandF (11 / 4 : ℝ) = 3 + 13 * √2 / 16 := by
      rw [chamberlandF_eq, show Real.pi * (11 / 4 : ℝ) = (Real.pi / 4 + Real.pi / 2) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_add_pi_div_two, Real.sin_pi_div_four]
      ring
    rw [heq]; constructor <;> linarith
  have hf2_114_lt : chamberlandF^[2] (11 / 4 : ℝ) < 12 / 5 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    set y := chamberlandF (11 / 4 : ℝ)
    set t : ℝ := Real.pi * (y - 4)
    have ht_lo : 0.439 < t := by dsimp [t]; nlinarith [hf114_bounds.1]
    have ht_hi : t < 0.503 := by dsimp [t]; nlinarith [hf114_bounds.2]
    have hcos_eq : Real.cos (Real.pi * y) = Real.cos t := by
      rw [show Real.pi * y = t + (2 : ℕ) * (2 * Real.pi) by dsimp [t]; ring,
        cos_add_nat_two_pi]
    have hcos_lb : 0.873 < Real.cos t := by
      have := Real.one_sub_sq_div_two_le_cos (x := t); nlinarith
    rw [chamberlandF_eq, hcos_eq]
    nlinarith [hf114_bounds.1, hf114_bounds.2]
  have hf3_114 : chamberlandF^[3] (11 / 4 : ℝ) < (11 / 4 : ℝ) := by
    have hge_mu1 : chamberlandMu 1 ≤ chamberlandF^[2] (11 / 4 : ℝ) := by
      have hmu1_lt : chamberlandMu 1 < 1 / 2 := by
        have := (chamberlandMu_half_mem 1 le_rfl).1 rfl; norm_num at this; exact this.2
      have hy_ge2 : 2 ≤ chamberlandF^[2] (11 / 4 : ℝ) := by
        have h1 := chamberlandF_ge_half (by linarith [hf114_bounds.1] : 0 ≤ chamberlandF (11 / 4 : ℝ))
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
        linarith [hf114_bounds.1]
      linarith
    have hle_mu3 : chamberlandF^[2] (11 / 4 : ℝ) ≤ chamberlandMu 3 :=
      le_trans hf2_114_lt.le mu3_bounds.1.le
    have hstep_I2 := chamberlandF_mapsTo_I2 ⟨hge_mu1, hle_mu3⟩
    rw [show chamberlandF^[3] (11 / 4 : ℝ) = chamberlandF (chamberlandF^[2] (11 / 4 : ℝ)) by
      rw [Function.iterate_succ_apply']]
    linarith [hstep_I2.2, mu3_bounds.2]
  obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc' (by norm_num : (8 / 3 : ℝ) ≤ 11 / 4)
    ((continuous_iter continuous_chamberlandF 3).sub continuous_id).continuousOn
    (⟨by linarith, by linarith⟩ :
      (0 : ℝ) ∈ Set.Icc (chamberlandF^[3] (11 / 4) - 11 / 4) (chamberlandF^[3] (8 / 3) - 8 / 3))
  have hz_fix3 : chamberlandF^[3] z = z := by
    simp only [Pi.sub_apply, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hz_eq ⊢
    linarith
  have hz_ioo_83_114 : z ∈ Set.Ioo (8 / 3 : ℝ) (11 / 4) :=
    ⟨lt_of_le_of_ne hz_icc.1 (fun h => by rw [← h] at hz_fix3; linarith),
     lt_of_le_of_ne hz_icc.2 (fun h => by rw [h] at hz_fix3; linarith)⟩
  have hz_mem : z ∈ Set.Ioo (chamberlandMu 3) (chamberlandMu 5) :=
    ⟨lt_trans hmu3_lt_83 hz_ioo_83_114.1, lt_trans hz_ioo_83_114.2 (by linarith [hmu5_gt_442])⟩
  have hfz_gt_8924 : (89 / 24 : ℝ) < chamberlandF z := by
    rw [← hf83_eq]
    exact hmono_23 ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hz_ioo_83_114.1], by linarith [hz_ioo_83_114.2]⟩ hz_ioo_83_114.1
  have hfz_lt_416 : chamberlandF z < 4.16 := by
    have hlt := hmono_23 ⟨by linarith [hz_ioo_83_114.1], by linarith [hz_ioo_83_114.2]⟩
      ⟨by norm_num, by norm_num⟩ hz_ioo_83_114.2
    linarith [hf114_bounds.2]
  have hfz_mem : chamberlandF z ∈ Set.Ioo (chamberlandMu 3) (chamberlandMu 5) :=
    ⟨lt_trans mu3_bounds.2 (by linarith [hfz_gt_8924]), lt_trans hfz_lt_416 (by linarith [hmu5_gt_442])⟩
  have hf2z_gt_mu3 : chamberlandMu 3 < chamberlandF^[2] z := by
    by_contra hle
    push Not at hle
    have h0 : 0 ≤ chamberlandF^[2] z := by
      have h1 := chamberlandF_ge_half (by linarith [mu3_bounds.1, hfz_mem.1] : 0 ≤ chamberlandF z)
      rw [show chamberlandF^[2] z = chamberlandF (chamberlandF z) by rfl]
      linarith [mu3_bounds.1, hfz_mem.1]
    have hle_mu3_next : chamberlandF (chamberlandF^[2] z) ≤ chamberlandMu 3 := by
      by_cases hmu1 : chamberlandF^[2] z ≤ chamberlandMu 1
      · exact (chamberland_theorem_3_1.1 ⟨h0, hmu1⟩).2.trans (chamberlandMu_strictMono (by decide : 1 < 3)).le
      · exact (chamberlandF_mapsTo_I2 ⟨(not_le.mp hmu1).le, hle⟩).2
    have hz_eq3 : chamberlandF (chamberlandF^[2] z) = z := by
      rw [← Function.iterate_succ_apply' chamberlandF 2 z, hz_fix3]
    linarith [hz_mem.1]
  have hf2z_lt_mu5 : chamberlandF^[2] z < chamberlandMu 5 := by
    have hcos_nn : 0 ≤ Real.cos (Real.pi * chamberlandF z) := by
      have heq : Real.cos (Real.pi * chamberlandF z) =
          Real.cos (Real.pi * (chamberlandF z - 4)) := by
        rw [show Real.pi * chamberlandF z =
            Real.pi * (chamberlandF z - 4) + (2 : ℕ) * (2 * Real.pi) by ring,
          cos_add_nat_two_pi]
      rw [heq]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [hfz_gt_8924, Real.pi_pos], by nlinarith [hfz_lt_416, Real.pi_pos]⟩
    have hle_add : chamberlandF (chamberlandF z) ≤ chamberlandF z + 1 / 4 := by
      rw [chamberlandF_eq]
      have h2p : 0 ≤ (2 * chamberlandF z + 1) / 4 := by linarith [hfz_gt_8924]
      nlinarith [mul_nonneg h2p hcos_nn]
    rw [show chamberlandF^[2] z = chamberlandF (chamberlandF z) by rfl]
    linarith [hle_add, hfz_lt_416, hmu5_gt_442]
  have hfz_ne : chamberlandF z ≠ z := by linarith [hz_ioo_83_114.2, hfz_gt_8924]
  have hf2z_ne : chamberlandF^[2] z ≠ z := by
    intro h
    have : chamberlandF z = z := by
      calc
        chamberlandF z = chamberlandF (chamberlandF^[2] z) := by rw [h]
        _ = chamberlandF^[3] z := by rw [← Function.iterate_succ_apply' chamberlandF 2 z]
        _ = z := hz_fix3
    exact hfz_ne this
  exact ⟨z, hz_mem, hfz_mem, ⟨hf2z_gt_mu3, hf2z_lt_mu5⟩, hz_fix3, hfz_ne, hf2z_ne⟩

/-- **Chamberland (1996) Theorem 4.2 (p. 12):**
`chamberlandF` admits a genuine period-`3` orbit `{z, f(z), f²(z)} ⊂ (μ₃, μ₅)` and `U_f^0` is
uncountable. -/
theorem chamberland_theorem_4_2 :
    (∃ z ∈ Set.Ioo (chamberlandMu 3) (chamberlandMu 5),
      chamberlandF z ∈ Set.Ioo (chamberlandMu 3) (chamberlandMu 5) ∧
      chamberlandF^[2] z ∈ Set.Ioo (chamberlandMu 3) (chamberlandMu 5) ∧
      chamberlandF^[3] z = z ∧ chamberlandF z ≠ z ∧ chamberlandF^[2] z ≠ z) ∧
    ¬ chamberlandUf0.Countable := by
  have hmu3_lt3 : chamberlandMu 3 < 3 := (chamberlandMu_spec 3 (by decide)).1.2
  refine ⟨exists_three_cycle_in_mu3_mu5, ?_⟩
  have hf3 : chamberlandF 3 = 5 := by simpa [shortcutStep] using chamberlandF_nat 3
  have hf4 : chamberlandF 4 = 2 := by simpa [shortcutStep] using chamberlandF_nat 4
  have hf5 : chamberlandF 5 = 8 := by simpa [shortcutStep] using chamberlandF_nat 5
  obtain ⟨z₀, hz0_icc, hz0_eq⟩ := intermediate_value_Icc' (by norm_num : (3 : ℝ) ≤ 4)
    continuous_chamberlandF.continuousOn (⟨by linarith, by linarith⟩ :
      (3 : ℝ) ∈ Set.Icc (chamberlandF 4) (chamberlandF 3))
  have hz0_lt4 : z₀ < 4 := lt_of_le_of_ne hz0_icc.2 (fun h => by rw [h] at hz0_eq; linarith)
  obtain ⟨w₀, hw0_icc, hw0_eq⟩ := intermediate_value_Icc (by norm_num : (4 : ℝ) ≤ 5)
    continuous_chamberlandF.continuousOn (⟨by linarith, by linarith⟩ :
      (3 : ℝ) ∈ Set.Icc (chamberlandF 4) (chamberlandF 5))
  have h4_lt_w0 : 4 < w₀ := lt_of_le_of_ne hw0_icc.1 (fun h => by rw [← h] at hw0_eq; linarith)
  let K : Bool → Set ℝ := fun b => if b then Set.Icc w₀ 5 else Set.Icc 3 z₀
  have hK_sub : ∀ b, K b ⊆ Set.Icc 3 5 := fun b => by
    cases b <;> [exact Set.Icc_subset_Icc le_rfl (by linarith [hz0_lt4]);
      exact Set.Icc_subset_Icc (by linarith [h4_lt_w0]) le_rfl]
  have hK_cov : ∀ b, Set.Icc 3 5 ⊆ chamberlandF '' K b := fun b => by
    cases b
    · exact ivt_preimage_Icc continuous_chamberlandF.continuousOn hz0_icc.1 (by norm_num) (Or.inr ⟨by linarith, by linarith⟩)
    · exact ivt_preimage_Icc continuous_chamberlandF.continuousOn hw0_icc.2 (by norm_num) (Or.inl ⟨by linarith, by linarith⟩)
  have hK_compact : ∀ b, IsCompact (K b) := fun b => by cases b <;> exact isCompact_Icc
  have hK_closed : ∀ b, IsClosed (K b) := fun b => by cases b <;> exact isClosed_Icc
  have horb_seq : ∀ s : ℕ → Bool, ∃ x ∈ Set.Icc (3 : ℝ) 5, ∀ n : ℕ, chamberlandF^[n] x ∈ K (s n) := by
    intro s
    let J : ℕ → Set ℝ := fun m => ⋂ j ≤ m, (fun t => chamberlandF^[j] t) ⁻¹' K (s j)
    have hJ_anti : ∀ m, J (m + 1) ⊆ J m := fun m x hx => by
      simp only [J, Set.mem_iInter] at hx ⊢; exact fun j hj => hx j (Nat.le_succ_of_le hj)
    have hJ_closed : ∀ m, IsClosed (J m) := fun m =>
      isClosed_iInter fun j => isClosed_iInter fun _ =>
        (hK_closed (s j)).preimage (continuous_iter continuous_chamberlandF j)
    have hJ_compact0 : IsCompact (J 0) := by
      have : J 0 = K (s 0) := by ext x; simp [J]
      rw [this]; exact hK_compact (s 0)
    have hJ_ne : ∀ m : ℕ, (J m).Nonempty := by
      have aux : ∀ k : ℕ, ∀ t : ℕ → Bool,
          (⋂ j ≤ k, (fun x => chamberlandF^[j] x) ⁻¹' K (t j)).Nonempty := by
        intro k
        induction k with
        | zero =>
          intro t
          have : (⋂ j ≤ 0, (fun x => chamberlandF^[j] x) ⁻¹' K (t j)) = K (t 0) := by ext x; simp
          rw [this]
          cases t 0
          · exact ⟨3, ⟨le_rfl, hz0_icc.1⟩⟩
          · exact ⟨5, ⟨hw0_icc.2, le_rfl⟩⟩
        | succ k ih =>
          intro t
          obtain ⟨y, hy⟩ := ih (fun j => t (j + 1))
          have hy0 : y ∈ K (t 1) := by simpa using Set.mem_iInter₂.mp hy 0 (Nat.zero_le k)
          obtain ⟨x, hxK, hfx⟩ := hK_cov (t 0) (hK_sub (t 1) hy0)
          refine ⟨x, Set.mem_iInter₂.mpr fun j hj => ?_⟩
          cases j with
          | zero => simpa using hxK
          | succ j =>
            rw [Set.mem_preimage, Function.iterate_succ_apply, hfx]
            exact Set.mem_iInter₂.mp hy j (Nat.le_of_succ_le_succ hj)
      intro m; exact aux m s
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed J
      hJ_anti hJ_ne hJ_compact0 hJ_closed
    have hx_mem : ∀ n : ℕ, chamberlandF^[n] x ∈ K (s n) := fun n =>
      Set.mem_iInter₂.mp (Set.mem_iInter.mp hx n) n le_rfl
    exact ⟨x, hK_sub (s 0) (by simpa using hx_mem 0), hx_mem⟩
  let code : (ℕ → Bool) → (ℕ → Bool) := fun A n =>
    open Classical in decide (∃ k : ℕ, n = 3 ^ (k + 1) ∨ (n = 3 ^ (k + 1) + 1 ∧ A k = true))
  have hcode_mem : ∀ A : ℕ → Bool, ∃ x ∈ chamberlandUf0, ∀ n : ℕ, chamberlandF^[n] x ∈ K (code A n) := by
    intro A
    obtain ⟨x, _, hx_orb⟩ := horb_seq (code A)
    have hx_sub : ∀ k : ℕ, chamberlandF^[k] x ∈ Set.Icc 3 5 := fun k => hK_sub (code A k) (hx_orb k)
    have hx_ge_mu3 : ∀ k : ℕ, chamberlandMu 3 ≤ chamberlandF^[k] x :=
      fun k => le_trans hmu3_lt3.le (hx_sub k).1
    have hx_bdd : BddAbove (Set.range fun k : ℕ => chamberlandF^[k] x) :=
      ⟨5, fun _ ⟨k, hk⟩ => hk ▸ (hx_sub k).2⟩
    have hx_not_att : ¬ IsAttractedToPeriodic chamberlandF x := by
      rintro ⟨p, z, hp, _, hconv⟩
      have hj_in_K0 : ∀ j : ℕ, chamberlandF^[j] z ∈ Set.Icc 3 z₀ := by
        intro j
        have hfreq : ∀ N : ℕ, ∃ m ≥ N, chamberlandF^[m * p + j] x ∈ Set.Icc 3 z₀ := by
          intro N
          let M := N * p + j + p + 4
          have hM_big : N * p + j + p + 5 < 3 ^ (M + 1) := by
            have := Nat.lt_pow_self (by decide : 1 < 3) (n := M + 1)
            dsimp [M]; omega
          have h3M_big : 3 ^ (M + 1) + 2 + p < 3 ^ (M + 2) := by
            have hp_lt : p ≤ 3 ^ (M + 1) := le_trans (by omega) hM_big.le
            have h2pow : 3 ^ (M + 2) = 3 * 3 ^ (M + 1) := by rw [pow_succ']
            omega
          let m := (3 ^ (M + 1) + 2 - j) / p + 1
          have hdiv := Nat.div_add_mod (3 ^ (M + 1) + 2 - j) p
          have hmod := Nat.mod_lt (3 ^ (M + 1) + 2 - j) hp
          have hmp_lo : 3 ^ (M + 1) + 2 ≤ m * p + j := by
            have hq : m * p = p * ((3 ^ (M + 1) + 2 - j) / p) + p := by dsimp [m]; ring
            omega
          have hmp_hi : m * p + j < 3 ^ (M + 2) := by
            have hq : m * p = p * ((3 ^ (M + 1) + 2 - j) / p) + p := by dsimp [m]; ring
            omega
          have hm_ge : N ≤ m := by
            by_contra hlt
            have h2 : m * p + j < N * p + j := by nlinarith [not_le.mp hlt]
            omega
          have hgap : code A (m * p + j) = false := by
            simp only [code, decide_eq_false_iff_not]
            rintro ⟨k, hk | ⟨hk, _⟩⟩
            · rcases Nat.lt_trichotomy k M with hlt | rfl | hgt
              · have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : k + 1 ≤ M + 1); omega
              · omega
              · have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : M + 2 ≤ k + 1); omega
            · rcases Nat.lt_trichotomy k M with hlt | rfl | hgt
              · have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : k + 1 ≤ M + 1); omega
              · omega
              · have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : M + 2 ≤ k + 1); omega
          refine ⟨m, hm_ge, ?_⟩
          have hk := hx_orb (m * p + j)
          rw [hgap] at hk
          exact hk
        exact isClosed_Icc.mem_of_frequently_of_tendsto (Filter.frequently_atTop.mpr hfreq) (hconv j)
      have hex_j : ∃ j < p, ∀ K₀ : ℕ, ∃ k ≥ K₀, 3 ^ (k + 1) % p = j := by
        by_contra hno
        push Not at hno
        have hno' : ∀ j : ℕ, ∃ K₀ : ℕ, ∀ k ≥ K₀, j < p → 3 ^ (k + 1) % p ≠ j := fun j =>
          if hj : j < p then ⟨(hno j hj).choose, fun k hk _ => (hno j hj).choose_spec k hk⟩
          else ⟨0, fun _ _ h => absurd h hj⟩
        choose f hf using hno'
        let M := (Finset.range p).sup f + 1
        have hlt : 3 ^ (M + 1) % p < p := Nat.mod_lt _ hp
        exact hf (3 ^ (M + 1) % p) M
          (Nat.le_succ_of_le (Finset.le_sup (Finset.mem_range.mpr hlt))) hlt rfl
      obtain ⟨j, _, hj_freq⟩ := hex_j
      obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp (hconv j)) ((w₀ - z₀) / 2)
        (by linarith [hz0_lt4, h4_lt_w0])
      obtain ⟨k, hk_big, hk_mod⟩ := hj_freq (M₀ * p + p + 1)
      have hdiv_eq : (3 ^ (k + 1) / p) * p + j = 3 ^ (k + 1) := by
        rw [← hk_mod, Nat.mul_comm, Nat.div_add_mod]
      have hq_ge : M₀ ≤ 3 ^ (k + 1) / p := by
        have hk_pow : k + 1 ≤ 3 ^ (k + 1) :=
          (Nat.lt_pow_self (by decide : 1 < 3) (n := k + 1)).le
        have h3k_ge : M₀ * p + p ≤ 3 ^ (k + 1) := by omega
        have hdm := Nat.div_add_mod (3 ^ (k + 1)) p
        have hml := Nat.mod_lt (3 ^ (k + 1)) hp
        have hcomm : p * (3 ^ (k + 1) / p) = (3 ^ (k + 1) / p) * p := Nat.mul_comm _ _
        have hmul : M₀ * p ≤ (3 ^ (k + 1) / p) * p := by omega
        exact Nat.le_of_mul_le_mul_right hmul hp
      have hdist_lt := hM₀ (3 ^ (k + 1) / p) hq_ge
      rw [hdiv_eq] at hdist_lt
      have hc : code A (3 ^ (k + 1)) = true := by
        simp only [code, decide_eq_true_eq]; exact ⟨k, Or.inl rfl⟩
      have hxK : chamberlandF^[3 ^ (k + 1)] x ∈ Set.Icc w₀ 5 := by
        have := hx_orb (3 ^ (k + 1)); rwa [hc] at this
      have hzK := hj_in_K0 j
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hxK.1, hzK.2, hz0_lt4, h4_lt_w0])] at hdist_lt
      linarith [hxK.1, hzK.2]
    have hx_not_Sf : x ∉ chamberlandSf := by
      rintro ⟨_, p, z, ⟨hp, _, hfix, _⟩, hconv⟩
      exact hx_not_att ⟨p, z, hp, hfix, hconv⟩
    exact ⟨x, ⟨⟨⟨hx_ge_mu3 0, hx_ge_mu3⟩, hx_not_Sf⟩, hx_bdd⟩, hx_orb⟩
  choose embed hembed_mem hembed_orb using hcode_mem
  intro hcount
  have hinj : Function.Injective embed := by
    intro A B hab
    funext k
    by_contra hne
    have hidxA := hembed_orb A (3 ^ (k + 1) + 1)
    have hidxB := hembed_orb B (3 ^ (k + 1) + 1)
    have hpow_ne : ∀ r : ℕ, 3 ^ (k + 1) + 1 ≠ 3 ^ (r + 1) := fun r heq => by
      have hm1 : (3 ^ (k + 1) + 1) % 3 = 1 := by rw [Nat.pow_succ]; omega
      have hm0 : (3 ^ (r + 1)) % 3 = 0 := by rw [Nat.pow_succ]; omega
      omega
    have hpow_inj : ∀ r : ℕ, 3 ^ (k + 1) + 1 = 3 ^ (r + 1) + 1 → r = k := fun r heq => by
      have := Nat.pow_right_injective (by decide : 1 < 3) (by omega : 3 ^ (k + 1) = 3 ^ (r + 1))
      omega
    have hcodeA : code A (3 ^ (k + 1) + 1) = A k := by
      cases hA : A k <;> simp only [code]
      · simp only [decide_eq_false_iff_not]; rintro ⟨r, hr | ⟨hr, hrtrue⟩⟩
        · exact hpow_ne r hr
        · rw [hpow_inj r hr, hA] at hrtrue; cases hrtrue
      · simp only [decide_eq_true_eq]; exact ⟨k, Or.inr ⟨rfl, hA⟩⟩
    have hcodeB : code B (3 ^ (k + 1) + 1) = B k := by
      cases hB : B k <;> simp only [code]
      · simp only [decide_eq_false_iff_not]; rintro ⟨r, hr | ⟨hr, hrtrue⟩⟩
        · exact hpow_ne r hr
        · rw [hpow_inj r hr, hB] at hrtrue; cases hrtrue
      · simp only [decide_eq_true_eq]; exact ⟨k, Or.inr ⟨rfl, hB⟩⟩
    rw [hcodeA] at hidxA
    rw [hcodeB, ← hab] at hidxB
    cases hA : A k <;> cases hB : B k
    · exact hne (hA.trans hB.symm)
    · rw [hA] at hidxA; rw [hB] at hidxB; dsimp [K] at hidxA hidxB
      linarith [hidxA.2, hidxB.1, hz0_lt4, h4_lt_w0]
    · rw [hA] at hidxA; rw [hB] at hidxB; dsimp [K] at hidxA hidxB
      linarith [hidxA.1, hidxB.2, hz0_lt4, h4_lt_w0]
    · exact hne (hA.trans hB.symm)
  have hcount_sub : Countable chamberlandUf0 := Set.countable_coe_iff.mpr hcount
  have hcount_arrow : Countable (ℕ → Bool) :=
    Function.Injective.countable (f := fun A => (⟨embed A, hembed_mem A⟩ : chamberlandUf0))
      (fun A B h => hinj (congrArg Subtype.val h))
  let equiv : Set ℕ ≃ (ℕ → Bool) :=
    { toFun := fun S n => open Classical in decide (n ∈ S)
      invFun := fun f => {n | f n = true}
      left_inv := fun S => by ext n; simp
      right_inv := fun f => by funext n; cases hfn : f n <;> simp [hfn] }
  obtain ⟨f_nat, hf_inj⟩ := @Countable.exists_injective_nat (ℕ → Bool) hcount_arrow
  exact Function.cantor_injective (fun S => f_nat (equiv S)) (hf_inj.comp equiv.injective)

/-- **Chamberland (1996) Theorem 4.3 (p. 13):**
For every `ε > 0`, the positive forward orbits `Orb(x) = {f^k(x) | k ≥ 1}` of points in
`(μ₃, μ₃ + ε)` cover all of `(1, ∞)`. -/
theorem chamberland_theorem_4_3 (ε : ℝ) (hε : 0 < ε) :
    Set.Ioi (1 : ℝ) ⊆
      ⋃ x ∈ Set.Ioo (chamberlandMu 3) (chamberlandMu 3 + ε),
        {y : ℝ | ∃ k : ℕ, 1 ≤ k ∧ chamberlandF^[k] x = y} := by
  have hmu3_lt3 : chamberlandMu 3 < 3 := (chamberlandMu_spec 3 (by decide)).1.2
  have hmu3_fix : chamberlandF (chamberlandMu 3) = chamberlandMu 3 :=
    (chamberlandMu_spec 3 (by decide)).2
  have hf3 : chamberlandF 3 = 5 := by simpa [shortcutStep] using chamberlandF_nat 3
  have hf4 : chamberlandF 4 = 2 := by simpa [shortcutStep] using chamberlandF_nat 4
  have hf2 : chamberlandF 2 = 1 := by simpa [shortcutStep] using chamberlandF_nat 2
  have hgt_id : ∀ z ∈ Set.Ioc (chamberlandMu 3) 3, z < chamberlandF z := by
    intro z hz
    have hne : chamberlandF z ≠ z := by
      intro hf
      obtain ⟨m, rfl⟩ := chamberlandMu_exhaustive (by linarith [mu3_bounds.1, hz.1]) hf
      rcases le_or_gt m 3 with hle | hgt
      · linarith [chamberlandMu_strictMono.monotone hle, hz.1]
      · have := (chamberlandMu_spec m (by omega)).1.1
        have : (4 : ℝ) ≤ m := by exact_mod_cast hgt
        linarith [hz.2]
    by_contra hle
    push Not at hle
    have hlt : chamberlandF z < z := lt_of_le_of_ne hle hne
    obtain ⟨w, hw_icc, hw_fix⟩ := intermediate_value_Icc hz.2
      ((continuous_chamberlandF.sub continuous_id).continuousOn)
      (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (chamberlandF z - z) (chamberlandF 3 - 3))
    have hw_fix' : chamberlandF w = w := by dsimp at hw_fix; linarith
    obtain ⟨m, rfl⟩ := chamberlandMu_exhaustive (by linarith [mu3_bounds.1, hz.1, hw_icc.1]) hw_fix'
    rcases le_or_gt m 3 with hle' | hgt'
    · linarith [chamberlandMu_strictMono.monotone hle', hz.1, hw_icc.1]
    · have := (chamberlandMu_spec m (by omega)).1.1
      have : (4 : ℝ) ≤ m := by exact_mod_cast hgt'
      linarith [hw_icc.2]
  set δ : ℝ := min (ε / 2) ((3 - chamberlandMu 3) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  set x₀ : ℝ := chamberlandMu 3 + δ
  have hx0_gt : chamberlandMu 3 < x₀ := by dsimp [x₀]; linarith
  have hx0_lt_eps : x₀ < chamberlandMu 3 + ε := by
    dsimp [x₀, δ]; linarith [min_le_left (ε / 2) ((3 - chamberlandMu 3) / 2)]
  have hex_k1 : ∃ k₁ : ℕ, 3 ≤ chamberlandF^[k₁] x₀ := by
    by_contra hno
    push Not at hno
    have hstrict : StrictMono (fun k : ℕ => chamberlandF^[k] x₀) := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      rw [Function.iterate_succ_apply']
      have hk_ge : chamberlandMu 3 < chamberlandF^[k] x₀ := by
        induction k with
        | zero => exact hx0_gt
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact lt_trans ih (hgt_id _ ⟨ih, (hno k).le⟩)
      exact hgt_id _ ⟨hk_ge, (hno k).le⟩
    have hbdd : BddAbove (Set.range fun k : ℕ => chamberlandF^[k] x₀) :=
      ⟨3, fun _ ⟨k, hk⟩ => hk ▸ (hno k).le⟩
    have htend := tendsto_atTop_ciSup hstrict.monotone hbdd
    set L := ⨆ k : ℕ, chamberlandF^[k] x₀
    have htend_s : Tendsto (fun k : ℕ => chamberlandF (chamberlandF^[k] x₀)) atTop (nhds L) := by
      have heq : (fun k : ℕ => chamberlandF (chamberlandF^[k] x₀)) =
          (fun k : ℕ => chamberlandF^[k + 1] x₀) := by
        ext k; rw [Function.iterate_succ_apply']
      rw [heq]
      exact htend.comp (tendsto_add_atTop_nat 1)
    have htend_c : Tendsto (fun k : ℕ => chamberlandF (chamberlandF^[k] x₀)) atTop (nhds (chamberlandF L)) :=
      continuous_chamberlandF.continuousAt.tendsto.comp htend
    have hL_fix : chamberlandF L = L :=
      tendsto_nhds_unique htend_c htend_s
    exact (hgt_id L ⟨lt_of_lt_of_le hx0_gt (le_ciSup hbdd 0), ciSup_le fun k => (hno k).le⟩).ne hL_fix.symm
  obtain ⟨k₁, hk1⟩ := hex_k1
  have hcov_base : Set.Ioc (chamberlandMu 3) 3 ⊆
      (fun x => chamberlandF^[k₁] x) '' Set.Ioc (chamberlandMu 3) x₀ := by
    intro y hy
    have hfk_mu : chamberlandF^[k₁] (chamberlandMu 3) = chamberlandMu 3 :=
      Function.iterate_fixed hmu3_fix k₁
    obtain ⟨x, hx_icc, hx_eq⟩ := intermediate_value_Icc hx0_gt.le
      (continuous_iter continuous_chamberlandF k₁).continuousOn
      (⟨by linarith [hy.1], by linarith [hy.2]⟩ :
        y ∈ Set.Icc (chamberlandF^[k₁] (chamberlandMu 3)) (chamberlandF^[k₁] x₀))
    refine ⟨x, ⟨lt_of_le_of_ne hx_icc.1 (fun h => ?_), hx_icc.2⟩, hx_eq⟩
    dsimp only at hx_eq
    rw [← h, hfk_mu] at hx_eq
    exact hy.1.ne hx_eq
  have hstep_35 : Set.Icc (3 : ℝ) 5 ⊆ chamberlandF '' Set.Ioc (chamberlandMu 3) 3 := by
    intro y hy
    obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc hmu3_lt3.le continuous_chamberlandF.continuousOn
      (⟨by linarith [hmu3_fix, hmu3_lt3, hy.1], by linarith [hf3, hy.2]⟩ :
        y ∈ Set.Icc (chamberlandF (chamberlandMu 3)) (chamberlandF 3))
    exact ⟨z, ⟨lt_of_le_of_ne hz_icc.1 (fun h => by rw [← h, hmu3_fix] at hz_eq; linarith [hy.1]),
      hz_icc.2⟩, hz_eq⟩
  have hstep_15 : Set.Ioo (1 : ℝ) 5 ⊆ (fun x => chamberlandF^[2] x) '' Set.Icc (3 : ℝ) 5 := by
    intro y hy
    by_cases hy2 : y ≤ 2
    · obtain ⟨u, hu_icc, hu_eq⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3)
        continuous_chamberlandF.continuousOn (⟨by linarith [hy.1], by linarith [hy2]⟩ :
          y ∈ Set.Icc (chamberlandF 2) (chamberlandF 3))
      obtain ⟨v, hv_icc, hv_eq⟩ := intermediate_value_Icc' (by norm_num : (3 : ℝ) ≤ 4)
        continuous_chamberlandF.continuousOn (⟨by linarith [hu_icc.1], by linarith [hu_icc.2]⟩ :
          u ∈ Set.Icc (chamberlandF 4) (chamberlandF 3))
      exact ⟨v, ⟨hv_icc.1, hv_icc.2.trans (by norm_num)⟩, by
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
        rw [hv_eq, hu_eq]⟩
    · obtain ⟨u, hu_icc, hu_eq⟩ := intermediate_value_Icc' (by norm_num : (3 : ℝ) ≤ 4)
        continuous_chamberlandF.continuousOn (⟨by linarith [not_le.mp hy2], by linarith [hy.2]⟩ :
          y ∈ Set.Icc (chamberlandF 4) (chamberlandF 3))
      obtain ⟨v, hv_icc, hv_eq⟩ := intermediate_value_Icc' (by norm_num : (3 : ℝ) ≤ 4)
        continuous_chamberlandF.continuousOn (⟨by linarith [hu_icc.1], by linarith [hu_icc.2]⟩ :
          u ∈ Set.Icc (chamberlandF 4) (chamberlandF 3))
      exact ⟨v, ⟨hv_icc.1, hv_icc.2.trans (by norm_num)⟩, by
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
        rw [hv_eq, hu_eq]⟩
  have hstep_grow : ∀ j : ℕ,
      Set.Icc (3 : ℝ) ((2 * (j + 1) + 5 : ℕ) : ℝ) ⊆
        chamberlandF '' Set.Icc (3 : ℝ) ((2 * j + 5 : ℕ) : ℝ) := by
    intro j y hy
    have h4_le : (4 : ℝ) ≤ ((2 * j + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * j + 5)
    have hf_odd : chamberlandF ((2 * j + 5 : ℕ) : ℝ) = ((3 * j + 8 : ℕ) : ℝ) := by
      have hs : shortcutStep (2 * j + 5) = 3 * j + 8 := by
        unfold shortcutStep
        have hpar : (2 * j + 5) % 2 = 1 := by omega
        simp [hpar]; omega
      rw [chamberlandF_nat, hs]
    have hge : ((2 * (j + 1) + 5 : ℕ) : ℝ) ≤ chamberlandF ((2 * j + 5 : ℕ) : ℝ) := by
      rw [hf_odd]; exact_mod_cast (by omega : 2 * (j + 1) + 5 ≤ 3 * j + 8)
    obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc h4_le continuous_chamberlandF.continuousOn
      (⟨by linarith [hy.1], by linarith [hy.2]⟩ :
        y ∈ Set.Icc (chamberlandF 4) (chamberlandF ((2 * j + 5 : ℕ) : ℝ)))
    exact ⟨z, ⟨by linarith [hz_icc.1], hz_icc.2⟩, hz_eq⟩
  have hreach_from_35 : ∀ m : ℕ,
      Set.Icc (3 : ℝ) ((2 * m + 5 : ℕ) : ℝ) ⊆
        (fun x => chamberlandF^[m] x) '' Set.Icc (3 : ℝ) 5 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro y hy
      obtain ⟨u, hu_icc, hu_eq⟩ := hstep_grow m hy
      obtain ⟨v, hv_icc, hv_eq⟩ := ih hu_icc
      exact ⟨v, hv_icc, by dsimp only at hv_eq ⊢; rw [Function.iterate_succ_apply', hv_eq, hu_eq]⟩
  intro y hy
  by_cases hy5 : y < 5
  · obtain ⟨v, hv_icc, hv_eq⟩ := hstep_15 ⟨hy, hy5⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := hstep_35 hv_icc
    obtain ⟨x, hx_mem, hx_eq⟩ := hcov_base hu_mem
    refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨⟨hx_mem.1, hx_mem.2.trans_lt hx0_lt_eps⟩, ?_⟩⟩
    exact ⟨k₁ + 3, by omega, by
      dsimp only at hx_eq hv_eq ⊢
      rw [show k₁ + 3 = 2 + (1 + k₁) by omega, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one, hx_eq, hu_eq, hv_eq]⟩
  · have hy_ge5 : 5 ≤ y := not_lt.mp hy5
    let m : ℕ := Nat.ceil y
    have hy_le : y ≤ ((2 * m + 5 : ℕ) : ℝ) := by
      have hc : y ≤ (m : ℝ) := Nat.le_ceil y
      have h2m : (m : ℝ) ≤ ((2 * m + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * m + 5)
      linarith
    obtain ⟨w, hw_icc, hw_eq⟩ := hreach_from_35 m ⟨by linarith [hy_ge5], hy_le⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := hstep_35 hw_icc
    obtain ⟨x, hx_mem, hx_eq⟩ := hcov_base hu_mem
    refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨⟨hx_mem.1, hx_mem.2.trans_lt hx0_lt_eps⟩, ?_⟩⟩
    exact ⟨k₁ + 1 + m, by omega, by
      dsimp only at hx_eq hw_eq ⊢
      rw [show k₁ + 1 + m = m + (1 + k₁) by omega, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one, hx_eq, hu_eq, hw_eq]⟩

private lemma chamberlandF_interval_climb (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Ici (0 : ℝ)))
    (hg_maps : Set.MapsTo g (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)))
    (hstep : ∀ k : ℕ, g ((2 * k + 5 : ℕ) : ℝ) = ((3 * k + 8 : ℕ) : ℝ) ∧
      g ((2 * k + 6 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ)) :
    ∃ x ∈ Set.Icc (5 : ℝ) 6,
      ∀ k : ℕ, g^[k] x ∈ Set.Icc ((2 * k + 5 : ℕ) : ℝ) ((2 * k + 6 : ℕ) : ℝ) := by
  have hcover : ∀ k : ℕ,
      Set.Icc ((2 * (k + 1) + 5 : ℕ) : ℝ) ((2 * (k + 1) + 6 : ℕ) : ℝ) ⊆
        g '' Set.Icc ((2 * k + 5 : ℕ) : ℝ) ((2 * k + 6 : ℕ) : ℝ) := by
    intro k y hy
    have hle : ((2 * k + 5 : ℕ) : ℝ) ≤ ((2 * k + 6 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * k + 5 ≤ 2 * k + 6)
    have hsub : Set.Icc ((2 * k + 5 : ℕ) : ℝ) ((2 * k + 6 : ℕ) : ℝ) ⊆ Set.Ici (0 : ℝ) :=
      fun _ hz => le_trans (by positivity) hz.1
    have hgk5 : g ((2 * k + 5 : ℕ) : ℝ) ≥ ((2 * (k + 1) + 6 : ℕ) : ℝ) := by
      rw [(hstep k).1]; exact_mod_cast (by omega : 2 * (k + 1) + 6 ≤ 3 * k + 8)
    have hgk6 : g ((2 * k + 6 : ℕ) : ℝ) ≤ ((2 * (k + 1) + 5 : ℕ) : ℝ) := by
      rw [(hstep k).2]; exact_mod_cast (by omega : k + 3 ≤ 2 * (k + 1) + 5)
    exact ivt_preimage_Icc (hg.mono hsub) hle
      (by exact_mod_cast (by omega : 2 * (k + 1) + 5 ≤ 2 * (k + 1) + 6))
      (Or.inr ⟨hgk6, hgk5⟩) hy
  let J : ℕ → Set ℝ := fun m =>
    ⋂ j ≤ m, Set.Ici (0 : ℝ) ∩
      (fun x => g^[j] x) ⁻¹' Set.Icc ((2 * j + 5 : ℕ) : ℝ) ((2 * j + 6 : ℕ) : ℝ)
  have hJ_anti : ∀ m, J (m + 1) ⊆ J m := fun m x hx => by
    simp only [J, Set.mem_iInter] at hx ⊢; exact fun j hj => hx j (Nat.le_succ_of_le hj)
  have hJ_closed : ∀ m, IsClosed (J m) := fun m =>
    isClosed_iInter fun j => isClosed_iInter fun _ =>
      (continuousOn_iter hg hg_maps j).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Icc
  have hJ_compact0 : IsCompact (J 0) := by
    have : J 0 = Set.Icc (5 : ℝ) 6 := by
      ext x
      simp only [J, Nat.le_zero, Set.iInter_iInter_eq_left, Set.mem_inter_iff, Set.mem_Ici,
        Set.mem_preimage, Function.iterate_zero, id_eq, Nat.mul_zero, Nat.zero_add, Nat.cast_ofNat,
        Set.mem_Icc, and_iff_right_iff_imp]
      intro hx; linarith [hx.1]
    rw [this]; exact isCompact_Icc
  have hJ_ne : ∀ m : ℕ, (J m).Nonempty := by
    have aux : ∀ r s : ℕ,
        (⋂ j ≤ r, Set.Ici (0 : ℝ) ∩ (fun x => g^[j] x) ⁻¹'
          Set.Icc ((2 * (s + j) + 5 : ℕ) : ℝ) ((2 * (s + j) + 6 : ℕ) : ℝ)).Nonempty := by
      intro r
      induction r with
      | zero =>
        intro s
        refine ⟨((2 * s + 5 : ℕ) : ℝ), Set.mem_iInter₂.mpr fun j hj => ?_⟩
        obtain rfl : j = 0 := by omega
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage, Function.iterate_zero, id_eq,
          Nat.add_zero]
        exact ⟨by positivity, le_rfl, by exact_mod_cast (by omega : 2 * s + 5 ≤ 2 * s + 6)⟩
      | succ r ih =>
        intro s
        obtain ⟨y, hy⟩ := ih (s + 1)
        have hy0 : y ∈ Set.Icc ((2 * (s + 1) + 5 : ℕ) : ℝ) ((2 * (s + 1) + 6 : ℕ) : ℝ) := by
          simpa using (Set.mem_iInter₂.mp hy 0 (Nat.zero_le r)).2
        obtain ⟨x, hx_icc, hx_eq⟩ := hcover s hy0
        refine ⟨x, Set.mem_iInter₂.mpr fun j hj => ?_⟩
        have hx0 : (0 : ℝ) ≤ x := le_trans (by positivity) hx_icc.1
        cases j with
        | zero => simpa using And.intro hx0 hx_icc
        | succ j =>
          refine ⟨hx0, ?_⟩
          rw [Set.mem_preimage, Function.iterate_succ_apply, hx_eq]
          have hj' := (Set.mem_iInter₂.mp hy j (Nat.le_of_succ_le_succ hj)).2
          rwa [show s + 1 + j = s + (j + 1) by omega] at hj'
    intro m; simpa [J] using aux m 0
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed J
    hJ_anti hJ_ne hJ_compact0 hJ_closed
  have hx_mem : ∀ k : ℕ, g^[k] x ∈ Set.Icc ((2 * k + 5 : ℕ) : ℝ) ((2 * k + 6 : ℕ) : ℝ) := fun k =>
    (Set.mem_iInter₂.mp (Set.mem_iInter.mp hx k) k le_rfl).2
  exact ⟨x, by simpa using hx_mem 0, hx_mem⟩

/-- **Chamberland (1996) Theorem 4.4 (p. 13):**
`U_f^∞` contains a monotonically increasing divergent trajectory (and in particular is infinite). -/
theorem chamberland_theorem_4_4 :
    (∃ x ∈ chamberlandUfInf,
      StrictMono (fun k : ℕ => chamberlandF^[k] x) ∧
      Tendsto (fun k : ℕ => chamberlandF^[k] x) atTop atTop) ∧
    chamberlandUfInf.Infinite := by
  have hstep : ∀ k : ℕ, chamberlandF ((2 * k + 5 : ℕ) : ℝ) = ((3 * k + 8 : ℕ) : ℝ) ∧
      chamberlandF ((2 * k + 6 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) := by
    intro k
    constructor
    · have hs : shortcutStep (2 * k + 5) = 3 * k + 8 := by
        unfold shortcutStep
        have hpar : (2 * k + 5) % 2 = 1 := by omega
        simp [hpar]; omega
      rw [chamberlandF_nat, hs]
    · have hs : shortcutStep (2 * k + 6) = k + 3 := by
        unfold shortcutStep
        have hpar : (2 * k + 6) % 2 = 0 := by omega
        simp [hpar]; omega
      rw [chamberlandF_nat, hs]
  obtain ⟨x, _, hx_orb⟩ := chamberlandF_interval_climb chamberlandF
    continuous_chamberlandF.continuousOn chamberlandF_mapsTo_nonneg hstep
  have hmu3_lt5 : chamberlandMu 3 < 5 := lt_trans (chamberlandMu_spec 3 (by decide)).1.2 (by norm_num)
  have hx_ge_mu3 : ∀ k : ℕ, chamberlandMu 3 ≤ chamberlandF^[k] x := fun k =>
    le_trans hmu3_lt5.le (le_trans (by exact_mod_cast (by omega : 5 ≤ 2 * k + 5)) (hx_orb k).1)
  have hstrict : StrictMono (fun k : ℕ => chamberlandF^[k] x) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hgap : ((2 * k + 6 : ℕ) : ℝ) < ((2 * (k + 1) + 5 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * k + 6 < 2 * (k + 1) + 5)
    linarith [(hx_orb k).2, (hx_orb (k + 1)).1]
  have htend : Tendsto (fun k : ℕ => chamberlandF^[k] x) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ⟨Nat.ceil B, fun k hk => ?_⟩
    have h1 : B ≤ (k : ℝ) := le_trans (Nat.le_ceil B) (by exact_mod_cast hk)
    have h2 : (k : ℝ) ≤ ((2 * k + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * k + 5)
    exact le_trans (le_trans h1 h2) (hx_orb k).1
  have hnot_bdd : ¬ BddAbove (Set.range fun k : ℕ => chamberlandF^[k] x) := by
    rintro ⟨B, hB⟩
    obtain ⟨k, hk⟩ := (tendsto_atTop_atTop.mp htend) (B + 1)
    linarith [hk k le_rfl, hB ⟨k, rfl⟩]
  refine ⟨⟨x, ⟨⟨hx_ge_mu3 0, hx_ge_mu3⟩, hnot_bdd⟩, hstrict, htend⟩, ?_⟩
  have hfwd_mem : ∀ n : ℕ, chamberlandF^[n] x ∈ chamberlandUfInf := fun n => by
    refine ⟨⟨hx_ge_mu3 n, fun k => by rw [← Function.iterate_add_apply]; exact hx_ge_mu3 (k + n)⟩, ?_⟩
    rintro ⟨B, hB⟩
    obtain ⟨k, hk⟩ := (tendsto_atTop_atTop.mp (htend.comp (tendsto_add_atTop_nat n))) (B + 1)
    have hk_le : chamberlandF^[k] (chamberlandF^[n] x) ≤ B := hB ⟨k, rfl⟩
    have hk_eq : chamberlandF^[k] (chamberlandF^[n] x) = chamberlandF^[k + n] x := by
      rw [← Function.iterate_add_apply]
    have hk_gt : B + 1 ≤ chamberlandF^[k + n] x := by
      simpa [Function.comp] using hk k le_rfl
    linarith [hk_le, hk_eq, hk_gt]
  exact Set.infinite_of_injective_forall_mem (fun a b h => hstrict.injective h) hfwd_mem

/-- **Chamberland (1996) Theorem 6.1 (p. 16):**
Every function `g : ℝ → ℝ` continuous on `ℝ⁺ = [0, ∞)`, preserving `[0, ∞)`, and interpolating
`shortcutStep` on `ℤ⁺` necessarily exhibits:
1. a minimal period-`3` orbit `z ∈ (2, 3)` (`g^[3] z = z`, `g z ≠ z`, `g^[2] z ≠ z`),
2. a bi-infinite homoclinic orbit at `y ∈ (M, 3)` (`M = sSup {x ∈ [2, 3] | g x = x}`,
   `g^[3] y = M`, and backward preimages `y_back k ∈ (M, 3)` with `g (y_back (k+1)) = y_back k`
   and `y_back k → M`), and
3. a monotonically increasing divergent trajectory in `(0, ∞)`. -/
theorem chamberland_theorem_6_1 (g : ℝ → ℝ)
    (hg_cont : ContinuousOn g (Set.Ici (0 : ℝ)))
    (hg_maps : Set.MapsTo g (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)))
    (hg_int : ∀ n : ℕ, 1 ≤ n → g n = (shortcutStep n : ℝ)) :
    (∃ z ∈ Set.Ioo (2 : ℝ) 3, g^[3] z = z ∧ g z ≠ z ∧ g^[2] z ≠ z) ∧
    (let M := sSup {x ∈ Set.Icc (2 : ℝ) 3 | g x = x}
     M ∈ Set.Ioo (2 : ℝ) 3 ∧ g M = M ∧
     ∃ y ∈ Set.Ioo M 3, g^[3] y = M ∧ y ≠ M ∧
       ∃ y_back : ℕ → ℝ, y_back 0 = y ∧
         (∀ k : ℕ, y_back k ∈ Set.Ioo M 3 ∧ g (y_back (k + 1)) = y_back k) ∧
         Tendsto y_back atTop (nhds M)) ∧
    (∃ x > (0 : ℝ), StrictMono (fun k : ℕ => g^[k] x) ∧ Tendsto (fun k : ℕ => g^[k] x) atTop atTop) := by
  have hg2 : g 2 = 1 := by simpa [shortcutStep] using hg_int 2 (by decide)
  have hg3 : g 3 = 5 := by simpa [shortcutStep] using hg_int 3 (by decide)
  have hg4 : g 4 = 2 := by simpa [shortcutStep] using hg_int 4 (by decide)
  have hIcc23_sub : Set.Icc (2 : ℝ) 3 ⊆ Set.Ici (0 : ℝ) := fun _ hx =>
    Set.mem_Ici.mpr (le_trans (by norm_num) hx.1)
  let S : Set ℝ := {x ∈ Set.Icc (2 : ℝ) 3 | g x = x}
  have hS_ne : S.Nonempty := by
    obtain ⟨m₀, hm0_icc, hm0_eq⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3)
      ((hg_cont.mono hIcc23_sub).sub continuousOn_id) (⟨by linarith, by linarith⟩ :
        (0 : ℝ) ∈ Set.Icc (g 2 - 2) (g 3 - 3))
    exact ⟨m₀, hm0_icc, by dsimp at hm0_eq; linarith⟩
  have hS_closed : IsClosed S := by
    have hS_eq : S = Set.Icc (2 : ℝ) 3 ∩ (fun x => g x - x) ⁻¹' {0} := by
      ext x; simp [S, sub_eq_zero]
    rw [hS_eq]
    exact ((hg_cont.mono hIcc23_sub).sub continuousOn_id).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hS_bdd : BddAbove S := ⟨3, fun _ hx => hx.1.2⟩
  set M : ℝ := sSup S
  have hM_mem : M ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hM_fix : g M = M := hM_mem.2
  have hM_gt2 : 2 < M := lt_of_le_of_ne hM_mem.1.1 (fun h => by rw [← h] at hM_fix; linarith)
  have hM_lt3 : M < 3 := lt_of_le_of_ne hM_mem.1.2 (fun h => by rw [h] at hM_fix; linarith)
  have hgt_id_M : ∀ x ∈ Set.Ioc M 3, x < g x := by
    intro x hx
    have hne : g x ≠ x := fun hfx => by
      linarith [le_csSup hS_bdd (⟨⟨le_trans hM_gt2.le hx.1.le, hx.2⟩, hfx⟩ : x ∈ S), hx.1]
    by_contra hle
    push Not at hle
    have hlt : g x < x := lt_of_le_of_ne hle hne
    have hsub_x3 : Set.Icc x 3 ⊆ Set.Ici (0 : ℝ) :=
      fun _ hz => Set.mem_Ici.mpr (by linarith [hM_gt2, hx.1, hz.1])
    obtain ⟨w, hw_icc, hw_eq⟩ := intermediate_value_Icc hx.2
      ((hg_cont.mono hsub_x3).sub continuousOn_id)
      (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (g x - x) (g 3 - 3))
    have hw_le_M : w ≤ M := le_csSup hS_bdd
      (⟨⟨le_trans hM_gt2.le (hx.1.le.trans hw_icc.1), hw_icc.2⟩, by dsimp at hw_eq; linarith⟩ : w ∈ S)
    linarith [hx.1, hw_icc.1]
  have hsub_M3 : Set.Icc M 3 ⊆ Set.Ici (0 : ℝ) :=
    fun _ hz => Set.mem_Ici.mpr (by linarith [hM_gt2, hz.1])
  obtain ⟨a, ha_icc, ha_eq⟩ := intermediate_value_Icc hM_lt3.le (hg_cont.mono hsub_M3)
    (⟨by linarith [hM_fix, hM_lt3], by linarith⟩ : (4 : ℝ) ∈ Set.Icc (g M) (g 3))
  have ha_gt_M : M < a := lt_of_le_of_ne ha_icc.1 (fun h => by rw [← h, hM_fix] at ha_eq; linarith)
  have ha_lt_3 : a < 3 := lt_of_le_of_ne ha_icc.2 (fun h => by rw [h, hg3] at ha_eq; linarith)
  have hg3_a : g^[3] a = 1 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [ha_eq, hg4, hg2]
  have hcontAt_pos : ∀ t : ℝ, 0 < t → ContinuousAt g t := fun t ht =>
    (hg_cont.continuousWithinAt (Set.mem_Ici.mpr ht.le)).continuousAt
      (mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, ht⟩)
  have htend_g1 : Tendsto g (nhds M) (nhds M) := by
    simpa [hM_fix] using (hcontAt_pos M (by linarith)).tendsto
  have htend_g2 : Tendsto (fun t => g (g t)) (nhds M) (nhds M) :=
    htend_g1.comp htend_g1
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp
    ((htend_g1.eventually (eventually_lt_nhds hM_lt3)).and
      (htend_g2.eventually (eventually_lt_nhds hM_lt3)))
  set b : ℝ := M + min (r / 2) ((a - M) / 2)
  have hb_gt_M : M < b := by dsimp [b]; linarith [lt_min (by linarith : 0 < r / 2) (by linarith : 0 < (a - M) / 2)]
  have hb_lt_a : b < a := by dsimp [b]; linarith [min_le_right (r / 2) ((a - M) / 2)]
  have hgb_bounds := hr_ball (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hb_gt_M)]
    dsimp [b]; linarith [min_le_left (r / 2) ((a - M) / 2)])
  have hgb_gt : b < g b := hgt_id_M b ⟨hb_gt_M, (hb_lt_a.trans ha_lt_3).le⟩
  have hggb_gt : g b < g (g b) := hgt_id_M (g b) ⟨lt_trans hb_gt_M hgb_gt, hgb_bounds.1.le⟩
  have hg3_b : b < g^[3] b := by
    have h3 := hgt_id_M (g (g b)) ⟨lt_trans (lt_trans hb_gt_M hgb_gt) hggb_gt, hgb_bounds.2.le⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]; linarith
  have hg3_cont := continuousOn_iter hg_cont hg_maps 3
  have hsub_ba : Set.Icc b a ⊆ Set.Ici (0 : ℝ) :=
    fun _ hz => Set.mem_Ici.mpr (by linarith [hM_gt2, hb_gt_M, hz.1])
  obtain ⟨z, hz_icc, hz_fix3⟩ := intermediate_value_Icc' hb_lt_a.le
    ((hg3_cont.mono hsub_ba).sub continuousOn_id)
    (⟨by linarith [ha_gt_M, hM_gt2], by linarith⟩ : (0 : ℝ) ∈ Set.Icc (g^[3] a - a) (g^[3] b - b))
  have hz_fix3' : g^[3] z = z := by
    simp only [Pi.sub_apply, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at hz_fix3 ⊢
    linarith
  have hz_ioo23 : z ∈ Set.Ioo (2 : ℝ) 3 :=
    ⟨by linarith [hM_gt2, hb_gt_M, hz_icc.1], by linarith [ha_lt_3, hz_icc.2]⟩
  have hz_ne1 : g z ≠ z :=
    (hgt_id_M z ⟨lt_of_lt_of_le hb_gt_M hz_icc.1, hz_ioo23.2.le⟩).ne'
  have hz_ne2 : g^[2] z ≠ z := by
    intro h
    have : g z = z := by
      calc
        g z = g (g^[2] z) := by rw [h]
        _ = g^[3] z := by rw [← Function.iterate_succ_apply' g 2 z]
        _ = z := hz_fix3'
    exact hz_ne1 this
  obtain ⟨y, hy_icc, hy_eq⟩ := intermediate_value_Icc' hb_lt_a.le (hg3_cont.mono hsub_ba)
    (⟨by linarith [hM_lt3, ha_gt_M, hM_gt2], by linarith [hb_gt_M]⟩ :
      M ∈ Set.Icc (g^[3] a) (g^[3] b))
  have hy_gt_M : M < y := lt_of_lt_of_le hb_gt_M hy_icc.1
  have hy_lt_3 : y < 3 := lt_of_le_of_lt hy_icc.2 ha_lt_3
  have hback_step : ∀ w ∈ Set.Ioo M 3, ∃ w' ∈ Set.Ioo M w, g w' = w := by
    intro w hw
    have hw_gt := hgt_id_M w ⟨hw.1, hw.2.le⟩
    have hsub_Mw : Set.Icc M w ⊆ Set.Ici (0 : ℝ) :=
      fun _ hz => Set.mem_Ici.mpr (by linarith [hM_gt2, hz.1])
    obtain ⟨w', hw'_icc, hw'_eq⟩ := intermediate_value_Icc hw.1.le (hg_cont.mono hsub_Mw)
      (⟨by linarith [hM_fix, hw.1], hw_gt.le⟩ : w ∈ Set.Icc (g M) (g w))
    exact ⟨w', ⟨lt_of_le_of_ne hw'_icc.1 (fun h => by rw [← h, hM_fix] at hw'_eq; linarith [hw.1]),
      lt_of_le_of_ne hw'_icc.2 (fun h => by rw [h] at hw'_eq; linarith [hw_gt])⟩, hw'_eq⟩
  let step_sub : {w : ℝ // w ∈ Set.Ioo M 3} → {w' : ℝ // w' ∈ Set.Ioo M 3} := fun ⟨w, hw⟩ =>
    let h := Classical.choose_spec (hback_step w hw)
    ⟨Classical.choose (hback_step w hw), ⟨h.1.1, h.1.2.trans hw.2⟩⟩
  let y_seq : ℕ → {w : ℝ // w ∈ Set.Ioo M 3} :=
    Nat.rec ⟨y, ⟨hy_gt_M, hy_lt_3⟩⟩ (fun _ prev => step_sub prev)
  let y_back : ℕ → ℝ := fun k => (y_seq k).1
  have hy_back_anti : StrictAnti y_back := by
    refine strictAnti_nat_of_succ_lt fun k => ?_
    exact (Classical.choose_spec (hback_step (y_seq k).1 (y_seq k).2)).1.2
  have hy_back_step : ∀ k : ℕ, y_back k ∈ Set.Ioo M 3 ∧ g (y_back (k + 1)) = y_back k := fun k =>
    ⟨(y_seq k).2, (Classical.choose_spec (hback_step (y_seq k).1 (y_seq k).2)).2⟩
  have hy_back_tend : Tendsto y_back atTop (nhds M) := by
    have hbdd : BddBelow (Set.range y_back) := ⟨M, fun _ ⟨k, hk⟩ => hk ▸ (y_seq k).2.1.le⟩
    have htend := tendsto_atTop_ciInf hy_back_anti.antitone hbdd
    set L := ⨅ k : ℕ, y_back k
    have hL_ge_M : M ≤ L := le_ciInf fun k => (y_seq k).2.1.le
    have hL_lt_3 : L < 3 := lt_of_le_of_lt (ciInf_le hbdd 0) hy_lt_3
    have htend_shift : Tendsto (fun k : ℕ => g (y_back (k + 1))) atTop (nhds L) := by
      have heq : (fun k : ℕ => g (y_back (k + 1))) = y_back :=
        funext fun k => (hy_back_step k).2
      rw [heq]; exact htend
    have htend_comp : Tendsto (fun k : ℕ => g (y_back (k + 1))) atTop (nhds (g L)) :=
      (hcontAt_pos L (by linarith [hM_gt2])).tendsto.comp (htend.comp (tendsto_add_atTop_nat 1))
    have hL_fix : g L = L := tendsto_nhds_unique htend_comp htend_shift
    have hL_eq_M : L = M := by
      rcases eq_or_lt_of_le hL_ge_M with h | h
      · exact h.symm
      · exfalso; exact (hgt_id_M L ⟨h, hL_lt_3.le⟩).ne hL_fix.symm
    rwa [hL_eq_M] at htend
  have hstep : ∀ k : ℕ, g ((2 * k + 5 : ℕ) : ℝ) = ((3 * k + 8 : ℕ) : ℝ) ∧
      g ((2 * k + 6 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) := by
    intro k
    constructor
    · have hs : shortcutStep (2 * k + 5) = 3 * k + 8 := by
        unfold shortcutStep
        have hpar : (2 * k + 5) % 2 = 1 := by omega
        simp [hpar]; omega
      rw [hg_int _ (by omega), hs]
    · have hs : shortcutStep (2 * k + 6) = k + 3 := by
        unfold shortcutStep
        have hpar : (2 * k + 6) % 2 = 0 := by omega
        simp [hpar]; omega
      rw [hg_int _ (by omega), hs]
  obtain ⟨x, hx56, hx_orb⟩ := chamberlandF_interval_climb g hg_cont hg_maps hstep
  have hx_strict : StrictMono (fun k : ℕ => g^[k] x) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hgap : ((2 * k + 6 : ℕ) : ℝ) < ((2 * (k + 1) + 5 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * k + 6 < 2 * (k + 1) + 5)
    linarith [(hx_orb k).2, (hx_orb (k + 1)).1]
  have hx_tend : Tendsto (fun k : ℕ => g^[k] x) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ⟨Nat.ceil B, fun k hk => ?_⟩
    have h1 : B ≤ (k : ℝ) := le_trans (Nat.le_ceil B) (by exact_mod_cast hk)
    have h2 : (k : ℝ) ≤ ((2 * k + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * k + 5)
    exact le_trans (le_trans h1 h2) (hx_orb k).1
  exact ⟨⟨z, hz_ioo23, hz_fix3', hz_ne1, hz_ne2⟩,
    ⟨⟨hM_gt2, hM_lt3⟩, hM_fix, y, ⟨hy_gt_M, hy_lt_3⟩, hy_eq, hy_gt_M.ne',
      y_back, rfl, hy_back_step, hy_back_tend⟩,
    ⟨x, by linarith [hx56.1], hx_strict, hx_tend⟩⟩

/-- Non-vacuity witness strictly above `2^27`: `chamberlandF` interpolates `shortcutStep` at `2^28 + 1`. -/
theorem chamberland_above_sieve_witness :
    2 ^ 27 < 2 ^ 28 + 1 ∧
    chamberlandF ((2 ^ 28 + 1 : ℕ) : ℝ) = (shortcutStep (2 ^ 28 + 1) : ℝ) :=
  ⟨by decide, chamberlandF_nat (2 ^ 28 + 1)⟩

end CollatzSynthesis.Chamberland1996

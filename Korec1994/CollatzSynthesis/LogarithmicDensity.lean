import CollatzLean.ArbitrarySublinear
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace CollatzSynthesis

open scoped BigOperators
open Filter Topology CollatzLean

noncomputable section

/-!
# Track 2 (Part 1): Logarithmic Density, Abel Summation, & Korec / Tao Reductions

1. Defines logarithmic weights `logWeight P N = ∑_{n=1}^N 1_{P(n)} / n` and counting function
   `natCount P N = ∑_{n=1}^N 1_{P(n)}`, proving harmonic normalization (`logWeight_true`),
   complement additivity (`logWeight_compl_add`), and divergence `harmonic N → +∞`
   (`tendsto_harmonic_atTop`).
2. Formalizes exact Abel partial summation (`abel_summation_logWeight`) and proves that natural
   density `0` implies logarithmic density `0` (`natDensityZero_implies_logDensityZero`),
   and natural density `1` implies logarithmic density `1` (`natDensityOne_implies_logDensityOne`).
3. Bounds dyadic shell logarithmic exception mass (`dyadicShellLogWeight_le_countBelow`) and
   lifts Korec's `log₄ 3` sublinear contraction (`ArbitrarySublinear.lean`) directly onto
   dyadic-shell logarithmic weights (`korec_dyadic_shell_log_exception_le`).
4. Formalizes Tao's (2019) logarithmic-density almost-bounded-orbits statement
   (`TaoAlmostBoundedOrbits`) and verifies `collatz_implies_tao_almost_bounded`.
-/

/-- Harmonic-weighted indicator sum `∑_{n=1}^N 1_{P(n)} / n` over `ℚ`. -/
def logWeight (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range N, if P (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0

/-- Natural counting function `∑_{n=1}^N 1_{P(n)}` over `ℕ`. -/
def natCount (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, if P (i + 1) then 1 else 0

@[simp]
theorem logWeight_zero (P : ℕ → Prop) [DecidablePred P] : logWeight P 0 = 0 := by
  simp [logWeight]

@[simp]
theorem natCount_zero (P : ℕ → Prop) [DecidablePred P] : natCount P 0 = 0 := by
  simp [natCount]

theorem natCount_le (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : natCount P N ≤ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [natCount, Finset.sum_range_succ] at ih ⊢
    by_cases h : P (N + 1)
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega

theorem natCount_compl_add (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    natCount P N + natCount (fun n => ¬ P n) N = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [natCount, Finset.sum_range_succ] at ih ⊢
    by_cases h : P (N + 1)
    · simp only [h, not_true_eq_false, ↓reduceIte]; omega
    · simp only [h, not_false_eq_true, ↓reduceIte]; omega

/-- Total logarithmic weight on `[1, N]` equals `harmonic N`. -/
@[simp]
theorem logWeight_true (N : ℕ) : logWeight (fun _ => True) N = harmonic N := by
  induction N with
  | zero =>
    simp [logWeight, harmonic_zero]
  | succ N ih =>
    simp only [logWeight, Finset.sum_range_succ, ↓reduceIte, harmonic_succ]
    simp only [logWeight, ↓reduceIte] at ih
    rw [ih]

theorem logWeight_nonneg (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : 0 ≤ logWeight P N := by
  unfold logWeight
  refine Finset.sum_nonneg ?_
  intro i _
  by_cases h : P (i + 1)
  · simp only [h, ↓reduceIte]; positivity
  · simp only [h, ↓reduceIte]; positivity

theorem logWeight_le_harmonic (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    logWeight P N ≤ harmonic N := by
  rw [← logWeight_true N]
  unfold logWeight
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases h : P (i + 1)
  · simp only [h, ↓reduceIte]; exact le_rfl
  · simp only [h, ↓reduceIte]; positivity

theorem logWeight_compl_add (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    logWeight P N + logWeight (fun n => ¬ P n) N = harmonic N := by
  rw [← logWeight_true N]
  unfold logWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : P (i + 1) <;> simp [h]

theorem harmonic_pos_of_pos {N : ℕ} (hN : 1 ≤ N) : 0 < harmonic N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [harmonic_succ, harmonic_zero]
      norm_num
    · rw [harmonic_succ]
      have h1 := ih hn
      positivity

/-- Divergence of the harmonic series `(harmonic N : ℝ) → +∞` via `log N ≤ harmonic N`. -/
theorem tendsto_harmonic_atTop :
    Filter.Tendsto (fun N : ℕ => (harmonic N : ℝ)) Filter.atTop Filter.atTop := by
  have hlog : ∀ N : ℕ, Real.log (N : ℝ) ≤ (harmonic N : ℝ) := by
    intro N
    have h := log_le_harmonic_floor (N : ℝ) (Nat.cast_nonneg N)
    simpa [Nat.floor_natCast] using h
  have hnat : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨Nat.ceil b, fun n hn =>
      le_trans (Nat.le_ceil b) (by exact_mod_cast hn)⟩
  exact Filter.tendsto_atTop_mono hlog (Real.tendsto_log_atTop.comp hnat)

/-- Predicate `P : ℕ → Prop` has asymptotic natural density `0`. -/
def HasNatDensityZero (P : ℕ → Prop) [DecidablePred P] : Prop :=
  Filter.Tendsto (fun N : ℕ => (natCount P N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)

/-- Predicate `P : ℕ → Prop` has asymptotic natural density `1`. -/
def HasNatDensityOne (P : ℕ → Prop) [DecidablePred P] : Prop :=
  Filter.Tendsto (fun N : ℕ => (natCount P N : ℝ) / (N : ℝ)) Filter.atTop (nhds 1)

/-- Predicate `P : ℕ → Prop` has asymptotic logarithmic density `0`. -/
def HasLogDensityZero (P : ℕ → Prop) [DecidablePred P] : Prop :=
  Filter.Tendsto (fun N : ℕ => (logWeight P N : ℝ) / (harmonic N : ℝ)) Filter.atTop (nhds 0)

/-- Predicate `P : ℕ → Prop` has asymptotic logarithmic density `1`. -/
def HasLogDensityOne (P : ℕ → Prop) [DecidablePred P] : Prop :=
  Filter.Tendsto (fun N : ℕ => (logWeight P N : ℝ) / (harmonic N : ℝ)) Filter.atTop (nhds 1)

/-- Complement duality for logarithmic density: `HasLogDensityOne P ↔ HasLogDensityZero (¬ P ·)`. -/
theorem hasLogDensityOne_iff_compl_zero (P : ℕ → Prop) [DecidablePred P] :
    HasLogDensityOne P ↔ HasLogDensityZero (fun n => ¬ P n) := by
  have hev :
      ∀ᶠ N : ℕ in Filter.atTop,
        (logWeight P N : ℝ) / (harmonic N : ℝ) =
          1 - (logWeight (fun n => ¬ P n) N : ℝ) / (harmonic N : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hpos : (0 : ℝ) < (harmonic N : ℝ) := by exact_mod_cast harmonic_pos_of_pos hN
    have hadd : (logWeight P N : ℝ) + (logWeight (fun n => ¬ P n) N : ℝ) = (harmonic N : ℝ) := by
      exact_mod_cast logWeight_compl_add P N
    have hne : (harmonic N : ℝ) ≠ 0 := ne_of_gt hpos
    field_simp
    linarith
  have hev2 :
      ∀ᶠ N : ℕ in Filter.atTop,
        (logWeight (fun n => ¬ P n) N : ℝ) / (harmonic N : ℝ) =
          1 - (logWeight P N : ℝ) / (harmonic N : ℝ) := by
    filter_upwards [hev] with N hN
    linarith
  constructor
  · intro h1
    have hsub :
        Filter.Tendsto (fun N : ℕ => 1 - (logWeight P N : ℝ) / (harmonic N : ℝ))
          Filter.atTop (nhds (1 - 1)) :=
      tendsto_const_nhds.sub h1
    rw [sub_self] at hsub
    exact hsub.congr' (hev2.mono fun _ h => h.symm)
  · intro h0
    have hsub :
        Filter.Tendsto (fun N : ℕ => 1 - (logWeight (fun n => ¬ P n) N : ℝ) / (harmonic N : ℝ))
          Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at hsub
    exact hsub.congr' (hev.mono fun _ h => h.symm)

private theorem logWeight_succ (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    logWeight P (N + 1) = logWeight P N + if P (N + 1) then ((N + 1 : ℕ) : ℚ)⁻¹ else 0 := by
  simp [logWeight, Finset.sum_range_succ]

private theorem natCount_succ (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    natCount P (N + 1) = natCount P N + if P (N + 1) then 1 else 0 := by
  unfold natCount
  rw [Finset.sum_range_succ]

/-- Exact Abel Partial Summation Identity for `logWeight P N`:
    `∑_{n=1}^N 1_P(n) / n = C(N) / N + ∑_{k=1}^{N-1} C(k) / (k * (k + 1))`. -/
theorem abel_summation_logWeight (P : ℕ → Prop) [DecidablePred P] {N : ℕ} (hN : 1 ≤ N) :
    logWeight P N =
      (natCount P N : ℚ) / (N : ℚ) +
        ∑ k ∈ Finset.range (N - 1),
          (natCount P (k + 1) : ℚ) / (((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  induction m with
  | zero =>
    rw [logWeight_succ, natCount_succ, logWeight_zero, natCount_zero, zero_add, zero_add]
    simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero, Nat.zero_add,
      Nat.cast_one, inv_one, div_one]
    by_cases h : P 1 <;> simp [h]
  | succ m ih =>
    have ih' := ih (by omega)
    have hsub1 : m + 1 - 1 = m := by omega
    have hsub2 : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hsub1] at ih'
    rw [hsub2, logWeight_succ, natCount_succ, Finset.sum_range_succ, ih']
    have h1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have h12 : ((m + 1 + 1 : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) := by norm_cast
    by_cases hp : P (m + 1 + 1)
    · simp only [hp, ↓reduceIte, Nat.cast_add, Nat.cast_one, h12]
      field_simp
      push_cast
      ring
    · simp only [hp, ↓reduceIte, add_zero, h12]
      field_simp
      push_cast
      ring

private theorem sum_range_pred_inv_le_harmonic {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N - 1), ((k + 2 : ℕ) : ℝ)⁻¹ ≤ (harmonic N : ℝ) := by
  have hharm : (harmonic N : ℝ) = ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ)⁻¹ := by
    have ht : (logWeight (fun _ => True) N : ℝ) = (harmonic N : ℝ) := by
      exact_mod_cast logWeight_true N
    rw [← ht]
    unfold logWeight
    push_cast
    refine Finset.sum_congr rfl ?_
    intro i _
    simp
  rw [hharm]
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub, Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.cast_one, inv_one]
  have hle : ∑ k ∈ Finset.range m, ((k + 2 : ℕ) : ℝ)⁻¹ ≤
      ∑ k ∈ Finset.range m, ((k + 1 + 1 : ℕ) : ℝ)⁻¹ := by
    refine Finset.sum_le_sum ?_
    intro k _
    have hk : k + 2 = k + 1 + 1 := by omega
    rw [hk]
  linarith

/-- Classic Tauberian Abel-summation bridge:
    asymptotic natural density `0` implies asymptotic logarithmic density `0`. -/
theorem natDensityZero_implies_logDensityZero (P : ℕ → Prop) [DecidablePred P]
    (h : HasNatDensityZero P) : HasLogDensityZero P := by
  unfold HasLogDensityZero
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp h (ε / 2) (by linarith)
  let M₁ : ℕ := max M 1
  let C_pref : ℝ :=
    1 + ∑ k ∈ Finset.range M₁,
      (natCount P (k + 1) : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))
  have hC_nn : 0 ≤ C_pref := by
    dsimp [C_pref]
    refine add_nonneg (by positivity) (Finset.sum_nonneg fun k _ => by positivity)
  let thresh : ℝ := 2 * (C_pref + 1) / ε + 1
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp tendsto_harmonic_atTop thresh)
  refine ⟨max (M₁ + 1) (max N₂ 1), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNM1 : M₁ ≤ N - 1 := by omega
  have hN₂_le : N₂ ≤ N := by omega
  have hharm_pos : (0 : ℝ) < (harmonic N : ℝ) := by
    exact_mod_cast harmonic_pos_of_pos hN1
  have hlw_nn : 0 ≤ (logWeight P N : ℝ) := by exact_mod_cast logWeight_nonneg P N
  have hdiv_nn : 0 ≤ (logWeight P N : ℝ) / (harmonic N : ℝ) := div_nonneg hlw_nn (le_of_lt hharm_pos)
  have habel :
      (logWeight P N : ℝ) =
        (natCount P N : ℝ) / (N : ℝ) +
          ∑ k ∈ Finset.range (N - 1),
            (natCount P (k + 1) : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
    have hq := congrArg (Rat.cast (K := ℝ)) (abel_summation_logWeight P hN1)
    push_cast at hq ⊢
    exact hq
  have hhead : (natCount P N : ℝ) / (N : ℝ) ≤ 1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    rw [div_le_one hN_pos]
    exact_mod_cast natCount_le P N
  have hsplit :
      ∑ k ∈ Finset.range (N - 1),
          (natCount P (k + 1) : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) =
        (∑ k ∈ Finset.range M₁,
          (natCount P (k + 1) : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) +
        ∑ j ∈ Finset.range ((N - 1) - M₁),
          (natCount P ((M₁ + j) + 1) : ℝ) /
            ((((M₁ + j) + 1 : ℕ) : ℝ) * (((M₁ + j) + 2 : ℕ) : ℝ)) := by
    have hadd_len : M₁ + ((N - 1) - M₁) = N - 1 := by omega
    conv_lhs => rw [← hadd_len, Finset.sum_range_add]
  have htail_le :
      ∑ j ∈ Finset.range ((N - 1) - M₁),
          (natCount P ((M₁ + j) + 1) : ℝ) /
            ((((M₁ + j) + 1 : ℕ) : ℝ) * (((M₁ + j) + 2 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.range (N - 1), (ε / 2) * ((k + 2 : ℕ) : ℝ)⁻¹ := by
    have hstep1 :
        ∑ j ∈ Finset.range ((N - 1) - M₁),
            (natCount P ((M₁ + j) + 1) : ℝ) /
              ((((M₁ + j) + 1 : ℕ) : ℝ) * (((M₁ + j) + 2 : ℕ) : ℝ)) ≤
          ∑ j ∈ Finset.range ((N - 1) - M₁), (ε / 2) * (((M₁ + j) + 2 : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_le_sum ?_
      intro j _
      have hk_ge : M ≤ (M₁ + j) + 1 := by omega
      have hdist := hM ((M₁ + j) + 1) hk_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      have hinv_nn : (0 : ℝ) ≤ (((M₁ + j) + 2 : ℕ) : ℝ)⁻¹ := by positivity
      calc
        (natCount P ((M₁ + j) + 1) : ℝ) /
              ((((M₁ + j) + 1 : ℕ) : ℝ) * (((M₁ + j) + 2 : ℕ) : ℝ))
            = ((natCount P ((M₁ + j) + 1) : ℝ) / (((M₁ + j) + 1 : ℕ) : ℝ)) *
                (((M₁ + j) + 2 : ℕ) : ℝ)⁻¹ := by ring
        _ ≤ (ε / 2) * (((M₁ + j) + 2 : ℕ) : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (le_of_lt hdist) hinv_nn
    have hstep2 :
        ∑ j ∈ Finset.range ((N - 1) - M₁), (ε / 2) * (((M₁ + j) + 2 : ℕ) : ℝ)⁻¹ ≤
          (∑ k ∈ Finset.range M₁, (ε / 2) * ((k + 2 : ℕ) : ℝ)⁻¹) +
            ∑ j ∈ Finset.range ((N - 1) - M₁), (ε / 2) * (((M₁ + j) + 2 : ℕ) : ℝ)⁻¹ := by
      have hpref_nn : 0 ≤ ∑ k ∈ Finset.range M₁, (ε / 2) * ((k + 2 : ℕ) : ℝ)⁻¹ :=
        Finset.sum_nonneg fun k _ => by positivity
      linarith
    have hstep3 :
        (∑ k ∈ Finset.range M₁, (ε / 2) * ((k + 2 : ℕ) : ℝ)⁻¹) +
            ∑ j ∈ Finset.range ((N - 1) - M₁), (ε / 2) * (((M₁ + j) + 2 : ℕ) : ℝ)⁻¹ =
          ∑ k ∈ Finset.range (N - 1), (ε / 2) * ((k + 2 : ℕ) : ℝ)⁻¹ := by
      have hadd_len : M₁ + ((N - 1) - M₁) = N - 1 := by omega
      conv_rhs => rw [← hadd_len, Finset.sum_range_add]
    exact le_trans hstep1 (le_trans hstep2 (le_of_eq hstep3))
  have hharm_tail :
      ∑ k ∈ Finset.range (N - 1), (ε / 2) * ((k + 2 : ℕ) : ℝ)⁻¹ ≤
        (ε / 2) * (harmonic N : ℝ) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_range_pred_inv_le_harmonic hN1) (by linarith)
  have hlw_bound : (logWeight P N : ℝ) ≤ C_pref + (ε / 2) * (harmonic N : ℝ) := by
    dsimp [C_pref]
    linarith [habel, hhead, hsplit, htail_le, hharm_tail]
  have hharm_big : thresh ≤ (harmonic N : ℝ) := hN₂ N hN₂_le
  have hthresh_pos : 2 * (C_pref + 1) / ε < (harmonic N : ℝ) := by
    dsimp [thresh] at hharm_big
    linarith
  have hC_lt : C_pref < (ε / 2) * (harmonic N : ℝ) := by
    have hmul : (2 * (C_pref + 1) / ε) * (ε / 2) < (harmonic N : ℝ) * (ε / 2) :=
      mul_lt_mul_of_pos_right hthresh_pos (by linarith)
    have hleft : (2 * (C_pref + 1) / ε) * (ε / 2) = C_pref + 1 := by
      field_simp
    linarith
  have hdiv_lt : (logWeight P N : ℝ) / (harmonic N : ℝ) < ε := by
    rw [div_lt_iff₀ hharm_pos]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nn]
  exact hdiv_lt

/-- Natural density `1` implies logarithmic density `1`. -/
theorem natDensityOne_implies_logDensityOne (P : ℕ → Prop) [DecidablePred P]
    (h : HasNatDensityOne P) : HasLogDensityOne P := by
  rw [hasLogDensityOne_iff_compl_zero]
  apply natDensityZero_implies_logDensityZero
  have hev :
      ∀ᶠ N : ℕ in Filter.atTop,
        (natCount (fun n => ¬ P n) N : ℝ) / (N : ℝ) =
          1 - (natCount P N : ℝ) / (N : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hadd : (natCount P N : ℝ) + (natCount (fun n => ¬ P n) N : ℝ) = (N : ℝ) := by
      exact_mod_cast natCount_compl_add P N
    field_simp
    linarith
  have hsub :
      Filter.Tendsto (fun N : ℕ => 1 - (natCount P N : ℝ) / (N : ℝ))
        Filter.atTop (nhds (1 - 1)) :=
    tendsto_const_nhds.sub h
  rw [sub_self] at hsub
  exact hsub.congr' (hev.mono fun _ h => h.symm)

/-- Dyadic-shell logarithmic weight `∑_{n ∈ [M, 2M)} 1_{Q(n)} / n`. -/
def dyadicShellLogWeight (Q : ℕ → Bool) (M : ℕ) : ℚ :=
  ∑ n ∈ Finset.Ico M (2 * M), if Q n then (n : ℚ)⁻¹ else 0

private theorem sum_range_bool_eq_countBelow (Q : ℕ → Bool) (N : ℕ) :
    (∑ n ∈ Finset.range N, if Q n then (1 : ℚ) else 0) = (countBelow Q N : ℚ) := by
  induction N with
  | zero => simp [countBelow]
  | succ N ih =>
    simp only [Finset.sum_range_succ, countBelow, ih]
    cases Q N <;> simp

/-- Exact upper bound on dyadic-shell logarithmic exception mass by `countBelow Q (2 * M) / M`. -/
theorem dyadicShellLogWeight_le_countBelow (Q : ℕ → Bool) {M : ℕ} (hM : 1 ≤ M) :
    dyadicShellLogWeight Q M ≤ (countBelow Q (2 * M) : ℚ) / (M : ℚ) := by
  unfold dyadicShellLogWeight
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have h1 :
      ∑ n ∈ Finset.Ico M (2 * M), (if Q n then (n : ℚ)⁻¹ else 0) ≤
        ∑ n ∈ Finset.Ico M (2 * M), (if Q n then (1 : ℚ) else 0) * (M : ℚ)⁻¹ := by
    refine Finset.sum_le_sum ?_
    intro n hn
    have hn_ge : M ≤ n := (Finset.mem_Ico.mp hn).1
    cases hqn : Q n
    · simp
    · simp only [↓reduceIte, one_mul]
      have hn_cast : (M : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn_ge
      simpa using inv_anti₀ hM_pos hn_cast
  have h2 :
      ∑ n ∈ Finset.Ico M (2 * M), (if Q n then (1 : ℚ) else 0) * (M : ℚ)⁻¹ =
        (∑ n ∈ Finset.Ico M (2 * M), if Q n then (1 : ℚ) else 0) / (M : ℚ) := by
    rw [← Finset.sum_mul, div_eq_mul_inv]
  have h3 :
      ∑ n ∈ Finset.Ico M (2 * M), (if Q n then (1 : ℚ) else 0) ≤
        ∑ n ∈ Finset.range (2 * M), (if Q n then (1 : ℚ) else 0) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro n hn
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    · intro n _ _
      cases Q n <;> simp
  rw [sum_range_bool_eq_countBelow] at h3
  have h4 := div_le_div_of_nonneg_right h3 (le_of_lt hM_pos)
  linarith

/-- Korec `log₄ 3` Dyadic-Shell Logarithmic Contraction:
    for every `p/q > log₄ 3` (`3^q < 4^p`) and precision `K ≥ 1`, the logarithmic exception mass
    on the dyadic shell `[2^(E - 1), 2^E)` is bounded by `1 / K`, and every integer outside
    this shell satisfies `(iterCollatz s n)^q < n^p`. -/
theorem korec_dyadic_shell_log_exception_le (p q K : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hK : 1 ≤ K) (hratio : 3 ^ q < 4 ^ p) :
    let B := korecBlockHalf p q
    let m := 2 * B * (2 * K)
    dyadicShellLogWeight (failsSublinearBlock B m) (2 ^ (2 * B * m - 1)) ≤ 1 / (K : ℚ) ∧
      ∀ n ∈ Finset.Ico (2 ^ (2 * B * m - 1)) (2 ^ (2 * B * m)),
        failsSublinearBlock B m n = false →
          ∃ s, 1 ≤ iterCollatz s n ∧ (iterCollatz s n) ^ q < n ^ p := by
  dsimp only
  have hkor := korec_arbitrary_exponent_density_one p q (2 * K) hp hq (by omega) hratio
  dsimp only at hkor
  set B := korecBlockHalf p q
  set m := 2 * B * (2 * K)
  have hB_pos : 1 ≤ B := by
    have h3 : 1 ≤ 3 ^ q := Nat.one_le_pow q 3 (by decide)
    exact Nat.mul_pos (by omega) h3
  have hm_pos : 1 ≤ m := by
    exact Nat.mul_pos (by omega) (by omega)
  have hE_pos : 1 ≤ 2 * B * m := by
    exact Nat.mul_pos (by omega) hm_pos
  have hpow_eq : 2 * 2 ^ (2 * B * m - 1) = 2 ^ (2 * B * m) := by
    have hsp : 2 * B * m = (2 * B * m - 1) + 1 := by omega
    conv_rhs => rw [hsp, Nat.pow_succ, Nat.mul_comm]
  have hM_pos : 1 ≤ 2 ^ (2 * B * m - 1) := Nat.one_le_pow _ 2 (by decide)
  have hshell := dyadicShellLogWeight_le_countBelow (failsSublinearBlock B m) hM_pos
  rw [hpow_eq] at hshell
  have hcnt : K * countBelow (failsSublinearBlock B m) (2 ^ (2 * B * m)) ≤
      2 ^ (2 * B * m - 1) := by
    have hk1 : 2 * (K * countBelow (failsSublinearBlock B m) (2 ^ (2 * B * m))) ≤
        2 * 2 ^ (2 * B * m - 1) := by
      rw [← Nat.mul_assoc, hpow_eq]
      exact hkor.1
    exact Nat.le_of_mul_le_mul_left hk1 (by decide : 0 < 2)
  have hfrac : (countBelow (failsSublinearBlock B m) (2 ^ (2 * B * m)) : ℚ) /
      ((2 ^ (2 * B * m - 1) : ℕ) : ℚ) ≤ 1 / (K : ℚ) := by
    have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
    have hM_q : (0 : ℚ) < ((2 ^ (2 * B * m - 1) : ℕ) : ℚ) := by exact_mod_cast hM_pos
    rw [div_le_div_iff₀ hM_q hK_pos, one_mul, mul_comm]
    exact_mod_cast hcnt
  refine ⟨le_trans hshell hfrac, ?_⟩
  intro n hn hfail
  exact hkor.2 n (Finset.mem_Ico.mp hn).2 hfail

section
open Classical

/-- Tao's (2019) Logarithmic-Density Almost-Bounded Orbits Statement:
    for every function `f(n) → +∞`, the set `{n ≥ 1 : inf_k T^k(n) > f(n)}` has
    asymptotic logarithmic density `0`. -/
def TaoAlmostBoundedOrbits : Prop :=
  ∀ f : ℕ → ℕ, Filter.Tendsto f Filter.atTop Filter.atTop →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (logWeight (fun n => ¬ ∃ k, iterCollatz k n ≤ f n) N : ℝ) ≤ ε * (harmonic N : ℝ)

/-- Sanity verification: the unconditional `CollatzConjecture` implies `TaoAlmostBoundedOrbits`. -/
theorem collatz_implies_tao_almost_bounded (hC : CollatzConjecture) :
    TaoAlmostBoundedOrbits := by
  intro f hf ε hε
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf 1)
  have hlw_bd : ∀ N : ℕ,
      logWeight (fun n => ¬ ∃ k, iterCollatz k n ≤ f n) N ≤ harmonic M₀ := by
    intro N
    have hsub :
        logWeight (fun n => ¬ ∃ k, iterCollatz k n ≤ f n) N ≤ logWeight (fun _ => True) M₀ := by
      unfold logWeight
      have hterm : ∀ i : ℕ, M₀ ≤ i →
          (if (¬ ∃ k, iterCollatz k (i + 1) ≤ f (i + 1)) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) = 0 := by
        intro i hi
        have hf1 : 1 ≤ f (i + 1) := hM₀ (i + 1) (by omega)
        obtain ⟨k, hk⟩ := hC (i + 1) (by omega)
        have hex : ∃ k, iterCollatz k (i + 1) ≤ f (i + 1) := ⟨k, by rw [hk]; exact hf1⟩
        simp [hex]
      rcases Nat.le_total N M₀ with hNM | hMN
      · calc
          ∑ i ∈ Finset.range N,
              (if ¬ ∃ k, iterCollatz k (i + 1) ≤ f (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0)
              ≤ ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℚ)⁻¹ := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases h : ¬ ∃ k, iterCollatz k (i + 1) ≤ f (i + 1)
                · simp only [h]; exact le_rfl
                · simp only [h]; positivity
          _ ≤ ∑ i ∈ Finset.range M₀, ((i + 1 : ℕ) : ℚ)⁻¹ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) ?_
                intro _ _ _; positivity
          _ = ∑ i ∈ Finset.range M₀, if True then ((i + 1 : ℕ) : ℚ)⁻¹ else 0 := by
                refine Finset.sum_congr rfl fun _ _ => by simp
      · have hsplit : N = M₀ + (N - M₀) := by omega
        calc
          ∑ i ∈ Finset.range N,
              (if ¬ ∃ k, iterCollatz k (i + 1) ≤ f (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0)
              = (∑ i ∈ Finset.range M₀,
                  if ¬ ∃ k, iterCollatz k (i + 1) ≤ f (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) +
                ∑ j ∈ Finset.range (N - M₀),
                  if ¬ ∃ k, iterCollatz k (M₀ + j + 1) ≤ f (M₀ + j + 1) then
                    ((M₀ + j + 1 : ℕ) : ℚ)⁻¹
                  else 0 := by
                conv_lhs => rw [hsplit, Finset.sum_range_add]
          _ = (∑ i ∈ Finset.range M₀,
                  if ¬ ∃ k, iterCollatz k (i + 1) ≤ f (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) + 0 := by
                congr 1
                refine Finset.sum_eq_zero fun j _ => ?_
                exact hterm (M₀ + j) (by omega)
          _ ≤ ∑ i ∈ Finset.range M₀, if True then ((i + 1 : ℕ) : ℚ)⁻¹ else 0 := by
                rw [add_zero]
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases h : ¬ ∃ k, iterCollatz k (i + 1) ≤ f (i + 1)
                · simp only [h]; exact le_rfl
                · simp only [h]; positivity
    simpa [logWeight_true] using hsub
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp tendsto_harmonic_atTop ((harmonic M₀ : ℝ) / ε))
  refine ⟨N₀, fun N hN => ?_⟩
  have hlw_real : (logWeight (fun n => ¬ ∃ k, iterCollatz k n ≤ f n) N : ℝ) ≤ (harmonic M₀ : ℝ) := by
    exact_mod_cast hlw_bd N
  have hhm : (harmonic M₀ : ℝ) / ε ≤ (harmonic N : ℝ) := hN₀ N hN
  have hmul : (harmonic M₀ : ℝ) ≤ ε * (harmonic N : ℝ) := by
    calc
      (harmonic M₀ : ℝ) = ε * ((harmonic M₀ : ℝ) / ε) := by field_simp
      _ ≤ ε * (harmonic N : ℝ) := mul_le_mul_of_nonneg_left hhm (le_of_lt hε)
  exact le_trans hlw_real hmul

end

end

end CollatzSynthesis

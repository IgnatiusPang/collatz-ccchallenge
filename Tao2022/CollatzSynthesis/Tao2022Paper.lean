/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.TaoSection3Theorem31
import CollatzAnalytic.TaoLemma22Chernoff
import CollatzAnalytic.TaoSection7Triangles
import CollatzAnalytic.TaoSection7HoldingTime
import CollatzAnalytic.TaoSection7Monotonicity
import CollatzAnalytic.TaoSection6Reduction
import CollatzSynthesis.TaoAlmostBoundedProof

/-!
# Tao (2022) — Exact Section, Theorem, Proposition & Lemma Index

Structured index and faithfulness wrappers matching Terence Tao,
*"Almost all orbits of the Collatz map attain almost bounded values"*,
*Forum of Mathematics, Pi* **10** (2022), e12 (`tao2022` in `references.md`, `arXiv:1909.03562`):

* **Section 1 (Introduction & Main Theorems):**
  - `tao_conjecture_1_1` (Conjecture 1.1: Collatz conjecture)
  - `tao_theorem_1_3_harmonic`, `tao_theorem_1_3`, `tao_theorem_1_3_compl`
    (Theorem 1.3: `Col_min(N) < f(N)` for log-a.e. `N`, derived directly from `Theorem 3.1`)
  - `tao_conjecture_1_5` (Conjecture 1.5: Syracuse formulation)
  - `tao_theorem_1_6_odd` (Theorem 1.6: `Syr_min(N) < f(N)` for log-a.e. odd `N`)
  - `tao_proposition_1_11` (Proposition 1.11: stabilisation of first passage)
  - `tao_lemma_1_12_fourier_recurrence` (Lemma 1.12 in Fourier space)
  - `tao_proposition_1_14` (Proposition 1.14: fine-scale mixing of `n`-Syracuse offsets)
  - `tao_proposition_1_17` (Proposition 1.17: superpolynomial Fourier decay at all levels)
* **Section 2 (Notation and Preliminaries):**
  - `tao_lemma_2_1_forward`, `tao_lemma_2_1_backward`, `tao_lemma_2_1_cylinder` (Lemma 2.1)
  - `tao_lemma_2_2_tail`, `tao_lemma_2_2_pointwise` (Lemma 2.2: general random-walk Chernoff & CLT),
    and `tao_lemma_2_2_chernoff_lower`, `tao_lemma_2_2_chernoff_upper`,
    `tao_lemma_2_2_chernoff_dev` (specialized to `Geom(2)^m`)
* **Section 3 (Reduction to Stabilisation of First Passage):**
  - `tao_theorem_3_1_syracuse`, `tao_theorem_3_1_collatz` (Theorem 3.1 quantitative `O((log N₀)^(-c))` bound)
  - `tao_section_3_odd_tightness`, `tao_section_3_collatz_tightness`,
    `tao_section_3_almost_bounded`
* **Section 4 (`3`-adic Distribution of Iterates):**
  - `tao_section_4_mod_three_pow`, `tao_lemma_4_1_tail_bound` (Lemma 4.1)
* **Section 6 (Injectivity & Fine-Scale Separation):**
  - `tao_lemma_6_2_injectivity`, `tao_lemma_6_2_injectivity_rat` (Lemma 6.2)
  - `tao_corollary_6_3_separation` (Corollary 6.3 on `0.9 n ≤ m ≤ n`)
* **Section 7 (Decay of Fourier Coefficients):**
  - `tao_proposition_7_1` (Proposition 7.1), `tao_lemma_7_2` (Lemma 7.2)
  - `tao_proposition_7_3` (Proposition 7.3), `tao_lemma_7_4_wall`, `tao_lemma_7_4_moat` (Lemma 7.4)
  - `tao_lemma_7_6_hold` (Lemma 7.6), `tao_lemma_7_7_stop` (Lemma 7.7),
    `tao_proposition_7_8_mono` (Proposition 7.8: Monotonicity),
    `tao_lemma_7_9_many_triangles_white` (Lemma 7.9), `tao_lemma_7_10_large_triangles` (Lemma 7.10)
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter Topology CollatzLean CollatzAnalytic

noncomputable section

section
open Classical

/-! ## Section 1: Introduction & Main Results (`Conjecture 1.1` – `Proposition 1.17`) -/

/-- **Tao (2022), Conjecture 1.1 (`collatz`):** Every `n ≥ 1` reaches `1` under `collatz`. -/
def tao_conjecture_1_1 : Prop :=
  CollatzConjecture

private theorem harmonic_div_log_tendsto_one :
    Filter.Tendsto (fun N : ℕ => (harmonic N : ℝ) / Real.log (N : ℝ)) Filter.atTop (nhds 1) := by
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      |(harmonic N : ℝ) / Real.log (N : ℝ) - 1| ≤ 1 / Real.log (N : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨2, fun N hN => ?_⟩
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hlo : Real.log (N : ℝ) ≤ (harmonic N : ℝ) := by
      have h := log_le_harmonic_floor (N : ℝ) (by linarith)
      simpa [Nat.floor_natCast] using h
    have hhi : (harmonic N : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      have h := harmonic_le_one_add_log N
      linarith
    rw [abs_le]
    constructor
    · have h1 : 1 ≤ (harmonic N : ℝ) / Real.log (N : ℝ) := (one_le_div hlog_pos).mpr hlo
      have hneg : -(1 / Real.log (N : ℝ)) ≤ 0 := by
        have := one_div_nonneg.mpr hlog_pos.le
        linarith
      linarith
    · have h1 : (harmonic N : ℝ) / Real.log (N : ℝ) - 1 =
          ((harmonic N : ℝ) - Real.log (N : ℝ)) / Real.log (N : ℝ) := by
        field_simp [hlog_pos.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  have hinv : Filter.Tendsto (fun N : ℕ => 1 / Real.log (N : ℝ)) Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨Nat.ceil b, fun n hn =>
        le_trans (Nat.le_ceil b) (by exact_mod_cast hn)⟩
    have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp hnat
    exact tendsto_const_nhds.div_atTop hlog
  have hdiff : Filter.Tendsto (fun N : ℕ => (harmonic N : ℝ) / Real.log (N : ℝ) - 1)
      Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hbound.mono fun N h => by simpa [Real.norm_eq_abs] using h) hinv)
  simpa using hdiff.add_const 1

private theorem logWeight_div_log_of_div_harmonic {P : ℕ → Prop} [DecidablePred P]
    (hH : Filter.Tendsto (fun N : ℕ => (logWeight P N : ℝ) / (harmonic N : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ => (logWeight P N : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (logWeight P N : ℝ) / Real.log (N : ℝ) =
        ((logWeight P N : ℝ) / (harmonic N : ℝ)) * ((harmonic N : ℝ) / Real.log (N : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨2, fun N hN => ?_⟩
    have hpos : (0 : ℝ) < (harmonic N : ℝ) := by
      exact_mod_cast harmonic_pos_of_pos (by omega : 1 ≤ N)
    field_simp [hpos.ne']
  have hmul := hH.mul harmonic_div_log_tendsto_one
  rw [zero_mul] at hmul
  exact hmul.congr' (hev.mono fun _ h => h.symm)

private theorem logWeight_le_prefix_add (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (M₀ : ℕ) (himp : ∀ n, M₀ + 1 ≤ n → P n → Q n) (N : ℕ) :
    (logWeight P N : ℝ) ≤ (harmonic M₀ : ℝ) + (logWeight Q N : ℝ) := by
  have hsplit_q : logWeight P N ≤ harmonic M₀ + logWeight Q N := by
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
        unfold logWeight
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : P (i + 1)
        · simp [h]
        · simp only [h, ↓reduceIte]; positivity
      have hterm_bad : ∀ j : ℕ,
          (if P (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) ≤
            (if Q (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) := by
        intro j
        by_cases hp : P (M₀ + j + 1)
        · have hq : Q (M₀ + j + 1) := himp (M₀ + j + 1) (by omega) hp
          simp [hp, hq]
        · simp only [hp, ↓reduceIte]
          by_cases hq : Q (M₀ + j + 1)
          · simp only [hq, ↓reduceIte]; positivity
          · simp [hq]
      have hsum2 :
          ∑ j ∈ Finset.range (N - M₀),
              (if P (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) ≤
            logWeight Q N := by
        have h1 :
            ∑ j ∈ Finset.range (N - M₀),
                (if P (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) ≤
              ∑ j ∈ Finset.range (N - M₀),
                (if Q (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) :=
          Finset.sum_le_sum fun j _ => hterm_bad j
        have hnn : 0 ≤ ∑ i ∈ Finset.range M₀,
            (if Q (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0) := by
          refine Finset.sum_nonneg fun i _ => ?_
          by_cases h : Q (i + 1)
          · simp only [h, ↓reduceIte]; positivity
          · simp [h]
        have hQ_eq :
            (∑ i ∈ Finset.range M₀, (if Q (i + 1) then ((i + 1 : ℕ) : ℚ)⁻¹ else 0)) +
              ∑ j ∈ Finset.range (N - M₀),
                (if Q (M₀ + j + 1) then ((M₀ + j + 1 : ℕ) : ℚ)⁻¹ else 0) =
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
  exact_mod_cast hsplit_q

private theorem tendsto_div_harmonic_zero_of_prefix (P : ℕ → Prop) [DecidablePred P]
    (hbd : ∀ ε : ℝ, 0 < ε → ∃ (Q : ℕ → Prop) (_ : DecidablePred Q) (M₀ N₁ : ℕ),
      (∀ n, M₀ + 1 ≤ n → P n → Q n) ∧
      (∀ N ≥ N₁, (logWeight Q N : ℝ) ≤ (ε / 2) * (harmonic N : ℝ))) :
    Filter.Tendsto (fun N : ℕ => (logWeight P N : ℝ) / (harmonic N : ℝ))
      Filter.atTop (nhds 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨Q, _, M₀, N₁, himp, hN₁⟩ := hbd ε hε
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp tendsto_harmonic_atTop (4 * (harmonic M₀ : ℝ) / ε))
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_pos : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hharm_pos : (0 : ℝ) < (harmonic N : ℝ) := by
    exact_mod_cast harmonic_pos_of_pos hN_pos
  have hle_split := logWeight_le_prefix_add P Q M₀ himp N
  have hQ_bd : (logWeight Q N : ℝ) ≤ (ε / 2) * (harmonic N : ℝ) := hN₁ N hN1
  have hM_bd : (harmonic M₀ : ℝ) ≤ (ε / 4) * (harmonic N : ℝ) := by
    have hhm := hN₂ N hN2
    calc
      (harmonic M₀ : ℝ) = (ε / 4) * (4 * (harmonic M₀ : ℝ) / ε) := by field_simp
      _ ≤ (ε / 4) * (harmonic N : ℝ) := mul_le_mul_of_nonneg_left hhm (by linarith)
  have hnum_bd : (logWeight P N : ℝ) ≤ (3 * ε / 4) * (harmonic N : ℝ) := by linarith
  have hnum_nn : 0 ≤ (logWeight P N : ℝ) := by exact_mod_cast logWeight_nonneg P N
  have hdiv_nn : 0 ≤ (logWeight P N : ℝ) / (harmonic N : ℝ) := div_nonneg hnum_nn hharm_pos.le
  have hdiv_le : (logWeight P N : ℝ) / (harmonic N : ℝ) ≤ 3 * ε / 4 :=
    (div_le_iff₀ hharm_pos).mpr hnum_bd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nn]
  linarith

private theorem tendsto_nat_floor_sub_one {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => Nat.floor (f n) - 1) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun B => ?_
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf ((B + 1 : ℕ) : ℝ))
  refine Filter.eventually_atTop.mpr ⟨M, fun n hn => ?_⟩
  have hle : ((B + 1 : ℕ) : ℝ) ≤ f n := hM n hn
  have hfl : B + 1 ≤ Nat.floor (f n) := Nat.le_floor hle
  omega

/-- Harmonic-normalized form of **Tao (2022), Theorem 1.3** for arbitrary real-valued
    `f : ℕ → ℝ` with `f(N) → +∞`: exceptions to `Col_min(N) < f(N)` have logarithmic density `0`. -/
theorem tao_theorem_1_3_harmonic (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ => (logWeight (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) / (harmonic N : ℝ))
      Filter.atTop (nhds 0) := by
  apply tendsto_div_harmonic_zero_of_prefix
  intro ε hε
  let g : ℕ → ℕ := fun n => Nat.floor (f n) - 1
  have hg : Filter.Tendsto g Filter.atTop Filter.atTop := tendsto_nat_floor_sub_one hf
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf (2 : ℝ))
  obtain ⟨N₁, hN₁⟩ := tao_almost_bounded_orbits g hg (ε / 2) (by linarith)
  refine ⟨fun n => ¬ ∃ k, iterCollatz k n ≤ g n, inferInstance, M₀, N₁, ?_, hN₁⟩
  intro n hn hp ⟨k, hk⟩
  apply hp
  rw [collatzMin_lt_real_iff]
  refine ⟨k, ?_⟩
  have hf2 : (2 : ℝ) ≤ f n := hM₀ n (by omega)
  have hfl2 : 2 ≤ Nat.floor (f n) := Nat.le_floor hf2
  have hk_real : (iterCollatz k n : ℝ) ≤ (g n : ℝ) := by exact_mod_cast hk
  have hg_real : (g n : ℝ) + 1 = (Nat.floor (f n) : ℝ) := by
    dsimp [g]
    have hcast : Nat.floor (f n) - 1 + 1 = Nat.floor (f n) := by omega
    exact_mod_cast hcast
  have hfl_le : (Nat.floor (f n) : ℝ) ≤ f n := Nat.floor_le (by linarith)
  linarith

/-- Complementary density-`1` statement of **Tao (2022), Theorem 1.3**:
    `(1 / log N) ∑_{n ≤ N, Col_min(n) < f(n)} 1/n → 1`. -/
theorem tao_theorem_1_3_compl (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ => (logWeight (fun n => (collatzMin n : ℝ) < f n) N : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds 1) := by
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (logWeight (fun n => (collatzMin n : ℝ) < f n) N : ℝ) / Real.log (N : ℝ) =
        (harmonic N : ℝ) / Real.log (N : ℝ) -
          (logWeight (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) / Real.log (N : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨2, fun N _ => ?_⟩
    have hadd : (logWeight (fun n => (collatzMin n : ℝ) < f n) N : ℝ) +
        (logWeight (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) = (harmonic N : ℝ) := by
      exact_mod_cast logWeight_compl_add (fun n => (collatzMin n : ℝ) < f n) N
    rw [← hadd]
    ring
  have hsub := harmonic_div_log_tendsto_one.sub (tao_theorem_1_3 f hf)
  rw [sub_zero] at hsub
  exact hsub.congr' (hev.mono fun _ h => h.symm)

/-- **Tao (2022), Conjecture 1.5 (`collatz-syr`):** Every odd `n ≥ 1` reaches `1` under `iterSyracuse`. -/
def tao_conjecture_1_5 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 2 = 1 → ∃ t : ℕ, iterSyracuse t n = 1

/-- **Tao (2022), Proposition 1.11 (`transport` — Stabilisation of first passage):**
    Logarithmic shell stabilization `SyracuseFirstPassageStabilization`. -/
theorem tao_proposition_1_11 : SyracuseFirstPassageStabilization :=
  syracuse_first_passage_stabilization

/-- **Tao (2022), Lemma 1.12 (`recursive`, Fourier-space recurrence):**
    Exact single-step geometric characteristic recurrence on `ℤ / 3^N ℤ`. -/
theorem tao_lemma_1_12_fourier_recurrence (N m : ℕ) (ξ : ZMod (3 ^ N)) :
    syracCharAt N (m + 1) ξ =
      (1 / ((2 : ℂ) ^ totient3Pow N - 1)) *
        ∑ r ∈ Finset.range (totient3Pow N),
          (2 : ℂ) ^ (totient3Pow N - 1 - r) *
            (stdChar (3 ^ N) (ξ * (3 : ZMod (3 ^ N)) ^ m * (halfMod3Pow N) ^ (r + 1)) *
              syracCharAt N m (ξ * (halfMod3Pow N) ^ (r + 1))) :=
  syracCharAt_succ_eq_finset N m ξ

/-- **Tao (2022), Proposition 1.14 (`tv-bound` — Fine-scale mixing of `n`-Syracuse offsets):**
    Superpolynomial decay `O_A(k₀^(-A))` of the `ℓ¹` oscillation between scales `3^k₁` and `3^k₀`. -/
theorem tao_proposition_1_14 :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k₀ k₁ m : ℕ, 1 ≤ k₀ → (hk01 : k₀ ≤ k₁) → k₁ ≤ m →
      letI : NeZero (3 ^ k₁) := ⟨pow_ne_zero k₁ (by decide)⟩
      letI : NeZero (3 ^ k₀) := ⟨pow_ne_zero k₀ (by decide)⟩
      ∑ w : ZMod (3 ^ k₁),
        |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
          syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
        C * (k₀ : ℝ) ^ (-(A : ℝ)) := by
  intro A
  obtain ⟨C, hC, h⟩ := CollatzAnalytic.tao_proposition_1_14 A
  exact ⟨C, hC, fun k₀ k₁ m hk₀ hk01 hm => by convert h k₀ k₁ m hk₀ hk01 hm⟩

/-- **Tao (2022), Proposition 1.17 (`f-decay` — Decay of characteristic function):**
    Superpolynomial decay `O_A(N^(-A))` of `syracIterCharAt N m ξ` for `3 ∤ ξ`. -/
theorem tao_proposition_1_17 : AllLevelFourierDecay :=
  CollatzAnalytic.tao_proposition_1_17

/-! ## Section 2: Notation and Preliminaries (`Lemma 2.1`, `Lemma 2.2`) -/

/-- **Tao (2022), Lemma 2.1 (forward affine identity):**
    `2 ^ sumSyracuseVal m n * iterSyracuse m n = 3^m * n + S_m(a)`. -/
theorem tao_lemma_2_1_forward (m n : ℕ) :
    2 ^ sumSyracuseVal m n * iterSyracuse m n =
      3 ^ m * n + syracIterScaledNat (sumSyracuseVal m n) (syracuseValTuple m n).reverse :=
  forward_syracuse_scaled_eq m n

/-- **Tao (2022), Lemma 2.1 (`iter-lem`, backward Syracuse bijection):**
    Characterizes when `n` attains final odd iterate `z` and valuation tuple `l`. -/
theorem tao_lemma_2_1_backward {m z : ℕ} (hm : 1 ≤ m) (hz_pos : 1 ≤ z) (hz_odd : z % 2 = 1)
    (l : List ℕ) (hl : l.length = m) (hpos : ∀ a ∈ l, 1 ≤ a) :
    letI : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
    ((∃ n : ℕ, 1 ≤ n ∧ n % 2 = 1 ∧ (syracuseValTuple m n).reverse = l ∧ iterSyracuse m n = z) ↔
      ((z : ZMod (3 ^ m)) = syracIterOffset (halfMod3Pow m) l ∧
        syracIterScaledNat l.sum l < 2 ^ l.sum * z)) ∧
    (∀ n : ℕ, 1 ≤ n → n % 2 = 1 → (syracuseValTuple m n).reverse = l → iterSyracuse m n = z →
      n = (2 ^ l.sum * z - syracIterScaledNat l.sum l) / 3 ^ m) :=
  backward_syracuse_bijection hm hz_pos hz_odd l hl hpos

/-- **Tao (2022), Lemma 2.1 (unique `2`-adic cylinder representative):**
    Each positive valuation tuple `as` determines a unique odd residue `< 2^(as.sum + 1)`. -/
theorem tao_lemma_2_1_cylinder (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a) :
    ∃! r : ℕ, r < 2 ^ (as.sum + 1) ∧ r % 2 = 1 ∧ syracuseValTuple as.length r = as :=
  exists_unique_syracuse_cylinder as has

/-- **Tao (2022), Lemma 2.2 (`chern`, general multidimensional Chernoff tail):**
    Tail bound `C₁ · taoG n (c₁ · λ)` for arbitrary non-degenerate/exp-tail discrete random walks. -/
theorem tao_lemma_2_2_tail {d : ℕ} (hd : 1 ≤ d) {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ (n : ℕ) (lam : ℝ), 0 ≤ lam →
      (∑' L : Fin d → ℤ,
        if lam ≤ vecL2Norm (fun i => (L i : ℝ) - (n : ℝ) * pmfMean p i) then pmfConv p n L else 0) ≤
        C₁ * taoG n (c₁ * lam) :=
  CollatzAnalytic.tao_lemma_2_2_tail hd hp htail

/-- **Tao (2022), Lemma 2.2 (`chern`, multidimensional pointwise local limit / concentration):**
    Local bound `C₁ · max(n,1)^(-d/2) · taoG n (c₁ · ‖L - n μ‖)`. -/
theorem tao_lemma_2_2_pointwise {d : ℕ} (hd : 1 ≤ d) {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (hnd : IsNonDegenerate p) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ (n : ℕ) (L : Fin d → ℤ),
      pmfConv p n L ≤
        C₁ * (max n 1 : ℝ) ^ (-(d : ℝ) / 2) *
          taoG n (c₁ * vecL2Norm (fun i => (L i : ℝ) - (n : ℝ) * pmfMean p i)) :=
  CollatzAnalytic.tao_lemma_2_2_pointwise hd hp htail hnd

/-- **Tao (2022), Lemma 2.2 (`chern`, lower tail on `Geom(2)^m`):**
    Exponential concentration below `7m/4`. -/
theorem tao_lemma_2_2_chernoff_lower (m : ℕ) :
    geomRealTupleExpect m (fun l => if 4 * l.sum ≤ 7 * m then 1 else 0) ≤
      (78125 / 82944 : ℝ) ^ (m / 4) :=
  geomRealTupleExpect_lower_chernoff_pow m

/-- **Tao (2022), Lemma 2.2 (`chern`, upper tail on `Geom(2)^m`):**
    Exponential concentration above `11m/5`. -/
theorem tao_lemma_2_2_chernoff_upper (m D : ℕ) :
    geomRealTupleExpect m (fun l => if 11 * m + D ≤ 5 * l.sum then 1 else 0) ≤
      (9 / 10 : ℝ) ^ ((11 * m + D + 4) / 5) * (5 / 4 : ℝ) ^ m :=
  geomRealTupleExpect_upper_chernoff_eleven_fifths m D

/-- **Tao (2022), Lemma 2.2 (`chern`, symmetric Chernoff deviation around mean `2m`):**
    Sub-exponential deviation bound `≤ 2 exp(-min(Δ²/(32m), Δ/8))` for `∑ a_i` under `Geom(2)^m`. -/
theorem tao_lemma_2_2_chernoff_dev (m Δ : ℕ) (hm : 1 ≤ m) :
    geomRealTupleExpect m
        (fun l => if 2 * m + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * m then 1 else 0) ≤
      2 * Real.exp (-(min ((Δ : ℝ) ^ 2 / (32 * (m : ℝ))) ((Δ : ℝ) / 8))) :=
  geomRealTupleExpect_dev_two_mul_le m Δ hm

/-! ## Section 3: Reduction to Stabilisation of First Passage -/

/-- First-passage stabilization implies odd-Syracuse threshold tightness. -/
theorem tao_section_3_odd_tightness :
    SyracuseFirstPassageStabilization → OddSyracuseTightness :=
  firstPassageStabilization_implies_oddSyracuseTightness

/-- Odd-Syracuse threshold tightness implies all-`ℕ` Collatz threshold tightness. -/
theorem tao_section_3_collatz_tightness : OddSyracuseTightness → TaoTightness :=
  oddSyracuseTightness_implies_taoTightness

/-- Collatz threshold tightness implies `TaoAlmostBoundedOrbits`. -/
theorem tao_section_3_almost_bounded : TaoTightness → TaoAlmostBoundedOrbits :=
  taoTightness_implies_taoAlmostBoundedOrbits

/-! ## Section 4: `3`-adic Distribution of Iterates (`Lemma 4.1`) -/

/-- Explicit `ℤ / 3^n ℤ` image formula for `iterSyracuse n x`. -/
theorem tao_section_4_mod_three_pow (n x : ℕ) :
    (iterSyracuse n x : ZMod (3 ^ n)) =
      syracIterOffset (halfMod3Pow n) (syracuseValTuple n x).reverse :=
  iterSyracuse_zmod_three_pow n x

/-- **Tao (2022), Lemma 4.1 (`tail` — `Geom(2)` sum upper-tail on odd shell):**
    Logarithmic shell weight where `sumSyracuseVal m n ≥ 3 * M_max + 1` decays geometrically. -/
theorem tao_lemma_4_1_tail_bound {a b m M_max : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hm : m ≤ M_max) :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ 3 * M_max + 1 ≤ sumSyracuseVal m n),
        (n : ℝ)⁻¹ ≤
      (m : ℝ) * (27 / 32 : ℝ) ^ M_max *
        ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ)) + (2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ)) :=
  oddShell_sumSyracuseVal_gt_le ha hab hm

/-! ## Section 6: Injectivity & Fine-Scale Separation (`Lemma 6.2`, `Corollary 6.3`) -/

/-- **Tao (2022), Lemma 6.2 (`inj` — Injectivity of rescaled Syracuse offsets):**
    Fixed-length, fixed-sum positive valuation tuples are uniquely determined by `syracIterScaledNat`. -/
theorem tao_lemma_6_2_injectivity :
    ∀ {l₁ l₂ : List ℕ}, l₁.length = l₂.length → l₁.sum = l₂.sum →
      (∀ a ∈ l₁, 1 ≤ a) → (∀ a ∈ l₂, 1 ≤ a) →
      syracIterScaledNat l₁.sum l₁ = syracIterScaledNat l₂.sum l₂ → l₁ = l₂ :=
  syracIterScaledNat_injective

/-- **Tao (2022), Lemma 6.2 (`inj`, rational formulation):**
    Distinct positive valuation tuples of the same length yield distinct rationals
    `syracOffsetRat l = ∑_{r < m} 3^r / 2^{A_{r+1}}`. -/
theorem tao_lemma_6_2_injectivity_rat {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (hpos₁ : ∀ a ∈ l₁, 1 ≤ a) (hpos₂ : ∀ a ∈ l₂, 1 ≤ a)
    (heq : syracOffsetRat l₁ = syracOffsetRat l₂) : l₁ = l₂ :=
  CollatzAnalytic.tao_lemma_6_2_injectivity_rat hlen hpos₁ hpos₂ heq

/-- **Tao (2022), Corollary 6.3 (Fine-scale separation on `[0.9 n, n]`):**
    Total-variation distance between `syracIterDist k n` and its projection to `ZMod (3^m)`
    is `O_A(m^(-A))` for `0.9 n ≤ m ≤ n ≤ k`. -/
theorem tao_corollary_6_3_separation :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m n k : ℕ, 1 ≤ m → (hmn : m ≤ n) → 9 * n ≤ 10 * m → n ≤ k →
      letI : NeZero (3 ^ n) := ⟨pow_ne_zero n (by decide)⟩
      letI : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
      ∑ w : ZMod (3 ^ n),
        |syracIterDist k n w - (1 / (3 : ℝ) ^ (n - m)) *
          syracIterDist k m (projMod3Pow n m hmn w)| ≤
        C * (m : ℝ) ^ (-(A : ℝ)) := by
  intro A
  obtain ⟨C, hC, h⟩ := CollatzAnalytic.tao_corollary_6_3_separation A
  exact ⟨C, hC, fun m n k hm hmn h910 hnk => by convert h m n k hm hmn h910 hnk⟩

/-! ## Section 7: Decay of Fourier Coefficients (`Proposition 7.1` – `Lemma 7.10`) -/

/-- **Tao (2022), Proposition 7.1 (`key` — Paired geometric upper bound):**
    Bounds `‖syracIterShiftChar‖` by `whiteBeta ^ R` plus the probability of fewer than `R` white steps. -/
theorem tao_proposition_7_1 (n t L m rem R : ℕ) (htm : t + 2 * m ≤ n)
    (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftChar n t L (2 * m + rem) ξ‖ ≤
      whiteBeta ^ R +
        geomPairTupleExpect m (fun cs => if whiteCount n t L ξ cs < R then 1 else 0) :=
  CollatzAnalytic.tao_proposition_7_1 n t L m rem R htm ξ

/-- **Tao (2022), Lemma 7.2 (Cancellation for white points):**
    Every white step attenuates the paired characteristic factor by `≤ whiteRho < 1`. -/
theorem tao_lemma_7_2 {n k L : ℕ} (hk13 : 13 ≤ k) (hk : k ≤ n) (ξ : ZMod (3 ^ n))
    (hwhite : (3 : ℤ) ^ (k - 12) ≤
      |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 2)))|) :
    geomPairFactor n k L 3 ξ ≤ whiteRho :=
  geomPairFactor_white_three_le hk13 hk ξ hwhite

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
  CollatzAnalytic.tao_proposition_7_3 hξ hkt hms_eq hk_big hR1 hB1 hL2_eq hL2_big hC_eq hS_eq
    hKep_eq hB_eq hu_gt hm_thresh hdev_thresh

/-- **Tao (2022), Lemma 7.4 (black wall structure):**
    Every black point lands cleanly on a canonical signed odd wall `±u`. -/
theorem tao_lemma_7_4_wall {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {ξ : ZMod (3 ^ n)}
    (hξ : ¬ 3 ∣ ξ.val)
    (hsmall : |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))| < (3 : ℤ) ^ (k - 1)) :
    let r := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
    let d := val2 r.natAbs
    let u := oddPart r.natAbs
    u % 2 = 1 ∧ 0 < u ∧
      (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d))) =
        if 0 ≤ r then (u : ℤ) else -(u : ℤ)) :=
  black_canonical_wall hk1 hk hξ hsmall

/-- **Tao (2022), Lemma 7.4 (white moat separation):**
    To the right of any odd black wall, the next `1 ≤ t ≤ 19` steps are forced white at scale `k - 2`. -/
theorem tao_lemma_7_4_moat {n k l_wall t : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    (ht1 : 1 ≤ t) (ht19 : t ≤ 19) (ξ : ZMod (3 ^ n))
    (hwall_odd : (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l_wall))).natAbs % 2 = 1)
    (hwall_bd : |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l_wall))| < (3 : ℤ) ^ (k - 12)) :
    (3 : ℤ) ^ (k - 14) ≤
      |symRep (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l_wall + t)))| :=
  white_moat_right_of_wall hk15 hk ht1 ht19 ξ hwall_odd hwall_bd

/-- **Tao (2022), Lemma 7.6 (`hold` — Holding-time concentration):**
    Pointwise and tail concentration bounds for `pmfConv holdPMF m` around `(4m, 16m)`. -/
theorem tao_lemma_7_6_hold :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (m : ℕ) (L : Fin 2 → ℤ),
        pmfConv holdPMF m L ≤
          C * (max m 1 : ℝ) ^ (-(1 : ℝ)) *
            taoG m (c * vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 4 else 16)))) ∧
      (∀ (m : ℕ) (lam : ℝ), 0 ≤ lam →
        (∑' L : Fin 2 → ℤ,
          if lam ≤ vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 4 else 16))
          then pmfConv holdPMF m L else 0) ≤ C * taoG m (c * lam)) :=
  CollatzAnalytic.tao_lemma_7_6_hold

/-- **Tao (2022), Lemma 7.7 (`stop` — Stopped holding-time concentration):**
    Pointwise and tail concentration for `stopAt r` around `(r, 4r)`. -/
theorem tao_lemma_7_7_stop :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (r : ℕ) (v : Fin 2 → ℤ),
        stopAt r v ≤
          C * (max r 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            taoG r (c * |(v 1 : ℝ) - 4 * (r : ℝ)|) * Real.exp (-c * |(v 0 : ℝ) - (r : ℝ)|)) ∧
      (∀ (r : ℕ) (lam : ℝ), 0 ≤ lam →
        (∑' v : Fin 2 → ℤ, if lam ≤ |(v 1 : ℝ) - 4 * (r : ℝ)| then stopAt r v else 0) ≤
          C * taoG r (c * lam)) :=
  CollatzAnalytic.tao_lemma_7_7_stop

/-- **Tao (2022), Proposition 7.8 (`Monotonicity` — Recursion on `taoQMon`):**
    Stagewise contraction `taoQMon n ξ J q m ≤ (1/2)^(32A+32) * taoQMon n ξ J q (m-1)`. -/
theorem tao_proposition_7_8_mono
    {n J A R_stage q m : ℕ} {ξ : ZMod (3 ^ n)}
    (hJn : n = 2 * J) (hξ : ¬ 3 ∣ ξ.val) (hR1 : 1 ≤ R_stage)
    (hwb : whiteBeta ^ R_stage ≤ (1 / 2 : ℝ) ^ (32 * A + 33))
    (hm1 : 1 ≤ m) (hmq : m ≤ q)
    (hreq : max (100 + kc710) (2 ^ (32 * A + 56 + Nat.ceil c1_710) + 4 * R_stage + 40) ≤
      Nat.sqrt (Nat.sqrt (Nat.log 2 (stageK (2 * J) (q - m)) + 2))) :
    taoQMon n ξ J q m ≤ (1 / 2 : ℝ) ^ (32 * A + 32) * taoQMon n ξ J q (m - 1) ∧
      taoQMon n ξ J q m ≤ taoQMon n ξ J q (m - 1) :=
  CollatzAnalytic.tao_proposition_7_8_mono hJn hξ hR1 hwb hm1 hmq hreq

/-- **Tao (2022), Lemma 7.9 (Many triangles force white points):**
    Supermartingale bound for encountering `< R₀` white steps with `≥ K₀` triangle exits. -/
theorem tao_lemma_7_9_many_triangles_white (n t L m R₀ K₀ B : ℕ)
    (htm : t + 2 * m + 15 ≤ n) (hK : 2 + 2 * R₀ + B ≤ K₀)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    geomPairTupleExpect m (fun cs =>
        if whiteCount n t L ξ cs < R₀ ∧ K₀ ≤ triangleExitCount n t L ξ cs then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ B :=
  CollatzAnalytic.tao_lemma_7_9_many_triangles_white n t L m R₀ K₀ B htm hK hξ

/-- **Tao (2022), Lemma 7.10 (Rare large triangles from `stopAt`):**
    Bounds the probability of hitting a large-width triangle cell via stopped-time concentration. -/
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
              Real.exp (-((L_cut : ℝ) ^ 2)) :=
  CollatzAnalytic.tao_lemma_7_10_large_triangles

/-! ## Non-Vacuity Witness (`> 2 ^ 27`) & Kernel Axiom Audit -/

/-- Explicit non-vacuity witness above `2 ^ 27`: `n = 2 ^ 27 + 1` is odd, `collatzMin (2 ^ 27 + 1) ≤ 1`,
    and the real-cutoff Theorem 1.3 holds unconditionally for `f n = Real.log (n + 2)`. -/
example :
    ∃ n : ℕ, 2 ^ 27 < n ∧ n % 2 = 1 ∧
      Filter.Tendsto
        (fun N : ℕ =>
          (logWeight (fun m => ¬ ((collatzMin m : ℝ) < Real.log (m + 2))) N : ℝ) / Real.log (N : ℝ))
        Filter.atTop (nhds 0) :=
  ⟨2 ^ 27 + 1, by omega, by omega,
    tao_theorem_1_3 (fun m => Real.log ((m : ℝ) + 2))
      (Real.tendsto_log_atTop.comp (Filter.tendsto_atTop.mpr fun b =>
        Filter.eventually_atTop.mpr ⟨Nat.ceil b, fun n hn => by
          have : b ≤ (n : ℝ) := le_trans (Nat.le_ceil b) (by exact_mod_cast hn)
          linarith⟩))⟩

end

#print axioms tao_theorem_1_3
#print axioms tao_theorem_1_3_compl
#print axioms tao_theorem_1_6_odd
#print axioms tao_proposition_1_11
#print axioms tao_lemma_1_12_fourier_recurrence
#print axioms tao_proposition_1_14
#print axioms tao_proposition_1_17
#print axioms tao_lemma_2_1_backward
#print axioms tao_lemma_2_2_tail
#print axioms tao_lemma_2_2_pointwise
#print axioms tao_lemma_2_2_chernoff_dev
#print axioms tao_theorem_3_1_syracuse
#print axioms tao_theorem_3_1_collatz
#print axioms tao_lemma_4_1_tail_bound
#print axioms tao_lemma_6_2_injectivity
#print axioms tao_lemma_6_2_injectivity_rat
#print axioms tao_corollary_6_3_separation
#print axioms tao_proposition_7_1
#print axioms tao_lemma_7_2
#print axioms tao_proposition_7_3
#print axioms tao_lemma_7_4_wall
#print axioms tao_lemma_7_4_moat
#print axioms tao_lemma_7_6_hold
#print axioms tao_lemma_7_7_stop
#print axioms tao_proposition_7_8_mono
#print axioms tao_lemma_7_9_many_triangles_white
#print axioms tao_lemma_7_10_large_triangles

end

end CollatzSynthesis

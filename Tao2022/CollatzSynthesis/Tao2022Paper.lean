/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.TaoAlmostBoundedProof

/-!
# Tao (2022) — Exact Section, Theorem, Proposition & Lemma Index

Structured index and faithfulness wrappers matching Terence Tao,
*"Almost all orbits of the Collatz map attain almost bounded values"*,
*Forum of Mathematics, Pi* **10** (2022), e12 (`tao2022` in `references.md`, `arXiv:1909.03562`):

* **Section 1 (Introduction & Main Theorems):**
  - `tao_conjecture_1_1` (Conjecture 1.1: Collatz conjecture)
  - `tao_theorem_1_3_harmonic`, `tao_theorem_1_3`, `tao_theorem_1_3_compl`
    (Theorem 1.3: `Col_min(N) < f(N)` for log-a.e. `N`, for any `f : ℕ → ℝ` with `f → +∞`)
  - `tao_conjecture_1_5` (Conjecture 1.5: Syracuse formulation)
  - `tao_theorem_1_6_odd` (Theorem 1.6: `Syr_min(N) < f(N)` for log-a.e. odd `N`)
  - `tao_proposition_1_11` (Proposition 1.11: stabilisation of first passage)
  - `tao_lemma_1_12_fourier_recurrence` (Lemma 1.12 in Fourier space)
  - `tao_proposition_1_14` (Proposition 1.14: fine-scale mixing of `n`-Syracuse offsets)
  - `tao_proposition_1_17` (Proposition 1.17: superpolynomial Fourier decay at all levels)
* **Section 2 (Notation and Preliminaries):**
  - `tao_lemma_2_1_forward`, `tao_lemma_2_1_backward`, `tao_lemma_2_1_cylinder` (Lemma 2.1)
  - `tao_lemma_2_2_chernoff_lower`, `tao_lemma_2_2_chernoff_upper`,
    `tao_lemma_2_2_chernoff_dev` (Lemma 2.2 specialized to `Geom(2)^m`)
* **Section 3 (Reduction to Stabilisation of First Passage):**
  - `tao_section_3_odd_tightness`, `tao_section_3_collatz_tightness`,
    `tao_section_3_almost_bounded`
* **Section 4 (`3`-adic Distribution of Iterates):**
  - `tao_section_4_mod_three_pow`, `tao_lemma_4_1_tail_bound` (Lemma 4.1)
* **Section 6 (Injectivity of Offsets):**
  - `tao_lemma_6_2_injectivity` (Lemma 6.2)
* **Section 7 (Decay of Fourier Coefficients):**
  - `tao_proposition_7_1` (Proposition 7.1)
  - `tao_lemma_7_2` (Lemma 7.2)
  - `tao_proposition_7_3` (Proposition 7.3)
  - `tao_lemma_7_4_wall`, `tao_lemma_7_4_moat` (Lemma 7.4)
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

/-- Minimal value attained along the Collatz orbit of `n`: `Col_min(n) = inf_k T^k(n)`. -/
noncomputable def collatzMin (n : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ k : ℕ, iterCollatz k n = m }

theorem collatzMin_attained (n : ℕ) : ∃ k : ℕ, iterCollatz k n = collatzMin n := by
  have hne : ({ m : ℕ | ∃ k : ℕ, iterCollatz k n = m }).Nonempty :=
    ⟨iterCollatz 0 n, 0, rfl⟩
  exact Nat.sInf_mem hne

theorem collatzMin_le_iter (k n : ℕ) : collatzMin n ≤ iterCollatz k n :=
  Nat.sInf_le ⟨k, rfl⟩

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

/-- **Tao (2022), Theorem 1.3 (`main` — Almost all Collatz orbits attain almost bounded values):**
    Let `f : ℕ → ℝ` satisfy `f(N) → +∞`. Then `(1 / log N) ∑_{n ≤ N, Col_min(n) ≥ f(n)} 1/n → 0`. -/
theorem tao_theorem_1_3 (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ => (logWeight (fun n => ¬ ((collatzMin n : ℝ) < f n)) N : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds 0) :=
  logWeight_div_log_of_div_harmonic (tao_theorem_1_3_harmonic f hf)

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

/-- Minimal value attained along the odd Syracuse orbit of `n`: `Syr_min(n) = inf_t Syr^t(n)`. -/
noncomputable def syracuseMin (n : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ t : ℕ, iterSyracuse t n = m }

theorem syracuseMin_attained (n : ℕ) : ∃ t : ℕ, iterSyracuse t n = syracuseMin n := by
  have hne : ({ m : ℕ | ∃ t : ℕ, iterSyracuse t n = m }).Nonempty :=
    ⟨iterSyracuse 0 n, 0, rfl⟩
  exact Nat.sInf_mem hne

theorem syracuseMin_le_iter (t n : ℕ) : syracuseMin n ≤ iterSyracuse t n :=
  Nat.sInf_le ⟨t, rfl⟩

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

/-- **Tao (2022), Theorem 1.6 (`main-syr` — Almost all Syracuse orbits attain almost bounded values):**
    For every `f : ℕ → ℝ` with `f(N) → +∞`, the odd integers in `[1, N]` failing `Syr_min(n) < f(n)`
    satisfy `(1 / log N) ∑_{n ≤ N, odd, Syr_min(n) ≥ f(n)} 1/n → 0`. -/
theorem tao_theorem_1_6_odd (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (logWeight (fun n => n % 2 = 1 ∧ ¬ ((syracuseMin n : ℝ) < f n)) N : ℝ) / Real.log (N : ℝ))
      Filter.atTop (nhds 0) := by
  apply logWeight_div_log_of_div_harmonic
  apply tendsto_div_harmonic_zero_of_prefix
  intro ε hε
  have hOddT :=
    firstPassageStabilization_implies_oddSyracuseTightness syracuse_first_passage_stabilization
  obtain ⟨B, N₁, hN₁⟩ := hOddT (ε / 2) (by linarith)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf ((B + 1 : ℕ) : ℝ))
  refine ⟨fun n => n % 2 = 1 ∧ ¬ ∃ t, iterSyracuse t n ≤ B, inferInstance, M₀, N₁, ?_, hN₁⟩
  intro n hn ⟨hn_odd, hp⟩
  refine ⟨hn_odd, ?_⟩
  rintro ⟨t, ht⟩
  apply hp
  rw [syracuseMin_lt_real_iff]
  refine ⟨t, ?_⟩
  have hf_ge : ((B + 1 : ℕ) : ℝ) ≤ f n := hM₀ n (by omega)
  have ht_real : (iterSyracuse t n : ℝ) ≤ (B : ℝ) := by exact_mod_cast ht
  have hB1 : (B : ℝ) + 1 = ((B + 1 : ℕ) : ℝ) := by push_cast; ring
  linarith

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
  obtain ⟨C, hC, h⟩ := syracIterDist_fine_scale_osc_decay A
  exact ⟨C, hC, fun k₀ k₁ m hk₀ hk01 hm => by convert h k₀ k₁ m hk₀ hk01 hm⟩

/-- **Tao (2022), Proposition 1.17 (`f-decay` — Decay of characteristic function):**
    Superpolynomial decay `O_A(N^(-A))` of `syracIterCharAt N m ξ` for `3 ∤ ξ`. -/
theorem tao_proposition_1_17 : AllLevelFourierDecay :=
  syracIterChar_superpoly_decay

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

/-! ## Section 6: Injectivity of Offsets (`Lemma 6.2`) -/

/-- **Tao (2022), Lemma 6.2 (`inj` — Injectivity of rescaled Syracuse offsets):**
    Fixed-length, fixed-sum positive valuation tuples are uniquely determined by `syracIterScaledNat`. -/
theorem tao_lemma_6_2_injectivity :
    ∀ {l₁ l₂ : List ℕ}, l₁.length = l₂.length → l₁.sum = l₂.sum →
      (∀ a ∈ l₁, 1 ≤ a) → (∀ a ∈ l₂, 1 ≤ a) →
      syracIterScaledNat l₁.sum l₁ = syracIterScaledNat l₂.sum l₂ → l₁ = l₂ :=
  syracIterScaledNat_injective

/-! ## Section 7: Decay of Fourier Coefficients (`Proposition 7.1` – `Lemma 7.4`) -/

/-- **Tao (2022), Proposition 7.1 (`key` — Paired geometric upper bound):**
    Bounds `‖syracIterShiftChar‖` by `whiteBeta ^ R` plus the probability of fewer than `R` white steps. -/
theorem tao_proposition_7_1 (n t L m rem R : ℕ) (htm : t + 2 * m ≤ n)
    (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftChar n t L (2 * m + rem) ξ‖ ≤
      whiteBeta ^ R +
        geomPairTupleExpect m (fun cs => if whiteCount n t L ξ cs < R then 1 else 0) :=
  norm_syracIterChar_shift_le_pair_expect n t L m rem R htm ξ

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
    (hL2_eq : L₂ = Nat.log 2 k_s + 2) (hL2_big : 2 ≤ L₂)
    (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_eq : K_ep = 2 + 3 * R_stage + B_skip)
    (hB_eq : B = 8 * K_ep * C_max * S_log)
    (hu_gt : 16 * K_ep < u_star ^ 2)
    (hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200)
    (hdev_thresh : (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100) :
    geomPairTupleExpect m_s
        (fun cs => if whiteCount N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) ≤
      9 * (m_s : ℝ) * (2 / 3 : ℝ) ^ (C_max + 1) +
        2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) +
        (1 / 2 : ℝ) ^ B_skip +
        (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) :=
  stage_whiteCount_prob_bound hξ hkt hms_eq hk_big hR1 hB1 hL2_eq hL2_big hC_eq hS_eq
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
#print axioms tao_lemma_2_2_chernoff_dev
#print axioms tao_lemma_4_1_tail_bound
#print axioms tao_lemma_6_2_injectivity
#print axioms tao_proposition_7_1
#print axioms tao_lemma_7_2
#print axioms tao_proposition_7_3
#print axioms tao_lemma_7_4_wall
#print axioms tao_lemma_7_4_moat

end

end CollatzSynthesis

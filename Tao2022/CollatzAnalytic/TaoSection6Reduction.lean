import CollatzAnalytic.TaoSection7Monotonicity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Tao (2022), Sections 1 & 6 (Lemma 6.2, Corollary 6.3, Proposition 1.14): Fine-Scale Mixing

Formalizes Section 6 of Terence Tao (2022) (`tao2022` in `references.md`) strictly inside
`CollatzAnalytic` (zero imports from `CollatzSynthesis`):

1. **Discrete Shannon Entropy & Conditional Scale Selection:**
   `finEntropy`, nonnegativity, `finEntropy p ≤ Real.log (Fintype.card α)`, exact projection
   monotonicity / chain rule along `projMod3Pow N k`, and pigeonhole scale selection.
2. **ZMod Orthogonality, Parseval, Lemma 6.2 (`syracOffsetRat`), Corollary 6.3 & Proposition 1.14:**
   Character orthogonality & Parseval (`parseval_zmodFT`) on `ZMod M`, pushforward distribution
   `syracIterDist`, exact rational injectivity (`tao_lemma_6_2_injectivity_rat`), prefix-good
   rescaling & tilted Chernoff tail, single-step Parseval prefix/suffix split canceling `3 ^ (j + 1)`
   via `syracIterScaledNat_injective` and bounding primitive modes by `tao_proposition_1_17`,
   giving Corollary 6.3 (`tao_corollary_6_3_separation`) and Proposition 1.14 (`tao_proposition_1_14`
   / `syracIterDist_fine_scale_osc_decay`), plus the `5n + 1` drift-reversal link and `> 2 ^ 27`
   non-vacuity witness.
-/

namespace CollatzAnalytic

noncomputable section

private theorem neZero_three_pow (k : ℕ) : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩

/-! ## 1. Discrete Shannon Entropy & Conditional Scale Selection -/

/-- Discrete Shannon entropy `∑ x, -p(x) * log(p(x))` on a finite type `α`. -/
def finEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x : α, Real.negMulLog (p x)

theorem finEntropy_nonneg {α : Type*} [Fintype α] (p : α → ℝ)
    (hp : ∀ x : α, 0 ≤ p x ∧ p x ≤ 1) :
    0 ≤ finEntropy p := by
  unfold finEntropy
  refine Finset.sum_nonneg fun x _ => ?_
  exact Real.negMulLog_nonneg (hp x).1 (hp x).2

theorem finEntropy_le_log_card {α : Type*} [Fintype α] [Nonempty α] (p : α → ℝ)
    (hp0 : ∀ x : α, 0 ≤ p x) (hsum : ∑ x : α, p x = 1) :
    finEntropy p ≤ Real.log (Fintype.card α) := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ x : α,
      Real.negMulLog (p x) - p x * Real.log (Fintype.card α) ≤
        1 / (Fintype.card α : ℝ) - p x := by
    intro x
    by_cases hx0 : p x = 0
    · simp [hx0, Real.negMulLog_zero]
    · have hx_pos : 0 < p x := lt_of_le_of_ne (hp0 x) (Ne.symm hx0)
      have hu_pos : 0 < 1 / (p x * (Fintype.card α : ℝ)) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hu_pos
      have hlog_eq : Real.log (1 / (p x * (Fintype.card α : ℝ))) =
          - Real.log (p x) - Real.log (Fintype.card α) := by
        rw [one_div, Real.log_inv, Real.log_mul hx_pos.ne' hcard_pos.ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
      rw [hlog_eq] at hmul
      have hLHS : p x * (- Real.log (p x) - Real.log (Fintype.card α)) =
          Real.negMulLog (p x) - p x * Real.log (Fintype.card α) := by
        rw [Real.negMulLog]; ring
      have hRHS : p x * (1 / (p x * (Fintype.card α : ℝ)) - 1) =
          1 / (Fintype.card α : ℝ) - p x := by
        field_simp [hx_pos.ne', hcard_pos.ne']
      linarith
  have hsum_bd :
      ∑ x : α, (Real.negMulLog (p x) - p x * Real.log (Fintype.card α)) ≤
        ∑ _x : α, (1 / (Fintype.card α : ℝ) - p _x) := by
    refine Finset.sum_le_sum fun x _ => hterm x
  have hL :
      ∑ x : α, (Real.negMulLog (p x) - p x * Real.log (Fintype.card α)) =
        finEntropy p - Real.log (Fintype.card α) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]; rfl
  have hR : ∑ x : α, (1 / (Fintype.card α : ℝ) - p x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div_cancel hcard_pos.ne', hsum, sub_self]
  linarith

/-- Marginal distribution of `p : ZMod (3 ^ N) → ℝ` pushed forward along `projMod3Pow N k`. -/
def marginal3 (N k : ℕ) (hk : k ≤ N) (p : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ k)) : ℝ :=
  have := neZero_three_pow N
  ∑ x : ZMod (3 ^ N), if projMod3Pow N k hk x = y then p x else 0

/-- Fiber entropy decrement `H(p) - H(marginal3 N k hk p)` along `projMod3Pow N k hk`. -/
def condEntropy3 (N k : ℕ) (hk : k ≤ N) (p : ZMod (3 ^ N) → ℝ) : ℝ :=
  have := neZero_three_pow N
  have := neZero_three_pow k
  finEntropy p - finEntropy (marginal3 N k hk p)

theorem marginal3_self {N : ℕ} (p : ZMod (3 ^ N) → ℝ) :
    marginal3 N N le_rfl p = p := by
  have := neZero_three_pow N
  funext y
  unfold marginal3
  have hproj : ∀ x : ZMod (3 ^ N), projMod3Pow N N le_rfl x = x := by
    intro x
    simp [projMod3Pow]
  have hid : ∀ x : ZMod (3 ^ N), projMod3Pow N N le_rfl x = y ↔ x = y := by
    intro x; rw [hproj x]
  simp only [hid]
  rw [Finset.sum_ite_eq' Finset.univ y p]
  simp

theorem marginal3_nonneg {N k : ℕ} (hk : k ≤ N) {p : ZMod (3 ^ N) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (y : ZMod (3 ^ k)) : 0 ≤ marginal3 N k hk p y := by
  have := neZero_three_pow N
  unfold marginal3
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs <;> [exact hp x; exact le_rfl]

theorem marginal3_sum {N k : ℕ} (hk : k ≤ N) (p : ZMod (3 ^ N) → ℝ) :
    have := neZero_three_pow N
    have := neZero_three_pow k
    ∑ y : ZMod (3 ^ k), marginal3 N k hk p y = ∑ x : ZMod (3 ^ N), p x := by
  have := neZero_three_pow N
  have := neZero_three_pow k
  unfold marginal3
  have hcomm : (∑ y : ZMod (3 ^ k), ∑ x : ZMod (3 ^ N), if projMod3Pow N k hk x = y then p x else 0) =
      ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ k), if projMod3Pow N k hk x = y then p x else 0 :=
    Finset.sum_comm
  refine hcomm.trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (projMod3Pow N k hk x) (fun _ => p x)]
  simp

theorem marginal3_comp {N k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ N) (p : ZMod (3 ^ N) → ℝ) :
    marginal3 k₂ k₁ hk₁ (marginal3 N k₂ hk₂ p) = marginal3 N k₁ (le_trans hk₁ hk₂) p := by
  have := neZero_three_pow N
  have := neZero_three_pow k₂
  have := neZero_three_pow k₁
  funext y
  unfold marginal3
  have hcomp : ∀ x : ZMod (3 ^ N),
      projMod3Pow k₂ k₁ hk₁ (projMod3Pow N k₂ hk₂ x) =
        projMod3Pow N k₁ (le_trans hk₁ hk₂) x := by
    intro x
    unfold projMod3Pow
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  calc ∑ z : ZMod (3 ^ k₂),
        (if projMod3Pow k₂ k₁ hk₁ z = y then
          ∑ x : ZMod (3 ^ N), if projMod3Pow N k₂ hk₂ x = z then p x else 0
        else 0)
      = ∑ z : ZMod (3 ^ k₂), ∑ x : ZMod (3 ^ N),
          if projMod3Pow k₂ k₁ hk₁ z = y ∧ projMod3Pow N k₂ hk₂ x = z then p x else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hzy : projMod3Pow k₂ k₁ hk₁ z = y
        · simp only [hzy, ↓reduceIte, true_and]
        · simp only [hzy, ↓reduceIte, false_and, Finset.sum_const_zero]
    _ = ∑ x : ZMod (3 ^ N), ∑ z : ZMod (3 ^ k₂),
          if z = projMod3Pow N k₂ hk₂ x ∧ projMod3Pow k₂ k₁ hk₁ z = y then p x else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
        simp only [eq_comm, and_comm]
    _ = ∑ x : ZMod (3 ^ N), if projMod3Pow N k₁ (le_trans hk₁ hk₂) x = y then p x else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have heq : (∑ z : ZMod (3 ^ k₂),
            if z = projMod3Pow N k₂ hk₂ x ∧ projMod3Pow k₂ k₁ hk₁ z = y then p x else 0) =
            ∑ z : ZMod (3 ^ k₂),
              if z = projMod3Pow N k₂ hk₂ x then
                (if projMod3Pow k₂ k₁ hk₁ (projMod3Pow N k₂ hk₂ x) = y then p x else 0)
              else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : z = projMod3Pow N k₂ hk₂ x
          · subst hz; simp
          · simp [hz]
        rw [heq, Finset.sum_ite_eq' Finset.univ (projMod3Pow N k₂ hk₂ x)]
        simp [hcomp x]

private theorem negMulLog_sum_fiber_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (π : α → β) (q : α → ℝ) (hq : ∀ x, 0 ≤ q x) :
    finEntropy (fun y : β => ∑ x : α, if π x = y then q x else 0) ≤ finEntropy q := by
  unfold finEntropy
  let M : β → ℝ := fun y => ∑ x : α, if π x = y then q x else 0
  have hterm : ∀ x : α, - (q x * Real.log (M (π x))) ≤ Real.negMulLog (q x) := by
    intro x
    by_cases hx0 : q x = 0
    · simp [hx0, Real.negMulLog_zero]
    · have hx_pos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm hx0)
      have hx_le_M : q x ≤ M (π x) := by
        dsimp [M]
        have h1 := Finset.single_le_sum (f := fun z => if π z = π x then q z else 0)
          (fun z _ => by split_ifs <;> [exact hq z; exact le_rfl]) (Finset.mem_univ x)
        simpa using h1
      have hlog : Real.log (q x) ≤ Real.log (M (π x)) := Real.log_le_log hx_pos hx_le_M
      have hmul : q x * Real.log (q x) ≤ q x * Real.log (M (π x)) :=
        mul_le_mul_of_nonneg_left hlog hx_pos.le
      rw [Real.negMulLog]
      linarith
  have hLHS : ∑ y : β, Real.negMulLog (M y) = ∑ x : α, - (q x * Real.log (M (π x))) := by
    calc ∑ y : β, Real.negMulLog (M y)
        = ∑ y : β, (- (M y * Real.log (M y))) := by
            refine Finset.sum_congr rfl fun y _ => by rw [Real.negMulLog]; ring
      _ = ∑ y : β, ∑ x : α, if π x = y then - (q x * Real.log (M y)) else 0 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            dsimp [M]
            rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> ring
      _ = ∑ x : α, ∑ y : β, if y = π x then - (q x * Real.log (M y)) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            simp only [eq_comm]
      _ = ∑ x : α, - (q x * Real.log (M (π x))) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_ite_eq' Finset.univ (π x)]
            simp
  calc ∑ y : β, Real.negMulLog (M y)
      = ∑ x : α, - (q x * Real.log (M (π x))) := hLHS
    _ ≤ ∑ x : α, Real.negMulLog (q x) := Finset.sum_le_sum fun x _ => hterm x

theorem finEntropy_marginal3_mono {N k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ N)
    {p : ZMod (3 ^ N) → ℝ} (hp : ∀ x, 0 ≤ p x) :
    haveI := neZero_three_pow k₁
    haveI := neZero_three_pow k₂
    finEntropy (marginal3 N k₁ (le_trans hk₁ hk₂) p) ≤ finEntropy (marginal3 N k₂ hk₂ p) := by
  haveI := neZero_three_pow N
  haveI := neZero_three_pow k₂
  haveI := neZero_three_pow k₁
  rw [← marginal3_comp hk₁ hk₂ p]
  exact negMulLog_sum_fiber_le (projMod3Pow k₂ k₁ hk₁) (marginal3 N k₂ hk₂ p)
    (marginal3_nonneg hk₂ hp)

theorem condEntropy3_nonneg {N k : ℕ} (hk : k ≤ N)
    {p : ZMod (3 ^ N) → ℝ} (hp : ∀ x, 0 ≤ p x) :
    0 ≤ condEntropy3 N k hk p := by
  haveI := neZero_three_pow N
  haveI := neZero_three_pow k
  unfold condEntropy3
  have h := finEntropy_marginal3_mono hk le_rfl hp
  rw [marginal3_self] at h
  linarith

/-- **M3 Entropy-Decrement Scale Selection:** over `K` coarse blocks of width `M` inside `N`
    (`1 ≤ K`, `K * M ≤ N`), pigeonhole selects an intermediate scale `r < K` whose conditional
    ternary entropy increment `(marginal3 N ((r+1)*M) _ p) - (marginal3 N (r*M) _ p)` is at most
    `N * log 3 / K`. -/
theorem exists_small_entropy_increment_scale {N M K : ℕ} (hK : 1 ≤ K) (hKM : K * M ≤ N)
    {p : ZMod (3 ^ N) → ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (hsum : letI := neZero_three_pow N; ∑ x : ZMod (3 ^ N), p x = 1) :
    ∃ (r : ℕ) (hr : r < K),
      letI := neZero_three_pow ((r + 1) * M)
      letI := neZero_three_pow (r * M)
      finEntropy (marginal3 N ((r + 1) * M) (le_trans (Nat.mul_le_mul_right M hr) hKM) p) -
        finEntropy (marginal3 N (r * M) (le_trans (Nat.mul_le_mul_right M hr.le) hKM) p) ≤
        ((N : ℝ) * Real.log 3) / K := by
  haveI := neZero_three_pow N
  let g : ℕ → ℝ := fun r =>
    letI := neZero_three_pow (min N (r * M))
    finEntropy (marginal3 N (min N (r * M)) (Nat.min_le_left N _) p)
  have htele : ∑ r ∈ Finset.range K, (g (r + 1) - g r) = g K - g 0 :=
    Finset.sum_range_sub g K
  have hgK_le : g K ≤ Real.log (Fintype.card (ZMod (3 ^ N))) := by
    dsimp [g]
    have hmin : min N (K * M) = K * M := Nat.min_eq_right hKM
    have hmono : finEntropy (marginal3 N (min N (K * M)) (Nat.min_le_left N _) p) ≤
        finEntropy (marginal3 N N le_rfl p) :=
      finEntropy_marginal3_mono (Nat.min_le_left N _) le_rfl hp0
    rw [marginal3_self] at hmono
    exact le_trans hmono (finEntropy_le_log_card p hp0 hsum)
  have hg0_ge : 0 ≤ g 0 := by
    dsimp [g]
    have hsum0 : ∑ y : ZMod (3 ^ min N (0 * M)),
        marginal3 N (min N (0 * M)) (Nat.min_le_left N _) p y = 1 := by
      rw [marginal3_sum (Nat.min_le_left N _) p, hsum]
    have hbd : ∀ y : ZMod (3 ^ min N (0 * M)),
        0 ≤ marginal3 N (min N (0 * M)) (Nat.min_le_left N _) p y ∧
          marginal3 N (min N (0 * M)) (Nat.min_le_left N _) p y ≤ 1 := by
      intro y
      refine ⟨marginal3_nonneg _ hp0 y, ?_⟩
      calc marginal3 N (min N (0 * M)) (Nat.min_le_left N _) p y
          ≤ ∑ z : ZMod (3 ^ min N (0 * M)),
              marginal3 N (min N (0 * M)) (Nat.min_le_left N _) p z :=
            Finset.single_le_sum (fun z _ => marginal3_nonneg _ hp0 z) (Finset.mem_univ y)
        _ = 1 := hsum0
    exact finEntropy_nonneg _ hbd
  have hlog3N : Real.log (Fintype.card (ZMod (3 ^ N))) = (N : ℝ) * Real.log 3 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    norm_num
  have hsum_le : ∑ r ∈ Finset.range K, (g (r + 1) - g r) ≤ (N : ℝ) * Real.log 3 := by
    rw [htele, ← hlog3N]
    linarith
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have havg : ∑ r ∈ Finset.range K, (g (r + 1) - g r) ≤
      ∑ _r ∈ Finset.range K, (((N : ℝ) * Real.log 3) / K) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hK_pos.ne']
    exact hsum_le
  have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hK⟩
  obtain ⟨r, hr_mem, hr_le⟩ := Finset.exists_le_of_sum_le hne havg
  have hr : r < K := Finset.mem_range.mp hr_mem
  refine ⟨r, hr, ?_⟩
  have h1 : (r + 1) * M ≤ N := le_trans (Nat.mul_le_mul_right M hr) hKM
  have h0 : r * M ≤ N := le_trans (Nat.mul_le_mul_right M hr.le) hKM
  have heq_fn : ∀ a b : ℕ, ∀ (ha : a ≤ N) (hb : b ≤ N), a = b →
      (let _ := neZero_three_pow a; finEntropy (marginal3 N a ha p)) =
      (let _ := neZero_three_pow b; finEntropy (marginal3 N b hb p)) := by
    intro a b ha hb hab; subst hab; rfl
  have heq1 := heq_fn ((r + 1) * M) (min N ((r + 1) * M)) h1 (Nat.min_le_left N _) (Nat.min_eq_right h1).symm
  have heq0 := heq_fn (r * M) (min N (r * M)) h0 (Nat.min_le_left N _) (Nat.min_eq_right h0).symm
  dsimp [g] at hr_le
  linarith

/-! ## 2. ZMod Fourier Orthogonality & Parseval -/

/-- Additive character sum over `ZMod M`: zero for nonzero frequencies `η ≠ 0`. -/
theorem sum_stdChar_mul (M : ℕ) [NeZero M] (hM : 1 ≤ M) (η : ZMod M) :
    ∑ w : ZMod M, stdChar M (η * w) = if η = 0 then (M : ℂ) else 0 := by
  by_cases h0 : η = 0
  · subst h0
    simp [Finset.sum_const, nsmul_eq_mul]
  · simp only [h0, ↓reduceIte]
    have hshift :
        stdChar M η * (∑ w : ZMod M, stdChar M (η * w)) = ∑ w : ZMod M, stdChar M (η * w) := by
      rw [Finset.mul_sum]
      calc ∑ w : ZMod M, stdChar M η * stdChar M (η * w)
          = ∑ w : ZMod M, stdChar M (η * (w + 1)) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← stdChar_add, mul_add, mul_one, add_comm]
        _ = ∑ w : ZMod M, stdChar M (η * w) := by
            exact Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun w => stdChar M (η * w))
    have hne1 : stdChar M η ≠ 1 := by
      intro heq
      unfold stdChar at heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨k, hk⟩ := heq
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk_int : (η.val : ℝ) = (k : ℝ) * (M : ℝ) := by
        have hmul := congrArg (fun z : ℂ => z * (M : ℂ)) hk
        have h1 : (2 * Real.pi * Complex.I * (η.val : ℂ) / (M : ℂ)) * (M : ℂ) =
            (2 * Real.pi * Complex.I) * (η.val : ℂ) := by
          rw [div_mul_cancel₀ _ hM_ne]
        have h2 : ((k : ℂ) * (2 * Real.pi * Complex.I)) * (M : ℂ) =
            (2 * Real.pi * Complex.I) * ((k : ℂ) * (M : ℂ)) := by ring
        rw [h1, h2] at hmul
        have hceq := mul_left_cancel₀ hpi_ne hmul
        have hre := congrArg Complex.re hceq
        have hL : ((η.val : ℕ) : ℂ).re = (η.val : ℝ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_re]
        have hR : ((k : ℂ) * (M : ℂ)).re = (k : ℝ) * (M : ℝ) := by
          rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
            Complex.ofReal_re]
        rw [hL, hR] at hre
        exact hre
      have hη_lt : η.val < M := ZMod.val_lt η
      have hη_pos : 0 < η.val := by
        by_contra hnot
        have hv0 : η.val = 0 := by omega
        apply h0
        simpa [hv0] using (ZMod.natCast_zmod_val η).symm
      have hlt : (k : ℝ) * (M : ℝ) < (M : ℝ) := by
        rw [← hk_int]; exact_mod_cast hη_lt
      have hgt : (0 : ℝ) < (k : ℝ) * (M : ℝ) := by
        rw [← hk_int]; exact_mod_cast hη_pos
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have hk1 : k < 1 := by
        by_contra hk_ge
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith
      have hk0 : 0 < k := by
        by_contra hk_le
        have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
        nlinarith
      omega
    have hfac : (stdChar M η - 1) * (∑ w : ZMod M, stdChar M (η * w)) = 0 := by
      calc (stdChar M η - 1) * (∑ w : ZMod M, stdChar M (η * w))
          = stdChar M η * (∑ w : ZMod M, stdChar M (η * w)) - ∑ w : ZMod M, stdChar M (η * w) := by
            ring
        _ = 0 := sub_eq_zero.mpr hshift
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)

/-- Discrete Fourier transform on `ZMod M`. -/
def zmodFT (M : ℕ) [NeZero M] (f : ZMod M → ℝ) (ξ : ZMod M) : ℂ :=
  ∑ w : ZMod M, (f w : ℂ) * stdChar M (ξ * w)

private theorem normSq_eq_mul_star (z : ℂ) : (‖z‖ ^ 2 : ℝ) = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Finite Abelian Parseval identity on `ZMod M`:
    `∑ ξ : ZMod M, ‖zmodFT M f ξ‖ ^ 2 = M * ∑ w : ZMod M, (f w) ^ 2`. -/
theorem parseval_zmodFT (M : ℕ) [NeZero M] (hM : 1 ≤ M) (f : ZMod M → ℝ) :
    ∑ ξ : ZMod M, ‖zmodFT M f ξ‖ ^ 2 = (M : ℝ) * ∑ w : ZMod M, (f w) ^ 2 := by
  have hcomplex :
      (∑ ξ : ZMod M, zmodFT M f ξ * star (zmodFT M f ξ)) =
        ((M : ℂ) * ∑ w : ZMod M, ((f w : ℂ) * (f w : ℂ))) := by
    have hstar : ∀ ξ : ZMod M,
        star (zmodFT M f ξ) = ∑ v : ZMod M, (f v : ℂ) * stdChar M (-ξ * v) := by
      intro ξ
      unfold zmodFT
      rw [star_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
      have hinv : (starRingEnd ℂ) (stdChar M (ξ * v)) = stdChar M (-ξ * v) := by
        have hmul : stdChar M (ξ * v) * stdChar M (-ξ * v) = 1 := by
          rw [← stdChar_add]
          simp
        have hunit : stdChar M (ξ * v) * (starRingEnd ℂ) (stdChar M (ξ * v)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_stdChar]
          norm_num
        exact mul_left_cancel₀ (fun h0 => by
          have := congrArg norm h0
          simp [norm_stdChar] at this) (hunit.trans hmul.symm)
      rw [hinv, mul_comm]
    calc ∑ ξ : ZMod M, zmodFT M f ξ * star (zmodFT M f ξ)
        = ∑ ξ : ZMod M, ∑ w : ZMod M, ∑ v : ZMod M,
            ((f w : ℂ) * stdChar M (ξ * w)) * ((f v : ℂ) * stdChar M (-ξ * v)) := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [hstar, zmodFT, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => Finset.mul_sum _ _ _
      _ = ∑ w : ZMod M, ∑ v : ZMod M, ∑ ξ : ZMod M,
            (f w : ℂ) * (f v : ℂ) * stdChar M ((w - v) * ξ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ξ _ => ?_
          have hex : stdChar M (ξ * w) * stdChar M (-ξ * v) = stdChar M ((w - v) * ξ) := by
            rw [← stdChar_add]
            congr 1; ring
          calc (f w : ℂ) * stdChar M (ξ * w) * ((f v : ℂ) * stdChar M (-ξ * v))
              = (f w : ℂ) * (f v : ℂ) * (stdChar M (ξ * w) * stdChar M (-ξ * v)) := by ring
            _ = (f w : ℂ) * (f v : ℂ) * stdChar M ((w - v) * ξ) := by rw [hex]
      _ = ∑ w : ZMod M, ∑ v : ZMod M, (f w : ℂ) * (f v : ℂ) *
            ∑ ξ : ZMod M, stdChar M ((w - v) * ξ) := by
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
          exact (Finset.mul_sum _ _ _).symm
      _ = ∑ w : ZMod M, ∑ v : ZMod M,
            if w = v then (f w : ℂ) * (f v : ℂ) * (M : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
          rw [sum_stdChar_mul M hM (w - v)]
          by_cases hwv : w = v
          · simp [hwv]
          · have hsub : w - v ≠ 0 := sub_ne_zero.mpr hwv
            simp [hwv, hsub]
      _ = (M : ℂ) * ∑ w : ZMod M, (f w : ℂ) * (f w : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_ite_eq Finset.univ w (fun v => (f w : ℂ) * (f v : ℂ) * (M : ℂ))]
          simp [mul_comm]
  have hre := congrArg Complex.re hcomplex
  have hL : (∑ ξ : ZMod M, zmodFT M f ξ * star (zmodFT M f ξ)).re =
      ∑ ξ : ZMod M, ‖zmodFT M f ξ‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ξ _ => (normSq_eq_mul_star _).symm
  have hR : ((M : ℂ) * ∑ w : ZMod M, ((f w : ℂ) * (f w : ℂ))).re =
      (M : ℝ) * ∑ w : ZMod M, (f w) ^ 2 := by
    rw [show ∑ w : ZMod M, ((f w : ℂ) * (f w : ℂ)) =
        ((∑ w : ZMod M, (f w) ^ 2 : ℝ) : ℂ) by
      push_cast; refine Finset.sum_congr rfl fun w _ => by ring]
    norm_cast
  linarith

/-! ## 3. Syracuse Pushforward Distribution & Tuple Helpers -/

private theorem geomRealTupleExpect_congr_len_r (m : ℕ) (G₁ G₂ : List ℕ → ℝ)
    (h : ∀ l : List ℕ, l.length = m → (∀ c ∈ l, 1 ≤ c) → G₁ l = G₂ l) :
    geomRealTupleExpect m G₁ = geomRealTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact h [] rfl (fun _ hm => by simp at hm)
  | succ m ih =>
    simp only [geomRealTupleExpect, geomRealExpect]
    congr 1; funext k
    congr 1
    exact ih (fun l => G₁ ((k + 1) :: l)) (fun l => G₂ ((k + 1) :: l))
      fun l hl hmem => h ((k + 1) :: l) (by simp [hl])
        fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hmem x hm]

private theorem geomRealTupleExpect_append_split (m₁ m₂ : ℕ) (F : List ℕ → List ℕ → ℝ) :
    geomRealTupleExpect (m₁ + m₂) (fun l => F (l.take m₁) (l.drop m₁)) =
      geomRealTupleExpect m₁ (fun l₁ => geomRealTupleExpect m₂ (fun l₂ => F l₁ l₂)) := by
  induction m₁ generalizing F with
  | zero => simp [geomRealTupleExpect]
  | succ m₁ ih =>
    rw [Nat.succ_add]
    simp only [geomRealTupleExpect]
    congr 1
    funext a
    exact ih (fun l₁ l₂ => F (a :: l₁) l₂)

private theorem geomRealTupleExpect_add_of_bd (m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (G₁ G₂ : List ℕ → ℝ)
    (h1 : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → 0 ≤ G₁ l ∧ G₁ l ≤ B)
    (h2 : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → 0 ≤ G₂ l ∧ G₂ l ≤ B) :
    geomRealTupleExpect m (fun l => G₁ l + G₂ l) =
      geomRealTupleExpect m G₁ + geomRealTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => rfl
  | succ m ih =>
    simp only [geomRealTupleExpect]
    have hstep : ∀ a : ℕ, 1 ≤ a →
        geomRealTupleExpect m (fun l => G₁ (a :: l) + G₂ (a :: l)) =
          geomRealTupleExpect m (fun l => G₁ (a :: l)) +
            geomRealTupleExpect m (fun l => G₂ (a :: l)) := fun a ha =>
      ih (fun l => G₁ (a :: l)) (fun l => G₂ (a :: l))
        (fun l hl hmem => h1 (a :: l) (by simp [hl])
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact ha; exact hmem x hm]))
        (fun l hl hmem => h2 (a :: l) (by simp [hl])
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact ha; exact hmem x hm]))
    have hcongr :
        geomRealExpect (fun a => geomRealTupleExpect m (fun l => G₁ (a :: l) + G₂ (a :: l))) =
          geomRealExpect (fun a => geomRealTupleExpect m (fun l => G₁ (a :: l)) +
            geomRealTupleExpect m (fun l => G₂ (a :: l))) := by
      unfold geomRealExpect
      congr 1; funext k
      exact congrArg (fun x => (1 / 2 : ℝ) ^ (k + 1) * x) (hstep (k + 1) (by omega))
    rw [hcongr]
    unfold geomRealExpect
    have hgeom : Summable (fun k : ℕ => (B / 2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / 2)
    have hdom_eq : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * B = (B / 2 : ℝ) * (1 / 2 : ℝ) ^ k := fun k => by
      rw [pow_succ']; ring
    have hs1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) *
        geomRealTupleExpect m (fun l => G₁ ((k + 1) :: l))) := by
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity)
        (geomRealTupleExpect_nonneg fun l hl hmem =>
          (h1 ((k + 1) :: l) (by simp [hl])
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hmem x hm])).1))
        (fun k => ?_) hgeom
      rw [← hdom_eq k]
      exact mul_le_mul_of_nonneg_left
        (geomRealTupleExpect_le_const m B hB _ fun l hl hmem =>
          h1 ((k + 1) :: l) (by simp [hl])
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hmem x hm]))
        (by positivity)
    have hs2 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) *
        geomRealTupleExpect m (fun l => G₂ ((k + 1) :: l))) := by
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity)
        (geomRealTupleExpect_nonneg fun l hl hmem =>
          (h2 ((k + 1) :: l) (by simp [hl])
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hmem x hm])).1))
        (fun k => ?_) hgeom
      rw [← hdom_eq k]
      exact mul_le_mul_of_nonneg_left
        (geomRealTupleExpect_le_const m B hB _ fun l hl hmem =>
          h2 ((k + 1) :: l) (by simp [hl])
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hmem x hm]))
        (by positivity)
    have hsplit : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) *
        (geomRealTupleExpect m (fun l => G₁ ((k + 1) :: l)) +
          geomRealTupleExpect m (fun l => G₂ ((k + 1) :: l)))) =
        fun k => (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => G₁ ((k + 1) :: l)) +
          (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => G₂ ((k + 1) :: l)) := by
      funext k; ring
    rw [hsplit, hs1.tsum_add hs2]

private theorem geomRealTupleExpect_finset_sum_of_bd {ι : Type*} (s : Finset ι) (m : ℕ)
    (B : ℝ) (hB : 0 ≤ B) (F : ι → List ℕ → ℝ)
    (hbd : ∀ i ∈ s, ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → 0 ≤ F i l ∧ F i l ≤ B) :
    geomRealTupleExpect m (fun l => ∑ i ∈ s, F i l) =
      ∑ i ∈ s, geomRealTupleExpect m (F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
      geomRealTupleExpect_mul_left, zero_mul]
  | @insert a s ha ih =>
    have hsum_fn : (fun l => ∑ i ∈ insert a s, F i l) = fun l => F a l + ∑ i ∈ s, F i l := by
      funext l; exact Finset.sum_insert ha
    rw [hsum_fn]
    have ha_bd := hbd a (Finset.mem_insert_self _ _)
    have hs_bd : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) →
        0 ≤ ∑ i ∈ s, F i l ∧ ∑ i ∈ s, F i l ≤ (s.card : ℝ) * B := by
      intro l hl hmem
      refine ⟨Finset.sum_nonneg fun i hi =>
          (hbd i (Finset.mem_insert_of_mem hi) l hl hmem).1, ?_⟩
      calc ∑ i ∈ s, F i l ≤ ∑ _i ∈ s, B :=
            Finset.sum_le_sum fun i hi => (hbd i (Finset.mem_insert_of_mem hi) l hl hmem).2
        _ = (s.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    have hBtot : 0 ≤ max B ((s.card : ℝ) * B) := le_max_of_le_left hB
    have hadd := geomRealTupleExpect_add_of_bd m (max B ((s.card : ℝ) * B)) hBtot
      (F a) (fun l => ∑ i ∈ s, F i l)
      (fun l hl hmem => ⟨(ha_bd l hl hmem).1, le_trans (ha_bd l hl hmem).2 (le_max_left _ _)⟩)
      (fun l hl hmem => ⟨(hs_bd l hl hmem).1, le_trans (hs_bd l hl hmem).2 (le_max_right _ _)⟩)
    rw [hadd, Finset.sum_insert ha,
      ih (fun i hi => hbd i (Finset.mem_insert_of_mem hi))]

/-- Pushforward distribution of `m`-step Syracuse offsets `syracIterOffset (halfMod3Pow k) l`
    on `ZMod (3 ^ k)` under the i.i.d. `Geom(1/2)` valuation law. -/
def syracIterDist (m k : ℕ) (w : ZMod (3 ^ k)) : ℝ :=
  geomRealTupleExpect m (fun l => if syracIterOffset (halfMod3Pow k) l = w then 1 else 0)

theorem syracIterDist_nonneg (m k : ℕ) (w : ZMod (3 ^ k)) :
    0 ≤ syracIterDist m k w :=
  geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num

theorem syracIterDist_le_one (m k : ℕ) (w : ZMod (3 ^ k)) :
    syracIterDist m k w ≤ 1 :=
  geomRealTupleExpect_le_const m 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num

theorem syracIterDist_sum_eq_one (m k : ℕ) :
    letI := neZero_three_pow k
    ∑ w : ZMod (3 ^ k), syracIterDist m k w = 1 := by
  have : NeZero (3 ^ k) := neZero_three_pow k
  unfold syracIterDist
  rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ m 1 (by norm_num)
    (fun w l => if syracIterOffset (halfMod3Pow k) l = w then (1 : ℝ) else 0)
    (fun _ _ _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
  have h1 : (fun l => ∑ w : ZMod (3 ^ k),
      if syracIterOffset (halfMod3Pow k) l = w then (1 : ℝ) else 0) = fun _ => (1 : ℝ) := by
    funext l
    rw [Finset.sum_ite_eq Finset.univ (syracIterOffset (halfMod3Pow k) l)]
    simp
  rw [h1, geomRealTupleExpect_const_one]

theorem syracIterDist_eq_of_le {m k : ℕ} (hkm : k ≤ m) (w : ZMod (3 ^ k)) :
    syracIterDist m k w = syracIterDist k k w := by
  unfold syracIterDist
  have hm : m = k + (m - k) := by omega
  rw [hm]
  have htake : geomRealTupleExpect (k + (m - k))
      (fun l => if syracIterOffset (halfMod3Pow k) l = w then (1 : ℝ) else 0) =
      geomRealTupleExpect (k + (m - k))
        (fun l => if syracIterOffset (halfMod3Pow k) (l.take k) = w then (1 : ℝ) else 0) := by
    refine geomRealTupleExpect_congr_len_r _ _ _ fun l hlen _ => ?_
    have hl_take : (l.take k).length = k := List.length_take_of_le (by omega)
    conv_lhs => rw [← List.take_append_drop k l]
    rw [syracIterOffset_append, hl_take]
    have h3 : ((3 : ZMod (3 ^ k)) ^ k) = 0 := by
      have hk : ((3 ^ k : ℕ) : ZMod (3 ^ k)) = 0 := ZMod.natCast_self (3 ^ k)
      rw [Nat.cast_pow] at hk
      exact hk
    simp [h3]
  rw [htake, geomRealTupleExpect_append_split k (m - k)
    (fun l₁ _ => if syracIterOffset (halfMod3Pow k) l₁ = w then (1 : ℝ) else 0)]
  congr 1; funext l₁
  rw [show (fun _ : List ℕ => if syracIterOffset (halfMod3Pow k) l₁ = w then (1 : ℝ) else 0) =
      fun _ => (if syracIterOffset (halfMod3Pow k) l₁ = w then (1 : ℝ) else 0) * 1 by
    funext _; ring,
    geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]

theorem marginal3_syracIterDist {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (w : ZMod (3 ^ k₁)) :
    marginal3 k₂ k₁ hk (syracIterDist m k₂) w = syracIterDist m k₁ w := by
  have : NeZero (3 ^ k₂) := neZero_three_pow k₂
  unfold marginal3 syracIterDist
  have hpull :
      (∑ x : ZMod (3 ^ k₂),
        if projMod3Pow k₂ k₁ hk x = w then
          geomRealTupleExpect m (fun l => if syracIterOffset (halfMod3Pow k₂) l = x then 1 else 0)
        else 0) =
        ∑ x : ZMod (3 ^ k₂), geomRealTupleExpect m (fun l =>
          if projMod3Pow k₂ k₁ hk x = w then
            (if syracIterOffset (halfMod3Pow k₂) l = x then (1 : ℝ) else 0)
          else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hpx : projMod3Pow k₂ k₁ hk x = w
    · simp [hpx]
    · simp only [hpx, ↓reduceIte]
      rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
        geomRealTupleExpect_mul_left, zero_mul]
  rw [hpull, ← geomRealTupleExpect_finset_sum_of_bd Finset.univ m 1 (by norm_num)
    (fun x l => if projMod3Pow k₂ k₁ hk x = w then
      (if syracIterOffset (halfMod3Pow k₂) l = x then (1 : ℝ) else 0) else 0)
    (fun _ _ _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
  congr 1; funext l
  have heq : (∑ x : ZMod (3 ^ k₂),
      if projMod3Pow k₂ k₁ hk x = w then
        (if syracIterOffset (halfMod3Pow k₂) l = x then (1 : ℝ) else 0)
      else 0) =
      ∑ x : ZMod (3 ^ k₂),
        if x = syracIterOffset (halfMod3Pow k₂) l then
          (if projMod3Pow k₂ k₁ hk (syracIterOffset (halfMod3Pow k₂) l) = w then (1 : ℝ) else 0)
        else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = syracIterOffset (halfMod3Pow k₂) l
    · subst hx; simp
    · have hx' : syracIterOffset (halfMod3Pow k₂) l ≠ x := fun h => hx h.symm
      simp [hx, hx']
  rw [heq, Finset.sum_ite_eq' Finset.univ (syracIterOffset (halfMod3Pow k₂) l)]
  have hproj : projMod3Pow k₂ k₁ hk (syracIterOffset (halfMod3Pow k₂) l) =
      syracIterOffset (halfMod3Pow k₁) l := by
    rw [map_syracIterOffset]
    congr 1
    exact projMod3Pow_halfMod3Pow k₂ k₁ hk
  simp [hproj]

/-! ## 3. Single-Step Parseval Prefix/Suffix Split & Fine-Scale `ℓ¹` Oscillation Decay -/

/-- Fine-scale single-step difference `f(w) - (1/3) · marginal(f)(proj w)` on `ZMod (3 ^ (j + 1))`. -/
def liftDiff (j : ℕ) (f : ZMod (3 ^ (j + 1)) → ℝ) (w : ZMod (3 ^ (j + 1))) : ℝ :=
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j
  f w - (1 / 3 : ℝ) * marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w)

private theorem projMod3Pow_add_kernel (j r : ℕ) (w : ZMod (3 ^ (j + 1))) :
    have := neZero_three_pow (j + 1)
    have := neZero_three_pow j
    projMod3Pow (j + 1) j (Nat.le_succ j) (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) =
      projMod3Pow (j + 1) j (Nat.le_succ j) w := by
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j
  rw [map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

private theorem stdChar_add_kernel_sum_zero (j : ℕ) {ξ : ZMod (3 ^ (j + 1))} (hndvd : ¬ 3 ∣ ξ.val) :
    have := neZero_three_pow (j + 1)
    ∑ r ∈ Finset.range 3, stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) = 0 := by
  have := neZero_three_pow (j + 1)
  let ω : ℂ := stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1))))
  have hpow : ∀ r : ℕ,
      stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) = ω ^ r := by
    intro r
    induction r with
    | zero => simp [ω]
    | succ r ih =>
      have hnat : 3 ^ j * (r + 1) = 3 ^ j * r + 3 ^ j := by ring
      have hmul : ξ * ((3 ^ j * (r + 1) : ℕ) : ZMod (3 ^ (j + 1))) =
          ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))) +
            ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) := by
        rw [hnat, Nat.cast_add, mul_add]
      rw [hmul, stdChar_add (3 ^ (j + 1)), ih]
      exact (pow_succ ω r).symm
  have hsum_ω :
      ∑ r ∈ Finset.range 3, stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) =
        1 + ω + ω ^ 2 := by
    simp only [hpow, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one]
  have hω3 : ω ^ 3 = 1 := by
    rw [← hpow 3]
    have h3j : 3 ^ j * 3 = 3 ^ (j + 1) := by ring
    rw [h3j, ZMod.natCast_self, mul_zero, stdChar_zero]
  have hω_ne : ω ≠ 1 := by
    intro h1
    dsimp [ω] at h1
    unfold stdChar at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hM_ne : ((3 ^ (j + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
    have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hk_eq : ((ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val : ℝ) =
        (k : ℝ) * ((3 ^ (j + 1) : ℕ) : ℝ) := by
      have hmul := congrArg (fun z : ℂ => z * ((3 ^ (j + 1) : ℕ) : ℂ)) hk
      have hL : (2 * Real.pi * Complex.I *
          (((ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val : ℕ) : ℂ) /
            ((3 ^ (j + 1) : ℕ) : ℂ)) * ((3 ^ (j + 1) : ℕ) : ℂ) =
          (2 * Real.pi * Complex.I) *
            (((ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val : ℕ) : ℂ) := by
        rw [div_mul_cancel₀ _ hM_ne]
      have hR : ((k : ℂ) * (2 * Real.pi * Complex.I)) * ((3 ^ (j + 1) : ℕ) : ℂ) =
          (2 * Real.pi * Complex.I) * ((k : ℂ) * ((3 ^ (j + 1) : ℕ) : ℂ)) := by ring
      rw [hL, hR] at hmul
      have hceq := mul_left_cancel₀ hpi_ne hmul
      have hre := congrArg Complex.re hceq
      have hc1 : (((ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val : ℕ) : ℂ).re =
          ((ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_re]
      have hc2 : ((k : ℂ) * ((3 ^ (j + 1) : ℕ) : ℂ)).re =
          (k : ℝ) * ((3 ^ (j + 1) : ℕ) : ℝ) := by
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [hc1, hc2] at hre
      exact hre
    have hval_lt : (ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val < 3 ^ (j + 1) := ZMod.val_lt _
    have hk0 : k = 0 := by
      have hM_pos : (0 : ℝ) < ((3 ^ (j + 1) : ℕ) : ℝ) := by positivity
      have hlt : (k : ℝ) * ((3 ^ (j + 1) : ℕ) : ℝ) < ((3 ^ (j + 1) : ℕ) : ℝ) := by
        rw [← hk_eq]; exact_mod_cast hval_lt
      have hge0 : (0 : ℝ) ≤ (k : ℝ) * ((3 ^ (j + 1) : ℕ) : ℝ) := by
        rw [← hk_eq]; positivity
      have hk_lt1 : k < 1 := by
        by_contra hc
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith
      have hk_ge0 : 0 ≤ k := by
        by_contra hc
        have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        nlinarith
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hk_eq
    have hv0 : (ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1)))).val = 0 := by exact_mod_cast hk_eq
    have hmod0 : (ξ.val * 3 ^ j) % 3 ^ (j + 1) = 0 := by
      have hcast : ξ * ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) =
          ((ξ.val * 3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast] at hv0
      exact hv0
    have hdvd : 3 ^ (j + 1) ∣ ξ.val * 3 ^ j := Nat.dvd_of_mod_eq_zero hmod0
    have hpow3 : 3 ^ (j + 1) = 3 ^ j * 3 := by ring
    have hdvd' : 3 ^ j * 3 ∣ 3 ^ j * ξ.val := by simpa [hpow3, mul_comm] using hdvd
    have h3dvd : 3 ∣ ξ.val := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide) j) hdvd'
    exact hndvd h3dvd
  have hprod : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    calc (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hω3
  rw [hsum_ω]
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hω_ne)

private theorem sum_fiber_eq_marginal3 (j : ℕ) (f : ZMod (3 ^ (j + 1)) → ℝ) (w : ZMod (3 ^ (j + 1))) :
    have := neZero_three_pow (j + 1)
    have := neZero_three_pow j
    ∑ r ∈ Finset.range 3, f (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) =
      marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) := by
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j
  unfold marginal3
  have hfib :
      (Finset.univ.filter fun x : ZMod (3 ^ (j + 1)) =>
        projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w) =
      (Finset.range 3).image (fun r => w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      have hdiff_proj : projMod3Pow (j + 1) j (Nat.le_succ j) (x - w) = 0 := by
        rw [map_sub, hx, sub_self]
      have hdvd : ((3 ^ j : ℕ) : ℤ) ∣ ((x - w).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have h1 : projMod3Pow (j + 1) j (Nat.le_succ j) (((x - w).val : ℕ) : ZMod (3 ^ (j + 1))) =
            (((x - w).val : ℕ) : ZMod (3 ^ j)) := map_natCast _ _
        rw [ZMod.natCast_zmod_val] at h1
        have h2 : (((x - w).val : ℕ) : ZMod (3 ^ j)) = 0 := h1.symm.trans hdiff_proj
        simpa using h2
      have hdvd_nat : 3 ^ j ∣ (x - w).val := Int.ofNat_dvd.mp hdvd
      obtain ⟨r, hr_eq⟩ := hdvd_nat
      have hr_lt : r < 3 := by
        have hlt : 3 ^ j * r < 3 ^ (j + 1) := by rw [← hr_eq]; exact ZMod.val_lt _
        rw [pow_succ] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨r, hr_lt, ?_⟩
      have hcast : ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))) = x - w := by
        rw [← hr_eq, ZMod.natCast_zmod_val]
      rw [hcast]
      ring
    · rintro ⟨r, _, rfl⟩
      exact projMod3Pow_add_kernel j r w
  have hinj : Set.InjOn (fun r => w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) (Finset.range 3) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hlt1 : r₁ < 3 := Finset.mem_range.mp hr₁
    have hlt2 : r₂ < 3 := Finset.mem_range.mp hr₂
    have hsub : ((3 ^ j * r₁ : ℕ) : ZMod (3 ^ (j + 1))) =
        ((3 ^ j * r₂ : ℕ) : ZMod (3 ^ (j + 1))) := add_left_cancel heq
    have hval := congrArg ZMod.val hsub
    have hm1 : 3 ^ j * r₁ < 3 ^ (j + 1) := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left hlt1 (pow_pos (by decide) j)
    have hm2 : 3 ^ j * r₂ < 3 ^ (j + 1) := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left hlt2 (pow_pos (by decide) j)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at hval
    exact Nat.mul_left_cancel (pow_pos (by decide) j) hval
  rw [← Finset.sum_filter, hfib, Finset.sum_image hinj]

/-- Fourier transform of `liftDiff j f` vanishes at `3 ∣ ξ.val` and preserves all primitive modes. -/
theorem zmodFT_liftDiff (j : ℕ) (f : ZMod (3 ^ (j + 1)) → ℝ) (ξ : ZMod (3 ^ (j + 1))) :
    have := neZero_three_pow (j + 1)
    zmodFT (3 ^ (j + 1)) (liftDiff j f) ξ =
      if 3 ∣ ξ.val then 0 else zmodFT (3 ^ (j + 1)) f ξ := by
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j
  unfold zmodFT liftDiff
  have hsplit :
      ∑ w : ZMod (3 ^ (j + 1)),
        ((f w - (1 / 3 : ℝ) * marginal3 (j + 1) j (Nat.le_succ j) f
          (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℝ) : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w) =
      (∑ w : ZMod (3 ^ (j + 1)), (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w)) -
        (1 / 3 : ℂ) * ∑ w : ZMod (3 ^ (j + 1)),
          (marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
            stdChar (3 ^ (j + 1)) (ξ * w) := by
    have hsum1 :
        ∑ w : ZMod (3 ^ (j + 1)),
          ((f w - (1 / 3 : ℝ) * marginal3 (j + 1) j (Nat.le_succ j) f
            (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℝ) : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w) =
        ∑ w : ZMod (3 ^ (j + 1)), ((f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w) -
          (1 / 3 : ℂ) * ((marginal3 (j + 1) j (Nat.le_succ j) f
            (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w))) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      push_cast; ring
    have hmul_sum :
        (1 / 3 : ℂ) * ∑ w : ZMod (3 ^ (j + 1)),
            (marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
              stdChar (3 ^ (j + 1)) (ξ * w) =
          ∑ w : ZMod (3 ^ (j + 1)),
            (1 / 3 : ℂ) * ((marginal3 (j + 1) j (Nat.le_succ j) f
              (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w)) :=
      Finset.mul_sum _ _ _
    rw [hsum1, Finset.sum_sub_distrib, hmul_sum]
  refine hsplit.trans ?_
  by_cases hdvd : 3 ∣ ξ.val
  · simp only [hdvd, ↓reduceIte]
    have hξ0 : ∀ r : ℕ, ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))) = 0 := by
      intro r
      obtain ⟨q, hq⟩ := hdvd
      have h3N : 3 ^ (j + 1) = 3 * 3 ^ j := by ring
      have hnat : ξ.val * (3 ^ j * r) = 3 ^ (j + 1) * (q * r) := by rw [hq, h3N]; ring
      rw [← ZMod.natCast_zmod_val ξ, ← Nat.cast_mul, hnat, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hshift_f :
        (∑ w : ZMod (3 ^ (j + 1)), (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w)) =
          (1 / 3 : ℂ) * ∑ w : ZMod (3 ^ (j + 1)),
            (marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
              stdChar (3 ^ (j + 1)) (ξ * w) := by
      have havg :
          ∑ r ∈ Finset.range 3,
            ∑ w : ZMod (3 ^ (j + 1)), (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w) =
          ∑ w : ZMod (3 ^ (j + 1)),
            (marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
              stdChar (3 ^ (j + 1)) (ξ * w) := by
        have hcomp : ∀ r : ℕ,
            ∑ w : ZMod (3 ^ (j + 1)), (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w) =
            ∑ w : ZMod (3 ^ (j + 1)),
              (f (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) : ℂ) *
                stdChar (3 ^ (j + 1)) (ξ * w) := by
          intro r
          rw [← Equiv.sum_comp (Equiv.addRight ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))
            (fun w => (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w))]
          refine Finset.sum_congr rfl fun w _ => ?_
          dsimp only [Equiv.coe_addRight]
          have hex : ξ * (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) = ξ * w := by
            rw [mul_add, hξ0 r, add_zero]
          rw [hex]
        calc ∑ r ∈ Finset.range 3,
              ∑ w : ZMod (3 ^ (j + 1)), (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w)
            = ∑ r ∈ Finset.range 3,
                ∑ w : ZMod (3 ^ (j + 1)),
                  (f (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) : ℂ) *
                    stdChar (3 ^ (j + 1)) (ξ * w) :=
              Finset.sum_congr rfl fun r _ => hcomp r
          _ = ∑ w : ZMod (3 ^ (j + 1)),
                (∑ r ∈ Finset.range 3,
                  (f (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) : ℂ)) *
                  stdChar (3 ^ (j + 1)) (ξ * w) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ w : ZMod (3 ^ (j + 1)),
                (marginal3 (j + 1) j (Nat.le_succ j) f
                  (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
                  stdChar (3 ^ (j + 1)) (ξ * w) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [← Complex.ofReal_sum, sum_fiber_eq_marginal3 j f w]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at havg
      calc ∑ w : ZMod (3 ^ (j + 1)), (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w)
          = (1 / 3 : ℂ) * (((3 : ℕ) : ℂ) *
              ∑ w : ZMod (3 ^ (j + 1)), (f w : ℂ) * stdChar (3 ^ (j + 1)) (ξ * w)) := by
            norm_num; ring
        _ = (1 / 3 : ℂ) * ∑ w : ZMod (3 ^ (j + 1)),
              (marginal3 (j + 1) j (Nat.le_succ j) f
                (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
                stdChar (3 ^ (j + 1)) (ξ * w) := by rw [havg]
    exact sub_eq_zero.mpr hshift_f
  · simp only [hdvd, ↓reduceIte]
    have hm_zero :
        ∑ w : ZMod (3 ^ (j + 1)),
          (marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
            stdChar (3 ^ (j + 1)) (ξ * w) = 0 := by
      let S_mrg : ℂ := ∑ w : ZMod (3 ^ (j + 1)),
        (marginal3 (j + 1) j (Nat.le_succ j) f (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
          stdChar (3 ^ (j + 1)) (ξ * w)
      have h3m : (3 : ℂ) * S_mrg = 0 := by
        have hconst : (3 : ℂ) * S_mrg =
            ∑ r ∈ Finset.range 3, ∑ w : ZMod (3 ^ (j + 1)),
              (marginal3 (j + 1) j (Nat.le_succ j) f
                (projMod3Pow (j + 1) j (Nat.le_succ j) (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))) : ℂ) *
                stdChar (3 ^ (j + 1)) (ξ * (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))) := by
          have h3s : (3 : ℂ) * S_mrg = ∑ _r ∈ Finset.range 3, S_mrg := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
          rw [h3s]
          refine Finset.sum_congr rfl fun r _ => ?_
          exact (Equiv.sum_comp (Equiv.addRight ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))
            (fun w => (marginal3 (j + 1) j (Nat.le_succ j) f
              (projMod3Pow (j + 1) j (Nat.le_succ j) w) : ℂ) *
              stdChar (3 ^ (j + 1)) (ξ * w))).symm
        rw [hconst]
        have hfac :
            ∑ r ∈ Finset.range 3, ∑ w : ZMod (3 ^ (j + 1)),
              (marginal3 (j + 1) j (Nat.le_succ j) f
                (projMod3Pow (j + 1) j (Nat.le_succ j) (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))) : ℂ) *
                stdChar (3 ^ (j + 1)) (ξ * (w + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1))))) =
            S_mrg *
              ∑ r ∈ Finset.range 3,
                stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) := by
          dsimp [S_mrg]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [projMod3Pow_add_kernel, mul_add, stdChar_add (3 ^ (j + 1))]
          ring
        rw [hfac, stdChar_add_kernel_sum_zero j hdvd, mul_zero]
      exact (mul_eq_zero.mp h3m).resolve_left (by norm_num)
    rw [hm_zero, mul_zero, sub_zero]

/-- Explicit expansion of `syracIterScaledNat B l` as a finite sum over tuple indices. -/
theorem syracIterScaledNat_eq_sum (B : ℕ) (l : List ℕ) :
    syracIterScaledNat B l =
      ∑ r ∈ Finset.range l.length, 3 ^ r * 2 ^ (B - (l.take (r + 1)).sum) := by
  induction l generalizing B with
  | nil => simp [syracIterScaledNat]
  | cons a l ih =>
    simp only [syracIterScaledNat_cons, List.length_cons, Finset.sum_range_succ', pow_zero,
      one_mul, List.take_succ_cons, List.take_zero, List.sum_nil, List.sum_cons, add_zero]
    rw [ih (B - a), Finset.mul_sum]
    have htail :
        (∑ r ∈ Finset.range l.length,
          3 ^ (r + 1) * 2 ^ (B - (a + (l.take (r + 1)).sum))) =
          ∑ r ∈ Finset.range l.length,
            3 * (3 ^ r * 2 ^ ((B - a) - (l.take (r + 1)).sum)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.sub_add_eq, pow_succ']
      ring
    rw [htail, add_comm]

/-- Exact rational Syracuse affine offset `S_m(a) / 2^{A_m} = ∑_{r < m} 3^r / 2^{A_{r+1}}`
    appearing in Tao (2022), Section 6 / Lemma 6.2. -/
def syracOffsetRat (l : List ℕ) : ℚ :=
  (syracIterScaledNat l.sum l : ℚ) / (2 : ℚ) ^ l.sum

theorem syracOffsetRat_eq_sum (l : List ℕ) :
    syracOffsetRat l = ∑ r ∈ Finset.range l.length, (3 : ℚ) ^ r / (2 : ℚ) ^ (l.take (r + 1)).sum := by
  unfold syracOffsetRat
  rw [syracIterScaledNat_eq_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hle : (l.take (r + 1)).sum ≤ l.sum := by
    have hs := congrArg List.sum (List.take_append_drop (r + 1) l)
    rw [List.sum_append] at hs
    omega
  set d := l.sum - (l.take (r + 1)).sum
  have hadd : l.sum = d + (l.take (r + 1)).sum := (Nat.sub_add_cancel hle).symm
  rw [hadd]; push_cast; rw [pow_add]
  have h2ne : (2 : ℚ) ^ (l.take (r + 1)).sum ≠ 0 := by positivity
  have h2ne' : (2 : ℚ) ^ d ≠ 0 := by positivity
  field_simp [h2ne, h2ne']

/-- **Tao (2022), Lemma 6.2 (`inj`, rational formulation):**
    Distinct positive valuation tuples of the same length produce distinct rational offsets
    `∑_{r < m} 3^r / 2^{A_{r+1}}`. -/
theorem tao_lemma_6_2_injectivity_rat {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (hpos₁ : ∀ a ∈ l₁, 1 ≤ a) (hpos₂ : ∀ a ∈ l₂, 1 ≤ a)
    (heq : syracOffsetRat l₁ = syracOffsetRat l₂) : l₁ = l₂ := by
  cases l₁ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a₁ t₁ =>
    cases l₂ with
    | nil => simp at hlen
    | cons a₂ t₂ =>
      let l₁ := a₁ :: t₁
      let l₂ := a₂ :: t₂
      have hodd₁ : syracIterScaledNat l₁.sum l₁ % 2 = 1 :=
        syracIterScaledNat_odd_of_ne_nil (by simp [l₁]) hpos₁
      have hodd₂ : syracIterScaledNat l₂.sum l₂ % 2 = 1 :=
        syracIterScaledNat_odd_of_ne_nil (by simp [l₂]) hpos₂
      have hq : (syracIterScaledNat l₁.sum l₁ : ℚ) / (2 : ℚ) ^ l₁.sum =
          (syracIterScaledNat l₂.sum l₂ : ℚ) / (2 : ℚ) ^ l₂.sum := heq
      have h2₁ : (2 : ℚ) ^ l₁.sum ≠ 0 := by positivity
      have h2₂ : (2 : ℚ) ^ l₂.sum ≠ 0 := by positivity
      rw [div_eq_div_iff h2₁ h2₂] at hq
      have hnat : syracIterScaledNat l₁.sum l₁ * 2 ^ l₂.sum =
          syracIterScaledNat l₂.sum l₂ * 2 ^ l₁.sum := by exact_mod_cast hq
      have hpow_le : ∀ {u₁ u₂ e₁ e₂ : ℕ}, u₁ % 2 = 1 → u₂ % 2 = 1 →
          u₁ * 2 ^ e₂ = u₂ * 2 ^ e₁ → e₁ = e₂ := by
        intro u₁ u₂ e₁ e₂ hu₁ hu₂ hm
        have hcop₁ : Nat.Coprime u₁ (2 ^ e₁) :=
          (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hu₁)).symm.pow_right e₁
        have hcop₂ : Nat.Coprime u₂ (2 ^ e₂) :=
          (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hu₂)).symm.pow_right e₂
        have hd₁ : 2 ^ e₁ ∣ 2 ^ e₂ := hcop₁.symm.dvd_of_dvd_mul_left ⟨u₂, hm.trans (mul_comm u₂ (2 ^ e₁))⟩
        have hd₂ : 2 ^ e₂ ∣ 2 ^ e₁ := hcop₂.symm.dvd_of_dvd_mul_left ⟨u₁, hm.symm.trans (mul_comm u₁ (2 ^ e₂))⟩
        exact Nat.pow_right_injective (by decide : 1 < 2) (Nat.dvd_antisymm hd₁ hd₂)
      have hsum_eq : l₁.sum = l₂.sum := hpow_le hodd₁ hodd₂ hnat
      have hnat' : syracIterScaledNat l₁.sum l₁ * 2 ^ l₂.sum =
          syracIterScaledNat l₂.sum l₂ * 2 ^ l₂.sum := by
        calc syracIterScaledNat l₁.sum l₁ * 2 ^ l₂.sum
            = syracIterScaledNat l₂.sum l₂ * 2 ^ l₁.sum := hnat
          _ = syracIterScaledNat l₂.sum l₂ * 2 ^ l₂.sum := by rw [hsum_eq]
      have hscaled_eq : syracIterScaledNat l₁.sum l₁ = syracIterScaledNat l₂.sum l₂ :=
        Nat.mul_right_cancel (pow_pos (by decide : 0 < 2) l₂.sum) hnat'
      exact syracIterScaledNat_injective hlen hsum_eq hpos₁ hpos₂ hscaled_eq

/-- Prefix-good condition ensuring every prefix of `l` stays above drift slope `7 / 4` up to slack `D₀`. -/
def PrefixGood (D₀ : ℕ) (l : List ℕ) : Prop :=
  ∀ r : ℕ, r < l.length → 7 * (r + 1) ≤ 4 * (l.take (r + 1)).sum + 4 * D₀

theorem syracIterScaledNat_le_of_prefixGood {D₀ : ℕ} {l : List ℕ} (hpg : PrefixGood D₀ l) :
    syracIterScaledNat l.sum l ≤ l.length * 2 ^ D₀ * 2 ^ l.sum := by
  rw [syracIterScaledNat_eq_sum]
  calc ∑ r ∈ Finset.range l.length, 3 ^ r * 2 ^ (l.sum - (l.take (r + 1)).sum)
      ≤ ∑ _r ∈ Finset.range l.length, 2 ^ D₀ * 2 ^ l.sum := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr_lt : r < l.length := Finset.mem_range.mp hr
        have hpg_r : 7 * (r + 1) ≤ 4 * (l.take (r + 1)).sum + 4 * D₀ := hpg r hr_lt
        have h3_pow4 : (3 ^ r) ^ 4 ≤ (2 ^ ((l.take (r + 1)).sum + D₀)) ^ 4 := by
          have h81 : 3 ^ 4 ≤ 2 ^ 7 := by decide
          calc (3 ^ r) ^ 4 = (3 ^ 4) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm r 4]
            _ ≤ (2 ^ 7) ^ r := Nat.pow_le_pow_left h81 r
            _ = 2 ^ (7 * r) := by rw [← pow_mul]
            _ ≤ 2 ^ (4 * ((l.take (r + 1)).sum + D₀)) :=
                Nat.pow_le_pow_right (by decide) (by omega)
            _ = (2 ^ ((l.take (r + 1)).sum + D₀)) ^ 4 := by rw [← pow_mul, mul_comm]
        have h3_le : 3 ^ r ≤ 2 ^ ((l.take (r + 1)).sum + D₀) :=
          (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp h3_pow4
        have hsum_le : (l.take (r + 1)).sum ≤ l.sum := by
          conv_rhs => rw [← List.take_append_drop (r + 1) l]
          rw [List.sum_append]
          exact Nat.le_add_right _ _
        calc 3 ^ r * 2 ^ (l.sum - (l.take (r + 1)).sum)
            ≤ 2 ^ ((l.take (r + 1)).sum + D₀) * 2 ^ (l.sum - (l.take (r + 1)).sum) :=
              Nat.mul_le_mul_right _ h3_le
          _ = 2 ^ D₀ * (2 ^ (l.take (r + 1)).sum * 2 ^ (l.sum - (l.take (r + 1)).sum)) := by
              rw [pow_add]; ring
          _ = 2 ^ D₀ * 2 ^ l.sum := by
              rw [← pow_add, Nat.add_sub_cancel' hsum_le]
    _ = l.length * 2 ^ D₀ * 2 ^ l.sum := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

private theorem list_map_pow_prod_r (t : ℝ) (l : List ℕ) :
    (l.map fun a => t ^ a).prod = t ^ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.prod_cons, ih, pow_add]

private theorem geomRealTupleExpect_mono_of_bd (m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (G₁ G₂ : List ℕ → ℝ)
    (h1 : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → 0 ≤ G₁ l ∧ G₁ l ≤ B)
    (h2 : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → 0 ≤ G₂ l ∧ G₂ l ≤ B)
    (hle : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → G₁ l ≤ G₂ l) :
    geomRealTupleExpect m G₁ ≤ geomRealTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact hle [] rfl fun _ hm => by simp at hm
  | succ m ih =>
    simp only [geomRealTupleExpect, geomRealExpect]
    have hgeom : Summable (fun k : ℕ => (B / 2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / 2)
    have hs : ∀ G : List ℕ → ℝ,
        (∀ l, l.length = m + 1 → (∀ c ∈ l, 1 ≤ c) → 0 ≤ G l ∧ G l ≤ B) →
        Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => G ((k + 1) :: l))) := by
      intro G hG
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity)
        (geomRealTupleExpect_nonneg fun l hl hm => (hG _ (by simp [hl]) fun x hx =>
          by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem]).1))
        (fun k => ?_) hgeom
      have hle_B : geomRealTupleExpect m (fun l => G ((k + 1) :: l)) ≤ B :=
        geomRealTupleExpect_le_const m B hB _ fun l hl hm => hG _ (by simp [hl]) fun x hx =>
          by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem]
      rw [pow_succ]
      calc (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * geomRealTupleExpect m (fun l => G ((k + 1) :: l))
          ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * B := mul_le_mul_of_nonneg_left hle_B (by positivity)
        _ = (B / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    refine (hs G₁ h1).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (ih _ _
      (fun l hl hm => h1 _ (by simp [hl]) fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem])
      (fun l hl hm => h2 _ (by simp [hl]) fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem])
      (fun l hl hm => hle _ (by simp [hl]) fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem]))
      (by positivity)) (hs G₂ h2)

/-- Tilted `3 / 4` Chernoff bound for prefix downward deviations `4 * l.sum + 4 * D₀ < 7 * k`. -/
theorem geomRealTupleExpect_tilted_lower_chernoff (k D₀ : ℕ) :
    geomRealTupleExpect k (fun l => if 4 * l.sum + 4 * D₀ < 7 * k then (1 : ℝ) else 0) ≤
      (3 / 4 : ℝ) ^ D₀ := by
  classical
  by_cases h4D : 7 * k ≤ 4 * D₀
  · have hzero0 : geomRealTupleExpect k (fun _ => (0 : ℝ)) = 0 := by
      rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
        geomRealTupleExpect_mul_left, zero_mul]
    have hzero :
        geomRealTupleExpect k (fun l => if 4 * l.sum + 4 * D₀ < 7 * k then (1 : ℝ) else 0) = 0 := by
      calc geomRealTupleExpect k (fun l => if 4 * l.sum + 4 * D₀ < 7 * k then (1 : ℝ) else 0)
          = geomRealTupleExpect k (fun _ => (0 : ℝ)) := by
            refine geomRealTupleExpect_congr_len_r _ _ _ fun l _ _ => ?_
            have hnot : ¬ 4 * l.sum + 4 * D₀ < 7 * k := by omega
            simp [hnot]
        _ = 0 := hzero0
    rw [hzero]; positivity
  · have hlt : 4 * D₀ < 7 * k := Nat.lt_of_not_ge h4D
    let E : ℕ := (7 * k - 4 * D₀ - 1) / 4
    have hind := geomRealTupleExpect_indicator_le_prod (m := k)
      (P := fun l => 4 * l.sum + 4 * D₀ < 7 * k)
      (f := fun a => (3 / 4 : ℝ) ^ a) (C := (4 / 3 : ℝ) ^ E)
      (by positivity) (fun _ => by positivity)
      (summable_geomRealExpect_pow_ratio (by norm_num) (by norm_num))
      (fun l _ _ hP => by
        have hsum_le : l.sum ≤ E := by dsimp [E]; omega
        rw [list_map_pow_prod_r]
        have hpow : (3 / 4 : ℝ) ^ E ≤ (3 / 4 : ℝ) ^ l.sum :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hsum_le
        calc (1 : ℝ) = (4 / 3 : ℝ) ^ E * (3 / 4 : ℝ) ^ E := by rw [← mul_pow]; norm_num
          _ ≤ (4 / 3 : ℝ) ^ E * (3 / 4 : ℝ) ^ l.sum :=
              mul_le_mul_of_nonneg_left hpow (by positivity))
    rw [geomRealExpect_pow_ratio (by norm_num) (by norm_num)] at hind
    rw [show ((3 / 4 : ℝ) / (2 - 3 / 4) : ℝ) = 3 / 5 by norm_num] at hind
    have h4pow : ((4 / 3 : ℝ) ^ E * (3 / 5 : ℝ) ^ k) ^ 4 ≤ ((3 / 4 : ℝ) ^ D₀) ^ 4 := by
      have h4E : 4 * E ≤ 7 * k - 4 * D₀ := by dsimp [E]; omega
      have hE_le : ((4 / 3 : ℝ) ^ E) ^ 4 ≤ (4 / 3 : ℝ) ^ (7 * k - 4 * D₀) := by
        rw [← pow_mul, mul_comm E 4]
        exact pow_le_pow_right₀ (by norm_num) h4E
      have hsub : 7 * k - 4 * D₀ + 4 * D₀ = 7 * k := Nat.sub_add_cancel hlt.le
      have hsplit : (4 / 3 : ℝ) ^ (7 * k - 4 * D₀) =
          (4 / 3 : ℝ) ^ (7 * k) * (3 / 4 : ℝ) ^ (4 * D₀) := by
        calc (4 / 3 : ℝ) ^ (7 * k - 4 * D₀)
            = (4 / 3 : ℝ) ^ (7 * k - 4 * D₀) * ((4 / 3 : ℝ) ^ (4 * D₀) * (3 / 4 : ℝ) ^ (4 * D₀)) := by
              rw [← mul_pow]; norm_num
          _ = ((4 / 3 : ℝ) ^ (7 * k - 4 * D₀) * (4 / 3 : ℝ) ^ (4 * D₀)) * (3 / 4 : ℝ) ^ (4 * D₀) := by
              ring
          _ = (4 / 3 : ℝ) ^ (7 * k) * (3 / 4 : ℝ) ^ (4 * D₀) := by
              rw [← pow_add, hsub]
      have hratio : (4 / 3 : ℝ) ^ (7 * k) * (3 / 5 : ℝ) ^ (4 * k) ≤ 1 := by
        calc (4 / 3 : ℝ) ^ (7 * k) * (3 / 5 : ℝ) ^ (4 * k)
            = ((4 / 3 : ℝ) ^ 7) ^ k * ((3 / 5 : ℝ) ^ 4) ^ k := by rw [← pow_mul, ← pow_mul]
          _ = ((4 / 3 : ℝ) ^ 7 * (3 / 5 : ℝ) ^ 4) ^ k := (mul_pow _ _ k).symm
          _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      calc ((4 / 3 : ℝ) ^ E * (3 / 5 : ℝ) ^ k) ^ 4
          = ((4 / 3 : ℝ) ^ E) ^ 4 * ((3 / 5 : ℝ) ^ k) ^ 4 := mul_pow _ _ 4
        _ = ((4 / 3 : ℝ) ^ E) ^ 4 * (3 / 5 : ℝ) ^ (4 * k) := by rw [← pow_mul (3 / 5 : ℝ) k 4, mul_comm k 4]
        _ ≤ (4 / 3 : ℝ) ^ (7 * k - 4 * D₀) * (3 / 5 : ℝ) ^ (4 * k) :=
            mul_le_mul_of_nonneg_right hE_le (by positivity)
        _ = ((4 / 3 : ℝ) ^ (7 * k) * (3 / 5 : ℝ) ^ (4 * k)) * (3 / 4 : ℝ) ^ (4 * D₀) := by
            rw [hsplit]; ring
        _ ≤ 1 * (3 / 4 : ℝ) ^ (4 * D₀) := mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = ((3 / 4 : ℝ) ^ D₀) ^ 4 := by rw [one_mul, ← pow_mul, mul_comm D₀ 4]
    have h4root : (4 / 3 : ℝ) ^ E * (3 / 5 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ D₀ :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp h4pow
    exact le_trans hind h4root

theorem geomRealTupleExpect_prefixBad_union (m D₀ : ℕ) :
    letI : DecidablePred (PrefixGood D₀) := Classical.decPred _
    geomRealTupleExpect m (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) ≤
      (m : ℝ) * (3 / 4 : ℝ) ^ D₀ := by
  classical
  have himp : ∀ l : List ℕ, l.length = m → (∀ c ∈ l, 1 ≤ c) →
      (if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) ≤
        ∑ r ∈ Finset.range m, if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0 := by
    intro l hlen _
    by_cases hp : PrefixGood D₀ l
    · simp only [hp, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · simp only [hp, not_false_eq_true, ↓reduceIte]
      dsimp [PrefixGood] at hp
      push Not at hp
      obtain ⟨r, hr, hbad⟩ := hp
      have hrm : r ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (s := Finset.range m)
        (f := fun i => if 4 * (l.take (i + 1)).sum + 4 * D₀ < 7 * (i + 1) then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) hrm
      simpa [hbad] using hle
  have hmono := geomRealTupleExpect_mono_of_bd m (max 1 (m : ℝ)) (by positivity)
    (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0)
    (fun l => ∑ r ∈ Finset.range m,
      if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0)
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
    (fun l _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num,
      calc ∑ _r ∈ Finset.range m, _ ≤ ∑ _r ∈ Finset.range m, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (m : ℝ) := by simp
        _ ≤ max 1 (m : ℝ) := le_max_right _ _⟩)
    himp
  rw [geomRealTupleExpect_finset_sum_of_bd (Finset.range m) m 1 (by norm_num)
    (fun r l => if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0)
    (fun _ _ _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)] at hmono
  have hterm : ∀ r ∈ Finset.range m,
      geomRealTupleExpect m
        (fun l => if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0) ≤
      (3 / 4 : ℝ) ^ D₀ := by
    intro r hr
    have hr1 : r + 1 ≤ m := by exact Nat.succ_le_of_lt (Finset.mem_range.mp hr)
    have hm : m = (r + 1) + (m - (r + 1)) := by omega
    rw [hm]
    have hcon : geomRealTupleExpect ((r + 1) + (m - (r + 1)))
        (fun l => if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0) =
        geomRealTupleExpect ((r + 1) + (m - (r + 1)))
          (fun l => if 4 * (l.take (r + 1)).sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0) := rfl
    rw [geomRealTupleExpect_append_split (r + 1) (m - (r + 1))
      (fun l₁ _ => if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0)]
    have hconst1 : (fun l₁ : List ℕ => geomRealTupleExpect (m - (r + 1))
        (fun _ => if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0)) =
        fun l₁ => if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0 := by
      funext l₁
      rw [show (fun _ : List ℕ => if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0) =
          fun _ => (if 4 * l₁.sum + 4 * D₀ < 7 * (r + 1) then (1 : ℝ) else 0) * 1 by funext _; ring,
        geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
    simp_rw [hconst1]
    exact geomRealTupleExpect_tilted_lower_chernoff (r + 1) D₀
  calc geomRealTupleExpect m (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0)
      ≤ ∑ _r ∈ Finset.range m, (3 / 4 : ℝ) ^ D₀ := le_trans hmono (Finset.sum_le_sum hterm)
    _ = (m : ℝ) * (3 / 4 : ℝ) ^ D₀ := by simp

/-- Finite set of `m`-tuples with entries in `Finset.Icc 1 B`. -/
def boundedTuples (B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (Finset.Icc 1 B).biUnion fun a => (boundedTuples B m).image (fun l => a :: l)

theorem mem_boundedTuples_iff {B m : ℕ} {l : List ℕ} :
    l ∈ boundedTuples B m ↔ l.length = m ∧ ∀ a ∈ l, 1 ≤ a ∧ a ≤ B := by
  induction m generalizing l with
  | zero =>
    simp only [boundedTuples, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by simp at h⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ m ih =>
    simp only [boundedTuples, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨ha1, haB⟩, l', hl', rfl⟩
      rw [ih] at hl'
      refine ⟨by simp [hl'.1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨ha1, haB⟩
      · exact hl'.2 x hm
    · rintro ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons a l' =>
        have ha := hmem a (by simp)
        refine ⟨a, ha, l', (ih).mpr ⟨by simp at hlen; exact hlen,
          fun x hx => hmem x (by simp [hx])⟩, rfl⟩

private theorem geomRealTupleExpect_eq_finset_sum_of_sum_eq (m S B : ℕ) (hSB : S ≤ B)
    (P : List ℕ → Prop) [DecidablePred P] :
    geomRealTupleExpect m (fun l => if l.sum = S ∧ P l then (1 : ℝ) else 0) =
      (((boundedTuples B m).filter (fun l => l.sum = S ∧ P l)).card : ℝ) * (1 / 2 : ℝ) ^ S := by
  induction m generalizing S P with
  | zero =>
    cases S with
    | zero =>
      by_cases hP : P []
      · have hf : (boundedTuples B 0).filter (fun l => l.sum = 0 ∧ P l) = {[]} := by
          ext l
          simp only [boundedTuples, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl, _⟩; rfl
          · rintro rfl; exact ⟨rfl, by simp, hP⟩
        rw [hf]; simp [geomRealTupleExpect, hP]
      · have hf : (boundedTuples B 0).filter (fun l => l.sum = 0 ∧ P l) = ∅ := by
          ext l
          simp only [boundedTuples, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false]
          rintro ⟨rfl, _, hp⟩
          exact hP hp
        rw [hf]; simp [geomRealTupleExpect, hP]
    | succ S =>
      have hf : (boundedTuples B 0).filter (fun l => l.sum = S + 1 ∧ P l) = ∅ := by
        ext l
        simp only [boundedTuples, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
          iff_false]
        rintro ⟨rfl, hsum, _⟩
        simp at hsum
      rw [hf]; simp [geomRealTupleExpect]
  | succ m ih =>
    simp only [geomRealTupleExpect]
    have hcut : ∀ k : ℕ, S ≤ k →
        geomRealTupleExpect m
          (fun l => if ((k + 1) :: l).sum = S ∧ P ((k + 1) :: l) then (1 : ℝ) else 0) = 0 := by
      intro k hk
      have hz0 : geomRealTupleExpect m (fun _ => (0 : ℝ)) = 0 := by
        rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
          geomRealTupleExpect_mul_left, zero_mul]
      calc geomRealTupleExpect m
            (fun l => if ((k + 1) :: l).sum = S ∧ P ((k + 1) :: l) then (1 : ℝ) else 0)
          = geomRealTupleExpect m (fun _ => (0 : ℝ)) := by
            refine geomRealTupleExpect_congr_len_r _ _ _ fun l _ _ => ?_
            simp [List.sum_cons, show ¬ k + 1 + l.sum = S by omega]
        _ = 0 := hz0
    let gStep : ℕ → ℝ := fun a =>
      geomRealTupleExpect m (fun l => if (a :: l).sum = S ∧ P (a :: l) then (1 : ℝ) else 0)
    have hgStep_bd : ∀ a, 1 ≤ a → |gStep a| ≤ 1 := fun a _ => by
      have h0 : 0 ≤ gStep a := geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
      have h1 : gStep a ≤ 1 := geomRealTupleExpect_le_const m 1 (by norm_num) _
        fun _ _ _ => by split_ifs <;> constructor <;> norm_num
      rw [abs_of_nonneg h0]; exact h1
    have hsum_finite :
        geomRealExpect gStep =
        ∑ k ∈ Finset.range B, (1 / 2 : ℝ) ^ (k + 1) *
          geomRealTupleExpect m (fun l => if (k + 1) + l.sum = S ∧ P ((k + 1) :: l) then (1 : ℝ) else 0) := by
      unfold geomRealExpect
      have hsumm : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * gStep (k + 1)) :=
        summable_geomRealExpect_of_bounded 1 hgStep_bd
      rw [← hsumm.sum_add_tsum_nat_add B]
      have htail0 : ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + B + 1) * gStep (r + B + 1) = 0 := by
        have hzero : (fun r : ℕ => (1 / 2 : ℝ) ^ (r + B + 1) * gStep (r + B + 1)) = fun _ => 0 := by
          funext r
          have hc := hcut (r + B) (by omega)
          change (1 / 2 : ℝ) ^ (r + B + 1) * geomRealTupleExpect m _ = 0
          rw [hc, mul_zero]
        rw [hzero, tsum_zero]
      rw [htail0, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rfl
    change geomRealExpect gStep = _
    rw [hsum_finite]
    have hterm_eq : ∀ k ∈ Finset.range B,
        (1 / 2 : ℝ) ^ (k + 1) *
          geomRealTupleExpect m (fun l => if (k + 1) + l.sum = S ∧ P ((k + 1) :: l) then (1 : ℝ) else 0) =
        (((boundedTuples B m).filter (fun l => l.sum = S - (k + 1) ∧ (k + 1 ≤ S ∧ P ((k + 1) :: l)))).card : ℝ) *
          (1 / 2 : ℝ) ^ S := by
      intro k hk
      by_cases hks : k + 1 ≤ S
      · have heq : (fun l : List ℕ => if (k + 1) + l.sum = S ∧ P ((k + 1) :: l) then (1 : ℝ) else 0) =
            fun l => if l.sum = S - (k + 1) ∧ (k + 1 ≤ S ∧ P ((k + 1) :: l)) then 1 else 0 := by
          funext l
          have hs_eq : (k + 1) + l.sum = S ↔ l.sum = S - (k + 1) := by omega
          simp only [hs_eq, hks, true_and]
        rw [heq, ih (S - (k + 1)) (by omega) (fun l => k + 1 ≤ S ∧ P ((k + 1) :: l))]
        rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hks]
      · have hzero_fn : (fun l : List ℕ => if (k + 1) + l.sum = S ∧ P ((k + 1) :: l) then (1 : ℝ) else 0) =
            fun _ => 0 := by
          funext l; simp [show ¬ (k + 1) + l.sum = S by omega]
        rw [hzero_fn, show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
          geomRealTupleExpect_mul_left, zero_mul, mul_zero]
        have hflt : (boundedTuples B m).filter (fun l => l.sum = S - (k + 1) ∧ (k + 1 ≤ S ∧ P ((k + 1) :: l))) = ∅ := by
          ext l; simp [hks]
        rw [hflt, Finset.card_empty, Nat.cast_zero, zero_mul]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul]
    congr 1
    have hcard_eq :
        ((boundedTuples B (m + 1)).filter (fun l => l.sum = S ∧ P l)) =
        (Finset.range B).biUnion fun k =>
          ((boundedTuples B m).filter (fun l => l.sum = S - (k + 1) ∧ (k + 1 ≤ S ∧ P ((k + 1) :: l)))).image
            (fun l => (k + 1) :: l) := by
      ext l
      simp only [Finset.mem_filter, mem_boundedTuples_iff, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hlen, hmem⟩, hsum, hP⟩
        cases l with
        | nil => simp at hlen
        | cons a l' =>
          have ha := hmem a (by simp)
          refine ⟨a - 1, by omega, l', ⟨⟨by simp at hlen; exact hlen,
            fun x hx => hmem x (by simp [hx])⟩, ?_, ?_⟩, ?_⟩
          · simp only [List.sum_cons] at hsum; omega
          · refine ⟨by simp only [List.sum_cons] at hsum; omega, ?_⟩
            rwa [show a - 1 + 1 = a by omega]
          · simp [show a - 1 + 1 = a by omega]
      · rintro ⟨k, hk, l', ⟨⟨hlen, hmem⟩, hsum, hks, hP⟩, rfl⟩
        refine ⟨⟨by simp [hlen], fun x hx => ?_⟩, ?_, hP⟩
        · rcases List.mem_cons.mp hx with rfl | hm
          · omega
          · exact hmem x hm
        · simp only [List.sum_cons]; omega
    rw [hcard_eq, Finset.card_biUnion]
    · norm_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (Finset.card_image_of_injective _ (fun _ _ h => List.cons_injective h)).symm
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun l h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨l₂, _, hcons⟩
      injection hcons with hhd _
      omega

private theorem rescaled_fiber_card_le {k j₀ S_B D₀ : ℕ} (_hj₀ : 1 ≤ j₀)
    [DecidablePred (PrefixGood D₀)] (u : ZMod (3 ^ k)) :
    (((boundedTuples S_B j₀).filter (fun l =>
      PrefixGood D₀ l ∧ l.sum = S_B ∧ syracIterOffset (halfMod3Pow k) l = u)).card : ℝ) ≤
      (j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ k + 1 := by
  have : NeZero (3 ^ k) := neZero_three_pow k
  let S_fin := (boundedTuples S_B j₀).filter (fun l =>
    PrefixGood D₀ l ∧ l.sum = S_B ∧ syracIterOffset (halfMod3Pow k) l = u)
  let Q : ℕ := 3 ^ k
  let M : ℕ := j₀ * 2 ^ D₀ * 2 ^ S_B
  let target : ZMod Q := (2 : ZMod Q) ^ S_B * u
  let qmap : List ℕ → ℕ := fun l => (syracIterScaledNat S_B l) / Q
  have hmap : ∀ l ∈ S_fin, qmap l ∈ Finset.range (M / Q + 1) := by
    intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hbd, hpg, hsum, _⟩
    have hle : syracIterScaledNat S_B l ≤ M := by
      have hlen : l.length = j₀ := (mem_boundedTuples_iff.mp hbd).1
      rw [← hsum]
      calc syracIterScaledNat l.sum l ≤ l.length * 2 ^ D₀ * 2 ^ l.sum :=
            syracIterScaledNat_le_of_prefixGood hpg
        _ = M := by rw [hlen, hsum]
    have hdiv : syracIterScaledNat S_B l / Q ≤ M / Q := Nat.div_le_div_right hle
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv)
  have hinj : Set.InjOn qmap S_fin := by
    intro l₁ hl₁ l₂ hl₂ heq
    rcases Finset.mem_filter.mp hl₁ with ⟨hbd1, _, hsum1, hoff1⟩
    rcases Finset.mem_filter.mp hl₂ with ⟨hbd2, _, hsum2, hoff2⟩
    have hlen1 := (mem_boundedTuples_iff.mp hbd1).1
    have hlen2 := (mem_boundedTuples_iff.mp hbd2).1
    have hpos1 : ∀ a ∈ l₁, 1 ≤ a := fun a ha => ((mem_boundedTuples_iff.mp hbd1).2 a ha).1
    have hpos2 : ∀ a ∈ l₂, 1 ≤ a := fun a ha => ((mem_boundedTuples_iff.mp hbd2).2 a ha).1
    have hz1 : ((syracIterScaledNat S_B l₁ : ℕ) : ZMod Q) = target := by
      have hs1 : syracIterScaledNat S_B l₁ = syracIterScaledNat l₁.sum l₁ := by rw [hsum1]
      rw [hs1, syracIterScaledNat_zmod_eq k l₁, hsum1, hoff1]
    have hz2 : ((syracIterScaledNat S_B l₂ : ℕ) : ZMod Q) = target := by
      have hs2 : syracIterScaledNat S_B l₂ = syracIterScaledNat l₂.sum l₂ := by rw [hsum2]
      rw [hs2, syracIterScaledNat_zmod_eq k l₂, hsum2, hoff2]
    have hmod1 : syracIterScaledNat S_B l₁ % Q = target.val := by
      rw [← ZMod.val_natCast, hz1]
    have hmod2 : syracIterScaledNat S_B l₂ % Q = target.val := by
      rw [← ZMod.val_natCast, hz2]
    have hnat_eq : syracIterScaledNat l₁.sum l₁ = syracIterScaledNat l₂.sum l₂ := by
      rw [hsum1, hsum2]
      calc syracIterScaledNat S_B l₁
          = Q * qmap l₁ + syracIterScaledNat S_B l₁ % Q := (Nat.div_add_mod _ Q).symm
        _ = Q * qmap l₂ + syracIterScaledNat S_B l₂ % Q := by rw [heq, hmod1, hmod2]
        _ = syracIterScaledNat S_B l₂ := Nat.div_add_mod _ Q
    exact syracIterScaledNat_injective (hlen1.trans hlen2.symm) (hsum1.trans hsum2.symm)
      hpos1 hpos2 hnat_eq
  have hcard : S_fin.card ≤ M / Q + 1 :=
    (Finset.card_le_card_of_injOn qmap hmap hinj).trans_eq (Finset.card_range _)
  have hcard_r : (S_fin.card : ℝ) ≤ ((M / Q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by dsimp [Q]; positivity
  have hdiv_r : ((M / Q : ℕ) : ℝ) ≤ (M : ℝ) / (Q : ℝ) := by
    refine (le_div_iff₀ hQ_pos).mpr ?_
    exact_mod_cast Nat.div_mul_le_self M Q
  calc (S_fin.card : ℝ) ≤ ((M / Q : ℕ) : ℝ) + 1 := hcard_r
    _ ≤ (M : ℝ) / (Q : ℝ) + 1 := by linarith
    _ = (j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ k + 1 := by
        dsimp [M, Q]; push_cast; ring

/-- Pointwise norm bound on complex `geomTupleExpect`. -/
private theorem norm_geomTupleExpect_le (m : ℕ) (B : ℝ) (hB : 0 ≤ B) (G : List ℕ → ℂ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ B) :
    ‖geomTupleExpect m G‖ ≤ B := by
  induction m generalizing G with
  | zero => exact hG [] rfl fun _ h => by simp at h
  | succ m ih =>
    simp only [geomTupleExpect, geomExpect]
    have hstep : ∀ k : ℕ, ‖geomTupleExpect m (fun l => G ((k + 1) :: l))‖ ≤ B := fun k =>
      ih (fun l => G ((k + 1) :: l)) fun l hl hm => hG ((k + 1) :: l) (by simp [hl])
        fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem]
    have hs_norm : Summable (fun k : ℕ => ‖(1 / 2 : ℂ) ^ (k + 1) *
        geomTupleExpect m (fun l => G ((k + 1) :: l))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / 2))
      have hnh : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [norm_mul, norm_pow, hnh, pow_succ]
      calc (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * ‖geomTupleExpect m (fun l => G ((k + 1) :: l))‖
          ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * B := mul_le_mul_of_nonneg_left (hstep k) (by positivity)
        _ = (B / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    have hs_bd : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * B) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / 2) |>.congr fun k => by
        rw [pow_succ']; ring
    have htsum_half : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
      simpa [geomRealExpect, mul_one] using geomRealExpect_const_one
    calc ‖∑' k : ℕ, (1 / 2 : ℂ) ^ (k + 1) * geomTupleExpect m (fun l => G ((k + 1) :: l))‖
        ≤ ∑' k : ℕ, ‖(1 / 2 : ℂ) ^ (k + 1) * geomTupleExpect m (fun l => G ((k + 1) :: l))‖ :=
          norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * B := by
          refine hs_norm.tsum_le_tsum (fun k => ?_) hs_bd
          have hnh : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
          rw [norm_mul, norm_pow, hnh]
          exact mul_le_mul_of_nonneg_left (hstep k) (by positivity)
      _ = B := by
          rw [tsum_mul_right, htsum_half, one_mul]

/-- Complex `geomTupleExpect` equals `(𝔼[re + B] - B) + I * (𝔼[im + B] - B)` for bounded integrands. -/
private theorem geomTupleExpect_eq_re_im (m : ℕ) (B : ℝ) (hB : 0 ≤ B) (G : List ℕ → ℂ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ B) :
    geomTupleExpect m G =
      ((geomRealTupleExpect m (fun l => (G l).re + B) - B : ℝ) : ℂ) +
        Complex.I * ((geomRealTupleExpect m (fun l => (G l).im + B) - B : ℝ) : ℂ) := by
  induction m generalizing G with
  | zero =>
    apply Complex.ext <;> simp [geomTupleExpect, geomRealTupleExpect]
  | succ m ih =>
    have hstep_bd : ∀ a, 1 ≤ a → ∀ l, l.length = m → (∀ x ∈ l, 1 ≤ x) → ‖G (a :: l)‖ ≤ B :=
      fun a ha l hl hm => hG (a :: l) (by simp [hl])
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [exact ha; exact hm x hmem])
    have hih_norm : ∀ a, 1 ≤ a → ‖geomTupleExpect m (fun l => G (a :: l))‖ ≤ B := fun a ha =>
      norm_geomTupleExpect_le m B hB _ (hstep_bd a ha)
    have hsumm_c : Summable (fun k : ℕ => (1 / 2 : ℂ) ^ (k + 1) *
        geomTupleExpect m (fun l => G ((k + 1) :: l))) := by
      refine Summable.of_norm_bounded_eventually_nat
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / 2)) (Filter.Eventually.of_forall fun k => ?_)
      have hnh : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [norm_mul, norm_pow, hnh, pow_succ]
      calc (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * ‖geomTupleExpect m (fun l => G ((k + 1) :: l))‖
          ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) * B :=
            mul_le_mul_of_nonneg_left (hih_norm (k + 1) (by omega)) (by positivity)
        _ = (B / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    have hbd_re : ∀ a, 1 ≤ a → 0 ≤ geomRealTupleExpect m (fun l => (G (a :: l)).re + B) ∧
        geomRealTupleExpect m (fun l => (G (a :: l)).re + B) ≤ 2 * B := fun a ha =>
      ⟨geomRealTupleExpect_nonneg fun l hl hm => by
        linarith [neg_le_of_abs_le (le_trans (Complex.abs_re_le_norm _) (hstep_bd a ha l hl hm))],
       geomRealTupleExpect_le_const m (2 * B) (by linarith) _ fun l hl hm => by
        have habs := le_trans (Complex.abs_re_le_norm _) (hstep_bd a ha l hl hm)
        rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩⟩
    have hbd_im : ∀ a, 1 ≤ a → 0 ≤ geomRealTupleExpect m (fun l => (G (a :: l)).im + B) ∧
        geomRealTupleExpect m (fun l => (G (a :: l)).im + B) ≤ 2 * B := fun a ha =>
      ⟨geomRealTupleExpect_nonneg fun l hl hm => by
        linarith [neg_le_of_abs_le (le_trans (Complex.abs_im_le_norm _) (hstep_bd a ha l hl hm))],
       geomRealTupleExpect_le_const m (2 * B) (by linarith) _ fun l hl hm => by
        have habs := le_trans (Complex.abs_im_le_norm _) (hstep_bd a ha l hl hm)
        rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩⟩
    have hs_re : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) *
        geomRealTupleExpect m (fun l => (G ((k + 1) :: l)).re + B)) :=
      summable_geomRealExpect_of_bounded
        (g := fun a => geomRealTupleExpect m (fun l => (G (a :: l)).re + B)) (2 * B) fun a ha => by
        rw [abs_of_nonneg (hbd_re a ha).1]; exact (hbd_re a ha).2
    have hs_im : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) *
        geomRealTupleExpect m (fun l => (G ((k + 1) :: l)).im + B)) :=
      summable_geomRealExpect_of_bounded
        (g := fun a => geomRealTupleExpect m (fun l => (G (a :: l)).im + B)) (2 * B) fun a ha => by
        rw [abs_of_nonneg (hbd_im a ha).1]; exact (hbd_im a ha).2
    have hs_B : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * B) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B / 2) |>.congr fun k => by
        rw [pow_succ']; ring
    have htsum_half : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
      simpa [geomRealExpect, mul_one] using geomRealExpect_const_one
    have hterm_re : ∀ k : ℕ, ((1 / 2 : ℂ) ^ (k + 1) *
        geomTupleExpect m (fun l => G ((k + 1) :: l))).re =
        (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => (G ((k + 1) :: l)).re + B) -
          (1 / 2 : ℝ) ^ (k + 1) * B := by
      intro k
      have hr : ((1 / 2 : ℂ) ^ (k + 1) * geomTupleExpect m (fun l => G ((k + 1) :: l))).re =
          (1 / 2 : ℝ) ^ (k + 1) * (geomTupleExpect m (fun l => G ((k + 1) :: l))).re := by
        have hhalf : (1 / 2 : ℂ) ^ (k + 1) = (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hhalf, Complex.re_ofReal_mul]
      rw [hr, ih (fun l => G ((k + 1) :: l)) (hstep_bd (k + 1) (by omega))]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero]
      ring
    have hterm_im : ∀ k : ℕ, ((1 / 2 : ℂ) ^ (k + 1) *
        geomTupleExpect m (fun l => G ((k + 1) :: l))).im =
        (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => (G ((k + 1) :: l)).im + B) -
          (1 / 2 : ℝ) ^ (k + 1) * B := by
      intro k
      have hi : ((1 / 2 : ℂ) ^ (k + 1) * geomTupleExpect m (fun l => G ((k + 1) :: l))).im =
          (1 / 2 : ℝ) ^ (k + 1) * (geomTupleExpect m (fun l => G ((k + 1) :: l))).im := by
        have hhalf : (1 / 2 : ℂ) ^ (k + 1) = (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hhalf, Complex.im_ofReal_mul]
      rw [hi, ih (fun l => G ((k + 1) :: l)) (hstep_bd (k + 1) (by omega))]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      ring
    apply Complex.ext
    · simp only [geomTupleExpect, geomExpect, geomRealTupleExpect, geomRealExpect,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul]
      rw [Complex.re_tsum hsumm_c]
      simp_rw [hterm_re]
      rw [hs_re.tsum_sub hs_B, tsum_mul_right, htsum_half, one_mul]
      ring
    · simp only [geomTupleExpect, geomExpect, geomRealTupleExpect, geomRealExpect,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul]
      rw [Complex.im_tsum hsumm_c]
      simp_rw [hterm_im]
      rw [hs_im.tsum_sub hs_B, tsum_mul_right, htsum_half, one_mul]
      ring

/-- Complex `geomTupleExpect` invariance under equal-length congruences. -/
private theorem geomTupleExpect_congr_len_c (m : ℕ) (G₁ G₂ : List ℕ → ℂ)
    (h : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → G₁ l = G₂ l) :
    geomTupleExpect m G₁ = geomTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact h [] rfl fun _ hm => by simp at hm
  | succ m ih =>
    simp only [geomTupleExpect, geomExpect]
    congr 1; funext k; congr 1
    exact ih _ _ fun l hl hm => h ((k + 1) :: l) (by simp [hl])
      fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem]

/-- Complex `geomTupleExpect` splits over tuple concatenation for bounded functions. -/
private theorem geomTupleExpect_append_mul (m₁ m₂ : ℕ)
    (G₁ : List ℕ → ℂ) (G₂ : List ℕ → List ℕ → ℂ) :
    geomTupleExpect (m₁ + m₂) (fun l => G₁ (l.take m₁) * G₂ (l.take m₁) (l.drop m₁)) =
      geomTupleExpect m₁ (fun l₁ => G₁ l₁ * geomTupleExpect m₂ (fun l₂ => G₂ l₁ l₂)) := by
  induction m₁ generalizing G₁ G₂ with
  | zero =>
    simp only [zero_add, List.take_zero, List.drop_zero, geomTupleExpect]
    exact geomTupleExpect_mul_left m₂ (G₁ []) (fun l₂ => G₂ [] l₂)
  | succ m₁ ih =>
    rw [Nat.succ_add]
    simp only [geomTupleExpect, geomExpect]
    congr 1; funext k
    congr 1
    exact ih (fun l₁ => G₁ ((k + 1) :: l₁)) (fun l₁ l₂ => G₂ ((k + 1) :: l₁) l₂)

/-- `zmodFT` of a `Geom(1/2)^m` pushforward distribution equals the corresponding complex `geomTupleExpect`. -/
private theorem zmodFT_geomRealPushforward (M m : ℕ) [NeZero M]
    (φ : List ℕ → ℝ) (hφ : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ φ l ∧ φ l ≤ 1)
    (ψ : List ℕ → ZMod M) (ξ : ZMod M) :
    zmodFT M (fun w => geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0)) ξ =
      geomTupleExpect m (fun l => (φ l : ℂ) * stdChar M (ξ * ψ l)) := by
  let G : List ℕ → ℂ := fun l => (φ l : ℂ) * stdChar M (ξ * ψ l)
  have hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ 1 := by
    intro l hl hm
    dsimp [G]
    rw [norm_mul, Complex.norm_real, norm_stdChar, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (hφ l hl hm).1]
    exact (hφ l hl hm).2
  rw [geomTupleExpect_eq_re_im m 1 (by norm_num) G hG]
  have hre :
      (zmodFT M (fun w => geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0)) ξ).re =
        geomRealTupleExpect m (fun l => (G l).re + 1) - 1 := by
    unfold zmodFT
    rw [Complex.re_sum]
    have hpt : ∀ w : ZMod M,
        ((geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0) : ℂ) * stdChar M (ξ * w)).re =
          geomRealTupleExpect m (fun l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).re) else 0) -
            geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0) := by
      intro w
      rw [Complex.re_ofReal_mul]
      rw [show (fun l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).re) else 0) =
          fun l => (1 + (stdChar M (ξ * w)).re) * (if ψ l = w then φ l else 0) by
        funext l; split_ifs <;> ring]
      rw [geomRealTupleExpect_mul_left]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    have hsum1 :
        ∑ w : ZMod M, geomRealTupleExpect m (fun l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).re) else 0) =
          geomRealTupleExpect m (fun l => φ l * (1 + (stdChar M (ξ * ψ l)).re)) := by
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ m 2 (by norm_num)
        (fun w l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).re) else 0)
        (fun w _ l hl hm => by
          by_cases hw : ψ l = w
          · simp only [hw, ↓reduceIte]
            have habs := le_trans (Complex.abs_re_le_norm _) (norm_stdChar M (ξ * w)).le
            rw [abs_le] at habs
            exact ⟨mul_nonneg (hφ l hl hm).1 (by linarith),
              calc φ l * (1 + (stdChar M (ξ * w)).re) ≤ 1 * 2 :=
                mul_le_mul (hφ l hl hm).2 (by linarith) (by linarith) (by norm_num)
              _ = 2 := one_mul 2⟩
          · simp [hw])]
      congr 1; funext l
      have heq : (∑ w : ZMod M, if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).re) else 0) =
          ∑ w : ZMod M, if w = ψ l then φ l * (1 + (stdChar M (ξ * ψ l)).re) else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : ψ l = w
        · subst hw; simp
        · have hw' : w ≠ ψ l := fun h => hw h.symm
          simp [hw, hw']
      rw [heq, Finset.sum_ite_eq' Finset.univ (ψ l)]
      simp
    have hsum2 :
        ∑ w : ZMod M, geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0) =
          geomRealTupleExpect m φ := by
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ m 1 (by norm_num)
        (fun w l => if ψ l = w then φ l else 0)
        (fun _ _ l hl hm => by split_ifs <;> [exact hφ l hl hm; exact ⟨le_rfl, zero_le_one⟩])]
      congr 1; funext l
      have heq : (∑ w : ZMod M, if ψ l = w then φ l else 0) =
          ∑ w : ZMod M, if w = ψ l then φ l else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : ψ l = w
        · subst hw; simp
        · have hw' : w ≠ ψ l := fun h => hw h.symm
          simp [hw, hw']
      rw [heq, Finset.sum_ite_eq' Finset.univ (ψ l)]
      simp
    rw [hsum1, hsum2]
    have hG_le_φ : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ φ l := fun l hl hm => by
      dsimp [G]
      rw [norm_mul, Complex.norm_real, norm_stdChar, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (hφ l hl hm).1]
    have hdiff :
        geomRealTupleExpect m (fun l => φ l * (1 + (stdChar M (ξ * ψ l)).re)) =
          geomRealTupleExpect m (fun l => φ l + (G l).re) := by
      refine geomRealTupleExpect_congr_len_r _ _ _ fun l _ _ => ?_
      dsimp [G]; rw [Complex.re_ofReal_mul]; ring
    have hsplit :
        geomRealTupleExpect m (fun l => (G l).re + 1) =
          geomRealTupleExpect m (fun l => (φ l + (G l).re) + (1 - φ l)) := by
      refine geomRealTupleExpect_congr_len_r _ _ _ fun l _ _ => by ring
    have hadd := geomRealTupleExpect_add_of_bd m 2 (by norm_num)
      (fun l => φ l + (G l).re) (fun l => 1 - φ l)
      (fun l hl hm => by
        have habs := le_trans (Complex.abs_re_le_norm _) (hG_le_φ l hl hm)
        rw [abs_le] at habs
        exact ⟨by linarith, by linarith [(hφ l hl hm).2]⟩)
      (fun l hl hm => ⟨by linarith [(hφ l hl hm).2], by linarith [(hφ l hl hm).1]⟩)
    have h1sub :
        geomRealTupleExpect m (fun l => 1 - φ l) = 1 - geomRealTupleExpect m φ := by
      have ha := geomRealTupleExpect_add_of_bd m 1 (by norm_num) (fun l => 1 - φ l) φ
        (fun l hl hm => ⟨by linarith [(hφ l hl hm).2], by linarith [(hφ l hl hm).1]⟩) hφ
      have heq1 : geomRealTupleExpect m (fun l => (1 - φ l) + φ l) = 1 :=
        (geomRealTupleExpect_congr_len_r _ _ _ fun l _ _ => by ring).trans
          (geomRealTupleExpect_const_one m)
      linarith
    rw [hdiff, hsplit, hadd, h1sub]
    ring
  have him :
      (zmodFT M (fun w => geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0)) ξ).im =
        geomRealTupleExpect m (fun l => (G l).im + 1) - 1 := by
    unfold zmodFT
    rw [Complex.im_sum]
    have hpt : ∀ w : ZMod M,
        ((geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0) : ℂ) * stdChar M (ξ * w)).im =
          geomRealTupleExpect m (fun l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).im) else 0) -
            geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0) := by
      intro w
      rw [Complex.im_ofReal_mul]
      rw [show (fun l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).im) else 0) =
          fun l => (1 + (stdChar M (ξ * w)).im) * (if ψ l = w then φ l else 0) by
        funext l; split_ifs <;> ring]
      rw [geomRealTupleExpect_mul_left]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    have hsum1 :
        ∑ w : ZMod M, geomRealTupleExpect m (fun l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).im) else 0) =
          geomRealTupleExpect m (fun l => φ l * (1 + (stdChar M (ξ * ψ l)).im)) := by
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ m 2 (by norm_num)
        (fun w l => if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).im) else 0)
        (fun w _ l hl hm => by
          by_cases hw : ψ l = w
          · simp only [hw, ↓reduceIte]
            have habs := le_trans (Complex.abs_im_le_norm _) (norm_stdChar M (ξ * w)).le
            rw [abs_le] at habs
            exact ⟨mul_nonneg (hφ l hl hm).1 (by linarith),
              calc φ l * (1 + (stdChar M (ξ * w)).im) ≤ 1 * 2 :=
                mul_le_mul (hφ l hl hm).2 (by linarith) (by linarith) (by norm_num)
              _ = 2 := one_mul 2⟩
          · simp [hw])]
      congr 1; funext l
      have heq : (∑ w : ZMod M, if ψ l = w then φ l * (1 + (stdChar M (ξ * w)).im) else 0) =
          ∑ w : ZMod M, if w = ψ l then φ l * (1 + (stdChar M (ξ * ψ l)).im) else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : ψ l = w
        · subst hw; simp
        · have hw' : w ≠ ψ l := fun h => hw h.symm
          simp [hw, hw']
      rw [heq, Finset.sum_ite_eq' Finset.univ (ψ l)]
      simp
    have hsum2 :
        ∑ w : ZMod M, geomRealTupleExpect m (fun l => if ψ l = w then φ l else 0) =
          geomRealTupleExpect m φ := by
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ m 1 (by norm_num)
        (fun w l => if ψ l = w then φ l else 0)
        (fun _ _ l hl hm => by split_ifs <;> [exact hφ l hl hm; exact ⟨le_rfl, zero_le_one⟩])]
      congr 1; funext l
      have heq : (∑ w : ZMod M, if ψ l = w then φ l else 0) =
          ∑ w : ZMod M, if w = ψ l then φ l else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : ψ l = w
        · subst hw; simp
        · have hw' : w ≠ ψ l := fun h => hw h.symm
          simp [hw, hw']
      rw [heq, Finset.sum_ite_eq' Finset.univ (ψ l)]
      simp
    rw [hsum1, hsum2]
    have hG_le_φ : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ φ l := fun l hl hm => by
      dsimp [G]
      rw [norm_mul, Complex.norm_real, norm_stdChar, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (hφ l hl hm).1]
    have hdiff :
        geomRealTupleExpect m (fun l => φ l * (1 + (stdChar M (ξ * ψ l)).im)) =
          geomRealTupleExpect m (fun l => φ l + (G l).im) := by
      refine geomRealTupleExpect_congr_len_r _ _ _ fun l _ _ => ?_
      dsimp [G]; rw [Complex.im_ofReal_mul]; ring
    have hsplit :
        geomRealTupleExpect m (fun l => (G l).im + 1) =
          geomRealTupleExpect m (fun l => (φ l + (G l).im) + (1 - φ l)) := by
      refine geomRealTupleExpect_congr_len_r _ _ _ fun l _ _ => by ring
    have hadd := geomRealTupleExpect_add_of_bd m 2 (by norm_num)
      (fun l => φ l + (G l).im) (fun l => 1 - φ l)
      (fun l hl hm => by
        have habs := le_trans (Complex.abs_im_le_norm _) (hG_le_φ l hl hm)
        rw [abs_le] at habs
        exact ⟨by linarith, by linarith [(hφ l hl hm).2]⟩)
      (fun l hl hm => ⟨by linarith [(hφ l hl hm).2], by linarith [(hφ l hl hm).1]⟩)
    have h1sub :
        geomRealTupleExpect m (fun l => 1 - φ l) = 1 - geomRealTupleExpect m φ := by
      have ha := geomRealTupleExpect_add_of_bd m 1 (by norm_num) (fun l => 1 - φ l) φ
        (fun l hl hm => ⟨by linarith [(hφ l hl hm).2], by linarith [(hφ l hl hm).1]⟩) hφ
      have heq1 : geomRealTupleExpect m (fun l => (1 - φ l) + φ l) = 1 :=
        (geomRealTupleExpect_congr_len_r _ _ _ fun l _ _ => by ring).trans
          (geomRealTupleExpect_const_one m)
      linarith
    rw [hdiff, hsplit, hadd, h1sub]
    ring
  apply Complex.ext
  · rw [hre]; simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
  · rw [him]; simp [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]

private theorem pow_three_mul_lt_sum_cond {j S_B : ℕ} (hj : 60 ≤ j)
    (hSB : 7 * ((19 * j) / 20) < 4 * S_B) : 3 ^ (j + 1) ≤ 2 ^ S_B := by
  have h5S : 8 * (j + 1) ≤ 5 * S_B := by omega
  have h5pow : (3 ^ (j + 1)) ^ 5 ≤ (2 ^ S_B) ^ 5 := by
    have h243 : 3 ^ 5 ≤ 2 ^ 8 := by decide
    calc (3 ^ (j + 1)) ^ 5 = (3 ^ 5) ^ (j + 1) := by
          rw [← pow_mul, mul_comm (j + 1) 5, pow_mul]
      _ ≤ (2 ^ 8) ^ (j + 1) := Nat.pow_le_pow_left h243 (j + 1)
      _ = 2 ^ (8 * (j + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ (5 * S_B) := Nat.pow_le_pow_right (by decide) h5S
      _ = (2 ^ S_B) ^ 5 := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp h5pow

private theorem stdChar_mul_three_pow_proj {j j₀ j₁ : ℕ} (hadd : j₀ + j₁ = j + 1) (hj₁ : 1 ≤ j₁)
    (ξ : ZMod (3 ^ (j + 1))) (x : ZMod (3 ^ (j + 1))) :
    have := neZero_three_pow (j + 1)
    have := neZero_three_pow j₁
    stdChar (3 ^ (j + 1)) (ξ * ((3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) * x) =
      stdChar (3 ^ j₁) (projMod3Pow (j + 1) j₁ (by omega) ξ * projMod3Pow (j + 1) j₁ (by omega) x) := by
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j₁
  unfold stdChar
  congr 1
  have hcast_eq :
      projMod3Pow (j + 1) j₁ (by omega) (ξ * x) =
        projMod3Pow (j + 1) j₁ (by omega) ξ * projMod3Pow (j + 1) j₁ (by omega) x := map_mul _ _ _
  rw [← hcast_eq]
  have hval_mod : (projMod3Pow (j + 1) j₁ (by omega) (ξ * x)).val = (ξ * x).val % 3 ^ j₁ := by
    have h1 : projMod3Pow (j + 1) j₁ (by omega) (ξ * x) = (((ξ * x).val : ℕ) : ZMod (3 ^ j₁)) := by
      have := map_natCast (projMod3Pow (j + 1) j₁ (by omega)) (ξ * x).val
      simpa [ZMod.natCast_zmod_val] using this
    rw [h1, ZMod.val_natCast]
  have h3pow : 3 ^ (j + 1) = 3 ^ j₁ * 3 ^ j₀ := by rw [← pow_add, add_comm j₁ j₀, hadd]
  have hmul_val : (ξ * ((3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) * x).val =
      ((ξ * x).val % 3 ^ j₁) * 3 ^ j₀ := by
    have h1 : ξ * ((3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) * x =
        (((ξ * x).val * 3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]; ring
    have hmod : (ξ * x).val * 3 ^ j₀ % 3 ^ (j + 1) = (ξ * x).val % 3 ^ j₁ * 3 ^ j₀ := by
      let v : ℕ := (ξ * x).val
      change v * 3 ^ j₀ % 3 ^ (j + 1) = v % 3 ^ j₁ * 3 ^ j₀
      rw [h3pow, Nat.mul_mod_mul_right]
    rw [h1, ZMod.val_natCast, hmod]
  have h3c : ((3 ^ (j + 1) : ℕ) : ℂ) = ((3 ^ j₁ * 3 ^ j₀ : ℕ) : ℂ) := by rw [h3pow]
  rw [hmul_val, hval_mod, h3c]
  have h3j0_ne : ((3 ^ j₀ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  push_cast
  field_simp [h3j0_ne]

private theorem sum_Ico_telescope (f : ℕ → ℝ) {k₀ k₁ : ℕ} (hk : k₀ ≤ k₁) :
    ∑ j ∈ Finset.Ico k₀ k₁, (f (j + 1) - f j) = f k₁ - f k₀ := by
  induction k₁, hk using Nat.le_induction with
  | base => simp
  | succ k₁ hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private theorem exp_mul_poly_le_const {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ K * r ^ n ≤ C := by
  have hbern : ∀ (y : ℝ), 0 ≤ y → y ≤ 1 → ∀ m : ℕ, 1 - (m : ℝ) * y ≤ (1 - y) ^ m := by
    intro y hy0 hy1 m
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hm : 1 ≤ ((m : ℝ) + 1) * y
      · have : 0 ≤ (1 - y) ^ (m + 1) := pow_nonneg (by linarith) _
        push_cast; linarith
      · have hm0 : ((m : ℝ)) * y ≤ 1 := by linarith
        have h1y : 0 ≤ 1 - y := by linarith
        have hstep : (1 - (m : ℝ) * y) * (1 - y) ≤ (1 - y) ^ (m + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right ih h1y
        have hdrop : 1 - ((m + 1 : ℕ) : ℝ) * y ≤ (1 - (m : ℝ) * y) * (1 - y) := by
          push_cast
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ m) (sq_nonneg y)]
        exact le_trans hdrop hstep
  let N₀ : ℕ := Nat.ceil ((K : ℝ) / (1 - r))
  have hN0_ge : (K : ℝ) / (1 - r) ≤ (N₀ : ℝ) := Nat.le_ceil _
  have hstep_dec : ∀ n : ℕ, N₀ ≤ n →
      ((n + 2 : ℕ) : ℝ) ^ K * r ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ K * r ^ n := by
    intro n hn
    have hnr : (K : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 - r := by
      have h1r : 0 < 1 - r := by linarith
      have hn_ge : (N₀ : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ n + 2)
      have hdiv_le : (K : ℝ) / (1 - r) ≤ ((n + 2 : ℕ) : ℝ) := le_trans hN0_ge hn_ge
      rw [div_le_iff₀ (by positivity)] at hdiv_le ⊢
      linarith
    have hy0 : (0 : ℝ) ≤ 1 / ((n + 2 : ℕ) : ℝ) := by positivity
    have hy1 : (1 / ((n + 2 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : 1 ≤ n + 2)
    have hb := hbern (1 / ((n + 2 : ℕ) : ℝ)) hy0 hy1 K
    have hr_le : r ≤ (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ K := by
      have hk_mul : (K : ℝ) * (1 / ((n + 2 : ℕ) : ℝ)) = (K : ℝ) / ((n + 2 : ℕ) : ℝ) := by ring
      linarith
    have h1sub_eq : (1 - 1 / ((n + 2 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by
      push_cast
      have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [h1sub_eq, div_pow] at hr_le
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ K := by positivity
    rw [le_div_iff₀ hn2_pos] at hr_le
    rw [pow_succ']
    calc ((n + 2 : ℕ) : ℝ) ^ K * (r * r ^ n)
        = (r * ((n + 2 : ℕ) : ℝ) ^ K) * r ^ n := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ K * r ^ n := mul_le_mul_of_nonneg_right hr_le (by positivity)
  have htail : ∀ t : ℕ, ((N₀ + t + 1 : ℕ) : ℝ) ^ K * r ^ (N₀ + t) ≤
      ((N₀ + 1 : ℕ) : ℝ) ^ K * r ^ N₀ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hdec := hstep_dec (N₀ + t) (by omega)
      calc ((N₀ + (t + 1) + 1 : ℕ) : ℝ) ^ K * r ^ (N₀ + (t + 1))
          = ((N₀ + t + 2 : ℕ) : ℝ) ^ K * r ^ (N₀ + t + 1) := by
              rw [show N₀ + (t + 1) + 1 = N₀ + t + 2 by omega,
                show N₀ + (t + 1) = N₀ + t + 1 by omega]
        _ ≤ ((N₀ + t + 1 : ℕ) : ℝ) ^ K * r ^ (N₀ + t) := hdec
        _ ≤ ((N₀ + 1 : ℕ) : ℝ) ^ K * r ^ N₀ := ih
  let C : ℝ := max 1 (∑ i ∈ Finset.range (N₀ + 1), ((i + 1 : ℕ) : ℝ) ^ K * r ^ i)
  refine ⟨C, by positivity, fun n => ?_⟩
  have hN0_bd : ((N₀ + 1 : ℕ) : ℝ) ^ K * r ^ N₀ ≤ C := by
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.single_le_sum (s := Finset.range (N₀ + 1))
      (f := fun i => ((i + 1 : ℕ) : ℝ) ^ K * r ^ i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
  by_cases hn : n ≤ N₀
  · refine le_trans ?_ (le_max_right _ _)
    exact Finset.single_le_sum (s := Finset.range (N₀ + 1))
      (f := fun i => ((i + 1 : ℕ) : ℝ) ^ K * r ^ i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
  · have hm : N₀ + (n - N₀) = n := by omega
    refine le_trans ?_ hN0_bd
    simpa [hm] using htail (n - N₀)

open Classical in
private theorem goodS_zmodFT_eq (j j₀ j₁ : ℕ) (hj_add : j₀ + j₁ = j + 1) (hj₁1 : 1 ≤ j₁)
    (S_B : ℕ) (GoodB : List ℕ → Prop) (ξ : ZMod (3 ^ (j + 1))) :
    have := neZero_three_pow (j + 1)
    have := neZero_three_pow j₁
    zmodFT (3 ^ (j + 1))
      (fun w => geomRealTupleExpect (j₀ + j₁) (fun l =>
        if syracIterOffset (halfMod3Pow (j + 1)) l = w then
          (if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then (1 : ℝ) else 0)
        else 0)) ξ =
    zmodFT (3 ^ (j + 1))
      (fun u => geomRealTupleExpect j₀ (fun l_B =>
        if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u then 1 else 0)) ξ *
      syracIterChar j₁ (projMod3Pow (j + 1) j₁ (by omega) (ξ * (halfMod3Pow (j + 1)) ^ S_B)) := by
  have := neZero_three_pow (j + 1)
  have := neZero_three_pow j₁
  let ξ₁ : ZMod (3 ^ j₁) := projMod3Pow (j + 1) j₁ (by omega) (ξ * (halfMod3Pow (j + 1)) ^ S_B)
  let φg : List ℕ → ℝ := fun l => if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then 1 else 0
  let φB : List ℕ → ℝ := fun l_B => if GoodB l_B ∧ l_B.sum = S_B then 1 else 0
  change zmodFT (3 ^ (j + 1)) (fun w => geomRealTupleExpect (j₀ + j₁)
      (fun l => if syracIterOffset (halfMod3Pow (j + 1)) l = w then φg l else 0)) ξ =
    zmodFT (3 ^ (j + 1)) (fun u => geomRealTupleExpect j₀
      (fun l_B => if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u then 1 else 0)) ξ *
      syracIterChar j₁ ξ₁
  rw [zmodFT_geomRealPushforward (3 ^ (j + 1)) (j₀ + j₁) φg
    (fun _ _ _ => by dsimp [φg]; split_ifs <;> norm_num)]
  have hPB_rw :
      (fun u => geomRealTupleExpect j₀ (fun l_B =>
        if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u then (1 : ℝ) else 0)) =
      fun u => geomRealTupleExpect j₀ (fun l_B =>
        if syracIterOffset (halfMod3Pow (j + 1)) l_B = u then φB l_B else 0) := by
    funext u
    refine geomRealTupleExpect_congr_len_r _ _ _ fun l_B _ _ => ?_
    dsimp [φB]
    by_cases ho : syracIterOffset (halfMod3Pow (j + 1)) l_B = u
    · by_cases hg : GoodB l_B ∧ l_B.sum = S_B <;> simp [ho, hg]
    · simp [ho]
  rw [hPB_rw, zmodFT_geomRealPushforward (3 ^ (j + 1)) j₀ φB
    (fun _ _ _ => by dsimp [φB]; split_ifs <;> norm_num)]
  have hcon_eq :
      geomTupleExpect (j₀ + j₁) (fun l => (φg l : ℂ) *
        stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) l)) =
      geomTupleExpect (j₀ + j₁) (fun l =>
        ((φB (l.take j₀) : ℂ) *
          stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) (l.take j₀))) *
          stdChar (3 ^ j₁) (ξ₁ * syracIterOffset (halfMod3Pow j₁) (l.drop j₀))) := by
    refine geomTupleExpect_congr_len_c (j₀ + j₁) _ _ fun l hl _ => ?_
    have hlen_t : (l.take j₀).length = j₀ := List.length_take_of_le (by omega)
    by_cases hc : GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B
    · have hfg : φg l = 1 := by simp [φg, hc]
      have hfB : φB (l.take j₀) = 1 := by simp [φB, hc]
      rw [hfg, hfB, Complex.ofReal_one, one_mul, one_mul]
      conv_lhs => rw [← List.take_append_drop j₀ l, syracIterOffset_append, hlen_t, mul_add,
        stdChar_add (3 ^ (j + 1))]
      congr 1
      have hsum_eq : (l.take j₀).sum = S_B := hc.2
      have hmul3 : ξ * ((3 : ZMod (3 ^ (j + 1))) ^ j₀ *
          (halfMod3Pow (j + 1)) ^ (l.take j₀).sum *
          syracIterOffset (halfMod3Pow (j + 1)) (l.drop j₀)) =
          (ξ * (halfMod3Pow (j + 1)) ^ S_B) * ((3 ^ j₀ : ℕ) : ZMod (3 ^ (j + 1))) *
            syracIterOffset (halfMod3Pow (j + 1)) (l.drop j₀) := by
        rw [hsum_eq, Nat.cast_pow]; ring
      rw [hmul3, stdChar_mul_three_pow_proj hj_add hj₁1]
      congr 1
      have hproj_off : projMod3Pow (j + 1) j₁ (by omega)
          (syracIterOffset (halfMod3Pow (j + 1)) (l.drop j₀)) =
          syracIterOffset (halfMod3Pow j₁) (l.drop j₀) := by
        rw [map_syracIterOffset]; congr 1; exact projMod3Pow_halfMod3Pow (j + 1) j₁ (by omega)
      rw [hproj_off]
    · have hfg : φg l = 0 := by simp [φg, hc]
      have hfB : φB (l.take j₀) = 0 := by simp [φB, hc]
      rw [hfg, hfB, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul]
  rw [hcon_eq, geomTupleExpect_append_mul j₀ j₁
    (fun l₁ => (φB l₁ : ℂ) * stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) l₁))
    (fun _ l₂ => stdChar (3 ^ j₁) (ξ₁ * syracIterOffset (halfMod3Pow j₁) l₂))]
  have hrew :
      geomTupleExpect j₀ (fun l₁ =>
        ((φB l₁ : ℂ) * stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) l₁)) *
          geomTupleExpect j₁ (fun l₂ => stdChar (3 ^ j₁) (ξ₁ * syracIterOffset (halfMod3Pow j₁) l₂))) =
      geomTupleExpect j₀ (fun l₁ => syracIterChar j₁ ξ₁ *
        ((φB l₁ : ℂ) * stdChar (3 ^ (j + 1)) (ξ * syracIterOffset (halfMod3Pow (j + 1)) l₁))) := by
    refine geomTupleExpect_congr_len_c j₀ _ _ fun l₁ _ _ => ?_
    dsimp [syracIterChar, syracIterCharAt]; ring
  rw [hrew, geomTupleExpect_mul_left, mul_comm]

open Classical in
private theorem geomRealTupleExpect_triangle_split_step (A : ℕ)
    {C_dec : ℝ} (hC_pos : 0 < C_dec)
    (hdec : ∀ N m : ℕ, 1 ≤ N → N ≤ m → ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val →
      ‖syracIterCharAt N m ξ‖ ≤ C_dec * (N : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) :
    ∃ C_step : ℝ, 0 < C_step ∧ ∀ j : ℕ, 60 ≤ j →
      have := neZero_three_pow (j + 1)
      ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (syracIterDist (j + 1) (j + 1)) w| ≤
        C_step * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
  obtain ⟨C_exp1, hC1_pos, hC1⟩ := exp_mul_poly_le_const (r := (78125 / 82944 : ℝ))
    (by norm_num) (by norm_num) (A + 2)
  obtain ⟨C_exp2, hC2_pos, hC2⟩ := exp_mul_poly_le_const
    (r := ((9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5)) (by norm_num) (by norm_num) (A + 2)
  let C_step : ℝ :=
    (40 : ℝ) ^ (40 * A + 200) * (4 : ℝ) ^ (8 * (A + 4)) * 16 * C_dec +
      (2 + 2 * (8 : ℝ) ^ (A + 2) * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ (A + 2) * C_exp2)
  refine ⟨C_step, by positivity, fun j hj => ?_⟩
  have := neZero_three_pow (j + 1)
  let j₀ : ℕ := (19 * j) / 20
  let j₁ : ℕ := j + 1 - j₀
  have hj_add : j₀ + j₁ = j + 1 := by dsimp [j₀, j₁]; omega
  have hj₀1 : 1 ≤ j₀ := by dsimp [j₀]; omega
  have hj₁1 : 1 ≤ j₁ := by dsimp [j₀, j₁]; omega
  have hj_le_20 : j ≤ 20 * j₁ := by dsimp [j₀, j₁]; omega
  let D₀ : ℕ := 16 * (A + 4) * (Nat.log 2 (j + 2) + 1)
  have : NeZero (3 ^ j₁) := neZero_three_pow j₁
  let GoodB : List ℕ → Prop := fun l =>
    PrefixGood D₀ l ∧ 7 * j₀ < 4 * l.sum ∧ 5 * l.sum < 11 * j₀
  let φ_good : ℕ → List ℕ → ℝ := fun S_B l =>
    if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then 1 else 0
  let φ_bad : List ℕ → ℝ := fun l => if ¬ GoodB (l.take j₀) then 1 else 0
  let D_goodS : ℕ → ZMod (3 ^ (j + 1)) → ℝ := fun S_B w =>
    geomRealTupleExpect (j₀ + j₁) (fun l =>
      if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_good S_B l else 0)
  let D_bad : ZMod (3 ^ (j + 1)) → ℝ := fun w =>
    geomRealTupleExpect (j₀ + j₁) (fun l =>
      if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_bad l else 0)
  have hdecomp : ∀ w : ZMod (3 ^ (j + 1)),
      syracIterDist (j + 1) (j + 1) w =
        (∑ S_B ∈ Finset.range (3 * j₀ + 1), D_goodS S_B w) + D_bad w := by
    intro w
    dsimp [syracIterDist, D_goodS, D_bad]
    conv_lhs => arg 1; rw [← hj_add]
    have hbd : ∀ S_B ∈ Finset.range (3 * j₀ + 1), ∀ l : List ℕ, l.length = j₀ + j₁ →
        (∀ a ∈ l, 1 ≤ a) →
        0 ≤ (if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_good S_B l else 0) ∧
          (if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_good S_B l else 0) ≤ 1 := by
      intro S_B _ l _ _; dsimp [φ_good]; split_ifs <;> norm_num
    rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.range (3 * j₀ + 1)) (j₀ + j₁) 1
      (by norm_num) _ hbd]
    have hadd := geomRealTupleExpect_add_of_bd (j₀ + j₁) 1 (by norm_num)
      (fun l => ∑ S_B ∈ Finset.range (3 * j₀ + 1),
        if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_good S_B l else 0)
      (fun l => if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_bad l else 0)
      (fun l _ _ => by
        by_cases hw : syracIterOffset (halfMod3Pow (j + 1)) l = w
        · simp only [hw, ↓reduceIte]; dsimp [φ_good]
          constructor
          · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          · by_cases hg : GoodB (l.take j₀)
            · by_cases hs : (l.take j₀).sum ∈ Finset.range (3 * j₀ + 1)
              · simp only [hg, true_and]
                have hite : (∑ S_B ∈ Finset.range (3 * j₀ + 1), if (l.take j₀).sum = S_B then (1 : ℝ) else 0) = 1 := by
                  have h1 : ∀ S_B, (if (l.take j₀).sum = S_B then (1 : ℝ) else 0) =
                      (if S_B = (l.take j₀).sum then 1 else 0) := fun S_B => by simp [eq_comm]
                  simp_rw [h1]
                  rw [Finset.sum_ite_eq' (Finset.range (3 * j₀ + 1)) (l.take j₀).sum]
                  simp [hs]
                rw [hite]
              · simp [hg, hs]
            · simp [hg]
        · simp [hw])
      (fun _ _ _ => by dsimp [φ_bad]; split_ifs <;> norm_num)
    rw [← hadd]
    refine geomRealTupleExpect_congr_len_r _ _ _ fun l _ _ => ?_
    by_cases hw : syracIterOffset (halfMod3Pow (j + 1)) l = w
    · simp only [hw, ↓reduceIte]
      by_cases hg : GoodB (l.take j₀)
      · have hs_lt : (l.take j₀).sum < 3 * j₀ + 1 := by have := hg.2.2; omega
        have hs_mem : (l.take j₀).sum ∈ Finset.range (3 * j₀ + 1) := Finset.mem_range.mpr hs_lt
        have hbad0 : φ_bad l = 0 := by simp [φ_bad, hg]
        have hgood_sum : (∑ S_B ∈ Finset.range (3 * j₀ + 1), φ_good S_B l) = 1 := by
          dsimp [φ_good]
          have h1 : ∀ S_B, (if GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B then (1 : ℝ) else 0) =
              if S_B = (l.take j₀).sum then 1 else 0 := fun S_B => by simp [hg, eq_comm]
          simp_rw [h1]
          rw [Finset.sum_ite_eq' (Finset.range (3 * j₀ + 1)) (l.take j₀).sum]
          simp [hs_mem]
        rw [hgood_sum, hbad0, add_zero]
      · have hbad1 : φ_bad l = 1 := by simp [φ_bad, hg]
        have hgood0 : (∑ S_B ∈ Finset.range (3 * j₀ + 1), φ_good S_B l) = 0 :=
          Finset.sum_eq_zero fun S_B _ => by simp [φ_good, hg]
        rw [hgood0, hbad1, zero_add]
    · simp only [hw, ↓reduceIte, Finset.sum_const_zero, zero_add]
  have h_sum_good : ∀ S_B ∈ Finset.range (3 * j₀ + 1),
      ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (D_goodS S_B) w| ≤
        (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
          ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2) := by
    intro S_B hSB_mem
    by_cases hSB_cond : 7 * j₀ < 4 * S_B ∧ 5 * S_B < 11 * j₀
    · have h3_le_2 : 3 ^ (j + 1) ≤ 2 ^ S_B := pow_three_mul_lt_sum_cond hj hSB_cond.1
      let P_B : ZMod (3 ^ (j + 1)) → ℝ := fun u =>
        geomRealTupleExpect j₀ (fun l_B =>
          if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u then 1 else 0)
      have hPB_nonneg : ∀ u, 0 ≤ P_B u := fun u =>
        geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
      have hPB_sum_le : ∑ u : ZMod (3 ^ (j + 1)), P_B u ≤ 1 := by
        dsimp [P_B]
        rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ j₀ 1 (by norm_num)
          (fun u l_B => if GoodB l_B ∧ l_B.sum = S_B ∧
            syracIterOffset (halfMod3Pow (j + 1)) l_B = u then (1 : ℝ) else 0)
          (fun _ _ _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
        refine geomRealTupleExpect_le_const j₀ 1 (by norm_num) _ fun l_B _ _ => ⟨?_, ?_⟩
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        · by_cases hc : GoodB l_B ∧ l_B.sum = S_B
          · have heq : (∑ u : ZMod (3 ^ (j + 1)), if GoodB l_B ∧ l_B.sum = S_B ∧
                syracIterOffset (halfMod3Pow (j + 1)) l_B = u then (1 : ℝ) else 0) =
                ∑ u : ZMod (3 ^ (j + 1)), if u = syracIterOffset (halfMod3Pow (j + 1)) l_B then 1 else 0 :=
              Finset.sum_congr rfl fun u _ => by simp [hc, eq_comm]
            rw [heq, Finset.sum_ite_eq' Finset.univ (syracIterOffset (halfMod3Pow (j + 1)) l_B)]
            simp only [Finset.mem_univ, ↓reduceIte, le_refl]
          · have hzero : (∑ u : ZMod (3 ^ (j + 1)), if GoodB l_B ∧ l_B.sum = S_B ∧
                syracIterOffset (halfMod3Pow (j + 1)) l_B = u then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun u _ => ?_
              by_cases h : GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u
              · exact absurd ⟨h.1, h.2.1⟩ hc
              · simp [h]
            rw [hzero]
            exact zero_le_one
      have hPB_point : ∀ u : ZMod (3 ^ (j + 1)),
          P_B u ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (j + 1) := by
        intro u
        dsimp [P_B]
        have hswap_P : (fun l_B : List ℕ =>
            if GoodB l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u then (1 : ℝ) else 0) =
            fun l_B => if l_B.sum = S_B ∧
              (PrefixGood D₀ l_B ∧ l_B.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l_B = u) then
              (1 : ℝ) else 0 := by
          funext l_B
          by_cases h : l_B.sum = S_B
          · by_cases hg1 : PrefixGood D₀ l_B
            · by_cases ho : syracIterOffset (halfMod3Pow (j + 1)) l_B = u
              · simp [GoodB, h, hSB_cond.1, hSB_cond.2, hg1, ho]
              · simp [GoodB, h, ho]
            · simp [GoodB, h, hg1]
          · simp [h]
        rw [hswap_P, geomRealTupleExpect_eq_finset_sum_of_sum_eq j₀ S_B S_B le_rfl]
        have hflt_card :
            ((boundedTuples S_B j₀).filter (fun l => l.sum = S_B ∧
              (PrefixGood D₀ l ∧ l.sum = S_B ∧ syracIterOffset (halfMod3Pow (j + 1)) l = u))).card =
            ((boundedTuples S_B j₀).filter (fun l => PrefixGood D₀ l ∧ l.sum = S_B ∧
              syracIterOffset (halfMod3Pow (j + 1)) l = u)).card := by
          congr 1; exact Finset.filter_congr fun _ _ => by tauto
        rw [hflt_card]
        have hcard := rescaled_fiber_card_le hj₀1 (k := j + 1) (S_B := S_B) (D₀ := D₀) u
        have hcard' :
            (((boundedTuples S_B j₀).filter (fun l => PrefixGood D₀ l ∧ l.sum = S_B ∧
              syracIterOffset (halfMod3Pow (j + 1)) l = u)).card : ℝ) ≤
              (j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ (j + 1) + 1 := by
          convert hcard using 2
        have hQ3 : (3 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ S_B := by exact_mod_cast h3_le_2
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ S_B := by positivity
        have hinv2 : (1 / 2 : ℝ) ^ S_B = ((2 : ℝ) ^ S_B)⁻¹ := by simp [one_div]
        rw [hinv2]
        have hinv_le : ((2 : ℝ) ^ S_B)⁻¹ ≤ ((3 : ℝ) ^ (j + 1))⁻¹ :=
          (inv_le_inv₀ hpos2 (by positivity)).mpr hQ3
        calc (((boundedTuples S_B j₀).filter _).card : ℝ) * ((2 : ℝ) ^ S_B)⁻¹
            ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀ * (2 : ℝ) ^ S_B / (3 : ℝ) ^ (j + 1) + 1) * ((2 : ℝ) ^ S_B)⁻¹ :=
              mul_le_mul_of_nonneg_right hcard' (inv_nonneg.mpr hpos2.le)
          _ = ((j₀ : ℝ) * (2 : ℝ) ^ D₀) / (3 : ℝ) ^ (j + 1) + ((2 : ℝ) ^ S_B)⁻¹ := by
              field_simp [hpos2.ne']
          _ ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀) / (3 : ℝ) ^ (j + 1) + ((3 : ℝ) ^ (j + 1))⁻¹ := by
              linarith
          _ = ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (j + 1) := by ring
      have hparseval_PB :
          ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFT (3 ^ (j + 1)) P_B ξ‖ ^ 2 ≤
            (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 := by
        rw [parseval_zmodFT (3 ^ (j + 1)) (Nat.one_le_pow _ _ (by decide)) P_B]
        have hsq_le : ∑ u : ZMod (3 ^ (j + 1)), (P_B u) ^ 2 ≤
            (((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (j + 1)) * ∑ u : ZMod (3 ^ (j + 1)), P_B u := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun u _ => ?_
          rw [sq, mul_comm (P_B u) _]
          exact mul_le_mul_of_nonneg_right (hPB_point u) (hPB_nonneg u)
        calc ((3 ^ (j + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ (j + 1)), (P_B u) ^ 2
            ≤ (3 : ℝ) ^ (j + 1) *
                ((((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) / (3 : ℝ) ^ (j + 1)) *
                  ∑ u : ZMod (3 ^ (j + 1)), P_B u) := by
              push_cast; exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) * ∑ u : ZMod (3 ^ (j + 1)), P_B u := by
              have hne : (3 : ℝ) ^ (j + 1) ≠ 0 := by positivity
              field_simp [hne]
          _ ≤ ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) * 1 :=
              mul_le_mul_of_nonneg_left hPB_sum_le (by positivity)
          _ = (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 := mul_one _
      have hFT_fac : ∀ ξ : ZMod (3 ^ (j + 1)), ¬ 3 ∣ ξ.val →
          ‖zmodFT (3 ^ (j + 1)) (D_goodS S_B) ξ‖ ≤
            ‖zmodFT (3 ^ (j + 1)) P_B ξ‖ *
              (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) := by
        intro ξ hndvd
        let ξ₁ : ZMod (3 ^ j₁) := projMod3Pow (j + 1) j₁ (by omega)
          (ξ * (halfMod3Pow (j + 1)) ^ S_B)
        have hndvd1 : ¬ 3 ∣ ξ₁.val := by
          have hnz := not_three_dvd_mul_halfMod3Pow (n := j + 1) (L₀ := S_B) (by omega) hndvd
          have hval_m : ξ₁.val = (ξ * (halfMod3Pow (j + 1)) ^ S_B).val % 3 ^ j₁ := by
            have hcast : ξ₁ = (((ξ * (halfMod3Pow (j + 1)) ^ S_B).val : ℕ) : ZMod (3 ^ j₁)) := by
              dsimp [ξ₁]
              have := map_natCast (projMod3Pow (j + 1) j₁ (by omega))
                (ξ * (halfMod3Pow (j + 1)) ^ S_B).val
              simpa [ZMod.natCast_zmod_val] using this
            rw [hcast, ZMod.val_natCast]
          have h3pow : 3 ∣ 3 ^ j₁ := dvd_pow_self 3 (by omega)
          rw [hval_m]
          intro h3
          exact hnz (Nat.dvd_of_mod_eq_zero (by
            have hm := Nat.mod_mod_of_dvd (ξ * (halfMod3Pow (j + 1)) ^ S_B).val h3pow
            rw [← hm]; exact Nat.dvd_iff_mod_eq_zero.mp h3))
        have hFT_D :
            zmodFT (3 ^ (j + 1)) (D_goodS S_B) ξ =
              zmodFT (3 ^ (j + 1)) P_B ξ * syracIterChar j₁ ξ₁ := by
          dsimp [D_goodS, φ_good, P_B, ξ₁]
          convert goodS_zmodFT_eq j j₀ j₁ hj_add hj₁1 S_B GoodB ξ
        rw [hFT_D, norm_mul]
        exact mul_le_mul_of_nonneg_left (hdec j₁ j₁ hj₁1 le_rfl ξ₁ hndvd1) (norm_nonneg _)
      have hsq_all :
          (∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (D_goodS S_B) w|) ^ 2 ≤
            ((C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
              ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) ^ 2 := by
        have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset (ZMod (3 ^ (j + 1))))
          (fun _ : ZMod (3 ^ (j + 1)) => (1 : ℝ))
          (fun w => |liftDiff j (D_goodS S_B) w|)
        have hcs : (∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (D_goodS S_B) w|) ^ 2 ≤
            ((Finset.univ : Finset (ZMod (3 ^ (j + 1)))).card : ℝ) *
              ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (D_goodS S_B) w| ^ 2 := by
          simpa using hcs_raw
        have hcard3 : ((Finset.univ : Finset (ZMod (3 ^ (j + 1)))).card : ℝ) = (3 ^ (j + 1) : ℕ) := by
          rw [Finset.card_univ, ZMod.card]
        have hsq_abs : (∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (D_goodS S_B) w| ^ 2) =
            ∑ w : ZMod (3 ^ (j + 1)), (liftDiff j (D_goodS S_B) w) ^ 2 := by
          refine Finset.sum_congr rfl fun w _ => sq_abs _
        rw [hcard3, hsq_abs, ← parseval_zmodFT (3 ^ (j + 1)) (Nat.one_le_pow _ _ (by decide))] at hcs
        have hFT_sq :
            ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFT (3 ^ (j + 1)) (liftDiff j (D_goodS S_B)) ξ‖ ^ 2 ≤
              (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) ^ 2 *
                ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFT (3 ^ (j + 1)) P_B ξ‖ ^ 2 := by
          calc ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFT (3 ^ (j + 1)) (liftDiff j (D_goodS S_B)) ξ‖ ^ 2
              ≤ ∑ ξ : ZMod (3 ^ (j + 1)),
                  (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) ^ 2 *
                    ‖zmodFT (3 ^ (j + 1)) P_B ξ‖ ^ 2 := by
                refine Finset.sum_le_sum fun ξ _ => ?_
                rw [zmodFT_liftDiff j (D_goodS S_B) ξ]
                split_ifs with h3
                · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
                  positivity
                · have hle := hFT_fac ξ h3
                  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
                  calc ‖zmodFT (3 ^ (j + 1)) (D_goodS S_B) ξ‖ ^ 2
                      ≤ (‖zmodFT (3 ^ (j + 1)) P_B ξ‖ *
                          (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ)))) ^ 2 := hsq
                    _ = (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) ^ 2 *
                          ‖zmodFT (3 ^ (j + 1)) P_B ξ‖ ^ 2 := by ring
            _ = (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) ^ 2 *
                  ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFT (3 ^ (j + 1)) P_B ξ‖ ^ 2 :=
                (Finset.mul_sum _ _ _).symm
        have hD0_even : 2 * (D₀ / 2) = D₀ := by
          have hmul : D₀ = 2 * (8 * (A + 4) * (Nat.log 2 (j + 2) + 1)) := by dsimp [D₀]; ring
          rw [hmul, Nat.mul_div_right _ (by decide)]
        have hPB_sq : (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 ≤ (((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) ^ 2 := by
          have h2pow : ((2 : ℝ) ^ (D₀ / 2)) ^ 2 = (2 : ℝ) ^ D₀ := by
            rw [← pow_mul, mul_comm, hD0_even]
          have hj_ge1 : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj₀1
          have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ D₀ := one_le_pow₀ (by norm_num)
          have hsq1 : (j₀ : ℝ) + 1 ≤ ((j₀ : ℝ) + 1) ^ 2 := by
            rw [sq]; exact le_mul_of_one_le_right (by linarith) (by linarith)
          have hmul2 : (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 ≤ ((j₀ : ℝ) + 1) ^ 2 * (2 : ℝ) ^ D₀ := by
            have hstep : (j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1 ≤ (j₀ : ℝ) * (2 : ℝ) ^ D₀ + (2 : ℝ) ^ D₀ := by
              linarith
            have hstep2 : ((j₀ : ℝ) + 1) * (2 : ℝ) ^ D₀ ≤ ((j₀ : ℝ) + 1) ^ 2 * (2 : ℝ) ^ D₀ :=
              mul_le_mul_of_nonneg_right hsq1 (pow_nonneg (by norm_num) D₀)
            linarith
          rw [mul_pow, h2pow]
          exact hmul2
        calc (∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (D_goodS S_B) w|) ^ 2
            ≤ ∑ ξ : ZMod (3 ^ (j + 1)), ‖zmodFT (3 ^ (j + 1)) (liftDiff j (D_goodS S_B)) ξ‖ ^ 2 := hcs
          _ ≤ (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) ^ 2 *
                ((j₀ : ℝ) * (2 : ℝ) ^ D₀ + 1) :=
              le_trans hFT_sq (mul_le_mul_of_nonneg_left hparseval_PB (by positivity))
          _ ≤ (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) ^ 2 *
                (((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) ^ 2 :=
              mul_le_mul_of_nonneg_left hPB_sq (by positivity)
          _ = ((C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
                ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp hsq_all
    · have hzero_fn : D_goodS S_B = 0 := by
        funext w
        dsimp [D_goodS]
        have h00 : geomRealTupleExpect (j₀ + j₁) (fun _ => (0 : ℝ)) = 0 := by
          rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
            geomRealTupleExpect_mul_left, zero_mul]
        refine Eq.trans ?_ h00
        refine geomRealTupleExpect_congr_len_r _ _ _ fun l _ _ => ?_
        by_cases h1 : GoodB (l.take j₀) ∧ (l.take j₀).sum = S_B
        · exact absurd ⟨by rw [← h1.2]; exact h1.1.2.1, by rw [← h1.2]; exact h1.1.2.2⟩ hSB_cond
        · have hfg : φ_good S_B l = 0 := by simp [φ_good, h1]
          simp [hfg]
      have hzero_lift : liftDiff j (D_goodS S_B) = 0 := by
        funext w; unfold liftDiff marginal3; simp [hzero_fn]
      simp only [hzero_lift, Pi.zero_apply, abs_zero, Finset.sum_const_zero]
      positivity
  have h_sum_bad :
      ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j D_bad w| ≤
        2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
    have hpt : ∀ w, |liftDiff j D_bad w| ≤
        D_bad w + (1 / 3 : ℝ) * marginal3 (j + 1) j (Nat.le_succ j) D_bad (projMod3Pow (j + 1) j (Nat.le_succ j) w) := by
      intro w
      have hnn1 : 0 ≤ D_bad w :=
        geomRealTupleExpect_nonneg fun _ _ _ => by dsimp [φ_bad]; split_ifs <;> norm_num
      have hnn2 : 0 ≤ marginal3 (j + 1) j (Nat.le_succ j) D_bad (projMod3Pow (j + 1) j (Nat.le_succ j) w) :=
        marginal3_nonneg (Nat.le_succ j) (fun _ =>
          geomRealTupleExpect_nonneg fun _ _ _ => by dsimp [φ_bad]; split_ifs <;> norm_num) _
      unfold liftDiff
      have hsub := abs_sub_le (D_bad w) 0
        ((1 / 3 : ℝ) * marginal3 (j + 1) j (Nat.le_succ j) D_bad (projMod3Pow (j + 1) j (Nat.le_succ j) w))
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hnn1,
        abs_of_nonneg (mul_nonneg (by norm_num) hnn2)] at hsub
      exact hsub
    have hsum_Dbad : ∑ w : ZMod (3 ^ (j + 1)), D_bad w =
        geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
      dsimp [D_bad]
      rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ (j₀ + j₁) 1 (by norm_num)
        (fun w l => if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_bad l else 0)
        (fun _ _ _ _ _ => by dsimp [φ_bad]; split_ifs <;> norm_num)]
      have hcol : (fun l => ∑ w : ZMod (3 ^ (j + 1)),
          if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_bad l else 0) = φ_bad := by
        funext l
        have h1 : ∀ w, (if syracIterOffset (halfMod3Pow (j + 1)) l = w then φ_bad l else 0) =
            if w = syracIterOffset (halfMod3Pow (j + 1)) l then φ_bad l else 0 := fun w => by simp [eq_comm]
        simp_rw [h1]
        rw [Finset.sum_ite_eq' Finset.univ (syracIterOffset (halfMod3Pow (j + 1)) l)]
        simp
      rw [hcol]
      dsimp [φ_bad]
      rw [geomRealTupleExpect_append_split j₀ j₁ (fun l₁ _ => if ¬ GoodB l₁ then (1 : ℝ) else 0)]
      congr 1; funext l₁
      rw [show (fun _ : List ℕ => if ¬ GoodB l₁ then (1 : ℝ) else 0) =
          fun _ => (if ¬ GoodB l₁ then (1 : ℝ) else 0) * 1 by funext _; ring,
        geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
    have hsum_mrg :
        (1 / 3 : ℝ) * ∑ w : ZMod (3 ^ (j + 1)),
          marginal3 (j + 1) j (Nat.le_succ j) D_bad (projMod3Pow (j + 1) j (Nat.le_succ j) w) =
          ∑ w : ZMod (3 ^ (j + 1)), D_bad w := by
      have : NeZero (3 ^ j) := neZero_three_pow j
      let F := marginal3 (j + 1) j (Nat.le_succ j) D_bad
      let p : ZMod (3 ^ (j + 1)) → ℝ := fun w => F (projMod3Pow (j + 1) j (Nat.le_succ j) w)
      have hmarg_p : ∀ y : ZMod (3 ^ j), marginal3 (j + 1) j (Nat.le_succ j) p y = 3 * F y := by
        intro y
        let w₀ : ZMod (3 ^ (j + 1)) := (y.val : ZMod (3 ^ (j + 1)))
        have hpw0 : projMod3Pow (j + 1) j (Nat.le_succ j) w₀ = y := by
          dsimp [w₀]
          have hm := map_natCast (projMod3Pow (j + 1) j (Nat.le_succ j)) y.val
          change projMod3Pow (j + 1) j (Nat.le_succ j) (y.val : ZMod (3 ^ (j + 1))) = y
          rw [hm, ZMod.natCast_zmod_val]
        rw [← hpw0]
        have hconst : ∑ r ∈ Finset.range 3, p (w₀ + ((3 ^ j * r : ℕ) : ZMod (3 ^ (j + 1)))) =
            ∑ _r ∈ Finset.range 3, F (projMod3Pow (j + 1) j (Nat.le_succ j) w₀) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp [p]
          rw [projMod3Pow_add_kernel]
        rw [← sum_fiber_eq_marginal3 j p w₀, hconst, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]; norm_num
      have hsum_p := marginal3_sum (Nat.le_succ j) p
      have hsum_Fy : ∑ y : ZMod (3 ^ j), F y = ∑ w : ZMod (3 ^ (j + 1)), D_bad w :=
        marginal3_sum (Nat.le_succ j) D_bad
      have hsum_3F : ∑ y : ZMod (3 ^ j), marginal3 (j + 1) j (Nat.le_succ j) p y =
          3 * ∑ y : ZMod (3 ^ j), F y := by
        simp_rw [hmarg_p, ← Finset.mul_sum]
      calc (1 / 3 : ℝ) * ∑ w : ZMod (3 ^ (j + 1)), p w
          = (1 / 3 : ℝ) * (3 * ∑ y : ZMod (3 ^ j), F y) := by rw [← hsum_p, hsum_3F]
        _ = ∑ y : ZMod (3 ^ j), F y := by ring
        _ = ∑ w : ZMod (3 ^ (j + 1)), D_bad w := hsum_Fy
    calc ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j D_bad w|
        ≤ ∑ w : ZMod (3 ^ (j + 1)),
            (D_bad w + (1 / 3 : ℝ) * marginal3 (j + 1) j (Nat.le_succ j) D_bad
              (projMod3Pow (j + 1) j (Nat.le_succ j) w)) := Finset.sum_le_sum fun w _ => hpt w
      _ = ∑ w : ZMod (3 ^ (j + 1)), D_bad w +
            (1 / 3 : ℝ) * ∑ w : ZMod (3 ^ (j + 1)),
              marginal3 (j + 1) j (Nat.le_succ j) D_bad (projMod3Pow (j + 1) j (Nat.le_succ j) w) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
            rw [hsum_mrg, hsum_Dbad]; ring
  have hlift_decomp : ∀ w : ZMod (3 ^ (j + 1)),
      liftDiff j (syracIterDist (j + 1) (j + 1)) w =
        (∑ S_B ∈ Finset.range (3 * j₀ + 1), liftDiff j (D_goodS S_B) w) + liftDiff j D_bad w := by
    intro w
    unfold liftDiff marginal3
    have h1 : (∑ x : ZMod (3 ^ (j + 1)),
        if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
          (∑ S_B ∈ Finset.range (3 * j₀ + 1), D_goodS S_B x) + D_bad x
        else 0) =
        (∑ S_B ∈ Finset.range (3 * j₀ + 1), ∑ x : ZMod (3 ^ (j + 1)),
          if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
            D_goodS S_B x else 0) +
        (∑ x : ZMod (3 ^ (j + 1)),
          if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
            D_bad x else 0) := by
      have ha : (∑ x : ZMod (3 ^ (j + 1)),
          if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
            (∑ S_B ∈ Finset.range (3 * j₀ + 1), D_goodS S_B x) + D_bad x else 0) =
          (∑ x : ZMod (3 ^ (j + 1)),
            if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
              ∑ S_B ∈ Finset.range (3 * j₀ + 1), D_goodS S_B x else 0) +
          ∑ x : ZMod (3 ^ (j + 1)),
            if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
              D_bad x else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      rw [ha]
      congr 1
      have hpush : (∑ x : ZMod (3 ^ (j + 1)),
          if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
            ∑ S_B ∈ Finset.range (3 * j₀ + 1), D_goodS S_B x else 0) =
          ∑ x : ZMod (3 ^ (j + 1)), ∑ S_B ∈ Finset.range (3 * j₀ + 1),
            if projMod3Pow (j + 1) j (Nat.le_succ j) x = projMod3Pow (j + 1) j (Nat.le_succ j) w then
              D_goodS S_B x else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      rw [hpush, Finset.sum_comm]
    simp_rw [hdecomp, h1]
    rw [Finset.sum_sub_distrib]
    simp_rw [← Finset.mul_sum]
    ring
  have hgood_tot :
      ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (syracIterDist (j + 1) (j + 1)) w| ≤
        (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
          ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) +
        2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
    let Gstep : ℕ → ZMod (3 ^ (j + 1)) → ℝ := D_goodS
    let Bstep : ZMod (3 ^ (j + 1)) → ℝ := D_bad
    have hpt : ∀ w : ZMod (3 ^ (j + 1)),
        |liftDiff j (syracIterDist (j + 1) (j + 1)) w| ≤
          (∑ S_B ∈ Finset.range (3 * j₀ + 1), |liftDiff j (Gstep S_B) w|) + |liftDiff j Bstep w| := by
      intro w
      have hld := hlift_decomp w
      change liftDiff j (syracIterDist (j + 1) (j + 1)) w =
        (∑ S_B ∈ Finset.range (3 * j₀ + 1), liftDiff j (Gstep S_B) w) + liftDiff j Bstep w at hld
      rw [hld]
      have hsum_abs : |∑ S_B ∈ Finset.range (3 * j₀ + 1), liftDiff j (Gstep S_B) w| ≤
          ∑ S_B ∈ Finset.range (3 * j₀ + 1), |liftDiff j (Gstep S_B) w| :=
        Finset.abs_sum_le_sum_abs (fun S_B => liftDiff j (Gstep S_B) w) (Finset.range (3 * j₀ + 1))
      exact le_trans
        (abs_add_le (∑ S_B ∈ Finset.range (3 * j₀ + 1), liftDiff j (Gstep S_B) w) (liftDiff j Bstep w))
        (add_le_add hsum_abs le_rfl)
    calc ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (syracIterDist (j + 1) (j + 1)) w|
        ≤ ∑ w : ZMod (3 ^ (j + 1)),
            ((∑ S_B ∈ Finset.range (3 * j₀ + 1), |liftDiff j (Gstep S_B) w|) +
              |liftDiff j Bstep w|) := Finset.sum_le_sum fun w _ => hpt w
      _ = (∑ S_B ∈ Finset.range (3 * j₀ + 1), ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j (Gstep S_B) w|) +
            ∑ w : ZMod (3 ^ (j + 1)), |liftDiff j Bstep w| := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ ≤ (∑ _S_B ∈ Finset.range (3 * j₀ + 1),
              (C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) * ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) +
            2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
          exact add_le_add (Finset.sum_le_sum h_sum_good) h_sum_bad
      _ = (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
            ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) +
            2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hj_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
  have hj1_bd :
      (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
        ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) ≤
      ((40 : ℝ) ^ (40 * A + 200) * (4 : ℝ) ^ (8 * (A + 4)) * 16 * C_dec) *
        ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
    have hj1_pos : (0 : ℝ) < (j₁ : ℝ) := by positivity
    have hj1_r : ((j + 1 : ℕ) : ℝ) ≤ 40 * (j₁ : ℝ) := by
      exact_mod_cast (by omega : j + 1 ≤ 40 * j₁)
    have hrpow1 : (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ)) ≤
        (40 : ℝ) ^ (40 * A + 200) * ((j + 1 : ℕ) : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg hj1_pos.le, Real.rpow_neg hj_pos.le, Real.rpow_natCast, Real.rpow_natCast]
      rw [le_mul_inv_iff₀ (pow_pos hj_pos _), inv_mul_le_iff₀ (pow_pos hj1_pos _)]
      calc (((j + 1 : ℕ) : ℝ) ^ (40 * A + 200))
          ≤ (40 * (j₁ : ℝ)) ^ (40 * A + 200) := pow_le_pow_left₀ (by positivity) hj1_r _
        _ = (40 : ℝ) ^ (40 * A + 200) * (j₁ : ℝ) ^ (40 * A + 200) := by rw [mul_pow]
        _ = (j₁ : ℝ) ^ (40 * A + 200) * (40 : ℝ) ^ (40 * A + 200) := by ring
    have hlog_pow : 2 ^ (Nat.log 2 (j + 2)) ≤ j + 2 := Nat.pow_log_le_self 2 (by omega)
    have hpow2 : (2 : ℝ) ^ (Nat.log 2 (j + 2) + 1) ≤ 4 * ((j + 1 : ℕ) : ℝ) := by
      have hnat : 2 ^ (Nat.log 2 (j + 2) + 1) ≤ 4 * (j + 1) := by rw [pow_succ]; omega
      exact_mod_cast hnat
    have hD0_le : D₀ / 2 ≤ 8 * (A + 4) * (Nat.log 2 (j + 2) + 1) := by
      have hD0_eq : D₀ = 2 * (8 * (A + 4) * (Nat.log 2 (j + 2) + 1)) := by dsimp [D₀]; ring
      rw [hD0_eq, Nat.mul_div_right _ (by decide)]
    have hD0_r : (2 : ℝ) ^ (D₀ / 2) ≤
        (4 : ℝ) ^ (8 * (A + 4)) * ((j + 1 : ℕ) : ℝ) ^ (8 * (A + 4)) := by
      calc (2 : ℝ) ^ (D₀ / 2)
          ≤ (2 : ℝ) ^ (8 * (A + 4) * (Nat.log 2 (j + 2) + 1)) :=
            pow_le_pow_right₀ (by norm_num) hD0_le
        _ = ((2 : ℝ) ^ (Nat.log 2 (j + 2) + 1)) ^ (8 * (A + 4)) := by
            rw [mul_comm, pow_mul]
        _ ≤ (4 * ((j + 1 : ℕ) : ℝ)) ^ (8 * (A + 4)) := pow_le_pow_left₀ (by positivity) hpow2 _
        _ = (4 : ℝ) ^ (8 * (A + 4)) * ((j + 1 : ℕ) : ℝ) ^ (8 * (A + 4)) := mul_pow _ _ _
    have h3j0 : (3 * (j₀ : ℝ) + 1) ≤ 4 * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 * j₀ + 1 ≤ 4 * (j + 1))
    have hj01_r : ((j₀ : ℝ) + 1) ≤ 4 * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j₀ + 1 ≤ 4 * (j + 1))
    have hexp_dom : ((j + 1 : ℕ) : ℝ) ^ (8 * (A + 4) + 2) *
        ((j + 1 : ℕ) : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ)) ≤
        ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast ((j + 1 : ℕ) : ℝ) (8 * (A + 4) + 2), ← Real.rpow_add hj_pos]
      refine Real.rpow_le_rpow_of_exponent_le hj_ge1 ?_
      have hle_n : 8 * (A + 4) + 2 + (A + 2) ≤ 40 * A + 200 := by omega
      have hle_r : ((8 * (A + 4) + 2 + (A + 2) : ℕ) : ℝ) ≤ ((40 * A + 200 : ℕ) : ℝ) := by
        exact_mod_cast hle_n
      push_cast at hle_r ⊢
      linarith
    calc (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
            ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2))
        ≤ (4 * ((j + 1 : ℕ) : ℝ)) *
            ((C_dec * ((40 : ℝ) ^ (40 * A + 200) * ((j + 1 : ℕ) : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ)))) *
              (4 * ((j + 1 : ℕ) : ℝ)) * ((4 : ℝ) ^ (8 * (A + 4)) * ((j + 1 : ℕ) : ℝ) ^ (8 * (A + 4)))) := by
          refine mul_le_mul h3j0 ?_ (by positivity) (by positivity)
          refine mul_le_mul (mul_le_mul
            (mul_le_mul_of_nonneg_left hrpow1 hC_pos.le) hj01_r (by positivity) (by positivity))
            hD0_r (by positivity) (by positivity)
      _ = ((40 : ℝ) ^ (40 * A + 200) * (4 : ℝ) ^ (8 * (A + 4)) * 16 * C_dec) *
            (((j + 1 : ℕ) : ℝ) ^ (8 * (A + 4) + 2) *
              ((j + 1 : ℕ) : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) := by
          rw [pow_add ((j + 1 : ℕ) : ℝ) (8 * (A + 4)) 2, pow_two]; ring
      _ ≤ ((40 : ℝ) ^ (40 * A + 200) * (4 : ℝ) ^ (8 * (A + 4)) * 16 * C_dec) *
            ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_dom (by positivity)
  have hbad_split :
      geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) ≤
        geomRealTupleExpect j₀ (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) +
          (geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) +
            geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)) := by
    have hpt : ∀ l : List ℕ, l.length = j₀ → (∀ c ∈ l, 1 ≤ c) →
        (if ¬ GoodB l then (1 : ℝ) else 0) ≤
          (if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) +
            ((if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) +
              (if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)) := by
      intro l _ _
      by_cases hg : GoodB l
      · simp only [hg, not_true_eq_false, ↓reduceIte]
        have : 0 ≤ (if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have : 0 ≤ (if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have : 0 ≤ (if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        by_cases h1 : PrefixGood D₀ l
        · by_cases h2 : 7 * j₀ < 4 * l.sum
          · have h3 : 11 * j₀ ≤ 5 * l.sum := by
              by_contra hlt
              exact hg ⟨h1, h2, Nat.lt_of_not_ge hlt⟩
            simp only [h1, not_true_eq_false, ↓reduceIte, h3, zero_add]
            have : 0 ≤ (if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            linarith
          · have h2' : 4 * l.sum ≤ 7 * j₀ := Nat.le_of_not_lt h2
            simp only [h1, not_true_eq_false, ↓reduceIte, h2', zero_add]
            have : 0 ≤ (if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            linarith
        · simp only [h1, not_false_eq_true, ↓reduceIte]
          have : 0 ≤ (if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          have : 0 ≤ (if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
    have hmono := geomRealTupleExpect_mono_of_bd j₀ 3 (by norm_num) _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun _ _ _ => ⟨by positivity, by split_ifs <;> norm_num⟩) hpt
    have hadd1 := geomRealTupleExpect_add_of_bd j₀ 2 (by norm_num)
      (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0)
      (fun l => (if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) +
        (if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0))
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun _ _ _ => ⟨by positivity, by split_ifs <;> norm_num⟩)
    have hadd2 := geomRealTupleExpect_add_of_bd j₀ 1 (by norm_num)
      (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0)
      (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun _ _ _ => by split_ifs <;> norm_num)
    linarith
  have hbad_t1 : 2 * geomRealTupleExpect j₀ (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) ≤
      2 * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
    have hpu := geomRealTupleExpect_prefixBad_union j₀ D₀
    have hlt_pow : j + 1 < 2 ^ (Nat.log 2 (j + 2) + 1) :=
      lt_of_lt_of_le (by omega : j + 1 < j + 2) (Nat.lt_pow_succ_log_self (by decide) (j + 2)).le
    have hinv_le : (1 / 2 : ℝ) ^ (Nat.log 2 (j + 2) + 1) ≤ ((j + 1 : ℕ) : ℝ)⁻¹ := by
      rw [one_div, inv_pow]
      refine inv_anti₀ hj_pos ?_
      exact_mod_cast hlt_pow.le
    have h34_le : (3 / 4 : ℝ) ^ D₀ ≤ (((j + 1 : ℕ) : ℝ)⁻¹) ^ (A + 3) := by
      have hD_ge : 3 * (A + 3) * (Nat.log 2 (j + 2) + 1) ≤ D₀ := by
        dsimp [D₀]
        exact Nat.mul_le_mul_right _ (by omega)
      calc (3 / 4 : ℝ) ^ D₀
          ≤ (3 / 4 : ℝ) ^ (3 * (A + 3) * (Nat.log 2 (j + 2) + 1)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hD_ge
        _ = ((3 / 4 : ℝ) ^ 3) ^ ((A + 3) * (Nat.log 2 (j + 2) + 1)) := by
            rw [mul_assoc, pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ ((A + 3) * (Nat.log 2 (j + 2) + 1)) :=
            pow_le_pow_left₀ (by positivity) (by norm_num : (3 / 4 : ℝ) ^ 3 ≤ 1 / 2) _
        _ = ((1 / 2 : ℝ) ^ (Nat.log 2 (j + 2) + 1)) ^ (A + 3) := by
            rw [mul_comm, pow_mul]
        _ ≤ (((j + 1 : ℕ) : ℝ)⁻¹) ^ (A + 3) := pow_le_pow_left₀ (by positivity) hinv_le _
    have hj0_le : (j₀ : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j₀ ≤ j + 1)
    have hpow_eq : ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ)⁻¹) ^ (A + 3) =
        ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg hj_pos.le, Real.rpow_natCast, inv_pow, pow_succ']
      field_simp [hj_pos.ne']
    calc 2 * geomRealTupleExpect j₀ (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0)
        ≤ 2 * ((j₀ : ℝ) * (3 / 4 : ℝ) ^ D₀) := mul_le_mul_of_nonneg_left hpu (by norm_num)
      _ ≤ 2 * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ)⁻¹) ^ (A + 3)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hj0_le h34_le (by positivity) (by positivity)) (by norm_num)
      _ = 2 * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by rw [hpow_eq]
  have hbad_t2 : 2 * geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) ≤
      (2 * (8 : ℝ) ^ (A + 2) * C_exp1) * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
    have hlc := geomRealTupleExpect_lower_chernoff_pow j₀
    have hj_8 : j + 1 ≤ 8 * (j₀ / 4 + 1) := by dsimp [j₀]; omega
    have hj_8r : ((j + 1 : ℕ) : ℝ) ^ (A + 2) ≤
        (8 : ℝ) ^ (A + 2) * ((j₀ / 4 + 1 : ℕ) : ℝ) ^ (A + 2) := by
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ 8 * ((j₀ / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast hj_8
      calc ((j + 1 : ℕ) : ℝ) ^ (A + 2)
          ≤ (8 * ((j₀ / 4 + 1 : ℕ) : ℝ)) ^ (A + 2) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
        _ = (8 : ℝ) ^ (A + 2) * ((j₀ / 4 + 1 : ℕ) : ℝ) ^ (A + 2) := mul_pow _ _ _
    have hprod : ((j + 1 : ℕ) : ℝ) ^ (A + 2) * (78125 / 82944 : ℝ) ^ (j₀ / 4) ≤
        (8 : ℝ) ^ (A + 2) * C_exp1 := by
      calc ((j + 1 : ℕ) : ℝ) ^ (A + 2) * (78125 / 82944 : ℝ) ^ (j₀ / 4)
          ≤ ((8 : ℝ) ^ (A + 2) * ((j₀ / 4 + 1 : ℕ) : ℝ) ^ (A + 2)) * (78125 / 82944 : ℝ) ^ (j₀ / 4) :=
            mul_le_mul_of_nonneg_right hj_8r (pow_nonneg (by norm_num) _)
        _ = (8 : ℝ) ^ (A + 2) * (((j₀ / 4 + 1 : ℕ) : ℝ) ^ (A + 2) * (78125 / 82944 : ℝ) ^ (j₀ / 4)) := by
            ring
        _ ≤ (8 : ℝ) ^ (A + 2) * C_exp1 :=
            mul_le_mul_of_nonneg_left (hC1 (j₀ / 4)) (pow_nonneg (by norm_num) _)
    rw [Real.rpow_neg hj_pos.le, Real.rpow_natCast]
    have hdiv : (78125 / 82944 : ℝ) ^ (j₀ / 4) ≤
        ((8 : ℝ) ^ (A + 2) * C_exp1) * (((j + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hj_pos _), mul_comm]
      exact hprod
    calc 2 * geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0)
        ≤ 2 * (78125 / 82944 : ℝ) ^ (j₀ / 4) := mul_le_mul_of_nonneg_left hlc (by norm_num)
      _ ≤ 2 * (((8 : ℝ) ^ (A + 2) * C_exp1) * (((j + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹) :=
          mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ = (2 * (8 : ℝ) ^ (A + 2) * C_exp1) * (((j + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹ := by ring
  have hbad_t3 : 2 * geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0) ≤
      (2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ (A + 2) * C_exp2) *
        ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
    have huc := geomRealTupleExpect_upper_chernoff_eleven_fifths j₀ 0
    simp only [Nat.add_zero] at huc
    let q : ℕ := j₀ / 5
    let r₂ : ℝ := (9 / 10 : ℝ) ^ 11 * (5 / 4 : ℝ) ^ 5
    have hq_exp : 11 * q ≤ (11 * j₀ + 4) / 5 := by dsimp [q]; omega
    have hj0_le_q : j₀ ≤ 4 + 5 * q := by dsimp [q]; omega
    have hr_bound : (9 / 10 : ℝ) ^ ((11 * j₀ + 4) / 5) * (5 / 4 : ℝ) ^ j₀ ≤
        (5 / 4 : ℝ) ^ 4 * r₂ ^ q := by
      have h9 : (9 / 10 : ℝ) ^ ((11 * j₀ + 4) / 5) ≤ (9 / 10 : ℝ) ^ (11 * q) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hq_exp
      have h5 : (5 / 4 : ℝ) ^ j₀ ≤ (5 / 4 : ℝ) ^ (4 + 5 * q) :=
        pow_le_pow_right₀ (by norm_num) hj0_le_q
      have h95 : (9 / 10 : ℝ) ^ (11 * q) * (5 / 4 : ℝ) ^ (4 + 5 * q) =
          (5 / 4 : ℝ) ^ 4 * r₂ ^ q := by
        dsimp [r₂]
        rw [pow_add (5 / 4 : ℝ) 4 (5 * q), pow_mul (9 / 10 : ℝ) 11 q,
          pow_mul (5 / 4 : ℝ) 5 q, mul_pow]
        ring
      exact (mul_le_mul h9 h5 (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)).trans_eq h95
    have hj_10 : j + 1 ≤ 10 * (q + 1) := by dsimp [q, j₀]; omega
    have hj_10r : ((j + 1 : ℕ) : ℝ) ^ (A + 2) ≤
        (10 : ℝ) ^ (A + 2) * ((q + 1 : ℕ) : ℝ) ^ (A + 2) := by
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ 10 * ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hj_10
      calc ((j + 1 : ℕ) : ℝ) ^ (A + 2)
          ≤ (10 * ((q + 1 : ℕ) : ℝ)) ^ (A + 2) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
        _ = (10 : ℝ) ^ (A + 2) * ((q + 1 : ℕ) : ℝ) ^ (A + 2) := mul_pow _ _ _
    have hprod : ((j + 1 : ℕ) : ℝ) ^ (A + 2) * r₂ ^ q ≤ (10 : ℝ) ^ (A + 2) * C_exp2 := by
      have hr2_nn : 0 ≤ r₂ := by dsimp [r₂]; positivity
      calc ((j + 1 : ℕ) : ℝ) ^ (A + 2) * r₂ ^ q
          ≤ ((10 : ℝ) ^ (A + 2) * ((q + 1 : ℕ) : ℝ) ^ (A + 2)) * r₂ ^ q :=
            mul_le_mul_of_nonneg_right hj_10r (pow_nonneg hr2_nn q)
        _ = (10 : ℝ) ^ (A + 2) * (((q + 1 : ℕ) : ℝ) ^ (A + 2) * r₂ ^ q) := by ring
        _ ≤ (10 : ℝ) ^ (A + 2) * C_exp2 :=
            mul_le_mul_of_nonneg_left (hC2 q) (pow_nonneg (by norm_num) _)
    rw [Real.rpow_neg hj_pos.le, Real.rpow_natCast]
    have hdiv : r₂ ^ q ≤
        ((10 : ℝ) ^ (A + 2) * C_exp2) * (((j + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hj_pos _), mul_comm]
      exact hprod
    calc 2 * geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)
        ≤ 2 * ((5 / 4 : ℝ) ^ 4 * r₂ ^ q) :=
          mul_le_mul_of_nonneg_left (le_trans huc hr_bound) (by norm_num)
      _ ≤ 2 * ((5 / 4 : ℝ) ^ 4 *
            (((10 : ℝ) ^ (A + 2) * C_exp2) * (((j + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv (by positivity)) (by norm_num)
      _ = (2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ (A + 2) * C_exp2) *
            (((j + 1 : ℕ) : ℝ) ^ (A + 2))⁻¹ := by ring
  have hbad_tot : 2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0) ≤
      (2 + 2 * (8 : ℝ) ^ (A + 2) * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ (A + 2) * C_exp2) *
        ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
    calc 2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0)
        ≤ 2 * geomRealTupleExpect j₀ (fun l => if ¬ PrefixGood D₀ l then (1 : ℝ) else 0) +
            (2 * geomRealTupleExpect j₀ (fun l => if 4 * l.sum ≤ 7 * j₀ then (1 : ℝ) else 0) +
              2 * geomRealTupleExpect j₀ (fun l => if 11 * j₀ ≤ 5 * l.sum then (1 : ℝ) else 0)) := by
          linarith [hbad_split]
      _ ≤ 2 * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) +
            ((2 * (8 : ℝ) ^ (A + 2) * C_exp1) * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) +
              (2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ (A + 2) * C_exp2) *
                ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) :=
          add_le_add hbad_t1 (add_le_add hbad_t2 hbad_t3)
      _ = (2 + 2 * (8 : ℝ) ^ (A + 2) * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ (A + 2) * C_exp2) *
            ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by ring
  refine le_trans hgood_tot ?_
  calc (3 * (j₀ : ℝ) + 1) * ((C_dec * (j₁ : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ))) *
          ((j₀ : ℝ) + 1) * (2 : ℝ) ^ (D₀ / 2)) +
        2 * geomRealTupleExpect j₀ (fun l => if ¬ GoodB l then (1 : ℝ) else 0)
      ≤ ((40 : ℝ) ^ (40 * A + 200) * (4 : ℝ) ^ (8 * (A + 4)) * 16 * C_dec) *
            ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) +
          (2 + 2 * (8 : ℝ) ^ (A + 2) * C_exp1 + 2 * (5 / 4 : ℝ) ^ 4 * (10 : ℝ) ^ (A + 2) * C_exp2) *
            ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := add_le_add hj1_bd hbad_tot
    _ = C_step * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by dsimp [C_step]; ring

private theorem sum_projMod3Pow_eq_mul_sum {k₁ k₀ : ℕ} (hk : k₀ ≤ k₁) (g : ZMod (3 ^ k₀) → ℝ) :
    have := neZero_three_pow k₁
    have := neZero_three_pow k₀
    ∑ w : ZMod (3 ^ k₁), g (projMod3Pow k₁ k₀ hk w) =
      ((3 ^ (k₁ - k₀) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ k₀), g u := by
  have := neZero_three_pow k₁
  have := neZero_three_pow k₀
  have hfw := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (ZMod (3 ^ k₁))))
    (t := (Finset.univ : Finset (ZMod (3 ^ k₀))))
    (f := fun w => g (projMod3Pow k₁ k₀ hk w)) (g := projMod3Pow k₁ k₀ hk)
    (fun _ _ => Finset.mem_univ _)
  have hfib : ∀ u : ZMod (3 ^ k₀),
      (∑ w ∈ Finset.univ.filter (fun w => projMod3Pow k₁ k₀ hk w = u),
        g (projMod3Pow k₁ k₀ hk w)) = ((3 ^ (k₁ - k₀) : ℕ) : ℝ) * g u := by
    intro u
    have hconst :
        (∑ w ∈ Finset.univ.filter (fun w => projMod3Pow k₁ k₀ hk w = u),
          g (projMod3Pow k₁ k₀ hk w)) =
        ∑ _w ∈ Finset.univ.filter (fun w => projMod3Pow k₁ k₀ hk w = u), g u := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [(Finset.mem_filter.mp hw).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hset :
        (Finset.univ.filter fun w : ZMod (3 ^ k₁) => projMod3Pow k₁ k₀ hk w = u) =
        (Finset.range (3 ^ (k₁ - k₀))).image
          (fun r => (u.val : ZMod (3 ^ k₁)) + ((3 ^ k₀ * r : ℕ) : ZMod (3 ^ k₁))) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hw
        let w₀ : ZMod (3 ^ k₁) := (u.val : ZMod (3 ^ k₁))
        have hpw0 : projMod3Pow k₁ k₀ hk w₀ = u := by
          dsimp [w₀]
          have hm := map_natCast (projMod3Pow k₁ k₀ hk) u.val
          change projMod3Pow k₁ k₀ hk (u.val : ZMod (3 ^ k₁)) = u
          rw [hm, ZMod.natCast_zmod_val]
        have hdiff : projMod3Pow k₁ k₀ hk (w - w₀) = 0 := by rw [map_sub, hw, hpw0, sub_self]
        have hdvd : ((3 ^ k₀ : ℕ) : ℤ) ∣ ((w - w₀).val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have h1 := map_natCast (projMod3Pow k₁ k₀ hk) (w - w₀).val
          rw [ZMod.natCast_zmod_val] at h1
          simpa using h1.symm.trans hdiff
        obtain ⟨r, hr_eq⟩ := Int.ofNat_dvd.mp hdvd
        have hr_lt : r < 3 ^ (k₁ - k₀) := by
          have hlt : 3 ^ k₀ * r < 3 ^ k₁ := by rw [← hr_eq]; exact ZMod.val_lt _
          have hk1 : 3 ^ k₁ = 3 ^ k₀ * 3 ^ (k₁ - k₀) := by
            rw [← pow_add, Nat.add_sub_cancel' hk]
          rw [hk1] at hlt
          exact Nat.lt_of_mul_lt_mul_left hlt
        refine ⟨r, hr_lt, ?_⟩
        have hcast : ((3 ^ k₀ * r : ℕ) : ZMod (3 ^ k₁)) = w - w₀ := by
          rw [← hr_eq, ZMod.natCast_zmod_val]
        dsimp [w₀] at hcast ⊢
        rw [hcast]; ring
      · rintro ⟨r, _, rfl⟩
        rw [map_add]
        have h1 : projMod3Pow k₁ k₀ hk (u.val : ZMod (3 ^ k₁)) = u := by
          have hm := map_natCast (projMod3Pow k₁ k₀ hk) u.val
          change projMod3Pow k₁ k₀ hk (u.val : ZMod (3 ^ k₁)) = u
          rw [hm, ZMod.natCast_zmod_val]
        have h2 : projMod3Pow k₁ k₀ hk ((3 ^ k₀ * r : ℕ) : ZMod (3 ^ k₁)) = 0 := by
          have hm := map_natCast (projMod3Pow k₁ k₀ hk) (3 ^ k₀ * r)
          change projMod3Pow k₁ k₀ hk ((3 ^ k₀ * r : ℕ) : ZMod (3 ^ k₁)) = 0
          rw [hm, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        rw [h1, h2, add_zero]
    have hinj : Set.InjOn (fun r => (u.val : ZMod (3 ^ k₁)) + ((3 ^ k₀ * r : ℕ) : ZMod (3 ^ k₁)))
        (Finset.range (3 ^ (k₁ - k₀))) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have hlt1 := Finset.mem_range.mp hr₁
      have hlt2 := Finset.mem_range.mp hr₂
      have hsub := add_left_cancel heq
      have hval := congrArg ZMod.val hsub
      have hk1 : 3 ^ k₁ = 3 ^ k₀ * 3 ^ (k₁ - k₀) := by rw [← pow_add, Nat.add_sub_cancel' hk]
      have hm1 : 3 ^ k₀ * r₁ < 3 ^ k₁ := by
        rw [hk1]; exact Nat.mul_lt_mul_of_pos_left hlt1 (pow_pos (by decide) k₀)
      have hm2 : 3 ^ k₀ * r₂ < 3 ^ k₁ := by
        rw [hk1]; exact Nat.mul_lt_mul_of_pos_left hlt2 (pow_pos (by decide) k₀)
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at hval
      exact Nat.mul_left_cancel (pow_pos (by decide) k₀) hval
    rw [hset, Finset.card_image_of_injOn hinj, Finset.card_range]
  refine hfw.symm.trans ?_
  simp_rw [hfib, ← Finset.mul_sum]

/-- **Milestone M3 Main Theorem (`syracIterDist_fine_scale_osc_decay`):**
    Fine-scale `3`-adic pushforward distributions `syracIterDist m k₁` decouple at rate
    `O_A(k₀ ^ (-A))` across all scales `1 ≤ k₀ ≤ k₁ ≤ m` in total variation (`ℓ¹`). -/
theorem syracIterDist_fine_scale_osc_decay :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k₀ k₁ m : ℕ, 1 ≤ k₀ → (hk01 : k₀ ≤ k₁) → k₁ ≤ m →
      have := neZero_three_pow k₁
      have := neZero_three_pow k₀
      ∑ w : ZMod (3 ^ k₁),
        |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
          syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
        C * (k₀ : ℝ) ^ (-(A : ℝ)) := by
  intro A
  obtain ⟨C_dec, hC_pos, hdec⟩ := tao_proposition_1_17 (40 * A + 200)
  have hdec' : ∀ N m : ℕ, 1 ≤ N → N ≤ m → ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val →
      ‖syracIterCharAt N m ξ‖ ≤ C_dec * (N : ℝ) ^ (-((40 * A + 200 : ℕ) : ℝ)) := by
    intro N m hN hm ξ hndvd
    exact hdec N m hN hm ξ hndvd
  obtain ⟨C_step, hC_step_pos, hstep⟩ :=
    geomRealTupleExpect_triangle_split_step A hC_pos hdec'
  have hIco_sum : ∀ k₀ k₁ : ℕ, 60 ≤ k₀ → k₀ ≤ k₁ →
      ∑ j ∈ Finset.Ico k₀ k₁, ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) ≤
        ((2 : ℝ) * 2 ^ A) * (k₀ : ℝ) ^ (-(A : ℝ)) := by
    intro k₀ k₁ hk60 hk01
    have hsplit_pow : ∀ j ∈ Finset.Ico k₀ k₁,
        ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) ≤
          (k₀ : ℝ) ^ (-(A : ℝ)) * (((j : ℝ)⁻¹) - ((j + 1 : ℕ) : ℝ)⁻¹) * 2 := by
      intro j hj
      have hj_lo : k₀ ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_ge1 : 1 ≤ j := by omega
      have hk0_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hpowA : ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) =
          ((j + 1 : ℕ) : ℝ) ^ (-(A : ℝ)) * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hj1_pos.le, Real.rpow_neg hj1_pos.le, Real.rpow_natCast,
          Real.rpow_natCast, pow_add, mul_inv]
      have hleA : ((j + 1 : ℕ) : ℝ) ^ (-(A : ℝ)) ≤ (k₀ : ℝ) ^ (-(A : ℝ)) := by
        rw [Real.rpow_neg hj1_pos.le, Real.rpow_neg hk0_pos.le, Real.rpow_natCast, Real.rpow_natCast]
        exact inv_anti₀ (pow_pos hk0_pos _)
          (pow_le_pow_left₀ hk0_pos.le (by exact_mod_cast (by omega : k₀ ≤ j + 1)) _)
      have hj2_le : (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (((j : ℝ)⁻¹) - ((j + 1 : ℕ) : ℝ)⁻¹) * 2 := by
        have hsub : ((j : ℝ)⁻¹) - ((j + 1 : ℕ) : ℝ)⁻¹ = ((j : ℝ) * ((j + 1 : ℕ) : ℝ))⁻¹ := by
          rw [inv_sub_inv hj_pos.ne' hj1_pos.ne', mul_comm ((j : ℝ)) _]
          push_cast; field_simp [hj_pos.ne', hj1_pos.ne']; ring
        have hj_le_succ : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
        have hmul_le : (j : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hj_le_succ hj1_pos.le
        have h1 : (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((j : ℝ) * ((j + 1 : ℕ) : ℝ))⁻¹ :=
          inv_anti₀ (mul_pos hj_pos hj1_pos) hmul_le
        rw [hsub]
        exact le_trans h1 (le_mul_of_one_le_right (by positivity) (by norm_num))
      rw [hpowA]
      exact le_trans (mul_le_mul_of_nonneg_right hleA (by positivity))
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hj2_le (by positivity))
    calc ∑ j ∈ Finset.Ico k₀ k₁, ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ))
        ≤ ∑ j ∈ Finset.Ico k₀ k₁,
            (k₀ : ℝ) ^ (-(A : ℝ)) * (((j : ℝ)⁻¹) - ((j + 1 : ℕ) : ℝ)⁻¹) * 2 :=
          Finset.sum_le_sum hsplit_pow
      _ = 2 * (k₀ : ℝ) ^ (-(A : ℝ)) *
            ∑ j ∈ Finset.Ico k₀ k₁, (((j : ℝ)⁻¹) - ((j + 1 : ℕ) : ℝ)⁻¹) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 2 * (k₀ : ℝ) ^ (-(A : ℝ)) * (((k₀ : ℝ)⁻¹) - ((k₁ : ℝ)⁻¹)) := by
          congr 1
          have hneg :
              ∑ j ∈ Finset.Ico k₀ k₁, (((j : ℝ)⁻¹) - ((j + 1 : ℕ) : ℝ)⁻¹) =
                - ∑ j ∈ Finset.Ico k₀ k₁, (((j + 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hneg, sum_Ico_telescope (fun j : ℕ => ((j : ℝ)⁻¹)) hk01]
          ring
      _ ≤ 2 * (k₀ : ℝ) ^ (-(A : ℝ)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hk0_ge1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₀)
          have hk0_inv : ((k₀ : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hk0_ge1
          have hk1_inv : 0 ≤ ((k₁ : ℝ)⁻¹) := by positivity
          linarith
      _ ≤ ((2 : ℝ) * 2 ^ A) * (k₀ : ℝ) ^ (-(A : ℝ)) := by
          have h2ge1 : (1 : ℝ) ≤ 2 ^ A := one_le_pow₀ (by norm_num)
          nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ k₀) (-(A : ℝ))]
  let C : ℝ := max (C_step * (2 * 2 ^ A)) (2 * (60 : ℝ) ^ A)
  refine ⟨C, by positivity, fun k₀ k₁ m hk0 hk01 hk1m => ?_⟩
  have := neZero_three_pow k₁
  have := neZero_three_pow k₀
  by_cases hk60 : 60 ≤ k₀
  · have htelescope : ∀ w : ZMod (3 ^ k₁),
        syracIterDist m k₁ w -
          (1 / (3 : ℝ) ^ (k₁ - k₀)) * syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w) =
        ∑ j ∈ Finset.Ico k₀ k₁,
          if hj : j + 1 ≤ k₁ then
            (1 / (3 : ℝ) ^ (k₁ - (j + 1))) *
              liftDiff j (syracIterDist (j + 1) (j + 1)) (projMod3Pow k₁ (j + 1) hj w)
          else 0 := by
      intro w
      let g : ℕ → ℝ := fun j =>
        if hj : j ≤ k₁ then
          (1 / (3 : ℝ) ^ (k₁ - j)) * syracIterDist m j (projMod3Pow k₁ j hj w)
        else 0
      have hterm : ∀ j ∈ Finset.Ico k₀ k₁,
          (if hj : j + 1 ≤ k₁ then
            (1 / (3 : ℝ) ^ (k₁ - (j + 1))) *
              liftDiff j (syracIterDist (j + 1) (j + 1)) (projMod3Pow k₁ (j + 1) hj w)
          else 0) = g (j + 1) - g j := by
        intro j hj
        have hj_mem := Finset.mem_Ico.mp hj
        have hj_lt : j < k₁ := hj_mem.2
        have hj_le : j ≤ k₁ := by omega
        have hj1_le : j + 1 ≤ k₁ := hj_lt
        have hproj :
            projMod3Pow (j + 1) j (Nat.le_succ j) (projMod3Pow k₁ (j + 1) hj1_le w) =
              projMod3Pow k₁ j hj_le w := by
          rw [← ZMod.natCast_zmod_val w]
          simp only [projMod3Pow, map_natCast]
        dsimp [g]
        simp only [hj_le, hj1_le, ↓reduceDIte]
        have hpow_sub : (1 / (3 : ℝ) ^ (k₁ - (j + 1))) * (1 / 3 : ℝ) = 1 / (3 : ℝ) ^ (k₁ - j) := by
          have hex : k₁ - j = k₁ - (j + 1) + 1 := by omega
          rw [hex, pow_succ]; ring
        have hlift_eq :
            liftDiff j (syracIterDist (j + 1) (j + 1)) (projMod3Pow k₁ (j + 1) hj1_le w) =
              syracIterDist m (j + 1) (projMod3Pow k₁ (j + 1) hj1_le w) -
                (1 / 3 : ℝ) * syracIterDist m j (projMod3Pow k₁ j hj_le w) := by
          dsimp only [liftDiff]
          rw [marginal3_syracIterDist (Nat.le_succ j), hproj,
            ← syracIterDist_eq_of_le (m := m) (k := j + 1) (by omega) _,
            syracIterDist_eq_of_le (m := j + 1) (k := j) (by omega) _,
            ← syracIterDist_eq_of_le (m := m) (k := j) (by omega) _]
        rw [hlift_eq, mul_sub, ← mul_assoc, hpow_sub]
      rw [Finset.sum_congr rfl hterm, sum_Ico_telescope g hk01]
      have hg0 : g k₀ = (1 / (3 : ℝ) ^ (k₁ - k₀)) * syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w) := by
        dsimp [g]; simp [hk01]
      have hg1 : g k₁ = syracIterDist m k₁ w := by
        dsimp [g]; simp [projMod3Pow]
      rw [hg0, hg1]
    have hsum_bd :
        ∑ w : ZMod (3 ^ k₁),
          |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
            syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
          ∑ j ∈ Finset.Ico k₀ k₁,
            ∑ u : ZMod (3 ^ (j + 1)), |liftDiff j (syracIterDist (j + 1) (j + 1)) u| := by
      have hpt : ∀ w : ZMod (3 ^ k₁),
          |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
            syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
          ∑ j ∈ Finset.Ico k₀ k₁,
            if hj : j + 1 ≤ k₁ then
              (1 / (3 : ℝ) ^ (k₁ - (j + 1))) *
                |liftDiff j (syracIterDist (j + 1) (j + 1)) (projMod3Pow k₁ (j + 1) hj w)|
            else 0 := by
        intro w
        rw [htelescope w]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
        split_ifs with hj
        · rw [abs_mul, abs_of_nonneg (by positivity)]
        · simp
      calc ∑ w : ZMod (3 ^ k₁),
            |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
              syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)|
          ≤ ∑ w : ZMod (3 ^ k₁), ∑ j ∈ Finset.Ico k₀ k₁,
              if hj : j + 1 ≤ k₁ then
                (1 / (3 : ℝ) ^ (k₁ - (j + 1))) *
                  |liftDiff j (syracIterDist (j + 1) (j + 1)) (projMod3Pow k₁ (j + 1) hj w)|
              else 0 :=
            Finset.sum_le_sum fun w _ => hpt w
        _ = ∑ j ∈ Finset.Ico k₀ k₁, ∑ w : ZMod (3 ^ k₁),
              if hj : j + 1 ≤ k₁ then
                (1 / (3 : ℝ) ^ (k₁ - (j + 1))) *
                  |liftDiff j (syracIterDist (j + 1) (j + 1)) (projMod3Pow k₁ (j + 1) hj w)|
              else 0 :=
            Finset.sum_comm
        _ = ∑ j ∈ Finset.Ico k₀ k₁,
              ∑ u : ZMod (3 ^ (j + 1)), |liftDiff j (syracIterDist (j + 1) (j + 1)) u| := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj1 : j + 1 ≤ k₁ := (Finset.mem_Ico.mp hj).2
            simp only [hj1, ↓reduceDIte]
            rw [← Finset.mul_sum, sum_projMod3Pow_eq_mul_sum hj1
              (fun u => |liftDiff j (syracIterDist (j + 1) (j + 1)) u|)]
            have h3pos : (3 : ℝ) ^ (k₁ - (j + 1)) ≠ 0 := by positivity
            push_cast
            field_simp [h3pos]
    calc ∑ w : ZMod (3 ^ k₁),
          |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
            syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)|
        ≤ ∑ j ∈ Finset.Ico k₀ k₁,
            ∑ u : ZMod (3 ^ (j + 1)), |liftDiff j (syracIterDist (j + 1) (j + 1)) u| := hsum_bd
      _ ≤ ∑ j ∈ Finset.Ico k₀ k₁, C_step * ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun j hj => hstep j (by have := (Finset.mem_Ico.mp hj).1; omega)
      _ = C_step * ∑ j ∈ Finset.Ico k₀ k₁, ((j + 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_step * (((2 : ℝ) * 2 ^ A) * (k₀ : ℝ) ^ (-(A : ℝ))) :=
          mul_le_mul_of_nonneg_left (hIco_sum k₀ k₁ hk60 hk01) hC_step_pos.le
      _ ≤ C * (k₀ : ℝ) ^ (-(A : ℝ)) := by
          have hC : C_step * (2 * 2 ^ A) ≤ C := le_max_left _ _
          have hr : 0 ≤ (k₀ : ℝ) ^ (-(A : ℝ)) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hC hr]
  · have htri :
        ∑ w : ZMod (3 ^ k₁),
          |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
            syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤ 2 := by
      have hpt : ∀ w : ZMod (3 ^ k₁),
          |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
            syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
          syracIterDist m k₁ w +
            (1 / (3 : ℝ) ^ (k₁ - k₀)) * syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w) := by
        intro w
        have h1 := abs_sub (syracIterDist m k₁ w)
          ((1 / (3 : ℝ) ^ (k₁ - k₀)) * syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w))
        rw [abs_of_nonneg (syracIterDist_nonneg m k₁ w),
          abs_of_nonneg (mul_nonneg (by positivity) (syracIterDist_nonneg m k₀ _))] at h1
        exact h1
      have hm_sum : (1 / (3 : ℝ) ^ (k₁ - k₀)) *
          ∑ w : ZMod (3 ^ k₁), syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w) = 1 := by
        rw [sum_projMod3Pow_eq_mul_sum hk01 (syracIterDist m k₀), syracIterDist_sum_eq_one m k₀, mul_one]
        have h3ne : (3 : ℝ) ^ (k₁ - k₀) ≠ 0 := by positivity
        push_cast; field_simp [h3ne]
      calc ∑ w : ZMod (3 ^ k₁),
            |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
              syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)|
          ≤ ∑ w : ZMod (3 ^ k₁),
              (syracIterDist m k₁ w +
                (1 / (3 : ℝ) ^ (k₁ - k₀)) * syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)) :=
            Finset.sum_le_sum fun w _ => hpt w
        _ = (∑ w : ZMod (3 ^ k₁), syracIterDist m k₁ w) +
              (1 / (3 : ℝ) ^ (k₁ - k₀)) *
                ∑ w : ZMod (3 ^ k₁), syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = 1 + 1 := by rw [syracIterDist_sum_eq_one, hm_sum]
        _ = 2 := by norm_num
    have hk0_60 : (k₀ : ℝ) ^ A ≤ (60 : ℝ) ^ A :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : k₀ ≤ 60)) A
    have hk0_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
    have h2_le : (2 : ℝ) ≤ (2 * (60 : ℝ) ^ A) * (k₀ : ℝ) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg hk0_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos hk0_pos A)]
      nlinarith
    have hC : 2 * (60 : ℝ) ^ A ≤ C := le_max_right _ _
    have hr : 0 ≤ (k₀ : ℝ) ^ (-(A : ℝ)) := by positivity
    calc ∑ w : ZMod (3 ^ k₁),
          |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
            syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)|
        ≤ 2 := htri
      _ ≤ (2 * (60 : ℝ) ^ A) * (k₀ : ℝ) ^ (-(A : ℝ)) := h2_le
      _ ≤ C * (k₀ : ℝ) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_right hC hr

/-- **Tao (2022), Corollary 6.3 (Fine-scale separation on `[0.9 n, n]`):**
    Total-variation separation between `syracIterDist k n` and its rescaled projection to
    `ZMod (3 ^ m)` decays faster than every polynomial power `O_A(m ^ (-A))` for `0.9 n ≤ m ≤ n ≤ k`. -/
theorem tao_corollary_6_3_separation :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m n k : ℕ, 1 ≤ m → (hmn : m ≤ n) → 9 * n ≤ 10 * m → n ≤ k →
      have := neZero_three_pow n
      have := neZero_three_pow m
      ∑ w : ZMod (3 ^ n),
        |syracIterDist k n w - (1 / (3 : ℝ) ^ (n - m)) *
          syracIterDist k m (projMod3Pow n m hmn w)| ≤
        C * (m : ℝ) ^ (-(A : ℝ)) := by
  intro A
  obtain ⟨C, hC, hosc⟩ := syracIterDist_fine_scale_osc_decay A
  exact ⟨C, hC, fun m n k hm hmn _ hnk => hosc m n k hm hmn hnk⟩

/-- **Tao (2022), Proposition 1.14 (`tv-bound` — Fine-scale mixing of `n`-Syracuse offsets):**
    Superpolynomial `ℓ¹` total-variation decay `O_A(k₀ ^ (-A))` across all scales `1 ≤ k₀ ≤ k₁ ≤ m`. -/
theorem tao_proposition_1_14 :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k₀ k₁ m : ℕ, 1 ≤ k₀ → (hk01 : k₀ ≤ k₁) → k₁ ≤ m →
      have := neZero_three_pow k₁
      have := neZero_three_pow k₀
      ∑ w : ZMod (3 ^ k₁),
        |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
          syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
        C * (k₀ : ℝ) ^ (-(A : ℝ)) :=
  syracIterDist_fine_scale_osc_decay

/-- **Foil 3 link (`3n+1` vs `5n+1` slope foil):**
    `SyracuseGeomConcentration.five_plus_one_drift_reversal_foil` separates `3^4 < 2^7` from
    `2^11 < 5^5`, whereas the `3n+1` fine-scale oscillation decay holds at every `A`. -/
theorem tao_section6_five_plus_one_foil :
    3 ^ 4 < 2 ^ 7 ∧ 2 ^ 11 < 5 ^ 5 ∧
      (∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k₀ k₁ m : ℕ, 1 ≤ k₀ → (hk01 : k₀ ≤ k₁) → k₁ ≤ m →
        have := neZero_three_pow k₁
        have := neZero_three_pow k₀
        ∑ w : ZMod (3 ^ k₁),
          |syracIterDist m k₁ w - (1 / (3 : ℝ) ^ (k₁ - k₀)) *
            syracIterDist m k₀ (projMod3Pow k₁ k₀ hk01 w)| ≤
          C * (k₀ : ℝ) ^ (-(A : ℝ))) :=
  ⟨five_plus_one_drift_reversal_foil.1, five_plus_one_drift_reversal_foil.2,
    syracIterDist_fine_scale_osc_decay⟩

private theorem tao_section6_nonvacuity_at (n : ℕ) (_hn : 1 ≤ n) :
    have := neZero_three_pow n
    ∑ w : ZMod (3 ^ n), syracIterDist n n w = 1 ∧
      0 ≤ finEntropy (syracIterDist n n) ∧
      finEntropy (syracIterDist n n) ≤ Real.log (Fintype.card (ZMod (3 ^ n))) := by
  have := neZero_three_pow n
  refine ⟨syracIterDist_sum_eq_one n n,
    finEntropy_nonneg _ (fun w => ⟨syracIterDist_nonneg n n w, syracIterDist_le_one n n w⟩),
    finEntropy_le_log_card _ (fun w => syracIterDist_nonneg n n w) (syracIterDist_sum_eq_one n n)⟩

/-- Non-vacuity witness above `2 ^ 27` for `TaoSection6Reduction`. -/
example : ∃ n : ℕ, 2 ^ 27 < n ∧
    (have := neZero_three_pow n
     ∑ w : ZMod (3 ^ n), syracIterDist n n w = 1 ∧
       0 ≤ finEntropy (syracIterDist n n) ∧
       finEntropy (syracIterDist n n) ≤ Real.log (Fintype.card (ZMod (3 ^ n)))) :=
  ⟨2 ^ 27 + 1, by omega, tao_section6_nonvacuity_at (2 ^ 27 + 1) (by omega)⟩

end

#print axioms tao_lemma_6_2_injectivity_rat
#print axioms tao_corollary_6_3_separation
#print axioms tao_proposition_1_14
#print axioms syracIterDist_fine_scale_osc_decay

end CollatzAnalytic

import CollatzAnalytic.SyracuseMeasure
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Phase 43: Multi-Level Syracuse Fourier Transfer Operator & `ℤ/9ℤ` Contraction

Extends Phase 37C (`CollatzAnalytic/SyracuseMeasure.lean`) from level `n = 1` (`ℤ/3ℤ`) to
arbitrary modulus levels `ℤ/3^Nℤ` and proves uniform spectral contraction at level `n = 2` (`ℤ/9ℤ`):

1. **Modular `2⁻¹` and Euler-Totient Periodicity (`halfMod3Pow`, `two_pow_totient3Pow`):**
   `halfMod3Pow n := (3^n + 1)/2` satisfies `2 * halfMod3Pow n = 1` in `ZMod (3^n)` and
   has multiplicative order dividing `totient3Pow n` (`= 2 * 3^(n - 1)` for `n ≥ 1`).
2. **Exact Finite Folding of Periodic `Geom(1/2)` Expectations (`geomExpect_periodic_eq_finset`):**
   Folds `∑' k, 2^(-(k+1)) * g (k+1)` for any `P`-periodic bounded observable `g` into
   `(2^P - 1)⁻¹ * ∑_{r < P} 2^(P - 1 - r) * g (r + 1)`.
3. **Transfer Operator & Frequency-Lifting Projection (`syracCharAt_succ_eq_finset`,
   `syracCharAt_succ_level_mul_three`):**
   Proves the recursive transfer formula expressing the `m + 1`-step characteristic function
   `syracCharAt N (m + 1) ξ` as a weighted average of `syracCharAt N m (ξ * 2^(-(r+1)))`, plus
   the exact scale-lifting consistency `syracCharAt (N + 1) m (3 * ξ) = syracCharAt N m ξ`.
4. **Uniform `ℤ/9ℤ` Spectral Contraction (`syracChar_two_mul3_norm_sq`,
   `syracChar_two_primitive_trace`, `syracChar_two_primitive_norm_sq_le`,
   `syracChar_two_nonzero_norm_sq_le`):**
   Certifies `|χ₁(ξ)|² = 1/3` (`ξ ∈ (ℤ/3ℤ) \ {0}`), `|χ₂(ξ)|² = 7/27` (`3 ∣ ξ, ξ ≠ 0`),
   the primitive trace identity `|χ₂(1)|² + |χ₂(2)|² + |χ₂(4)|² = 17/147`, and hence
   `|χ₂(ξ)|² ≤ 17/147` on primitive frequencies (`3 ∤ ξ`) and `|χ₂(ξ)|² ≤ 7/27` for all `ξ ≠ 0`.
-/

namespace CollatzAnalytic

open scoped BigOperators

section ModularPeriodicity

/-- Modular inverse of `2` in `ZMod (3 ^ n)`. -/
def halfMod3Pow (n : ℕ) : ZMod (3 ^ n) :=
  ((3 ^ n + 1) / 2 : ℕ)

private theorem three_pow_mod_two (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

theorem two_mul_halfMod3Pow (n : ℕ) : (2 : ZMod (3 ^ n)) * halfMod3Pow n = 1 := by
  have hodd : 3 ^ n % 2 = 1 := three_pow_mod_two n
  have hnat : 2 * ((3 ^ n + 1) / 2) = 3 ^ n + 1 := by omega
  have hcast : ((2 * ((3 ^ n + 1) / 2) : ℕ) : ZMod (3 ^ n)) = ((3 ^ n + 1 : ℕ) : ZMod (3 ^ n)) :=
    congrArg (Nat.cast : ℕ → ZMod (3 ^ n)) hnat
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_self, zero_add,
    Nat.cast_one] at hcast
  simpa [halfMod3Pow] using hcast

/-- Period `φ(3^n)` for powers of `2` modulo `3^n` (`1` at `n = 0`, `2 * 3^(n - 1)` for `n ≥ 1`). -/
def totient3Pow : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * 3 ^ n

theorem totient3Pow_pos (n : ℕ) : 1 ≤ totient3Pow n := by
  cases n with
  | zero => decide
  | succ n =>
    simp only [totient3Pow]
    have hpow : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    omega

private theorem three_pow_succ_dvd_two_pow_totient_sub_one (n : ℕ) :
    ((3 : ℤ) ^ (n + 1)) ∣ (2 : ℤ) ^ (2 * 3 ^ n) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    set X : ℤ := (2 : ℤ) ^ (2 * 3 ^ n)
    have hX : X - 1 = (3 : ℤ) ^ (n + 1) * k := hk
    have hmul_exp : (2 : ℤ) ^ (2 * 3 ^ (n + 1)) = X ^ 3 := by
      rw [pow_succ, ← mul_assoc, pow_mul]
    have hfac : (2 : ℤ) ^ (2 * 3 ^ (n + 1)) - 1 =
        (X - 1) * ((X - 1) ^ 2 + 3 * (X - 1) + 3) := by
      rw [hmul_exp]
      ring
    have h3_dvd : (3 : ℤ) ∣ X - 1 := by
      rw [hX, pow_succ']
      exact ⟨(3 : ℤ) ^ n * k, by ring⟩
    obtain ⟨q, hq⟩ := h3_dvd
    have h3_fac : (3 : ℤ) ∣ (X - 1) ^ 2 + 3 * (X - 1) + 3 := by
      refine ⟨3 * q ^ 2 + 3 * q + 1, ?_⟩
      rw [hq]
      ring
    obtain ⟨m, hm⟩ := h3_fac
    refine ⟨k * m, ?_⟩
    rw [hfac, hm, hX, show (3 : ℤ) ^ (n + 1 + 1) = (3 : ℤ) ^ (n + 1) * 3 from pow_succ _ _]
    ring

theorem two_pow_totient3Pow (n : ℕ) : (2 : ZMod (3 ^ n)) ^ totient3Pow n = 1 := by
  cases n with
  | zero =>
    change (2 : ZMod 1) ^ 1 = 1
    decide
  | succ n =>
    simp only [totient3Pow]
    have hdvd := three_pow_succ_dvd_two_pow_totient_sub_one n
    have hzero : (((2 : ℤ) ^ (2 * 3 ^ n) - 1 : ℤ) : ZMod (3 ^ (n + 1))) = 0 := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ (n + 1))).mpr (by simpa using hdvd)
    push_cast at hzero
    exact sub_eq_zero.mp hzero

theorem halfMod3Pow_pow_totient3Pow (n : ℕ) : (halfMod3Pow n) ^ totient3Pow n = 1 := by
  have hmul : ((2 : ZMod (3 ^ n)) * halfMod3Pow n) ^ totient3Pow n = 1 := by
    rw [two_mul_halfMod3Pow, one_pow]
  rw [mul_pow, two_pow_totient3Pow, one_mul] at hmul
  exact hmul

end ModularPeriodicity

section PeriodicGeomExpectation

/-- Geometric `Geom(1/2)` expectation `∑_{a ≥ 1} 2^(-a) * g(a)`. -/
noncomputable def geomExpect (g : ℕ → ℂ) : ℂ :=
  ∑' k : ℕ, ((1 / 2 : ℂ) ^ (k + 1)) * g (k + 1)

private theorem periodic_add_mul (g : ℕ → ℂ) (P : ℕ) (hper : ∀ a, g (a + P) = g a) :
    ∀ q a, g (a + P * q) = g a := by
  intro q
  induction q with
  | zero =>
    intro a
    simp
  | succ q ih =>
    intro a
    rw [Nat.mul_succ, ← add_assoc, hper, ih]

private theorem periodic_mod_eq (g : ℕ → ℂ) (P : ℕ) (hper : ∀ a, g (a + P) = g a) (k : ℕ) :
    g (k + 1) = g (k % P + 1) := by
  have hsplit : k + 1 = (k % P + 1) + P * (k / P) := by
    have hdm := Nat.div_add_mod k P
    omega
  rw [hsplit]
  exact periodic_add_mul g P hper (k / P) (k % P + 1)

private theorem norm_periodic_le_sum (g : ℕ → ℂ) (P : ℕ) (hP : 1 ≤ P)
    (hper : ∀ a, g (a + P) = g a) (k : ℕ) :
    ‖g (k + 1)‖ ≤ ∑ r ∈ Finset.range P, ‖g (r + 1)‖ := by
  rw [periodic_mod_eq g P hper k]
  exact Finset.single_le_sum (fun r _ => norm_nonneg (g (r + 1)))
    (Finset.mem_range.mpr (Nat.mod_lt k hP))

theorem summable_geomExpect_periodic (g : ℕ → ℂ) (P : ℕ) (hP : 1 ≤ P)
    (hper : ∀ a, g (a + P) = g a) :
    Summable (fun k : ℕ => ((1 / 2 : ℂ) ^ (k + 1)) * g (k + 1)) := by
  let C : ℝ := ∑ r ∈ Finset.range P, ‖g (r + 1)‖
  have hgeom : Summable (fun k : ℕ => (C / 2) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C / 2)
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  refine Filter.Eventually.of_forall fun k => ?_
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [norm_mul, norm_pow, hnorm_half, pow_succ']
  have hg : ‖g (k + 1)‖ ≤ C := norm_periodic_le_sum g P hP hper k
  have hmul : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * ‖g (k + 1)‖ ≤
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * C :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  linarith

theorem geomExpect_periodic_eq_finset (g : ℕ → ℂ) (P : ℕ) (hP : 1 ≤ P)
    (hper : ∀ a, g (a + P) = g a) :
    geomExpect g =
      (1 / ((2 : ℂ) ^ P - 1)) *
        ∑ r ∈ Finset.range P, (2 : ℂ) ^ (P - 1 - r) * g (r + 1) := by
  let f : ℕ → ℂ := fun k => ((1 / 2 : ℂ) ^ (k + 1)) * g (k + 1)
  have hf : Summable f := summable_geomExpect_periodic g P hP hper
  have hsplit : ∑ r ∈ Finset.range P, f r + ∑' k : ℕ, f (k + P) = ∑' k : ℕ, f k :=
    hf.sum_add_tsum_nat_add P
  have htail : (fun k : ℕ => f (k + P)) = fun k => (1 / 2 : ℂ) ^ P * f k := by
    funext k
    dsimp [f]
    have hshift : g (k + P + 1) = g (k + 1) := by
      have : k + P + 1 = (k + 1) + P := by omega
      rw [this, hper]
    rw [hshift, show k + P + 1 = P + (k + 1) by omega, pow_add]
    ring
  rw [htail, tsum_mul_left] at hsplit
  have h2P_ne : (2 : ℂ) ^ P ≠ 0 := pow_ne_zero P (by norm_num)
  have h2P_sub_ne : (2 : ℂ) ^ P - 1 ≠ 0 := by
    intro h0
    have h1 : (2 : ℂ) ^ P = 1 := sub_eq_zero.mp h0
    have hnorm := congrArg norm h1
    simp only [norm_pow, Complex.norm_ofNat, norm_one] at hnorm
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ P := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ P := pow_le_pow_right₀ (by norm_num) hP
    linarith
  have hgeom_eq : ((2 : ℂ) ^ P - 1) * geomExpect g =
      (2 : ℂ) ^ P * ∑ r ∈ Finset.range P, f r := by
    have h1 : (1 - (1 / 2 : ℂ) ^ P) * geomExpect g = ∑ r ∈ Finset.range P, f r := by
      change (1 - (1 / 2 : ℂ) ^ P) * ∑' k, f k = ∑ r ∈ Finset.range P, f r
      linear_combination -hsplit
    calc
      ((2 : ℂ) ^ P - 1) * geomExpect g = (2 : ℂ) ^ P * ((1 - (1 / 2 : ℂ) ^ P) * geomExpect g) := by
        rw [one_div, inv_pow]
        field_simp [h2P_ne]
      _ = (2 : ℂ) ^ P * ∑ r ∈ Finset.range P, f r := by rw [h1]
  have hsum_eq : (2 : ℂ) ^ P * ∑ r ∈ Finset.range P, f r =
      ∑ r ∈ Finset.range P, (2 : ℂ) ^ (P - 1 - r) * g (r + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < P := Finset.mem_range.mp hr
    have hrP : P = (P - 1 - r) + (r + 1) := by omega
    dsimp [f]
    calc
      (2 : ℂ) ^ P * ((1 / 2 : ℂ) ^ (r + 1) * g (r + 1))
          = ((2 : ℂ) ^ (P - 1 - r) * (2 : ℂ) ^ (r + 1)) * ((1 / 2 : ℂ) ^ (r + 1) * g (r + 1)) := by
            conv_lhs => rw [hrP, pow_add]
      _ = (2 : ℂ) ^ (P - 1 - r) * (((2 : ℂ) * (1 / 2 : ℂ)) ^ (r + 1) * g (r + 1)) := by
            rw [mul_pow]; ring
      _ = (2 : ℂ) ^ (P - 1 - r) * g (r + 1) := by
            norm_num
  rw [hsum_eq] at hgeom_eq
  calc
    geomExpect g = (1 / ((2 : ℂ) ^ P - 1)) * (((2 : ℂ) ^ P - 1) * geomExpect g) := by
      field_simp [h2P_sub_ne]
    _ = (1 / ((2 : ℂ) ^ P - 1)) * ∑ r ∈ Finset.range P, (2 : ℂ) ^ (P - 1 - r) * g (r + 1) := by
      rw [hgeom_eq]

end PeriodicGeomExpectation

section AdditiveCharactersAndRecurrence

/-- Standard additive character `x ↦ exp(2π i x / M)` on `ZMod M`. -/
noncomputable def stdChar (M : ℕ) (x : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ))

@[simp] theorem stdChar_zero (M : ℕ) : stdChar M 0 = 1 := by
  simp [stdChar]

theorem norm_stdChar (M : ℕ) (x : ZMod M) : ‖stdChar M x‖ = 1 := by
  have hrew : (2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ)) =
      ((2 * Real.pi * (x.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold stdChar
  rw [hrew]
  exact Complex.norm_exp_ofReal_mul_I _

theorem stdChar_natCast_eq_pow (M : ℕ) [NeZero M] (k : ℕ) :
    stdChar M (k : ZMod M) = (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) ^ k := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hval : ((k : ZMod M).val : ℂ) = (k % M : ℕ) := by simp
  have hdm : (k : ℂ) = (M : ℂ) * ((k / M : ℕ) : ℂ) + ((k % M : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod k M).symm
  have hq : Complex.exp (2 * Real.pi * Complex.I * (k / M : ℕ)) = 1 := by
    rw [mul_comm _ ((k / M : ℕ) : ℂ), Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have heq : (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) ^ k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [heq, stdChar, hval]
  calc
    Complex.exp (2 * Real.pi * Complex.I * ((k % M : ℕ) : ℂ) / (M : ℂ))
        = 1 * Complex.exp (2 * Real.pi * Complex.I * ((k % M : ℕ) : ℂ) / (M : ℂ)) := (one_mul _).symm
    _ = Complex.exp (2 * Real.pi * Complex.I * ((k / M : ℕ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k % M : ℕ) : ℂ) / (M : ℂ)) := by rw [hq]
    _ = Complex.exp (2 * Real.pi * Complex.I * ((k / M : ℕ) : ℂ) +
          2 * Real.pi * Complex.I * ((k % M : ℕ) : ℂ) / (M : ℂ)) := (Complex.exp_add _ _).symm
    _ = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) := by
          congr 1
          rw [hdm]
          field_simp [hM0]

theorem stdChar_add (M : ℕ) [NeZero M] (x y : ZMod M) :
    stdChar M (x + y) = stdChar M x * stdChar M y := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_add]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
  rw [stdChar_natCast_eq_pow, stdChar_natCast_eq_pow, stdChar_natCast_eq_pow, pow_add]

/-- Iterated `Geom(1/2)^m` expectation over `m`-tuples `List ℕ`. -/
noncomputable def geomTupleExpect : ℕ → (List ℕ → ℂ) → ℂ
  | 0, G => G []
  | m + 1, G => geomExpect (fun a => geomTupleExpect m (fun l => G (a :: l)))

theorem geomTupleExpect_congr_len (m : ℕ) (G₁ G₂ : List ℕ → ℂ)
    (h : ∀ l, l.length = m → G₁ l = G₂ l) :
    geomTupleExpect m G₁ = geomTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero =>
    exact h [] rfl
  | succ m ih =>
    simp only [geomTupleExpect]
    congr 1
    funext a
    exact ih (fun l => G₁ (a :: l)) (fun l => G₂ (a :: l)) (fun l hl => h (a :: l) (by simp [hl]))

theorem geomTupleExpect_mul_left (m : ℕ) (c : ℂ) (G : List ℕ → ℂ) :
    geomTupleExpect m (fun l => c * G l) = c * geomTupleExpect m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih =>
    simp only [geomTupleExpect, geomExpect]
    simp_rw [ih]
    have hmul_sum : (fun k : ℕ => ((1 / 2 : ℂ) ^ (k + 1)) * (c * geomTupleExpect m (fun l => G ((k + 1) :: l)))) =
        fun k => c * (((1 / 2 : ℂ) ^ (k + 1)) * geomTupleExpect m (fun l => G ((k + 1) :: l))) := by
      funext k
      ring
    rw [hmul_sum, tsum_mul_left]

/-- Exact finite-tuple characteristic function of `m`-step Syracuse offsets in `ZMod (3 ^ N)`. -/
noncomputable def syracCharAt (N m : ℕ) (ξ : ZMod (3 ^ N)) : ℂ :=
  geomTupleExpect m (fun l => stdChar (3 ^ N) (ξ * syracOffset (halfMod3Pow N) l))

/-- Level-`n` diagonal Syracuse characteristic function `χ_n(ξ)` on `ZMod (3 ^ n)`. -/
noncomputable def syracChar (n : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  syracCharAt n n ξ

@[simp] theorem syracCharAt_zero (N : ℕ) (ξ : ZMod (3 ^ N)) : syracCharAt N 0 ξ = 1 := by
  simp [syracCharAt, geomTupleExpect, syracOffset]

private theorem syracCharAt_step_expect (N m : ℕ) (ξ : ZMod (3 ^ N)) :
    syracCharAt N (m + 1) ξ =
      geomExpect (fun a =>
        stdChar (3 ^ N) (ξ * (3 : ZMod (3 ^ N)) ^ m * (halfMod3Pow N) ^ a) *
          syracCharAt N m (ξ * (halfMod3Pow N) ^ a)) := by
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  simp only [syracCharAt, geomTupleExpect]
  congr 1
  funext a
  have hcongr :
      geomTupleExpect m (fun l => stdChar (3 ^ N) (ξ * syracOffset (halfMod3Pow N) (a :: l))) =
      geomTupleExpect m (fun l =>
        stdChar (3 ^ N) (ξ * (3 : ZMod (3 ^ N)) ^ m * (halfMod3Pow N) ^ a) *
          stdChar (3 ^ N) (ξ * (halfMod3Pow N) ^ a * syracOffset (halfMod3Pow N) l)) := by
    refine geomTupleExpect_congr_len m _ _ fun l hl => ?_
    rw [syracOffset_cons, hl, ← stdChar_add]
    congr 1
    ring
  rw [hcongr, geomTupleExpect_mul_left]

/-- **Tao's Transfer Operator Recurrence:** expresses the `(m + 1)`-step characteristic function
    on `ZMod (3 ^ N)` as a finite `φ(3^N)`-fold weighted average of `m`-step characteristic
    functions at dilated frequencies `ξ · 2^(-(r + 1))`. -/
theorem syracCharAt_succ_eq_finset (N m : ℕ) (ξ : ZMod (3 ^ N)) :
    syracCharAt N (m + 1) ξ =
      (1 / ((2 : ℂ) ^ totient3Pow N - 1)) *
        ∑ r ∈ Finset.range (totient3Pow N),
          (2 : ℂ) ^ (totient3Pow N - 1 - r) *
            (stdChar (3 ^ N) (ξ * (3 : ZMod (3 ^ N)) ^ m * (halfMod3Pow N) ^ (r + 1)) *
              syracCharAt N m (ξ * (halfMod3Pow N) ^ (r + 1))) := by
  rw [syracCharAt_step_expect]
  refine geomExpect_periodic_eq_finset _ (totient3Pow N) (totient3Pow_pos N) fun a => ?_
  have hpow : (halfMod3Pow N) ^ (a + totient3Pow N) = (halfMod3Pow N) ^ a := by
    rw [pow_add, halfMod3Pow_pow_totient3Pow N, mul_one]
  rw [hpow]

/-- **Scale Projection Consistency:** evaluating `syracCharAt (N + 1) m` at `3 * ξ` recovers
    `syracCharAt N m ξ` exactly. -/
theorem syracCharAt_succ_level_mul_three (N m : ℕ) (ξ : ZMod (3 ^ N)) :
    syracCharAt (N + 1) m ((3 * ξ.val : ℕ) : ZMod (3 ^ (N + 1))) = syracCharAt N m ξ := by
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  have : NeZero (3 ^ (N + 1)) := ⟨pow_ne_zero (N + 1) (by decide)⟩
  let φ : ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N) :=
    ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ N)) (ZMod (3 ^ N))
  have hφ_half : φ (halfMod3Pow (N + 1)) = halfMod3Pow N := by
    have hmul : φ (2 * halfMod3Pow (N + 1)) = φ 1 := congrArg φ (two_mul_halfMod3Pow (N + 1))
    rw [map_mul, map_ofNat, map_one] at hmul
    calc
      φ (halfMod3Pow (N + 1)) = 1 * φ (halfMod3Pow (N + 1)) := (one_mul _).symm
      _ = (halfMod3Pow N * 2) * φ (halfMod3Pow (N + 1)) := by
            rw [mul_comm (halfMod3Pow N) 2, two_mul_halfMod3Pow]
      _ = halfMod3Pow N * (2 * φ (halfMod3Pow (N + 1))) := mul_assoc _ _ _
      _ = halfMod3Pow N := by rw [hmul, mul_one]
  have hchar_mul_three : ∀ y : ZMod (3 ^ (N + 1)),
      stdChar (3 ^ (N + 1)) (((3 * ξ.val : ℕ) : ZMod (3 ^ (N + 1))) * y) =
        stdChar (3 ^ N) (ξ * φ y) := by
    intro y
    have hpow3 : (Complex.exp (2 * Real.pi * Complex.I / ((3 ^ (N + 1) : ℕ) : ℂ))) ^ 3 =
        Complex.exp (2 * Real.pi * Complex.I / ((3 ^ N : ℕ) : ℂ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      have h3N : (3 ^ N : ℂ) ≠ 0 := pow_ne_zero N (by norm_num)
      push_cast
      rw [pow_succ']
      field_simp [h3N]
    have hcast_lhs : (((3 * ξ.val : ℕ) : ZMod (3 ^ (N + 1))) * y) =
        ((3 * (ξ.val * y.val) : ℕ) : ZMod (3 ^ (N + 1))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      push_cast
      ring
    have hcast_rhs : ξ * φ y = ((ξ.val * y.val : ℕ) : ZMod (3 ^ N)) := by
      have hφy : φ y = (y.val : ZMod (3 ^ N)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val y]
        exact map_natCast φ y.val
      conv_lhs => rw [← ZMod.natCast_zmod_val ξ, hφy]
      push_cast
      rfl
    rw [hcast_lhs, stdChar_natCast_eq_pow, pow_mul, hpow3, hcast_rhs, stdChar_natCast_eq_pow]
  refine geomTupleExpect_congr_len m _ _ fun l _ => ?_
  rw [hchar_mul_three, map_syracOffset, hφ_half]

end AdditiveCharactersAndRecurrence

section LevelOneAndTwoContraction

private noncomputable def zeta3 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

private noncomputable def zeta9 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 9)

private theorem zeta3_pow_three : zeta3 ^ 3 = 1 := by
  unfold zeta3
  rw [← Complex.exp_nat_mul]
  have : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    norm_num
    ring
  rw [this, Complex.exp_two_pi_mul_I]

private theorem zeta3_ne_one : zeta3 ≠ 1 := by
  intro h1
  have him := congrArg Complex.im h1
  have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [zeta3, harg, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private theorem zeta3_cyclotomic : zeta3 ^ 2 + zeta3 + 1 = 0 := by
  have hmul : (zeta3 - 1) * (zeta3 ^ 2 + zeta3 + 1) = 0 := by
    calc
      (zeta3 - 1) * (zeta3 ^ 2 + zeta3 + 1) = zeta3 ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr zeta3_pow_three
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr zeta3_ne_one)

private theorem conj_zeta3 : starRingEnd ℂ zeta3 = zeta3 ^ 2 := by
  unfold zeta3
  rw [← Complex.exp_conj]
  have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I / 3) =
      ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) - 2 * Real.pi * Complex.I := by
    simp [map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj, sub_eq_add_neg, Complex.exp_add]
  have hneg : Complex.exp (-(2 * Real.pi * Complex.I)) = 1 := by
    rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [hneg, mul_one, Complex.exp_nat_mul]

private theorem zeta9_pow_nine : zeta9 ^ 9 = 1 := by
  unfold zeta9
  rw [← Complex.exp_nat_mul]
  have : ((9 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 9) = 2 * Real.pi * Complex.I := by
    norm_num
    ring
  rw [this, Complex.exp_two_pi_mul_I]

private theorem zeta9_cube_ne_one : zeta9 ^ 3 ≠ 1 := by
  intro h1
  have hcube : zeta9 ^ 3 = zeta3 := by
    unfold zeta9 zeta3
    rw [← Complex.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [hcube] at h1
  exact zeta3_ne_one h1

private theorem zeta9_cyclotomic : zeta9 ^ 6 + zeta9 ^ 3 + 1 = 0 := by
  have hmul : (zeta9 ^ 3 - 1) * (zeta9 ^ 6 + zeta9 ^ 3 + 1) = 0 := by
    calc
      (zeta9 ^ 3 - 1) * (zeta9 ^ 6 + zeta9 ^ 3 + 1) = zeta9 ^ 9 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr zeta9_pow_nine
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr zeta9_cube_ne_one)

private theorem conj_zeta9 : starRingEnd ℂ zeta9 = zeta9 ^ 8 := by
  unfold zeta9
  rw [← Complex.exp_conj]
  have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I / 9) =
      ((8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 9) - 2 * Real.pi * Complex.I := by
    simp [map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj, sub_eq_add_neg, Complex.exp_add]
  have hneg : Complex.exp (-(2 * Real.pi * Complex.I)) = 1 := by
    rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [hneg, mul_one, Complex.exp_nat_mul]

private theorem stdChar_zmod_mul_natCast (M : ℕ) [NeZero M] (ξ : ZMod M) (c : ℕ) :
    stdChar M (ξ * (c : ZMod M)) =
      ((Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) ^ ξ.val) ^ c := by
  have heq : ξ * (c : ZMod M) = ((ξ.val * c : ℕ) : ZMod M) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
    push_cast
    rfl
  rw [heq, stdChar_natCast_eq_pow, pow_mul]

private theorem pow_pow_mod {M : ℕ} {u : ℂ} (hM : u ^ M = 1) (a b : ℕ) :
    (u ^ a) ^ b = u ^ ((a * b) % M) := by
  conv_lhs => rw [← pow_mul, ← Nat.div_add_mod (a * b) M, pow_add, pow_mul, hM, one_pow, one_mul]

/-- Exact level-1 characteristic value `χ₁(ξ) = (1/3) ζ₃^ξ + (2/3) ζ₃^(2ξ)` on `ZMod 3`. -/
theorem syracChar_one_eq (ξ : ZMod 3) :
    syracChar 1 ξ = (1 / 3 : ℂ) * (zeta3 ^ ξ.val) + (2 / 3 : ℂ) * (zeta3 ^ ξ.val) ^ 2 := by
  have hh1 : halfMod3Pow 1 = 2 := by decide
  have ht1 : totient3Pow 1 = 2 := rfl
  unfold syracChar
  rw [syracCharAt_succ_eq_finset 1 0 ξ, ht1, hh1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, syracCharAt_zero, mul_one,
    pow_zero]
  have h2_1 : ((2 : ZMod 3) ^ 1 : ZMod 3) = ((2 : ℕ) : ZMod 3) := by decide
  have h2_2 : ((2 : ZMod 3) ^ 2 : ZMod 3) = ((1 : ℕ) : ZMod 3) := by decide
  rw [h2_1, h2_2, stdChar_zmod_mul_natCast, stdChar_zmod_mul_natCast]
  unfold zeta3
  norm_num
  ring

/-- **Level-1 Uniform Contraction:** at every nonzero frequency `ξ ∈ (ℤ/3ℤ) \ {0}`,
    `|χ₁(ξ)|² = 1/3`. -/
theorem syracChar_one_nonzero_norm_sq {ξ : ZMod 3} (hξ : ξ ≠ 0) :
    ‖syracChar 1 ξ‖ ^ 2 = 1 / 3 := by
  rw [syracChar_one_eq]
  have hsq : ‖(1 / 3 : ℂ) * zeta3 ^ ξ.val + (2 / 3 : ℂ) * (zeta3 ^ ξ.val) ^ 2‖ ^ 2 =
      (((1 / 3 : ℂ) * zeta3 ^ ξ.val + (2 / 3 : ℂ) * (zeta3 ^ ξ.val) ^ 2) *
        starRingEnd ℂ ((1 / 3 : ℂ) * zeta3 ^ ξ.val + (2 / 3 : ℂ) * (zeta3 ^ ξ.val) ^ 2)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsq]
  have hre : ∀ z : ℂ, z ^ 2 + z + 1 = 0 →
      starRingEnd ℂ z = z ^ 2 →
      (((1 / 3 : ℂ) * z + (2 / 3 : ℂ) * z ^ 2) *
        starRingEnd ℂ ((1 / 3 : ℂ) * z + (2 / 3 : ℂ) * z ^ 2)).re = 1 / 3 := by
    intro z hcyc hcz
    have hprod : ((1 / 3 : ℂ) * z + (2 / 3 : ℂ) * z ^ 2) *
        starRingEnd ℂ ((1 / 3 : ℂ) * z + (2 / 3 : ℂ) * z ^ 2) = 1 / 3 := by
      simp only [map_add, map_mul, map_div₀, map_ofNat, map_one, map_pow, hcz]
      linear_combination ((1 / 9 : ℂ) * (4 * z ^ 4 - 2 * z ^ 3 + 3 * z - 3)) * hcyc
    rw [hprod]
    norm_num
  have hval_cases : ξ.val = 0 ∨ ξ.val = 1 ∨ ξ.val = 2 := by
    have hlt := ZMod.val_lt ξ
    omega
  rcases hval_cases with h0 | h1 | h2
  · exfalso
    apply hξ
    rw [← ZMod.natCast_zmod_val ξ, h0, Nat.cast_zero]
  · rw [h1, pow_one]
    exact hre zeta3 zeta3_cyclotomic conj_zeta3
  · have hcyc2 : (zeta3 ^ 2) ^ 2 + zeta3 ^ 2 + 1 = 0 := by
      linear_combination (zeta3 ^ 2 - zeta3 + 1) * zeta3_cyclotomic
    have hcz2 : starRingEnd ℂ (zeta3 ^ 2) = (zeta3 ^ 2) ^ 2 := by
      rw [map_pow, conj_zeta3]
    rw [h2]
    exact hre (zeta3 ^ 2) hcyc2 hcz2

/-- Cyclotomic law `P₂(ζ)` generating `χ₂(ξ) = P₂(ζ₉^ξ)` on `ZMod 9`. -/
def syracPoly2 {K : Type*} [Field K] (u : K) : K :=
  (188 * u + 208 * u ^ 2 + 395 * u ^ 4 + 262 * u ^ 5 + 152 * u ^ 7 + 118 * u ^ 8) / 1323

private noncomputable def syracPoly21 (u : ℂ) : ℂ :=
  (u + 2 * u ^ 2 + 4 * u ^ 4 + 32 * u ^ 5 + 16 * u ^ 7 + 8 * u ^ 8) / 63

private theorem syracCharAt_two_one_eq (ξ : ZMod 9) :
    syracCharAt 2 1 ξ = syracPoly21 (zeta9 ^ ξ.val) := by
  have hh2 : halfMod3Pow 2 = 5 := by decide
  have ht2 : totient3Pow 2 = 6 := rfl
  rw [syracCharAt_succ_eq_finset 2 0 ξ, ht2, hh2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, syracCharAt_zero, mul_one,
    pow_zero]
  have h5_1 : ((5 : ZMod 9) ^ 1 : ZMod 9) = ((5 : ℕ) : ZMod 9) := by decide
  have h5_2 : ((5 : ZMod 9) ^ 2 : ZMod 9) = ((7 : ℕ) : ZMod 9) := by decide
  have h5_3 : ((5 : ZMod 9) ^ 3 : ZMod 9) = ((8 : ℕ) : ZMod 9) := by decide
  have h5_4 : ((5 : ZMod 9) ^ 4 : ZMod 9) = ((4 : ℕ) : ZMod 9) := by decide
  have h5_5 : ((5 : ZMod 9) ^ 5 : ZMod 9) = ((2 : ℕ) : ZMod 9) := by decide
  have h5_6 : ((5 : ZMod 9) ^ 6 : ZMod 9) = ((1 : ℕ) : ZMod 9) := by decide
  rw [h5_1, h5_2, h5_3, h5_4, h5_5, h5_6]
  simp only [stdChar_zmod_mul_natCast]
  change (1 / ((2 : ℂ) ^ 6 - 1)) * _ = syracPoly21 (zeta9 ^ ξ.val)
  unfold zeta9 syracPoly21
  norm_num
  ring

private theorem pow_mul_mod9_eval (z : ℂ) (hz : z ^ 9 = 1) (c d : ℕ) :
    (z ^ c) ^ d = z ^ ((c * d) % 9) :=
  pow_pow_mod hz c d

/-- Exact cyclotomic formula `χ₂(ξ) = syracPoly2 (ζ₉^ξ)` for every frequency `ξ : ZMod 9`. -/
theorem syracChar_two_eq_poly (ξ : ZMod 9) :
    syracChar 2 ξ = syracPoly2 (zeta9 ^ ξ.val) := by
  have hh2 : halfMod3Pow 2 = 5 := by decide
  have ht2 : totient3Pow 2 = 6 := rfl
  unfold syracChar
  rw [syracCharAt_succ_eq_finset 2 1 ξ, ht2, hh2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h3_5_1 : (3 : ZMod 9) * 5 = ((6 : ℕ) : ZMod 9) := by decide
  have h3_5_2 : (3 : ZMod 9) * 25 = ((3 : ℕ) : ZMod 9) := by decide
  have h3_5_3 : (3 : ZMod 9) * 125 = ((6 : ℕ) : ZMod 9) := by decide
  have h3_5_4 : (3 : ZMod 9) * 625 = ((3 : ℕ) : ZMod 9) := by decide
  have h3_5_5 : (3 : ZMod 9) * 3125 = ((6 : ℕ) : ZMod 9) := by decide
  have h3_5_6 : (3 : ZMod 9) * 15625 = ((3 : ℕ) : ZMod 9) := by decide
  have h5_1 : (5 : ZMod 9) = ((5 : ℕ) : ZMod 9) := rfl
  have h5_2 : (25 : ZMod 9) = ((7 : ℕ) : ZMod 9) := by decide
  have h5_3 : (125 : ZMod 9) = ((8 : ℕ) : ZMod 9) := by decide
  have h5_4 : (625 : ZMod 9) = ((4 : ℕ) : ZMod 9) := by decide
  have h5_5 : (3125 : ZMod 9) = ((2 : ℕ) : ZMod 9) := by decide
  have h5_6 : (15625 : ZMod 9) = ((1 : ℕ) : ZMod 9) := by decide
  have hdil (c : ℕ) :
      syracCharAt 2 1 (ξ * ((c : ℕ) : ZMod 9)) = syracPoly21 ((zeta9 ^ ξ.val) ^ c) := by
    rw [syracCharAt_two_one_eq]
    congr 1
    have h1 := stdChar_natCast_eq_pow 9 (ξ * ((c : ℕ) : ZMod 9)).val
    have h2 := stdChar_zmod_mul_natCast 9 ξ c
    rw [ZMod.natCast_zmod_val] at h1
    change zeta9 ^ (ξ * ((c : ℕ) : ZMod 9)).val = (zeta9 ^ ξ.val) ^ c
    unfold zeta9
    exact h1.symm.trans h2
  norm_num only [pow_one]
  rw [mul_assoc ξ 3 5, mul_assoc ξ 3 25, mul_assoc ξ 3 125,
      mul_assoc ξ 3 625, mul_assoc ξ 3 3125, mul_assoc ξ 3 15625]
  rw [h3_5_1, h3_5_2, h3_5_3, h3_5_4, h3_5_5, h3_5_6,
      h5_1, h5_2, h5_3, h5_4, h5_5, h5_6]
  rw [hdil 5, hdil 7, hdil 8, hdil 4, hdil 2, hdil 1]
  simp only [stdChar_zmod_mul_natCast]
  rw [show Complex.exp (2 * Real.pi * Complex.I / ((3 ^ 2 : ℕ) : ℂ)) = zeta9 by
    unfold zeta9; norm_num]
  set u : ℂ := zeta9 ^ ξ.val
  have hu9 : u ^ 9 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, zeta9_pow_nine, one_pow]
  unfold syracPoly21 syracPoly2
  simp only [pow_mul_mod9_eval u hu9]
  norm_num only
  linear_combination ((188 / 1323 : ℂ) * u + (208 / 1323) * u ^ 2 +
    (352 / 1323) * u ^ 4 + (176 / 1323) * u ^ 5) * (sub_eq_zero.mpr hu9)

private theorem pow_mul_mod9_field {K : Type*} [Field K] {u : K} (h9 : u ^ 9 = 1) (c d : ℕ) :
    (u ^ c) ^ d = u ^ ((c * d) % 9) := by
  conv_lhs => rw [← pow_mul, ← Nat.div_add_mod (c * d) 9, pow_add, pow_mul, h9, one_pow, one_mul]

private theorem syracPoly2_mul3_prod {K : Type*} [Field K] [CharZero K] (ζ : K)
    (hζ : ζ ^ 6 + ζ ^ 3 + 1 = 0) :
    syracPoly2 (ζ ^ 3) * syracPoly2 (ζ ^ 6) = 7 / 27 := by
  have h9 : ζ ^ 9 = 1 := by linear_combination (ζ ^ 3 - 1) * hζ
  have h3 : syracPoly2 (ζ ^ 3) = (5 * ζ ^ 3 + 4 * ζ ^ 6) / 9 := by
    unfold syracPoly2
    simp only [pow_mul_mod9_field h9]
    norm_num
    ring
  have h6 : syracPoly2 (ζ ^ 6) = (5 * ζ ^ 6 + 4 * ζ ^ 3) / 9 := by
    unfold syracPoly2
    simp only [pow_mul_mod9_field h9]
    norm_num
    ring
  rw [h3, h6]
  have h12 : ζ ^ 12 = ζ ^ 3 := by linear_combination ζ ^ 3 * (sub_eq_zero.mpr h9)
  calc
    (5 * ζ ^ 3 + 4 * ζ ^ 6) / 9 * ((5 * ζ ^ 6 + 4 * ζ ^ 3) / 9)
        = (20 * ζ ^ 6 + 41 * ζ ^ 9 + 20 * ζ ^ 12) / 81 := by ring
    _ = (20 * ζ ^ 6 + 41 + 20 * ζ ^ 3) / 81 := by rw [h9, h12]; ring
    _ = 7 / 27 := by linear_combination (20 / 81 : K) * hζ

private theorem syracPoly2_primitive_trace {K : Type*} [Field K] [CharZero K] (ζ : K)
    (hζ : ζ ^ 6 + ζ ^ 3 + 1 = 0) :
    syracPoly2 ζ * syracPoly2 (ζ ^ 8) + syracPoly2 (ζ ^ 2) * syracPoly2 (ζ ^ 7) +
      syracPoly2 (ζ ^ 4) * syracPoly2 (ζ ^ 5) = 17 / 147 := by
  have h9 : ζ ^ 9 = 1 := by linear_combination (ζ ^ 3 - 1) * hζ
  have hp9 : ζ ^ 9 = 1 := h9
  have hp10 : ζ ^ 10 = ζ := by linear_combination ζ * (sub_eq_zero.mpr h9)
  have hp11 : ζ ^ 11 = ζ ^ 2 := by linear_combination ζ ^ 2 * (sub_eq_zero.mpr h9)
  have hp12 : ζ ^ 12 = ζ ^ 3 := by linear_combination ζ ^ 3 * (sub_eq_zero.mpr h9)
  have hp13 : ζ ^ 13 = ζ ^ 4 := by linear_combination ζ ^ 4 * (sub_eq_zero.mpr h9)
  have hp14 : ζ ^ 14 = ζ ^ 5 := by linear_combination ζ ^ 5 * (sub_eq_zero.mpr h9)
  have hp15 : ζ ^ 15 = ζ ^ 6 := by linear_combination ζ ^ 6 * (sub_eq_zero.mpr h9)
  have hp16 : ζ ^ 16 = ζ ^ 7 := by linear_combination ζ ^ 7 * (sub_eq_zero.mpr h9)
  unfold syracPoly2
  simp only [pow_mul_mod9_field h9]
  norm_num
  ring_nf
  rw [hp16, hp15, hp14, hp13, hp12, hp11, hp10, hp9]
  linear_combination ((1856 / 3969 : K) + (20 / 81) * ζ + (20 / 81) * ζ ^ 2) * hζ

private theorem starRingEnd_syracPoly2_zeta9 (k : ℕ) :
    starRingEnd ℂ (syracPoly2 (zeta9 ^ k)) = syracPoly2 (zeta9 ^ (9 - k % 9)) := by
  have hcz : starRingEnd ℂ (zeta9 ^ k) = zeta9 ^ (9 - k % 9) := by
    rw [map_pow, conj_zeta9, pow_mul_mod9_eval zeta9 zeta9_pow_nine]
    have hmod_cases : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨
        k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by
      have := Nat.mod_lt k (by decide : 0 < 9)
      omega
    rcases hmod_cases with h | h | h | h | h | h | h | h | h
    · rw [Nat.mul_mod, h]; norm_num; exact zeta9_pow_nine.symm
    · rw [Nat.mul_mod, h]
    · rw [Nat.mul_mod, h]
    · rw [Nat.mul_mod, h]
    · rw [Nat.mul_mod, h]
    · rw [Nat.mul_mod, h]
    · rw [Nat.mul_mod, h]
    · rw [Nat.mul_mod, h]
    · rw [Nat.mul_mod, h]
  unfold syracPoly2
  simp only [map_div₀, map_add, map_mul, map_ofNat, map_pow, hcz]

private theorem norm_sq_syracChar_two (ξ : ZMod 9) :
    ((‖syracChar 2 ξ‖ ^ 2 : ℝ) : ℂ) =
      syracPoly2 (zeta9 ^ ξ.val) * syracPoly2 (zeta9 ^ (9 - ξ.val)) := by
  rw [syracChar_two_eq_poly, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    starRingEnd_syracPoly2_zeta9, Nat.mod_eq_of_lt (ZMod.val_lt ξ)]

/-- **Level-2 Divisible-by-3 Norm Identity:** for `ξ ∈ {3, 6} ⊂ ZMod 9`,
    `|χ₂(ξ)|² = 7 / 27`. -/
theorem syracChar_two_mul3_norm_sq {ξ : ZMod 9} (h3 : 3 ∣ ξ.val) (hξ : ξ ≠ 0) :
    ‖syracChar 2 ξ‖ ^ 2 = 7 / 27 := by
  have hcases : ξ.val = 3 ∨ ξ.val = 6 := by
    have hlt := ZMod.val_lt ξ
    have hne0 : ξ.val ≠ 0 := by
      intro h0
      apply hξ
      rw [← ZMod.natCast_zmod_val ξ, h0, Nat.cast_zero]
    omega
  have hC : ((‖syracChar 2 ξ‖ ^ 2 : ℝ) : ℂ) = ((7 / 27 : ℝ) : ℂ) := by
    rw [norm_sq_syracChar_two]
    rcases hcases with h | h
    · rw [h]
      norm_num
      exact syracPoly2_mul3_prod zeta9 zeta9_cyclotomic
    · rw [h]
      norm_num
      rw [mul_comm]
      exact syracPoly2_mul3_prod zeta9 zeta9_cyclotomic
  exact Complex.ofReal_injective hC

/-- **Level-2 Primitive Trace Identity:** summing `|χ₂(ξ)|²` over the half-orbit `{1, 2, 4}`
    of `(ℤ/9ℤ)ˣ` gives `17 / 147`. -/
theorem syracChar_two_primitive_trace :
    ‖syracChar 2 1‖ ^ 2 + ‖syracChar 2 2‖ ^ 2 + ‖syracChar 2 4‖ ^ 2 = 17 / 147 := by
  have hC : ((‖syracChar 2 1‖ ^ 2 + ‖syracChar 2 2‖ ^ 2 + ‖syracChar 2 4‖ ^ 2 : ℝ) : ℂ) =
      ((17 / 147 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_add]
    rw [norm_sq_syracChar_two, norm_sq_syracChar_two, norm_sq_syracChar_two]
    have hv1 : ((1 : ZMod 9)).val = 1 := rfl
    have hv2 : ((2 : ZMod 9)).val = 2 := rfl
    have hv4 : ((4 : ZMod 9)).val = 4 := rfl
    rw [hv1, hv2, hv4]
    norm_num
    exact syracPoly2_primitive_trace zeta9 zeta9_cyclotomic
  exact Complex.ofReal_injective hC

private theorem syracChar_two_symm (k : ℕ) (hk : 1 ≤ k) (hk9 : k < 9) :
    ‖syracChar 2 ((9 - k : ℕ) : ZMod 9)‖ ^ 2 = ‖syracChar 2 (k : ZMod 9)‖ ^ 2 := by
  have hC : ((‖syracChar 2 ((9 - k : ℕ) : ZMod 9)‖ ^ 2 : ℝ) : ℂ) =
      ((‖syracChar 2 (k : ZMod 9)‖ ^ 2 : ℝ) : ℂ) := by
    rw [norm_sq_syracChar_two, norm_sq_syracChar_two]
    have hv1 : (((9 - k : ℕ) : ZMod 9)).val = 9 - k := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hv2 : ((k : ZMod 9)).val = k := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk9]
    rw [hv1, hv2, show 9 - (9 - k) = k by omega, mul_comm]
  exact Complex.ofReal_injective hC

/-- **Level-2 Uniform Primitive Contraction:** for every primitive frequency `ξ ∈ (ℤ/9ℤ)ˣ`
    (`3 ∤ ξ.val`), `|χ₂(ξ)|² ≤ 17 / 147 < 1 / 8`. -/
theorem syracChar_two_primitive_norm_sq_le {ξ : ZMod 9} (hprim : ¬ 3 ∣ ξ.val) :
    ‖syracChar 2 ξ‖ ^ 2 ≤ 17 / 147 := by
  have hcases : ξ.val = 1 ∨ ξ.val = 2 ∨ ξ.val = 4 ∨ ξ.val = 5 ∨ ξ.val = 7 ∨ ξ.val = 8 := by
    have hlt := ZMod.val_lt ξ
    omega
  have htr := syracChar_two_primitive_trace
  have h1 : ‖syracChar 2 1‖ ^ 2 ≤ 17 / 147 := by
    have h2 : 0 ≤ ‖syracChar 2 2‖ ^ 2 := sq_nonneg _
    have h4 : 0 ≤ ‖syracChar 2 4‖ ^ 2 := sq_nonneg _
    linarith
  have h2 : ‖syracChar 2 2‖ ^ 2 ≤ 17 / 147 := by
    have h1' : 0 ≤ ‖syracChar 2 1‖ ^ 2 := sq_nonneg _
    have h4 : 0 ≤ ‖syracChar 2 4‖ ^ 2 := sq_nonneg _
    linarith
  have h4 : ‖syracChar 2 4‖ ^ 2 ≤ 17 / 147 := by
    have h1' : 0 ≤ ‖syracChar 2 1‖ ^ 2 := sq_nonneg _
    have h2' : 0 ≤ ‖syracChar 2 2‖ ^ 2 := sq_nonneg _
    linarith
  rcases hcases with h | h | h | h | h | h
  · have : ξ = 1 := by rw [← ZMod.natCast_zmod_val ξ, h]; rfl
    rw [this]; exact h1
  · have : ξ = 2 := by rw [← ZMod.natCast_zmod_val ξ, h]; rfl
    rw [this]; exact h2
  · have : ξ = 4 := by rw [← ZMod.natCast_zmod_val ξ, h]; rfl
    rw [this]; exact h4
  · have hsym := syracChar_two_symm 4 (by decide) (by decide)
    have hξ5 : ξ = ((9 - 4 : ℕ) : ZMod 9) := by rw [← ZMod.natCast_zmod_val ξ, h]
    rw [hξ5, hsym]; exact h4
  · have hsym := syracChar_two_symm 2 (by decide) (by decide)
    have hξ7 : ξ = ((9 - 2 : ℕ) : ZMod 9) := by rw [← ZMod.natCast_zmod_val ξ, h]
    rw [hξ7, hsym]; exact h2
  · have hsym := syracChar_two_symm 1 (by decide) (by decide)
    have hξ8 : ξ = ((9 - 1 : ℕ) : ZMod 9) := by rw [← ZMod.natCast_zmod_val ξ, h]
    rw [hξ8, hsym]; exact h1

/-- **Level-2 Uniform Nonzero Frequency Bound:** for every nonzero `ξ ∈ (ℤ/9ℤ) \ {0}`,
    `|χ₂(ξ)|² ≤ 7 / 27 < 1 / 3`. -/
theorem syracChar_two_nonzero_norm_sq_le {ξ : ZMod 9} (hξ : ξ ≠ 0) :
    ‖syracChar 2 ξ‖ ^ 2 ≤ 7 / 27 := by
  by_cases h3 : 3 ∣ ξ.val
  · exact le_of_eq (syracChar_two_mul3_norm_sq h3 hξ)
  · exact le_trans (syracChar_two_primitive_norm_sq_le h3) (by norm_num)

end LevelOneAndTwoContraction

end CollatzAnalytic

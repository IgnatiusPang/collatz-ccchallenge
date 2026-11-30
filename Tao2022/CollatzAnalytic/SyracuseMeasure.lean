import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tao (2022), Section 1 (Definition 1.7, Lemma 1.12 base): Syracuse Offset Map

For a tuple `(a₁, …, a_n)` of positive integers, Tao's offset map is
`F_n(a₁, …, a_n) = Σ_{i=1}^n 3^(n-i) · 2^(-(a₁ + … + a_i))` in `ℤ/3^n`. The Syracuse random
variable `Syrac(ℤ/3^n)` is `F_n` of independent geometric variables (`P(a) = 2^(-a)`).

This file sets up `F_n` over an arbitrary commutative ring with a chosen inverse `h` of `2` and
proves the elementary facts the Fourier-decay argument starts from:

* `syracOffset_cons`, `syracOffset_snoc`: the two recursions
  `F(a :: l) = h^a (3^|l| + F(l))` and `F(l ++ [a]) = 3 F(l) + h^(Σ l + a)`.
* `map_syracOffset`: compatibility with ring homomorphisms (reduction `ℤ/3^n → ℤ/3^m`).
* `syracOffset_mod_three_ne_zero`: `F_n` is never divisible by `3` (for `n ≥ 1`).
* `syracOffset_singleton_even`, `syracOffset_singleton_odd`, `geometric_even_mass`,
  `geometric_odd_mass`: at level `1`, the law on `ℤ/3` is `P(1) = 1/3`, `P(2) = 2/3`.
* `syrac_level_one_char_norm_sq`: for a primitive cube root of unity `ω`, the level-`1`
  characteristic function `χ₁(z) = z/3 + 2z²/3` satisfies `χ₁(ω) χ₁(ω²) = 1/3`, that is
  `|χ₁|² = 1/3 < 1` at the nonzero frequencies.

Tao's decay estimate for `Syrac(ℤ/3^n)` at general `n` is **not** proved here.
-/

namespace CollatzAnalytic

/-- Tao's offset map over a commutative ring `R`, with `h` playing the role of `2⁻¹`. -/
def syracOffset {R : Type*} [CommRing R] (h : R) : List ℕ → R
  | [] => 0
  | a :: l => h ^ a * (3 ^ l.length + syracOffset h l)

section Generic

variable {R : Type*} [CommRing R] (h : R)

@[simp] theorem syracOffset_nil : syracOffset h [] = 0 := rfl

theorem syracOffset_cons (a : ℕ) (l : List ℕ) :
    syracOffset h (a :: l) = h ^ a * (3 ^ l.length + syracOffset h l) := rfl

/-- Second recursion: appending a last exponent multiplies the earlier offset by `3`. -/
theorem syracOffset_snoc (l : List ℕ) (a : ℕ) :
    syracOffset h (l ++ [a]) = 3 * syracOffset h l + h ^ (l.sum + a) := by
  induction l with
  | nil => simp [syracOffset]
  | cons b l ih =>
    simp only [List.cons_append, syracOffset_cons, ih, List.length_append, List.length_cons,
      List.length_nil, List.sum_cons]
    ring

/-- Ring homomorphisms commute with the offset map. -/
theorem map_syracOffset {S : Type*} [CommRing S] (f : R →+* S) (l : List ℕ) :
    f (syracOffset h l) = syracOffset (f h) l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [syracOffset_cons, ih, map_ofNat]

end Generic

/-- **Support.** Modulo `3` (where `2⁻¹ = 2`), the offset of a nonempty tuple is nonzero:
    `Syrac(ℤ/3^n)` never takes a value divisible by `3`. -/
theorem syracOffset_mod_three_ne_zero (l : List ℕ) (hl : l ≠ []) :
    syracOffset (2 : ZMod 3) l ≠ 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rw [syracOffset_cons]
    have hu : (2 : ZMod 3) ^ a * 2 ^ a = 1 := by
      rw [← mul_pow]
      have : (2 : ZMod 3) * 2 = 1 := by decide
      rw [this, one_pow]
    have hcancel : ∀ y : ZMod 3, (2 : ZMod 3) ^ a * y = 0 → y = 0 := by
      intro y hy
      calc y = (2 ^ a * 2 ^ a) * y := by rw [hu, one_mul]
        _ = 2 ^ a * (2 ^ a * y) := by ring
        _ = 0 := by rw [hy, mul_zero]
    have h3 : (3 : ZMod 3) = 0 := by decide
    intro hzero
    have hy := hcancel _ hzero
    rcases l with _ | ⟨b, l⟩
    · simp at hy
    · rw [List.length_cons, pow_succ, h3, mul_zero, zero_add] at hy
      exact ih (by simp) hy

theorem two_pow_even_zmod_three (k : ℕ) : (2 : ZMod 3) ^ (2 * k) = 1 := by
  rw [pow_mul]
  have : (2 : ZMod 3) ^ 2 = 1 := by decide
  rw [this, one_pow]

theorem syracOffset_singleton_even (k : ℕ) : syracOffset (2 : ZMod 3) [2 * k] = 1 := by
  simp [syracOffset, two_pow_even_zmod_three]

theorem syracOffset_singleton_odd (k : ℕ) : syracOffset (2 : ZMod 3) [2 * k + 1] = 2 := by
  simp [syracOffset, pow_succ, two_pow_even_zmod_three]

/-- Geometric mass of the even exponents `a = 2, 4, 6, …`: `Σ 2^(-a) = 1/3`. -/
theorem geometric_even_mass : ∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 2) = 1 / 3 := by
  have e : (fun k : ℕ => (1 / 2 : ℝ) ^ (2 * k + 2)) = fun k => (1 / 4) * (1 / 4) ^ k := by
    funext k
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Geometric mass of the odd exponents `a = 1, 3, 5, …`: `Σ 2^(-a) = 2/3`. -/
theorem geometric_odd_mass : ∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 1) = 2 / 3 := by
  have e : (fun k : ℕ => (1 / 2 : ℝ) ^ (2 * k + 1)) = fun k => (1 / 2) * (1 / 4) ^ k := by
    funext k
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- **Level-1 Fourier coefficient.** With `P(1) = 1/3`, `P(2) = 2/3` and `ω` a primitive cube
    root of unity, `χ₁(ω) · χ₁(ω²) = 1/3`. -/
theorem syrac_level_one_char_norm_sq {K : Type*} [Field K] [CharZero K] (ω : K)
    (hω : ω ^ 2 + ω + 1 = 0) :
    ((1 / 3 : K) * ω + (2 / 3) * ω ^ 2) * ((1 / 3 : K) * ω ^ 2 + (2 / 3) * (ω ^ 2) ^ 2)
      = 1 / 3 := by
  linear_combination ((1 / 9 : K) * (4 * ω ^ 4 - 2 * ω ^ 3 + 3 * ω - 3)) * hω

end CollatzAnalytic

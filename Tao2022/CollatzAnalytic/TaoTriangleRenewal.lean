/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseGeomConcentration

namespace CollatzAnalytic

open scoped BigOperators
open CollatzLean

noncomputable section

/-!
# [Tao (2022), Section 7 (Proposition 7.1, Lemma 7.2, Lemma 7.4)] Tao (2019) Pass 2 (`M4`): 2D Syracuse Triangle Geometry, White-Step Renewal & Anti-Concentration

Implements Milestone `M4` of the Tao (2019) (`tao2019` in `references.md`) formalization pipeline:

1. **Centered Modular Representatives & Black Triangles (`symRep`, `isBlack`, `3^(k - 12)`):**
   Proves the canonical `(sgn, u, l_Δ)` triangle factorization, the width-4 right-wall white moat,
   the `c ≥ 20` small-jump separation theorem (`black_step_small_jump_same_wall`), cross-triangle
   congruences (`black_diff_wall_congruence`), and cell uniqueness (`long_triangle_cell_unique`).
2. **Forward Characteristic Function & Pairwise Renewal Supermartingale (`syracIterChar`,
   `geomPairExpect`, `norm_syracIterChar_shift_le_pair_expect`):**
   Uses `h - h^2 = h^2` and `whiteRho < 1` to reduce `‖syracIterChar‖` directly to the
   pair-sum tail `ℙ(whiteCount < R) + whiteBeta^R`.
3. **Variance, Large-Jump Chebyshev Tail (`c ≥ 20`), & Central-Binomial Anti-Concentration:**
   Proves `(C(2M, M))^2 * (2M + 1) ≤ 16^M`, `ℙ(A_{2t} = z) ≤ 1 / √(4t + 1)`, exact mean `4t` and
   variance `4t` for `geomPairTupleExpect`, and a `> 2^27` non-vacuity witness.
-/

/-! ## 1. Centered Modular Representatives & Black-Triangle Geometry -/

/-- Canonical projection `ZMod (3 ^ n) →+* ZMod (3 ^ k)` for `k ≤ n`. -/
def projMod3Pow (n k : ℕ) (h : k ≤ n) : ZMod (3 ^ n) →+* ZMod (3 ^ k) :=
  ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ k))

theorem projMod3Pow_halfMod3Pow (n k : ℕ) (h : k ≤ n) :
    projMod3Pow n k h (halfMod3Pow n) = halfMod3Pow k := by
  let φ := projMod3Pow n k h
  have hmul : φ (2 * halfMod3Pow n) = φ 1 := congrArg φ (two_mul_halfMod3Pow n)
  rw [map_mul, map_ofNat, map_one] at hmul
  calc
    φ (halfMod3Pow n) = (halfMod3Pow k * 2) * φ (halfMod3Pow n) := by
      rw [mul_comm (halfMod3Pow k) 2, two_mul_halfMod3Pow, one_mul]
    _ = halfMod3Pow k * (2 * φ (halfMod3Pow n)) := mul_assoc _ _ _
    _ = halfMod3Pow k := by rw [hmul, mul_one]

/-- Symmetric centered representative in `[-(M - 1) / 2, M / 2]`. -/
def symRep (M : ℕ) (x : ZMod M) : ℤ :=
  if 2 * x.val ≤ M then (x.val : ℤ) else (x.val : ℤ) - M

theorem symRep_zmod (M : ℕ) [NeZero M] (x : ZMod M) : ((symRep M x : ℤ) : ZMod M) = x := by
  unfold symRep
  split_ifs
  · simp
  · simp

theorem two_mul_abs_symRep_le (M : ℕ) [NeZero M] (x : ZMod M) :
    2 * |symRep M x| ≤ (M : ℤ) := by
  have hlt : (x.val : ℤ) < (M : ℤ) := by exact_mod_cast ZMod.val_lt x
  have hnn : (0 : ℤ) ≤ x.val := Int.natCast_nonneg _
  unfold symRep
  split_ifs with h
  · rw [abs_of_nonneg hnn]
    exact_mod_cast h
  · have hgt : (M : ℤ) < 2 * (x.val : ℤ) := by exact_mod_cast Nat.lt_of_not_ge h
    have hneg : (x.val : ℤ) - M ≤ 0 := by omega
    rw [abs_of_nonpos hneg]
    omega

theorem symRep_eq_of_abs_lt (M : ℕ) [NeZero M] (z : ℤ) (hz : 2 * |z| < (M : ℤ)) :
    symRep M (z : ZMod M) = z := by
  have hdiff : ((symRep M (z : ZMod M) - z : ℤ) : ZMod M) = 0 := by
    rw [Int.cast_sub, symRep_zmod, sub_self]
  have hdvd : (M : ℤ) ∣ symRep M (z : ZMod M) - z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hdiff
  have h1 := two_mul_abs_symRep_le M (z : ZMod M)
  have htri : |symRep M (z : ZMod M) - z| ≤ |symRep M (z : ZMod M)| + |z| := abs_sub _ _
  have hlt_M : |symRep M (z : ZMod M) - z| < (M : ℤ) := by omega
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by
    by_contra hqne
    have h1q : 1 ≤ |q| := Int.one_le_abs hqne
    have hMnn : (0 : ℤ) ≤ M := Int.natCast_nonneg M
    have hge : (M : ℤ) ≤ |(M : ℤ) * q| := by
      rw [abs_mul, abs_of_nonneg hMnn]
      nlinarith
    rw [← hq] at hge
    omega
  rw [hq0, mul_zero] at hq
  omega

/-- Black point predicate at threshold `3 ^ (k - 12)` (`13 ≤ k ≤ n`). -/
def isBlack (n k l : ℕ) (ξ : ZMod (3 ^ n)) : Prop :=
  ∃ hk : k ≤ n, 13 ≤ k ∧
    |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))| < (3 : ℤ) ^ (k - 12)

/-- White point predicate (`13 ≤ k ≤ n` and `|symRep| ≥ 3 ^ (k - 12)`), complementary to `isBlack`. -/
def isWhite (n k l : ℕ) (ξ : ZMod (3 ^ n)) : Prop :=
  ∃ hk : k ≤ n, 13 ≤ k ∧
    (3 : ℤ) ^ (k - 12) ≤ |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))|

noncomputable instance (n k l : ℕ) (ξ : ZMod (3 ^ n)) : Decidable (isWhite n k l ξ) :=
  Classical.propDecidable _

theorem isBlack_or_isWhite {n k l : ℕ} (hk13 : 13 ≤ k) (hk : k ≤ n) (ξ : ZMod (3 ^ n)) :
    isBlack n k l ξ ∨ isWhite n k l ξ := by
  by_cases h : |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))| < (3 : ℤ) ^ (k - 12)
  · exact Or.inl ⟨hk, hk13, h⟩
  · exact Or.inr ⟨hk, hk13, le_of_not_gt h⟩

theorem not_isBlack_and_isWhite {n k l : ℕ} (ξ : ZMod (3 ^ n)) :
    ¬ (isBlack n k l ξ ∧ isWhite n k l ξ) := by
  rintro ⟨⟨hk1, _, hb⟩, ⟨hk2, _, hw⟩⟩
  omega

private theorem projMod3Pow_comp {n k₁ k₂ : ℕ} (hk₂₁ : k₂ ≤ k₁) (hk₁ : k₁ ≤ n) (z : ZMod (3 ^ n)) :
    ZMod.castHom (pow_dvd_pow 3 hk₂₁) (ZMod (3 ^ k₂)) (projMod3Pow n k₁ hk₁ z) =
      projMod3Pow n k₂ (le_trans hk₂₁ hk₁) z := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  conv_rhs => rw [← ZMod.natCast_zmod_val z]
  simp only [projMod3Pow, map_natCast]

private theorem eq_of_two_pow_mul_odd {d₁ d₂ u₁ u₂ : ℕ}
    (hu₁ : u₁ % 2 = 1) (hu₂ : u₂ % 2 = 1) (heq : 2 ^ d₁ * u₁ = 2 ^ d₂ * u₂) :
    d₁ = d₂ := by
  rcases Nat.lt_trichotomy d₁ d₂ with h | h | h
  · obtain ⟨k, hk⟩ : ∃ k, 1 ≤ k ∧ d₂ = d₁ + k := ⟨d₂ - d₁, by omega, by omega⟩
    rw [hk.2, pow_add, mul_assoc] at heq
    have hmul : u₁ = 2 ^ k * u₂ := Nat.mul_left_cancel (pow_pos (by decide) d₁) heq
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hk', pow_succ', mul_assoc] at hmul
    omega
  · exact h
  · obtain ⟨k, hk⟩ : ∃ k, 1 ≤ k ∧ d₁ = d₂ + k := ⟨d₁ - d₂, by omega, by omega⟩
    rw [hk.2, pow_add, mul_assoc] at heq
    have hmul : 2 ^ k * u₁ = u₂ := Nat.mul_left_cancel (pow_pos (by decide) d₂) heq
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hk', pow_succ', mul_assoc] at hmul
    omega

private theorem mod_three_pow_ne_zero_of_not_dvd {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l) ≠ 0 := by
  let ψ : ZMod (3 ^ k) →+* ZMod 3 := ZMod.castHom (pow_dvd_pow 3 hk1) (ZMod 3)
  let φ0 : ZMod (3 ^ n) →+* ZMod 3 := ZMod.castHom (pow_dvd_pow 3 (le_trans hk1 hk)) (ZMod 3)
  have hψ_comp : ∀ z : ZMod (3 ^ n), ψ (projMod3Pow n k hk z) = φ0 z := by
    intro z
    have h := projMod3Pow_comp hk1 hk z
    simpa [ψ, φ0, projMod3Pow] using h
  have hφ0_half : φ0 (halfMod3Pow n) = (2 : ZMod 3) := by
    have h := projMod3Pow_halfMod3Pow n 1 (le_trans hk1 hk)
    simpa [φ0, projMod3Pow, halfMod3Pow] using h
  have hφ0_xi : φ0 ξ ≠ 0 := by
    have : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
    have hval : φ0 ξ = (ξ.val : ZMod 3) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
      exact map_natCast φ0 ξ.val
    rw [hval]
    intro h0
    have hdvd : 3 ∣ ξ.val := (ZMod.natCast_eq_zero_iff ξ.val 3).mp h0
    exact hξ hdvd
  intro hzero
  have h0 : ψ (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) = 0 := by rw [hzero, map_zero]
  rw [hψ_comp, map_mul, map_pow, hφ0_half] at h0
  have h2_mul : (2 : ZMod 3) ^ l * (2 : ZMod 3) ^ l = 1 := by
    rw [← mul_pow]
    have : (2 : ZMod 3) * 2 = 1 := by decide
    rw [this, one_pow]
  have hkill : φ0 ξ = 0 := by
    calc
      φ0 ξ = φ0 ξ * ((2 : ZMod 3) ^ l * (2 : ZMod 3) ^ l) := by rw [h2_mul, mul_one]
      _ = (φ0 ξ * (2 : ZMod 3) ^ l) * (2 : ZMod 3) ^ l := by ring
      _ = 0 := by rw [h0, zero_mul]
  exact hφ0_xi hkill

theorem symRep_unit_ne_zero {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {ξ : ZMod (3 ^ n)}
    (hξ : ¬ 3 ∣ ξ.val) :
    symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) ≠ 0 := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  intro h0
  have hcast := symRep_zmod (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
  rw [h0, Int.cast_zero] at hcast
  exact mod_three_pow_ne_zero_of_not_dvd hk1 hk hξ hcast.symm

/-- Canonical integer representation `(sgn, u, l_Δ)` of a centered modular point `(k, l)`. -/
theorem black_canonical_wall {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {ξ : ZMod (3 ^ n)}
    (hξ : ¬ 3 ∣ ξ.val)
    (hsmall : |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))| < (3 : ℤ) ^ (k - 1)) :
    let r := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
    let d := val2 r.natAbs
    let u := oddPart r.natAbs
    u % 2 = 1 ∧ 0 < u ∧
      (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d))) =
        if 0 ≤ r then (u : ℤ) else -(u : ℤ)) := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have hpow3 : (3 : ℤ) ^ (k - 1) > 0 := by positivity
  set r := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
  have hr_ne : r ≠ 0 := symRep_unit_ne_zero hk1 hk hξ
  have hr_pos_abs : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
  set d := val2 r.natAbs
  set u := oddPart r.natAbs
  have hfact : 2 ^ d * u = r.natAbs := two_pow_val2_mul_oddPart r.natAbs hr_pos_abs
  have hu_odd : u % 2 = 1 := oddPart_odd r.natAbs hr_pos_abs
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by omega
  refine ⟨hu_odd, hu_pos, ?_⟩
  let sgnU : ℤ := if 0 ≤ r then (u : ℤ) else -(u : ℤ)
  have hsgn_mul : (2 : ℤ) ^ d * sgnU = r := by
    have hnat : ((2 ^ d * u : ℕ) : ℤ) = (r.natAbs : ℤ) := congrArg Nat.cast hfact
    dsimp [sgnU]
    split_ifs with hr0
    · rw [Int.natAbs_of_nonneg hr0] at hnat
      push_cast at hnat ⊢
      exact hnat
    · have hrneg : r ≤ 0 := le_of_not_ge hr0
      have hneg : (r.natAbs : ℤ) = -r := by omega
      rw [hneg] at hnat
      push_cast at hnat ⊢
      linarith
  have hz_eq : ((sgnU : ℤ) : ZMod (3 ^ k)) =
      projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d)) := by
    have hmul_z : ((2 : ZMod (3 ^ k)) ^ d * (sgnU : ZMod (3 ^ k))) = (r : ZMod (3 ^ k)) := by
      have hc := congrArg (Int.cast : ℤ → ZMod (3 ^ k)) hsgn_mul
      push_cast at hc
      exact hc
    rw [symRep_zmod] at hmul_z
    have hhalf_k : projMod3Pow n k hk (halfMod3Pow n) = halfMod3Pow k := projMod3Pow_halfMod3Pow n k hk
    have hinv : (halfMod3Pow k) ^ d * (2 : ZMod (3 ^ k)) ^ d = 1 := by
      rw [← mul_pow, mul_comm (halfMod3Pow k) 2, two_mul_halfMod3Pow, one_pow]
    calc
      (sgnU : ZMod (3 ^ k)) = ((halfMod3Pow k) ^ d * (2 : ZMod (3 ^ k)) ^ d) * (sgnU : ZMod (3 ^ k)) := by
        rw [hinv, one_mul]
      _ = (halfMod3Pow k) ^ d * ((2 : ZMod (3 ^ k)) ^ d * (sgnU : ZMod (3 ^ k))) := mul_assoc _ _ _
      _ = (halfMod3Pow k) ^ d * projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l) := by rw [hmul_z]
      _ = (halfMod3Pow k) ^ d * (projMod3Pow n k hk ξ * (halfMod3Pow k) ^ l) := by
        rw [map_mul, map_pow, hhalf_k]
      _ = projMod3Pow n k hk ξ * (halfMod3Pow k) ^ (l + d) := by rw [pow_add]; ring
      _ = projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d)) := by rw [map_mul, map_pow, hhalf_k]
  have hsgn_abs : |sgnU| ≤ |r| := by
    have h1 : 1 ≤ (2 : ℤ) ^ d := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      exact_mod_cast this
    have hu_eq : |sgnU| = (u : ℤ) := by
      dsimp [sgnU]
      split_ifs <;> simp [abs_of_nonneg (Int.natCast_nonneg u)]
    have hr_abs : |r| = (2 : ℤ) ^ d * (u : ℤ) := by
      calc
        |r| = (r.natAbs : ℤ) := Int.abs_eq_natAbs r
        _ = ((2 ^ d * u : ℕ) : ℤ) := by rw [hfact]
        _ = (2 : ℤ) ^ d * (u : ℤ) := by push_cast; rfl
    nlinarith [Int.natCast_nonneg u]
  have h2small : 2 * |sgnU| < (3 ^ k : ℤ) := by
    have hk_eq : (3 : ℤ) ^ k = 3 * (3 : ℤ) ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add]
      ring
    linarith
  rw [← hz_eq]
  exact symRep_eq_of_abs_lt (3 ^ k) sgnU h2small

/-- **Small-Jump Same-Triangle Law:** if `15 ≤ k ≤ n`, `(k, l)` is black (`|r₁| < 3^(k - 12)`), and
    `(k - 2, l + c)` is ALSO black (`|r₂| < 3^(k - 14)`), then either `r₁ = 2 ^ c * r₂` in `ℤ`
    (so they share the same `(sgn, u, l_Δ)` and `c ≤ val2 r₁.natAbs`), or `20 ≤ c`. -/
theorem black_step_small_jump_same_wall {n k l c : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    (ξ : ZMod (3 ^ n))
    (hb1 : |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))| < (3 : ℤ) ^ (k - 12))
    (hb2 : |symRep (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l + c)))| <
      (3 : ℤ) ^ (k - 14)) :
    symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) =
        (2 : ℤ) ^ c * symRep (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l + c))) ∨
      20 ≤ c := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have : NeZero (3 ^ (k - 2)) := ⟨pow_ne_zero (k - 2) (by norm_num)⟩
  set r₁ := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
  set r₂ := symRep (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l + c)))
  by_cases h20 : 20 ≤ c
  · exact Or.inr h20
  · refine Or.inl ?_
    have hc_lt : c ≤ 19 := by omega
    have hmod : (r₁ : ZMod (3 ^ (k - 2))) = (2 : ZMod (3 ^ (k - 2))) ^ c * (r₂ : ZMod (3 ^ (k - 2))) := by
      let ψ : ZMod (3 ^ k) →+* ZMod (3 ^ (k - 2)) := ZMod.castHom (pow_dvd_pow 3 (by omega)) (ZMod (3 ^ (k - 2)))
      have hcomp : ∀ z : ZMod (3 ^ n),
          ψ (projMod3Pow n k hk z) = projMod3Pow n (k - 2) (by omega) z :=
        fun z => projMod3Pow_comp (by omega) hk z
      have hr1_z : (r₁ : ZMod (3 ^ (k - 2))) =
          projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ l) := by
        have hcast := congrArg ψ (symRep_zmod (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)))
        rw [hcomp, map_intCast] at hcast
        exact hcast
      have hr2_z : (r₂ : ZMod (3 ^ (k - 2))) =
          projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l + c)) :=
        symRep_zmod (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l + c)))
      have hhalf : projMod3Pow n (k - 2) (by omega) (halfMod3Pow n) = halfMod3Pow (k - 2) :=
        projMod3Pow_halfMod3Pow n (k - 2) (by omega)
      have hinv : (2 : ZMod (3 ^ (k - 2))) ^ c * (halfMod3Pow (k - 2)) ^ c = 1 := by
        rw [← mul_pow, two_mul_halfMod3Pow, one_pow]
      have hsplit2 : projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l + c)) =
          projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ l) * (halfMod3Pow (k - 2)) ^ c := by
        rw [pow_add, ← mul_assoc, map_mul, map_pow, hhalf]
      rw [hr1_z, hr2_z, hsplit2]
      calc
        projMod3Pow n (k - 2) (by omega) (ξ * halfMod3Pow n ^ l)
            = ((2 : ZMod (3 ^ (k - 2))) ^ c * (halfMod3Pow (k - 2)) ^ c) *
                projMod3Pow n (k - 2) (by omega) (ξ * halfMod3Pow n ^ l) := by rw [hinv, one_mul]
        _ = (2 : ZMod (3 ^ (k - 2))) ^ c *
              (projMod3Pow n (k - 2) (by omega) (ξ * halfMod3Pow n ^ l) * (halfMod3Pow (k - 2)) ^ c) := by
            ring
    have hdvd : ((3 ^ (k - 2) : ℕ) : ℤ) ∣ r₁ - (2 : ℤ) ^ c * r₂ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr hmod
    have hpow19 : (2 : ℤ) ^ c ≤ 2 ^ 19 := pow_le_pow_right₀ (by norm_num) hc_lt
    have hsplit_3 : (3 : ℤ) ^ (k - 2) = 3 ^ 12 * (3 : ℤ) ^ (k - 14) := by
      rw [← pow_add, show 12 + (k - 14) = k - 2 by omega]
    have hsplit_12 : (3 : ℤ) ^ (k - 12) = 9 * (3 : ℤ) ^ (k - 14) := by
      rw [show k - 12 = 2 + (k - 14) by omega, pow_add]; norm_num
    have hdiff_bd : |r₁ - (2 : ℤ) ^ c * r₂| < (3 : ℤ) ^ (k - 2) := by
      have htri : |r₁ - (2 : ℤ) ^ c * r₂| ≤ |r₁| + (2 : ℤ) ^ c * |r₂| := by
        have := abs_sub r₁ ((2 : ℤ) ^ c * r₂)
        rwa [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (2 : ℤ) ^ c by positivity)] at this
      have h2r : (2 : ℤ) ^ c * |r₂| ≤ (2 : ℤ) ^ 19 * (3 : ℤ) ^ (k - 14) :=
        mul_le_mul hpow19 hb2.le (abs_nonneg r₂) (by positivity)
      have h3p : (0 : ℤ) < (3 : ℤ) ^ (k - 14) := by positivity
      calc
        |r₁ - (2 : ℤ) ^ c * r₂| ≤ |r₁| + (2 : ℤ) ^ c * |r₂| := htri
        _ < (3 : ℤ) ^ (k - 12) + (2 : ℤ) ^ 19 * (3 : ℤ) ^ (k - 14) := by linarith
        _ = (9 + 2 ^ 19) * (3 : ℤ) ^ (k - 14) := by rw [hsplit_12]; ring
        _ < 3 ^ 12 * (3 : ℤ) ^ (k - 14) := by nlinarith
        _ = (3 : ℤ) ^ (k - 2) := hsplit_3.symm
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q = 0 := by
      by_contra hqne
      have h1q : 1 ≤ |q| := Int.one_le_abs hqne
      have h3nn : (0 : ℤ) ≤ (3 : ℤ) ^ (k - 2) := by positivity
      have hge : (3 : ℤ) ^ (k - 2) ≤ |(3 ^ (k - 2) : ℤ) * q| := by
        rw [abs_mul, abs_of_nonneg h3nn]
        nlinarith
      have hq' : r₁ - (2 : ℤ) ^ c * r₂ = (3 : ℤ) ^ (k - 2) * q := by
        simpa [Nat.cast_pow] using hq
      rw [← hq'] at hge
      omega
    have hq' : r₁ - (2 : ℤ) ^ c * r₂ = (3 : ℤ) ^ (k - 2) * q := by
      simpa [Nat.cast_pow] using hq
    rw [hq0, mul_zero] at hq'
    exact sub_eq_zero.mp hq'

/-- **Right-Wall White Moat (`t ∈ {1..19}`):** if `(k, l_Δ)` has odd centered representative
    `sgn * u` with `|u| < 3 ^ (k - 12)`, then for any `1 ≤ t ≤ 19` and `k ≥ 15`, `(k - 2, l_Δ + t)`
    is NEVER black (in fact `(k, l_Δ + t)` is not black either). -/
theorem white_moat_right_of_wall {n k l_wall t : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    (ht1 : 1 ≤ t) (ht19 : t ≤ 19) (ξ : ZMod (3 ^ n))
    (hwall_odd : (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l_wall))).natAbs % 2 = 1)
    (hwall_bd : |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l_wall))| < (3 : ℤ) ^ (k - 12)) :
    (3 : ℤ) ^ (k - 14) ≤
      |symRep (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l_wall + t)))| := by
  by_contra hblk
  have hlt := not_le.mp hblk
  rcases black_step_small_jump_same_wall hk15 hk ξ hwall_bd hlt with heq | h20
  · set r₁ := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l_wall))
    set r₂ := symRep (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l_wall + t)))
    have hnat : r₁.natAbs = 2 ^ t * r₂.natAbs := by
      have := congrArg Int.natAbs heq
      rw [Int.natAbs_mul, show ((2 : ℤ) ^ t).natAbs = 2 ^ t by norm_cast] at this
      exact this
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [ht', pow_succ', mul_assoc] at hnat
    omega
  · omega

/-- **Cross-Triangle Congruence (`black_diff_wall_congruence`):** two distinct right walls
    `l₁ < l₂` satisfy `sgn₂ * 2^(l₂ - l₁) * u₂ ≡ sgn₁ * u₁ (mod 3^k₂)` and are unequal in `ℤ`,
    forcing `3^k₂ ≤ 2^(l₂ - l₁) * u₂ + u₁`. -/
theorem black_diff_wall_congruence {n k₁ k₂ l₁ l₂ : ℕ} (_hk₂1 : 1 ≤ k₂) (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    (hk₂₁ : k₂ ≤ k₁) (hl₁₂ : l₁ < l₂) (ξ : ZMod (3 ^ n))
    (hw₁ : let s₁ := symRep (3 ^ k₁) (projMod3Pow n k₁ hk₁ (ξ * (halfMod3Pow n) ^ l₁))
      s₁.natAbs % 2 = 1)
    (_hw₂ : let s₂ := symRep (3 ^ k₂) (projMod3Pow n k₂ hk₂ (ξ * (halfMod3Pow n) ^ l₂))
      s₂.natAbs % 2 = 1) :
    let s₁ := symRep (3 ^ k₁) (projMod3Pow n k₁ hk₁ (ξ * (halfMod3Pow n) ^ l₁))
    let s₂ := symRep (3 ^ k₂) (projMod3Pow n k₂ hk₂ (ξ * (halfMod3Pow n) ^ l₂))
    ((3 : ℤ) ^ k₂) ∣ (s₁ - (2 : ℤ) ^ (l₂ - l₁) * s₂) ∧
      (3 : ℤ) ^ k₂ ≤ |s₁| + (2 : ℤ) ^ (l₂ - l₁) * |s₂| := by
  have : NeZero (3 ^ k₂) := ⟨pow_ne_zero k₂ (by norm_num)⟩
  set s₁ := symRep (3 ^ k₁) (projMod3Pow n k₁ hk₁ (ξ * (halfMod3Pow n) ^ l₁))
  set s₂ := symRep (3 ^ k₂) (projMod3Pow n k₂ hk₂ (ξ * (halfMod3Pow n) ^ l₂))
  let ψ : ZMod (3 ^ k₁) →+* ZMod (3 ^ k₂) := ZMod.castHom (pow_dvd_pow 3 hk₂₁) (ZMod (3 ^ k₂))
  have hcomp : ∀ z : ZMod (3 ^ n), ψ (projMod3Pow n k₁ hk₁ z) = projMod3Pow n k₂ hk₂ z :=
    fun z => projMod3Pow_comp hk₂₁ hk₁ z
  have hs1_z : (s₁ : ZMod (3 ^ k₂)) = projMod3Pow n k₂ hk₂ (ξ * (halfMod3Pow n) ^ l₁) := by
    have hcast := congrArg ψ (symRep_zmod (3 ^ k₁) (projMod3Pow n k₁ hk₁ (ξ * (halfMod3Pow n) ^ l₁)))
    rw [hcomp, map_intCast] at hcast
    exact hcast
  have hs2_z : (s₂ : ZMod (3 ^ k₂)) = projMod3Pow n k₂ hk₂ (ξ * (halfMod3Pow n) ^ l₂) :=
    symRep_zmod (3 ^ k₂) (projMod3Pow n k₂ hk₂ (ξ * (halfMod3Pow n) ^ l₂))
  have hhalf : projMod3Pow n k₂ hk₂ (halfMod3Pow n) = halfMod3Pow k₂ := projMod3Pow_halfMod3Pow n k₂ hk₂
  have hinv : (2 : ZMod (3 ^ k₂)) ^ (l₂ - l₁) * (halfMod3Pow k₂) ^ (l₂ - l₁) = 1 := by
    rw [← mul_pow, two_mul_halfMod3Pow, one_pow]
  have hz_eq : (s₁ : ZMod (3 ^ k₂)) = (2 : ZMod (3 ^ k₂)) ^ (l₂ - l₁) * (s₂ : ZMod (3 ^ k₂)) := by
    have hsplit2 : projMod3Pow n k₂ hk₂ (ξ * (halfMod3Pow n) ^ l₂) =
        projMod3Pow n k₂ hk₂ (ξ * (halfMod3Pow n) ^ l₁) * (halfMod3Pow k₂) ^ (l₂ - l₁) := by
      conv_lhs => rw [show l₂ = l₁ + (l₂ - l₁) by omega, pow_add]
      rw [← mul_assoc, map_mul, map_pow, hhalf]
    rw [hs1_z, hs2_z, hsplit2]
    calc
      projMod3Pow n k₂ hk₂ (ξ * halfMod3Pow n ^ l₁)
          = ((2 : ZMod (3 ^ k₂)) ^ (l₂ - l₁) * (halfMod3Pow k₂) ^ (l₂ - l₁)) *
              projMod3Pow n k₂ hk₂ (ξ * halfMod3Pow n ^ l₁) := by rw [hinv, one_mul]
      _ = (2 : ZMod (3 ^ k₂)) ^ (l₂ - l₁) *
            (projMod3Pow n k₂ hk₂ (ξ * halfMod3Pow n ^ l₁) * (halfMod3Pow k₂) ^ (l₂ - l₁)) := by ring
  have hdvd : ((3 : ℤ) ^ k₂) ∣ s₁ - (2 : ℤ) ^ (l₂ - l₁) * s₂ := by
    have : ((3 ^ k₂ : ℕ) : ℤ) ∣ s₁ - (2 : ℤ) ^ (l₂ - l₁) * s₂ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr hz_eq
    simpa [Nat.cast_pow] using this
  have hne : s₁ - (2 : ℤ) ^ (l₂ - l₁) * s₂ ≠ 0 := by
    intro h0
    have heq := sub_eq_zero.mp h0
    have hnat : s₁.natAbs = 2 ^ (l₂ - l₁) * s₂.natAbs := by
      have := congrArg Int.natAbs heq
      rw [Int.natAbs_mul, show ((2 : ℤ) ^ (l₂ - l₁)).natAbs = 2 ^ (l₂ - l₁) by norm_cast] at this
      exact this
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (show l₂ - l₁ ≠ 0 by omega)
    rw [ht', pow_succ', mul_assoc] at hnat
    omega
  obtain ⟨q, hq⟩ := hdvd
  have hqne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    exact hne hq
  have h1q : 1 ≤ |q| := Int.one_le_abs hqne
  have h3nn : (0 : ℤ) ≤ (3 : ℤ) ^ k₂ := by positivity
  have hle_diff : (3 : ℤ) ^ k₂ ≤ |s₁ - (2 : ℤ) ^ (l₂ - l₁) * s₂| := by
    rw [hq, abs_mul, abs_of_nonneg h3nn]
    nlinarith
  have htri : |s₁ - (2 : ℤ) ^ (l₂ - l₁) * s₂| ≤ |s₁| + (2 : ℤ) ^ (l₂ - l₁) * |s₂| := by
    have := abs_sub s₁ ((2 : ℤ) ^ (l₂ - l₁) * s₂)
    rwa [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (2 : ℤ) ^ (l₂ - l₁) by positivity)] at this
  exact ⟨⟨q, hq⟩, le_trans hle_diff htri⟩

/-- **Cell Uniqueness of Long Triangles (`long_triangle_cell_unique`):** if two black points
    `(k₁, L₁)` and `(k₂, L₂)` (`k_base ≤ k₁, k₂`, `L₁ ≤ L₂ ≤ L₁ + D`) both remain in triangles
    extending at least `S` units past their entry with `(3^(k₁ - 12) + 2^D * 3^(k₂ - 12)) ≤ 2^S * 3^k_base`,
    then they have **identical right walls `l₁ = l₂`**. -/
theorem long_triangle_cell_unique {n k_base k₁ k₂ L₁ L₂ l₁ l₂ S D : ℕ}
    (hkb1 : 1 ≤ k_base) (hk₁_lo : k_base ≤ k₁) (hk₂_lo : k_base ≤ k₂) (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    (hL₁₂ : L₁ ≤ L₂) (hD : L₂ - L₁ ≤ D)
    (hl₁ : L₁ + S ≤ l₁) (hl₂ : L₂ + S ≤ l₂)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (hb₁ : |symRep (3 ^ k₁) (projMod3Pow n k₁ hk₁ (ξ * (halfMod3Pow n) ^ L₁))| < (3 : ℤ) ^ (k₁ - 12))
    (hb₂ : |symRep (3 ^ k₂) (projMod3Pow n k₂ hk₂ (ξ * (halfMod3Pow n) ^ L₂))| < (3 : ℤ) ^ (k₂ - 12))
    (hwall₁ : l₁ = L₁ + val2 (symRep (3 ^ k₁) (projMod3Pow n k₁ hk₁ (ξ * (halfMod3Pow n) ^ L₁))).natAbs)
    (hwall₂ : l₂ = L₂ + val2 (symRep (3 ^ k₂) (projMod3Pow n k₂ hk₂ (ξ * (halfMod3Pow n) ^ L₂))).natAbs)
    (hS : (3 : ℤ) ^ (k₁ - 12) + (2 : ℤ) ^ D * (3 : ℤ) ^ (k₂ - 12) ≤ (2 : ℤ) ^ S * (3 : ℤ) ^ k_base) :
    l₁ = l₂ := by
  have : NeZero (3 ^ k_base) := ⟨pow_ne_zero k_base (by norm_num)⟩
  set r₁ := symRep (3 ^ k₁) (projMod3Pow n k₁ hk₁ (ξ * (halfMod3Pow n) ^ L₁))
  set r₂ := symRep (3 ^ k₂) (projMod3Pow n k₂ hk₂ (ξ * (halfMod3Pow n) ^ L₂))
  set d₁ := val2 r₁.natAbs
  set d₂ := val2 r₂.natAbs
  have hd₁ : S ≤ d₁ := by omega
  have hd₂ : S ≤ d₂ := by omega
  have hr1_ne : r₁ ≠ 0 := symRep_unit_ne_zero (le_trans hkb1 hk₁_lo) hk₁ hξ
  have hr2_ne : r₂ ≠ 0 := symRep_unit_ne_zero (le_trans hkb1 hk₂_lo) hk₂ hξ
  have hf1 : 2 ^ d₁ * oddPart r₁.natAbs = r₁.natAbs :=
    two_pow_val2_mul_oddPart r₁.natAbs (Int.natAbs_pos.mpr hr1_ne)
  have hf2 : 2 ^ d₂ * oddPart r₂.natAbs = r₂.natAbs :=
    two_pow_val2_mul_oddPart r₂.natAbs (Int.natAbs_pos.mpr hr2_ne)
  have h2S_dvd_r1 : (2 : ℤ) ^ S ∣ r₁ := by
    have hd_nat : 2 ^ S ∣ r₁.natAbs := by
      refine ⟨2 ^ (d₁ - S) * oddPart r₁.natAbs, ?_⟩
      calc
        r₁.natAbs = 2 ^ d₁ * oddPart r₁.natAbs := hf1.symm
        _ = 2 ^ (S + (d₁ - S)) * oddPart r₁.natAbs := by rw [Nat.add_sub_cancel' hd₁]
        _ = 2 ^ S * (2 ^ (d₁ - S) * oddPart r₁.natAbs) := by rw [pow_add]; ring
    exact Int.natCast_dvd.mpr hd_nat
  have h2S_dvd_r2 : (2 : ℤ) ^ S ∣ r₂ := by
    have hd_nat : 2 ^ S ∣ r₂.natAbs := by
      refine ⟨2 ^ (d₂ - S) * oddPart r₂.natAbs, ?_⟩
      calc
        r₂.natAbs = 2 ^ d₂ * oddPart r₂.natAbs := hf2.symm
        _ = 2 ^ (S + (d₂ - S)) * oddPart r₂.natAbs := by rw [Nat.add_sub_cancel' hd₂]
        _ = 2 ^ S * (2 ^ (d₂ - S) * oddPart r₂.natAbs) := by rw [pow_add]; ring
    exact Int.natCast_dvd.mpr hd_nat
  obtain ⟨q₁, hq₁⟩ := h2S_dvd_r1
  obtain ⟨q₂, hq₂⟩ := h2S_dvd_r2
  have hmod_r : (r₁ : ZMod (3 ^ k_base)) = (2 : ZMod (3 ^ k_base)) ^ (L₂ - L₁) * (r₂ : ZMod (3 ^ k_base)) := by
    let ψ₁ := ZMod.castHom (pow_dvd_pow 3 hk₁_lo) (ZMod (3 ^ k_base))
    let ψ₂ := ZMod.castHom (pow_dvd_pow 3 hk₂_lo) (ZMod (3 ^ k_base))
    have hc1 : (r₁ : ZMod (3 ^ k_base)) = projMod3Pow n k_base (le_trans hk₁_lo hk₁) (ξ * (halfMod3Pow n) ^ L₁) := by
      have h := congrArg ψ₁ (symRep_zmod (3 ^ k₁) (projMod3Pow n k₁ hk₁ (ξ * (halfMod3Pow n) ^ L₁)))
      rw [projMod3Pow_comp hk₁_lo hk₁, map_intCast] at h
      exact h
    have hc2 : (r₂ : ZMod (3 ^ k_base)) = projMod3Pow n k_base (le_trans hk₂_lo hk₂) (ξ * (halfMod3Pow n) ^ L₂) := by
      have h := congrArg ψ₂ (symRep_zmod (3 ^ k₂) (projMod3Pow n k₂ hk₂ (ξ * (halfMod3Pow n) ^ L₂)))
      rw [projMod3Pow_comp hk₂_lo hk₂, map_intCast] at h
      exact h
    have hhalf := projMod3Pow_halfMod3Pow n k_base (le_trans hk₁_lo hk₁)
    have hinv : (2 : ZMod (3 ^ k_base)) ^ (L₂ - L₁) * (halfMod3Pow k_base) ^ (L₂ - L₁) = 1 := by
      rw [← mul_pow, two_mul_halfMod3Pow, one_pow]
    have hsplit2 : projMod3Pow n k_base (le_trans hk₂_lo hk₂) (ξ * (halfMod3Pow n) ^ L₂) =
        projMod3Pow n k_base (le_trans hk₁_lo hk₁) (ξ * (halfMod3Pow n) ^ L₁) * (halfMod3Pow k_base) ^ (L₂ - L₁) := by
      conv_lhs => rw [show L₂ = L₁ + (L₂ - L₁) by omega, pow_add]
      rw [← mul_assoc, map_mul, map_pow, hhalf]
    rw [hc1, hc2, hsplit2]
    calc
      projMod3Pow n k_base (le_trans hk₁_lo hk₁) (ξ * halfMod3Pow n ^ L₁)
          = ((2 : ZMod (3 ^ k_base)) ^ (L₂ - L₁) * (halfMod3Pow k_base) ^ (L₂ - L₁)) *
              projMod3Pow n k_base (le_trans hk₁_lo hk₁) (ξ * halfMod3Pow n ^ L₁) := by rw [hinv, one_mul]
      _ = (2 : ZMod (3 ^ k_base)) ^ (L₂ - L₁) *
            (projMod3Pow n k_base (le_trans hk₁_lo hk₁) (ξ * halfMod3Pow n ^ L₁) * (halfMod3Pow k_base) ^ (L₂ - L₁)) := by
          ring
  have hmod_q : (q₁ : ZMod (3 ^ k_base)) = (2 : ZMod (3 ^ k_base)) ^ (L₂ - L₁) * (q₂ : ZMod (3 ^ k_base)) := by
    have hinvS : (halfMod3Pow k_base) ^ S * (2 : ZMod (3 ^ k_base)) ^ S = 1 := by
      rw [← mul_pow, mul_comm, two_mul_halfMod3Pow, one_pow]
    have hmul_z : (2 : ZMod (3 ^ k_base)) ^ S * (q₁ : ZMod (3 ^ k_base)) =
        (2 : ZMod (3 ^ k_base)) ^ S * ((2 : ZMod (3 ^ k_base)) ^ (L₂ - L₁) * (q₂ : ZMod (3 ^ k_base))) := by
      have hL := congrArg (Int.cast : ℤ → ZMod (3 ^ k_base)) hq₁
      have hR := congrArg (Int.cast : ℤ → ZMod (3 ^ k_base)) hq₂
      push_cast at hL hR ⊢
      rw [← hL, hmod_r, hR]
      ring
    calc
      (q₁ : ZMod (3 ^ k_base)) = ((halfMod3Pow k_base) ^ S * (2 : ZMod (3 ^ k_base)) ^ S) * (q₁ : ZMod (3 ^ k_base)) := by
        rw [hinvS, one_mul]
      _ = (halfMod3Pow k_base) ^ S * ((2 : ZMod (3 ^ k_base)) ^ S * (q₁ : ZMod (3 ^ k_base))) := mul_assoc _ _ _
      _ = (halfMod3Pow k_base) ^ S *
            ((2 : ZMod (3 ^ k_base)) ^ S * ((2 : ZMod (3 ^ k_base)) ^ (L₂ - L₁) * (q₂ : ZMod (3 ^ k_base)))) := by
        rw [hmul_z]
      _ = ((halfMod3Pow k_base) ^ S * (2 : ZMod (3 ^ k_base)) ^ S) *
            ((2 : ZMod (3 ^ k_base)) ^ (L₂ - L₁) * (q₂ : ZMod (3 ^ k_base))) := by ring
      _ = (2 : ZMod (3 ^ k_base)) ^ (L₂ - L₁) * (q₂ : ZMod (3 ^ k_base)) := by rw [hinvS, one_mul]
  have hdvd : (3 : ℤ) ^ k_base ∣ q₁ - (2 : ℤ) ^ (L₂ - L₁) * q₂ := by
    have : ((3 ^ k_base : ℕ) : ℤ) ∣ q₁ - (2 : ℤ) ^ (L₂ - L₁) * q₂ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr hmod_q
    simpa [Nat.cast_pow] using this
  have h2S_pos : (0 : ℤ) < (2 : ℤ) ^ S := by positivity
  have hq1_mul : (2 : ℤ) ^ S * |q₁| = |r₁| := by
    rw [hq₁, abs_mul, abs_of_nonneg h2S_pos.le]
  have hq2_mul : (2 : ℤ) ^ S * |q₂| = |r₂| := by
    rw [hq₂, abs_mul, abs_of_nonneg h2S_pos.le]
  have h2D : (2 : ℤ) ^ (L₂ - L₁) ≤ (2 : ℤ) ^ D := pow_le_pow_right₀ (by norm_num) hD
  have hmul_diff : (2 : ℤ) ^ S * |q₁ - (2 : ℤ) ^ (L₂ - L₁) * q₂| < (2 : ℤ) ^ S * (3 : ℤ) ^ k_base := by
    have htri : |q₁ - (2 : ℤ) ^ (L₂ - L₁) * q₂| ≤ |q₁| + (2 : ℤ) ^ (L₂ - L₁) * |q₂| := by
      have := abs_sub q₁ ((2 : ℤ) ^ (L₂ - L₁) * q₂)
      rwa [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (2 : ℤ) ^ (L₂ - L₁) by positivity)] at this
    calc
      (2 : ℤ) ^ S * |q₁ - (2 : ℤ) ^ (L₂ - L₁) * q₂|
          ≤ (2 : ℤ) ^ S * (|q₁| + (2 : ℤ) ^ (L₂ - L₁) * |q₂|) :=
            mul_le_mul_of_nonneg_left htri h2S_pos.le
      _ = |r₁| + (2 : ℤ) ^ (L₂ - L₁) * |r₂| := by rw [← hq1_mul, ← hq2_mul]; ring
      _ ≤ |r₁| + (2 : ℤ) ^ D * |r₂| := by nlinarith [abs_nonneg r₂]
      _ < (3 : ℤ) ^ (k₁ - 12) + (2 : ℤ) ^ D * (3 : ℤ) ^ (k₂ - 12) := by
            have : (2 : ℤ) ^ D * |r₂| < (2 : ℤ) ^ D * (3 : ℤ) ^ (k₂ - 12) :=
              mul_lt_mul_of_pos_left hb₂ (by positivity)
            linarith
      _ ≤ (2 : ℤ) ^ S * (3 : ℤ) ^ k_base := hS
  have hdiff_lt : |q₁ - (2 : ℤ) ^ (L₂ - L₁) * q₂| < (3 : ℤ) ^ k_base :=
    lt_of_mul_lt_mul_of_nonneg_left hmul_diff h2S_pos.le
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : m = 0 := by
    by_contra hmne
    have h1m : 1 ≤ |m| := Int.one_le_abs hmne
    have h3nn : (0 : ℤ) ≤ (3 : ℤ) ^ k_base := by positivity
    have hge : (3 : ℤ) ^ k_base ≤ |(3 : ℤ) ^ k_base * m| := by
      rw [abs_mul, abs_of_nonneg h3nn]
      nlinarith
    rw [← hm] at hge
    omega
  rw [hm0, mul_zero] at hm
  have hq_eq : q₁ = (2 : ℤ) ^ (L₂ - L₁) * q₂ := sub_eq_zero.mp hm
  have hr_eq : r₁ = (2 : ℤ) ^ (L₂ - L₁) * r₂ := by
    calc
      r₁ = (2 : ℤ) ^ S * q₁ := hq₁
      _ = (2 : ℤ) ^ S * ((2 : ℤ) ^ (L₂ - L₁) * q₂) := by rw [hq_eq]
      _ = (2 : ℤ) ^ (L₂ - L₁) * ((2 : ℤ) ^ S * q₂) := by ring
      _ = (2 : ℤ) ^ (L₂ - L₁) * r₂ := by rw [hq₂]
  have hnat : r₁.natAbs = 2 ^ (L₂ - L₁) * r₂.natAbs := by
    have := congrArg Int.natAbs hr_eq
    rw [Int.natAbs_mul, show ((2 : ℤ) ^ (L₂ - L₁)).natAbs = 2 ^ (L₂ - L₁) by norm_cast] at this
    exact this
  have hd_eq : d₁ = (L₂ - L₁) + d₂ := by
    have hf_prod : 2 ^ ((L₂ - L₁) + d₂) * oddPart r₂.natAbs = r₁.natAbs := by
      rw [pow_add, mul_assoc, hf2, ← hnat]
    exact eq_of_two_pow_mul_odd
      (oddPart_odd r₁.natAbs (Int.natAbs_pos.mpr hr1_ne))
      (oddPart_odd r₂.natAbs (Int.natAbs_pos.mpr hr2_ne))
      (hf1.trans hf_prod.symm)
  omega

/-! ## 2. Forward Characteristic Function, Pairwise Contraction & Supermartingale -/

/-- Finite-tuple characteristic function of forward `syracIterOffset` on `ZMod (3 ^ N)`. -/
def syracIterCharAt (N m : ℕ) (ξ : ZMod (3 ^ N)) : ℂ :=
  geomTupleExpect m (fun l => stdChar (3 ^ N) (ξ * syracIterOffset (halfMod3Pow N) l))

/-- Level-`n` diagonal forward Syracuse characteristic function `χ_n(ξ)` on `ZMod (3 ^ n)`. -/
def syracIterChar (n : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  syracIterCharAt n n ξ

/-- Pair-step characteristic functional starting at `3^t` coefficient and `(halfMod3Pow n)^L`. -/
def syracIterShiftChar (n t L len : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  geomTupleExpect len
    (fun l => stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ L *
      syracIterOffset (halfMod3Pow n) l))

theorem syracIterShiftChar_zero_zero (n : ℕ) (ξ : ZMod (3 ^ n)) :
    syracIterShiftChar n 0 0 n ξ = syracIterChar n ξ := by
  simp [syracIterShiftChar, syracIterChar, syracIterCharAt]

theorem halfMod3Pow_sub_sq (n : ℕ) :
    halfMod3Pow n - (halfMod3Pow n) ^ 2 = (halfMod3Pow n) ^ 2 := by
  have h1 : (2 : ZMod (3 ^ n)) * halfMod3Pow n = 1 := two_mul_halfMod3Pow n
  calc
    halfMod3Pow n - (halfMod3Pow n) ^ 2
        = 1 * halfMod3Pow n - (halfMod3Pow n) ^ 2 := by rw [one_mul]
    _ = ((2 : ZMod (3 ^ n)) * halfMod3Pow n) * halfMod3Pow n - (halfMod3Pow n) ^ 2 := by rw [h1]
    _ = (halfMod3Pow n) ^ 2 := by ring

/-- Uniform white-step contraction factor `ρ_w = √((1 + cos(2π / 3^12)) / 2) < 1`. -/
def whiteRho : ℝ :=
  Real.sqrt ((1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2)

/-- Effective pair-step discount factor `β_w = 1 - (1 - ρ_w) / 4 < 1`. -/
def whiteBeta : ℝ :=
  1 - (1 - whiteRho) / 4

theorem whiteRho_pos_lt_one : 0 < whiteRho ∧ whiteRho < 1 := by
  have harg_pos : 0 < 2 * Real.pi / (3 ^ 12 : ℝ) := by positivity
  have harg_le_half : 2 * Real.pi / (3 ^ 12 : ℝ) ≤ Real.pi / 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have harg_le_pi : 2 * Real.pi / (3 ^ 12 : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos_lt : Real.cos (2 * Real.pi / (3 ^ 12 : ℝ)) < 1 := by
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl harg_le_pi harg_pos
  have hcos_nn : 0 ≤ Real.cos (2 * Real.pi / (3 ^ 12 : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg_le_half⟩
  have hrad_pos : 0 < (1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2 := by linarith
  have hrad_lt : (1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2 < 1 := by linarith
  unfold whiteRho
  refine ⟨Real.sqrt_pos.mpr hrad_pos, ?_⟩
  have hsqrt1 : Real.sqrt 1 = 1 := by norm_num
  exact (Real.sqrt_lt_sqrt hrad_pos.le hrad_lt).trans_eq hsqrt1

theorem whiteBeta_pos_lt_one : 0 < whiteBeta ∧ whiteBeta < 1 := by
  have ⟨h0, h1⟩ := whiteRho_pos_lt_one
  unfold whiteBeta
  constructor <;> linarith

private theorem stdChar_mod_sub_eq_norm_add_le {M : ℕ} [NeZero M] (z₁ z₂ : ZMod M)
    (hge : (M : ℝ) ≤ (3 ^ 12 : ℝ) * ((|symRep M (z₁ - z₂)| : ℤ) : ℝ)) :
    ‖stdChar M z₁ + stdChar M z₂‖ ≤ 2 * whiteRho := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hfac : stdChar M z₁ + stdChar M z₂ = stdChar M z₂ * (stdChar M (z₁ - z₂) + 1) := by
    have hz : z₂ + (z₁ - z₂) = z₁ := by ring
    conv_lhs => rw [← hz, stdChar_add]
    ring
  rw [hfac, norm_mul, norm_stdChar, one_mul]
  set r : ℤ := symRep M (z₁ - z₂)
  set θ : ℝ := 2 * Real.pi * (r : ℝ) / (M : ℝ)
  have hchar_theta : stdChar M (z₁ - z₂) = Complex.exp ((θ : ℂ) * Complex.I) := by
    have hdiff : ((z₁ - z₂).val : ℂ) = (r : ℂ) ∨ ((z₁ - z₂).val : ℂ) = (r : ℂ) + (M : ℂ) := by
      dsimp [r, symRep]
      split_ifs
      · left; rfl
      · right; push_cast; ring
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    unfold stdChar θ
    rcases hdiff with h | h
    · rw [h]; push_cast; ring_nf
    · rw [h]
      have hexp : 2 * Real.pi * Complex.I * ((r : ℂ) + (M : ℂ)) / (M : ℂ) =
          (2 * Real.pi * (r : ℝ) / (M : ℝ) : ℝ) * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; field_simp [hM0]
      rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hnorm_sq : ‖Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 = 2 + 2 * Real.cos θ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    have h1 : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    have h2 : Complex.normSq (1 : ℂ) = 1 := Complex.normSq_one
    have h3 : (Complex.exp ((θ : ℂ) * Complex.I) * (starRingEnd ℂ) 1).re = Real.cos θ := by
      rw [map_one, mul_one, Complex.exp_ofReal_mul_I_re]
    rw [h1, h2, h3]
    ring
  have hθ_abs_le : |θ| ≤ Real.pi := by
    have h2r : 2 * ((|r| : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast two_mul_abs_symRep_le M (z₁ - z₂)
    have hr_cast : |(r : ℝ)| = ((|r| : ℤ) : ℝ) := by exact_mod_cast (rfl : |r| = |r|)
    dsimp [θ]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
      abs_of_pos hM_pos, hr_cast, div_le_iff₀ hM_pos]
    nlinarith [Real.pi_pos]
  have hθ_abs_ge : 2 * Real.pi / (3 ^ 12 : ℝ) ≤ |θ| := by
    have hr_cast : |(r : ℝ)| = ((|r| : ℤ) : ℝ) := by exact_mod_cast (rfl : |r| = |r|)
    dsimp [θ]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
      abs_of_pos hM_pos, hr_cast, div_le_div_iff₀ (by positivity) hM_pos]
    have hpi2 : 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    nlinarith [hge]
  have hcos_eq : Real.cos θ = Real.cos |θ| := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  have hcos_le : Real.cos |θ| ≤ Real.cos (2 * Real.pi / (3 ^ 12 : ℝ)) := by
    rcases eq_or_lt_of_le hθ_abs_ge with heq | hlt
    · rw [← heq]
    · exact (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hθ_abs_le hlt).le
  have hsq_le : ‖stdChar M (z₁ - z₂) + 1‖ ^ 2 ≤ 4 * ((1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2) := by
    rw [hchar_theta, hnorm_sq, hcos_eq]
    linarith
  have hsqrt_le : ‖stdChar M (z₁ - z₂) + 1‖ ≤ Real.sqrt (4 * ((1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2)) :=
    Real.le_sqrt_of_sq_le hsq_le
  have hsqrt_eq : Real.sqrt (4 * ((1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2)) = 2 * whiteRho := by
    unfold whiteRho
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact hsqrt_le.trans_eq hsqrt_eq

/-- Real pair-sum `c = a₁ + a₂` expectation `∑_{s ≥ 0} (s + 1) * 2^(-(s+2)) * g (s + 2)`. -/
def geomPairExpect (g : ℕ → ℝ) : ℝ :=
  ∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)

/-- Iterated i.i.d. pair-sum expectation over `m`-tuples `List ℕ` (`c_j ≥ 2`). -/
def geomPairTupleExpect : ℕ → (List ℕ → ℝ) → ℝ
  | 0, G => G []
  | m + 1, G => geomPairExpect (fun c => geomPairTupleExpect m (fun cs => G (c :: cs)))

private theorem summable_diag_pair_weights (K : ℝ) :
    Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * K) := by
  have h1 : Summable (fun s : ℕ => (|K| / 4) * ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ s)) := by
    have hpow : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ s)) := by
      have hratio : Summable (fun s : ℕ => (s : ℝ) * (1 / 2 : ℝ) ^ s) := by
        -- Compare `(s : ℝ) ≤ (3 / 2)^s` (`s + 1 ≤ 2 * (3/2)^s` trivially by induction)
        have hdom : Summable (fun s : ℕ => 2 * (3 / 4 : ℝ) ^ s) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
        refine Summable.of_norm_bounded_eventually_nat hdom (Filter.Eventually.of_forall fun s => ?_)
        have hlin : (s : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ s := by
          induction s with
          | zero => norm_num
          | succ s ih =>
            have hp : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
            rw [Nat.cast_succ, pow_succ']
            linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc
          (s : ℝ) * (1 / 2 : ℝ) ^ s ≤ (2 * (3 / 2 : ℝ) ^ s) * (1 / 2 : ℝ) ^ s :=
            mul_le_mul_of_nonneg_right hlin (by positivity)
          _ = 2 * (3 / 4 : ℝ) ^ s := by rw [mul_assoc, ← mul_pow]; norm_num
      have hconst : Summable (fun s : ℕ => (1 / 2 : ℝ) ^ s) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hadd := hratio.add hconst
      simpa [add_mul, one_mul] using hadd
    exact hpow.mul_left (|K| / 4)
  refine Summable.of_norm_bounded_eventually_nat h1 (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s + 1 : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (s + 2)), pow_add]
  have heq : ((s + 1 : ℝ) * ((1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ 2)) * |K| =
      (|K| / 4) * ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ s) := by ring
  exact le_of_eq heq

theorem geomPairExpect_const_one : geomPairExpect (fun _ => 1) = 1 := by
  unfold geomPairExpect
  have hdiag : ∀ M : ℕ,
      ∑ s ∈ Finset.range M, (s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2) =
        1 - (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) := by
    intro M
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      rw [show M + 1 + 1 = M + 2 by omega, pow_succ']
      push_cast
      ring
  have hsumm : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (1 : ℝ)) :=
    summable_diag_pair_weights 1
  have htend : Filter.Tendsto (fun M : ℕ => ∑ s ∈ Finset.range M, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * 1)
      Filter.atTop (nhds (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * 1)) :=
    hsumm.hasSum.tendsto_sum_nat
  have htend2 : Filter.Tendsto (fun M : ℕ => 1 - (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1))
      Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun M : ℕ => (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) Filter.atTop (nhds 0) := by
      have hdom : ∀ M : ℕ, 0 ≤ (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) ∧
          (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) ≤ 2 * (3 / 4 : ℝ) ^ M := by
        intro M
        refine ⟨by positivity, ?_⟩
        have hlin : (M + 2 : ℝ) ≤ 4 * (3 / 2 : ℝ) ^ M := by
          induction M with
          | zero => norm_num
          | succ M ih =>
            have hp : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
            rw [Nat.cast_succ, pow_succ']
            linarith
        calc
          ((M : ℝ) + 2) * (1 / 2 : ℝ) ^ (M + 1)
              ≤ (4 * (3 / 2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ (M + 1) :=
                mul_le_mul_of_nonneg_right hlin (by positivity)
          _ = 2 * (3 / 4 : ℝ) ^ M := by
                rw [pow_succ' (1 / 2 : ℝ) M, show (3 / 4 : ℝ) ^ M = (3 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M by
                  rw [← mul_pow]; norm_num]
                ring
      have hgeom : Filter.Tendsto (fun M : ℕ => 2 * (3 / 4 : ℝ) ^ M) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (2 : ℝ)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
        (fun M => (hdom M).1) (fun M => (hdom M).2)
    simpa using tendsto_const_nhds.sub h0
  have heq_seq : (fun M : ℕ => ∑ s ∈ Finset.range M, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * 1) =
      fun M : ℕ => 1 - ((M : ℝ) + 2) * (1 / 2 : ℝ) ^ (M + 1) := by
    funext M
    simpa [mul_one] using hdiag M
  rw [heq_seq] at htend
  exact tendsto_nhds_unique htend htend2

theorem geomPairExpect_mul_left (c : ℝ) (g : ℕ → ℝ) :
    geomPairExpect (fun a => c * g a) = c * geomPairExpect g := by
  unfold geomPairExpect
  have h : (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (c * g (s + 2))) =
      fun s : ℕ => c * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)) := by
    funext s; ring
  rw [h, tsum_mul_left]

theorem geomPairExpect_le_const (C : ℝ) (_hC : 0 ≤ C) (g : ℕ → ℝ)
    (hg : ∀ c, 2 ≤ c → 0 ≤ g c ∧ g c ≤ C) : geomPairExpect g ≤ C := by
  unfold geomPairExpect
  have hsum1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)) := by
    have hdom := summable_diag_pair_weights C
    refine Summable.of_norm_bounded_eventually_nat hdom (Filter.Eventually.of_forall fun s => ?_)
    have hsg := hg (s + 2) (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hsg.1]
    exact mul_le_mul_of_nonneg_left hsg.2 (by positivity)
  have hsum2 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * C) :=
    summable_diag_pair_weights C
  have hts := hsum1.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (hg (s + 2) (by omega)).2 (by positivity)) hsum2
  have hrhs : (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * C) = C := by
    have h1 := geomPairExpect_mul_left C (fun _ => 1)
    rw [geomPairExpect_const_one, mul_one] at h1
    simpa [geomPairExpect] using h1
  exact hts.trans_eq hrhs

theorem geomPairExpect_nonneg (g : ℕ → ℝ) (hg : ∀ c, 2 ≤ c → 0 ≤ g c) :
    0 ≤ geomPairExpect g :=
  tsum_nonneg fun s => mul_nonneg (by positivity) (hg (s + 2) (by omega))

theorem geomPairTupleExpect_nonneg {m : ℕ} {G : List ℕ → ℝ}
    (hG : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G cs) :
    0 ≤ geomPairTupleExpect m G := by
  induction m generalizing G with
  | zero => exact hG [] rfl (fun _ hc => by simp at hc)
  | succ m ih =>
    simp only [geomPairTupleExpect]
    refine geomPairExpect_nonneg _ fun c hc => ih fun cs hlen h2 => ?_
    exact hG (c :: cs) (by simp [hlen]) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]

theorem geomPairTupleExpect_le_const (m : ℕ) (C : ℝ) (hC : 0 ≤ C) (G : List ℕ → ℝ)
    (hG : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G cs ∧ G cs ≤ C) :
    geomPairTupleExpect m G ≤ C := by
  induction m generalizing G with
  | zero => exact (hG [] rfl (fun _ hc => by simp at hc)).2
  | succ m ih =>
    simp only [geomPairTupleExpect]
    refine geomPairExpect_le_const C hC _ fun c hc => ?_
    refine ⟨geomPairTupleExpect_nonneg ?_, ih _ ?_⟩
    · intro cs hlen h2
      exact (hG (c :: cs) (by simp [hlen]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]).1
    · intro cs hlen h2
      exact hG (c :: cs) (by simp [hlen]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]

private theorem sum_diag_eq_tri {α : Type*} [AddCommMonoid α] (M : ℕ) (G : ℕ → ℕ → α) :
    ∑ s ∈ Finset.range M, ∑ i ∈ Finset.range (s + 1), G i (s - i) =
      ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range (M - k₁), G k₁ k₂ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hsplit_left :
        ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range (M + 1 - k₁), G k₁ k₂ =
          (∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range (M - k₁), G k₁ k₂) +
            ∑ k₁ ∈ Finset.range M, G k₁ (M - k₁) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      have hk_lt : k₁ < M := Finset.mem_range.mp hk₁
      rw [show M + 1 - k₁ = (M - k₁) + 1 by omega, Finset.sum_range_succ]
    have htail_m : ∑ k₂ ∈ Finset.range (M + 1 - M), G M k₂ = G M 0 := by
      rw [show M + 1 - M = 1 by omega, Finset.sum_range_one]
    have hdiag_split : ∑ i ∈ Finset.range (M + 1), G i (M - i) =
        (∑ i ∈ Finset.range M, G i (M - i)) + G M 0 := by
      rw [Finset.sum_range_succ, Nat.sub_self]
    rw [hsplit_left, htail_m, hdiag_split, add_assoc]

private theorem summable_half_pow_shift (c : ℝ) (k : ℕ) :
    Summable (fun r : ℕ => c * (1 / 2 : ℝ) ^ (r + k)) := by
  have : (fun r : ℕ => c * (1 / 2 : ℝ) ^ (r + k)) = fun r : ℕ => (c * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ r := by
    funext r; rw [pow_add]; ring
  rw [this]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private theorem tsum_half_pow_succ_one : (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1)) = 1 := by
  have h1 : (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1)) = fun r : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
    funext r; rw [pow_succ' (1 / 2 : ℝ) r]
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private theorem sum_range_half_pow_succ_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
  have hs : Summable (fun k : ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := summable_half_pow_shift 1 1
  have hts : (∑' k : ℕ, (1 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    simpa [one_mul] using tsum_half_pow_succ_one
  simpa [one_mul] using (hs.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)).trans_eq hts

private theorem geomExpect_norm_le_one (f : ℕ → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) :
    ‖geomExpect f‖ ≤ 1 := by
  unfold geomExpect
  have hsn : Summable (fun k : ℕ => ‖(1 / 2 : ℂ) ^ (k + 1) * f (k + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_half_pow_shift 1 1)
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_mul]
    exact mul_le_of_le_one_right (by positivity) (hf _)
  refine le_trans (norm_tsum_le_tsum_norm hsn) ?_
  have hts := hsn.tsum_le_tsum (fun k => by
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_mul]
    exact mul_le_of_le_one_right (by positivity) (hf _)) (summable_half_pow_shift 1 1)
  have h1 : (∑' k : ℕ, (1 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) = 1 := by simpa [one_mul] using tsum_half_pow_succ_one
  exact hts.trans_eq h1

private theorem pair_sq_sub_sqTrunc_le (F : ℕ → ℕ → ℂ) (hF : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1) (N : ℕ) :
    ‖(∑ k₁ ∈ Finset.range N, (1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂)) -
      (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, (1 / 2 : ℂ) ^ (k₁ + k₂ + 2) * F (k₁ + 1) (k₂ + 1))‖ ≤
      (1 / 2 : ℝ) ^ N := by
  let G : ℕ → ℕ → ℂ := fun k₁ k₂ => (1 / 2 : ℂ) ^ (k₁ + k₂ + 2) * F (k₁ + 1) (k₂ + 1)
  have hG_bd : ∀ k₁ k₂, ‖G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) := fun k₁ k₂ => by
    dsimp [G]
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact mul_le_of_le_one_right (by positivity) (hF _ _)
  have hinner : ∀ k₁ : ℕ,
      (1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂) = ∑' k₂ : ℕ, G k₁ k₂ := by
    intro k₁
    unfold geomExpect
    rw [← tsum_mul_left]
    congr 1; funext k₂
    dsimp [G]
    rw [show k₁ + k₂ + 2 = (k₁ + 1) + (k₂ + 1) by omega, pow_add]
    ring
  rw [← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ k₁ : ℕ,
      ‖(1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂) - ∑ k₂ ∈ Finset.range N, G k₁ k₂‖ ≤
        (1 / 2 : ℝ) ^ (k₁ + 1) * (1 / 2 : ℝ) ^ N := by
    intro k₁
    rw [hinner k₁]
    have hsk : Summable (fun k₂ : ℕ => G k₁ k₂) := by
      refine Summable.of_norm_bounded (g := fun k₂ : ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ (k₂ + (k₁ + 2)))
        (summable_half_pow_shift 1 (k₁ + 2)) fun k₂ => ?_
      rw [one_mul, show k₂ + (k₁ + 2) = k₁ + k₂ + 2 by omega]
      exact hG_bd k₁ k₂
    have hsp := hsk.sum_add_tsum_nat_add N
    have hdiff_tail : (∑' k₂ : ℕ, G k₁ k₂ - ∑ k₂ ∈ Finset.range N, G k₁ k₂) = ∑' r : ℕ, G k₁ (r + N) := by
      rw [← hsp]; ring
    rw [hdiff_tail]
    have hdom_r : Summable (fun r : ℕ => ((1 / 2 : ℝ) ^ (k₁ + N + 1)) * (1 / 2 : ℝ) ^ (r + 1)) :=
      summable_half_pow_shift ((1 / 2 : ℝ) ^ (k₁ + N + 1)) 1
    have htail_sum : Summable (fun r : ℕ => ‖G k₁ (r + N)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hdom_r
      refine le_trans (hG_bd k₁ (r + N)) ?_
      rw [show k₁ + (r + N) + 2 = (k₁ + N + 1) + (r + 1) by omega, pow_add]
    refine le_trans (norm_tsum_le_tsum_norm htail_sum) ?_
    refine le_trans (htail_sum.tsum_le_tsum (fun r => ?_) hdom_r) ?_
    · refine le_trans (hG_bd k₁ (r + N)) ?_
      rw [show k₁ + (r + N) + 2 = (k₁ + N + 1) + (r + 1) by omega, pow_add]
    · rw [tsum_mul_left, tsum_half_pow_succ_one, mul_one, show k₁ + N + 1 = (k₁ + 1) + N by omega, pow_add]
  refine le_trans (Finset.sum_le_sum fun k₁ _ => hterm k₁) ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by positivity) (sum_range_half_pow_succ_le N)

private theorem pair_sqTrunc_sub_tri_le (G : ℕ → ℕ → ℂ) (hG_bd : ∀ k₁ k₂, ‖G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + k₂ + 2))
    (N : ℕ) :
    ‖(∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, G k₁ k₂) -
      (∑ k₁ ∈ Finset.range (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂)‖ ≤ 3 * (1 / 2 : ℝ) ^ N := by
  let sqTrunc : ℂ := ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, G k₁ k₂
  let triSum : ℂ := ∑ k₁ ∈ Finset.range (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂
  have hsplit_2N :
      triSum = (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂) +
        ∑ k₁ ∈ Finset.Ico N (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂ := by
    dsimp [triSum]
    exact (Finset.sum_range_add_sum_Ico (fun k₁ => ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂)
      (by omega : N ≤ 2 * N)).symm
  have hsq_split :
      (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂) - sqTrunc =
        ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), G k₁ k₂ := by
    dsimp [sqTrunc]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    have hk_lt : k₁ < N := Finset.mem_range.mp hk₁
    have hcon := Finset.sum_range_add_sum_Ico (fun k₂ => G k₁ k₂) (by omega : N ≤ 2 * N - k₁)
    rw [← hcon]; ring
  have hsub_eq : triSum - sqTrunc =
      (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), G k₁ k₂) +
        ∑ k₁ ∈ Finset.Ico N (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂ := by
    rw [hsplit_2N, add_sub_right_comm, hsq_split]
  rw [norm_sub_rev]
  change ‖triSum - sqTrunc‖ ≤ 3 * (1 / 2 : ℝ) ^ N
  rw [hsub_eq]
  refine le_trans (norm_add_le _ _) ?_
  have htail1 : ‖∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ N := by
    refine le_trans (norm_sum_le _ _) ?_
    have hrow : ∀ k₁, ‖∑ k₂ ∈ Finset.Ico N (2 * N - k₁), G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + 1) * (1 / 2 : ℝ) ^ N := by
      intro k₁
      refine le_trans (norm_sum_le _ _) ?_
      refine le_trans (Finset.sum_le_sum fun k₂ _ => hG_bd k₁ k₂) ?_
      have hs_ico : ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) ≤
          ∑' r : ℕ, ((1 / 2 : ℝ) ^ (k₁ + N + 1)) * (1 / 2 : ℝ) ^ (r + 1) := by
        by_cases hle : N ≤ 2 * N - k₁
        · have hmap : ∑ k₂ ∈ Finset.Ico N (2 * N - k₁), (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) =
              ∑ r ∈ Finset.range ((2 * N - k₁) - N), ((1 / 2 : ℝ) ^ (k₁ + N + 1)) * (1 / 2 : ℝ) ^ (r + 1) := by
            refine Finset.sum_bij (fun k₂ _ => k₂ - N) ?_ ?_ ?_ ?_
            · intro k₂ hk₂; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk₂; omega)
            · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
            · intro r hr; have := Finset.mem_range.mp hr; exact ⟨r + N, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k₂ hk₂
              have := Finset.mem_Ico.mp hk₂
              rw [← pow_add, show (k₁ + N + 1) + (k₂ - N + 1) = k₁ + k₂ + 2 by omega]
          rw [hmap]
          exact (summable_half_pow_shift ((1 / 2 : ℝ) ^ (k₁ + N + 1)) 1).sum_le_tsum _ (fun _ _ => by positivity)
        · have : Finset.Ico N (2 * N - k₁) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
          rw [this, Finset.sum_empty]
          exact tsum_nonneg fun _ => by positivity
      have htsum_eq : (∑' r : ℕ, ((1 / 2 : ℝ) ^ (k₁ + N + 1)) * (1 / 2 : ℝ) ^ (r + 1)) =
          (1 / 2 : ℝ) ^ (k₁ + 1) * (1 / 2 : ℝ) ^ N := by
        rw [tsum_mul_left, tsum_half_pow_succ_one, mul_one, show k₁ + N + 1 = (k₁ + 1) + N by omega, pow_add]
      exact hs_ico.trans_eq htsum_eq
    refine le_trans (Finset.sum_le_sum fun k₁ _ => hrow k₁) ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) (sum_range_half_pow_succ_le N)
  have htail2 : ‖∑ k₁ ∈ Finset.Ico N (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂‖ ≤ 2 * (1 / 2 : ℝ) ^ N := by
    refine le_trans (norm_sum_le _ _) ?_
    have hrow : ∀ k₁, ‖∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + 1) := by
      intro k₁
      refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun k₂ _ => hG_bd k₁ k₂) ?_)
      have hfac : ∑ k₂ ∈ Finset.range (2 * N - k₁), (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) =
          (1 / 2 : ℝ) ^ (k₁ + 1) * ∑ k₂ ∈ Finset.range (2 * N - k₁), (1 / 2 : ℝ) ^ (k₂ + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [show k₁ + k₂ + 2 = (k₁ + 1) + (k₂ + 1) by omega, pow_add]
      rw [hfac]
      exact mul_le_of_le_one_right (by positivity) (sum_range_half_pow_succ_le (2 * N - k₁))
    refine le_trans (Finset.sum_le_sum fun k₁ _ => hrow k₁) ?_
    have hmap : ∑ k₁ ∈ Finset.Ico N (2 * N), (1 / 2 : ℝ) ^ (k₁ + 1) =
        (1 / 2 : ℝ) ^ N * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + 1) := by
      have hbij : ∑ k₁ ∈ Finset.Ico N (2 * N), (1 / 2 : ℝ) ^ (k₁ + 1) =
          ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + N + 1) := by
        refine Finset.sum_bij (fun k₁ _ => k₁ - N) ?_ ?_ ?_ ?_
        · intro k₁ hk₁; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk₁; omega)
        · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
        · intro r hr; have := Finset.mem_range.mp hr; exact ⟨r + N, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k₁ hk₁; have := Finset.mem_Ico.mp hk₁; rw [Nat.sub_add_cancel this.1]
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show r + N + 1 = N + (r + 1) by omega, pow_add]
    rw [hmap]
    have hle1 : (1 / 2 : ℝ) ^ N * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ N :=
      mul_le_of_le_one_right (by positivity) (sum_range_half_pow_succ_le N)
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
  linarith

private theorem norm_geomExpect_pair_le_diag (F : ℕ → ℕ → ℂ) (hF : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1) :
    ‖geomExpect (fun a₁ => geomExpect (fun a₂ => F a₁ a₂))‖ ≤
      ∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ := by
  let G : ℕ → ℕ → ℂ := fun k₁ k₂ => (1 / 2 : ℂ) ^ (k₁ + k₂ + 2) * F (k₁ + 1) (k₂ + 1)
  have hG_bd : ∀ k₁ k₂, ‖G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) := fun k₁ k₂ => by
    dsimp [G]; rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact mul_le_of_le_one_right (by positivity) (hF _ _)
  have houter_sum : Summable (fun k₁ : ℕ => (1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂)) := by
    refine Summable.of_norm_bounded (g := fun k₁ : ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ (k₁ + 1))
      (summable_half_pow_shift 1 1) fun k₁ => ?_
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_mul]
    exact mul_le_of_le_one_right (by positivity) (geomExpect_norm_le_one _ fun a₂ => hF _ a₂)
  have hRHS_sum : Summable (fun s : ℕ =>
      (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖) := by
    refine Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have htri : ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ ≤ (s + 1 : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      have := Finset.sum_le_sum (s := Finset.range (s + 1)) fun i _ => hF (i + 1) (s + 1 - i)
      simpa using this
    calc
      (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖
          ≤ (1 / 2 : ℝ) ^ (s + 2) * (s + 1 : ℝ) := mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * 1 := by ring
  let sq (N : ℕ) : ℂ := ∑ k₁ ∈ Finset.range N, (1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂)
  have hsq_tend : Filter.Tendsto (fun N : ℕ => ‖sq N‖) Filter.atTop
      (nhds ‖geomExpect (fun a₁ => geomExpect (fun a₂ => F a₁ a₂))‖) :=
    houter_sum.hasSum.tendsto_sum_nat.norm
  have hsq_le : ∀ N : ℕ, ‖sq N‖ ≤
      (∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖) +
        4 * (1 / 2 : ℝ) ^ N := by
    intro N
    let sqTrunc : ℂ := ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, G k₁ k₂
    let triSum : ℂ := ∑ k₁ ∈ Finset.range (2 * N), ∑ k₂ ∈ Finset.range (2 * N - k₁), G k₁ k₂
    have h1 := pair_sq_sub_sqTrunc_le F hF N
    have h2 := pair_sqTrunc_sub_tri_le G hG_bd N
    have h3 : ‖triSum‖ ≤
        ∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ := by
      have htri_eq : triSum = ∑ s ∈ Finset.range (2 * N), ∑ i ∈ Finset.range (s + 1), G i (s - i) :=
        (sum_diag_eq_tri (2 * N) G).symm
      rw [htri_eq]
      refine le_trans (norm_sum_le _ _) ?_
      have hterm_s : ∀ s : ℕ, ‖∑ i ∈ Finset.range (s + 1), G i (s - i)‖ =
          (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ := by
        intro s
        have hfac_s : ∑ i ∈ Finset.range (s + 1), G i (s - i) =
            (1 / 2 : ℂ) ^ (s + 2) * ∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_lt : i < s + 1 := Finset.mem_range.mp hi
          dsimp [G]
          rw [show i + (s - i) + 2 = s + 2 by omega, show s - i + 1 = s + 1 - i by omega]
        rw [hfac_s, norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      simp_rw [hterm_s]
      exact hRHS_sum.sum_le_tsum (Finset.range (2 * N)) (fun _ _ => by positivity)
    have hnorm_sq_tri : ‖sq N‖ ≤ ‖sq N - sqTrunc‖ + ‖sqTrunc - triSum‖ + ‖triSum‖ := by
      calc
        ‖sq N‖ = ‖(sq N - sqTrunc) + ((sqTrunc - triSum) + triSum)‖ := by ring_nf
        _ ≤ ‖sq N - sqTrunc‖ + ‖(sqTrunc - triSum) + triSum‖ := norm_add_le _ _
        _ ≤ ‖sq N - sqTrunc‖ + (‖sqTrunc - triSum‖ + ‖triSum‖) := add_le_add le_rfl (norm_add_le _ _)
        _ = ‖sq N - sqTrunc‖ + ‖sqTrunc - triSum‖ + ‖triSum‖ := by ring
    change ‖sq N - sqTrunc‖ ≤ (1 / 2 : ℝ) ^ N at h1
    change ‖sqTrunc - triSum‖ ≤ 3 * (1 / 2 : ℝ) ^ N at h2
    linarith
  have hRHS_tend : Filter.Tendsto (fun N : ℕ =>
      (∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖) +
        4 * (1 / 2 : ℝ) ^ N)
      Filter.atTop (nhds (∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖)) := by
    have h0 : Filter.Tendsto (fun N : ℕ => 4 * (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (4 : ℝ)
    simpa using tendsto_const_nhds.add h0
  exact le_of_tendsto_of_tendsto hsq_tend hRHS_tend (Filter.Eventually.of_forall hsq_le)

/-- Pair-average contraction factor at level `k` (`k ≤ n`) for pair sum `c = a₁ + a₂ ≥ 2`. -/
def geomPairFactor (n k L c : ℕ) (ξ : ZMod (3 ^ n)) : ℝ :=
  if c < 2 then 1 else
    if hk : k ≤ n then
      ((c - 1 : ℝ)⁻¹) *
        ‖∑ i ∈ Finset.range (c - 1),
          stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + i + 1)))‖
    else 1

theorem geomPairFactor_nonneg (n k L c : ℕ) (ξ : ZMod (3 ^ n)) :
    0 ≤ geomPairFactor n k L c ξ := by
  unfold geomPairFactor
  split_ifs with hc hk
  · norm_num
  · have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.le_of_not_lt hc
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (norm_nonneg _)
  · norm_num

theorem geomPairFactor_le_one (n k L c : ℕ) (ξ : ZMod (3 ^ n)) :
    geomPairFactor n k L c ξ ≤ 1 := by
  unfold geomPairFactor
  split_ifs with hc hk
  · exact le_rfl
  · have hc2 : 2 ≤ c := Nat.le_of_not_lt hc
    have hcr : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
    have hpos : (0 : ℝ) < (c : ℝ) - 1 := by linarith
    have hsum : ‖∑ i ∈ Finset.range (c - 1),
        stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + i + 1)))‖ ≤ (c : ℝ) - 1 := by
      refine le_trans (norm_sum_le _ _) ?_
      have h1 : ∑ i ∈ Finset.range (c - 1),
          ‖stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + i + 1)))‖ = (c : ℝ) - 1 := by
        simp [norm_stdChar, Nat.cast_sub (by omega : 1 ≤ c)]
      exact le_of_eq h1
    rw [inv_mul_le_one₀ hpos]
    exact hsum
  · exact le_rfl

/-- **White-Step `c = 3` Contraction (`geomPairFactor_white_three_le`):**
    whenever `13 ≤ k ≤ n` and `(n, k, L + 2)` is WHITE (`¬ isBlack n k (L + 2) ξ`),
    `geomPairFactor n k L 3 ξ ≤ whiteRho`. -/
theorem geomPairFactor_white_three_le {n k L : ℕ} (_hk13 : 13 ≤ k) (hk : k ≤ n) (ξ : ZMod (3 ^ n))
    (hwhite : (3 : ℤ) ^ (k - 12) ≤
      |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 2)))|) :
    geomPairFactor n k L 3 ξ ≤ whiteRho := by
  unfold geomPairFactor
  rw [if_neg (by omega), dif_pos hk]
  have hsum2 : (∑ i ∈ Finset.range (3 - 1),
      stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + i + 1)))) =
      stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 0 + 1))) +
        stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 1 + 1))) := by
    rw [show (3 : ℕ) - 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsum2, show ((3 : ℕ) : ℝ) - 1 = (2 : ℝ) by norm_num]
  have hdiff_sub : projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 0 + 1)) -
      projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 1 + 1)) =
      projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 2)) := by
    rw [← map_sub]
    congr 1
    rw [add_zero, show L + 1 + 1 = L + 2 by omega]
    calc
      ξ * (halfMod3Pow n) ^ (L + 1) - ξ * (halfMod3Pow n) ^ (L + 2)
          = ξ * (halfMod3Pow n) ^ L * (halfMod3Pow n - (halfMod3Pow n) ^ 2) := by
            rw [pow_add, pow_add, pow_one]; ring
      _ = ξ * (halfMod3Pow n) ^ L * (halfMod3Pow n) ^ 2 := by rw [halfMod3Pow_sub_sq]
      _ = ξ * (halfMod3Pow n) ^ (L + 2) := by rw [pow_add, mul_assoc]
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have hpow3 : ((3 ^ k : ℕ) : ℝ) ≤
      (3 ^ 12 : ℝ) * ((|symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 2)))| : ℤ) : ℝ) := by
    have h1 : ((3 ^ k : ℕ) : ℝ) = (3 ^ 12 : ℝ) * (3 : ℝ) ^ (k - 12) := by
      push_cast
      rw [← pow_add, show 12 + (k - 12) = k by omega]
    have h2 : (3 : ℝ) ^ (k - 12) ≤ ((|symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 2)))| : ℤ) : ℝ) := by
      exact_mod_cast hwhite
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) 12]
  rw [← hdiff_sub] at hpow3
  have hnorm_add := stdChar_mod_sub_eq_norm_add_le
    (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 0 + 1)))
    (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 1 + 1)))
    hpow3
  calc
    (2 : ℝ)⁻¹ * ‖stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 0 + 1))) +
        stdChar (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (L + 1 + 1)))‖
        ≤ (2 : ℝ)⁻¹ * (2 * whiteRho) := mul_le_mul_of_nonneg_left hnorm_add (by norm_num)
    _ = whiteRho := by ring

private theorem stdChar_mul_three_pow {n t : ℕ} (ht : t ≤ n) (z : ZMod (3 ^ n)) :
    stdChar (3 ^ n) ((3 : ZMod (3 ^ n)) ^ t * z) =
      stdChar (3 ^ (n - t)) (projMod3Pow n (n - t) (Nat.sub_le n t) z) := by
  have : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
  have : NeZero (3 ^ (n - t)) := ⟨pow_ne_zero (n - t) (by norm_num)⟩
  have hleft : ((3 : ZMod (3 ^ n)) ^ t * z) = ((3 ^ t * z.val : ℕ) : ZMod (3 ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    push_cast; rfl
  have hright : projMod3Pow n (n - t) (Nat.sub_le n t) z = (z.val : ZMod (3 ^ (n - t))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    exact map_natCast _ _
  rw [hleft, hright, stdChar_natCast_eq_pow, pow_mul, stdChar_natCast_eq_pow]
  congr 1
  rw [← Complex.exp_nat_mul]
  congr 1
  have h3nt : ((3 ^ (n - t) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero (n - t) (by omega))
  have h3_split : ((3 ^ n : ℕ) : ℂ) = ((3 ^ t : ℕ) : ℂ) * ((3 ^ (n - t) : ℕ) : ℂ) := by
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' ht]
  rw [h3_split]
  field_simp [h3nt]

/-- Number of genuine white points `isWhite n (n - (t + 2 * j)) (L + C_j + 2) ξ` (`13 ≤ k`) along `cs`. -/
def whiteCount (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℕ
  | [] => 0
  | c :: cs =>
    (if isWhite n (n - t) (L + 2) ξ then 1 else 0) + whiteCount n (t + 2) (L + c) ξ cs

private theorem whiteCount_cons (n t L : ℕ) (ξ : ZMod (3 ^ n)) (c : ℕ) (cs : List ℕ) :
    whiteCount n t L ξ (c :: cs) =
      (if isWhite n (n - t) (L + 2) ξ then 1 else 0) + whiteCount n (t + 2) (L + c) ξ cs := rfl

theorem whiteCount_le_length (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    whiteCount n t L ξ cs ≤ cs.length := by
  induction cs generalizing t L with
  | nil => simp [whiteCount]
  | cons c cs ih =>
    simp only [whiteCount, List.length_cons]
    have := ih (t + 2) (L + c)
    split_ifs <;> omega

private theorem geomTupleExpect_norm_le_one (k : ℕ) (G : List ℕ → ℂ) (hG : ∀ l, l.length = k → ‖G l‖ ≤ 1) :
    ‖geomTupleExpect k G‖ ≤ 1 := by
  induction k generalizing G with
  | zero => exact hG [] rfl
  | succ k ihk =>
    simp only [geomTupleExpect, geomExpect]
    have hsub : ∀ r : ℕ, ‖geomTupleExpect k (fun l => G ((r + 1) :: l))‖ ≤ 1 :=
      fun r => ihk _ fun l hl => hG _ (by simp [hl])
    have hsn : Summable (fun r : ℕ => ‖(1 / 2 : ℂ) ^ (r + 1) * geomTupleExpect k (fun l => G ((r + 1) :: l))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) (summable_half_pow_shift 1 1)
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_mul]
      exact mul_le_of_le_one_right (by positivity) (hsub r)
    refine le_trans (norm_tsum_le_tsum_norm hsn) ?_
    have hts := hsn.tsum_le_tsum (fun r => by
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_mul]
      exact mul_le_of_le_one_right (by positivity) (hsub r)) (summable_half_pow_shift 1 1)
    have h1 : (∑' r : ℕ, (1 : ℝ) * (1 / 2 : ℝ) ^ (r + 1)) = 1 := by simpa [one_mul] using tsum_half_pow_succ_one
    exact hts.trans_eq h1

private theorem norm_syracIterShiftChar_le_one (n t L len : ℕ) (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftChar n t L len ξ‖ ≤ 1 :=
  geomTupleExpect_norm_le_one len _ fun _ _ => le_of_eq (norm_stdChar _ _)

private theorem tsum_diag_pair_const (C : ℝ) :
    (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * C) = C := by
  have h := geomPairExpect_mul_left C (fun _ => 1)
  rw [geomPairExpect_const_one, mul_one] at h
  exact h

private theorem syracIterShiftChar_pair_le_expect (n t L m rem : ℕ) (ht : t ≤ n) (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftChar n t L (2 * (m + 1) + rem) ξ‖ ≤
      geomPairExpect (fun c => geomPairFactor n (n - t) L c ξ *
        ‖syracIterShiftChar n (t + 2) (L + c) (2 * m + rem) ξ‖) := by
  let F : ℕ → ℕ → ℂ := fun a₁ a₂ =>
    stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + a₁)) *
      stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ (t + 1) * (halfMod3Pow n) ^ (L + a₁ + a₂)) *
        syracIterShiftChar n (t + 2) (L + a₁ + a₂) (2 * m + rem) ξ
  have hdecomp :
      syracIterShiftChar n t L (2 * (m + 1) + rem) ξ =
        geomExpect (fun a₁ => geomExpect (fun a₂ => F a₁ a₂)) := by
    unfold syracIterShiftChar
    rw [show 2 * (m + 1) + rem = ((2 * m + rem) + 1) + 1 by omega]
    simp only [geomTupleExpect]
    congr 1; funext a₁; congr 1; funext a₂
    have hcongr :
        geomTupleExpect (2 * m + rem) (fun l =>
          stdChar (3 ^ n) (ξ * 3 ^ t * (halfMod3Pow n) ^ L *
            syracIterOffset (halfMod3Pow n) (a₁ :: a₂ :: l))) =
        geomTupleExpect (2 * m + rem) (fun l =>
          (stdChar (3 ^ n) (ξ * 3 ^ t * (halfMod3Pow n) ^ (L + a₁)) *
            stdChar (3 ^ n) (ξ * 3 ^ (t + 1) * (halfMod3Pow n) ^ (L + a₁ + a₂))) *
            stdChar (3 ^ n) (ξ * 3 ^ (t + 2) * (halfMod3Pow n) ^ (L + a₁ + a₂) *
              syracIterOffset (halfMod3Pow n) l)) := by
      refine geomTupleExpect_congr_len (2 * m + rem) _ _ fun l _ => ?_
      have : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
      rw [← stdChar_add, ← stdChar_add]
      congr 1
      simp only [syracIterOffset_cons, pow_add, pow_succ]
      ring
    rw [hcongr, geomTupleExpect_mul_left, mul_assoc]
    dsimp only [F, syracIterShiftChar]
    ring
  have hF_bd : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1 := by
    intro a₁ a₂
    dsimp [F]
    rw [norm_mul, norm_mul, norm_stdChar, norm_stdChar, one_mul, one_mul]
    exact norm_syracIterShiftChar_le_one n (t + 2) (L + a₁ + a₂) (2 * m + rem) ξ
  have hpair_bd := norm_geomExpect_pair_le_diag F hF_bd
  rw [← hdecomp] at hpair_bd
  have hterm_s : ∀ s : ℕ,
      (1 / 2 : ℝ) ^ (s + 2) * ‖∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i)‖ =
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
          (geomPairFactor n (n - t) L (s + 2) ξ *
            ‖syracIterShiftChar n (t + 2) (L + (s + 2)) (2 * m + rem) ξ‖) := by
    intro s
    have hsum_eq : ∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i) =
        (stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ (t + 1) * (halfMod3Pow n) ^ (L + (s + 2))) *
          syracIterShiftChar n (t + 2) (L + (s + 2)) (2 * m + rem) ξ) *
          ∑ i ∈ Finset.range (s + 1),
            stdChar (3 ^ (n - t)) (projMod3Pow n (n - t) (Nat.sub_le n t) (ξ * (halfMod3Pow n) ^ (L + i + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < s + 1 := Finset.mem_range.mp hi
      have hsum_i : L + (i + 1) + (s + 1 - i) = L + (s + 2) := by omega
      have hst : stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + (i + 1))) =
          stdChar (3 ^ (n - t)) (projMod3Pow n (n - t) (Nat.sub_le n t) (ξ * (halfMod3Pow n) ^ (L + i + 1))) := by
        rw [show ξ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + (i + 1)) =
          (3 : ZMod (3 ^ n)) ^ t * (ξ * (halfMod3Pow n) ^ (L + i + 1)) by rw [add_assoc]; ring]
        exact stdChar_mul_three_pow ht _
      dsimp [F]
      rw [hsum_i, hst]
      ring
    rw [hsum_eq, norm_mul, norm_mul, norm_stdChar, one_mul]
    have hk_le : n - t ≤ n := Nat.sub_le n t
    have hgf : geomPairFactor n (n - t) L (s + 2) ξ =
        ((s + 1 : ℝ)⁻¹) * ‖∑ i ∈ Finset.range (s + 1),
          stdChar (3 ^ (n - t)) (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + i + 1)))‖ := by
      unfold geomPairFactor
      rw [if_neg (by omega), dif_pos hk_le]
      rw [show ((s + 2 : ℕ) : ℝ) - 1 = (s : ℝ) + 1 by push_cast; ring, show s + 2 - 1 = s + 1 by omega]
    rw [hgf]
    have hs1_ne : (s + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hs1_ne]
  refine hpair_bd.trans_eq ?_
  unfold geomPairExpect
  congr 1; funext s; exact hterm_s s

private theorem geomPairExpect_white_step_aux {n k L R' : ℕ} (hk_le : k ≤ n) (hk13 : 13 ≤ k)
    (ξ : ZMod (3 ^ n))
    (hwhite : (3 : ℤ) ^ (k - 12) ≤
      |symRep (3 ^ k) (projMod3Pow n k hk_le (ξ * (halfMod3Pow n) ^ (L + 2)))|)
    (rest ind : ℕ → ℝ)
    (hrest_bd : ∀ c, 2 ≤ c → 0 ≤ rest c ∧ rest c ≤ 1)
    (hind_bd : ∀ c, 2 ≤ c → 0 ≤ ind c ∧ ind c ≤ 1)
    (hrec : ∀ s : ℕ, rest (s + 2) ≤ whiteBeta ^ R' + ind (s + 2)) :
    geomPairExpect (fun c => geomPairFactor n k L c ξ * rest c) ≤
      whiteBeta ^ (R' + 1) + geomPairExpect ind := by
  have hrho_le1 : whiteRho ≤ 1 := whiteRho_pos_lt_one.2.le
  have hrho_nn : 0 ≤ whiteRho := whiteRho_pos_lt_one.1.le
  let wFactor : ℕ → ℝ := fun c => if c = 3 then whiteRho else 1
  have hsum_geom : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
      (geomPairFactor n k L (s + 2) ξ * rest (s + 2))) := by
    refine Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => ?_)
    have hgf0 := geomPairFactor_nonneg n k L (s + 2) ξ
    have hgf1 := geomPairFactor_le_one n k L (s + 2) ξ
    have hr := hrest_bd (s + 2) (by omega)
    have h1 : geomPairFactor n k L (s + 2) ξ * rest (s + 2) ≤ 1 :=
      le_trans (mul_le_of_le_one_left hr.1 hgf1) hr.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (mul_nonneg hgf0 hr.1)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hstep_le : ∀ s : ℕ,
      geomPairFactor n k L (s + 2) ξ * rest (s + 2) ≤ wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2) := by
    intro s
    have hwf : geomPairFactor n k L (s + 2) ξ ≤ wFactor (s + 2) := by
      dsimp [wFactor]
      split_ifs with h3
      · have hs1 : s = 1 := by omega
        subst hs1
        exact geomPairFactor_white_three_le hk13 hk_le ξ hwhite
      · exact geomPairFactor_le_one _ _ _ _ _
    have hwf1 : wFactor (s + 2) ≤ 1 := by dsimp [wFactor]; split_ifs <;> [exact hrho_le1; exact le_rfl]
    have hwf0 : 0 ≤ wFactor (s + 2) := by dsimp [wFactor]; split_ifs <;> [exact hrho_nn; norm_num]
    have hind0 := (hind_bd (s + 2) (by omega)).1
    have hrest0 := (hrest_bd (s + 2) (by omega)).1
    calc
      geomPairFactor n k L (s + 2) ξ * rest (s + 2)
          ≤ wFactor (s + 2) * rest (s + 2) := mul_le_mul_of_nonneg_right hwf hrest0
      _ ≤ wFactor (s + 2) * (whiteBeta ^ R' + ind (s + 2)) := mul_le_mul_of_nonneg_left (hrec s) hwf0
      _ = wFactor (s + 2) * whiteBeta ^ R' + wFactor (s + 2) * ind (s + 2) := by ring
      _ ≤ wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2) :=
        add_le_add le_rfl (mul_le_of_le_one_left hind0 hwf1)
  have ha_sum : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R')) :=
    Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights (whiteBeta ^ R'))
      (Filter.Eventually.of_forall fun s => by
        have hwf0 : 0 ≤ wFactor (s + 2) := by dsimp [wFactor]; split_ifs <;> [exact hrho_nn; norm_num]
        have hwf1 : wFactor (s + 2) ≤ 1 := by dsimp [wFactor]; split_ifs <;> [exact hrho_le1; exact le_rfl]
        have hbp : 0 ≤ whiteBeta ^ R' := pow_nonneg whiteBeta_pos_lt_one.1.le R'
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (mul_nonneg hwf0 hbp)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hbp hwf1) (by positivity))
  have hb_sum : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2)) :=
    Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => by
        have hi := hind_bd (s + 2) (by omega)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hi.1]
        exact mul_le_mul_of_nonneg_left hi.2 (by positivity))
  have hadd_fn :
      (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2))) =
        fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R') +
          ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2) := by
    funext s; ring
  have hab_sum : Summable (fun s : ℕ =>
      ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2))) :=
    hadd_fn ▸ ha_sum.add hb_sum
  have hts := hsum_geom.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (hstep_le s) (by positivity)) hab_sum
  have hfirst : (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R')) =
      whiteBeta ^ (R' + 1) := by
    have hs_1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * whiteBeta ^ R') :=
      summable_diag_pair_weights _
    have hsub_eq :
        (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R')) =
          fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * whiteBeta ^ R' -
            if s = 1 then (1 / 4 : ℝ) * ((1 - whiteRho) * whiteBeta ^ R') else 0 := by
      funext s
      by_cases hs1 : s = 1
      · subst hs1; simp [wFactor]; ring
      · have hs3 : s + 2 ≠ 3 := by omega
        simp [wFactor, hs1, hs3]
    rw [hsub_eq]
    have hs_ite : Summable (fun s : ℕ => if s = 1 then (1 / 4 : ℝ) * ((1 - whiteRho) * whiteBeta ^ R') else 0) :=
      summable_of_ne_finset_zero (s := {1}) fun b hb => by
        rw [if_neg fun h => hb (Finset.mem_singleton.mpr h)]
    rw [hs_1.tsum_sub hs_ite, tsum_diag_pair_const (whiteBeta ^ R'), tsum_ite_eq 1 _, pow_succ' whiteBeta R']
    unfold whiteBeta; ring
  have hmul_rhs :
      (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R' + ind (s + 2))) =
        (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (wFactor (s + 2) * whiteBeta ^ R')) +
          geomPairExpect ind := by
    rw [hadd_fn, ha_sum.tsum_add hb_sum]
    rfl
  exact hts.trans_eq (hmul_rhs.trans (by rw [hfirst]))

private theorem geomPairExpect_nonwhite_step_aux {n k L R' : ℕ} (ξ : ZMod (3 ^ n))
    (rest ind : ℕ → ℝ)
    (hrest_bd : ∀ c, 2 ≤ c → 0 ≤ rest c ∧ rest c ≤ 1)
    (hind_bd : ∀ c, 2 ≤ c → 0 ≤ ind c ∧ ind c ≤ 1)
    (hrec : ∀ s : ℕ, rest (s + 2) ≤ whiteBeta ^ (R' + 1) + ind (s + 2)) :
    geomPairExpect (fun c => geomPairFactor n k L c ξ * rest c) ≤
      whiteBeta ^ (R' + 1) + geomPairExpect ind := by
  have hsum_geom : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
      (geomPairFactor n k L (s + 2) ξ * rest (s + 2))) := by
    refine Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => ?_)
    have hgf0 := geomPairFactor_nonneg n k L (s + 2) ξ
    have hgf1 := geomPairFactor_le_one n k L (s + 2) ξ
    have hr := hrest_bd (s + 2) (by omega)
    have h1 : geomPairFactor n k L (s + 2) ξ * rest (s + 2) ≤ 1 :=
      le_trans (mul_le_of_le_one_left hr.1 hgf1) hr.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (mul_nonneg hgf0 hr.1)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hstep_le : ∀ s : ℕ,
      geomPairFactor n k L (s + 2) ξ * rest (s + 2) ≤ whiteBeta ^ (R' + 1) + ind (s + 2) := fun s =>
    le_trans (mul_le_of_le_one_left (hrest_bd (s + 2) (by omega)).1 (geomPairFactor_le_one _ _ _ _ _)) (hrec s)
  have ha : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * whiteBeta ^ (R' + 1)) :=
    summable_diag_pair_weights _
  have hb : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2)) :=
    Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
      (Filter.Eventually.of_forall fun s => by
        have hi := hind_bd (s + 2) (by omega)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hi.1]
        exact mul_le_mul_of_nonneg_left hi.2 (by positivity))
  have hadd_fn : (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (whiteBeta ^ (R' + 1) + ind (s + 2))) =
      fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * whiteBeta ^ (R' + 1) +
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ind (s + 2) := by
    funext s; ring
  have hab : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (whiteBeta ^ (R' + 1) + ind (s + 2))) :=
    hadd_fn ▸ ha.add hb
  have hts := hsum_geom.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (hstep_le s) (by positivity)) hab
  have hsplit_rhs :
      (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (whiteBeta ^ (R' + 1) + ind (s + 2))) =
        whiteBeta ^ (R' + 1) + geomPairExpect ind := by
    rw [hadd_fn, ha.tsum_add hb, tsum_diag_pair_const (whiteBeta ^ (R' + 1))]
    rfl
  exact hts.trans_eq hsplit_rhs

/-- **Renewal Supermartingale Reduction (`norm_syracIterChar_shift_le_pair_expect`):**
    reduces `‖syracIterShiftChar n t L (2 * m + rem) ξ‖` directly to `whiteBeta^R + ℙ(whiteCount < R)`. -/
theorem norm_syracIterChar_shift_le_pair_expect (n t L m rem R : ℕ) (htm : t + 2 * m ≤ n)
    (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftChar n t L (2 * m + rem) ξ‖ ≤
      whiteBeta ^ R +
        geomPairTupleExpect m (fun cs => if whiteCount n t L ξ cs < R then 1 else 0) := by
  induction m generalizing t L R with
  | zero =>
    have hbd1 : ‖syracIterShiftChar n t L (2 * 0 + rem) ξ‖ ≤ 1 :=
      norm_syracIterShiftChar_le_one n t L (2 * 0 + rem) ξ
    cases R with
    | zero =>
      simp only [pow_zero]
      have h0 : 0 ≤ geomPairTupleExpect 0 (fun cs => if whiteCount n t L ξ cs < 0 then 1 else 0) :=
        geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
      linarith
    | succ R' =>
      simp only [geomPairTupleExpect, whiteCount, Nat.zero_lt_succ, ↓reduceIte]
      have h0 : 0 ≤ whiteBeta ^ (R' + 1) := pow_nonneg whiteBeta_pos_lt_one.1.le _
      linarith
  | succ m ih =>
    cases R with
    | zero =>
      simp only [pow_zero]
      have hbd1 : ‖syracIterShiftChar n t L (2 * (m + 1) + rem) ξ‖ ≤ 1 :=
        norm_syracIterShiftChar_le_one n t L (2 * (m + 1) + rem) ξ
      have h0 : 0 ≤ geomPairTupleExpect (m + 1) (fun cs => if whiteCount n t L ξ cs < 0 then 1 else 0) :=
        geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
      linarith
    | succ R' =>
      have hpair := syracIterShiftChar_pair_le_expect n t L m rem (by omega) ξ
      let rest : ℕ → ℝ := fun c => ‖syracIterShiftChar n (t + 2) (L + c) (2 * m + rem) ξ‖
      let ind : ℕ → ℝ := fun c => geomPairTupleExpect m (fun cs => if whiteCount n t L ξ (c :: cs) < R' + 1 then 1 else 0)
      have hrest_bd : ∀ c, 2 ≤ c → 0 ≤ rest c ∧ rest c ≤ 1 := fun c _ =>
        ⟨norm_nonneg _, norm_syracIterShiftChar_le_one n (t + 2) (L + c) (2 * m + rem) ξ⟩
      have hind_bd : ∀ c, 2 ≤ c → 0 ≤ ind c ∧ ind c ≤ 1 := fun c _ =>
        ⟨geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num,
         geomPairTupleExpect_le_const m 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> constructor <;> norm_num⟩
      change ‖syracIterShiftChar n t L (2 * (m + 1) + rem) ξ‖ ≤ geomPairExpect (fun c => geomPairFactor n (n - t) L c ξ * rest c) at hpair
      change ‖syracIterShiftChar n t L (2 * (m + 1) + rem) ξ‖ ≤ whiteBeta ^ (R' + 1) + geomPairExpect ind
      by_cases hw : isWhite n (n - t) (L + 2) ξ
      · rcases hw with ⟨hk_le, hk13, hwhite⟩
        refine le_trans hpair (geomPairExpect_white_step_aux hk_le hk13 ξ hwhite rest ind hrest_bd hind_bd fun s => ?_)
        have hrec := ih (t + 2) (L + (s + 2)) R' (by omega)
        have hwc : ∀ cs : List ℕ,
            (if whiteCount n (t + 2) (L + (s + 2)) ξ cs < R' then (1 : ℝ) else 0) =
              (if whiteCount n t L ξ ((s + 2) :: cs) < R' + 1 then (1 : ℝ) else 0) := by
          intro cs
          have hwt : isWhite n (n - t) (L + 2) ξ := ⟨hk_le, hk13, hwhite⟩
          have hwc_eq : whiteCount n t L ξ ((s + 2) :: cs) = 1 + whiteCount n (t + 2) (L + (s + 2)) ξ cs := by
            rw [whiteCount_cons, if_pos hwt]
          rw [hwc_eq]
          by_cases hc : whiteCount n (t + 2) (L + (s + 2)) ξ cs < R'
          · rw [if_pos hc, if_pos (by omega)]
          · rw [if_neg hc, if_neg (by omega)]
        have hcongr : geomPairTupleExpect m (fun cs => if whiteCount n (t + 2) (L + (s + 2)) ξ cs < R' then (1 : ℝ) else 0) =
            ind (s + 2) := by
          dsimp [ind]; simp_rw [hwc]
        rwa [hcongr] at hrec
      · refine le_trans hpair (geomPairExpect_nonwhite_step_aux ξ rest ind hrest_bd hind_bd fun s => ?_)
        have hrec := ih (t + 2) (L + (s + 2)) (R' + 1) (by omega)
        have hwc : ∀ cs : List ℕ,
            (if whiteCount n (t + 2) (L + (s + 2)) ξ cs < R' + 1 then (1 : ℝ) else 0) =
              (if whiteCount n t L ξ ((s + 2) :: cs) < R' + 1 then (1 : ℝ) else 0) := by
          intro cs
          have hwc_eq : whiteCount n t L ξ ((s + 2) :: cs) = whiteCount n (t + 2) (L + (s + 2)) ξ cs := by
            rw [whiteCount_cons, if_neg hw, zero_add]
          rw [hwc_eq]
        have hcongr : geomPairTupleExpect m (fun cs => if whiteCount n (t + 2) (L + (s + 2)) ξ cs < R' + 1 then (1 : ℝ) else 0) =
            ind (s + 2) := by
          dsimp [ind]; simp_rw [hwc]
        rwa [hcongr] at hrec

/-! ## 3. Central-Binomial Anti-Concentration, Variance (`4 * t`) & `c ≥ 20` Tail -/

private theorem add_one_mul_choose_eq (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => exact by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ (n + 1) (k + 1), mul_add]
      have h1 : (k + 1 + 1) * Nat.choose (n + 1) (k + 1) =
          (n + 1) * Nat.choose n k + Nat.choose (n + 1) (k + 1) := by
        have := ih k; linarith
      have h2 := ih (k + 1)
      have h3 : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      nlinarith

private theorem central_binom_succ_mul (M : ℕ) :
    (M + 1) * Nat.choose (2 * M + 2) (M + 1) = 2 * (2 * M + 1) * Nat.choose (2 * M) M := by
  have h1 : Nat.choose (2 * M + 2) (M + 1) =
      Nat.choose (2 * M + 1) M + Nat.choose (2 * M + 1) (M + 1) :=
    Nat.choose_succ_succ (2 * M + 1) M
  have hsym : Nat.choose (2 * M + 1) (M + 1) = Nat.choose (2 * M + 1) M := by
    rw [← Nat.choose_symm (show M + 1 ≤ 2 * M + 1 by omega), show 2 * M + 1 - (M + 1) = M by omega]
  have h2 := add_one_mul_choose_eq (2 * M) M
  rw [h1, hsym]
  calc
    (M + 1) * (Nat.choose (2 * M + 1) M + Nat.choose (2 * M + 1) M)
        = 2 * ((M + 1) * Nat.choose (2 * M + 1) (M + 1)) := by rw [hsym]; ring
    _ = 2 * ((2 * M + 1) * Nat.choose (2 * M) M) := by rw [h2]
    _ = 2 * (2 * M + 1) * Nat.choose (2 * M) M := by ring

/-- **Central Binomial Bound:** `(C(2M, M))^2 * (2M + 1) ≤ 16^M` for all `M : ℕ`. -/
theorem centralBinom_sq_mul_le (M : ℕ) :
    Nat.choose (2 * M) M ^ 2 * (2 * M + 1) ≤ 16 ^ M := by
  induction M with
  | zero => decide
  | succ M ih =>
    have hmul : (M + 1) ^ 2 * (Nat.choose (2 * (M + 1)) (M + 1) ^ 2 * (2 * (M + 1) + 1)) =
        (4 * (2 * M + 1) * (2 * M + 3)) * (Nat.choose (2 * M) M ^ 2 * (2 * M + 1)) := by
      have hc := central_binom_succ_mul M
      rw [show 2 * (M + 1) = 2 * M + 2 by omega]
      calc
        (M + 1) ^ 2 * (Nat.choose (2 * M + 2) (M + 1) ^ 2 * (2 * (M + 1) + 1))
            = ((M + 1) * Nat.choose (2 * M + 2) (M + 1)) ^ 2 * (2 * M + 3) := by ring
        _ = (2 * (2 * M + 1) * Nat.choose (2 * M) M) ^ 2 * (2 * M + 3) := by rw [hc]
        _ = (4 * (2 * M + 1) * (2 * M + 3)) * (Nat.choose (2 * M) M ^ 2 * (2 * M + 1)) := by ring
    have hpoly : 4 * (2 * M + 1) * (2 * M + 3) ≤ 16 * (M + 1) ^ 2 := by nlinarith
    have hle : (M + 1) ^ 2 * (Nat.choose (2 * (M + 1)) (M + 1) ^ 2 * (2 * (M + 1) + 1)) ≤
        (M + 1) ^ 2 * 16 ^ (M + 1) := by
      rw [hmul, pow_succ 16 M]
      calc
        (4 * (2 * M + 1) * (2 * M + 3)) * (Nat.choose (2 * M) M ^ 2 * (2 * M + 1))
            ≤ (16 * (M + 1) ^ 2) * (Nat.choose (2 * M) M ^ 2 * (2 * M + 1)) :=
              Nat.mul_le_mul_right _ hpoly
        _ ≤ (16 * (M + 1) ^ 2) * 16 ^ M := Nat.mul_le_mul_left _ ih
        _ = (M + 1) ^ 2 * (16 ^ M * 16) := by ring
    exact Nat.le_of_mul_le_mul_left hle (by positivity)

private theorem sum_range_choose_hockey (M K : ℕ) :
    ∑ u ∈ Finset.range (M + 1), Nat.choose (u + K) K = Nat.choose (M + K + 1) (K + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show M + 1 + K + 1 = (M + K + 1) + 1 by omega, show M + 1 + K = M + K + 1 by omega,
      Nat.choose_succ_succ (M + K + 1) K, add_comm]

private theorem sum_range_succ_mul_choose (M K : ℕ) (hK : 1 ≤ K) :
    ∑ s ∈ Finset.range (M + 1), (s + 1) * Nat.choose (M - s + (K - 1)) (K - 1) =
      Nat.choose (M + K + 1) (K + 1) := by
  induction M with
  | zero =>
    simp only [Finset.sum_range_one, Nat.sub_zero, one_mul, Nat.zero_add]
    have h1 : K = (K - 1) + 1 := (Nat.sub_add_cancel hK).symm
    conv_rhs => rw [h1]
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ']
    have hsplit : ∑ s ∈ Finset.range (M + 1),
        (s + 1 + 1) * Nat.choose (M + 1 - (s + 1) + (K - 1)) (K - 1) =
        (∑ s ∈ Finset.range (M + 1), (s + 1) * Nat.choose (M - s + (K - 1)) (K - 1)) +
          ∑ s ∈ Finset.range (M + 1), Nat.choose (M - s + (K - 1)) (K - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show M + 1 - (s + 1) = M - s by omega]
      ring
    rw [hsplit, ih, Nat.sub_zero, Nat.zero_add, one_mul]
    have hrev : (∑ s ∈ Finset.range (M + 1), Nat.choose (M - s + (K - 1)) (K - 1)) +
        Nat.choose (M + 1 + (K - 1)) (K - 1) =
        ∑ u ∈ Finset.range (M + 2), Nat.choose (u + (K - 1)) (K - 1) := by
      have hflip : ∑ s ∈ Finset.range (M + 1), Nat.choose (M - s + (K - 1)) (K - 1) =
          ∑ u ∈ Finset.range (M + 1), Nat.choose (u + (K - 1)) (K - 1) := by
        refine Finset.sum_bij (fun s _ => M - s) ?_ ?_ ?_ ?_
        · intro s hs; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega)
        · intro a ha b hb h; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
        · intro u hu; have := Finset.mem_range.mp hu; exact ⟨M - u, Finset.mem_range.mpr (by omega), by omega⟩
        · intro s _; rfl
      rw [hflip]
      conv_rhs => rw [show M + 2 = (M + 1) + 1 by omega, Finset.sum_range_succ]
    have hhk := sum_range_choose_hockey (M + 1) (K - 1)
    rw [show M + 1 + (K - 1) + 1 = M + K + 1 by omega, show K - 1 + 1 = K by omega] at hhk
    calc
      Nat.choose (M + K + 1) (K + 1) +
          ∑ s ∈ Finset.range (M + 1), Nat.choose (M - s + (K - 1)) (K - 1) +
          Nat.choose (M + 1 + (K - 1)) (K - 1)
          = Nat.choose (M + K + 1) (K + 1) +
              ((∑ s ∈ Finset.range (M + 1), Nat.choose (M - s + (K - 1)) (K - 1)) +
                Nat.choose (M + 1 + (K - 1)) (K - 1)) := by ring
      _ = Nat.choose (M + K + 1) (K + 1) + Nat.choose (M + K + 1) K := by rw [hrev, hhk]
      _ = Nat.choose (M + 1 + K + 1) (K + 1) := by
            rw [show M + 1 + K + 1 = (M + K + 1) + 1 by omega, Nat.choose_succ_succ (M + K + 1) K, add_comm]

/-- Exact stars-and-bars probability `ℙ(C_t = z)` for `t` i.i.d. `PairSum`s. -/
theorem geomPairTupleExpect_sum_eq (t z : ℕ) (ht : 1 ≤ t) :
    geomPairTupleExpect t (fun cs => if cs.sum = z then 1 else 0) =
      if 2 * t ≤ z then (Nat.choose (z - 1) (2 * t - 1) : ℝ) / (2 : ℝ) ^ z else 0 := by
  induction t generalizing z with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      simp only [Nat.zero_add, mul_one, geomPairTupleExpect, geomPairExpect, List.sum_cons,
        List.sum_nil, add_zero]
      by_cases hz : 2 ≤ z
      · rw [if_pos hz]
        have hs0 : ∀ s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (if s + 2 = z then (1 : ℝ) else 0) =
            if s = z - 2 then (z - 1 : ℝ) / (2 : ℝ) ^ z else 0 := by
          intro s
          by_cases hsz : s + 2 = z
          · have hsz_sub : s = z - 2 := by omega
            subst hsz_sub
            have hz1 : (((z - 2 : ℕ) : ℝ) + 1) = (z : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]; norm_num; ring
            simp only [hsz, ↓reduceIte, mul_one]
            rw [hz1, one_div, inv_pow]
            ring
          · have hs_ne : s ≠ z - 2 := by omega
            simp [hsz, hs_ne]
        simp_rw [hs0, tsum_ite_eq]
        have hch : Nat.choose (z - 1) (2 - 1) = z - 1 := by simp
        rw [hch, Nat.cast_sub (by omega), Nat.cast_one]
      · rw [if_neg hz]
        have hz0 : ∀ s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (if s + 2 = z then (1 : ℝ) else 0) = 0 := by
          intro s
          simp [show s + 2 ≠ z by omega]
        simp_rw [hz0, tsum_zero]
    | succ t' =>
      set t₁ : ℕ := t' + 1
      have ht1 : 1 ≤ t₁ := by omega
      have ih1 := fun z' => ih z' ht1
      simp only [geomPairTupleExpect, geomPairExpect]
      have hsub : ∀ s : ℕ,
          geomPairTupleExpect t₁ (fun cs => if ((s + 2) :: cs).sum = z then (1 : ℝ) else 0) =
            if 2 * t₁ + (s + 2) ≤ z then
              (Nat.choose (z - s - 3) (2 * t₁ - 1) : ℝ) / (2 : ℝ) ^ (z - (s + 2)) else 0 := by
        intro s
        by_cases hzs : s + 2 ≤ z
        · have hcon : (fun cs : List ℕ => if ((s + 2) :: cs).sum = z then (1 : ℝ) else 0) =
              fun cs => if cs.sum = z - (s + 2) then 1 else 0 := by
            funext cs
            simp only [List.sum_cons]
            by_cases h : cs.sum = z - (s + 2)
            · have hsum_eq : s + 2 + (z - (s + 2)) = z := by omega
              simp [h, hsum_eq]
            · have hsum_ne : s + 2 + cs.sum ≠ z := by omega
              simp [h, hsum_ne]
          rw [hcon, ih1 (z - (s + 2))]
          by_cases h2t : 2 * t₁ + (s + 2) ≤ z
          · have : 2 * t₁ ≤ z - (s + 2) := by omega
            simp [h2t, this, show z - (s + 2) - 1 = z - s - 3 by omega]
          · have : ¬ 2 * t₁ ≤ z - (s + 2) := by omega
            simp [h2t, this]
        · have hcon : (fun cs : List ℕ => if ((s + 2) :: cs).sum = z then (1 : ℝ) else 0) = fun _ => 0 := by
            funext cs
            simp only [List.sum_cons]
            simp [show s + 2 + cs.sum ≠ z by omega]
          rw [hcon]
          have h0 : geomPairTupleExpect t₁ (fun _ => 0) = 0 := le_antisymm
            (geomPairTupleExpect_le_const t₁ 0 le_rfl _ fun _ _ _ => ⟨le_rfl, le_rfl⟩)
            (geomPairTupleExpect_nonneg fun _ _ _ => le_rfl)
          rw [h0, if_neg (by omega)]
      simp_rw [hsub]
      by_cases h2t2 : 2 * (t₁ + 1) ≤ z
      · rw [if_pos h2t2]
        set M : ℕ := z - 2 * t₁ - 2
        have hsum_fin :
            (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
              (if 2 * t₁ + (s + 2) ≤ z then (Nat.choose (z - s - 3) (2 * t₁ - 1) : ℝ) / (2 : ℝ) ^ (z - (s + 2)) else 0)) =
              ∑ s ∈ Finset.range (M + 1),
                ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ((Nat.choose (z - s - 3) (2 * t₁ - 1) : ℝ) / (2 : ℝ) ^ (z - (s + 2))) := by
          rw [tsum_eq_sum (s := Finset.range (M + 1))]
          · refine Finset.sum_congr rfl fun s hs => ?_
            have := Finset.mem_range.mp hs
            rw [if_pos (by omega)]
          · intro s hs
            have : M + 1 ≤ s := by simp only [Finset.mem_range, not_lt] at hs; exact hs
            rw [if_neg (by omega), mul_zero]
        rw [hsum_fin]
        have hterm_eq : ∀ s ∈ Finset.range (M + 1),
            ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
              ((Nat.choose (z - s - 3) (2 * t₁ - 1) : ℝ) / (2 : ℝ) ^ (z - (s + 2))) =
              (((s + 1) * Nat.choose (M - s + (2 * t₁ - 1)) (2 * t₁ - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ z)⁻¹ := by
          intro s hs
          have hs_le : s ≤ M := by have := Finset.mem_range.mp hs; omega
          have hz_split : (2 : ℝ) ^ z = (2 : ℝ) ^ (s + 2) * (2 : ℝ) ^ (z - (s + 2)) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have hch_eq : z - s - 3 = M - s + (2 * t₁ - 1) := by omega
          rw [hch_eq, one_div, inv_pow, hz_split]
          push_cast
          have h2s : (2 : ℝ) ^ (s + 2) ≠ 0 := by positivity
          have h2zs : (2 : ℝ) ^ (z - (s + 2)) ≠ 0 := by positivity
          field_simp [h2s, h2zs]
        rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv]
        have hcomb := sum_range_succ_mul_choose M (2 * t₁) (by omega)
        rw [show M + 2 * t₁ + 1 = z - 1 by omega, show 2 * t₁ + 1 = 2 * (t₁ + 1) - 1 by omega] at hcomb
        rw [hcomb]
      · rw [if_neg h2t2]
        have h0 : ∀ s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
            (if 2 * t₁ + (s + 2) ≤ z then
              (Nat.choose (z - s - 3) (2 * t₁ - 1) : ℝ) / (2 : ℝ) ^ (z - (s + 2)) else 0) = 0 := by
          intro s
          rw [if_neg (by omega), mul_zero]
        simp_rw [h0, tsum_zero]

private theorem sub_mul_choose_eq (n k : ℕ) (hk : k ≤ n) :
    (n + 1 - k) * Nat.choose (n + 1) k = (n + 1) * Nat.choose n k := by
  have h1 : Nat.choose (n + 1) k = Nat.choose (n + 1) (n + 1 - k) :=
    (Nat.choose_symm (by omega : k ≤ n + 1)).symm
  have h2 : Nat.choose n k = Nat.choose n (n - k) := (Nat.choose_symm hk).symm
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  rw [h1, h2, hsub]
  exact add_one_mul_choose_eq n (n - k)

private theorem choose_unimodal_le (m z : ℕ) (hm : 1 ≤ m) (hz : m ≤ z) :
    Nat.choose (z - 1) (m - 1) * 4 ^ m ≤ Nat.choose (2 * m) m * 2 ^ z := by
  have hpeak : Nat.choose (2 * m - 2) (m - 1) * 2 ≤ Nat.choose (2 * m) m := by
    cases m with
    | zero => omega
    | succ m' =>
      rcases eq_or_lt_of_le (Nat.zero_le m') with h0 | hm'
      · subst h0; decide
      · have h3 := (central_binom_succ_mul m').symm
        have hle_m : 2 * (m' + 1) ≤ 2 * (2 * m' + 1) := by omega
        have hle2 : (m' + 1) * (2 * Nat.choose (2 * m') m') ≤ (m' + 1) * Nat.choose (2 * m' + 2) (m' + 1) := by
          calc
            (m' + 1) * (2 * Nat.choose (2 * m') m') = 2 * (m' + 1) * Nat.choose (2 * m') m' := by ring
            _ ≤ 2 * (2 * m' + 1) * Nat.choose (2 * m') m' := Nat.mul_le_mul_right _ hle_m
            _ = (m' + 1) * Nat.choose (2 * m' + 2) (m' + 1) := h3
        have hfin : 2 * Nat.choose (2 * m') m' ≤ Nat.choose (2 * m' + 2) (m' + 1) :=
          Nat.le_of_mul_le_mul_left hle2 (by omega)
        rw [show 2 * (m' + 1) - 2 = 2 * m' by omega, show 2 * (m' + 1) = 2 * m' + 2 by omega,
          show m' + 1 - 1 = m' by omega, Nat.mul_comm]
        exact hfin
  have hhalf_peak : Nat.choose (z - 1) (m - 1) * 2 ^ (2 * m - 1) ≤
      Nat.choose (2 * m - 2) (m - 1) * 2 ^ z := by
    by_cases hup : 2 * m - 1 ≤ z
    · set d : ℕ := z - (2 * m - 1)
      have hz_eq : z = (2 * m - 1) + d := by omega
      have hgen : ∀ d : ℕ,
          Nat.choose ((2 * m - 2) + d) (m - 1) ≤ 2 ^ d * Nat.choose (2 * m - 2) (m - 1) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          set k : ℕ := (2 * m - 2) + d
          have hk_ge : m - 1 ≤ k := by omega
          have hstep := sub_mul_choose_eq k (m - 1) hk_ge
          have hratio : k + 1 ≤ 2 * (k + 1 - (m - 1)) := by omega
          have hmul : (k + 1 - (m - 1)) * Nat.choose (k + 1) (m - 1) ≤
              (k + 1 - (m - 1)) * (2 * Nat.choose k (m - 1)) := by
            calc
              (k + 1 - (m - 1)) * Nat.choose (k + 1) (m - 1)
                  = (k + 1) * Nat.choose k (m - 1) := hstep
              _ ≤ 2 * (k + 1 - (m - 1)) * Nat.choose k (m - 1) :=
                    Nat.mul_le_mul_right _ hratio
              _ = (k + 1 - (m - 1)) * (2 * Nat.choose k (m - 1)) := by ring
          have hstep_le : Nat.choose (k + 1) (m - 1) ≤ 2 * Nat.choose k (m - 1) :=
            Nat.le_of_mul_le_mul_left hmul (by omega)
          rw [show (2 * m - 2) + (d + 1) = k + 1 by omega]
          calc
            Nat.choose (k + 1) (m - 1) ≤ 2 * Nat.choose k (m - 1) := hstep_le
            _ ≤ 2 * (2 ^ d * Nat.choose (2 * m - 2) (m - 1)) := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (d + 1) * Nat.choose (2 * m - 2) (m - 1) := by rw [pow_succ' 2 d]; ring
      have hdz := hgen d
      rw [show (2 * m - 2) + d = z - 1 by omega] at hdz
      conv_rhs => rw [hz_eq, pow_add]
      calc
        Nat.choose (z - 1) (m - 1) * 2 ^ (2 * m - 1)
            ≤ (2 ^ d * Nat.choose (2 * m - 2) (m - 1)) * 2 ^ (2 * m - 1) :=
              Nat.mul_le_mul_right _ hdz
        _ = Nat.choose (2 * m - 2) (m - 1) * (2 ^ (2 * m - 1) * 2 ^ d) := by ring
    · have hlt : z < 2 * m - 1 := Nat.lt_of_not_ge hup
      set d : ℕ := (2 * m - 1) - z
      have hgen : ∀ d k : ℕ, m - 1 ≤ k → k + d ≤ 2 * m - 2 →
          Nat.choose k (m - 1) * 2 ^ d ≤ Nat.choose (k + d) (m - 1) := by
        intro d
        induction d with
        | zero => intro k _ _; simp
        | succ d ih =>
          intro k hmk htop
          have hstep := sub_mul_choose_eq (k + d) (m - 1) (by omega)
          have hratio : 2 * ((k + d) + 1 - (m - 1)) ≤ (k + d) + 1 := by omega
          have hmul : ((k + d) + 1 - (m - 1)) * (2 * Nat.choose (k + d) (m - 1)) ≤
              ((k + d) + 1 - (m - 1)) * Nat.choose ((k + d) + 1) (m - 1) := by
            calc
              ((k + d) + 1 - (m - 1)) * (2 * Nat.choose (k + d) (m - 1))
                  = 2 * ((k + d) + 1 - (m - 1)) * Nat.choose (k + d) (m - 1) := by ring
              _ ≤ ((k + d) + 1) * Nat.choose (k + d) (m - 1) := Nat.mul_le_mul_right _ hratio
              _ = ((k + d) + 1 - (m - 1)) * Nat.choose ((k + d) + 1) (m - 1) := hstep.symm
          have hle1 : 2 * Nat.choose (k + d) (m - 1) ≤ Nat.choose ((k + d) + 1) (m - 1) :=
            Nat.le_of_mul_le_mul_left hmul (by omega)
          have ihk := ih k hmk (by omega)
          rw [show k + (d + 1) = (k + d) + 1 by omega, pow_succ 2 d]
          calc
            Nat.choose k (m - 1) * (2 ^ d * 2) = 2 * (Nat.choose k (m - 1) * 2 ^ d) := by ring
            _ ≤ 2 * Nat.choose (k + d) (m - 1) := Nat.mul_le_mul_left 2 ihk
            _ ≤ Nat.choose ((k + d) + 1) (m - 1) := hle1
      have hdn := hgen d (z - 1) (by omega) (by omega)
      rw [show (z - 1) + d = 2 * m - 2 by omega] at hdn
      conv_lhs => rw [show 2 * m - 1 = z + d by omega, pow_add]
      calc
        Nat.choose (z - 1) (m - 1) * (2 ^ z * 2 ^ d)
            = (Nat.choose (z - 1) (m - 1) * 2 ^ d) * 2 ^ z := by ring
        _ ≤ Nat.choose (2 * m - 2) (m - 1) * 2 ^ z := Nat.mul_le_mul_right _ hdn
  have h4_eq : 4 ^ m = 2 ^ (2 * m - 1) * 2 := by
    calc
      4 ^ m = (2 ^ 2) ^ m := by norm_num
      _ = 2 ^ (2 * m) := by rw [← pow_mul]
      _ = 2 ^ ((2 * m - 1) + 1) := by congr 1; omega
      _ = 2 ^ (2 * m - 1) * 2 := pow_succ 2 (2 * m - 1)
  rw [h4_eq]
  calc
    Nat.choose (z - 1) (m - 1) * (2 ^ (2 * m - 1) * 2)
        = (Nat.choose (z - 1) (m - 1) * 2 ^ (2 * m - 1)) * 2 := by ring
    _ ≤ (Nat.choose (2 * m - 2) (m - 1) * 2 ^ z) * 2 := Nat.mul_le_mul_right 2 hhalf_peak
    _ = (Nat.choose (2 * m - 2) (m - 1) * 2) * 2 ^ z := by ring
    _ ≤ Nat.choose (2 * m) m * 2 ^ z := Nat.mul_le_mul_right _ hpeak

/-- **Point Anti-Concentration (`geomPairTupleExpect_sum_eq_le_sqrt`):**
    for `t ≥ 1` and any integer `z`, `ℙ(C_t = z) ≤ 1 / √(4t + 1)`. -/
theorem geomPairTupleExpect_sum_eq_le_sqrt (t z : ℕ) (ht : 1 ≤ t) :
    geomPairTupleExpect t (fun cs => if cs.sum = z then 1 else 0) ≤
      1 / Real.sqrt (4 * (t : ℝ) + 1) := by
  rw [geomPairTupleExpect_sum_eq t z ht]
  split_ifs with hz
  · have hnat := choose_unimodal_le (2 * t) z (by omega) hz
    have hreal : (Nat.choose (z - 1) (2 * t - 1) : ℝ) / (2 : ℝ) ^ z ≤
        (Nat.choose (4 * t) (2 * t) : ℝ) / (4 : ℝ) ^ (2 * t) := by
      have hcast : (Nat.choose (z - 1) (2 * t - 1) : ℝ) * (4 : ℝ) ^ (2 * t) ≤
          (Nat.choose (2 * (2 * t)) (2 * t) : ℝ) * (2 : ℝ) ^ z := by
        exact_mod_cast hnat
      rw [show 2 * (2 * t) = 4 * t by omega] at hcast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact hcast
    have hcb : (Nat.choose (4 * t) (2 * t) : ℝ) / (4 : ℝ) ^ (2 * t) ≤
        1 / Real.sqrt (4 * (t : ℝ) + 1) := by
      have hcb_nat := centralBinom_sq_mul_le (2 * t)
      have hcb_real : (Nat.choose (4 * t) (2 * t) : ℝ) ^ 2 * (4 * (t : ℝ) + 1) ≤
          ((4 : ℝ) ^ (2 * t)) ^ 2 := by
        have h1 : (Nat.choose (2 * (2 * t)) (2 * t) : ℝ) ^ 2 * (2 * ((2 * t : ℕ) : ℝ) + 1) ≤
            (16 : ℝ) ^ (2 * t) := by
          exact_mod_cast hcb_nat
        have h2 : (16 : ℝ) ^ (2 * t) = ((4 : ℝ) ^ (2 * t)) ^ 2 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (2 * t), pow_mul]
        rw [h2, show 2 * (2 * t) = 4 * t by omega] at h1
        have h3 : (2 : ℝ) * ((2 * t : ℕ) : ℝ) + 1 = 4 * (t : ℝ) + 1 := by push_cast; ring
        rwa [h3] at h1
      have hsq : ((Nat.choose (4 * t) (2 * t) : ℝ) / (4 : ℝ) ^ (2 * t)) ^ 2 ≤
          1 / (4 * (t : ℝ) + 1) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact hcb_real
      have hle_sqrt := Real.le_sqrt_of_sq_le hsq
      have hrt_eq : Real.sqrt (1 / (4 * (t : ℝ) + 1)) = 1 / Real.sqrt (4 * (t : ℝ) + 1) := by
        rw [one_div, Real.sqrt_inv, ← one_div]
      exact hle_sqrt.trans_eq hrt_eq
    exact le_trans hreal hcb
  · positivity

theorem geomPairTupleExpect_interval_le_sqrt (t a b : ℕ) (ht : 1 ≤ t) :
    geomPairTupleExpect t (fun cs => if a ≤ cs.sum ∧ cs.sum ≤ b then 1 else 0) ≤
      ((b + 1 - a : ℕ) : ℝ) / Real.sqrt (4 * (t : ℝ) + 1) := by
  by_cases hab : a ≤ b
  · have hind : ∀ cs : List ℕ,
        (if a ≤ cs.sum ∧ cs.sum ≤ b then (1 : ℝ) else 0) =
          ∑ z ∈ Finset.Icc a b, if cs.sum = z then (1 : ℝ) else 0 := by
      intro cs
      by_cases hc : a ≤ cs.sum ∧ cs.sum ≤ b
      · have hm : cs.sum ∈ Finset.Icc a b := Finset.mem_Icc.mpr hc
        rw [if_pos hc, Finset.sum_eq_single cs.sum]
        · simp
        · intro z _ hzne; simp [Ne.symm hzne]
        · intro hnot; exact absurd hm hnot
      · rw [if_neg hc]
        refine (Finset.sum_eq_zero fun z hz => ?_).symm
        have hzm := Finset.mem_Icc.mp hz
        simp [show cs.sum ≠ z by intro h; rw [h] at hc; exact hc hzm]
    have hsum_fin : ∀ (m : ℕ) (S : Finset ℕ) (F : ℕ → List ℕ → ℝ),
        (∀ z ∈ S, ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ F z cs ∧ F z cs ≤ 1) →
        geomPairTupleExpect m (fun cs => ∑ z ∈ S, F z cs) =
          ∑ z ∈ S, geomPairTupleExpect m (fun cs => F z cs) := by
      intro m
      induction m with
      | zero => intro S F _; simp [geomPairTupleExpect]
      | succ m ih =>
        intro S F hbd
        simp only [geomPairTupleExpect]
        let Gsub : ℕ → ℕ → ℝ := fun z c => geomPairTupleExpect m (fun cs => F z (c :: cs))
        have hsub : ∀ c, 2 ≤ c →
            geomPairTupleExpect m (fun cs => ∑ z ∈ S, F z (c :: cs)) = ∑ z ∈ S, Gsub z c := by
          intro c hc
          refine ih S (fun z cs => F z (c :: cs)) fun z hz cs hlen h2 => ?_
          exact hbd z hz (c :: cs) (by simp [hlen]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
        have hcongr : geomPairExpect (fun c => geomPairTupleExpect m (fun cs => ∑ z ∈ S, F z (c :: cs))) =
            geomPairExpect (fun c => ∑ z ∈ S, Gsub z c) := by
          unfold geomPairExpect
          congr 1; funext s; congr 1
          dsimp only
          exact hsub (s + 2) (by omega)
        rw [hcongr]
        have hsum_g : ∀ z ∈ S, Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * Gsub z (s + 2)) := by
          intro z hz
          refine Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
            (Filter.Eventually.of_forall fun s => ?_)
          have h0 : 0 ≤ Gsub z (s + 2) := geomPairTupleExpect_nonneg fun cs hlen h2 =>
            (hbd z hz ((s + 2) :: cs) (by simp [hlen]) fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]).1
          have h1 : Gsub z (s + 2) ≤ 1 := geomPairTupleExpect_le_const m 1 (by norm_num) _ fun cs hlen h2 =>
            hbd z hz ((s + 2) :: cs) (by simp [hlen]) fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg h0]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        unfold geomPairExpect
        have hmul_sum : (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ∑ z ∈ S, Gsub z (s + 2)) =
            fun s : ℕ => ∑ z ∈ S, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * Gsub z (s + 2) := by
          funext s; rw [Finset.mul_sum]
        rw [hmul_sum, Summable.tsum_finsetSum fun z hz => hsum_g z hz]
    simp_rw [hind]
    rw [hsum_fin t (Finset.Icc a b) (fun z cs => if cs.sum = z then (1 : ℝ) else 0)
      (fun _ _ _ _ _ => by split_ifs <;> constructor <;> norm_num)]
    calc
      ∑ z ∈ Finset.Icc a b, geomPairTupleExpect t (fun cs => if cs.sum = z then (1 : ℝ) else 0)
          ≤ ∑ _z ∈ Finset.Icc a b, 1 / Real.sqrt (4 * (t : ℝ) + 1) :=
            Finset.sum_le_sum fun z _ => geomPairTupleExpect_sum_eq_le_sqrt t z ht
      _ = ((b + 1 - a : ℕ) : ℝ) / Real.sqrt (4 * (t : ℝ) + 1) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, one_div, div_eq_mul_inv]
  · have h0 : (fun cs : List ℕ => if a ≤ cs.sum ∧ cs.sum ≤ b then (1 : ℝ) else 0) = fun _ => 0 := by
      funext cs; rw [if_neg (by omega)]
    rw [h0, le_antisymm (geomPairTupleExpect_le_const t 0 le_rfl _ fun _ _ _ => ⟨le_rfl, le_rfl⟩)
      (geomPairTupleExpect_nonneg fun _ _ _ => le_rfl)]
    positivity

private theorem pair_partial_sum_one (M : ℕ) :
    ∑ s ∈ Finset.range M, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (s + 2 : ℝ) =
      4 - ((M : ℝ) ^ 2 + 5 * (M : ℝ) + 8) * (1 / 2 : ℝ) ^ (M + 1) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show M + 1 + 1 = M + 2 by omega, pow_succ' (1 / 2 : ℝ) (M + 1)]
    push_cast
    ring

private theorem pair_partial_sum_falling3 (M : ℕ) :
    ∑ s ∈ Finset.range M, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ((s + 2 : ℝ) * (s + 3 : ℝ)) =
      24 - ((M : ℝ) ^ 3 + 9 * (M : ℝ) ^ 2 + 32 * (M : ℝ) + 48) * (1 / 2 : ℝ) ^ (M + 1) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show M + 1 + 1 = M + 2 by omega, pow_succ' (1 / 2 : ℝ) (M + 1)]
    push_cast
    ring

private theorem tendsto_poly_mul_half_pow (p : ℕ → ℝ) (A : ℝ) (hp0 : ∀ M, 0 ≤ p M)
    (hp : ∀ M, p M ≤ A * (3 / 2 : ℝ) ^ M) :
    Filter.Tendsto (fun M : ℕ => p M * (1 / 2 : ℝ) ^ (M + 1)) Filter.atTop (nhds 0) := by
  have hgeom : Filter.Tendsto (fun M : ℕ => (A / 2) * (3 / 4 : ℝ) ^ M) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (A / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
    (fun M => mul_nonneg (hp0 M) (by positivity)) (fun M => ?_)
  calc
    p M * (1 / 2 : ℝ) ^ (M + 1)
        ≤ (A * (3 / 2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ (M + 1) :=
          mul_le_mul_of_nonneg_right (hp M) (by positivity)
    _ = (A / 2) * (3 / 4 : ℝ) ^ M := by
          rw [pow_succ' (1 / 2 : ℝ) M, show (3 / 4 : ℝ) ^ M = (3 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M by
            rw [← mul_pow]; norm_num]
          ring

private theorem poly_cubed_le_exp32 (M : ℕ) :
    (M : ℝ) ^ 3 + 9 * (M : ℝ) ^ 2 + 32 * (M : ℝ) + 48 ≤ 4000 * (3 / 2 : ℝ) ^ M := by
  have h1 : ∀ k : ℕ, (k : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ k := by
    intro k; induction k with | zero => norm_num | succ k ih =>
      have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [Nat.cast_succ, pow_succ' (3 / 2 : ℝ) k]; linarith
  have h2 : ∀ k : ℕ, (k : ℝ) ^ 2 ≤ 40 * (3 / 2 : ℝ) ^ k := by
    intro k; induction k with | zero => norm_num | succ k ih =>
      have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hk := h1 k
      rw [Nat.cast_succ, pow_succ' (3 / 2 : ℝ) k]
      nlinarith
  have h3 : ∀ k : ℕ, (k : ℝ) ^ 3 ≤ 2000 * (3 / 2 : ℝ) ^ k := by
    intro k; induction k with | zero => norm_num | succ k ih =>
      have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hk1 := h1 k
      have hk2 := h2 k
      rw [Nat.cast_succ, pow_succ' (3 / 2 : ℝ) k]
      nlinarith
  have hm1 := h1 M
  have hm2 := h2 M
  have hm3 := h3 M
  have hp : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
  linarith

private theorem add_three_pow_four_le_exp32 (s : ℕ) :
    ((s + 3 : ℝ) ^ 4) ≤ 10000 * (3 / 2 : ℝ) ^ s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    by_cases hs : s ≤ 7
    · have hle : ((s + 1 : ℕ) + 3 : ℝ) ^ 4 ≤ 11 ^ 4 := by
        have : ((s + 1 : ℕ) + 3 : ℝ) ≤ 11 := by exact_mod_cast (by omega : s + 1 + 3 ≤ 11)
        exact pow_le_pow_left₀ (by positivity) this 4
      have hp : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ (s + 1) := by
        rw [pow_succ' (3 / 2 : ℝ) s]
        have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
        linarith
      have h11 : (11 : ℝ) ^ 4 ≤ 10000 * (3 / 2 : ℝ) := by norm_num
      nlinarith
    · have hs8 : 8 ≤ s := Nat.lt_of_not_ge hs
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs8
      have hpoly : 2 * ((8 + u + 1 : ℕ) + 3 : ℝ) ^ 4 ≤ 3 * ((8 + u : ℕ) + 3 : ℝ) ^ 4 := by
        set x : ℝ := (u : ℝ)
        have hx : 0 ≤ x := Nat.cast_nonneg u
        have hdiff : 3 * (((8 + x + 3 : ℝ)) ^ 4) - 2 * (((8 + x + 1 + 3 : ℝ)) ^ 4) =
            x ^ 4 + 36 * x ^ 3 + 450 * x ^ 2 + 2148 * x + 2451 := by ring
        have hpos : 0 ≤ x ^ 4 + 36 * x ^ 3 + 450 * x ^ 2 + 2148 * x + 2451 := by positivity
        have hc1 : ((8 + u + 1 : ℕ) + 3 : ℝ) = 8 + x + 1 + 3 := by dsimp [x]; push_cast; ring
        have hc2 : ((8 + u : ℕ) + 3 : ℝ) = 8 + x + 3 := by dsimp [x]; push_cast; ring
        rw [hc1, hc2]
        linarith
      rw [pow_succ' (3 / 2 : ℝ) (8 + u)]
      nlinarith

private theorem summable_pair_deg3 (f : ℕ → ℝ) (hf : ∀ s, |f s| ≤ 100 * (s + 3 : ℝ) ^ 3) :
    Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * f s) := by
  have hdom : Summable (fun s : ℕ => 250000 * (3 / 4 : ℝ) ^ s) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hdom (Filter.Eventually.of_forall fun s => ?_)
  have hf_bd := hf s
  have h4 := add_three_pow_four_le_exp32 s
  have hs1 : (s + 1 : ℝ) ≤ s + 3 := by linarith
  have hprod : (s + 1 : ℝ) * |f s| ≤ 100 * (s + 3 : ℝ) ^ 4 := by
    calc
      (s + 1 : ℝ) * |f s| ≤ (s + 3 : ℝ) * (100 * (s + 3 : ℝ) ^ 3) :=
        mul_le_mul hs1 hf_bd (abs_nonneg _) (by positivity)
      _ = 100 * (s + 3 : ℝ) ^ 4 := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s + 1 : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (s + 2))]
  have h2s : (1 / 2 : ℝ) ^ (s + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ s := by
    rw [pow_add]; norm_num; ring
  have h34 : (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s = (3 / 4 : ℝ) ^ s := by
    rw [← mul_pow]; norm_num
  calc
    (s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2) * |f s|
        = ((s + 1 : ℝ) * |f s|) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ s) := by rw [h2s]; ring
    _ ≤ (100 * (10000 * (3 / 2 : ℝ) ^ s)) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ s) := by
          exact mul_le_mul_of_nonneg_right (le_trans hprod (by linarith)) (by positivity)
    _ = 250000 * ((3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s) := by ring
    _ = 250000 * (3 / 4 : ℝ) ^ s := by rw [h34]

private theorem geomPairExpect_add_of_summable {g₁ g₂ : ℕ → ℝ}
    (hg1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g₁ (s + 2)))
    (hg2 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g₂ (s + 2))) :
    geomPairExpect (fun c => g₁ c + g₂ c) = geomPairExpect g₁ + geomPairExpect g₂ := by
  unfold geomPairExpect
  have h : (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (g₁ (s + 2) + g₂ (s + 2))) =
      fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g₁ (s + 2) +
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g₂ (s + 2) := by
    funext s; ring
  rw [h, hg1.tsum_add hg2]

theorem geomPairExpect_mean : geomPairExpect (fun c : ℕ => (c : ℝ)) = 4 := by
  unfold geomPairExpect
  have hsumm : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ((s + 2 : ℕ) : ℝ)) :=
    summable_pair_deg3 (fun s => ((s + 2 : ℕ) : ℝ)) fun s => by
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      rw [abs_of_nonneg (by positivity)]
      push_cast
      nlinarith [pow_nonneg hs0 2]
  have htend1 := hsumm.hasSum.tendsto_sum_nat
  have hpart : (fun M : ℕ => ∑ s ∈ Finset.range M,
      ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ((s + 2 : ℕ) : ℝ)) =
      fun M : ℕ => 4 - ((M : ℝ) ^ 2 + 5 * (M : ℝ) + 8) * (1 / 2 : ℝ) ^ (M + 1) := by
    funext M
    simpa [Nat.cast_add, Nat.cast_ofNat] using pair_partial_sum_one M
  have htend0 : Filter.Tendsto (fun M : ℕ => ((M : ℝ) ^ 2 + 5 * (M : ℝ) + 8) * (1 / 2 : ℝ) ^ (M + 1))
      Filter.atTop (nhds 0) := by
    refine tendsto_poly_mul_half_pow (fun M => (M : ℝ) ^ 2 + 5 * (M : ℝ) + 8) 10000
      (fun M => by positivity) (fun M => ?_)
    have h4 := add_three_pow_four_le_exp32 M
    have hm0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hle : (M : ℝ) ^ 2 + 5 * (M : ℝ) + 8 ≤ (M + 3 : ℝ) ^ 4 := by
      have : (M + 3 : ℝ) ^ 4 = (M : ℝ) ^ 4 + 12 * (M : ℝ) ^ 3 + 54 * (M : ℝ) ^ 2 + 108 * (M : ℝ) + 81 := by ring
      nlinarith [sq_nonneg (M : ℝ), pow_nonneg hm0 3, pow_nonneg hm0 4]
    exact le_trans hle h4
  have htend2 : Filter.Tendsto (fun M : ℕ => 4 - ((M : ℝ) ^ 2 + 5 * (M : ℝ) + 8) * (1 / 2 : ℝ) ^ (M + 1))
      Filter.atTop (nhds 4) := by
    simpa using tendsto_const_nhds.sub htend0
  rw [hpart] at htend1
  exact tendsto_nhds_unique htend1 htend2

theorem geomPairExpect_sq : geomPairExpect (fun c : ℕ => (c : ℝ) ^ 2) = 20 := by
  have hfall : geomPairExpect (fun c : ℕ => (c : ℝ) * ((c : ℝ) + 1)) = 24 := by
    unfold geomPairExpect
    have hsumm : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
        (((s + 2 : ℕ) : ℝ) * (((s + 2 : ℕ) : ℝ) + 1))) :=
      summable_pair_deg3 (fun s => ((s + 2 : ℕ) : ℝ) * (((s + 2 : ℕ) : ℝ) + 1)) fun s => by
        have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        rw [abs_of_nonneg (by positivity)]
        push_cast
        nlinarith [pow_nonneg hs0 2, pow_nonneg hs0 3]
    have htend1 := hsumm.hasSum.tendsto_sum_nat
    have hpart : (fun M : ℕ => ∑ s ∈ Finset.range M,
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (((s + 2 : ℕ) : ℝ) * (((s + 2 : ℕ) : ℝ) + 1))) =
        fun M : ℕ => 24 - ((M : ℝ) ^ 3 + 9 * (M : ℝ) ^ 2 + 32 * (M : ℝ) + 48) * (1 / 2 : ℝ) ^ (M + 1) := by
      funext M
      convert pair_partial_sum_falling3 M using 2
      push_cast; ring
    have htend0 : Filter.Tendsto (fun M : ℕ =>
        ((M : ℝ) ^ 3 + 9 * (M : ℝ) ^ 2 + 32 * (M : ℝ) + 48) * (1 / 2 : ℝ) ^ (M + 1))
        Filter.atTop (nhds 0) := by
      refine tendsto_poly_mul_half_pow (fun M => (M : ℝ) ^ 3 + 9 * (M : ℝ) ^ 2 + 32 * (M : ℝ) + 48) 10000
        (fun M => by positivity) (fun M => ?_)
      have h4 := add_three_pow_four_le_exp32 M
      have hm0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have hle : (M : ℝ) ^ 3 + 9 * (M : ℝ) ^ 2 + 32 * (M : ℝ) + 48 ≤ (M + 3 : ℝ) ^ 4 := by
        have : (M + 3 : ℝ) ^ 4 = (M : ℝ) ^ 4 + 12 * (M : ℝ) ^ 3 + 54 * (M : ℝ) ^ 2 + 108 * (M : ℝ) + 81 := by ring
        nlinarith [pow_nonneg hm0 4]
      exact le_trans hle h4
    have htend2 : Filter.Tendsto (fun M : ℕ =>
        24 - ((M : ℝ) ^ 3 + 9 * (M : ℝ) ^ 2 + 32 * (M : ℝ) + 48) * (1 / 2 : ℝ) ^ (M + 1))
        Filter.atTop (nhds 24) := by
      simpa using tendsto_const_nhds.sub htend0
    rw [hpart] at htend1
    exact tendsto_nhds_unique htend1 htend2
  have hsq_eq : (fun c : ℕ => (c : ℝ) ^ 2) = fun c : ℕ => (c : ℝ) * ((c : ℝ) + 1) + (-(c : ℝ)) := by
    funext c; ring
  have hs1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
      (((s + 2 : ℕ) : ℝ) * (((s + 2 : ℕ) : ℝ) + 1))) :=
    summable_pair_deg3 _ fun s => by
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith [pow_nonneg hs0 2, pow_nonneg hs0 3]
  have hs2 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (-((s + 2 : ℕ) : ℝ))) :=
    summable_pair_deg3 _ fun s => by
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; nlinarith [pow_nonneg hs0 2, pow_nonneg hs0 3]
  rw [hsq_eq, geomPairExpect_add_of_summable (g₁ := fun c : ℕ => (c : ℝ) * ((c : ℝ) + 1))
    (g₂ := fun c : ℕ => -(c : ℝ)) hs1 hs2]
  have hneg : geomPairExpect (fun c : ℕ => -(c : ℝ)) = -4 := by
    have := geomPairExpect_mul_left (-1) (fun c : ℕ => (c : ℝ))
    simp only [neg_one_mul, geomPairExpect_mean] at this
    linarith
  linarith [hfall, hneg]

private theorem geomPairExpect_sub_four_mean : geomPairExpect (fun c : ℕ => (c : ℝ) - 4) = 0 := by
  have hs1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ((s + 2 : ℕ) : ℝ)) :=
    summable_pair_deg3 _ fun s => by
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith [pow_nonneg hs0 2, pow_nonneg hs0 3]
  have hs2 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (-4 : ℝ)) :=
    summable_diag_pair_weights (-4)
  have h := geomPairExpect_add_of_summable (g₁ := fun c : ℕ => (c : ℝ)) (g₂ := fun _ : ℕ => -4) hs1 hs2
  have hc4 : geomPairExpect (fun _ : ℕ => (-4 : ℝ)) = -4 := by
    have := geomPairExpect_mul_left (-4) (fun _ => 1)
    rw [geomPairExpect_const_one, mul_one] at this
    exact this
  have heq : (fun c : ℕ => (c : ℝ) - 4) = fun c : ℕ => (c : ℝ) + (-4 : ℝ) := rfl
  rw [heq, h, geomPairExpect_mean, hc4]
  ring

private theorem geomPairExpect_sub_four_sq : geomPairExpect (fun c : ℕ => ((c : ℝ) - 4) ^ 2) = 4 := by
  have heq : (fun c : ℕ => ((c : ℝ) - 4) ^ 2) = fun c : ℕ => (c : ℝ) ^ 2 + (-8 * (c : ℝ) + 16) := by
    funext c; ring
  have hs1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ((s + 2 : ℕ) : ℝ) ^ 2) :=
    summable_pair_deg3 _ fun s => by
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith [pow_nonneg hs0 2, pow_nonneg hs0 3]
  have hs2 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (-8 * ((s + 2 : ℕ) : ℝ) + 16)) :=
    summable_pair_deg3 _ fun s => by
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      have hab : |-8 * ((s + 2 : ℕ) : ℝ) + 16| ≤ 8 * (s : ℝ) + 32 := by
        have h1 := abs_add_le (-8 * ((s + 2 : ℕ) : ℝ)) 16
        rw [abs_mul, show |(-8 : ℝ)| = 8 by norm_num,
          abs_of_nonneg (show (0 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) by positivity),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)] at h1
        push_cast at h1 ⊢; linarith
      exact le_trans hab (by nlinarith [pow_nonneg hs0 2, pow_nonneg hs0 3])
  have hs2a : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (-8 * ((s + 2 : ℕ) : ℝ))) :=
    summable_pair_deg3 _ fun s => by
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      rw [abs_mul, show |(-8 : ℝ)| = 8 by norm_num,
        abs_of_nonneg (show (0 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) by positivity)]
      push_cast; nlinarith [pow_nonneg hs0 2, pow_nonneg hs0 3]
  have hs2b : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (16 : ℝ)) :=
    summable_diag_pair_weights 16
  rw [heq, geomPairExpect_add_of_summable (g₁ := fun c : ℕ => (c : ℝ) ^ 2)
    (g₂ := fun c : ℕ => -8 * (c : ℝ) + 16) hs1 hs2]
  rw [geomPairExpect_add_of_summable (g₁ := fun c : ℕ => -8 * (c : ℝ)) (g₂ := fun _ : ℕ => 16) hs2a hs2b]
  have h16 : geomPairExpect (fun _ : ℕ => (16 : ℝ)) = 16 := by
    have := geomPairExpect_mul_left 16 (fun _ => 1)
    rw [geomPairExpect_const_one, mul_one] at this; exact this
  have h8 : geomPairExpect (fun c : ℕ => -8 * (c : ℝ)) = -32 := by
    have := geomPairExpect_mul_left (-8) (fun c : ℕ => (c : ℝ))
    rw [geomPairExpect_mean] at this; linarith
  rw [geomPairExpect_sq, h8, h16]
  ring

private theorem bernoulli_lin_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) :
    1 + (s : ℝ) * δ ≤ (1 + δ) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ' (1 + δ) s]
    have h1 : (1 + (s : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ s * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    rw [Nat.cast_succ]
    nlinarith [sq_nonneg δ, Nat.cast_nonneg (α := ℝ) s]

theorem summable_pair_pow_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * t ^ (s + 2)) := by
  by_cases hz : t = 0
  · subst hz
    refine summable_of_ne_finset_zero (s := ∅) fun s _ => by simp
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hz)
  set x : ℝ := t / 2
  have hx_pos : 0 < x := by positivity
  have hx_lt : x < 1 := by dsimp [x]; linarith
  obtain ⟨r₀, hr₀_gt, hr₀_lt⟩ : ∃ r₀ : ℝ, x < r₀ ∧ r₀ < 1 := exists_between hx_lt
  have hr₀_pos : 0 < r₀ := lt_trans hx_pos hr₀_gt
  set q : ℝ := x / r₀
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := (div_lt_one hr₀_pos).mpr hr₀_gt
  set δ : ℝ := 1 / q - 1
  have hδ_pos : 0 < δ := by
    have : 1 < 1 / q := one_lt_one_div hq_pos hq_lt
    linarith
  have hq_inv : 1 + δ = 1 / q := by dsimp [δ]; ring
  set C : ℝ := 1 + 1 / δ
  have hdom : Summable (fun s : ℕ => (C * r₀ ^ 2) * r₀ ^ s) :=
    (summable_geometric_of_lt_one hr₀_pos.le hr₀_lt).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hdom (Filter.Eventually.of_forall fun s => ?_)
  have hbern : 1 + (s : ℝ) * δ ≤ (1 / q) ^ s := by
    rw [← hq_inv]
    exact bernoulli_lin_le_pow hδ_pos.le s
  have hbound_s : (s + 1 : ℝ) * q ^ s ≤ C := by
    have hq_s_pos : 0 < q ^ s := pow_pos hq_pos s
    have hinv_s : (1 / q) ^ s = (q ^ s)⁻¹ := by rw [one_div, inv_pow]
    rw [hinv_s] at hbern
    have hmul1 : (s + 1 : ℝ) ≤ C * (1 + (s : ℝ) * δ) := by
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      have hC_eq : C * (1 + (s : ℝ) * δ) = (s : ℝ) + 1 + (s : ℝ) * δ + 1 / δ := by
        dsimp [C]; field_simp [hδ_pos.ne']; ring
      linarith [mul_nonneg hs0 hδ_pos.le, div_nonneg zero_le_one hδ_pos.le]
    have hmul2 : (s + 1 : ℝ) ≤ C * (q ^ s)⁻¹ :=
      le_trans hmul1 (mul_le_mul_of_nonneg_left hbern (by dsimp [C]; positivity))
    calc
      (s + 1 : ℝ) * q ^ s ≤ (C * (q ^ s)⁻¹) * q ^ s := mul_le_mul_of_nonneg_right hmul2 hq_s_pos.le
      _ = C := by field_simp [hq_s_pos.ne']
  have hterm_le : ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * t ^ (s + 2) ≤
      ((s + 1 : ℝ) * q ^ s) * (r₀ ^ 2 * r₀ ^ s) := by
    have hx_eq : (1 / 2 : ℝ) * t = x := by dsimp [x]; ring
    have hqr : q * r₀ = x := by dsimp [q]; field_simp [hr₀_pos.ne']
    have hx2 : x ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hx_pos.le hr₀_gt.le 2
    have hprod_nn : 0 ≤ ((s + 1 : ℝ) * q ^ s) * r₀ ^ s := by positivity
    calc
      ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * t ^ (s + 2)
          = (s + 1 : ℝ) * ((1 / 2 : ℝ) * t) ^ (s + 2) := by rw [mul_assoc, ← mul_pow]
      _ = (s + 1 : ℝ) * (x ^ s * x ^ 2) := by rw [hx_eq, pow_add]
      _ = (((s + 1 : ℝ) * q ^ s) * r₀ ^ s) * x ^ 2 := by rw [← hqr, mul_pow]; ring
      _ ≤ (((s + 1 : ℝ) * q ^ s) * r₀ ^ s) * r₀ ^ 2 := mul_le_mul_of_nonneg_left hx2 hprod_nn
      _ = ((s + 1 : ℝ) * q ^ s) * (r₀ ^ 2 * r₀ ^ s) := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hr2_nn : 0 ≤ r₀ ^ 2 * r₀ ^ s := by positivity
  calc
    ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * t ^ (s + 2)
        ≤ ((s + 1 : ℝ) * q ^ s) * (r₀ ^ 2 * r₀ ^ s) := hterm_le
    _ ≤ C * (r₀ ^ 2 * r₀ ^ s) := mul_le_mul_of_nonneg_right hbound_s hr2_nn
    _ = (C * r₀ ^ 2) * r₀ ^ s := by ring

private theorem pair_ratio_partial_sum {r : ℝ} (hr : r ≠ 1) (M : ℕ) :
    ∑ s ∈ Finset.range M, (s + 1 : ℝ) * r ^ s =
      (1 - ((M + 1 : ℝ) * r ^ M - (M : ℝ) * r ^ (M + 1))) / (1 - r) ^ 2 := by
  have hmul_ne : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hr.symm)
  rw [eq_div_iff hmul_ne]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    rw [pow_succ' r M, show M + 1 + 1 = M + 2 by omega, pow_succ' r (M + 1)]
    push_cast
    ring

theorem geomPairExpect_pow_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    geomPairExpect (fun c => t ^ c) = (t / (2 - t)) ^ 2 := by
  unfold geomPairExpect
  have hsumm := summable_pair_pow_ratio ht0 ht2
  have htend1 := hsumm.hasSum.tendsto_sum_nat
  set r : ℝ := t / 2
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hpart : (fun M : ℕ => ∑ s ∈ Finset.range M, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * t ^ (s + 2)) =
      fun M : ℕ => (t / (2 - t)) ^ 2 * (1 - ((M + 1 : ℝ) * r ^ M - (M : ℝ) * r ^ (M + 1))) := by
    funext M
    have hsum_eq : ∑ s ∈ Finset.range M, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * t ^ (s + 2) =
        r ^ 2 * ∑ s ∈ Finset.range M, (s + 1 : ℝ) * r ^ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hrt : (1 / 2 : ℝ) * t = r := by dsimp [r]; ring
      rw [mul_assoc (s + 1 : ℝ), ← mul_pow, hrt, pow_add]
      ring
    have hr_sq : r ^ 2 / (1 - r) ^ 2 = (t / (2 - t)) ^ 2 := by
      dsimp [r]
      have h2t : 2 - t ≠ 0 := by linarith
      field_simp [h2t]
    rw [hsum_eq, pair_ratio_partial_sum hr_lt.ne M]
    calc
      r ^ 2 * ((1 - ((M + 1 : ℝ) * r ^ M - (M : ℝ) * r ^ (M + 1))) / (1 - r) ^ 2)
          = (r ^ 2 / (1 - r) ^ 2) * (1 - ((M + 1 : ℝ) * r ^ M - (M : ℝ) * r ^ (M + 1))) := by ring
      _ = (t / (2 - t)) ^ 2 * (1 - ((M + 1 : ℝ) * r ^ M - (M : ℝ) * r ^ (M + 1))) := by rw [hr_sq]
  have htend0_1 : Filter.Tendsto (fun M : ℕ => (M + 1 : ℝ) * r ^ M) Filter.atTop (nhds 0) := by
    obtain ⟨u, hu_gt, hu_lt⟩ : ∃ u : ℝ, r < u ∧ u < 1 := exists_between hr_lt
    have hu_pos : 0 < u := lt_of_le_of_lt hr_nn hu_gt
    set q : ℝ := r / u
    have hq_lt : q < 1 := (div_lt_one hu_pos).mpr hu_gt
    have hq_nn : 0 ≤ q := by positivity
    have hbd : ∃ C : ℝ, ∀ M : ℕ, 0 ≤ (M + 1 : ℝ) * r ^ M ∧ (M + 1 : ℝ) * r ^ M ≤ C * u ^ M := by
      by_cases hrz : r = 0
      · refine ⟨1, fun M => ?_⟩
        cases M with
        | zero => simp [hrz]
        | succ M => simp [hrz]; positivity
      · have hq_pos : 0 < q := div_pos (lt_of_le_of_ne hr_nn (Ne.symm hrz)) hu_pos
        set δ : ℝ := 1 / q - 1
        have hδ_pos : 0 < δ := by have := one_lt_one_div hq_pos hq_lt; linarith
        refine ⟨1 + 1 / δ, fun M => ⟨by positivity, ?_⟩⟩
        have hbern : 1 + (M : ℝ) * δ ≤ (1 / q) ^ M := by
          rw [show 1 / q = 1 + δ by dsimp [δ]; ring]
          exact bernoulli_lin_le_pow hδ_pos.le M
        have hqM : 0 < q ^ M := pow_pos hq_pos M
        rw [one_div, inv_pow] at hbern
        have h1 : (M + 1 : ℝ) ≤ (1 + 1 / δ) * (q ^ M)⁻¹ := by
          have hm0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
          have hCeq : (1 + 1 / δ) * (1 + (M : ℝ) * δ) = (M : ℝ) + 1 + (M : ℝ) * δ + 1 / δ := by
            field_simp [hδ_pos.ne']; ring
          have hm1 : (M + 1 : ℝ) ≤ (1 + 1 / δ) * (1 + (M : ℝ) * δ) := by
            linarith [mul_nonneg hm0 hδ_pos.le, div_nonneg zero_le_one hδ_pos.le]
          exact le_trans hm1 (mul_le_mul_of_nonneg_left hbern (by positivity))
        have h2 : (M + 1 : ℝ) * q ^ M ≤ 1 + 1 / δ := by
          calc
            (M + 1 : ℝ) * q ^ M ≤ ((1 + 1 / δ) * (q ^ M)⁻¹) * q ^ M := mul_le_mul_of_nonneg_right h1 hqM.le
            _ = 1 + 1 / δ := by field_simp [hqM.ne']
        have hqr : q * u = r := by dsimp [q]; field_simp [hu_pos.ne']
        rw [← hqr, mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
    obtain ⟨C, hC⟩ := hbd
    have hgeom : Filter.Tendsto (fun M : ℕ => C * u ^ M) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hu_pos.le hu_lt).const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun M => (hC M).1) (fun M => (hC M).2)
  have htend0_2 : Filter.Tendsto (fun M : ℕ => (M : ℝ) * r ^ (M + 1)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun M : ℕ => ((M + 1 : ℝ) * r ^ M) * r) Filter.atTop (nhds (0 * r)) :=
      htend0_1.mul_const r
    rw [zero_mul] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun M => by positivity) (fun M => ?_)
    rw [pow_succ' r M]
    have hm : (M : ℝ) ≤ M + 1 := by linarith
    nlinarith [pow_nonneg hr_nn M]
  have htend2 : Filter.Tendsto (fun M : ℕ =>
      (t / (2 - t)) ^ 2 * (1 - ((M + 1 : ℝ) * r ^ M - (M : ℝ) * r ^ (M + 1))))
      Filter.atTop (nhds ((t / (2 - t)) ^ 2)) := by
    have hs := (tendsto_const_nhds (x := (1 : ℝ)).sub (htend0_1.sub htend0_2)).const_mul ((t / (2 - t)) ^ 2)
    simpa using hs
  rw [hpart] at htend1
  exact tendsto_nhds_unique htend1 htend2

theorem geomPairTupleExpect_indicator_le_prod {m : ℕ} {P : List ℕ → Prop} [DecidablePred P]
    {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf_nn : ∀ c, 0 ≤ f c)
    (hf_sum : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * f (s + 2)))
    (hmaj : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → P cs → 1 ≤ C * (cs.map f).prod) :
    geomPairTupleExpect m (fun cs => if P cs then 1 else 0) ≤ C * (geomPairExpect f) ^ m := by
  induction m generalizing P C with
  | zero =>
    by_cases h0 : P []
    · simp only [geomPairTupleExpect, h0, ↓reduceIte, pow_zero, mul_one]
      simpa using hmaj [] rfl (fun _ hc => by simp at hc) h0
    · simp only [geomPairTupleExpect, h0, ↓reduceIte, pow_zero, mul_one]
      exact hC
  | succ m ih =>
    simp only [geomPairTupleExpect]
    let g : ℕ → ℝ := fun c => geomPairTupleExpect m (fun cs => if P (c :: cs) then 1 else 0)
    change geomPairExpect g ≤ C * (geomPairExpect f) ^ (m + 1)
    have hE_nn : 0 ≤ geomPairExpect f :=
      tsum_nonneg fun s => mul_nonneg (by positivity) (hf_nn (s + 2))
    have hpoint : ∀ c, 2 ≤ c → g c ≤ (C * (geomPairExpect f) ^ m) * f c := by
      intro c hc
      have hsub := ih (hC := mul_nonneg hC (hf_nn c)) (P := fun cs => P (c :: cs)) ?_
      · dsimp [g]; linarith
      · intro cs hlen h2 hPc
        have h1 := hmaj (c :: cs) (by simp [hlen]) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]) hPc
        simp only [List.map_cons, List.prod_cons] at h1
        linarith
    have hg0 : ∀ c, 2 ≤ c → 0 ≤ g c := fun c _ =>
      geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
    have hg1 : ∀ c, 2 ≤ c → g c ≤ 1 := fun c _ =>
      geomPairTupleExpect_le_const m 1 (by norm_num) _ fun _ _ _ => by
        split_ifs <;> constructor <;> norm_num
    have hsum1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)) := by
      refine Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
        (Filter.Eventually.of_forall fun s => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hg0 _ (by omega))]
      exact mul_le_mul_of_nonneg_left (hg1 _ (by omega)) (by positivity)
    have hsum2 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
        ((C * (geomPairExpect f) ^ m) * f (s + 2))) := by
      have : (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
          ((C * (geomPairExpect f) ^ m) * f (s + 2))) =
          fun s : ℕ => (C * (geomPairExpect f) ^ m) * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * f (s + 2)) := by
        funext s; ring
      rw [this]
      exact hf_sum.mul_left _
    have hts := hsum1.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (hpoint (s + 2) (by omega)) (by positivity)) hsum2
    have hrhs : (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
        ((C * (geomPairExpect f) ^ m) * f (s + 2))) = C * (geomPairExpect f) ^ (m + 1) := by
      have : (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
          ((C * (geomPairExpect f) ^ m) * f (s + 2))) =
          fun s : ℕ => (C * (geomPairExpect f) ^ m) * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * f (s + 2)) := by
        funext s; ring
      rw [this, tsum_mul_left]
      change (C * (geomPairExpect f) ^ m) * geomPairExpect f = C * (geomPairExpect f) ^ (m + 1)
      rw [pow_succ' (geomPairExpect f) m]
      ring
    exact hts.trans_eq hrhs

private theorem list_map_pow_prod_pairs (t : ℝ) (cs : List ℕ) :
    (cs.map (fun c => t ^ c)).prod = t ^ cs.sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih, pow_add]

/-- **Upper Chernoff on Pair Sums (`cs.sum ≥ 6 * t + D`):**
    gives exponential decay `(9 / 10)^D * (729 / 800)^(2 * t)`. -/
theorem geomPairTupleExpect_upper_chernoff_three (t D : ℕ) :
    geomPairTupleExpect t (fun cs => if 6 * t + D ≤ cs.sum then 1 else 0) ≤
      (9 / 10 : ℝ) ^ D * (729 / 800 : ℝ) ^ (2 * t) := by
  classical
  have hind := geomPairTupleExpect_indicator_le_prod (m := t)
    (P := fun cs => 6 * t + D ≤ cs.sum) (f := fun c => (10 / 9 : ℝ) ^ c)
    (C := (9 / 10 : ℝ) ^ (6 * t + D)) (by positivity) (fun _ => by positivity)
    (summable_pair_pow_ratio (by norm_num) (by norm_num)) ?_
  · rw [geomPairExpect_pow_ratio (by norm_num) (by norm_num)] at hind
    have hpow_eq : (9 / 10 : ℝ) ^ (6 * t + D) * (((10 / 9 : ℝ) / (2 - 10 / 9)) ^ 2) ^ t =
        (9 / 10 : ℝ) ^ D * (729 / 800 : ℝ) ^ (2 * t) := by
      have hr : (10 / 9 : ℝ) / (2 - 10 / 9) = 5 / 4 := by norm_num
      rw [hr, add_comm (6 * t) D, pow_add, ← pow_mul, show 6 * t = 3 * (2 * t) by omega,
        pow_mul (9 / 10 : ℝ) 3 (2 * t)]
      calc
        (9 / 10 : ℝ) ^ D * ((9 / 10 : ℝ) ^ 3) ^ (2 * t) * (5 / 4 : ℝ) ^ (2 * t)
            = (9 / 10 : ℝ) ^ D * (((9 / 10 : ℝ) ^ 3) ^ (2 * t) * (5 / 4 : ℝ) ^ (2 * t)) := by ring
        _ = (9 / 10 : ℝ) ^ D * ((9 / 10 : ℝ) ^ 3 * (5 / 4 : ℝ)) ^ (2 * t) := by rw [← mul_pow]
        _ = (9 / 10 : ℝ) ^ D * (729 / 800 : ℝ) ^ (2 * t) := by norm_num
    exact hind.trans_eq hpow_eq
  · intro cs _ _ hle
    rw [list_map_pow_prod_pairs]
    have hpow : (10 / 9 : ℝ) ^ (6 * t + D) ≤ (10 / 9 : ℝ) ^ cs.sum :=
      pow_le_pow_right₀ (by norm_num) hle
    calc
      (1 : ℝ) = (9 / 10 : ℝ) ^ (6 * t + D) * (10 / 9 : ℝ) ^ (6 * t + D) := by
        rw [← mul_pow]; norm_num
      _ ≤ (9 / 10 : ℝ) ^ (6 * t + D) * (10 / 9 : ℝ) ^ cs.sum :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem geomPairTupleExpect_tilted_abs_le (m : ℕ) (f : List ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → |f cs| ≤ C * (10 / 9 : ℝ) ^ cs.sum) :
    |geomPairTupleExpect m f| ≤ C * (25 / 16 : ℝ) ^ m := by
  induction m generalizing f C with
  | zero =>
    have := hf [] rfl (fun _ hc => by simp at hc)
    simpa [geomPairTupleExpect] using this
  | succ m ih =>
    simp only [geomPairTupleExpect]
    let g : ℕ → ℝ := fun c => geomPairTupleExpect m (fun cs => f (c :: cs))
    change |geomPairExpect g| ≤ C * (25 / 16 : ℝ) ^ (m + 1)
    have hsub : ∀ c, 2 ≤ c → |g c| ≤ (C * (25 / 16 : ℝ) ^ m) * (10 / 9 : ℝ) ^ c := by
      intro c hc
      have h1 := ih (fun cs => f (c :: cs)) (C * (10 / 9 : ℝ) ^ c) (by positivity) fun cs hlen h2 => ?_
      · dsimp [g]; linarith
      · have := hf (c :: cs) (by simp [hlen]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
        rw [List.sum_cons, pow_add] at this
        linarith
    have hs10_mul : Summable (fun s : ℕ =>
        (C * (25 / 16 : ℝ) ^ m) * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (10 / 9 : ℝ) ^ (s + 2))) :=
      (summable_pair_pow_ratio (t := (10 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left _
    have hts_abs_bd : Summable (fun s : ℕ => ‖((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => ?_) hs10_mul
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      calc
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * |g (s + 2)|
            ≤ ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ((C * (25 / 16 : ℝ) ^ m) * (10 / 9 : ℝ) ^ (s + 2)) :=
              mul_le_mul_of_nonneg_left (hsub (s + 2) (by omega)) (by positivity)
        _ = (C * (25 / 16 : ℝ) ^ m) * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (10 / 9 : ℝ) ^ (s + 2)) := by ring
    have hts_abs : |∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)| ≤
        ∑' s : ℕ, ‖((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)‖ :=
      norm_tsum_le_tsum_norm hts_abs_bd
    have hts2 : (∑' s : ℕ, ‖((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)‖) ≤
        (C * (25 / 16 : ℝ) ^ m) * geomPairExpect (fun c => (10 / 9 : ℝ) ^ c) := by
      have hts := hts_abs_bd.tsum_le_tsum (fun s => ?_) hs10_mul
      · exact hts.trans_eq (tsum_mul_left)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        calc
          ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * |g (s + 2)|
              ≤ ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
                  ((C * (25 / 16 : ℝ) ^ m) * (10 / 9 : ℝ) ^ (s + 2)) :=
                mul_le_mul_of_nonneg_left (hsub (s + 2) (by omega)) (by positivity)
          _ = (C * (25 / 16 : ℝ) ^ m) * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (10 / 9 : ℝ) ^ (s + 2)) := by
                ring
    have hmean10 : geomPairExpect (fun c => (10 / 9 : ℝ) ^ c) = 25 / 16 := by
      have := geomPairExpect_pow_ratio (t := (10 / 9 : ℝ)) (by norm_num) (by norm_num)
      norm_num at this
      exact this
    unfold geomPairExpect
    refine le_trans hts_abs (le_trans hts2 ?_)
    exact le_of_eq (by rw [hmean10, pow_succ' (25 / 16 : ℝ) m]; ring)

private theorem geomPairTupleExpect_add_of_tilted (m : ℕ) (f₁ f₂ : List ℕ → ℝ)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf1 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → |f₁ cs| ≤ C₁ * (10 / 9 : ℝ) ^ cs.sum)
    (hf2 : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → |f₂ cs| ≤ C₂ * (10 / 9 : ℝ) ^ cs.sum) :
    geomPairTupleExpect m (fun cs => f₁ cs + f₂ cs) =
      geomPairTupleExpect m f₁ + geomPairTupleExpect m f₂ := by
  induction m generalizing f₁ f₂ C₁ C₂ with
  | zero => simp [geomPairTupleExpect]
  | succ m ih =>
    simp only [geomPairTupleExpect]
    let g₁ : ℕ → ℝ := fun c => geomPairTupleExpect m (fun cs => f₁ (c :: cs))
    let g₂ : ℕ → ℝ := fun c => geomPairTupleExpect m (fun cs => f₂ (c :: cs))
    have hsub : ∀ c, 2 ≤ c → geomPairTupleExpect m (fun cs => f₁ (c :: cs) + f₂ (c :: cs)) = g₁ c + g₂ c := by
      intro c hc
      refine ih (fun cs => f₁ (c :: cs)) (fun cs => f₂ (c :: cs))
        (C₁ * (10 / 9 : ℝ) ^ c) (C₂ * (10 / 9 : ℝ) ^ c) (by positivity) (by positivity) ?_ ?_
      · intro cs hlen h2
        have := hf1 (c :: cs) (by simp [hlen]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
        rw [List.sum_cons, pow_add (10 / 9 : ℝ) c cs.sum] at this
        linarith
      · intro cs hlen h2
        have := hf2 (c :: cs) (by simp [hlen]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
        rw [List.sum_cons, pow_add (10 / 9 : ℝ) c cs.sum] at this
        linarith
    have hs1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g₁ (s + 2)) := by
      have hdom := (summable_pair_pow_ratio (t := (10 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (C₁ * (25 / 16 : ℝ) ^ m)
      refine Summable.of_norm_bounded_eventually_nat hdom (Filter.Eventually.of_forall fun s => ?_)
      have hbd := geomPairTupleExpect_tilted_abs_le m (fun cs => f₁ ((s + 2) :: cs))
        (C₁ * (10 / 9 : ℝ) ^ (s + 2)) (by positivity) fun cs hlen h2 => by
          have := hf1 ((s + 2) :: cs) (by simp [hlen]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
          rw [List.sum_cons, pow_add (10 / 9 : ℝ) (s + 2) cs.sum] at this
          linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      calc
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * |g₁ (s + 2)|
            ≤ ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
                (C₁ * (10 / 9 : ℝ) ^ (s + 2) * (25 / 16 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (C₁ * (25 / 16 : ℝ) ^ m) * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (10 / 9 : ℝ) ^ (s + 2)) := by
              ring
    have hs2 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g₂ (s + 2)) := by
      have hdom := (summable_pair_pow_ratio (t := (10 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (C₂ * (25 / 16 : ℝ) ^ m)
      refine Summable.of_norm_bounded_eventually_nat hdom (Filter.Eventually.of_forall fun s => ?_)
      have hbd := geomPairTupleExpect_tilted_abs_le m (fun cs => f₂ ((s + 2) :: cs))
        (C₂ * (10 / 9 : ℝ) ^ (s + 2)) (by positivity) fun cs hlen h2 => by
          have := hf2 ((s + 2) :: cs) (by simp [hlen]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
          rw [List.sum_cons, pow_add (10 / 9 : ℝ) (s + 2) cs.sum] at this
          linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      calc
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * |g₂ (s + 2)|
            ≤ ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
                (C₂ * (10 / 9 : ℝ) ^ (s + 2) * (25 / 16 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (C₂ * (25 / 16 : ℝ) ^ m) * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (10 / 9 : ℝ) ^ (s + 2)) := by
              ring
    have hcongr : geomPairExpect (fun c => geomPairTupleExpect m (fun cs => f₁ (c :: cs) + f₂ (c :: cs))) =
        geomPairExpect (fun c => g₁ c + g₂ c) := by
      unfold geomPairExpect; congr 1; funext s; congr 1; dsimp only; exact hsub (s + 2) (by omega)
    rw [hcongr, geomPairExpect_add_of_summable (g₁ := g₁) (g₂ := g₂) hs1 hs2]

private theorem geomPairTupleExpect_mul_const_left (m : ℕ) (K : ℝ) (f : List ℕ → ℝ) :
    geomPairTupleExpect m (fun cs => K * f cs) = K * geomPairTupleExpect m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [geomPairTupleExpect]
    simp_rw [ih]
    exact geomPairExpect_mul_left K _

private theorem geomPairTupleExpect_const_one (m : ℕ) :
    geomPairTupleExpect m (fun _ => (1 : ℝ)) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change geomPairExpect (fun _ => geomPairTupleExpect m (fun _ => 1)) = 1
    simp_rw [ih]
    exact geomPairExpect_const_one

private theorem nat_le_ten_ninth_pow (k : ℕ) : (k : ℝ) ≤ 100 * (10 / 9 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k ≤ 20
    · have h1 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      have hk21 : ((k + 1 : ℕ) : ℝ) ≤ 21 := by exact_mod_cast (by omega : k + 1 ≤ 21)
      linarith
    · have hk21 : 21 ≤ k := Nat.lt_of_not_ge hk
      have hpoly : 9 * ((k + 1 : ℕ) : ℝ) ≤ 10 * (k : ℝ) := by
        have : (21 : ℝ) ≤ k := by exact_mod_cast hk21
        push_cast; linarith
      rw [pow_succ' (10 / 9 : ℝ) k]
      linarith

private theorem nat_sq_le_ten_ninth_pow (k : ℕ) : (k : ℝ) ^ 2 ≤ 100000 * (10 / 9 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k ≤ 40
    · have h1 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      have hk41 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 41 ^ 2 := by
        have : ((k + 1 : ℕ) : ℝ) ≤ 41 := by exact_mod_cast (by omega : k + 1 ≤ 41)
        exact pow_le_pow_left₀ (by positivity) this 2
      linarith [show (41 : ℝ) ^ 2 ≤ 100000 by norm_num]
    · have hk41 : 41 ≤ k := Nat.lt_of_not_ge hk
      have hpoly : 9 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 10 * (k : ℝ) ^ 2 := by
        have hk_r : (41 : ℝ) ≤ k := by exact_mod_cast hk41
        push_cast; nlinarith
      rw [pow_succ' (10 / 9 : ℝ) k]
      linarith

theorem geomPairTupleExpect_iid_sum_mean_var (t : ℕ) (h : ℕ → ℝ) (μ v : ℝ)
    (hh_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ c, |h c| ≤ C * (c : ℝ))
    (hmean : geomPairExpect h = μ)
    (hvar : geomPairExpect (fun c => (h c - μ) ^ 2) = v) :
    geomPairTupleExpect t (fun cs => (cs.map h).sum - (t : ℝ) * μ) = 0 ∧
      geomPairTupleExpect t (fun cs => ((cs.map h).sum - (t : ℝ) * μ) ^ 2) = (t : ℝ) * v := by
  obtain ⟨C, hC0, hC⟩ := hh_bd
  have hS_bd : ∀ (m : ℕ) (cs : List ℕ), cs.length = m →
      |(cs.map h).sum - (m : ℝ) * μ| ≤ (C * 100 + (m : ℝ) * |μ| + 1) * (10 / 9 : ℝ) ^ cs.sum := by
    intro m cs hlen
    have htri_map : |(cs.map h).sum| ≤ C * (cs.sum : ℝ) := by
      clear hlen
      induction cs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        have := hC c
        have t1 := abs_add_le (h c) (cs.map h).sum
        linarith [show C * (c : ℝ) + C * (cs.sum : ℝ) = C * ((c + cs.sum : ℕ) : ℝ) by push_cast; ring]
    have hnat := nat_le_ten_ninth_pow cs.sum
    have hp1 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ cs.sum := one_le_pow₀ (by norm_num)
    have t2 := abs_sub ((cs.map h).sum) ((m : ℝ) * μ)
    have hm_abs : |(m : ℝ) * μ| = (m : ℝ) * |μ| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    rw [hm_abs] at t2
    have hle1 : |(cs.map h).sum - (m : ℝ) * μ| ≤ C * (cs.sum : ℝ) + (m : ℝ) * |μ| := by linarith
    have hmul : C * (cs.sum : ℝ) ≤ C * (100 * (10 / 9 : ℝ) ^ cs.sum) :=
      mul_le_mul_of_nonneg_left hnat hC0
    have hm_nn : 0 ≤ (m : ℝ) * |μ| := mul_nonneg (Nat.cast_nonneg m) (abs_nonneg μ)
    nlinarith
  have hS_sq_bd : ∀ (m : ℕ) (cs : List ℕ), cs.length = m →
      ((cs.map h).sum - (m : ℝ) * μ) ^ 2 ≤
        (2 * C ^ 2 * 100000 + 2 * ((m : ℝ) * |μ|) ^ 2 + 1) * (10 / 9 : ℝ) ^ cs.sum := by
    intro m cs hlen
    have htri_map : |(cs.map h).sum| ≤ C * (cs.sum : ℝ) := by
      clear hlen
      induction cs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        have := hC c
        have t1 := abs_add_le (h c) (cs.map h).sum
        linarith [show C * (c : ℝ) + C * (cs.sum : ℝ) = C * ((c + cs.sum : ℕ) : ℝ) by push_cast; ring]
    have hsq1 : ((cs.map h).sum - (m : ℝ) * μ) ^ 2 ≤ 2 * (cs.map h).sum ^ 2 + 2 * ((m : ℝ) * μ) ^ 2 := by
      nlinarith [sq_nonneg ((cs.map h).sum + (m : ℝ) * μ)]
    have hsq2 : (cs.map h).sum ^ 2 ≤ (C * (cs.sum : ℝ)) ^ 2 := by
      have : |(cs.map h).sum| ^ 2 ≤ (C * (cs.sum : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) htri_map 2
      simpa [sq_abs] using this
    have hnat2 := nat_sq_le_ten_ninth_pow cs.sum
    have hp1 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ cs.sum := one_le_pow₀ (by norm_num)
    have hC2 : (C * (cs.sum : ℝ)) ^ 2 = C ^ 2 * (cs.sum : ℝ) ^ 2 := by ring
    have hmu2 : ((m : ℝ) * μ) ^ 2 = ((m : ℝ) * |μ|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    nlinarith [sq_nonneg C, sq_nonneg ((m : ℝ) * |μ|)]
  induction t with
  | zero => simp [geomPairTupleExpect]
  | succ t ih =>
    obtain ⟨ih_mean, ih_var⟩ := ih
    set K₁ : ℝ := C * 100 + (t : ℝ) * |μ| + 1
    set K₂ : ℝ := 2 * C ^ 2 * 100000 + 2 * ((t : ℝ) * |μ|) ^ 2 + 1
    have hmean_sub : ∀ c : ℕ, 2 ≤ c →
        geomPairTupleExpect t (fun cs => ((c :: cs).map h).sum - ((t + 1 : ℕ) : ℝ) * μ) = h c - μ := by
      intro c _
      have heq : (fun cs : List ℕ => ((c :: cs).map h).sum - ((t + 1 : ℕ) : ℝ) * μ) =
          fun cs => (h c - μ) + ((cs.map h).sum - (t : ℝ) * μ) := by
        funext cs; simp only [List.map_cons, List.sum_cons, Nat.cast_succ]; ring
      rw [heq, geomPairTupleExpect_add_of_tilted t (fun _ => h c - μ)
        (fun cs => (cs.map h).sum - (t : ℝ) * μ) (|h c - μ| + 1) K₁ (by positivity) (by positivity)
        (fun cs _ _ => by
          have : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ cs.sum := one_le_pow₀ (by norm_num)
          nlinarith [abs_nonneg (h c - μ)])
        (fun cs hlen _ => hS_bd t cs hlen)]
      have hc1 : geomPairTupleExpect t (fun _ => h c - μ) = h c - μ := by
        have := geomPairTupleExpect_mul_const_left t (h c - μ) (fun _ => 1)
        rw [geomPairTupleExpect_const_one t, mul_one] at this; exact this
      rw [hc1, ih_mean, add_zero]
    have hmean_eq : geomPairTupleExpect (t + 1) (fun cs => (cs.map h).sum - ((t + 1 : ℕ) : ℝ) * μ) = 0 := by
      simp only [geomPairTupleExpect]
      have hcongr : geomPairExpect (fun c => geomPairTupleExpect t (fun cs => ((c :: cs).map h).sum - ((t + 1 : ℕ) : ℝ) * μ)) =
          geomPairExpect (fun c => h c - μ) := by
        unfold geomPairExpect; congr 1; funext s; congr 1; dsimp only; exact hmean_sub (s + 2) (by omega)
      rw [hcongr]
      have hs1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * h (s + 2)) := by
        refine Summable.of_norm_bounded_eventually_nat
          ((summable_pair_pow_ratio (t := (10 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left (C * 100))
          (Filter.Eventually.of_forall fun s => ?_)
        have := le_trans (hC (s + 2)) (mul_le_mul_of_nonneg_left (nat_le_ten_ninth_pow (s + 2)) hC0)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        calc
          ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * |h (s + 2)|
              ≤ ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (C * (100 * (10 / 9 : ℝ) ^ (s + 2))) :=
                mul_le_mul_of_nonneg_left this (by positivity)
          _ = (C * 100) * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (10 / 9 : ℝ) ^ (s + 2)) := by ring
      have hs2 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (-μ)) :=
        summable_diag_pair_weights (-μ)
      have hadd := geomPairExpect_add_of_summable (g₁ := h) (g₂ := fun _ => -μ) hs1 hs2
      have hcmu : geomPairExpect (fun _ => -μ) = -μ := by
        have := geomPairExpect_mul_left (-μ) (fun _ => 1)
        rw [geomPairExpect_const_one, mul_one] at this; exact this
      change geomPairExpect (fun c => h c + (-μ)) = 0
      rw [hadd, hmean, hcmu]
      ring
    have hvar_sub : ∀ c : ℕ, 2 ≤ c →
        geomPairTupleExpect t (fun cs => (((c :: cs).map h).sum - ((t + 1 : ℕ) : ℝ) * μ) ^ 2) =
          (h c - μ) ^ 2 + (t : ℝ) * v := by
      intro c _
      have heq : (fun cs : List ℕ => (((c :: cs).map h).sum - ((t + 1 : ℕ) : ℝ) * μ) ^ 2) =
          fun cs => ((h c - μ) ^ 2 + 2 * (h c - μ) * ((cs.map h).sum - (t : ℝ) * μ)) +
            ((cs.map h).sum - (t : ℝ) * μ) ^ 2 := by
        funext cs; simp only [List.map_cons, List.sum_cons, Nat.cast_succ]; ring
      rw [heq]
      have hadd1 := geomPairTupleExpect_add_of_tilted t
        (fun cs => (h c - μ) ^ 2 + 2 * (h c - μ) * ((cs.map h).sum - (t : ℝ) * μ))
        (fun cs => ((cs.map h).sum - (t : ℝ) * μ) ^ 2)
        (|h c - μ| ^ 2 + 2 * |h c - μ| * K₁ + 1) K₂ (by positivity) (by positivity)
        (fun cs hlen h2 => by
          have hp1 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ cs.sum := one_le_pow₀ (by norm_num)
          have t1 := abs_add_le ((h c - μ) ^ 2) (2 * (h c - μ) * ((cs.map h).sum - (t : ℝ) * μ))
          have hsb := hS_bd t cs hlen
          have hab2 : |2 * (h c - μ) * ((cs.map h).sum - (t : ℝ) * μ)| ≤
              2 * |h c - μ| * (K₁ * (10 / 9 : ℝ) ^ cs.sum) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact mul_le_mul_of_nonneg_left hsb (by positivity)
          have hsqc : |(h c - μ) ^ 2| = |h c - μ| ^ 2 := by rw [abs_pow]
          nlinarith [sq_nonneg (h c - μ), abs_nonneg (h c - μ)])
        (fun cs hlen _ => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact hS_sq_bd t cs hlen)
      have hadd2 := geomPairTupleExpect_add_of_tilted t (fun _ => (h c - μ) ^ 2)
        (fun cs => 2 * (h c - μ) * ((cs.map h).sum - (t : ℝ) * μ))
        (|h c - μ| ^ 2 + 1) (2 * |h c - μ| * K₁ + 1) (by positivity) (by positivity)
        (fun cs _ _ => by
          have hp1 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ cs.sum := one_le_pow₀ (by norm_num)
          rw [abs_pow]; nlinarith [sq_nonneg |h c - μ|])
        (fun cs hlen _ => by
          rw [abs_mul]
          have hsb := hS_bd t cs hlen
          have h2a : |2 * (h c - μ)| = 2 * |h c - μ| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
          rw [h2a]
          have hp1 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ cs.sum := one_le_pow₀ (by norm_num)
          nlinarith [abs_nonneg (h c - μ)])
      have hc1 : geomPairTupleExpect t (fun _ => (h c - μ) ^ 2) = (h c - μ) ^ 2 := by
        have := geomPairTupleExpect_mul_const_left t ((h c - μ) ^ 2) (fun _ => 1)
        rw [geomPairTupleExpect_const_one t, mul_one] at this; exact this
      have hc2 : geomPairTupleExpect t (fun cs => 2 * (h c - μ) * ((cs.map h).sum - (t : ℝ) * μ)) = 0 := by
        rw [geomPairTupleExpect_mul_const_left, ih_mean, mul_zero]
      rw [hadd1, hadd2, hc1, hc2, ih_var, add_zero]
    have hvar_eq : geomPairTupleExpect (t + 1) (fun cs => ((cs.map h).sum - ((t + 1 : ℕ) : ℝ) * μ) ^ 2) =
        ((t + 1 : ℕ) : ℝ) * v := by
      simp only [geomPairTupleExpect]
      have hcongr : geomPairExpect (fun c => geomPairTupleExpect t (fun cs => (((c :: cs).map h).sum - ((t + 1 : ℕ) : ℝ) * μ) ^ 2)) =
          geomPairExpect (fun c => (h c - μ) ^ 2 + (t : ℝ) * v) := by
        unfold geomPairExpect; congr 1; funext s; congr 1; dsimp only; exact hvar_sub (s + 2) (by omega)
      rw [hcongr]
      have hs1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (h (s + 2) - μ) ^ 2) := by
        have hdom := (summable_pair_pow_ratio (t := (10 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left
          (2 * C ^ 2 * 100000 + 2 * μ ^ 2)
        refine Summable.of_norm_bounded_eventually_nat hdom (Filter.Eventually.of_forall fun s => ?_)
        have h1 : (h (s + 2) - μ) ^ 2 ≤ (2 * C ^ 2 * 100000 + 2 * μ ^ 2) * (10 / 9 : ℝ) ^ (s + 2) := by
          have hsq1 : (h (s + 2) - μ) ^ 2 ≤ 2 * h (s + 2) ^ 2 + 2 * μ ^ 2 := by nlinarith [sq_nonneg (h (s + 2) + μ)]
          have hsq2 : h (s + 2) ^ 2 ≤ (C * ((s + 2 : ℕ) : ℝ)) ^ 2 := by
            have := hC (s + 2)
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
          have hnat := nat_sq_le_ten_ninth_pow (s + 2)
          have hp1 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ (s + 2) := one_le_pow₀ (by norm_num)
          nlinarith [sq_nonneg C, sq_nonneg μ]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
        calc
          ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (h (s + 2) - μ) ^ 2
              ≤ ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
                  ((2 * C ^ 2 * 100000 + 2 * μ ^ 2) * (10 / 9 : ℝ) ^ (s + 2)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (2 * C ^ 2 * 100000 + 2 * μ ^ 2) * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (10 / 9 : ℝ) ^ (s + 2)) := by
                ring
      have hs2 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ((t : ℝ) * v)) :=
        summable_diag_pair_weights _
      rw [geomPairExpect_add_of_summable (g₁ := fun c => (h c - μ) ^ 2) (g₂ := fun _ => (t : ℝ) * v) hs1 hs2]
      have htv : geomPairExpect (fun _ => (t : ℝ) * v) = (t : ℝ) * v := by
        have := geomPairExpect_mul_left ((t : ℝ) * v) (fun _ => 1)
        rw [geomPairExpect_const_one, mul_one] at this; exact this
      rw [hvar, htv, Nat.cast_succ]
      ring
    exact ⟨hmean_eq, hvar_eq⟩

private theorem geomPairTupleExpect_markov_tilted (m : ℕ) {P : List ℕ → Prop} [DecidablePred P]
    {G : List ℕ → ℝ} (hG_nn : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G cs)
    (hG_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → G cs ≤ C * (10 / 9 : ℝ) ^ cs.sum)
    (hmaj : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → P cs → 1 ≤ G cs) :
    geomPairTupleExpect m (fun cs => if P cs then 1 else 0) ≤ geomPairTupleExpect m G := by
  obtain ⟨C, hC0, hC⟩ := hG_bd
  induction m generalizing P G C with
  | zero =>
    by_cases h0 : P []
    · simp only [geomPairTupleExpect, h0, ↓reduceIte]
      exact hmaj [] rfl (fun _ hc => by simp at hc) h0
    · simp only [geomPairTupleExpect, h0, ↓reduceIte]
      exact hG_nn [] rfl (fun _ hc => by simp at hc)
  | succ m ih =>
    simp only [geomPairTupleExpect]
    let lsub : ℕ → ℝ := fun c => geomPairTupleExpect m (fun cs => if P (c :: cs) then 1 else 0)
    let rsub : ℕ → ℝ := fun c => geomPairTupleExpect m (fun cs => G (c :: cs))
    have hpt : ∀ c, 2 ≤ c → lsub c ≤ rsub c := by
      intro c hc
      refine ih (hG_nn := fun cs hlen h2 => hG_nn (c :: cs) (by simp [hlen]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm])
        (C := C * (10 / 9 : ℝ) ^ c) (hC0 := by positivity)
        (hC := fun cs hlen h2 => by
          have := hC (c :: cs) (by simp [hlen]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
          rw [List.sum_cons, pow_add (10 / 9 : ℝ) c cs.sum] at this
          linarith)
        (hmaj := fun cs hlen h2 hPc => hmaj (c :: cs) (by simp [hlen]) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]) hPc)
    have hs1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * lsub (s + 2)) := by
      refine Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights 1)
        (Filter.Eventually.of_forall fun s => ?_)
      have h0 : 0 ≤ lsub (s + 2) := geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
      have h1 : lsub (s + 2) ≤ 1 := geomPairTupleExpect_le_const m 1 (by norm_num) _ fun _ _ _ => by
        split_ifs <;> constructor <;> norm_num
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hs2 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * rsub (s + 2)) := by
      have hdom := (summable_pair_pow_ratio (t := (10 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (C * (25 / 16 : ℝ) ^ m)
      refine Summable.of_norm_bounded_eventually_nat hdom (Filter.Eventually.of_forall fun s => ?_)
      have hbd := geomPairTupleExpect_tilted_abs_le m (fun cs => G ((s + 2) :: cs))
        (C * (10 / 9 : ℝ) ^ (s + 2)) (by positivity) fun cs hlen h2 => by
          have hnn := hG_nn ((s + 2) :: cs) (by simp [hlen]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
          have hub := hC ((s + 2) :: cs) (by simp [hlen]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
          rw [abs_of_nonneg hnn]
          rw [List.sum_cons, pow_add (10 / 9 : ℝ) (s + 2) cs.sum] at hub
          linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      calc
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * |rsub (s + 2)|
            ≤ ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (C * (10 / 9 : ℝ) ^ (s + 2) * (25 / 16 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (C * (25 / 16 : ℝ) ^ m) * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (10 / 9 : ℝ) ^ (s + 2)) := by
              ring
    exact hs1.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (hpt (s + 2) (by omega)) (by positivity)) hs2

/-- **Chebyshev Concentration (`geomPairTupleExpect_chebyshev`):**
    `ℙ(|cs.sum - 4t| ≥ D) ≤ 4t / D^2`. -/
theorem geomPairTupleExpect_chebyshev (t : ℕ) (D : ℝ) (hD : 0 < D) :
    geomPairTupleExpect t (fun cs => if D ≤ |(cs.sum : ℝ) - 4 * (t : ℝ)| then 1 else 0) ≤
      4 * (t : ℝ) / D ^ 2 := by
  classical
  have hmv := geomPairTupleExpect_iid_sum_mean_var t (fun c => (c : ℝ)) 4 4
    ⟨1, by norm_num, fun c => by rw [abs_of_nonneg (Nat.cast_nonneg c), one_mul]⟩
    geomPairExpect_mean geomPairExpect_sub_four_sq
  have hsum_id : ∀ cs : List ℕ, (cs.map (fun c : ℕ => (c : ℝ))).sum = (cs.sum : ℝ) := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.map_cons, List.sum_cons, List.sum_cons, ih, Nat.cast_add]
  simp_rw [hsum_id] at hmv
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
  have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ cs : List ℕ, cs.length = t → (∀ c ∈ cs, 2 ≤ c) →
      (((cs.sum : ℝ) - 4 * (t : ℝ)) ^ 2 / D ^ 2) ≤ C * (10 / 9 : ℝ) ^ cs.sum := by
    refine ⟨(2 * 100000 + 2 * (4 * (t : ℝ)) ^ 2 + 1) / D ^ 2, by positivity, fun cs _ _ => ?_⟩
    have hsq1 : ((cs.sum : ℝ) - 4 * (t : ℝ)) ^ 2 ≤ 2 * (cs.sum : ℝ) ^ 2 + 2 * (4 * (t : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((cs.sum : ℝ) + 4 * (t : ℝ))]
    have hnat2 := nat_sq_le_ten_ninth_pow cs.sum
    have hp1 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ cs.sum := one_le_pow₀ (by norm_num)
    have hnum : ((cs.sum : ℝ) - 4 * (t : ℝ)) ^ 2 ≤
        (2 * 100000 + 2 * (4 * (t : ℝ)) ^ 2 + 1) * (10 / 9 : ℝ) ^ cs.sum := by
      nlinarith [sq_nonneg (4 * (t : ℝ))]
    calc
      ((cs.sum : ℝ) - 4 * (t : ℝ)) ^ 2 / D ^ 2
          ≤ ((2 * 100000 + 2 * (4 * (t : ℝ)) ^ 2 + 1) * (10 / 9 : ℝ) ^ cs.sum) / D ^ 2 :=
            div_le_div_of_nonneg_right hnum hD2.le
      _ = (2 * 100000 + 2 * (4 * (t : ℝ)) ^ 2 + 1) / D ^ 2 * (10 / 9 : ℝ) ^ cs.sum := by ring
  have hmk := geomPairTupleExpect_markov_tilted t
    (P := fun cs => D ≤ |(cs.sum : ℝ) - 4 * (t : ℝ)|)
    (G := fun cs => ((cs.sum : ℝ) - 4 * (t : ℝ)) ^ 2 / D ^ 2)
    (fun _ _ _ => by positivity) hbd fun cs _ _ hge => by
      rw [le_div_iff₀ hD2, one_mul, ← sq_abs ((cs.sum : ℝ) - 4 * (t : ℝ))]
      exact pow_le_pow_left₀ hD.le hge 2
  have hdiv : geomPairTupleExpect t (fun cs => ((cs.sum : ℝ) - 4 * (t : ℝ)) ^ 2 / D ^ 2) =
      4 * (t : ℝ) / D ^ 2 := by
    have heq : (fun cs : List ℕ => ((cs.sum : ℝ) - 4 * (t : ℝ)) ^ 2 / D ^ 2) =
        fun cs => (D ^ 2)⁻¹ * ((cs.sum : ℝ) - (t : ℝ) * 4) ^ 2 := by
      funext cs; rw [div_eq_mul_inv]; ring
    rw [heq, geomPairTupleExpect_mul_const_left, hmv.2]
    ring
  exact hmk.trans_eq hdiv

/-- Exact mean of `c * 𝟏_{c ≥ 20}` under `geomPairExpect`: `422 / 524288 < 1 / 1000`. -/
theorem geomPairExpect_large_jump_mean :
    geomPairExpect (fun c => if 20 ≤ c then (c : ℝ) else 0) = 422 / 524288 := by
  unfold geomPairExpect
  have hsumm_all : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ((s + 2 : ℕ) : ℝ)) :=
    summable_pair_deg3 (fun s => ((s + 2 : ℕ) : ℝ)) fun s => by
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith [pow_nonneg hs0 2, pow_nonneg hs0 3]
  have hsumm_tail : Summable (fun s : ℕ =>
      ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (if 20 ≤ s + 2 then ((s + 2 : ℕ) : ℝ) else 0)) := by
    refine Summable.of_norm_bounded_eventually_nat hsumm_all (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_zero, mul_zero]
      positivity
  have hsp_all := hsumm_all.sum_add_tsum_nat_add 18
  have hsp_tail := hsumm_tail.sum_add_tsum_nat_add 18
  have hhead_tail : ∑ r ∈ Finset.range 18,
      ((r + 1 : ℝ) * (1 / 2 : ℝ) ^ (r + 2)) * (if 20 ≤ r + 2 then ((r + 2 : ℕ) : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr18 := Finset.mem_range.mp hr
    have h20 : ¬ (20 ≤ r + 2) := by omega
    rw [if_neg h20, mul_zero]
  have heq_shift : (∑' i : ℕ, (((i + 18 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (i + 18 + 2) *
      (if 20 ≤ i + 18 + 2 then ((i + 18 + 2 : ℕ) : ℝ) else 0)) =
      ∑' i : ℕ, (((i + 18 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (i + 18 + 2) * ((i + 18 + 2 : ℕ) : ℝ) := by
    refine tsum_congr fun i => ?_
    have h20 : 20 ≤ i + 18 + 2 := by omega
    rw [if_pos h20]
  have hall_val : (∑' k : ℕ, ((k + 1 : ℝ) * (1 / 2 : ℝ) ^ (k + 2)) * ((k + 2 : ℕ) : ℝ)) = 4 := by
    simpa [geomPairExpect] using geomPairExpect_mean
  rw [hhead_tail, zero_add] at hsp_tail
  have hpart18 := pair_partial_sum_one 18
  have hhead_all : ∑ r ∈ Finset.range 18,
      ((r + 1 : ℝ) * (1 / 2 : ℝ) ^ (r + 2)) * ((r + 2 : ℕ) : ℝ) = 4 - 422 / 524288 := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using hpart18.trans (by norm_num)
  rw [hhead_all, hall_val] at hsp_all
  rw [← hsp_tail, heq_shift]
  linarith

/-- **Chebyshev Large-Jump Tail (`c ≥ 20`):**
    `ℙ(∑ (if 20 ≤ c then c else 0) ≥ (t : ℝ) / 500) ≤ 20000000 / t`. -/
theorem geomPairTupleExpect_large_jump_tail (t : ℕ) (ht : 1 ≤ t) :
    geomPairTupleExpect t (fun cs =>
      if (t : ℝ) / 500 ≤ ((cs.map (fun c => if 20 ≤ c then c else 0)).sum : ℝ) then 1 else 0) ≤
      20000000 / (t : ℝ) := by
  classical
  let h : ℕ → ℝ := fun c => if 20 ≤ c then (c : ℝ) else 0
  set μ : ℝ := geomPairExpect h
  set v : ℝ := geomPairExpect (fun c => (h c - μ) ^ 2)
  have hμ_eq : μ = 422 / 524288 := geomPairExpect_large_jump_mean
  have hμ_lt : μ ≤ 1 / 1000 := by rw [hμ_eq]; norm_num
  have hμ_nn : 0 ≤ μ := by rw [hμ_eq]; norm_num
  have hv_le : v ≤ 20 := by
    have hpt : ∀ s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (h (s + 2) - μ) ^ 2 ≤
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ((s + 2 : ℕ) : ℝ) ^ 2 := by
      intro s
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      dsimp [h]
      by_cases h20 : 20 ≤ s + 2
      · rw [if_pos h20]
        have hs2 : (20 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) := by exact_mod_cast h20
        have hdiff_nn : 0 ≤ ((s + 2 : ℕ) : ℝ) - μ := by linarith
        have hdiff_le : ((s + 2 : ℕ) : ℝ) - μ ≤ ((s + 2 : ℕ) : ℝ) := by linarith
        exact pow_le_pow_left₀ hdiff_nn hdiff_le 2
      · rw [if_neg h20, zero_sub, neg_sq]
        have h2 : (2 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ s + 2)
        have hsq : μ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hμ_nn hμ_lt 2
        nlinarith
    have hs1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (h (s + 2) - μ) ^ 2) := by
      refine Summable.of_norm_bounded_eventually_nat (summable_pair_deg3 (fun s => ((s + 2 : ℕ) : ℝ) ^ 2) fun s => by
        have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith [pow_nonneg hs0 2, pow_nonneg hs0 3])
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
          exact hpt s)
    have hs2 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ((s + 2 : ℕ) : ℝ) ^ 2) :=
      summable_pair_deg3 _ fun s => by
        have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith [pow_nonneg hs0 2, pow_nonneg hs0 3]
    calc
      v = ∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (h (s + 2) - μ) ^ 2 := rfl
      _ ≤ ∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * ((s + 2 : ℕ) : ℝ) ^ 2 :=
            hs1.tsum_le_tsum hpt hs2
      _ = geomPairExpect (fun c => (c : ℝ) ^ 2) := rfl
      _ = 20 := geomPairExpect_sq
  have hmv := geomPairTupleExpect_iid_sum_mean_var t h μ v
    ⟨1, by norm_num, fun c => by
      dsimp [h]; split_ifs
      · rw [abs_of_nonneg (Nat.cast_nonneg c), one_mul]
      · simp [Nat.cast_nonneg c]⟩
    rfl rfl
  have hsum_cast : ∀ cs : List ℕ, (cs.map h).sum = ((cs.map (fun c => if 20 ≤ c then c else 0)).sum : ℝ) := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, ih, h]
      push_cast
      rfl
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  set D : ℝ := (t : ℝ) / 1000
  have hD_pos : 0 < D := by positivity
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD_pos
  have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ cs : List ℕ, cs.length = t → (∀ c ∈ cs, 2 ≤ c) →
      ((cs.map h).sum - (t : ℝ) * μ) ^ 2 / D ^ 2 ≤ C * (10 / 9 : ℝ) ^ cs.sum := by
    refine ⟨(2 * 100000 + 2 * ((t : ℝ) * μ) ^ 2 + 1) / D ^ 2, by positivity, fun cs _ _ => ?_⟩
    have hle_sum_all : ∀ l : List ℕ, |(l.map h).sum| ≤ (l.sum : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons c l ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        have hc_le : |h c| ≤ (c : ℝ) := by
          dsimp [h]
          split_ifs
          · rw [abs_of_nonneg (Nat.cast_nonneg c)]
          · simp [Nat.cast_nonneg c]
        linarith [abs_add_le (h c) (l.map h).sum]
    have hle_sum : |(cs.map h).sum| ≤ (cs.sum : ℝ) := hle_sum_all cs
    have hsq1 : ((cs.map h).sum - (t : ℝ) * μ) ^ 2 ≤ 2 * (cs.map h).sum ^ 2 + 2 * ((t : ℝ) * μ) ^ 2 := by
      nlinarith [sq_nonneg ((cs.map h).sum + (t : ℝ) * μ)]
    have hsq2 : (cs.map h).sum ^ 2 ≤ (cs.sum : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle_sum 2
    have hnat2 := nat_sq_le_ten_ninth_pow cs.sum
    have hp1 : (1 : ℝ) ≤ (10 / 9 : ℝ) ^ cs.sum := one_le_pow₀ (by norm_num)
    have hnum : ((cs.map h).sum - (t : ℝ) * μ) ^ 2 ≤
        (2 * 100000 + 2 * ((t : ℝ) * μ) ^ 2 + 1) * (10 / 9 : ℝ) ^ cs.sum := by
      nlinarith [sq_nonneg ((t : ℝ) * μ)]
    calc
      ((cs.map h).sum - (t : ℝ) * μ) ^ 2 / D ^ 2
          ≤ ((2 * 100000 + 2 * ((t : ℝ) * μ) ^ 2 + 1) * (10 / 9 : ℝ) ^ cs.sum) / D ^ 2 :=
            div_le_div_of_nonneg_right hnum hD2.le
      _ = (2 * 100000 + 2 * ((t : ℝ) * μ) ^ 2 + 1) / D ^ 2 * (10 / 9 : ℝ) ^ cs.sum := by ring
  have hmk := geomPairTupleExpect_markov_tilted t
    (P := fun cs => (t : ℝ) / 500 ≤ ((cs.map (fun c => if 20 ≤ c then c else 0)).sum : ℝ))
    (G := fun cs => ((cs.map h).sum - (t : ℝ) * μ) ^ 2 / D ^ 2)
    (fun _ _ _ => by positivity) hbd fun cs _ _ hge => by
      rw [← hsum_cast] at hge
      have hdev : D ≤ |(cs.map h).sum - (t : ℝ) * μ| := by
        have h1 : (t : ℝ) * μ ≤ (t : ℝ) / 1000 := by
          have := mul_le_mul_of_nonneg_left hμ_lt ht_pos.le
          linarith
        have hdiff : D ≤ (cs.map h).sum - (t : ℝ) * μ := by dsimp [D]; linarith
        exact le_trans hdiff (le_abs_self _)
      rw [le_div_iff₀ hD2, one_mul, ← sq_abs ((cs.map h).sum - (t : ℝ) * μ)]
      exact pow_le_pow_left₀ hD_pos.le hdev 2
  have hdiv : geomPairTupleExpect t (fun cs => ((cs.map h).sum - (t : ℝ) * μ) ^ 2 / D ^ 2) =
      (t : ℝ) * v / D ^ 2 := by
    have heq : (fun cs : List ℕ => ((cs.map h).sum - (t : ℝ) * μ) ^ 2 / D ^ 2) =
        fun cs => (D ^ 2)⁻¹ * ((cs.map h).sum - (t : ℝ) * μ) ^ 2 := by
      funext cs; rw [div_eq_mul_inv, mul_comm]
    rw [heq, geomPairTupleExpect_mul_const_left, hmv.2]
    ring
  have hfin : (t : ℝ) * v / D ^ 2 ≤ 20000000 / (t : ℝ) := by
    have hnum_le : (t : ℝ) * v ≤ (t : ℝ) * 20 := mul_le_mul_of_nonneg_left hv_le ht_pos.le
    calc
      (t : ℝ) * v / D ^ 2 ≤ (t : ℝ) * 20 / D ^ 2 := div_le_div_of_nonneg_right hnum_le hD2.le
      _ = 20000000 / (t : ℝ) := by dsimp [D]; field_simp [ht_pos.ne']; norm_num
  exact le_trans (hmk.trans_eq hdiv) hfin

/-! ## 4. Non-Vacuity Above `2^27` -/

/-- Explicit `> 2^27` witness (`3^20 > 2^27`) for central-binomial anti-concentration and
    white-step contraction. -/
example :
    2 ^ 27 < 3 ^ 20 ∧
    Nat.choose (2 * 20) 20 ^ 2 * (2 * 20 + 1) ≤ 16 ^ 20 ∧
    0 < whiteBeta ∧ whiteBeta < 1 := by
  exact ⟨by norm_num, centralBinom_sq_mul_le 20, whiteBeta_pos_lt_one⟩

end
end CollatzAnalytic
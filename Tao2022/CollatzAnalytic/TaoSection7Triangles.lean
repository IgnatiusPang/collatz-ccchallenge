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
# [Tao (2022), Section 7] Black/White Partition, Triangles & Lemma 7.2 / Lemma 7.4

Formalizes the modular Fourier-geometric setup of Section 7 (`tao2022` in `references.md`):

1. **Centered Modular Representatives & Black/White Sets (`projMod3Pow`, `symRep`, `taoTheta`, `isBlack`, `isWhite`):**
   Proves the canonical `(sgn, u, l_Δ)` triangle factorization, the right-wall white moat
   (`white_moat_right_of_wall`), small-jump invariance (`black_step_small_jump_same_wall`),
   cross-triangle congruences (`black_diff_wall_congruence`), and cell uniqueness (`long_triangle_cell_unique`).
2. **White-Point Contraction & `TaoTriangle` Partition (`tao_lemma_7_2`, `tao_lemma_7_4_black_partition`):**
   Establishes white-point `c = 3` pair cancellation (`whiteRho < 1`), the supermartingale reduction
   `norm_syracIterChar_shift_le_pair_expect`, and the canonical `TaoTriangle` geometry (`Lemma 7.4`).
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

/-! ## 3. Tao Section 7 Black/White Sets, `TaoTriangle` & Lemmas 7.2, 7.4 -/

/-- Superpolynomial decay predicate for `syracIterCharAt` across all levels `1 ≤ N ≤ m`. -/
def AllLevelFourierDecay : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N m : ℕ, 1 ≤ N → N ≤ m →
    ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val →
      ‖syracIterCharAt N m ξ‖ ≤ C * (N : ℝ) ^ (-(A : ℝ))

/-- Normalized centered phase `θ_{n,k}(l) ∈ [-1/2, 1/2]` at level `k ≤ n`. -/
def taoTheta (n k : ℕ) (hk : k ≤ n) (l : ℕ) (ξ : ZMod (3 ^ n)) : ℝ :=
  (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) : ℝ) / ((3 : ℝ) ^ k)

theorem abs_taoTheta_le_half (n k : ℕ) (hk : k ≤ n) (l : ℕ) (ξ : ZMod (3 ^ n)) :
    |taoTheta n k hk l ξ| ≤ 1 / 2 := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have h2 := two_mul_abs_symRep_le (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := pow_pos (by norm_num) k
  have h2r : 2 * |(symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) : ℝ)| ≤ (3 : ℝ) ^ k := by
    exact_mod_cast h2
  unfold taoTheta
  rw [abs_div, abs_of_pos h3pos, div_le_iff₀ h3pos]
  linarith

/-- White point set at real threshold `ε` (using pair step `j`, position `l`, remaining level `n - 2 * j`). -/
def isWhiteSet (n : ℕ) (ξ : ZMod (3 ^ n)) (ε : ℝ) : Set (ℕ × ℕ) :=
  {p | ∃ h : 2 * p.1 < n, ε ≤ |taoTheta n (n - 2 * p.1) (by omega) p.2 ξ|}

/-- Black point set at real threshold `ε`. -/
def isBlackSet (n : ℕ) (ξ : ZMod (3 ^ n)) (ε : ℝ) : Set (ℕ × ℕ) :=
  {p | ∃ h : 2 * p.1 < n, |taoTheta n (n - 2 * p.1) (by omega) p.2 ξ| < ε}

/-- Weakly black condition at scale `(j, l)` (allowing small neighborhood `±2`). -/
def isWeaklyBlack (n : ℕ) (ξ : ZMod (3 ^ n)) (ε : ℝ) (j l : ℕ) : Prop :=
  ∃ j' l', j' ≤ j + 1 ∧ j ≤ j' + 1 ∧ l' ≤ l + 4 ∧ l ≤ l' + 4 ∧ (j', l') ∈ isBlackSet n ξ ε

/-- Canonical threshold constant `3 ^ (-12)` matching `isBlack` / `isWhite`. -/
def taoThetaEps : ℝ := (3 : ℝ) ^ (-(12 : ℤ))

theorem taoThetaEps_pos : 0 < taoThetaEps := by
  unfold taoThetaEps
  positivity

/-- Public pair-step reduction inequality from `syracIterShiftChar`. -/
theorem syracIterShiftChar_pair_step_le (n t L m rem : ℕ) (ht : t + 2 ≤ n) (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftChar n t L (2 * (m + 1) + rem) ξ‖ ≤
      geomPairExpect (fun c => geomPairFactor n (n - t) L c ξ *
        ‖syracIterShiftChar n (t + 2) (L + c) (2 * m + rem) ξ‖) :=
  syracIterShiftChar_pair_le_expect n t L m rem (by omega) ξ

/-- **Tao (2022), Lemma 7.2:** White-point pair cancellation (`whiteRho < 1`) and
    black-point right-wall + moat structure (`|symRep| < 3^(k - 12)`). -/
theorem tao_lemma_7_2 {n k l : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    (isWhite n k (l + 2) ξ → geomPairFactor n k l 3 ξ ≤ whiteRho) ∧
    (isBlack n k l ξ →
      ∃ q : ℤ,
        let r := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
        let l_wall := l + val2 r.natAbs
        q % 2 ≠ 0 ∧ r = (2 : ℤ) ^ (l_wall - l) * q ∧ l ≤ l_wall ∧
        (∀ t : ℕ, l_wall + 1 ≤ t → t ≤ l_wall + 19 →
          (3 : ℤ) ^ (k - 14) ≤
            |symRep (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ t))|)) := by
  refine ⟨fun hw => ?_, fun hb => ?_⟩
  · exact geomPairFactor_white_three_le (by omega) hk ξ hw.2.2
  · have hb_lt1 : |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))| < (3 : ℤ) ^ (k - 1) :=
      lt_trans hb.2.2 (pow_lt_pow_right₀ (by norm_num) (by omega))
    have hcw := black_canonical_wall (by omega) hk hξ hb_lt1
    set r := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
    set d := val2 r.natAbs
    set u := oddPart r.natAbs
    let q : ℤ := if 0 ≤ r then (u : ℤ) else -(u : ℤ)
    have hr_ne : r ≠ 0 := symRep_unit_ne_zero (by omega) hk hξ
    have hr_pos_abs : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
    have hfact : 2 ^ d * u = r.natAbs := two_pow_val2_mul_oddPart r.natAbs hr_pos_abs
    have hu_odd : u % 2 = 1 := hcw.1
    have hq_odd : q % 2 ≠ 0 := by
      dsimp [q]
      split_ifs <;> omega
    have hr_eq : r = (2 : ℤ) ^ (l + d - l) * q := by
      have hdiff : l + d - l = d := by omega
      rw [hdiff]
      have hnat : ((2 ^ d * u : ℕ) : ℤ) = (r.natAbs : ℤ) := congrArg Nat.cast hfact
      dsimp [q]
      split_ifs with hr0
      · rw [Int.natAbs_of_nonneg hr0] at hnat
        push_cast at hnat
        linarith
      · have hrneg : r ≤ 0 := le_of_not_ge hr0
        have hneg : (r.natAbs : ℤ) = -r := by omega
        rw [hneg] at hnat
        push_cast at hnat
        linarith
    have hwall_eq : symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d))) = q := hcw.2.2
    have hwall_odd :
        (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d)))).natAbs % 2 = 1 := by
      rw [hwall_eq]
      have hqnat : q.natAbs = u := by
        dsimp [q]
        split_ifs <;> simp
      rw [hqnat]
      exact hu_odd
    have hwall_bd :
        |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d)))| < (3 : ℤ) ^ (k - 12) := by
      rw [hwall_eq]
      have hq_abs : |q| = (u : ℤ) := by
        dsimp [q]
        split_ifs <;> simp
      have hr_abs : |r| = (2 : ℤ) ^ d * (u : ℤ) := by
        calc
          |r| = (r.natAbs : ℤ) := Int.abs_eq_natAbs r
          _ = ((2 ^ d * u : ℕ) : ℤ) := by rw [hfact]
          _ = (2 : ℤ) ^ d * (u : ℤ) := by push_cast; rfl
      have h1 : 1 ≤ (2 : ℤ) ^ d := by
        have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
        exact_mod_cast this
      have hle_ur : (u : ℤ) ≤ |r| := by nlinarith [Int.natCast_nonneg u]
      exact lt_of_le_of_lt (hq_abs ▸ hle_ur) hb.2.2
    refine ⟨q, hq_odd, hr_eq, Nat.le_add_right l d, fun t ht_lo ht_hi => ?_⟩
    have hc1 : 1 ≤ t - (l + d) := by omega
    have hc19 : t - (l + d) ≤ 19 := by omega
    have ht_eq : l + d + (t - (l + d)) = t := by omega
    simpa [ht_eq] using white_moat_right_of_wall hk15 hk hc1 hc19 ξ hwall_odd hwall_bd

/-- **Tao (2022), Proposition 7.1 (White-point pair contraction):**
    at any white point `(n - t, L + 2)` (`13 ≤ n - t`), one pair step contracts the additive
    `whiteBeta ^ R' + ind` bound from `R'` to `R' + 1`. -/
theorem tao_proposition_7_1_white_bound {n t L m rem R' : ℕ} {ξ : ZMod (3 ^ n)}
    (_ht2 : t + 2 ≤ n) (hwhite : isWhite n (n - t) (L + 2) ξ)
    (rest ind : ℕ → ℝ)
    (hrest_bd : ∀ c, 2 ≤ c → 0 ≤ rest c ∧ rest c ≤ 1)
    (hind_bd : ∀ c, 2 ≤ c → 0 ≤ ind c ∧ ind c ≤ 1)
    (hrec : ∀ s : ℕ, rest (s + 2) ≤ whiteBeta ^ R' + ind (s + 2))
    (hpair : ‖syracIterShiftChar n t L (2 * (m + 1) + rem) ξ‖ ≤
      geomPairExpect (fun c => geomPairFactor n (n - t) L c ξ * rest c)) :
    ‖syracIterShiftChar n t L (2 * (m + 1) + rem) ξ‖ ≤
      whiteBeta ^ (R' + 1) + geomPairExpect ind := by
  exact le_trans hpair
    (geomPairExpect_white_step_aux hwhite.1 hwhite.2.1 ξ hwhite.2.2 rest ind hrest_bd hind_bd hrec)

/-- **One-step uniform contraction at a white point (`geomPairExpect` ≤ `whiteBeta`).** -/
theorem tao_white_pair_step_le_whiteBeta {n t L m rem : ℕ} {ξ : ZMod (3 ^ n)}
    (ht2 : t + 2 ≤ n) (hwhite : isWhite n (n - t) (L + 2) ξ) :
    ‖syracIterShiftChar n t L (2 * (m + 1) + rem) ξ‖ ≤ whiteBeta := by
  let rest : ℕ → ℝ := fun c => ‖syracIterShiftChar n (t + 2) (L + c) (2 * m + rem) ξ‖
  have hrest_bd : ∀ c, 2 ≤ c → 0 ≤ rest c ∧ rest c ≤ 1 := fun c _ =>
    ⟨norm_nonneg _, norm_syracIterShiftChar_le_one n (t + 2) (L + c) (2 * m + rem) ξ⟩
  have h0_bd : ∀ c, 2 ≤ c → 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 := fun _ _ => ⟨le_rfl, zero_le_one⟩
  have hrec0 : ∀ s : ℕ, rest (s + 2) ≤ whiteBeta ^ 0 + (0 : ℝ) := fun s => by
    simpa [pow_zero] using (hrest_bd (s + 2) (by omega)).2
  have hle := tao_proposition_7_1_white_bound (R' := 0) ht2 hwhite rest (fun _ => 0) hrest_bd h0_bd hrec0
    (syracIterShiftChar_pair_step_le n t L m rem ht2 ξ)
  rw [zero_add, pow_one] at hle
  have hge0 : geomPairExpect (fun _ => (0 : ℝ)) ≤ 0 :=
    geomPairExpect_le_const 0 le_rfl _ fun _ _ => by simp
  linarith [hle, hge0]

/-- Canonical black triangle data in Section 7: right wall `l_wall`, base level `k_base`, apex level `k_top`. -/
structure TaoTriangle where
  k_base : ℕ
  k_top : ℕ
  l_wall : ℕ
  hk : k_base ≤ k_top

/-- Membership of `(k, l)` inside the canonical triangle associated with a black cell. -/
def TaoTriangle.contains (Δ : TaoTriangle) (k l : ℕ) : Prop :=
  Δ.k_base ≤ k ∧ k ≤ Δ.k_top ∧ l ≤ Δ.l_wall

/-- **Tao (2022), Lemma 7.4 (Triangle partition & right-wall uniqueness):**
    every black point `(k, l)` (`15 ≤ k ≤ n`) determines a canonical `TaoTriangle` whose right wall
    `l_wall` satisfies small-jump invariance, white-moat separation (`1 ≤ c ≤ 19`), and
    long-triangle uniqueness (`long_triangle_cell_unique`). -/
theorem tao_lemma_7_4_black_partition {n k l : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k l ξ) :
    ∃ Δ : TaoTriangle, Δ.k_base = k - 12 ∧ Δ.k_top = k ∧
      Δ.l_wall = l + val2 (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))).natAbs ∧
      Δ.contains k l ∧
      (∀ d : ℕ, l + d ≤ Δ.l_wall →
        symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d))) =
          symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) / (2 : ℤ) ^ d ∧
        l + d + val2 (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d)))).natAbs = Δ.l_wall) ∧
      (∀ t : ℕ, Δ.l_wall + 1 ≤ t → t ≤ Δ.l_wall + 19 →
        (3 : ℤ) ^ (k - 14) ≤
          |symRep (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ t))|) := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have hk1 : 1 ≤ k := by omega
  set r := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
  set v := val2 r.natAbs
  set u := oddPart r.natAbs
  have hr_ne : r ≠ 0 := symRep_unit_ne_zero hk1 hk hξ
  have hr_pos_abs : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
  have hfact : 2 ^ v * u = r.natAbs := two_pow_val2_mul_oddPart r.natAbs hr_pos_abs
  have hu_odd : u % 2 = 1 := oddPart_odd r.natAbs hr_pos_abs
  have hb_lt1 : |r| < (3 : ℤ) ^ (k - 1) :=
    lt_trans hb.2.2 (pow_lt_pow_right₀ (by norm_num) (by omega))
  have hcw := black_canonical_wall hk1 hk hξ hb_lt1
  have hle : l ≤ l + v := Nat.le_add_right l v
  refine ⟨⟨k - 12, k, l + v, by omega⟩, rfl, rfl, rfl, ⟨Nat.sub_le k 12, le_rfl, hle⟩,
    fun d hd_wall => ?_, fun t ht_lo ht_hi => ?_⟩
  · have hd_le : d ≤ v := by dsimp at hd_wall; omega
    set rem := v - d
    have hvd : v = d + rem := by omega
    let q : ℤ := if 0 ≤ r then ((2 ^ rem * u : ℕ) : ℤ) else -((2 ^ rem * u : ℕ) : ℤ)
    have hmul_q : (2 : ℤ) ^ d * q = r := by
      have hnat : ((2 ^ v * u : ℕ) : ℤ) = (r.natAbs : ℤ) := congrArg Nat.cast hfact
      have hnat' : (2 : ℤ) ^ d * ((2 ^ rem * u : ℕ) : ℤ) = (r.natAbs : ℤ) := by
        calc
          (2 : ℤ) ^ d * ((2 ^ rem * u : ℕ) : ℤ) = ((2 ^ (d + rem) * u : ℕ) : ℤ) := by
            push_cast; rw [pow_add]; ring
          _ = ((2 ^ v * u : ℕ) : ℤ) := by rw [← hvd]
          _ = (r.natAbs : ℤ) := hnat
      dsimp [q]
      split_ifs with hr0
      · rw [Int.natAbs_of_nonneg hr0] at hnat'
        exact hnat'
      · have hrneg : r ≤ 0 := le_of_not_ge hr0
        have hneg : (r.natAbs : ℤ) = -r := by omega
        rw [hneg] at hnat'
        push_cast at hnat' ⊢
        linarith
    have hz_eq : ((q : ℤ) : ZMod (3 ^ k)) =
        projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d)) := by
      have hmul_z : ((2 : ZMod (3 ^ k)) ^ d * (q : ZMod (3 ^ k))) = (r : ZMod (3 ^ k)) := by
        have hc := congrArg (Int.cast : ℤ → ZMod (3 ^ k)) hmul_q
        push_cast at hc
        exact hc
      rw [symRep_zmod] at hmul_z
      have hhalf_k : projMod3Pow n k hk (halfMod3Pow n) = halfMod3Pow k := projMod3Pow_halfMod3Pow n k hk
      have hinv : (halfMod3Pow k) ^ d * (2 : ZMod (3 ^ k)) ^ d = 1 := by
        rw [← mul_pow, mul_comm (halfMod3Pow k) 2, two_mul_halfMod3Pow, one_pow]
      calc
        (q : ZMod (3 ^ k)) = ((halfMod3Pow k) ^ d * (2 : ZMod (3 ^ k)) ^ d) * (q : ZMod (3 ^ k)) := by
          rw [hinv, one_mul]
        _ = (halfMod3Pow k) ^ d * ((2 : ZMod (3 ^ k)) ^ d * (q : ZMod (3 ^ k))) := mul_assoc _ _ _
        _ = (halfMod3Pow k) ^ d * projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l) := by rw [hmul_z]
        _ = (halfMod3Pow k) ^ d * (projMod3Pow n k hk ξ * (halfMod3Pow k) ^ l) := by
          rw [map_mul, map_pow, hhalf_k]
        _ = projMod3Pow n k hk ξ * (halfMod3Pow k) ^ (l + d) := by rw [pow_add]; ring
        _ = projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d)) := by rw [map_mul, map_pow, hhalf_k]
    have hq_abs_le : |q| ≤ |r| := by
      have hq_abs : |q| = ((2 ^ rem * u : ℕ) : ℤ) := by
        dsimp [q]
        split_ifs <;> simp
      have h1 : 1 ≤ (2 : ℤ) ^ d := by
        have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
        exact_mod_cast this
      have hr_abs : |r| = (2 : ℤ) ^ d * |q| := by
        rw [← hmul_q, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [abs_nonneg q]
    have h2small : 2 * |q| < (3 ^ k : ℤ) := by
      have hk_eq : (3 : ℤ) ^ k = 3 * (3 : ℤ) ^ (k - 1) := by
        conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add]
        ring
      linarith
    have hsym_q : symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d))) = q := by
      rw [← hz_eq]
      exact symRep_eq_of_abs_lt (3 ^ k) q h2small
    refine ⟨?_, ?_⟩
    · rw [hsym_q, ← hmul_q, mul_comm ((2 : ℤ) ^ d) q, Int.mul_ediv_cancel _ (by positivity)]
    · rw [hsym_q]
      have hq_ne : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hmul_q
        exact hr_ne hmul_q.symm
      have hqnat : q.natAbs = 2 ^ rem * u := by
        dsimp [q]
        split_ifs
        · norm_cast
        · rw [Int.natAbs_neg]
          norm_cast
      have hq_pos : 0 < q.natAbs := Int.natAbs_pos.mpr hq_ne
      have hfact_q := two_pow_val2_mul_oddPart q.natAbs hq_pos
      have huq_odd := oddPart_odd q.natAbs hq_pos
      rw [hqnat] at hfact_q huq_odd
      have hval_q : val2 q.natAbs = rem := by
        rw [hqnat]
        exact eq_of_two_pow_mul_odd huq_odd hu_odd hfact_q
      rw [hval_q]
      dsimp
      omega
  · set q_wall : ℤ := if 0 ≤ r then (u : ℤ) else -(u : ℤ)
    have hwall_eq : symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + v))) = q_wall :=
      hcw.2.2
    have hwall_odd :
        (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + v)))).natAbs % 2 = 1 := by
      rw [hwall_eq]
      have hqnat : q_wall.natAbs = u := by
        dsimp [q_wall]
        split_ifs <;> simp
      rw [hqnat]
      exact hu_odd
    have hwall_bd :
        |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + v)))| < (3 : ℤ) ^ (k - 12) := by
      rw [hwall_eq]
      have hq_abs : |q_wall| = (u : ℤ) := by
        dsimp [q_wall]
        split_ifs <;> simp
      have hr_abs : |r| = (2 : ℤ) ^ v * (u : ℤ) := by
        calc
          |r| = (r.natAbs : ℤ) := Int.abs_eq_natAbs r
          _ = ((2 ^ v * u : ℕ) : ℤ) := by rw [hfact]
          _ = (2 : ℤ) ^ v * (u : ℤ) := by push_cast; rfl
      have h1 : 1 ≤ (2 : ℤ) ^ v := by
        have : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by omega)
        exact_mod_cast this
      have hle_ur : (u : ℤ) ≤ |r| := by nlinarith [Int.natCast_nonneg u]
      exact lt_of_le_of_lt (hq_abs ▸ hle_ur) hb.2.2
    have hc1 : 1 ≤ t - (l + v) := by dsimp at ht_lo; omega
    have hc19 : t - (l + v) ≤ 19 := by dsimp at ht_hi; omega
    have ht_eq : l + v + (t - (l + v)) = t := by dsimp at ht_lo; omega
    simpa [ht_eq] using white_moat_right_of_wall hk15 hk hc1 hc19 ξ hwall_odd hwall_bd

end

#print axioms tao_lemma_7_2
#print axioms tao_proposition_7_1_white_bound
#print axioms tao_lemma_7_4_black_partition

end CollatzAnalytic


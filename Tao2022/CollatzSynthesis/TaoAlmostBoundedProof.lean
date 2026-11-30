/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.TaoSection6Reduction
import CollatzSynthesis.TaoLogAveragingReduction

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean CollatzAnalytic

noncomputable section

/-!
# Tao (2022), Sections 1, 2, 4 & 5 (Proposition 1.11 & Theorem 1.3): Unconditional Proof

Implements Milestone `M6` (`tao2019` Prop. 1.11 / Sec. 2 in `references.md`), deriving:
* Exact backward–forward Syracuse affine bijection (`backward_syracuse_bijection`);
* Harmonic odd-shell weight asymptotics and `2`-adic / `3`-adic arithmetic-progression sum bounds;
* Exponential Chernoff concentration of `syracuseValTuple` sums in `[2 * m - Δ_S, 2 * m + Δ_S]`;
* Coarse–fine Syracuse first-passage coupling (`syracuse_first_passage_stabilization`) via `M3`
  (`syracIterDist_fine_scale_osc_decay`) and `M2` (`geomRealTupleExpect_upper_chernoff_eleven_fifths`,
  `geomRealTupleExpect_lower_chernoff_pow`);
* Unconditional `theorem tao_almost_bounded_orbits : TaoAlmostBoundedOrbits` via `M1`, plus the
  explicit Barrier `B-06` pairing and `> 2 ^ 27` non-vacuity witness.
-/

/-! ## 1. Exact Backward–Forward Syracuse Bijection & Prefix-Good Scaled Bound -/

private theorem pow2_mul_odd_eq_cancel {a b u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (heq : 2 ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  have hpow : ∀ e : ℕ, 1 ≤ 2 ^ e := fun e => Nat.one_le_pow e 2 (by decide)
  have hodd_pow2_coprime : ∀ e x : ℕ, x % 2 = 1 → Nat.Coprime (2 ^ e) x := by
    intro e x hx
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hx)).pow_left e
  have ha_dvd : 2 ^ a ∣ 2 ^ b := (hodd_pow2_coprime a v hv).dvd_of_dvd_mul_right ⟨u, heq.symm⟩
  have hb_dvd : 2 ^ b ∣ 2 ^ a := (hodd_pow2_coprime b u hu).dvd_of_dvd_mul_right ⟨v, heq⟩
  have hpow_eq : 2 ^ a = 2 ^ b := Nat.dvd_antisymm ha_dvd hb_dvd
  have ha_eq_b : a = b := (Nat.pow_right_injective (by decide : 1 < 2)) hpow_eq
  subst ha_eq_b
  exact ⟨rfl, Nat.mul_left_cancel (hpow a) heq⟩

private theorem val2_oddPart_eq_of_eq {a u n : ℕ} (hu : u % 2 = 1) (h : 2 ^ a * u = n) :
    val2 n = a ∧ oddPart n = u := by
  have hn_pos : 0 < n := by
    have : 0 < 2 ^ a := Nat.pow_pos (by decide)
    have : 0 < u := by omega
    nlinarith
  exact pow2_mul_odd_eq_cancel (oddPart_odd n hn_pos) hu
    ((two_pow_val2_mul_oddPart n hn_pos).trans h.symm)

theorem forward_syracuse_scaled_eq (m n : ℕ) :
    2 ^ sumSyracuseVal m n * iterSyracuse m n =
      3 ^ m * n + syracIterScaledNat (sumSyracuseVal m n) (syracuseValTuple m n).reverse := by
  induction m generalizing n with
  | zero => simp [sumSyracuseVal, sumBelow, syracuseValTuple, iterSyracuse]
  | succ m ih =>
    have hsum_comm : sumSyracuseVal (m + 1) n =
        sumSyracuseVal m (syracuseStep n) + syracuseVal n := by
      have h := syracuseValTuple_sum (m + 1) n
      rw [syracuseValTuple_succ, List.sum_cons, syracuseValTuple_sum] at h
      omega
    have hrev : (syracuseValTuple (m + 1) n).reverse =
        (syracuseValTuple m (syracuseStep n)).reverse ++ [syracuseVal n] := by
      rw [syracuseValTuple_succ, List.reverse_cons]
    have hstep_fac : 2 ^ syracuseVal n * syracuseStep n = 3 * n + 1 :=
      two_pow_val2_mul_oddPart (3 * n + 1) (by omega)
    have hiter_comm : iterSyracuse (m + 1) n = iterSyracuse m (syracuseStep n) := rfl
    rw [hrev, hsum_comm]
    have hsum_rev : (syracuseValTuple m (syracuseStep n)).reverse.sum =
        sumSyracuseVal m (syracuseStep n) := by
      rw [List.sum_reverse, syracuseValTuple_sum]
    have hsnoc : syracIterScaledNat (sumSyracuseVal m (syracuseStep n) + syracuseVal n)
        ((syracuseValTuple m (syracuseStep n)).reverse ++ [syracuseVal n]) =
        2 ^ syracuseVal n * syracIterScaledNat (sumSyracuseVal m (syracuseStep n))
          (syracuseValTuple m (syracuseStep n)).reverse +
        3 ^ m := by
      have hl := syracIterScaledNat_snoc (syracuseValTuple m (syracuseStep n)).reverse (syracuseVal n)
      rwa [hsum_rev, List.length_reverse, syracuseValTuple_length] at hl
    rw [hsnoc, pow_add, pow_succ', hiter_comm]
    calc (2 ^ sumSyracuseVal m (syracuseStep n) * 2 ^ syracuseVal n) * iterSyracuse m (syracuseStep n)
        = 2 ^ syracuseVal n * (2 ^ sumSyracuseVal m (syracuseStep n) * iterSyracuse m (syracuseStep n)) := by
          ring
      _ = 2 ^ syracuseVal n * (3 ^ m * syracuseStep n +
            syracIterScaledNat (sumSyracuseVal m (syracuseStep n))
              (syracuseValTuple m (syracuseStep n)).reverse) := by rw [ih (syracuseStep n)]
      _ = 3 ^ m * (2 ^ syracuseVal n * syracuseStep n) +
            2 ^ syracuseVal n * syracIterScaledNat (sumSyracuseVal m (syracuseStep n))
              (syracuseValTuple m (syracuseStep n)).reverse := by ring
      _ = 3 ^ m * (3 * n + 1) +
            2 ^ syracuseVal n * syracIterScaledNat (sumSyracuseVal m (syracuseStep n))
              (syracuseValTuple m (syracuseStep n)).reverse := by rw [hstep_fac]
      _ = 3 * 3 ^ m * n +
            (2 ^ syracuseVal n * syracIterScaledNat (sumSyracuseVal m (syracuseStep n))
              (syracuseValTuple m (syracuseStep n)).reverse + 3 ^ m) := by ring

private theorem backward_syracuse_converse :
    ∀ (l : List ℕ) (n z : ℕ), 1 ≤ n → n % 2 = 1 → 1 ≤ z → z % 2 = 1 →
      (∀ a ∈ l, 1 ≤ a) →
      3 ^ l.length * n + syracIterScaledNat l.sum l = 2 ^ l.sum * z →
      (syracuseValTuple l.length n).reverse = l ∧ iterSyracuse l.length n = z := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro n z _ _ _ _ _ h
    simp only [List.length_nil, pow_zero, one_mul, List.sum_nil, syracIterScaledNat_nil, add_zero] at h
    exact ⟨rfl, h⟩
  | append_singleton l a ih =>
    intro n z hn_pos hn_odd hz_pos hz_odd hpos h
    have ha : 1 ≤ a := hpos a (by simp)
    have hpos' : ∀ b ∈ l, 1 ≤ b := fun b hb => hpos b (by simp [hb])
    have hsnoc := syracIterScaledNat_snoc l a
    simp only [List.length_append, List.length_singleton, List.sum_append, List.sum_singleton] at h ⊢
    rw [hsnoc] at h
    have h2S_gt : syracIterScaledNat l.sum l < 2 ^ l.sum * z := by
      have hpow_split : 2 ^ (l.sum + a) * z = 2 ^ a * (2 ^ l.sum * z) := by rw [pow_add]; ring
      rw [hpow_split] at h
      have h3_pos : 0 < 3 ^ (l.length + 1) := Nat.pow_pos (by decide)
      have hterm_pos : 0 < 3 ^ (l.length + 1) * n := Nat.mul_pos h3_pos hn_pos
      by_contra hle
      have hle' : 2 ^ l.sum * z ≤ syracIterScaledNat l.sum l := by omega
      have hmul_le : 2 ^ a * (2 ^ l.sum * z) ≤ 2 ^ a * syracIterScaledNat l.sum l :=
        Nat.mul_le_mul_left (2 ^ a) hle'
      omega
    have hsub_odd : (2 ^ l.sum * z - syracIterScaledNat l.sum l) % 2 = 1 := by
      cases l with
      | nil => simp [hz_odd]
      | cons b l' =>
        have hsum_pos : 1 ≤ (b :: l').sum := by
          have hb := hpos' b (by simp)
          simp only [List.sum_cons]; omega
        have h2_even : (2 ^ (b :: l').sum * z) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow 2 hsum_pos) z)
        have hs_odd := syracIterScaledNat_odd_of_ne_nil (by simp) hpos'
        omega
    have h3_odd : (3 ^ l.length) % 2 = 1 := by
      have : ∀ e : ℕ, 3 ^ e % 2 = 1 := fun e => by
        induction e with | zero => decide | succ e ihe => rw [pow_succ]; omega
      exact this _
    have hmul_eq : 3 ^ l.length * (3 * n + 1) =
        2 ^ a * (2 ^ l.sum * z - syracIterScaledNat l.sum l) := by
      rw [pow_succ'] at h
      have : 3 ^ l.length * (3 * n + 1) + 2 ^ a * syracIterScaledNat l.sum l =
          2 ^ a * (2 ^ l.sum * z) := by
        calc 3 ^ l.length * (3 * n + 1) + 2 ^ a * syracIterScaledNat l.sum l
            = 3 * 3 ^ l.length * n + (2 ^ a * syracIterScaledNat l.sum l + 3 ^ l.length) := by ring
          _ = 2 ^ (l.sum + a) * z := h
          _ = 2 ^ a * (2 ^ l.sum * z) := by rw [pow_add]; ring
      rw [Nat.mul_sub_left_distrib]
      omega
    have h3_cop : Nat.Coprime (3 ^ l.length) (2 ^ a) :=
      (by decide : Nat.Coprime 3 2).pow l.length a
    obtain ⟨n', hn'_eq⟩ := h3_cop.dvd_of_dvd_mul_left ⟨3 * n + 1, hmul_eq.symm⟩
    have hn'_odd : n' % 2 = 1 := by
      by_contra hev
      have hm0 : n' % 2 = 0 := by omega
      have hmul_even : (3 ^ l.length * n') % 2 = 0 := by
        rw [Nat.mul_mod, hm0, mul_zero, Nat.zero_mod]
      rw [← hn'_eq] at hmul_even
      omega
    have hstep_eq : 2 ^ a * n' = 3 * n + 1 := by
      have hpos3 : 0 < 3 ^ l.length := Nat.pow_pos (by decide)
      have hmul3 : 3 ^ l.length * (2 ^ a * n') = 3 ^ l.length * (3 * n + 1) := by
        calc 3 ^ l.length * (2 ^ a * n') = 2 ^ a * (3 ^ l.length * n') := by ring
          _ = 2 ^ a * (2 ^ l.sum * z - syracIterScaledNat l.sum l) := by rw [← hn'_eq]
          _ = 3 ^ l.length * (3 * n + 1) := hmul_eq.symm
      exact Nat.mul_left_cancel hpos3 hmul3
    obtain ⟨hval_eq, hstep_is_n'⟩ := val2_oddPart_eq_of_eq hn'_odd hstep_eq
    have ha_syr : syracuseVal n = a := hval_eq
    have hs_syr : syracuseStep n = n' := hstep_is_n'
    have hnext : 3 ^ l.length * syracuseStep n + syracIterScaledNat l.sum l = 2 ^ l.sum * z := by
      rw [hs_syr, ← hn'_eq]
      omega
    have hn'_pos : 1 ≤ syracuseStep n := by rw [hs_syr]; omega
    obtain ⟨htup_ih, hiter_ih⟩ := ih (syracuseStep n) z hn'_pos (syracuseStep_odd n) hz_pos hz_odd hpos' hnext
    constructor
    · rw [syracuseValTuple_succ, List.reverse_cons, ha_syr, htup_ih]
    · exact hiter_ih

theorem backward_syracuse_bijection {m z : ℕ} (hm : 1 ≤ m) (hz_pos : 1 ≤ z) (hz_odd : z % 2 = 1)
    (l : List ℕ) (hl : l.length = m) (hpos : ∀ a ∈ l, 1 ≤ a) :
    letI : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
    ((∃ n : ℕ, 1 ≤ n ∧ n % 2 = 1 ∧ (syracuseValTuple m n).reverse = l ∧ iterSyracuse m n = z) ↔
      ((z : ZMod (3 ^ m)) = syracIterOffset (halfMod3Pow m) l ∧
        syracIterScaledNat l.sum l < 2 ^ l.sum * z)) ∧
    (∀ n : ℕ, 1 ≤ n → n % 2 = 1 → (syracuseValTuple m n).reverse = l → iterSyracuse m n = z →
      n = (2 ^ l.sum * z - syracIterScaledNat l.sum l) / 3 ^ m) := by
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  subst hl
  constructor
  · constructor
    · rintro ⟨n, hn_pos, _, htup, hiter⟩
      have hzmod : (z : ZMod (3 ^ l.length)) = syracIterOffset (halfMod3Pow l.length) l := by
        rw [← hiter, iterSyracuse_zmod_three_pow, htup]
      have hsc := forward_syracuse_scaled_eq l.length n
      have hsum_eq : sumSyracuseVal l.length n = l.sum := by
        rw [← syracuseValTuple_sum, ← List.sum_reverse, htup]
      rw [hiter, hsum_eq, htup] at hsc
      have h3m_pos : 0 < 3 ^ l.length * n := Nat.mul_pos (Nat.pow_pos (by decide)) hn_pos
      exact ⟨hzmod, by omega⟩
    · rintro ⟨hzmod, hlt⟩
      have hne_nil : l ≠ [] := by intro h; simp [h] at hm
      have hz_sc : ((2 ^ l.sum * z : ℕ) : ZMod (3 ^ l.length)) =
          ((syracIterScaledNat l.sum l : ℕ) : ZMod (3 ^ l.length)) := by
        rw [syracIterScaledNat_zmod_eq, ← hzmod]
        push_cast; ring
      have hdvd : 3 ^ l.length ∣ (2 ^ l.sum * z - syracIterScaledNat l.sum l) := by
        have hdiff_z : ((2 ^ l.sum * z - syracIterScaledNat l.sum l : ℕ) : ZMod (3 ^ l.length)) = 0 := by
          rw [Nat.cast_sub hlt.le, hz_sc, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hdiff_z
      obtain ⟨n, hn_eq⟩ := hdvd
      have hpos3 : 0 < 3 ^ l.length := Nat.pow_pos (by decide)
      have hn_pos : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        rw [hn0, mul_zero] at hn_eq
        omega
      have hS_pos : 1 ≤ l.sum := by
        cases l with
        | nil => exact absurd rfl hne_nil
        | cons a l' => have ha := hpos a (by simp); simp only [List.sum_cons]; omega
      have h2_even : (2 ^ l.sum * z) % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow 2 hS_pos) z)
      have hs_odd := syracIterScaledNat_odd_of_ne_nil hne_nil hpos
      have hn_odd : n % 2 = 1 := by
        by_contra hev
        have hm0 : n % 2 = 0 := by omega
        have hmul_even : (3 ^ l.length * n) % 2 = 0 := by
          rw [Nat.mul_mod, hm0, mul_zero, Nat.zero_mod]
        rw [← hn_eq] at hmul_even
        omega
      have hrec : 3 ^ l.length * n + syracIterScaledNat l.sum l = 2 ^ l.sum * z := by
        rw [← hn_eq]; omega
      obtain ⟨htup, hiter⟩ := backward_syracuse_converse l n z hn_pos hn_odd hz_pos hz_odd hpos hrec
      exact ⟨n, hn_pos, hn_odd, htup, hiter⟩
  · intro n _ _ htup hiter
    have hsc := forward_syracuse_scaled_eq l.length n
    have hsum_eq : sumSyracuseVal l.length n = l.sum := by
      rw [← syracuseValTuple_sum, ← List.sum_reverse, htup]
    rw [hiter, hsum_eq, htup] at hsc
    have h3pos : 0 < 3 ^ l.length := Nat.pow_pos (by decide)
    have hsub : 2 ^ l.sum * z - syracIterScaledNat l.sum l = n * 3 ^ l.length := by
      rw [hsc, mul_comm (3 ^ l.length) n]
      exact Nat.add_sub_cancel _ _
    rw [hsub, Nat.mul_div_cancel _ h3pos]

/-! ## 2. Harmonic Shell Asymptotics & Arithmetic-Progression Bounds -/

private theorem one_div_succ_le_log_succ_div (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hu : (0 : ℝ) < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := div_pos hn_pos h1_pos
  have hlog := Real.log_le_sub_one_of_pos hu
  have hlog_inv : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) =
      -Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    rw [← Real.log_inv, inv_div]
  have hdiff : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    push_cast; field_simp [h1_pos.ne']; ring
  linarith

private theorem log_succ_div_le_one_div (n : ℕ) (hn : 1 ≤ n) :
    Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hu : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := div_pos h1_pos hn_pos
  have hlog := Real.log_le_sub_one_of_pos hu
  have hdiff : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (n : ℝ)⁻¹ := by
    push_cast; field_simp [hn_pos.ne']; ring
  linarith

private theorem sum_Ico_succ_inv_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico (a + 1) (b + 1), (n : ℝ)⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    rw [div_self ha_pos.ne', Real.log_one]
  | succ b hab ih =>
    have ha1 : a + 1 ≤ b + 1 := by omega
    rw [Finset.sum_Ico_succ_top ha1]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hb_ge1 : 1 ≤ b := by omega
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_ge1
    have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    have hstep := one_div_succ_le_log_succ_div b hb_ge1
    have hm := Real.log_mul (div_pos hb_pos ha_pos).ne' (div_pos hb1_pos hb_pos).ne'
    have hd : ((b : ℝ) / (a : ℝ)) * (((b + 1 : ℕ) : ℝ) / (b : ℝ)) =
        ((b + 1 : ℕ) : ℝ) / (a : ℝ) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    rw [hd] at hm
    linarith

theorem sum_Ico_inv_le_log_add {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) + (a : ℝ)⁻¹ := by
  have hsub : ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹ ≤
      (a : ℝ)⁻¹ + ∑ n ∈ Finset.Ico (a + 1) (b + 1), (n : ℝ)⁻¹ := by
    have hsplit : Finset.Ico a (b + 1) = insert a (Finset.Ico (a + 1) (b + 1)) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : a ∉ Finset.Ico (a + 1) (b + 1) := by simp
    calc
      ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹
          ≤ ∑ n ∈ Finset.Ico a (b + 1), (n : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
              (fun _ _ _ => Nat.cast_nonneg _ |> inv_nonneg.mpr)
      _ = (a : ℝ)⁻¹ + ∑ n ∈ Finset.Ico (a + 1) (b + 1), (n : ℝ)⁻¹ := by
            rw [hsplit, Finset.sum_insert hnot]
  linarith [sum_Ico_succ_inv_le_log ha hab]

theorem sum_Ico_inv_ge_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / (a : ℝ)) ≤ ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹ := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    rw [div_self ha_pos.ne', Real.log_one]
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hb_ge1 : 1 ≤ b := by omega
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_ge1
    have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    have hstep := log_succ_div_le_one_div b hb_ge1
    have hm := Real.log_mul (div_pos hb_pos ha_pos).ne' (div_pos hb1_pos hb_pos).ne'
    have hd : ((b : ℝ) / (a : ℝ)) * (((b + 1 : ℕ) : ℝ) / (b : ℝ)) =
        ((b + 1 : ℕ) : ℝ) / (a : ℝ) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    rw [hd] at hm
    linarith

private theorem oddShell_nat_sandwich (a b : ℕ) (ha : 2 ≤ a) (hgap : a + 4 ≤ b) :
    let S : Finset ℕ := (Finset.Ico a b).filter (fun n => n % 2 = 1)
    let W : ℝ := ∑ n ∈ S, (n : ℝ)⁻¹
    ∑ n ∈ Finset.Ico (a + 1) (b - 1), (n : ℝ)⁻¹ ≤ 2 * W ∧
      2 * W ≤ (∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹) + 2 * (a : ℝ)⁻¹ := by
  intro S W
  have hlow_sum : ∑ n ∈ Finset.Ico (a + 1) (b - 1), (n : ℝ)⁻¹ ≤ 2 * W := by
    let oddPartSet := (Finset.Ico (a + 1) (b - 1)).filter (fun n => n % 2 = 1)
    let evenPartSet := (Finset.Ico (a + 1) (b - 1)).filter (fun n => n % 2 = 0)
    have hdisj : Disjoint oddPartSet evenPartSet := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      have ho := (Finset.mem_filter.mp h1).2
      have he := (Finset.mem_filter.mp h2).2
      omega
    have hunion : oddPartSet ∪ evenPartSet = Finset.Ico (a + 1) (b - 1) := by
      ext n
      simp only [oddPartSet, evenPartSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hm : n % 2 = 1
        · left; exact ⟨h, hm⟩
        · right; exact ⟨h, by omega⟩
    have hodd_le : ∑ n ∈ oddPartSet, (n : ℝ)⁻¹ ≤ W := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hico := Finset.mem_Ico.mp hn'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hn'.2⟩
    have heven_le : ∑ n ∈ evenPartSet, (n : ℝ)⁻¹ ≤ W := by
      have himg : evenPartSet ⊆ S.image Nat.succ := by
        intro n hn
        have hn' := Finset.mem_filter.mp hn
        have hico := Finset.mem_Ico.mp hn'.1
        rw [Finset.mem_image]
        refine ⟨n - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩,
          by omega⟩
      have hsum_img : ∑ n ∈ S.image Nat.succ, (n : ℝ)⁻¹ =
          ∑ k ∈ S, ((Nat.succ k : ℕ) : ℝ)⁻¹ :=
        Finset.sum_image (f := fun n : ℕ => (n : ℝ)⁻¹) (s := S) (g := Nat.succ)
          fun _ _ _ _ hxy => Nat.succ_inj.mp hxy
      calc ∑ n ∈ evenPartSet, (n : ℝ)⁻¹
          ≤ ∑ n ∈ S.image Nat.succ, (n : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = ∑ k ∈ S, ((Nat.succ k : ℕ) : ℝ)⁻¹ := hsum_img
        _ ≤ ∑ k ∈ S, (k : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            exact inv_anti₀ hk_pos (by exact_mod_cast Nat.le_succ k)
    calc ∑ n ∈ Finset.Ico (a + 1) (b - 1), (n : ℝ)⁻¹
        = ∑ n ∈ oddPartSet, (n : ℝ)⁻¹ + ∑ n ∈ evenPartSet, (n : ℝ)⁻¹ := by
          rw [← Finset.sum_union hdisj, hunion]
      _ ≤ W + W := add_le_add hodd_le heven_le
      _ = 2 * W := by ring
  have hhigh_sum : 2 * W ≤ (∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹) + 2 * (a : ℝ)⁻¹ := by
    let oddTail : Finset ℕ := S.filter (fun k => a + 1 ≤ k)
    let sub1 : ℕ → ℕ := fun k => k - 1
    let imgTail : Finset ℕ := oddTail.image sub1
    have hdisj2 : Disjoint oddTail imgTail := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      have ho := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      rcases Finset.mem_image.mp h2 with ⟨k, hk, rfl⟩
      have hk_f := Finset.mem_filter.mp hk
      have hk_ge : a + 1 ≤ k := hk_f.2
      have hko := (Finset.mem_filter.mp hk_f.1).2
      dsimp [sub1] at *; omega
    have hunion2 : oddTail ∪ imgTail ⊆ Finset.Ico a b := by
      intro n hn
      rcases Finset.mem_union.mp hn with hn1 | hn2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).1
      · rcases Finset.mem_image.mp hn2 with ⟨k, hk, rfl⟩
        have hk_f := Finset.mem_filter.mp hk
        have hk_ge : a + 1 ≤ k := hk_f.2
        have hico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk_f.1).1
        dsimp [sub1]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hsum_img2 : ∑ n ∈ imgTail, (n : ℝ)⁻¹ =
        ∑ k ∈ oddTail, ((sub1 k : ℕ) : ℝ)⁻¹ :=
      Finset.sum_image (f := fun n : ℕ => (n : ℝ)⁻¹) (s := oddTail) (g := sub1)
        fun x hx y hy hxy => by
          have hx1 : a + 1 ≤ x := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          have hy1 : a + 1 ≤ y := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
          dsimp [sub1] at hxy; omega
    have himg_le : ∑ k ∈ oddTail, (k : ℝ)⁻¹ ≤ ∑ n ∈ imgTail, (n : ℝ)⁻¹ := by
      rw [hsum_img2]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_ge : a + 1 ≤ k := (Finset.mem_filter.mp hk).2
      dsimp [sub1]
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      exact inv_anti₀ hkm1_pos (by exact_mod_cast (by omega : k - 1 ≤ k))
    have htail_le : 2 * ∑ k ∈ oddTail, (k : ℝ)⁻¹ ≤ ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹ := by
      have hgen : ∀ A B C : Finset ℕ, Disjoint A B → A ∪ B ⊆ C →
          (∑ k ∈ A, (k : ℝ)⁻¹ ≤ ∑ n ∈ B, (n : ℝ)⁻¹) →
          2 * ∑ k ∈ A, (k : ℝ)⁻¹ ≤ ∑ n ∈ C, (n : ℝ)⁻¹ := by
        intro A B C hAB hABC hAB_le
        calc 2 * ∑ k ∈ A, (k : ℝ)⁻¹
            = ∑ k ∈ A, (k : ℝ)⁻¹ + ∑ k ∈ A, (k : ℝ)⁻¹ := by ring
          _ ≤ ∑ k ∈ A, (k : ℝ)⁻¹ + ∑ n ∈ B, (n : ℝ)⁻¹ := add_le_add le_rfl hAB_le
          _ = ∑ n ∈ A ∪ B, (n : ℝ)⁻¹ := (Finset.sum_union hAB).symm
          _ ≤ ∑ n ∈ C, (n : ℝ)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hABC (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      exact hgen oddTail imgTail (Finset.Ico a b) hdisj2 hunion2 himg_le
    have hsplit_odd : W ≤ (∑ k ∈ oddTail, (k : ℝ)⁻¹) + (a : ℝ)⁻¹ := by
      have hsub : S ⊆ insert a oddTail := by
        intro k hk
        rw [Finset.mem_insert]
        by_cases hka : k = a
        · left; exact hka
        · have hk_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
          right; exact Finset.mem_filter.mpr ⟨hk, by omega⟩
      have ha_not : a ∉ oddTail := by
        intro hmem
        have := (Finset.mem_filter.mp hmem).2
        omega
      calc W ≤ ∑ k ∈ insert a oddTail, (k : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = (a : ℝ)⁻¹ + ∑ k ∈ oddTail, (k : ℝ)⁻¹ := Finset.sum_insert ha_not
        _ = (∑ k ∈ oddTail, (k : ℝ)⁻¹) + (a : ℝ)⁻¹ := add_comm _ _
    linarith
  exact ⟨hlow_sum, hhigh_sum⟩

theorem oddShellWeight_bounds {Y α : ℝ} (hY : 2 ≤ Y) (hα : 1 < α)
    (hgap : ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α⌉₊) :
    ((α - 1) * Real.log Y) / 2 - 4 / Y ≤ oddShellWeight Y α ∧
      oddShellWeight Y α ≤ ((α - 1) * Real.log Y) / 2 + 4 / Y := by
  let a : ℕ := ⌈Y⌉₊
  let b : ℕ := ⌈Y ^ α⌉₊
  have ha_ge2 : 2 ≤ a := by exact_mod_cast le_trans hY (Nat.le_ceil Y)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_ge6 : 6 ≤ b := by omega
  have hY_pos : (0 : ℝ) < Y := by linarith
  have hY_rpow_pos : (0 : ℝ) < Y ^ α := Real.rpow_pos_of_pos hY_pos α
  have hlog_eq : Real.log (Y ^ α / Y) = (α - 1) * Real.log Y := by
    rw [Real.log_div hY_rpow_pos.ne' hY_pos.ne', Real.log_rpow hY_pos]
    ring
  have hsand := oddShell_nat_sandwich a b ha_ge2 hgap
  have hlow_sum : ∑ n ∈ Finset.Ico (a + 1) (b - 1), (n : ℝ)⁻¹ ≤ 2 * oddShellWeight Y α := hsand.1
  have hhigh_sum : 2 * oddShellWeight Y α ≤ (∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹) + 2 * (a : ℝ)⁻¹ := hsand.2
  have hceil_Y : (a : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY_pos.le
  have hceil_Ya : (b : ℝ) < Y ^ α + 1 := Nat.ceil_lt_add_one hY_rpow_pos.le
  have hle_Y : Y ≤ (a : ℝ) := Nat.le_ceil Y
  have hle_Ya : Y ^ α ≤ (b : ℝ) := Nat.le_ceil (Y ^ α)
  have hbm1_ge : Y ^ α - 1 ≤ ((b - 1 : ℕ) : ℝ) := by
    have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    linarith
  have hlog_lo_diff : Real.log ((b : ℝ) / (a : ℝ)) ≤ (α - 1) * Real.log Y + 2 * (1 / Y) := by
    have ha1 : (b : ℝ) / (a : ℝ) ≤ (Y ^ α + 1) / Y := by
      calc (b : ℝ) / (a : ℝ) ≤ (Y ^ α + 1) / (a : ℝ) :=
            div_le_div_of_nonneg_right hceil_Ya.le ha_pos.le
        _ ≤ (Y ^ α + 1) / Y :=
            div_le_div_of_nonneg_left (by positivity) hY_pos hle_Y
    have hlog1 : Real.log ((b : ℝ) / (a : ℝ)) ≤ Real.log ((Y ^ α + 1) / Y) :=
      Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < b)) ha_pos) ha1
    have hlog2 : Real.log ((Y ^ α + 1) / Y) =
        Real.log (Y ^ α / Y) + Real.log (1 + 1 / Y ^ α) := by
      have h1 : (Y ^ α + 1) / Y = (Y ^ α / Y) * (1 + 1 / Y ^ α) := by
        field_simp [hY_pos.ne', hY_rpow_pos.ne']
      rw [h1, Real.log_mul (div_pos hY_rpow_pos hY_pos).ne' (by positivity)]
    have hlog3 : Real.log (1 + 1 / Y ^ α) ≤ 1 / Y ^ α := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Y ^ α)
      linarith
    have hYa_ge : Y ≤ Y ^ α := by
      calc Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
        _ ≤ Y ^ α := Real.rpow_le_rpow_of_exponent_le (by linarith) hα.le
    have hinv_le : 1 / Y ^ α ≤ 1 / Y := one_div_le_one_div_of_le hY_pos hYa_ge
    have hinv_pos : 0 ≤ 1 / Y := by positivity
    linarith [hlog_eq]
  have hlog_hi_diff : (α - 1) * Real.log Y - 4 * (1 / Y) ≤
      Real.log (((b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) := by
    have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
    have hbm1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
    have hYa_ge : Y ≤ Y ^ α := by
      calc Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
        _ ≤ Y ^ α := Real.rpow_le_rpow_of_exponent_le (by linarith) hα.le
    have hY_ge4 : (Y : ℝ) ≤ (Y ^ α : ℝ) := hYa_ge
    have hnum_ge : (Y ^ α - 1) / (Y + 2) ≤ ((b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) := by
      have ha1_le : ((a + 1 : ℕ) : ℝ) ≤ Y + 2 := by push_cast; linarith
      calc (Y ^ α - 1) / (Y + 2)
          ≤ ((b - 1 : ℕ) : ℝ) / (Y + 2) :=
            div_le_div_of_nonneg_right hbm1_ge (by positivity)
        _ ≤ ((b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) ha1_pos ha1_le
    have hlog1 : Real.log ((Y ^ α - 1) / (Y + 2)) ≤
        Real.log (((b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) :=
      Real.log_le_log (div_pos (by linarith) (by positivity)) hnum_ge
    have hfactor : (Y ^ α - 1) / (Y + 2) =
        (Y ^ α / Y) * ((1 - 1 / Y ^ α) * (Y / (Y + 2))) := by
      field_simp [hY_pos.ne', hY_rpow_pos.ne', (by positivity : Y + 2 ≠ 0)]
    have h1a : - (2 / Y ^ α) ≤ Real.log (1 - 1 / Y ^ α) := by
      have hpos : 0 < 1 - 1 / Y ^ α := by
        have : 1 / Y ^ α ≤ 1 / 2 := by rw [one_div_le_one_div hY_rpow_pos (by norm_num)]; linarith
        linarith
      have hrec := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hrec
      have hinv : (1 - 1 / Y ^ α)⁻¹ - 1 ≤ 2 / Y ^ α := by
        have hhalf : 1 / 2 ≤ 1 - 1 / Y ^ α := by
          have : 1 / Y ^ α ≤ 1 / 2 := by rw [one_div_le_one_div hY_rpow_pos (by norm_num)]; linarith
          linarith
        have h1 : (1 - 1 / Y ^ α)⁻¹ - 1 = (1 / Y ^ α) / (1 - 1 / Y ^ α) := by
          rw [eq_div_iff hpos.ne', sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]; ring
        rw [h1, div_le_div_iff₀ hpos hY_rpow_pos]
        have hmul : (1 / Y ^ α) * Y ^ α = 1 := one_div_mul_cancel hY_rpow_pos.ne'
        nlinarith
      linarith
    have h1b : - (2 * (1 / Y)) ≤ Real.log (Y / (Y + 2)) := by
      have hrec := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < Y + 2) hY_pos)
      have hlog_inv : Real.log ((Y + 2) / Y) = -Real.log (Y / (Y + 2)) := by
        rw [← Real.log_inv, inv_div]
      have hd : (Y + 2) / Y - 1 = 2 * (1 / Y) := by field_simp [hY_pos.ne']; ring
      linarith
    have hinv_Ya : 2 / Y ^ α ≤ 2 * (1 / Y) := by
      have := one_div_le_one_div_of_le hY_pos hYa_ge
      rw [show 2 / Y ^ α = 2 * (1 / Y ^ α) from div_eq_mul_one_div _ _]
      linarith
    rw [hfactor, Real.log_mul (div_pos hY_rpow_pos hY_pos).ne' (mul_pos (by
      have : 1 / Y ^ α ≤ 1 / 2 := by rw [one_div_le_one_div hY_rpow_pos (by norm_num)]; linarith
      linarith) (div_pos hY_pos (by positivity))).ne',
      Real.log_mul (by
        have : 1 / Y ^ α ≤ 1 / 2 := by rw [one_div_le_one_div hY_rpow_pos (by norm_num)]; linarith
        linarith) (div_pos hY_pos (by positivity)).ne', hlog_eq] at hlog1
    linarith
  have hsum_lo := sum_Ico_inv_ge_log (a := a + 1) (b := b - 1) (by omega) (by omega)
  have hsum_hi := sum_Ico_inv_le_log_add (a := a) (b := b) (by omega) (by omega)
  have ha_inv_le : (a : ℝ)⁻¹ ≤ 1 / Y := by
    rw [one_div]; exact inv_anti₀ hY_pos hle_Y
  have h4_eq : (4 / Y : ℝ) = 4 * (1 / Y) := by ring
  rw [h4_eq]
  constructor <;> linarith

theorem sum_mod_step_inv_le {a b Q : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hQ : 1 ≤ Q) (r : ℕ) :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % Q = r % Q), (n : ℝ)⁻¹ ≤
      (1 / (Q : ℝ)) * (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (Q : ℝ) / (a : ℝ)) := by
  let S := (Finset.Ico a b).filter (fun n => n % Q = r % Q)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  by_cases hS : S.Nonempty
  · let n₀ : ℕ := S.min' hS
    have hn₀_mem : n₀ ∈ S := Finset.min'_mem S hS
    have hn₀_ico : a ≤ n₀ ∧ n₀ < b := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₀_mem).1
    have hn₀_mod : n₀ % Q = r % Q := (Finset.mem_filter.mp hn₀_mem).2
    let M_cnt : ℕ := (b - n₀ - 1) / Q + 1
    have hsub : S ⊆ (Finset.range M_cnt).image (fun q => n₀ + Q * q) := by
      intro n hn
      have hn_le : n₀ ≤ n := Finset.min'_le S n hn
      have hn_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      have hn_mod : n % Q = r % Q := (Finset.mem_filter.mp hn).2
      have hdvd : Q ∣ n - n₀ := by
        have : n % Q = n₀ % Q := hn_mod.trans hn₀_mod.symm
        exact (Nat.modEq_iff_dvd' hn_le).mp this.symm
      obtain ⟨q, hq_eq⟩ := hdvd
      have hq_lt : q < M_cnt := by
        have hlt_b : Q * q ≤ b - n₀ - 1 := by omega
        have h1 : q ≤ (b - n₀ - 1) / Q := (Nat.le_div_iff_mul_le hQ).mpr (by rw [mul_comm]; exact hlt_b)
        omega
      rw [Finset.mem_image]
      refine ⟨q, Finset.mem_range.mpr hq_lt, ?_⟩
      omega
    have hinj : Function.Injective (fun q => n₀ + Q * q) := by
      intro q₁ q₂ h
      have h1 : Q * q₁ = Q * q₂ := add_left_cancel h
      exact Nat.mul_left_cancel hQ h1
    have hsum_le : ∑ n ∈ S, (n : ℝ)⁻¹ ≤
        (n₀ : ℝ)⁻¹ + ∑ q ∈ Finset.Ico 1 M_cnt, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ := by
      calc ∑ n ∈ S, (n : ℝ)⁻¹
          ≤ ∑ n ∈ (Finset.range M_cnt).image (fun q => n₀ + Q * q), (n : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = ∑ q ∈ Finset.range M_cnt, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ := Finset.sum_image (fun x _ y _ h => hinj h)
        _ = (n₀ : ℝ)⁻¹ + ∑ q ∈ Finset.Ico 1 M_cnt, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ := by
            have hM1 : 1 ≤ M_cnt := Nat.succ_le_succ (Nat.zero_le _)
            have hIco : Finset.range M_cnt = insert 0 (Finset.Ico 1 M_cnt) := by
              ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hIco, Finset.sum_insert (by simp), mul_zero, add_zero]
    let fLog : ℕ → ℝ := fun q => Real.log ((a + Q * q : ℕ) : ℝ)
    have htail_le : ∑ q ∈ Finset.Ico 1 M_cnt, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ ≤
        (1 / (Q : ℝ)) * Real.log ((b : ℝ) / (a : ℝ)) := by
      have hterm : ∀ q ∈ Finset.Ico 1 M_cnt,
          ((n₀ + Q * q : ℕ) : ℝ)⁻¹ ≤ (1 / (Q : ℝ)) * (fLog q - fLog (q - 1)) := by
        intro q hq
        have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
        let u : ℝ := ((a + Q * (q - 1) : ℕ) : ℝ)
        let v : ℝ := ((a + Q * q : ℕ) : ℝ)
        have hu_pos : 0 < u := by positivity
        have hv_pos : 0 < v := by positivity
        have huv_eq : v = u + (Q : ℝ) := by
          dsimp [u, v]
          have hq_nat : a + Q * q = a + Q * (q - 1) + Q := by
            calc
              a + Q * q = a + Q * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq1]
              _ = a + Q * (q - 1) + Q := by rw [Nat.mul_add, mul_one]; ring
          exact_mod_cast hq_nat
        have hlog := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
        have hsub : u / v - 1 = -((Q : ℝ) / v) := by
          rw [huv_eq]; field_simp [hv_pos.ne']; ring
        have hlog_sub : Real.log (u / v) = fLog (q - 1) - fLog q :=
          Real.log_div hu_pos.ne' hv_pos.ne'
        have hQ_div : (Q : ℝ) / v ≤ fLog q - fLog (q - 1) := by linarith
        have hv_inv : v⁻¹ ≤ (1 / (Q : ℝ)) * (fLog q - fLog (q - 1)) := by
          have hv_eq : v⁻¹ = (1 / (Q : ℝ)) * ((Q : ℝ) / v) := by field_simp [hQ_pos.ne']
          rw [hv_eq]
          exact mul_le_mul_of_nonneg_left hQ_div (by positivity)
        have hle_n : v ≤ ((n₀ + Q * q : ℕ) : ℝ) := by
          dsimp only [v]
          exact_mod_cast Nat.add_le_add_right hn₀_ico.1 (Q * q)
        exact le_trans (inv_anti₀ hv_pos hle_n) hv_inv
      have hsum_term : ∑ q ∈ Finset.Ico 1 M_cnt, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ ≤
          (1 / (Q : ℝ)) * ∑ q ∈ Finset.Ico 1 M_cnt, (fLog q - fLog (q - 1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
      have htele : ∑ q ∈ Finset.Ico 1 M_cnt, (fLog q - fLog (q - 1)) = fLog (M_cnt - 1) - fLog 0 := by
        have hM1 : 1 ≤ M_cnt := Nat.succ_le_succ (Nat.zero_le _)
        have hbij : ∑ q ∈ Finset.Ico 1 M_cnt, (fLog q - fLog (q - 1)) =
            ∑ k ∈ Finset.range (M_cnt - 1), (fLog (k + 1) - fLog k) := by
          refine Finset.sum_bij (fun q _ => q - 1) ?_ ?_ ?_ ?_
          · intro q hq
            have := Finset.mem_Ico.mp hq
            exact Finset.mem_range.mpr (by omega)
          · intro q₁ hq₁ q₂ hq₂ h
            have h1 := Finset.mem_Ico.mp hq₁
            have h2 := Finset.mem_Ico.mp hq₂
            omega
          · intro k hk
            have := Finset.mem_range.mp hk
            exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
          · intro q hq
            have h1 := (Finset.mem_Ico.mp hq).1
            simp [Nat.sub_add_cancel h1]
        rw [hbij, Finset.sum_range_sub fLog (M_cnt - 1)]
      have hlast_le : a + Q * (M_cnt - 1) ≤ b := by
        have hq_mul : Q * (M_cnt - 1) ≤ b - n₀ - 1 := by
          have : M_cnt - 1 = (b - n₀ - 1) / Q := Nat.add_sub_cancel ((b - n₀ - 1) / Q) 1
          rw [this, mul_comm]
          exact Nat.div_mul_le_self _ _
        omega
      have hlog_bd : fLog (M_cnt - 1) - fLog 0 ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
        dsimp only [fLog]
        simp only [mul_zero, add_zero]
        rw [← Real.log_div (Nat.cast_pos.mpr (by omega : 0 < a + Q * (M_cnt - 1))).ne' ha_pos.ne']
        refine Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega : 0 < a + Q * (M_cnt - 1))) ha_pos) ?_
        exact div_le_div_of_nonneg_right (by exact_mod_cast hlast_le) ha_pos.le
      exact le_trans hsum_term (by rw [htele]; exact mul_le_mul_of_nonneg_left hlog_bd (by positivity))
    have hn₀_inv : (n₀ : ℝ)⁻¹ ≤ (1 / (Q : ℝ)) * (2 * (Q : ℝ) / (a : ℝ)) := by
      have h1 : (n₀ : ℝ)⁻¹ ≤ (a : ℝ)⁻¹ := inv_anti₀ ha_pos (by exact_mod_cast hn₀_ico.1)
      have h2 : (a : ℝ)⁻¹ ≤ (1 / (Q : ℝ)) * (2 * (Q : ℝ) / (a : ℝ)) := by
        have heq : (1 / (Q : ℝ)) * (2 * (Q : ℝ) / (a : ℝ)) = 2 * (a : ℝ)⁻¹ := by
          field_simp [hQ_pos.ne', ha_pos.ne']
        rw [heq]
        have : 0 ≤ (a : ℝ)⁻¹ := by positivity
        linarith
      exact le_trans h1 h2
    calc
      ∑ n ∈ S, (n : ℝ)⁻¹ ≤ (n₀ : ℝ)⁻¹ + ∑ q ∈ Finset.Ico 1 M_cnt, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ := hsum_le
      _ ≤ (1 / (Q : ℝ)) * (2 * (Q : ℝ) / (a : ℝ)) + (1 / (Q : ℝ)) * Real.log ((b : ℝ) / (a : ℝ)) :=
          add_le_add hn₀_inv htail_le
      _ = (1 / (Q : ℝ)) * (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (Q : ℝ) / (a : ℝ)) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    change ∑ n ∈ S, (n : ℝ)⁻¹ ≤ _
    rw [hS, Finset.sum_empty]
    have hb_ge : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hlog_nn : 0 ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
      Real.log_nonneg ((one_le_div ha_pos).mpr hb_ge)
    positivity

/-! ## 3. Cylinder Arithmetic-Progression Weight Bounds & Two-Sided Chernoff Tail -/

theorem oddShell_cylinder_weight_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ syracuseValTuple l.length n = l), (n : ℝ)⁻¹ ≤
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) + 2 / (a : ℝ) := by
  classical
  obtain ⟨r₀, ⟨hr₀_lt, hr₀_odd, hr₀_tup⟩, hr₀_uniq⟩ := exists_unique_syracuse_cylinder l hl
  let Q : ℕ := 2 ^ (l.sum + 1)
  have hQ : 1 ≤ Q := Nat.one_le_pow _ 2 (by decide)
  have hsub :
      (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ syracuseValTuple l.length n = l) ⊆
        (Finset.Ico a b).filter (fun n => n % Q = r₀ % Q) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ico, _, hn_tup⟩
    refine Finset.mem_filter.mpr ⟨hn_ico, ?_⟩
    have hsum_lt : sumSyracuseVal l.length n < l.sum + 1 := by
      rw [← syracuseValTuple_sum, hn_tup]
      omega
    have hr_mod : r₀ % Q = r₀ := Nat.mod_eq_of_lt hr₀_lt
    set r : ℕ := n % Q
    have hr_lt : r < Q := Nat.mod_lt _ (by positivity)
    have hr_odd : r % 2 = 1 := by
      have h2div : 2 ∣ Q := dvd_pow_self 2 (by omega : l.sum + 1 ≠ 0)
      have hmod2 : r % 2 = n % 2 := Nat.mod_mod_of_dvd n h2div
      rw [hmod2]
      exact (Finset.mem_filter.mp hn).2.1
    have hr_tup : syracuseValTuple l.length r = l := by
      have hmod_eq : n % Q = r % Q := by simp [r, Nat.mod_eq_of_lt hr_lt]
      rw [← syracuseValTuple_eq_of_mod_eq hsum_lt hmod_eq, hn_tup]
    have hr_eq : r = r₀ := hr₀_uniq r ⟨hr_lt, hr_odd, hr_tup⟩
    change r = r₀ % Q
    rw [hr_eq, hr_mod]
  have hle_sum :
      ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ syracuseValTuple l.length n = l), (n : ℝ)⁻¹ ≤
        ∑ n ∈ (Finset.Ico a b).filter (fun n => n % Q = r₀ % Q), (n : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hmod := sum_mod_step_inv_le ha hab hQ r₀
  have hQ_cast : (Q : ℝ) = 2 * (2 : ℝ) ^ l.sum := by
    dsimp [Q]; rw [pow_succ']; push_cast; ring
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hrhs : (1 / (Q : ℝ)) * (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (Q : ℝ) / (a : ℝ)) =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) + 2 / (a : ℝ) := by
    rw [hQ_cast]
    have h2 : (2 : ℝ) ^ l.sum * ((1 / 2 : ℝ) ^ l.sum) = 1 := by rw [← mul_pow]; norm_num
    have hpow2 : (2 : ℝ) ^ l.sum ≠ 0 := by positivity
    have hinv_eq : (1 / (2 * (2 : ℝ) ^ l.sum)) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) := by
      field_simp [hpow2]
      rw [h2]
    rw [hinv_eq, mul_add]
    calc
      ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum)) * Real.log ((b : ℝ) / (a : ℝ)) +
          ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum)) * (2 * (2 * (2 : ℝ) ^ l.sum) / (a : ℝ))
          = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) +
              (2 * ((2 : ℝ) ^ l.sum * ((1 / 2 : ℝ) ^ l.sum))) / (a : ℝ) := by ring
      _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) + 2 / (a : ℝ) := by
          rw [h2, mul_one]
  exact le_trans hle_sum (hmod.trans_eq hrhs)

private def prefixSumSet : ℕ → List ℕ → Finset ℕ
  | _, [] => ∅
  | off, a :: l => insert (off + a - 1) (prefixSumSet (off + a) l)

private theorem prefixSumSet_spec (off : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) :
    (prefixSumSet off l).card = l.length ∧
      ∀ y ∈ prefixSumSet off l, off ≤ y ∧ y < off + l.sum := by
  induction l generalizing off with
  | nil => simp [prefixSumSet]
  | cons a l ih =>
    have ha : 1 ≤ a := hl a (by simp)
    have hl' : ∀ x ∈ l, 1 ≤ x := fun x hx => hl x (by simp [hx])
    obtain ⟨hcard, hmem⟩ := ih (off + a) hl'
    have hnot : off + a - 1 ∉ prefixSumSet (off + a) l := by
      intro hy
      have := (hmem _ hy).1
      omega
    refine ⟨?_, ?_⟩
    · simp only [prefixSumSet, Finset.card_insert_of_notMem hnot, hcard, List.length_cons]
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · simp only [List.sum_cons]; omega
      · have := hmem y hy'
        simp only [List.sum_cons]; omega

private theorem prefixSumSet_injOn (off : ℕ) :
    ∀ l₁ l₂ : List ℕ, (∀ x ∈ l₁, 1 ≤ x) → (∀ x ∈ l₂, 1 ≤ x) →
      prefixSumSet off l₁ = prefixSumSet off l₂ → l₁ = l₂ := by
  intro l₁
  induction l₁ generalizing off with
  | nil =>
    intro l₂ _ hl₂ heq
    cases l₂ with
    | nil => rfl
    | cons b t₂ =>
      have hcard := (prefixSumSet_spec off (b :: t₂) hl₂).1
      rw [← heq] at hcard
      simp [prefixSumSet] at hcard
  | cons a t₁ ih =>
    intro l₂ hl₁ hl₂ heq
    cases l₂ with
    | nil =>
      have hcard := (prefixSumSet_spec off (a :: t₁) hl₁).1
      rw [heq] at hcard
      simp [prefixSumSet] at hcard
    | cons b t₂ =>
      have ha : 1 ≤ a := hl₁ a (by simp)
      have hb : 1 ≤ b := hl₂ b (by simp)
      have ht₁ : ∀ x ∈ t₁, 1 ≤ x := fun x hx => hl₁ x (by simp [hx])
      have ht₂ : ∀ x ∈ t₂, 1 ≤ x := fun x hx => hl₂ x (by simp [hx])
      have ha_mem : off + a - 1 ∈ prefixSumSet off (b :: t₂) := by
        rw [← heq]; simp [prefixSumSet]
      have hb_mem : off + b - 1 ∈ prefixSumSet off (a :: t₁) := by
        rw [heq]; simp [prefixSumSet]
      have ha_le : a ≤ b := by
        rcases Finset.mem_insert.mp hb_mem with h | h
        · omega
        · have := (prefixSumSet_spec (off + a) t₁ ht₁).2 _ h
          omega
      have hb_le : b ≤ a := by
        rcases Finset.mem_insert.mp ha_mem with h | h
        · omega
        · have := (prefixSumSet_spec (off + b) t₂ ht₂).2 _ h
          omega
      have hab : a = b := by omega
      subst hab
      have hnot1 : off + a - 1 ∉ prefixSumSet (off + a) t₁ := by
        intro hy; have := (prefixSumSet_spec (off + a) t₁ ht₁).2 _ hy; omega
      have hnot2 : off + a - 1 ∉ prefixSumSet (off + a) t₂ := by
        intro hy; have := (prefixSumSet_spec (off + a) t₂ ht₂).2 _ hy; omega
      have htail_eq : prefixSumSet (off + a) t₁ = prefixSumSet (off + a) t₂ := by
        ext z
        by_cases hz : z = off + a - 1
        · subst hz; simp [hnot1, hnot2]
        · have := Finset.ext_iff.mp heq z
          simp only [prefixSumSet, Finset.mem_insert, hz, false_or] at this
          exact this
      rw [ih (off + a) t₂ ht₁ ht₂ htail_eq]

private theorem sum_choose_three_mul_le (M : ℕ) :
    ((∑ i ∈ Finset.range (M + 1), Nat.choose (3 * M) i : ℕ) : ℝ) ≤
      (27 / 32 : ℝ) ^ M * (2 : ℝ) ^ (3 * M) := by
  have hbin := (add_pow (1 / 2 : ℝ) (1 : ℝ) (3 * M)).symm
  have h1 : ((1 / 2 : ℝ) + 1) ^ (3 * M) = (3 / 2 : ℝ) ^ (3 * M) := by ring
  rw [h1] at hbin
  have hle_sum :
      (∑ i ∈ Finset.range (M + 1), ((Nat.choose (3 * M) i : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ M ≤
        (3 / 2 : ℝ) ^ (3 * M) := by
    rw [Finset.sum_mul]
    calc
      ∑ i ∈ Finset.range (M + 1), ((Nat.choose (3 * M) i : ℕ) : ℝ) * (1 / 2 : ℝ) ^ M
          ≤ ∑ i ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ i * (1 : ℝ) ^ (3 * M - i) *
              ((Nat.choose (3 * M) i : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hpow_le : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ i :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hi_le
            calc
              ((Nat.choose (3 * M) i : ℕ) : ℝ) * (1 / 2 : ℝ) ^ M
                  ≤ ((Nat.choose (3 * M) i : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i :=
                    mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
              _ = (1 / 2 : ℝ) ^ i * (1 : ℝ) ^ (3 * M - i) *
                    ((Nat.choose (3 * M) i : ℕ) : ℝ) := by rw [one_pow]; ring
      _ ≤ ∑ i ∈ Finset.range (3 * M + 1), (1 / 2 : ℝ) ^ i * (1 : ℝ) ^ (3 * M - i) *
              ((Nat.choose (3 * M) i : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega : M + 1 ≤ 3 * M + 1)) (fun _ _ _ => by positivity)
      _ = (3 / 2 : ℝ) ^ (3 * M) := hbin
  have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ M)).mpr hle_sum
  push_cast at hdiv ⊢
  refine le_trans hdiv ?_
  have hpow2 : (2 : ℝ) ^ M * (3 / 2 : ℝ) ^ (3 * M) = (27 / 32 : ℝ) ^ M * (2 : ℝ) ^ (3 * M) := by
    calc
      (2 : ℝ) ^ M * (3 / 2 : ℝ) ^ (3 * M)
          = (2 : ℝ) ^ M * (((3 : ℝ) ^ 3 / (2 : ℝ) ^ 3) ^ M) := by rw [← div_pow, pow_mul]
      _ = ((2 : ℝ) * ((27 : ℝ) / (8 : ℝ))) ^ M := by rw [← mul_pow]; norm_num
      _ = ((27 : ℝ) / (32 : ℝ)) ^ M * (8 : ℝ) ^ M := by rw [← mul_pow]; norm_num
      _ = (27 / 32 : ℝ) ^ M * (2 : ℝ) ^ (3 * M) := by rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
  calc
    (3 / 2 : ℝ) ^ (3 * M) / (1 / 2 : ℝ) ^ M = (2 : ℝ) ^ M * (3 / 2 : ℝ) ^ (3 * M) := by
      rw [div_eq_mul_inv, one_div, inv_pow, inv_inv]; ring
    _ = (27 / 32 : ℝ) ^ M * (2 : ℝ) ^ (3 * M) := hpow2
    _ ≤ (27 / 32 : ℝ) ^ M * (2 : ℝ) ^ (3 * M) := le_rfl

private theorem syracuseValTuple_take (i k n : ℕ) (hik : i ≤ k) :
    (syracuseValTuple k n).take i = syracuseValTuple i n := by
  induction i generalizing k n with
  | zero => simp [syracuseValTuple]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [syracuseValTuple, List.take_succ_cons]
      congr 1
      exact ih k (syracuseStep n) (Nat.le_of_succ_le_succ hik)

private theorem syracuseValTuple_snoc_val2 (i n : ℕ) :
    syracuseValTuple (i + 1) n = syracuseValTuple i n ++ [val2 (3 * iterSyracuse i n + 1)] := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    change syracuseVal n :: syracuseValTuple (i + 1) (syracuseStep n) =
      syracuseVal n :: syracuseValTuple i (syracuseStep n) ++ [val2 (3 * iterSyracuse i (syracuseStep n) + 1)]
    rw [ih (syracuseStep n)]
    rfl

private theorem syracuse_overflow_mod_residue {i K : ℕ} (l₀ : List ℕ) (hl₀ : ∀ x ∈ l₀, 1 ≤ x)
    (hsum : l₀.sum ≤ K) :
    ∃ r₀ : ℕ, ∀ n : ℕ, n % 2 = 1 → syracuseValTuple i n = l₀ →
      K + 1 ≤ l₀.sum + val2 (3 * iterSyracuse i n + 1) →
      n % 2 ^ (K + 1) = r₀ % 2 ^ (K + 1) := by
  let d : ℕ := K + 1 - l₀.sum
  have hd : 1 ≤ d := by omega
  let l' : List ℕ := l₀ ++ [d]
  have hl' : ∀ x ∈ l', 1 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hl₀ x h
    · simp only [List.mem_singleton] at h; subst h; exact hd
  obtain ⟨r₀, ⟨_, hr₀_odd, hr₀_tup⟩, _⟩ := exists_unique_syracuse_cylinder l' hl'
  refine ⟨r₀, fun n hn_odd hn_tup hge => ?_⟩
  have hn_len : l₀.length = i := by rw [← hn_tup, syracuseValTuple_length]
  have hr₀_l0 : syracuseValTuple i r₀ = l₀ := by
    have hi_le : i ≤ l'.length := by simp [l', hn_len]
    have htake := syracuseValTuple_take i l'.length r₀ hi_le
    rw [← htake, hr₀_tup]
    simp [l', hn_len]
  have hval_r₀ : val2 (3 * iterSyracuse i r₀ + 1) = d := by
    have hlast := syracuseValTuple_snoc_val2 i r₀
    have hlen' : l'.length = i + 1 := by simp [l', hn_len]
    rw [hlen'] at hr₀_tup
    rw [hr₀_tup, hr₀_l0] at hlast
    have hcons := List.append_cancel_left hlast.symm
    exact (List.cons.inj hcons).1
  have hd_dvd_r₀ : 2 ^ d ∣ 3 * iterSyracuse i r₀ + 1 := by
    rw [← hval_r₀]
    exact ⟨oddPart (3 * iterSyracuse i r₀ + 1), (two_pow_val2_mul_oddPart (3 * iterSyracuse i r₀ + 1) (by omega)).symm⟩
  have hd_dvd_n : 2 ^ d ∣ 3 * iterSyracuse i n + 1 := by
    have hd_le : d ≤ val2 (3 * iterSyracuse i n + 1) := by omega
    exact dvd_trans (Nat.pow_dvd_pow 2 hd_le)
      ⟨oddPart (3 * iterSyracuse i n + 1), (two_pow_val2_mul_oddPart (3 * iterSyracuse i n + 1) (by omega)).symm⟩
  have hsc_n := forward_syracuse_scaled_eq i n
  have hsc_r₀ := forward_syracuse_scaled_eq i r₀
  have hsum_r₀ : sumSyracuseVal i r₀ = l₀.sum := by rw [← syracuseValTuple_sum, hr₀_l0]
  have hsum_n : sumSyracuseVal i n = l₀.sum := by rw [← syracuseValTuple_sum, hn_tup]
  have hcongr_int : (2 ^ (K + 1) : ℤ) ∣
      (3 : ℤ) ^ (i + 1) * ((n : ℤ) - (r₀ : ℤ)) := by
    have hK_eq : l₀.sum + d = K + 1 := by dsimp [d]; omega
    have hpow_split : (2 : ℤ) ^ (K + 1) = (2 : ℤ) ^ l₀.sum * (2 : ℤ) ^ d := by
      rw [← pow_add, hK_eq]
    obtain ⟨kn, hkn⟩ := hd_dvd_n
    obtain ⟨kr, hkr⟩ := hd_dvd_r₀
    have hn_z : (2 : ℤ) ^ l₀.sum * (3 * (iterSyracuse i n : ℤ) + 1) =
        (3 : ℤ) ^ (i + 1) * (n : ℤ) +
          3 * (syracIterScaledNat l₀.sum l₀.reverse : ℤ) + (2 : ℤ) ^ l₀.sum := by
      have ha_z : (2 : ℤ) ^ l₀.sum * (iterSyracuse i n : ℤ) =
          (3 : ℤ) ^ i * (n : ℤ) + (syracIterScaledNat l₀.sum l₀.reverse : ℤ) := by
        exact_mod_cast (by rw [← hsum_n, ← hn_tup]; exact hsc_n)
      calc
        (2 : ℤ) ^ l₀.sum * (3 * (iterSyracuse i n : ℤ) + 1)
            = 3 * ((2 : ℤ) ^ l₀.sum * (iterSyracuse i n : ℤ)) + (2 : ℤ) ^ l₀.sum := by ring
        _ = 3 * ((3 : ℤ) ^ i * (n : ℤ) + (syracIterScaledNat l₀.sum l₀.reverse : ℤ)) +
              (2 : ℤ) ^ l₀.sum := by rw [ha_z]
        _ = (3 : ℤ) ^ (i + 1) * (n : ℤ) +
              3 * (syracIterScaledNat l₀.sum l₀.reverse : ℤ) + (2 : ℤ) ^ l₀.sum := by
          rw [pow_succ']; ring
    have hr_z : (2 : ℤ) ^ l₀.sum * (3 * (iterSyracuse i r₀ : ℤ) + 1) =
        (3 : ℤ) ^ (i + 1) * (r₀ : ℤ) +
          3 * (syracIterScaledNat l₀.sum l₀.reverse : ℤ) + (2 : ℤ) ^ l₀.sum := by
      have ha_z : (2 : ℤ) ^ l₀.sum * (iterSyracuse i r₀ : ℤ) =
          (3 : ℤ) ^ i * (r₀ : ℤ) + (syracIterScaledNat l₀.sum l₀.reverse : ℤ) := by
        exact_mod_cast (by rw [← hsum_r₀, ← hr₀_l0]; exact hsc_r₀)
      calc
        (2 : ℤ) ^ l₀.sum * (3 * (iterSyracuse i r₀ : ℤ) + 1)
            = 3 * ((2 : ℤ) ^ l₀.sum * (iterSyracuse i r₀ : ℤ)) + (2 : ℤ) ^ l₀.sum := by ring
        _ = 3 * ((3 : ℤ) ^ i * (r₀ : ℤ) + (syracIterScaledNat l₀.sum l₀.reverse : ℤ)) +
              (2 : ℤ) ^ l₀.sum := by rw [ha_z]
        _ = (3 : ℤ) ^ (i + 1) * (r₀ : ℤ) +
              3 * (syracIterScaledNat l₀.sum l₀.reverse : ℤ) + (2 : ℤ) ^ l₀.sum := by
          rw [pow_succ']; ring
    have hdiff : (3 : ℤ) ^ (i + 1) * ((n : ℤ) - (r₀ : ℤ)) =
        (2 : ℤ) ^ (K + 1) * ((kn : ℤ) - (kr : ℤ)) := by
      have hkn_z : (3 * (iterSyracuse i n : ℤ) + 1) = (2 : ℤ) ^ d * (kn : ℤ) := by exact_mod_cast hkn
      have hkr_z : (3 * (iterSyracuse i r₀ : ℤ) + 1) = (2 : ℤ) ^ d * (kr : ℤ) := by exact_mod_cast hkr
      calc
        (3 : ℤ) ^ (i + 1) * ((n : ℤ) - (r₀ : ℤ))
            = (2 : ℤ) ^ l₀.sum * (3 * (iterSyracuse i n : ℤ) + 1) -
                (2 : ℤ) ^ l₀.sum * (3 * (iterSyracuse i r₀ : ℤ) + 1) := by linarith
        _ = (2 : ℤ) ^ l₀.sum * ((2 : ℤ) ^ d * (kn : ℤ)) -
              (2 : ℤ) ^ l₀.sum * ((2 : ℤ) ^ d * (kr : ℤ)) := by rw [hkn_z, hkr_z]
        _ = (2 : ℤ) ^ (K + 1) * ((kn : ℤ) - (kr : ℤ)) := by rw [hpow_split]; ring
    exact ⟨(kn : ℤ) - (kr : ℤ), hdiff⟩
  have hcop : IsCoprime ((2 : ℤ) ^ (K + 1)) ((3 : ℤ) ^ (i + 1)) := by
    exact_mod_cast (show Nat.Coprime (2 ^ (K + 1)) (3 ^ (i + 1)) from
      Nat.Coprime.pow _ _ (by decide))
  have hdvd_diff : (2 ^ (K + 1) : ℤ) ∣ (n : ℤ) - (r₀ : ℤ) :=
    hcop.dvd_of_dvd_mul_left hcongr_int
  exact Int.natCast_inj.mp (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_diff))

private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (t a) ((s.biUnion t) \ t a) := disjoint_sdiff_self_right
    have hunion : t a ∪ s.biUnion t = t a ∪ ((s.biUnion t) \ t a) :=
      (Finset.union_sdiff_self_eq_union).symm
    have hsdiff : ∑ x ∈ (s.biUnion t) \ t a, f x ≤ ∑ x ∈ s.biUnion t, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => hf _)
    rw [hunion, Finset.sum_union hdisj]
    linarith

theorem oddShell_sumSyracuseVal_gt_le {a b m M_max : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hm : m ≤ M_max) :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ 3 * M_max + 1 ≤ sumSyracuseVal m n), (n : ℝ)⁻¹ ≤
      (m : ℝ) * (27 / 32 : ℝ) ^ M_max *
        ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ)) + (2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ)) := by
  classical
  let K : ℕ := 3 * M_max
  let GoodSub (i : ℕ) : Finset (Finset ℕ) := (Finset.range K).powersetCard i
  have hsurj : ∀ i ∈ Finset.range m, ∀ l₀ : List ℕ,
      l₀.length = i → (∀ x ∈ l₀, 1 ≤ x) → l₀.sum ≤ K →
      prefixSumSet 0 l₀ ∈ GoodSub i := by
    intro i _ l₀ hlen hl₀ hsum
    obtain ⟨hcard, hmem⟩ := prefixSumSet_spec 0 l₀ hl₀
    refine Finset.mem_powersetCard.mpr ⟨fun y hy => Finset.mem_range.mpr ?_, by rw [hcard, hlen]⟩
    have := (hmem y hy).2
    omega
  let rOfSub (i : ℕ) (S : Finset ℕ) : ℕ :=
    if h : ∃ l₀ : List ℕ, l₀.length = i ∧ (∀ x ∈ l₀, 1 ≤ x) ∧ l₀.sum ≤ K ∧ prefixSumSet 0 l₀ = S
    then Classical.choose (@syracuse_overflow_mod_residue i K
      (Classical.choose h) (Classical.choose_spec h).2.1 (Classical.choose_spec h).2.2.1)
    else 0
  let targetSet := (Finset.range m).sigma GoodSub
  let fib (p : (i : ℕ) × Finset ℕ) : Finset ℕ :=
    (Finset.Ico a b).filter (fun n => n % 2 ^ (K + 1) = rOfSub p.1 p.2 % 2 ^ (K + 1))
  have hcover :
      (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ K + 1 ≤ sumSyracuseVal m n) ⊆
        targetSet.biUnion fib := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ico, hn_odd, hn_gt⟩
    have hex : ∃ t : ℕ, t ≤ m ∧ K + 1 ≤ sumSyracuseVal t n := ⟨m, le_rfl, hn_gt⟩
    set t₀ : ℕ := Nat.find hex
    have ht₀_spec : t₀ ≤ m ∧ K + 1 ≤ sumSyracuseVal t₀ n := Nat.find_spec hex
    have ht₀_pos : 1 ≤ t₀ := by
      by_contra h0
      have ht0 : t₀ = 0 := by omega
      have h0_sum : sumSyracuseVal 0 n = 0 := by rw [← syracuseValTuple_sum]; rfl
      have := ht₀_spec.2
      rw [ht0, h0_sum] at this
      omega
    let i : ℕ := t₀ - 1
    have hi_lt : i < m := by omega
    have hi_le_K : sumSyracuseVal i n ≤ K := by
      by_contra hgt
      have hmin := Nat.find_min hex (show i < t₀ by omega)
      exact hmin ⟨by omega, by omega⟩
    let l₀ : List ℕ := syracuseValTuple i n
    have hl₀_len : l₀.length = i := syracuseValTuple_length i n
    have hl₀_pos : ∀ x ∈ l₀, 1 ≤ x := syracuseValTuple_pos hn_odd
    have hl₀_sum : l₀.sum ≤ K := by dsimp [l₀]; rw [syracuseValTuple_sum]; exact hi_le_K
    have ht₀_sum : sumSyracuseVal t₀ n = l₀.sum + val2 (3 * iterSyracuse i n + 1) := by
      have ht_eq : t₀ = i + 1 := by omega
      rw [ht_eq, ← syracuseValTuple_sum, syracuseValTuple_succ_right, List.sum_append, List.sum_singleton]
      rfl
    have hmem_S : prefixSumSet 0 l₀ ∈ GoodSub i :=
      hsurj i (Finset.mem_range.mpr hi_lt) l₀ hl₀_len hl₀_pos hl₀_sum
    have hex_S : ∃ l' : List ℕ, l'.length = i ∧ (∀ x ∈ l', 1 ≤ x) ∧ l'.sum ≤ K ∧
        prefixSumSet 0 l' = prefixSumSet 0 l₀ := ⟨l₀, hl₀_len, hl₀_pos, hl₀_sum, rfl⟩
    have hl'_eq : Classical.choose hex_S = l₀ := by
      have hsp := Classical.choose_spec hex_S
      exact prefixSumSet_injOn 0 _ _ hsp.2.1 hl₀_pos hsp.2.2.2
    have hr_spec := Classical.choose_spec (@syracuse_overflow_mod_residue i K
      (Classical.choose hex_S) (Classical.choose_spec hex_S).2.1 (Classical.choose_spec hex_S).2.2.1)
    have hmod_n : n % 2 ^ (K + 1) = rOfSub i (prefixSumSet 0 l₀) % 2 ^ (K + 1) := by
      have hr_eq : rOfSub i (prefixSumSet 0 l₀) =
          Classical.choose (@syracuse_overflow_mod_residue i K
            (Classical.choose hex_S) (Classical.choose_spec hex_S).2.1 (Classical.choose_spec hex_S).2.2.1) := by
        dsimp [rOfSub]; exact dite_eq_left_of_eq_true (eq_true hex_S)
      rw [hr_eq]
      refine hr_spec n hn_odd ?_ ?_
      · rw [hl'_eq]
      · rw [hl'_eq, ← ht₀_sum]; exact ht₀_spec.2
    exact Finset.mem_biUnion.mpr ⟨⟨i, prefixSumSet 0 l₀⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hi_lt, hmem_S⟩,
      Finset.mem_filter.mpr ⟨hn_ico, hmod_n⟩⟩
  have hQ_pos : 1 ≤ 2 ^ (K + 1) := Nat.one_le_pow _ 2 (by decide)
  have hfib_le : ∀ p ∈ targetSet, ∑ n ∈ fib p, (n : ℝ)⁻¹ ≤
      (1 / (2 ^ (K + 1) : ℝ)) * (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (2 ^ (K + 1) : ℝ) / (a : ℝ)) := by
    intro p _
    simpa using sum_mod_step_inv_le ha hab hQ_pos (rOfSub p.1 p.2)
  have hcard_bd : (targetSet.card : ℝ) ≤ (m : ℝ) * (27 / 32 : ℝ) ^ M_max * (2 : ℝ) ^ K := by
    have hcard_eq : targetSet.card = ∑ i ∈ Finset.range m, (GoodSub i).card := by
      simp [targetSet, Finset.card_sigma]
    have hsub_le : ∑ i ∈ Finset.range m, (GoodSub i).card ≤ m * ∑ j ∈ Finset.range (M_max + 1), Nat.choose K j := by
      calc
        ∑ i ∈ Finset.range m, (GoodSub i).card
            = ∑ i ∈ Finset.range m, Nat.choose K i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [GoodSub, Finset.card_powersetCard, Finset.card_range]
        _ ≤ ∑ _i ∈ Finset.range m, ∑ j ∈ Finset.range (M_max + 1), Nat.choose K j := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_lt := Finset.mem_range.mp hi
              exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = m * ∑ j ∈ Finset.range (M_max + 1), Nat.choose K j := by
              simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hcast : (targetSet.card : ℝ) ≤ (m : ℝ) * ((∑ j ∈ Finset.range (M_max + 1), Nat.choose (3 * M_max) j : ℕ) : ℝ) := by
      rw [hcard_eq]
      exact_mod_cast hsub_le
    refine le_trans hcast ?_
    calc
      (m : ℝ) * ((∑ j ∈ Finset.range (M_max + 1), Nat.choose (3 * M_max) j : ℕ) : ℝ)
          ≤ (m : ℝ) * ((27 / 32 : ℝ) ^ M_max * (2 : ℝ) ^ (3 * M_max)) :=
            mul_le_mul_of_nonneg_left (sum_choose_three_mul_le M_max) (Nat.cast_nonneg _)
      _ = (m : ℝ) * (27 / 32 : ℝ) ^ M_max * (2 : ℝ) ^ K := by rw [← mul_assoc]
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hlog_nn : 0 ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
    Real.log_nonneg ((one_le_div ha_pos).mpr (by exact_mod_cast hab))
  have hterm_nn : 0 ≤ (1 / (2 ^ (K + 1) : ℝ)) *
      (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (2 ^ (K + 1) : ℝ) / (a : ℝ)) := by positivity
  calc
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ 3 * M_max + 1 ≤ sumSyracuseVal m n), (n : ℝ)⁻¹
        ≤ ∑ n ∈ targetSet.biUnion fib, (n : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ ∑ p ∈ targetSet, ∑ n ∈ fib p, (n : ℝ)⁻¹ :=
          sum_biUnion_le_of_nonneg targetSet fib (fun n => (n : ℝ)⁻¹)
            (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ ∑ _p ∈ targetSet, (1 / (2 ^ (K + 1) : ℝ)) *
          (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (2 ^ (K + 1) : ℝ) / (a : ℝ)) :=
          Finset.sum_le_sum hfib_le
    _ = (targetSet.card : ℝ) * ((1 / (2 ^ (K + 1) : ℝ)) *
          (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (2 ^ (K + 1) : ℝ) / (a : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m : ℝ) * (27 / 32 : ℝ) ^ M_max * (2 : ℝ) ^ K) * ((1 / (2 ^ (K + 1) : ℝ)) *
          (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (2 ^ (K + 1) : ℝ) / (a : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_bd hterm_nn
    _ = (m : ℝ) * (27 / 32 : ℝ) ^ M_max *
          ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ)) + (2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ)) := by
          have hpowK1 : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by rw [pow_succ']
          have hne : (2 : ℝ) ^ K ≠ 0 := by positivity
          have hK_eq : K = 3 * M_max := rfl
          rw [← hK_eq, hpowK1]
          field_simp [hne, ha_pos.ne']

private theorem one_add_inv_le_exp_neg_half {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (1 + ε)⁻¹ ≤ Real.exp (-(ε / 2)) := by
  have hpos_e : 0 < 1 + ε := by linarith
  have hhalf_pos : 0 < 1 - ε / 2 := by linarith
  have hexp_ge : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
    have := Real.add_one_le_exp (-(ε / 2))
    linarith
  have hexp_inv : Real.exp (ε / 2) ≤ (1 - ε / 2)⁻¹ := by
    have hinv_le := inv_anti₀ hhalf_pos hexp_ge
    rwa [Real.exp_neg, inv_inv] at hinv_le
  have hpoly : (1 - ε / 2)⁻¹ ≤ 1 + ε := by
    rw [inv_le_iff_one_le_mul₀ hhalf_pos]
    nlinarith
  have hexp_le : Real.exp (ε / 2) ≤ 1 + ε := le_trans hexp_inv hpoly
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) hexp_le

theorem geomRealTupleExpect_dev_two_mul_le (m Δ : ℕ) (hm : 1 ≤ m) :
    geomRealTupleExpect m
        (fun l => if 2 * m + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * m then 1 else 0) ≤
      2 * Real.exp (-(min ((Δ : ℝ) ^ 2 / (32 * (m : ℝ))) ((Δ : ℝ) / 8))) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let ε : ℝ := min ((Δ : ℝ) / (8 * (m : ℝ))) (1 / 2)
  have hε_nn : 0 ≤ ε := le_min (by positivity) (by norm_num)
  have hε_le : ε ≤ 1 / 2 := min_le_right _ _
  have hε_le_ratio : ε ≤ (Δ : ℝ) / (8 * (m : ℝ)) := min_le_left _ _
  let eff : ℝ := min ((Δ : ℝ) ^ 2 / (32 * (m : ℝ))) ((Δ : ℝ) / 8)
  have heff_bd : 2 * (m : ℝ) * ε ^ 2 - (ε / 2) * (Δ : ℝ) ≤ -eff := by
    by_cases hcase : (Δ : ℝ) / (8 * (m : ℝ)) ≤ 1 / 2
    · have hε_eq : ε = (Δ : ℝ) / (8 * (m : ℝ)) := min_eq_left hcase
      have heff_le : eff ≤ (Δ : ℝ) ^ 2 / (32 * (m : ℝ)) := min_le_left _ _
      rw [hε_eq]
      have hcalc : 2 * (m : ℝ) * ((Δ : ℝ) / (8 * (m : ℝ))) ^ 2 - (((Δ : ℝ) / (8 * (m : ℝ))) / 2) * (Δ : ℝ) =
          -((Δ : ℝ) ^ 2 / (32 * (m : ℝ))) := by
        field_simp [hm_pos.ne']; ring
      linarith
    · have hgt : 1 / 2 < (Δ : ℝ) / (8 * (m : ℝ)) := lt_of_not_ge hcase
      have hε_eq : ε = 1 / 2 := min_eq_right (le_of_lt hgt)
      have hm_lt : 4 * (m : ℝ) < (Δ : ℝ) := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (m : ℝ))).mp hgt
        linarith
      have heff_le : eff ≤ (Δ : ℝ) / 8 := min_le_right _ _
      rw [hε_eq]
      linarith
  have hexp_inv_base : (1 - ε ^ 2)⁻¹ ≤ Real.exp (2 * ε ^ 2) := by
    have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
    have hpos1 : 0 < 1 - ε ^ 2 := by nlinarith
    have hpoly : (1 - ε ^ 2)⁻¹ ≤ 1 + 2 * ε ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos1]
      nlinarith
    exact le_trans hpoly (by have := Real.add_one_le_exp (2 * ε ^ 2); linarith)
  have hpow_base_le : (1 / ((1 - ε) * (1 + ε))) ^ m ≤ Real.exp (2 * (m : ℝ) * ε ^ 2) := by
    have hmul_eq : 1 / ((1 - ε) * (1 + ε)) = (1 - ε ^ 2)⁻¹ := by
      rw [one_div]; ring_nf
    rw [hmul_eq]
    have hpos1 : 0 < 1 - ε ^ 2 := by nlinarith
    calc
      ((1 - ε ^ 2)⁻¹) ^ m ≤ (Real.exp (2 * ε ^ 2)) ^ m :=
        pow_le_pow_left₀ (inv_nonneg.mpr hpos1.le) hexp_inv_base m
      _ = Real.exp ((m : ℝ) * (2 * ε ^ 2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * (m : ℝ) * ε ^ 2) := by ring_nf
  -- Upper tail: `2 * m + Δ ≤ l.sum`
  have hup :
      geomRealTupleExpect m (fun l => if 2 * m + Δ ≤ l.sum then 1 else 0) ≤
        Real.exp (-eff) := by
    let r : ℝ := 1 + ε
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt2 : r < 2 := by dsimp [r]; linarith
    have hr_ge1 : 1 ≤ r := by dsimp [r]; linarith
    let f : ℕ → ℝ := fun a => r ^ a
    have hf_sum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * f (k + 1)) := by
      have : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * r ^ (k + 1)) =
          fun k => (r / 2) * (r / 2) ^ k := by
        funext k; rw [pow_succ', pow_succ']; ring
      rw [this]
      exact (summable_geometric_of_lt_one (by positivity) (by dsimp [r]; linarith)).mul_left _
    have hE_f : geomRealExpect f = r / (2 - r) := by
      unfold geomRealExpect
      dsimp [f]
      simpa [geomRealExpect] using geomRealExpect_pow_ratio (by linarith) hr_lt2
    let C : ℝ := r⁻¹ ^ (2 * m + Δ)
    have hmaj : ∀ (l : List ℕ), l.length = m → (∀ a ∈ l, 1 ≤ a) → 2 * m + Δ ≤ l.sum →
        1 ≤ C * (l.map f).prod := by
      have hprod_eq : ∀ (xs : List ℕ), (xs.map f).prod = r ^ xs.sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons a t iht => simp only [f, List.map_cons, List.prod_cons, List.sum_cons]; rw [iht, pow_add]
      intro l _ _ hsum
      rw [hprod_eq l]
      have hpow_le : r ^ (2 * m + Δ) ≤ r ^ l.sum := pow_le_pow_right₀ hr_ge1 hsum
      calc
        1 = C * r ^ (2 * m + Δ) := by
            dsimp [C]; rw [← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow]
        _ ≤ C * r ^ l.sum := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hgi := geomRealTupleExpect_indicator_le_prod (m := m) (P := fun l => 2 * m + Δ ≤ l.sum)
      (f := f) (C := C) (by positivity) (fun a => by dsimp [f]; positivity) hf_sum hmaj
    have hC_eq : C * (r / (2 - r)) ^ m = r⁻¹ ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m := by
      dsimp [C, r]
      have h2r : 2 - (1 + ε) = 1 - ε := by ring
      rw [h2r, pow_add (1 + ε)⁻¹ (2 * m) Δ]
      have hinv1 : ((1 + ε)⁻¹) ^ 2 * ((1 + ε) / (1 - ε)) = 1 / ((1 - ε) * (1 + ε)) := by
        field_simp [hr_pos.ne', (by linarith : 1 - ε ≠ 0)]
      calc
        (1 + ε)⁻¹ ^ (2 * m) * (1 + ε)⁻¹ ^ Δ * ((1 + ε) / (1 - ε)) ^ m
            = (1 + ε)⁻¹ ^ Δ * ((((1 + ε)⁻¹) ^ 2) ^ m * ((1 + ε) / (1 - ε)) ^ m) := by
              rw [pow_mul]; ring
        _ = (1 + ε)⁻¹ ^ Δ * ((((1 + ε)⁻¹) ^ 2 * ((1 + ε) / (1 - ε))) ^ m) := by rw [← mul_pow]
        _ = (1 + ε)⁻¹ ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m := by rw [hinv1]
    have hr_exp : r⁻¹ ^ Δ ≤ Real.exp (-(ε / 2) * (Δ : ℝ)) := by
      have hb := one_add_inv_le_exp_neg_half hε_nn (by linarith)
      calc
        r⁻¹ ^ Δ ≤ (Real.exp (-(ε / 2))) ^ Δ := pow_le_pow_left₀ (by positivity) hb Δ
        _ = Real.exp ((Δ : ℝ) * (-(ε / 2))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(ε / 2) * (Δ : ℝ)) := by ring_nf
    refine le_trans hgi ?_
    rw [hE_f, hC_eq]
    have hbase_nn : 0 ≤ (1 / ((1 - ε) * (1 + ε))) ^ m := by
      have : 0 < 1 - ε := by linarith
      positivity
    calc
      r⁻¹ ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m
          ≤ Real.exp (-(ε / 2) * (Δ : ℝ)) * Real.exp (2 * (m : ℝ) * ε ^ 2) :=
            mul_le_mul hr_exp hpow_base_le hbase_nn (Real.exp_pos _).le
      _ = Real.exp (2 * (m : ℝ) * ε ^ 2 - (ε / 2) * (Δ : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-eff) := Real.exp_le_exp.mpr heff_bd
  -- Lower tail: `l.sum + Δ ≤ 2 * m`
  have hlo :
      geomRealTupleExpect m (fun l => if l.sum + Δ ≤ 2 * m then 1 else 0) ≤
        Real.exp (-eff) := by
    by_cases hΔ : Δ ≤ 2 * m
    · let r : ℝ := 1 - ε
      have hr_pos : 0 < r := by dsimp [r]; linarith
      have hr_le1 : r ≤ 1 := by dsimp [r]; linarith
      have hr_lt2 : r < 2 := by dsimp [r]; linarith
      let f : ℕ → ℝ := fun a => r ^ a
      have hf_sum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * f (k + 1)) := by
        have : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * r ^ (k + 1)) =
            fun k => (r / 2) * (r / 2) ^ k := by
          funext k; rw [pow_succ', pow_succ']; ring
        rw [this]
        exact (summable_geometric_of_lt_one (by positivity) (by dsimp [r]; linarith)).mul_left _
      have hE_f : geomRealExpect f = r / (2 - r) := by
        unfold geomRealExpect
        dsimp [f]
        simpa [geomRealExpect] using geomRealExpect_pow_ratio (by linarith) hr_lt2
      let C : ℝ := r⁻¹ ^ (2 * m - Δ)
      have hmaj : ∀ (l : List ℕ), l.length = m → (∀ a ∈ l, 1 ≤ a) → l.sum + Δ ≤ 2 * m →
          1 ≤ C * (l.map f).prod := by
        have hprod_eq : ∀ (xs : List ℕ), (xs.map f).prod = r ^ xs.sum := by
          intro xs
          induction xs with
          | nil => simp
          | cons a t iht => simp only [f, List.map_cons, List.prod_cons, List.sum_cons]; rw [iht, pow_add]
        intro l _ _ hsum
        rw [hprod_eq l]
        have hpow_le : r ^ (2 * m - Δ) ≤ r ^ l.sum :=
          pow_le_pow_of_le_one hr_pos.le hr_le1 (by omega)
        calc
          1 = C * r ^ (2 * m - Δ) := by
              dsimp [C]; rw [← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow]
          _ ≤ C * r ^ l.sum := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have hgi := geomRealTupleExpect_indicator_le_prod (m := m) (P := fun l => l.sum + Δ ≤ 2 * m)
        (f := f) (C := C) (by positivity) (fun a => by dsimp [f]; positivity) hf_sum hmaj
      have hC_eq : C * (r / (2 - r)) ^ m = r ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m := by
        dsimp [C, r]
        have h2r : 2 - (1 - ε) = 1 + ε := by ring
        rw [h2r]
        have hinv1 : ((1 - ε)⁻¹) ^ 2 * ((1 - ε) / (1 + ε)) = 1 / ((1 - ε) * (1 + ε)) := by
          field_simp [hr_pos.ne', (by linarith : 1 + ε ≠ 0)]
        have heq_r : (1 - ε)⁻¹ ^ (2 * m - Δ) = (1 - ε) ^ Δ * (1 - ε)⁻¹ ^ (2 * m) := by
          calc
            (1 - ε)⁻¹ ^ (2 * m - Δ) = (1 - ε) ^ Δ * ((1 - ε)⁻¹ ^ Δ * (1 - ε)⁻¹ ^ (2 * m - Δ)) := by
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul]
            _ = (1 - ε) ^ Δ * (1 - ε)⁻¹ ^ (2 * m) := by
              rw [← pow_add, show Δ + (2 * m - Δ) = 2 * m by omega]
        rw [heq_r]
        calc
          (1 - ε) ^ Δ * (1 - ε)⁻¹ ^ (2 * m) * ((1 - ε) / (1 + ε)) ^ m
              = (1 - ε) ^ Δ * ((((1 - ε)⁻¹) ^ 2) ^ m * ((1 - ε) / (1 + ε)) ^ m) := by
                rw [pow_mul]; ring
          _ = (1 - ε) ^ Δ * ((((1 - ε)⁻¹) ^ 2 * ((1 - ε) / (1 + ε))) ^ m) := by rw [← mul_pow]
          _ = (1 - ε) ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m := by rw [hinv1]
      have hr_exp : r ^ Δ ≤ Real.exp (-(ε / 2) * (Δ : ℝ)) := by
        have hb : 1 - ε ≤ Real.exp (-(ε / 2)) := by
          have := Real.add_one_le_exp (-(ε / 2))
          linarith
        calc
          r ^ Δ ≤ (Real.exp (-(ε / 2))) ^ Δ := pow_le_pow_left₀ hr_pos.le hb Δ
          _ = Real.exp ((Δ : ℝ) * (-(ε / 2))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-(ε / 2) * (Δ : ℝ)) := by ring_nf
      refine le_trans hgi ?_
      rw [hE_f, hC_eq]
      have hbase_nn : 0 ≤ (1 / ((1 - ε) * (1 + ε))) ^ m := by
        have : 0 < 1 - ε := by linarith
        positivity
      calc
        r ^ Δ * (1 / ((1 - ε) * (1 + ε))) ^ m
            ≤ Real.exp (-(ε / 2) * (Δ : ℝ)) * Real.exp (2 * (m : ℝ) * ε ^ 2) :=
              mul_le_mul hr_exp hpow_base_le hbase_nn (Real.exp_pos _).le
        _ = Real.exp (2 * (m : ℝ) * ε ^ 2 - (ε / 2) * (Δ : ℝ)) := by
              rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-eff) := Real.exp_le_exp.mpr heff_bd
    · have hzero : geomRealTupleExpect m (fun l => if l.sum + Δ ≤ 2 * m then 1 else 0) ≤ 0 := by
        refine geomRealTupleExpect_le_const m 0 le_rfl _ fun l _ _ => ?_
        have hfalse : ¬ (l.sum + Δ ≤ 2 * m) := by omega
        simp [hfalse]
      exact le_trans hzero (Real.exp_pos _).le
  have hcombine :
      geomRealTupleExpect m (fun l => if 2 * m + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * m then 1 else 0) ≤
        geomRealTupleExpect m (fun l => if 2 * m + Δ ≤ l.sum then 1 else 0) +
          geomRealTupleExpect m (fun l => if l.sum + Δ ≤ 2 * m then 1 else 0) := by
    have hsplit : ∀ k : ℕ, ∀ P Q : List ℕ → Prop, [DecidablePred P] → [DecidablePred Q] →
        geomRealTupleExpect k (fun l => if P l ∨ Q l then 1 else 0) ≤
          geomRealTupleExpect k (fun l => if P l then 1 else 0) +
            geomRealTupleExpect k (fun l => if Q l then 1 else 0) := by
      intro k
      induction k with
      | zero =>
        intro P Q _ _
        by_cases hP : P [] <;> by_cases hQ : Q [] <;> simp [geomRealTupleExpect, hP, hQ]
      | succ k ihk =>
        intro P Q _ _
        simp only [geomRealTupleExpect]
        let gP : ℕ → ℝ := fun a => geomRealTupleExpect k (fun l => if P (a :: l) then 1 else 0)
        let gQ : ℕ → ℝ := fun a => geomRealTupleExpect k (fun l => if Q (a :: l) then 1 else 0)
        let gPQ : ℕ → ℝ := fun a => geomRealTupleExpect k (fun l => if P (a :: l) ∨ Q (a :: l) then 1 else 0)
        have hgP_sum : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * gP (j + 1)) := by
          refine summable_geomRealExpect_of_bounded 1 fun a _ => ?_
          rw [abs_of_nonneg (geomRealTupleExpect_nonneg fun l _ _ => by by_cases h : P (a :: l) <;> simp [h])]
          exact geomRealTupleExpect_le_const k 1 (by norm_num) _ fun l _ _ => by by_cases h : P (a :: l) <;> simp [h]
        have hgQ_sum : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * gQ (j + 1)) := by
          refine summable_geomRealExpect_of_bounded 1 fun a _ => ?_
          rw [abs_of_nonneg (geomRealTupleExpect_nonneg fun l _ _ => by by_cases h : Q (a :: l) <;> simp [h])]
          exact geomRealTupleExpect_le_const k 1 (by norm_num) _ fun l _ _ => by by_cases h : Q (a :: l) <;> simp [h]
        have hgPQ_sum : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * gPQ (j + 1)) := by
          refine summable_geomRealExpect_of_bounded 1 fun a _ => ?_
          rw [abs_of_nonneg (geomRealTupleExpect_nonneg fun l _ _ => by by_cases h : P (a :: l) ∨ Q (a :: l) <;> simp [h])]
          exact geomRealTupleExpect_le_const k 1 (by norm_num) _ fun l _ _ => by by_cases h : P (a :: l) ∨ Q (a :: l) <;> simp [h]
        unfold geomRealExpect
        have hts : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * gPQ (j + 1) ≤
            ∑' j : ℕ, ((1 / 2 : ℝ) ^ (j + 1) * gP (j + 1) + (1 / 2 : ℝ) ^ (j + 1) * gQ (j + 1)) := by
          refine hgPQ_sum.tsum_le_tsum (fun j => ?_) (hgP_sum.add hgQ_sum)
          have ihj := ihk (fun l => P ((j + 1) :: l)) (fun l => Q ((j + 1) :: l))
          have hw : 0 ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
          nlinarith
        exact hts.trans_eq (hgP_sum.tsum_add hgQ_sum)
    exact hsplit m (fun l => 2 * m + Δ ≤ l.sum) (fun l => l.sum + Δ ≤ 2 * m)
  linarith [hcombine, hup, hlo]

/-! ## 4. Coarse–Fine First-Passage Stabilization & Unconditional Proof of Tao (2019) -/

private theorem syracuseValTuple_add (a b n : ℕ) :
    syracuseValTuple (a + b) n = syracuseValTuple a n ++ syracuseValTuple b (iterSyracuse a n) := by
  induction a generalizing n with
  | zero => simp [syracuseValTuple, iterSyracuse]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [syracuseValTuple, iterSyracuse, List.cons_append]
    congr 1
    exact ih (syracuseStep n)

private def boundedLists : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | m + 1, K => (Finset.Icc 1 K).biUnion fun a => (boundedLists m K).image (fun t => a :: t)

private theorem boundedLists_mem_iff (m K : ℕ) (l : List ℕ) :
    l ∈ boundedLists m K ↔ l.length = m ∧ ∀ a ∈ l, 1 ≤ a ∧ a ≤ K := by
  induction m generalizing l with
  | zero =>
    simp only [boundedLists, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by simp at h⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ m ih =>
    simp only [boundedLists, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      obtain ⟨hlen, hmem⟩ := (ih t).mp ht
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact ha
      · exact hmem x hxt
    · rintro ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        have ha : 1 ≤ a ∧ a ≤ K := hmem a (by simp)
        have ht : t.length = m ∧ ∀ x ∈ t, 1 ≤ x ∧ x ≤ K :=
          ⟨by simpa using hlen, fun x hx => hmem x (by simp [hx])⟩
        exact ⟨a, ha, t, (ih t).mpr ht, rfl⟩

private theorem boundedLists_sum_eq (m K : ℕ) (G : List ℕ → ℝ) :
    ∑ l ∈ boundedLists (m + 1) K, (1 / 2 : ℝ) ^ l.sum * G l =
      ∑ a ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ a *
        ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G (a :: l) := by
  let g : ℕ → Finset (List ℕ) := fun a => (boundedLists m K).image (fun t => a :: t)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ) g := by
    intro a _ b _ hab
    change Disjoint (g a) (g b)
    rw [Finset.disjoint_left]
    intro l hla hlb
    rcases Finset.mem_image.mp hla with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hlb with ⟨t₂, _, hcons⟩
    exact hab (List.cons.inj hcons).1.symm
  rw [boundedLists, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_image (fun t₁ _ t₂ _ h => (List.cons.inj h).2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [List.sum_cons, pow_add]
  ring

private theorem sum_boundedLists_le_geomRealTupleExpect (m K : ℕ) (G : List ℕ → ℝ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l ∧ G l ≤ 1) :
    ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l ≤ geomRealTupleExpect m G := by
  induction m generalizing G with
  | zero =>
    simp [boundedLists, geomRealTupleExpect]
  | succ m ih =>
    rw [boundedLists_sum_eq]
    have hstep : ∀ a ∈ Finset.Icc 1 K,
        (1 / 2 : ℝ) ^ a * ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G (a :: l) ≤
          (1 / 2 : ℝ) ^ a * geomRealTupleExpect m (fun l => G (a :: l)) := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      refine mul_le_mul_of_nonneg_left (ih _ fun l hl hpos => ?_) (by positivity)
      exact hG (a :: l) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]
    refine le_trans (Finset.sum_le_sum hstep) ?_
    have hrange :
        ∑ a ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ a * geomRealTupleExpect m (fun l => G (a :: l)) =
          ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => G ((k + 1) :: l)) := by
      refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
      · intro a ha; have := Finset.mem_Icc.mp ha; exact Finset.mem_range.mpr (by omega)
      · intro a₁ ha₁ a₂ ha₂ h; have h1 := Finset.mem_Icc.mp ha₁; have h2 := Finset.mem_Icc.mp ha₂; omega
      · intro k hk; have := Finset.mem_range.mp hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha; have h1 := (Finset.mem_Icc.mp ha).1; simp [Nat.sub_add_cancel h1]
    rw [hrange]
    let g₁ : ℕ → ℝ := fun a => geomRealTupleExpect m (fun l => G (a :: l))
    let seq : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (k + 1) * g₁ (k + 1)
    have hsum_seq : Summable seq := by
      refine summable_geomRealExpect_of_bounded (g := g₁) 1 fun a ha => ?_
      have h0 := geomRealTupleExpect_nonneg (m := m) fun l hl hpos =>
        (hG (a :: l) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]).1
      have h1 := geomRealTupleExpect_le_const m 1 (by norm_num) (fun l => G (a :: l)) fun l hl hpos =>
        hG (a :: l) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]
      rw [abs_of_nonneg h0]
      exact h1
    have hnn_seq : ∀ k : ℕ, 0 ≤ seq k := fun k => by
      dsimp [seq, g₁]
      refine mul_nonneg (by positivity) (geomRealTupleExpect_nonneg fun l hl hpos => ?_)
      exact (hG ((k + 1) :: l) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]).1
    exact hsum_seq.sum_le_tsum (Finset.range K) (fun k _ => hnn_seq k)

private theorem abs_geomRealTupleExpect_sub_boundedLists (m K : ℕ) (G : List ℕ → ℝ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l ∧ G l ≤ 1) :
    |geomRealTupleExpect m G - ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l| ≤
      (m : ℝ) * (1 / 2 : ℝ) ^ K := by
  have hge : 0 ≤ geomRealTupleExpect m G - ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l :=
    sub_nonneg.mpr (sum_boundedLists_le_geomRealTupleExpect m K G hG)
  rw [abs_of_nonneg hge]
  induction m generalizing G with
  | zero => simp [boundedLists, geomRealTupleExpect]
  | succ m ih =>
    rw [boundedLists_sum_eq]
    let g₁ : ℕ → ℝ := fun a => geomRealTupleExpect m (fun l => G (a :: l))
    let seq : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (k + 1) * g₁ (k + 1)
    have hsum_seq : Summable seq := by
      refine summable_geomRealExpect_of_bounded (g := g₁) 1 fun a ha => ?_
      have h0 := geomRealTupleExpect_nonneg (m := m) fun l hl hpos =>
        (hG (a :: l) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]).1
      have h1 := geomRealTupleExpect_le_const m 1 (by norm_num) (fun l => G (a :: l)) fun l hl hpos =>
        hG (a :: l) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]
      rw [abs_of_nonneg h0]
      exact h1
    have hE_eq : geomRealTupleExpect (m + 1) G =
        (∑ k ∈ Finset.range K, seq k) + ∑' k : ℕ, seq (k + K) :=
      (hsum_seq.sum_add_tsum_nat_add K).symm
    have hrange :
        ∑ a ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ a *
            ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G (a :: l) =
          ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) *
            ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G ((k + 1) :: l) := by
      refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
      · intro a ha; have := Finset.mem_Icc.mp ha; exact Finset.mem_range.mpr (by omega)
      · intro a₁ ha₁ a₂ ha₂ h; have h1 := Finset.mem_Icc.mp ha₁; have h2 := Finset.mem_Icc.mp ha₂; omega
      · intro k hk; have := Finset.mem_range.mp hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha; have h1 := (Finset.mem_Icc.mp ha).1; simp [Nat.sub_add_cancel h1]
    rw [hE_eq, hrange]
    have hhead :
        (∑ k ∈ Finset.range K, seq k) -
          ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) *
            ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G ((k + 1) :: l) ≤
          (m : ℝ) * (1 / 2 : ℝ) ^ K := by
      rw [← Finset.sum_sub_distrib]
      have hrewrite :
          ∑ k ∈ Finset.range K, (seq k - (1 / 2 : ℝ) ^ (k + 1) *
              ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G ((k + 1) :: l)) =
            ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) *
              (geomRealTupleExpect m (fun l => G ((k + 1) :: l)) -
                ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G ((k + 1) :: l)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [seq, g₁]; ring
      rw [hrewrite]
      calc
        ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) *
            (geomRealTupleExpect m (fun l => G ((k + 1) :: l)) -
              ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G ((k + 1) :: l))
            ≤ ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) * ((m : ℝ) * (1 / 2 : ℝ) ^ K) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have ihk := ih (fun l => G ((k + 1) :: l)) fun l hl hpos =>
                hG ((k + 1) :: l) (by simp [hl]) fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]
              have hge_k := sub_nonneg.mpr (sum_boundedLists_le_geomRealTupleExpect m K
                (fun l => G ((k + 1) :: l)) fun l hl hpos =>
                hG ((k + 1) :: l) (by simp [hl]) fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl])
              exact mul_le_mul_of_nonneg_left (ihk hge_k) (by positivity)
        _ = (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1)) * ((m : ℝ) * (1 / 2 : ℝ) ^ K) := by
              rw [Finset.sum_mul]
        _ ≤ 1 * ((m : ℝ) * (1 / 2 : ℝ) ^ K) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hgeom := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num)).mul_left (1 / 2 : ℝ)
              have hts : (∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) = 1 := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
                norm_num
              have hle := hgeom.sum_le_tsum (Finset.range K) (fun k _ => by positivity)
              rw [hts] at hle
              simpa [pow_succ', mul_comm] using hle
        _ = (m : ℝ) * (1 / 2 : ℝ) ^ K := one_mul _
    have htail : ∑' k : ℕ, seq (k + K) ≤ (1 / 2 : ℝ) ^ K := by
      have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hbound : ∀ k : ℕ, seq (k + K) ≤ (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k := by
        intro k
        dsimp [seq, g₁]
        have h1 : geomRealTupleExpect m (fun l => G ((k + K + 1) :: l)) ≤ 1 :=
          geomRealTupleExpect_le_const m 1 (by norm_num) _ fun l hl hpos =>
            hG ((k + K + 1) :: l) (by simp [hl]) fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hxl <;> [omega; exact hpos x hxl]
        have heq : (1 / 2 : ℝ) ^ (k + K + 1) = (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k := by
          rw [show k + K + 1 = (K + 1) + k by omega, pow_add]
        rw [heq]
        calc
          (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k * geomRealTupleExpect m (fun l => G ((k + K + 1) :: l))
              ≤ (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k * 1 :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k := mul_one _
      have hts := (hsum_seq.comp_injective (add_left_injective K)).tsum_le_tsum hbound hgeom
      have hsum_geom : (∑' k : ℕ, (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ k) = (1 / 2 : ℝ) ^ K := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ']
        ring
      exact hts.trans_eq hsum_geom
    push_cast
    linarith

private theorem finset_sum_geomRealWeight_le_expect (m K : ℕ) (P : List ℕ → Prop) [DecidablePred P]
    (S : Finset (List ℕ))
    (hS : ∀ l ∈ S, l.length = m ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum ≤ K ∧ P l) :
    ∑ l ∈ S, (1 / 2 : ℝ) ^ l.sum ≤ geomRealTupleExpect m (fun l => if P l then 1 else 0) := by
  classical
  have hsub : S ⊆ (boundedLists m K).filter P := by
    intro l hl
    obtain ⟨hlen, hpos, hsum, hP⟩ := hS l hl
    refine Finset.mem_filter.mpr ⟨(boundedLists_mem_iff m K l).mpr ⟨hlen, fun x hx => ?_⟩, hP⟩
    exact ⟨hpos x hx, le_trans (List.le_sum_of_mem hx) hsum⟩
  calc
    ∑ l ∈ S, (1 / 2 : ℝ) ^ l.sum
        ≤ ∑ l ∈ (boundedLists m K).filter P, (1 / 2 : ℝ) ^ l.sum :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * (if P l then 1 else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> ring
    _ ≤ geomRealTupleExpect m (fun l => if P l then 1 else 0) :=
          sum_boundedLists_le_geomRealTupleExpect m K _ fun _ _ _ => by split_ifs <;> norm_num

private theorem lists_sum_le_card_le_two_pow (K : ℕ) (S : Finset (List ℕ))
    (hS : ∀ l ∈ S, (∀ x ∈ l, 1 ≤ x) ∧ l.sum ≤ K) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ K := by
  have himg : Set.MapsTo (prefixSumSet 0) (S : Set (List ℕ)) ((Finset.range K).powerset : Set (Finset ℕ)) := by
    intro l hl
    obtain ⟨hl_pos, hl_sum⟩ := hS l (Finset.mem_coe.mp hl)
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro y hy
    have hy_mem := (prefixSumSet_spec 0 l hl_pos).2 y hy
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (prefixSumSet 0) (S : Set (List ℕ)) := by
    intro l₁ hl₁ l₂ hl₂ heq
    exact prefixSumSet_injOn 0 l₁ l₂ (hS l₁ (Finset.mem_coe.mp hl₁)).1
      (hS l₂ (Finset.mem_coe.mp hl₂)).1 heq
  have hcard : S.card ≤ (Finset.range K).powerset.card :=
    Finset.card_le_card_of_injOn (prefixSumSet 0) himg hinj
  rw [Finset.card_powerset, Finset.card_range] at hcard
  exact_mod_cast hcard

/-! ### 4.1 Parameters and Numeric Dominance Bounds (`L ≥ 2 ^ 32`) -/

def α_stab : ℝ := 51 / 50
def c_stab : ℝ := 1 / 8
def X₀_stab : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ 33)

def tM_max (L : ℕ) : ℕ := 10 * (L / 33)
def tK_sum (L : ℕ) : ℕ := 3 * tM_max L
def tk_coarse (L : ℕ) : ℕ := L / 200
def tk0_coarse (L : ℕ) : ℕ := L / 400
def tt_log (L : ℕ) : ℕ := Nat.log 2 (L + 2) + 2
def tD_jump (L : ℕ) : ℕ := 20 * tt_log L
def tD0 (L : ℕ) : ℕ := 96 * tt_log L
def tq_sqrt (L : ℕ) : ℕ := Nat.sqrt L
def tDelta_S (L : ℕ) : ℕ := 8 * tt_log L * tq_sqrt L
def tDelta_1 (L : ℕ) : ℕ := tt_log L * tq_sqrt L

private theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hexp := Real.exp_le_exp.mpr (by linarith : Real.log 2 ≤ 1)
  rwa [Real.exp_log (by norm_num)] at hexp

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

private theorem exp_neg_nat_le_half_pow (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
  have hinv : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) two_le_exp_one
  calc
    Real.exp (-(k : ℝ)) = Real.exp ((k : ℝ) * (-1 : ℝ)) := by ring_nf
    _ = (Real.exp (-1 : ℝ)) ^ k := by rw [Real.exp_nat_mul]
    _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hinv k

private theorem half_pow_tt_log_le (L : ℕ) :
    (1 / 2 : ℝ) ^ tt_log L ≤ 1 / (2 * ((L : ℝ) + 2)) := by
  have hlt : L + 2 < 2 ^ (Nat.log 2 (L + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) (L + 2)
  have hpow : 2 * (L + 2) ≤ 2 ^ tt_log L := by
    dsimp [tt_log]
    rw [show Nat.log 2 (L + 2) + 2 = (Nat.log 2 (L + 2) + 1) + 1 by omega, pow_succ']
    omega
  have hpos : (0 : ℝ) < 2 * ((L : ℝ) + 2) := by positivity
  have hcast : (2 * ((L : ℝ) + 2)) ≤ (2 : ℝ) ^ tt_log L := by exact_mod_cast hpow
  rw [one_div, inv_pow, ← one_div]
  exact one_div_le_one_div_of_le hpos hcast

private theorem rpow_poly_decay_two_step (r : ℕ) (hr : 32 ≤ r) :
    800 * (r + 3) ≤ 2 ^ (r - (r / 2 + 1)) := by
  have hbase : ∀ k : ℕ,
      800 * (k + 32 + 3) ≤ 2 ^ ((k + 32) - ((k + 32) / 2 + 1)) ∧
        800 * (k + 33 + 3) ≤ 2 ^ ((k + 33) - ((k + 33) / 2 + 1)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · constructor <;> decide
      · constructor <;> decide
      · have h0 := (ih k (by omega)).1
        have h1 := (ih k (by omega)).2
        have he1 : (k + 2 + 32) - ((k + 2 + 32) / 2 + 1) =
            ((k + 32) - ((k + 32) / 2 + 1)) + 1 := by omega
        have he2 : (k + 2 + 33) - ((k + 2 + 33) / 2 + 1) =
            ((k + 33) - ((k + 33) / 2 + 1)) + 1 := by omega
        rw [he1, he2, pow_succ', pow_succ']
        constructor <;> omega
  have hk := (hbase (r - 32)).1
  rwa [Nat.sub_add_cancel hr] at hk

private theorem tDelta_S_le_div_50 {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    tDelta_S L ≤ L / 50 := by
  set r : ℕ := Nat.log 2 L
  have hr_ge : 32 ≤ r := by
    have hlog := Nat.log_mono_right (b := 2) hL
    have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
    omega
  have hr_pow_le : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hlog2_le : tt_log L ≤ r + 3 := by
    dsimp [tt_log]
    have hL2_lt : L + 2 < 2 ^ (r + 2) := by
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      have h2r : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
      omega
    have hlt_log := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2_lt
    omega
  have hsqrt_lt : tq_sqrt L < 2 ^ (r / 2 + 1) := by
    dsimp [tq_sqrt]
    rw [Nat.sqrt_lt']
    have he : r + 1 ≤ 2 * (r / 2 + 1) := by omega
    calc L < 2 ^ (r + 1) := hL_lt
      _ ≤ 2 ^ (2 * (r / 2 + 1)) := Nat.pow_le_pow_right (by decide) he
      _ = (2 ^ (r / 2 + 1)) ^ 2 := by rw [Nat.pow_mul']
  have hstep := rpow_poly_decay_two_step r hr_ge
  have hmul_pow : 800 * (r + 3) * 2 ^ (r / 2 + 1) ≤ 2 ^ r := by
    calc 800 * (r + 3) * 2 ^ (r / 2 + 1)
        ≤ 2 ^ (r - (r / 2 + 1)) * 2 ^ (r / 2 + 1) :=
          Nat.mul_le_mul_right _ hstep
      _ = 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h50 : 50 * tDelta_S L ≤ L := by
    dsimp [tDelta_S]
    calc 50 * (8 * tt_log L * tq_sqrt L)
        = (400 * tt_log L) * tq_sqrt L := by ring
      _ ≤ (400 * (r + 3)) * 2 ^ (r / 2 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 400 hlog2_le) (Nat.le_of_lt hsqrt_lt)
      _ ≤ (800 * (r + 3)) * 2 ^ (r / 2 + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ r := hmul_pow
      _ ≤ L := hr_pow_le
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 50)).mpr (by omega)

/-! ### 4.2 Generic Shell Bad-Event Bound & `none` Tail Concentration -/

private theorem boundedLists_reverse_bij (m K : ℕ) (G : List ℕ → ℝ) :
    ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l.reverse =
      ∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l := by
  refine Finset.sum_bij (fun l _ => l.reverse) ?_ ?_ ?_ ?_
  · intro l hl
    rw [boundedLists_mem_iff] at hl ⊢
    exact ⟨by simp [hl.1], fun a ha => hl.2 a (List.mem_reverse.mp ha)⟩
  · intro l₁ _ l₂ _ h
    simpa using congrArg List.reverse h
  · intro l hl
    refine ⟨l.reverse, ?_, List.reverse_reverse l⟩
    rw [boundedLists_mem_iff] at hl ⊢
    exact ⟨by simp [hl.1], fun a ha => hl.2 a (List.mem_reverse.mp ha)⟩
  · intro l _; rw [List.sum_reverse]

private theorem geomRealTupleExpect_reverse (m : ℕ) (G : List ℕ → ℝ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l ∧ G l ≤ 1) :
    geomRealTupleExpect m (fun l => G l.reverse) = geomRealTupleExpect m G := by
  have hG_rev : ∀ (l : List ℕ), l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l.reverse ∧ G l.reverse ≤ 1 :=
    fun (l : List ℕ) hl hpos => hG l.reverse (by rw [List.length_reverse, hl]) fun a ha =>
      hpos a (List.mem_reverse.mp ha)
  by_contra hne
  have hdiff_pos : 0 < |geomRealTupleExpect m (fun l => G l.reverse) - geomRealTupleExpect m G| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one
    (show 0 < |geomRealTupleExpect m (fun l => G l.reverse) - geomRealTupleExpect m G| /
      (2 * ((m : ℝ) + 1)) by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 := abs_geomRealTupleExpect_sub_boundedLists m K (fun l => G l.reverse) hG_rev
  have h2 := abs_geomRealTupleExpect_sub_boundedLists m K G hG
  rw [boundedLists_reverse_bij] at h1
  have htri : |geomRealTupleExpect m (fun l => G l.reverse) - geomRealTupleExpect m G| ≤
      2 * ((m : ℝ) * (1 / 2 : ℝ) ^ K) := by
    have htri' := abs_sub_le (geomRealTupleExpect m (fun l => G l.reverse))
      (∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l) (geomRealTupleExpect m G)
    rw [abs_sub_comm (∑ l ∈ boundedLists m K, (1 / 2 : ℝ) ^ l.sum * G l) (geomRealTupleExpect m G)] at htri'
    linarith
  have hm_le : 2 * ((m : ℝ) * (1 / 2 : ℝ) ^ K) <
      |geomRealTupleExpect m (fun l => G l.reverse) - geomRealTupleExpect m G| := by
    have hpos_m : 0 < 2 * ((m : ℝ) + 1) := by positivity
    have hmul := mul_lt_mul_of_pos_left hK hpos_m
    rw [mul_div_cancel₀ _ hpos_m.ne'] at hmul
    have hle_m : 2 * ((m : ℝ) * (1 / 2 : ℝ) ^ K) ≤ 2 * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ K := by
      have : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
      have : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
      nlinarith
    linarith
  linarith

theorem oddShell_bad_tuple_weight_le {a b m M_max : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hm : m ≤ M_max) (Bad : List ℕ → Prop) [DecidablePred Bad] :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ Bad (syracuseValTuple m n)), (n : ℝ)⁻¹ ≤
      ((m : ℝ) * (27 / 32 : ℝ) ^ M_max + geomRealTupleExpect m (fun l => if Bad l then 1 else 0)) *
          ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) +
        (1 + (m : ℝ) * (27 / 32 : ℝ) ^ M_max) * ((2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ)) := by
  classical
  let K : ℕ := 3 * M_max
  let S_hi := (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ K + 1 ≤ sumSyracuseVal m n)
  let S_lo := (Finset.Ico a b).filter
    (fun n => n % 2 = 1 ∧ sumSyracuseVal m n ≤ K ∧ Bad (syracuseValTuple m n))
  have hsub_part :
      (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ Bad (syracuseValTuple m n)) ⊆ S_hi ∪ S_lo := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ico, hn_odd, hn_bad⟩
    rw [Finset.mem_union]
    by_cases hgt : K + 1 ≤ sumSyracuseVal m n
    · left; exact Finset.mem_filter.mpr ⟨hn_ico, hn_odd, hgt⟩
    · right; exact Finset.mem_filter.mpr ⟨hn_ico, hn_odd, by omega, hn_bad⟩
  have hsplit_sum :
      ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ Bad (syracuseValTuple m n)), (n : ℝ)⁻¹ ≤
        ∑ n ∈ S_hi, (n : ℝ)⁻¹ + ∑ n ∈ S_lo, (n : ℝ)⁻¹ := by
    calc
      ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ Bad (syracuseValTuple m n)), (n : ℝ)⁻¹
          ≤ ∑ n ∈ S_hi ∪ S_lo, (n : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_part (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ∑ n ∈ S_hi, (n : ℝ)⁻¹ + ∑ n ∈ S_lo, (n : ℝ)⁻¹ := by
            have := Finset.sum_union_inter (f := fun x : ℕ => (x : ℝ)⁻¹) (s₁ := S_hi) (s₂ := S_lo)
            have hinter_nn : 0 ≤ ∑ x ∈ S_hi ∩ S_lo, (x : ℝ)⁻¹ :=
              Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
            linarith
  have hhi_bd : ∑ n ∈ S_hi, (n : ℝ)⁻¹ ≤
      (m : ℝ) * (27 / 32 : ℝ) ^ M_max *
        ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ)) + (2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ)) :=
    oddShell_sumSyracuseVal_gt_le ha hab hm
  let L_bad : Finset (List ℕ) := S_lo.image (syracuseValTuple m)
  let fib (l : List ℕ) : Finset ℕ :=
    (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ syracuseValTuple m n = l)
  have hS_lo_sub : S_lo ⊆ L_bad.biUnion fib := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ico, hn_odd, _, _⟩
    exact Finset.mem_biUnion.mpr
      ⟨syracuseValTuple m n, Finset.mem_image_of_mem _ hn,
        Finset.mem_filter.mpr ⟨hn_ico, hn_odd, rfl⟩⟩
  have hL_props : ∀ l ∈ L_bad,
      l.length = m ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum ≤ K ∧ Bad l := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨n, hn, rfl⟩
    rcases Finset.mem_filter.mp hn with ⟨_, hn_odd, hsum_le, hbad⟩
    exact ⟨syracuseValTuple_length m n, syracuseValTuple_pos hn_odd,
      by rw [syracuseValTuple_sum]; exact hsum_le, hbad⟩
  have hfib_le : ∀ l ∈ L_bad,
      ∑ n ∈ fib l, (n : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) + 2 / (a : ℝ) := by
    intro l hl
    obtain ⟨hlen, hpos, _, _⟩ := hL_props l hl
    have hcyl := oddShell_cylinder_weight_le ha hab l hpos
    rwa [hlen] at hcyl
  have hsum_geom_le : ∑ l ∈ L_bad, (1 / 2 : ℝ) ^ l.sum ≤
      geomRealTupleExpect m (fun l => if Bad l then 1 else 0) :=
    finset_sum_geomRealWeight_le_expect m K Bad L_bad hL_props
  have hcard_le : (L_bad.card : ℝ) ≤ (2 : ℝ) ^ K :=
    lists_sum_le_card_le_two_pow K L_bad fun l hl =>
      let h := hL_props l hl; ⟨h.2.1, h.2.2.1⟩
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hlog_nn : 0 ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
    Real.log_nonneg ((one_le_div ha_pos).mpr (by exact_mod_cast hab))
  have hlo_bd : ∑ n ∈ S_lo, (n : ℝ)⁻¹ ≤
      geomRealTupleExpect m (fun l => if Bad l then 1 else 0) *
          ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) +
        (2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ) := by
    calc
      ∑ n ∈ S_lo, (n : ℝ)⁻¹ ≤ ∑ n ∈ L_bad.biUnion fib, (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_lo_sub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ∑ l ∈ L_bad, ∑ n ∈ fib l, (n : ℝ)⁻¹ :=
        sum_biUnion_le_of_nonneg L_bad fib (fun n => (n : ℝ)⁻¹)
          (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ∑ l ∈ L_bad, ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ l.sum) * Real.log ((b : ℝ) / (a : ℝ)) + 2 / (a : ℝ)) :=
        Finset.sum_le_sum hfib_le
      _ = (∑ l ∈ L_bad, (1 / 2 : ℝ) ^ l.sum) * ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) +
            (L_bad.card : ℝ) * (2 / (a : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun l _ => by ring
      _ ≤ geomRealTupleExpect m (fun l => if Bad l then 1 else 0) *
            ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) +
          (2 : ℝ) ^ K * (2 / (a : ℝ)) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hsum_geom_le (by positivity))
            (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      _ = geomRealTupleExpect m (fun l => if Bad l then 1 else 0) *
            ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) +
          (2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ) := by
          have hpow : (2 : ℝ) ^ (3 * M_max + 1) = (2 : ℝ) ^ K * 2 := by
            dsimp [K]; rw [pow_succ]
          rw [hpow]; ring
  linarith [hsplit_sum, hhi_bd, hlo_bd]

theorem oddShell_bad_rev_tuple_weight_le {a b m M_max : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hm : m ≤ M_max) (Bad : List ℕ → Prop) [DecidablePred Bad] :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ Bad (syracuseValTuple m n).reverse), (n : ℝ)⁻¹ ≤
      ((m : ℝ) * (27 / 32 : ℝ) ^ M_max + geomRealTupleExpect m (fun l => if Bad l then 1 else 0)) *
          ((1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ))) +
        (1 + (m : ℝ) * (27 / 32 : ℝ) ^ M_max) * ((2 : ℝ) ^ (3 * M_max + 1) / (a : ℝ)) := by
  classical
  have h := oddShell_bad_tuple_weight_le ha hab hm (fun l => Bad l.reverse)
  have heq_E : geomRealTupleExpect m (fun l => if Bad l.reverse then (1 : ℝ) else 0) =
      geomRealTupleExpect m (fun l => if Bad l then 1 else 0) :=
    geomRealTupleExpect_reverse m (fun l => if Bad l then (1 : ℝ) else 0)
      fun _ _ _ => by split_ifs <;> norm_num
  rw [heq_E] at h
  convert h using 2

private theorem two_pow_32_shell_facts {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let B : ℕ := ⌊x⌋₊
    let L : ℕ := Nat.log 2 B
    2 ^ 32 ≤ L ∧ 2 ^ 32 ≤ B ∧ 2 ≤ Y ∧ ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ ∧
      (B : ℝ) ≤ (⌈Y⌉₊ : ℝ) ∧ ((⌈Y ^ α_stab⌉₊ : ℝ) ≤ 2 * Y ^ α_stab) ∧
      Y ^ α_stab ≤ (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ)) := by
  intro B L
  have hx_ge : (2 : ℝ) ^ ((2 : ℝ) ^ 33) ≤ x := hx
  have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hx_gt2 : 2 ≤ x := by linarith
  have hB2_r : ((2 ^ 32 : ℕ) : ℝ) ≤ x := by
    have h1 : ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ (32 : ℝ) := by norm_num
    have h2 : (2 : ℝ) ^ (32 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith
  have hB_ge : 2 ^ 32 ≤ B := Nat.le_floor hB2_r
  have hx_lt_pow : x < (2 : ℝ) ^ (L + 1) := by
    have hB1 : x < (B : ℝ) + 1 := Nat.lt_floor_add_one x
    have hB_pow : B + 1 ≤ 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
    have hB_pow' : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hB_pow
    linarith
  have hL_ge : 2 ^ 32 ≤ L := by
    have hrpow_lt : (2 : ℝ) ^ ((2 : ℝ) ^ 33) < (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact lt_of_le_of_lt hx_ge hx_lt_pow
    have hexp_lt : (2 : ℝ) ^ 33 < ((L + 1 : ℕ) : ℝ) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hrpow_lt
    have hexp_nat : 2 ^ 33 < L + 1 := by
      have hcast : ((2 ^ 33 : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact hexp_lt
      exact_mod_cast hcast
    omega
  have hY_ge_x : x ≤ Y := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
      _ ≤ Y := hY_lo
  have hY_ge2 : 2 ≤ Y := le_trans hx_gt2 hY_ge_x
  have hB_le_Y : (B : ℝ) ≤ (⌈Y⌉₊ : ℝ) :=
    le_trans (Nat.floor_le hx_pos.le) (le_trans hY_ge_x (Nat.le_ceil Y))
  have hY_pos : 0 < Y := by linarith
  have hYa_ge : 16 * Y ≤ Y ^ α_stab := by
    have h1 : (2 : ℝ) ^ (200 : ℝ) ≤ Y := by
      have h200 : (2 : ℝ) ^ (200 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith
    have h02 : (2 : ℝ) ^ 4 ≤ Y ^ (α_stab - 1) := by
      calc (2 : ℝ) ^ 4 = ((2 : ℝ) ^ (200 : ℝ)) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num), show (200 : ℝ) * (1 / 50 : ℝ) = (4 : ℕ) by norm_num,
              Real.rpow_natCast]
        _ ≤ Y ^ (α_stab - 1) := by
            rw [show α_stab - 1 = (1 / 50 : ℝ) by norm_num [α_stab]]
            exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    calc 16 * Y = (2 : ℝ) ^ 4 * Y := by norm_num
      _ ≤ Y ^ (α_stab - 1) * Y ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h02 hY_pos.le
      _ = Y ^ α_stab := by
            rw [← Real.rpow_add hY_pos]; norm_num
  have hgap : ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ := by
    have h1 : (⌈Y⌉₊ : ℝ) + 4 < Y + 5 := by linarith [Nat.ceil_lt_add_one hY_pos.le]
    have h2 : Y + 5 ≤ Y ^ α_stab := by linarith
    have h3 : ((⌈Y⌉₊ + 4 : ℕ) : ℝ) < (⌈Y ^ α_stab⌉₊ : ℝ) := by
      push_cast; exact lt_of_lt_of_le h1 (le_trans h2 (Nat.le_ceil _))
    exact_mod_cast h3.le
  have hYa_pos : 0 < Y ^ α_stab := Real.rpow_pos_of_pos hY_pos _
  have hYa_ge2 : 2 ≤ Y ^ α_stab := by linarith
  have hceil_Ya_le : (⌈Y ^ α_stab⌉₊ : ℝ) ≤ 2 * Y ^ α_stab := by
    linarith [Nat.ceil_lt_add_one hYa_pos.le]
  have hYa_pow : Y ^ α_stab ≤ (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ)) := by
    have hY3 : Y ^ α_stab ≤ x ^ (α_stab ^ 2 * α_stab) := by
      calc Y ^ α_stab ≤ (x ^ (α_stab ^ 2)) ^ α_stab :=
            Real.rpow_le_rpow hY_pos.le hY_hi (by norm_num [α_stab])
        _ = x ^ (α_stab ^ 2 * α_stab) := by rw [← Real.rpow_mul hx_pos.le]
    have hexp_le : α_stab ^ 2 * α_stab ≤ (1062 / 1000 : ℝ) := by norm_num [α_stab]
    have h1x : 1 ≤ x := by linarith
    have hx_le_pow3 : x ^ (α_stab ^ 2 * α_stab) ≤ x ^ (1062 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1x hexp_le
    have hpow_mono : x ^ (1062 / 1000 : ℝ) ≤ ((2 : ℝ) ^ (L + 1)) ^ (1062 / 1000 : ℝ) :=
      Real.rpow_le_rpow hx_pos.le hx_lt_pow.le (by norm_num)
    have hpow_rw : ((2 : ℝ) ^ (L + 1)) ^ (1062 / 1000 : ℝ) =
        (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; rfl
    linarith [hY3, hx_le_pow3, hpow_mono]
  exact ⟨hL_ge, hB_ge, hY_ge2, hgap, hB_le_Y, hceil_Ya_le, hYa_pow⟩

private theorem iterSyracuse_le_B_of_sum_ge {x Y : ℝ} {n : ℕ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    (hn : n ∈ oddShell Y α_stab)
    (hsum : 2 * tM_max (Nat.log 2 ⌊x⌋₊) - tDelta_S (Nat.log 2 ⌊x⌋₊) ≤
      sumSyracuseVal (tM_max (Nat.log 2 ⌊x⌋₊)) n) :
    iterSyracuse (tM_max (Nat.log 2 ⌊x⌋₊)) n ≤ ⌊x⌋₊ := by
  set B : ℕ := ⌊x⌋₊
  set L : ℕ := Nat.log 2 B
  set M : ℕ := tM_max L
  set Δ : ℕ := tDelta_S L
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  have hL_ge : 2 ^ 32 ≤ L := hf.1
  have hB_ge : 2 ^ 32 ≤ B := hf.2.1
  have hY_ge2 : 2 ≤ Y := hf.2.2.1
  have hY_pos : 0 < Y := by linarith
  have hceil_Ya := hf.2.2.2.2.2.1
  have hYa_pow := hf.2.2.2.2.2.2
  have h2L_le_B : (2 : ℝ) ^ L ≤ (B : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : B ≠ 0)
  have h3M_le : (3 : ℝ) ^ M ≤ (B : ℝ) / 2 := by
    have h310 : (3 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 16 := by norm_num
    have hpow : (3 : ℝ) ^ M = ((3 : ℝ) ^ 10) ^ (L / 33) := by
      dsimp [M, tM_max]; rw [pow_mul]
    have hle16 : ((2 : ℝ) ^ 16) ^ (L / 33) = (2 : ℝ) ^ (16 * (L / 33)) := by rw [← pow_mul]
    have hexp : 16 * (L / 33) ≤ L - 1 := by omega
    have h2L1 : (2 : ℝ) ^ (L - 1) = (2 : ℝ) ^ L / 2 := by
      have : L = (L - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    calc (3 : ℝ) ^ M ≤ ((2 : ℝ) ^ 16) ^ (L / 33) := by
          rw [hpow]; exact pow_le_pow_left₀ (by positivity) h310 _
      _ = (2 : ℝ) ^ (16 * (L / 33)) := hle16
      _ ≤ (2 : ℝ) ^ (L - 1) := pow_le_pow_right₀ (by norm_num) hexp
      _ = (2 : ℝ) ^ L / 2 := h2L1
      _ ≤ (B : ℝ) / 2 := by linarith
  have hn_lt : (n : ℝ) ≤ 2 * Y ^ α_stab := by
    have hnb := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
    have hn_r : (n : ℝ) ≤ (⌈Y ^ α_stab⌉₊ : ℝ) := by exact_mod_cast hnb.le
    linarith
  have haff := iterSyracuse_le_affine M n
  let S : ℕ := sumSyracuseVal M n
  have haff_r : (2 : ℝ) ^ S * (iterSyracuse M n : ℝ) ≤ (3 : ℝ) ^ M * (n : ℝ) + (3 : ℝ) ^ M * (2 : ℝ) ^ S := by
    exact_mod_cast haff
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hΔ_le : Δ ≤ L / 50 := tDelta_S_le_div_50 hL_ge
  have h34_pow : (3 / 4 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (4 * (L / 33)) := by
    have h34 : (3 / 4 : ℝ) ^ 10 ≤ (1 / 2 : ℝ) ^ 4 := by norm_num
    have hpow : (3 / 4 : ℝ) ^ M = ((3 / 4 : ℝ) ^ 10) ^ (L / 33) := by
      dsimp [M, tM_max]; rw [pow_mul]
    rw [hpow, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h34 _
  have h2M_diff : 2 * M ≤ S + Δ := by omega
  have hterm1 : (3 : ℝ) ^ M * (n : ℝ) / (2 : ℝ) ^ S ≤ (B : ℝ) / 2 := by
    have hpow_S : (2 : ℝ) ^ (2 * M) ≤ (2 : ℝ) ^ S * (2 : ℝ) ^ Δ := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) h2M_diff
    have hfrac : (3 : ℝ) ^ M / (2 : ℝ) ^ S ≤ (3 / 4 : ℝ) ^ M * (2 : ℝ) ^ Δ := by
      have h4 : (2 : ℝ) ^ (2 * M) = (4 : ℝ) ^ M := by rw [pow_mul]; norm_num
      rw [div_le_iff₀ h2S_pos]
      calc (3 : ℝ) ^ M = (3 / 4 : ℝ) ^ M * (4 : ℝ) ^ M := by rw [← mul_pow]; norm_num
        _ = (3 / 4 : ℝ) ^ M * (2 : ℝ) ^ (2 * M) := by rw [h4]
        _ ≤ (3 / 4 : ℝ) ^ M * ((2 : ℝ) ^ S * (2 : ℝ) ^ Δ) :=
            mul_le_mul_of_nonneg_left hpow_S (by positivity)
        _ = (3 / 4 : ℝ) ^ M * (2 : ℝ) ^ Δ * (2 : ℝ) ^ S := by ring
    have hexp_cmp : (Δ : ℝ) + (L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1 - ((4 * (L / 33) : ℕ) : ℝ) ≤
        (L - 1 : ℕ) := by
      have h50 : 50 * Δ ≤ L := le_trans (Nat.mul_le_mul_left 50 hΔ_le) (Nat.mul_div_le L 50)
      have h50_r : 50 * (Δ : ℝ) ≤ (L : ℝ) := by exact_mod_cast h50
      have h33 : L ≤ 33 * (L / 33) + 32 := by
        have hlt := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L)
        omega
      have h33_r : (L : ℝ) ≤ 33 * ((L / 33 : ℕ) : ℝ) + 32 := by exact_mod_cast h33
      have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
      have h1L : 1 ≤ L := by omega
      have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub h1L, Nat.cast_one]
      have hcast4 : ((4 * (L / 33) : ℕ) : ℝ) = 4 * ((L / 33 : ℕ) : ℝ) := by push_cast; rfl
      rw [hLm1, hcast4]
      linarith
    have hrpow_bd : (1 / 2 : ℝ) ^ (4 * (L / 33)) * (2 : ℝ) ^ Δ * (2 * Y ^ α_stab) ≤ (2 : ℝ) ^ (L - 1) := by
      calc (1 / 2 : ℝ) ^ (4 * (L / 33)) * (2 : ℝ) ^ Δ * (2 * Y ^ α_stab)
          ≤ (2 : ℝ) ^ (-((4 * (L / 33) : ℕ) : ℝ)) * (2 : ℝ) ^ (Δ : ℝ) *
              ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ))) := by
            have h12 : (1 / 2 : ℝ) ^ (4 * (L / 33)) = (2 : ℝ) ^ (-((4 * (L / 33) : ℕ) : ℝ)) := by
              rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
            rw [h12, Real.rpow_natCast, Real.rpow_one]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYa_pow (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ ((Δ : ℝ) + (L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1 - ((4 * (L / 33) : ℕ) : ℝ)) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            ring_nf
        _ ≤ (2 : ℝ) ^ ((L - 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_cmp
        _ = (2 : ℝ) ^ (L - 1) := Real.rpow_natCast _ _
    have h2L1 : (2 : ℝ) ^ (L - 1) ≤ (B : ℝ) / 2 := by
      have : L = (L - 1) + 1 := by omega
      have h2eq : (2 : ℝ) ^ (L - 1) = (2 : ℝ) ^ L / 2 := by
        conv_rhs => rw [this, pow_succ]
        ring
      linarith
    calc (3 : ℝ) ^ M * (n : ℝ) / (2 : ℝ) ^ S
        = ((3 : ℝ) ^ M / (2 : ℝ) ^ S) * (n : ℝ) := by ring
      _ ≤ ((3 / 4 : ℝ) ^ M * (2 : ℝ) ^ Δ) * (2 * Y ^ α_stab) :=
          mul_le_mul hfrac hn_lt (Nat.cast_nonneg _) (by positivity)
      _ ≤ ((1 / 2 : ℝ) ^ (4 * (L / 33)) * (2 : ℝ) ^ Δ) * (2 * Y ^ α_stab) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h34_pow (by positivity)) (by positivity)
      _ ≤ (2 : ℝ) ^ (L - 1) := hrpow_bd
      _ ≤ (B : ℝ) / 2 := h2L1
  have hiter_le : (iterSyracuse M n : ℝ) ≤ (B : ℝ) := by
    have hdiv : (iterSyracuse M n : ℝ) ≤ (3 : ℝ) ^ M * (n : ℝ) / (2 : ℝ) ^ S + (3 : ℝ) ^ M := by
      have hmul : (iterSyracuse M n : ℝ) * (2 : ℝ) ^ S ≤
          ((3 : ℝ) ^ M * (n : ℝ) / (2 : ℝ) ^ S + (3 : ℝ) ^ M) * (2 : ℝ) ^ S := by
        rw [add_mul, div_mul_cancel₀ _ h2S_pos.ne']
        linarith [haff_r]
      exact le_of_mul_le_mul_right hmul h2S_pos
    linarith [hterm1, h3M_le]
  exact_mod_cast hiter_le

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

private theorem geomRealTupleExpect_add_of_bd (m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (G₁ G₂ : List ℕ → ℝ)
    (h1 : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → 0 ≤ G₁ l ∧ G₁ l ≤ B)
    (h2 : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → 0 ≤ G₂ l ∧ G₂ l ≤ B) :
    geomRealTupleExpect m (fun l => G₁ l + G₂ l) =
      geomRealTupleExpect m G₁ + geomRealTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => simp [geomRealTupleExpect]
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
    have hcongr : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) *
        geomRealTupleExpect m (fun l => G₁ ((k + 1) :: l) + G₂ ((k + 1) :: l))) =
        fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => G₁ ((k + 1) :: l)) +
          (1 / 2 : ℝ) ^ (k + 1) * geomRealTupleExpect m (fun l => G₂ ((k + 1) :: l)) := by
      funext k
      rw [ih (fun l => G₁ ((k + 1) :: l)) (fun l => G₂ ((k + 1) :: l))
        (fun l hl hm => h1 _ (by simp [hl]) fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem])
        (fun l hl hm => h2 _ (by simp [hl]) fun x hx => by rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact hm x hmem])]
      ring
    rw [hcongr, (hs G₁ h1).tsum_add (hs G₂ h2)]

private theorem geomRealTupleExpect_finset_sum_of_bd {ι : Type*} (s : Finset ι) (m : ℕ)
    (B : ℝ) (hB : 0 ≤ B) (F : ι → List ℕ → ℝ)
    (hF : ∀ i ∈ s, ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) → 0 ≤ F i l ∧ F i l ≤ B) :
    geomRealTupleExpect m (fun l => ∑ i ∈ s, F i l) = ∑ i ∈ s, geomRealTupleExpect m (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (fun _ : List ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) * 1 by funext _; ring,
      geomRealTupleExpect_mul_left, zero_mul]
  | insert a s ha ih =>
    have hsum_congr : (fun l => ∑ i ∈ insert a s, F i l) = fun l => F a l + ∑ i ∈ s, F i l := by
      funext l; exact Finset.sum_insert ha
    have ha_bd := hF a (Finset.mem_insert_self a s)
    have hs_bd : ∀ l, l.length = m → (∀ c ∈ l, 1 ≤ c) →
        0 ≤ ∑ i ∈ s, F i l ∧ ∑ i ∈ s, F i l ≤ (s.card : ℝ) * B := by
      intro l hl hm
      refine ⟨Finset.sum_nonneg fun i hi => (hF i (Finset.mem_insert_of_mem hi) l hl hm).1, ?_⟩
      calc ∑ i ∈ s, F i l ≤ ∑ _i ∈ s, B :=
            Finset.sum_le_sum fun i hi => (hF i (Finset.mem_insert_of_mem hi) l hl hm).2
        _ = (s.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    have hBtot : 0 ≤ max B ((s.card : ℝ) * B) := le_max_of_le_left hB
    rw [hsum_congr, geomRealTupleExpect_add_of_bd m (max B ((s.card : ℝ) * B)) hBtot
      (F a) (fun l => ∑ i ∈ s, F i l)
      (fun l hl hm => ⟨(ha_bd l hl hm).1, le_trans (ha_bd l hl hm).2 (le_max_left _ _)⟩)
      (fun l hl hm => ⟨(hs_bd l hl hm).1, le_trans (hs_bd l hl hm).2 (le_max_right _ _)⟩),
      Finset.sum_insert ha, ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

private theorem tt_log_ge_34 {L : ℕ} (hL : 2 ^ 32 ≤ L) : 34 ≤ tt_log L := by
  dsimp [tt_log]
  have h1 : 2 ^ 32 ≤ L + 2 := by omega
  have h2 := Nat.log_mono_right (b := 2) h1
  have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
  omega

private theorem half_L_le_sq_tq_sqrt {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    L ≤ 2 * (tq_sqrt L) ^ 2 := by
  dsimp [tq_sqrt]
  have h1 : 2 ≤ Nat.sqrt L := Nat.le_sqrt.mpr (by omega)
  have hlt : L < (Nat.sqrt L + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt L
  nlinarith

private theorem tDelta_1_le_div_800 {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    tDelta_1 L ≤ L / 800 := by
  set r : ℕ := Nat.log 2 L
  have hr_ge : 32 ≤ r := by
    have hlog := Nat.log_mono_right (b := 2) hL
    have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
    omega
  have hr_pow_le : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hlog2_le : tt_log L ≤ r + 3 := by
    dsimp [tt_log]
    have hL2_lt : L + 2 < 2 ^ (r + 2) := by
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      have h2r : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
      omega
    have hlt_log := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2_lt
    omega
  have hsqrt_lt : tq_sqrt L < 2 ^ (r / 2 + 1) := by
    dsimp [tq_sqrt]
    rw [Nat.sqrt_lt']
    have he : r + 1 ≤ 2 * (r / 2 + 1) := by omega
    calc L < 2 ^ (r + 1) := hL_lt
      _ ≤ 2 ^ (2 * (r / 2 + 1)) := Nat.pow_le_pow_right (by decide) he
      _ = (2 ^ (r / 2 + 1)) ^ 2 := by rw [Nat.pow_mul']
  have hstep := rpow_poly_decay_two_step r hr_ge
  have h800 : 800 * tDelta_1 L ≤ L := by
    dsimp [tDelta_1]
    calc 800 * (tt_log L * tq_sqrt L)
        = (800 * tt_log L) * tq_sqrt L := by ring
      _ ≤ (800 * (r + 3)) * 2 ^ (r / 2 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 800 hlog2_le) (Nat.le_of_lt hsqrt_lt)
      _ ≤ 2 ^ (r - (r / 2 + 1)) * 2 ^ (r / 2 + 1) := Nat.mul_le_mul_right _ hstep
      _ = 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ L := hr_pow_le
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 800)).mpr (by omega)

private theorem log_poly_eighth_le_nat (r : ℕ) (hr : 32 ≤ r) :
    (r + 3) ^ 8 * 2 ^ 8 ≤ 2 ^ (3 * r) := by
  have hlin : ∀ k : ℕ, k + 35 ≤ 2 ^ (k / 4 + 6) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases lt_or_ge k 4 with hk | hk
      · interval_cases k <;> decide
      · have ih4 := ih (k - 4) (by omega)
        have hdiv : k / 4 + 6 = ((k - 4) / 4 + 6) + 1 := by omega
        rw [hdiv, pow_succ]
        omega
  set k := r - 32
  have hrk : r = k + 32 := by omega
  have h1 : r + 3 ≤ 2 ^ (k / 4 + 6) := by rw [hrk]; exact hlin k
  have hpow : (r + 3) ^ 8 * 2 ^ 8 ≤ (2 ^ (k / 4 + 6)) ^ 8 * 2 ^ 8 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 8)
  have hexp : 8 * (k / 4 + 6) + 8 ≤ 3 * r := by omega
  calc (r + 3) ^ 8 * 2 ^ 8
      ≤ (2 ^ (k / 4 + 6)) ^ 8 * 2 ^ 8 := hpow
    _ = 2 ^ (8 * (k / 4 + 6) + 8) := by rw [← pow_mul, mul_comm (k / 4 + 6) 8, ← pow_add]
    _ ≤ 2 ^ (3 * r) := Nat.pow_le_pow_right (by decide) hexp

private theorem tt_log_mul_tq_sqrt_div_le {x : ℝ} (hx : X₀_stab ≤ x) :
    let L : ℕ := Nat.log 2 ⌊x⌋₊
    ((tt_log L : ℝ) * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ 2 * (Real.log x) ^ (-c_stab) := by
  intro L
  set B : ℕ := ⌊x⌋₊
  have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h1x : 1 ≤ x := by linarith
  have hf := two_pow_32_shell_facts hx (le_rfl : x ^ α_stab ≤ x ^ α_stab)
    (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num [α_stab]))
  have hL_ge : 2 ^ 32 ≤ L := hf.1
  have hB_ge : 2 ^ 32 ≤ B := hf.2.1
  set r : ℕ := Nat.log 2 L
  have hr_ge : 32 ≤ r := by
    have hlog := Nat.log_mono_right (b := 2) hL_ge
    have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
    omega
  have hr_pow_le : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hlog2_le : tt_log L ≤ r + 3 := by
    dsimp [tt_log]
    have hL2_lt : L + 2 < 2 ^ (r + 2) := by
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      have h2r : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
      omega
    have hlt_log := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2_lt
    omega
  have hsqrt_lt : tq_sqrt L < 2 ^ (r / 2 + 1) := by
    dsimp [tq_sqrt]
    rw [Nat.sqrt_lt']
    have he : r + 1 ≤ 2 * (r / 2 + 1) := by omega
    calc L < 2 ^ (r + 1) := hL_lt
      _ ≤ 2 ^ (2 * (r / 2 + 1)) := Nat.pow_le_pow_right (by decide) he
      _ = (2 ^ (r / 2 + 1)) ^ 2 := by rw [Nat.pow_mul']
  have hnat8 : (tt_log L * tq_sqrt L) ^ 8 ≤ L ^ 7 := by
    have hmul_le : tt_log L * tq_sqrt L ≤ (r + 3) * 2 ^ (r / 2 + 1) :=
      Nat.mul_le_mul hlog2_le (Nat.le_of_lt hsqrt_lt)
    have hr8 := log_poly_eighth_le_nat r hr_ge
    calc (tt_log L * tq_sqrt L) ^ 8
        ≤ ((r + 3) * 2 ^ (r / 2 + 1)) ^ 8 := Nat.pow_le_pow_left hmul_le 8
      _ = (r + 3) ^ 8 * (2 ^ (r / 2 + 1)) ^ 8 := by rw [mul_pow]
      _ = (r + 3) ^ 8 * 2 ^ (8 * (r / 2 + 1)) := by rw [← pow_mul, mul_comm (r / 2 + 1) 8]
      _ ≤ (r + 3) ^ 8 * 2 ^ (4 * r + 8) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = ((r + 3) ^ 8 * 2 ^ 8) * 2 ^ (4 * r) := by rw [pow_add]; ring
      _ ≤ 2 ^ (3 * r) * 2 ^ (4 * r) := Nat.mul_le_mul_right _ hr8
      _ = (2 ^ r) ^ 7 := by rw [← pow_add, ← pow_mul]; congr 1; omega
      _ ≤ L ^ 7 := Nat.pow_le_pow_left hr_pow_le 7
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hpow8_r : (((tt_log L : ℝ) * (tq_sqrt L : ℝ)) ^ 8 : ℝ) ≤ (L : ℝ) ^ 7 := by
    exact_mod_cast hnat8
  have hprod_le : (tt_log L : ℝ) * (tq_sqrt L : ℝ) ≤ (L : ℝ) ^ (7 / 8 : ℝ) := by
    have h1 : (((tt_log L : ℝ) * (tq_sqrt L : ℝ)) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) ≤
        ((L : ℝ) ^ (7 : ℕ)) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hpow8_r (by norm_num)
    rw [← Real.rpow_natCast ((tt_log L : ℝ) * _), ← Real.rpow_natCast (L : ℝ),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hL_pos.le] at h1
    norm_num at h1
    exact h1
  have hdiv_le : ((tt_log L : ℝ) * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ (L : ℝ) ^ (-c_stab) := by
    calc ((tt_log L : ℝ) * (tq_sqrt L : ℝ)) / (L : ℝ)
        ≤ (L : ℝ) ^ (7 / 8 : ℝ) / (L : ℝ) := div_le_div_of_nonneg_right hprod_le hL_pos.le
      _ = (L : ℝ) ^ (7 / 8 : ℝ) * (L : ℝ) ^ (-1 : ℝ) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
      _ = (L : ℝ) ^ (-c_stab) := by
          rw [← Real.rpow_add hL_pos]; norm_num [c_stab]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ 2 * (L : ℝ) := by
    have hx_lt : x < (2 : ℝ) ^ (L + 1) := by
      have hB1 : x < (B : ℝ) + 1 := Nat.lt_floor_add_one x
      have hB_pow : B + 1 ≤ 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
      have hB_pow' : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hB_pow
      linarith
    have hx_pos : 0 < x := by linarith
    have hl1 : Real.log x ≤ Real.log ((2 : ℝ) ^ (L + 1)) := Real.log_le_log hx_pos hx_lt.le
    rw [Real.log_pow] at hl1
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hL1 : ((L + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
      have : 1 ≤ L := by omega
      exact_mod_cast (by omega : L + 1 ≤ 2 * L)
    calc Real.log x ≤ ((L + 1 : ℕ) : ℝ) * Real.log 2 := hl1
      _ ≤ (2 * (L : ℝ)) * 1 := mul_le_mul hL1 hl2 (Real.log_pos (by norm_num)).le (by positivity)
      _ = 2 * (L : ℝ) := mul_one _
  have hrpow_log : (L : ℝ) ^ (-c_stab) ≤ 2 * (Real.log x) ^ (-c_stab) := by
    have hmono : (2 * (L : ℝ)) ^ (-c_stab) ≤ (Real.log x) ^ (-c_stab) :=
      Real.rpow_le_rpow_of_nonpos hlogx_pos hlogx_le (by norm_num [c_stab])
    have hsplit : (2 * (L : ℝ)) ^ (-c_stab) = (2 : ℝ) ^ (-c_stab) * (L : ℝ) ^ (-c_stab) :=
      Real.mul_rpow (by norm_num) hL_pos.le
    rw [hsplit] at hmono
    have h2neg : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-c_stab) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-c_stab) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [c_stab])
    have hmul : (1 / 2 : ℝ) * (L : ℝ) ^ (-c_stab) ≤ (Real.log x) ^ (-c_stab) :=
      le_trans (mul_le_mul_of_nonneg_right h2neg (Real.rpow_nonneg hL_pos.le _)) hmono
    linarith
  exact le_trans hdiv_le hrpow_log

private theorem inv_L_le_log_pow_neg {x : ℝ} (hx : X₀_stab ≤ x) :
    let L : ℕ := Nat.log 2 ⌊x⌋₊
    (L : ℝ)⁻¹ ≤ 2 * (Real.log x) ^ (-c_stab) := by
  intro L
  have h1 := tt_log_mul_tq_sqrt_div_le hx
  dsimp at h1
  have hL_ge : 2 ^ 32 ≤ L := by
    have hf := two_pow_32_shell_facts hx (le_rfl : x ^ α_stab ≤ x ^ α_stab)
      (by
        have h1x : 1 ≤ x := by
          have : (4 : ℝ) ≤ X₀_stab := by
            dsimp [X₀_stab]
            calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
              _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          linarith
        exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num [α_stab]))
    exact hf.1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hnum : (1 : ℝ) ≤ (tt_log L : ℝ) * (tq_sqrt L : ℝ) := by
    have htt : 1 ≤ tt_log L := by dsimp [tt_log]; omega
    have hsq : 1 ≤ tq_sqrt L := by
      dsimp [tq_sqrt]
      have : 1 ≤ L := by omega
      exact Nat.sqrt_pos.mpr this
    exact_mod_cast Nat.mul_le_mul htt hsq
  have hinv : (L : ℝ)⁻¹ ≤ ((tt_log L : ℝ) * (tq_sqrt L : ℝ)) / (L : ℝ) := by
    rw [← one_div]; exact div_le_div_of_nonneg_right hnum hL_pos.le
  exact le_trans hinv h1

private theorem exp_dev_tDelta_S_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    2 * Real.exp (-(min ((tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ))) ((tDelta_S L : ℝ) / 8))) ≤
      2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
  have h34 := tt_log_ge_34 hL
  have hsq := half_L_le_sq_tq_sqrt hL
  have hM_pos : 0 < tM_max L := by dsimp [tM_max]; omega
  have hM_r_pos : (0 : ℝ) < (tM_max L : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_le : 33 * tM_max L ≤ 10 * L := by
    dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  have hbranch1 : (96 * (tt_log L : ℝ)) ≤ (tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (96 * (tt_log L : ℝ)) * (32 * (tM_max L : ℝ)) =
        3072 * (tt_log L : ℝ) * (tM_max L : ℝ) := by ring
    have hM_r : 33 * (tM_max L : ℝ) ≤ 10 * (L : ℝ) := by exact_mod_cast hM_le
    have hsq_r : (L : ℝ) ≤ 2 * (tq_sqrt L : ℝ) ^ 2 := by exact_mod_cast hsq
    have h34_r : (34 : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast h34
    have hds_eq : (tDelta_S L : ℝ) ^ 2 = 64 * (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ^ 2 := by
      dsimp [tDelta_S]; push_cast; ring
    rw [hds_eq, h1]
    nlinarith [sq_nonneg (tq_sqrt L : ℝ), sq_nonneg (tt_log L : ℝ)]
  have hbranch2 : (96 * (tt_log L : ℝ)) ≤ (tDelta_S L : ℝ) / 8 := by
    dsimp [tDelta_S]
    have hsq_ge : 2 ^ 16 ≤ tq_sqrt L := by
      dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
    have hsq_r : (65536 : ℝ) ≤ (tq_sqrt L : ℝ) := by exact_mod_cast hsq_ge
    push_cast
    nlinarith [show (0 : ℝ) ≤ (tt_log L : ℝ) by positivity]
  have hmin : (96 * tt_log L : ℕ) ≤
      min ((tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ))) ((tDelta_S L : ℝ) / 8) := by
    push_cast; exact le_min hbranch1 hbranch2
  have hexp : Real.exp (-(min ((tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ))) ((tDelta_S L : ℝ) / 8))) ≤
      Real.exp (-((96 * tt_log L : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg hmin)
  exact mul_le_mul_of_nonneg_left (le_trans hexp (exp_neg_nat_le_half_pow (96 * tt_log L))) (by norm_num)

private theorem exp_dev_tDelta_1_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    2 * Real.exp (-(min ((tDelta_1 L : ℝ) ^ 2 / (32 * (tk_coarse L : ℝ))) ((tDelta_1 L : ℝ) / 8))) ≤
      2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
  have h34 := tt_log_ge_34 hL
  have hsq := half_L_le_sq_tq_sqrt hL
  have hk_pos : 0 < tk_coarse L := by dsimp [tk_coarse]; omega
  have hk_r_pos : (0 : ℝ) < (tk_coarse L : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_le : 200 * tk_coarse L ≤ L := by dsimp [tk_coarse]; exact Nat.mul_div_le L 200
  have hbranch1 : (96 * (tt_log L : ℝ)) ≤ (tDelta_1 L : ℝ) ^ 2 / (32 * (tk_coarse L : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hk_r : 200 * (tk_coarse L : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk_le
    have hsq_r : (L : ℝ) ≤ 2 * (tq_sqrt L : ℝ) ^ 2 := by exact_mod_cast hsq
    have h34_r : (34 : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast h34
    have hd1_eq : (tDelta_1 L : ℝ) ^ 2 = (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ^ 2 := by
      dsimp [tDelta_1]; push_cast; ring
    rw [hd1_eq]
    nlinarith [sq_nonneg (tq_sqrt L : ℝ), sq_nonneg (tt_log L : ℝ)]
  have hbranch2 : (96 * (tt_log L : ℝ)) ≤ (tDelta_1 L : ℝ) / 8 := by
    dsimp [tDelta_1]
    have hsq_ge : 2 ^ 16 ≤ tq_sqrt L := by
      dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
    have hsq_r : (65536 : ℝ) ≤ (tq_sqrt L : ℝ) := by exact_mod_cast hsq_ge
    push_cast
    nlinarith [show (0 : ℝ) ≤ (tt_log L : ℝ) by positivity]
  have hmin : (96 * tt_log L : ℕ) ≤
      min ((tDelta_1 L : ℝ) ^ 2 / (32 * (tk_coarse L : ℝ))) ((tDelta_1 L : ℝ) / 8) := by
    push_cast; exact le_min hbranch1 hbranch2
  have hexp : Real.exp (-(min ((tDelta_1 L : ℝ) ^ 2 / (32 * (tk_coarse L : ℝ))) ((tDelta_1 L : ℝ) / 8))) ≤
      Real.exp (-((96 * tt_log L : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg hmin)
  exact mul_le_mul_of_nonneg_left (le_trans hexp (exp_neg_nat_le_half_pow (96 * tt_log L))) (by norm_num)

private theorem oddShellWeight_shell_ge {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let L : ℕ := Nat.log 2 ⌊x⌋₊
    (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab ∧
      Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / 2 ≤ 4 * oddShellWeight Y α_stab := by
  intro L
  set B : ℕ := ⌊x⌋₊
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  have hL_ge : 2 ^ 32 ≤ L := hf.1
  have hB_ge : 2 ^ 32 ≤ B := hf.2.1
  have hY_ge2 : 2 ≤ Y := hf.2.2.1
  have hgap : ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ := hf.2.2.2.1
  have hwb := (oddShellWeight_bounds hY_ge2 (by norm_num [α_stab]) hgap).1
  have hY_pos : 0 < Y := by linarith
  have hlogY_ge : (L : ℝ) / 2 ≤ Real.log Y := by
    have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
      dsimp [X₀_stab]
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hx_pos : 0 < x := by linarith
    have hx_ge_2L : (2 : ℝ) ^ L ≤ x := by
      have h2L : (2 : ℝ) ^ L ≤ (B : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      exact le_trans h2L (Nat.floor_le hx_pos.le)
    have hL_log : (L : ℝ) * Real.log 2 ≤ Real.log x := by
      calc (L : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ L) := (Real.log_pow 2 L).symm
        _ ≤ Real.log x := Real.log_le_log (by positivity) hx_ge_2L
    have hx_le_Y : x ≤ Y := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
        _ ≤ Y := hY_lo
    have hlog_xy : Real.log x ≤ Real.log Y := Real.log_le_log hx_pos hx_le_Y
    have hhalf := half_le_log_two
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  have h4Y : 4 / Y ≤ 1 / 100 := by
    have h400 : 400 ≤ Y := by
      have h200 : (400 : ℝ) ≤ (2 : ℝ) ^ (200 : ℝ) := by
        calc (400 : ℝ) ≤ (2 : ℝ) ^ (9 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (200 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h200x : (2 : ℝ) ^ (200 : ℝ) ≤ X₀_stab := by
        dsimp [X₀_stab]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hxy : x ≤ Y := by
        calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
          _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith [h200, h200x]) (by norm_num [α_stab])
          _ ≤ Y := hY_lo
      linarith
    rw [div_le_iff₀ hY_pos]; linarith
  have hw_ge : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab := by
    have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    have h50 : ((α_stab - 1) * Real.log Y) / 2 - 4 / Y ≥ (L : ℝ) / 200 - 1 / 100 := by
      norm_num [α_stab]; linarith
    linarith
  have hlog_ratio_le : Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / 2 ≤ 4 * oddShellWeight Y α_stab := by
    have ha_pos : (0 : ℝ) < (⌈Y⌉₊ : ℝ) := by positivity
    have hb_pos : (0 : ℝ) < (⌈Y ^ α_stab⌉₊ : ℝ) := by positivity
    have hYa_pos : 0 < Y ^ α_stab := Real.rpow_pos_of_pos hY_pos _
    have hfrac : (⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ) ≤ 2 * (Y ^ α_stab / Y) := by
      calc (⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)
          ≤ (2 * Y ^ α_stab) / (⌈Y⌉₊ : ℝ) := div_le_div_of_nonneg_right hf.2.2.2.2.2.1 ha_pos.le
        _ ≤ (2 * Y ^ α_stab) / Y := div_le_div_of_nonneg_left (by positivity) hY_pos (Nat.le_ceil Y)
        _ = 2 * (Y ^ α_stab / Y) := by ring
    have hlog1 : Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) ≤
        Real.log 2 + (α_stab - 1) * Real.log Y := by
      calc Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ))
          ≤ Real.log (2 * (Y ^ α_stab / Y)) := Real.log_le_log (div_pos hb_pos ha_pos) hfrac
        _ = Real.log 2 + Real.log (Y ^ α_stab / Y) :=
            Real.log_mul (by norm_num) (div_pos hYa_pos hY_pos).ne'
        _ = Real.log 2 + (α_stab - 1) * Real.log Y := by
            rw [Real.log_div hYa_pos.ne' hY_pos.ne', Real.log_rpow hY_pos]; ring
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hwb_lo : ((α_stab - 1) * Real.log Y) / 2 ≤ oddShellWeight Y α_stab + 1 / 100 := by linarith
    have h1 : Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / 2 ≤ oddShellWeight Y α_stab + 1 / 2 + 1 / 100 := by
      linarith
    have hw_1 : 1 ≤ oddShellWeight Y α_stab := by
      have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
      linarith
    linarith
  exact ⟨hw_ge, hlog_ratio_le⟩

private theorem geom_34_pow_96_le_half_pow_32 (t : ℕ) :
    (3 / 4 : ℝ) ^ (96 * t) ≤ (1 / 2 : ℝ) ^ (32 * t) := by
  have h1 : (3 / 4 : ℝ) ^ 3 ≤ (1 / 2 : ℝ) ^ 1 := by norm_num
  calc (3 / 4 : ℝ) ^ (96 * t) = ((3 / 4 : ℝ) ^ 3) ^ (32 * t) := by
        rw [← pow_mul]; congr 1; omega
    _ ≤ ((1 / 2 : ℝ) ^ 1) ^ (32 * t) := pow_le_pow_left₀ (by positivity) h1 _
    _ = (1 / 2 : ℝ) ^ (32 * t) := by simp

private theorem tail_3M_plus_1_div_a_le {x Y : ℝ} (hx : X₀_stab ≤ x) (hY_lo : x ^ α_stab ≤ Y) :
    let B : ℕ := ⌊x⌋₊
    let L : ℕ := Nat.log 2 B
    (2 : ℝ) ^ (3 * tM_max L + 1) / (⌈Y⌉₊ : ℝ) ≤ (1 / 2 : ℝ) ^ tt_log L := by
  intro B L
  have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hx_ge : (2 : ℝ) ^ ((2 : ℝ) ^ 33) ≤ x := hx
  have hB2_r : ((2 ^ 32 : ℕ) : ℝ) ≤ x := by
    have h1 : ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ (32 : ℝ) := by norm_num
    have h2 : (2 : ℝ) ^ (32 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith [hx_ge, h1, h2]
  have hB_ge : 2 ^ 32 ≤ B := Nat.le_floor hB2_r
  have hx_lt_pow : x < (2 : ℝ) ^ (L + 1) := by
    have hB1 : x < (B : ℝ) + 1 := Nat.lt_floor_add_one x
    have hB_pow : B + 1 ≤ 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
    have hB_pow' : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hB_pow
    linarith
  have hL_ge : 2 ^ 32 ≤ L := by
    have hrpow_lt : (2 : ℝ) ^ ((2 : ℝ) ^ 33) < (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact lt_of_le_of_lt hx_ge hx_lt_pow
    have hexp_lt : (2 : ℝ) ^ 33 < ((L + 1 : ℕ) : ℝ) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hrpow_lt
    have hexp_nat : 2 ^ 33 < L + 1 := by
      have hcast : ((2 ^ 33 : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; exact hexp_lt
      exact_mod_cast hcast
    omega
  have hx_le_Y : x ≤ Y := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
      _ ≤ Y := hY_lo
  have hB_le : (B : ℝ) ≤ (⌈Y⌉₊ : ℝ) :=
    le_trans (Nat.floor_le hx_pos.le) (le_trans hx_le_Y (Nat.le_ceil Y))
  have h2L_le_B : (2 : ℝ) ^ L ≤ (B : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog2_le : tt_log L ≤ L / 30 := by
    set r : ℕ := Nat.log 2 L
    have hr_ge : 32 ≤ r := by
      have hlog := Nat.log_mono_right (b := 2) hL_ge
      have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
      omega
    have hr_pow : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
    have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
    have hlog2_r : tt_log L ≤ r + 3 := by
      dsimp [tt_log]
      have hL2_lt : L + 2 < 2 ^ (r + 2) := by
        have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
        have h2r : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
        omega
      have hlt_log := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2_lt
      omega
    have h30 : 30 * (r + 3) ≤ 2 ^ r := by
      have hstep := rpow_poly_decay_two_step r hr_ge
      have h2_le : 2 ^ (r - (r / 2 + 1)) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h30t : 30 * tt_log L ≤ L := le_trans (Nat.mul_le_mul_left 30 hlog2_r) (le_trans h30 hr_pow)
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 30)).mpr (by omega)
  have hexp : 3 * tM_max L + 1 + tt_log L ≤ L := by
    dsimp [tM_max]; omega
  have h2pow : (2 : ℝ) ^ (3 * tM_max L + 1) * (2 : ℝ) ^ tt_log L ≤ (⌈Y⌉₊ : ℝ) := by
    calc (2 : ℝ) ^ (3 * tM_max L + 1) * (2 : ℝ) ^ tt_log L
        = (2 : ℝ) ^ (3 * tM_max L + 1 + tt_log L) := (pow_add 2 _ _).symm
      _ ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hexp
      _ ≤ (B : ℝ) := h2L_le_B
      _ ≤ (⌈Y⌉₊ : ℝ) := hB_le
  have hceil_pos : (0 : ℝ) < (⌈Y⌉₊ : ℝ) := by
    have : (2 : ℝ) ≤ (⌈Y⌉₊ : ℝ) := le_trans (by linarith) (Nat.le_ceil Y)
    linarith
  rw [one_div, inv_pow, ← one_div, div_le_div_iff₀ hceil_pos (by positivity), one_mul]
  exact h2pow

private theorem M_mul_2732_le {L : ℕ} (hL_ge : 2 ^ 32 ≤ L) :
    (tM_max L : ℝ) * (27 / 32 : ℝ) ^ tM_max L ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) := by
  let M : ℕ := tM_max L
  have h2732_le : (27 / 32 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 5 : ℝ) := by
    have hpow5 : ((27 / 32 : ℝ) ^ (5 : ℕ)) ≤ ((1 / 2 : ℝ) ^ (1 : ℕ)) := by norm_num
    have h1 : (((27 / 32 : ℝ) ^ (5 : ℝ))) ^ (1 / 5 : ℝ) ≤ (((1 / 2 : ℝ) ^ (1 : ℝ))) ^ (1 / 5 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      simpa [Real.rpow_natCast] using hpow5
    rw [← Real.rpow_mul (by norm_num), show (5 : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one,
      Real.rpow_one] at h1
    exact h1
  have hM_ge_pow : 15 * tt_log L ≤ M := by
    set r : ℕ := Nat.log 2 L
    have hr_ge : 32 ≤ r := by
      have hlog := Nat.log_mono_right (b := 2) hL_ge
      have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
      omega
    have hr_pow : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
    have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
    have hlog2_r : tt_log L ≤ r + 3 := by
      dsimp [tt_log]
      have hL2_lt : L + 2 < 2 ^ (r + 2) := by
        have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
        have h2r : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
        omega
      have hlt_log := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2_lt
      omega
    have h800 : 800 * (r + 3) ≤ 2 ^ r := by
      have hstep := rpow_poly_decay_two_step r hr_ge
      have h2_le : 2 ^ (r - (r / 2 + 1)) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h33M : L ≤ 33 * (L / 33) + 32 := by have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
    dsimp [M, tM_max]; omega
  have hhalf_M : (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ (L : ℝ) * (1 / 2 : ℝ) ^ (3 * tt_log L) := by
    have hM_le_L : (M : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by dsimp [M, tM_max]; omega : M ≤ L)
    have hpow_2732 : (27 / 32 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (3 * tt_log L) := by
      calc (27 / 32 : ℝ) ^ M
          = (27 / 32 : ℝ) ^ (M : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ ((1 / 2 : ℝ) ^ (1 / 5 : ℝ)) ^ (M : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2732_le (Nat.cast_nonneg M)
        _ = (1 / 2 : ℝ) ^ ((M : ℝ) / 5) := by
            rw [← Real.rpow_mul (by norm_num)]; ring_nf
        _ ≤ (1 / 2 : ℝ) ^ ((3 * tt_log L : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by
              have h' : ((15 * tt_log L : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_pow
              push_cast at h' ⊢; linarith)
        _ = (1 / 2 : ℝ) ^ (3 * tt_log L) := Real.rpow_natCast _ _
    exact mul_le_mul hM_le_L hpow_2732 (by positivity) (Nat.cast_nonneg L)
  have hhalf1 : (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 := by
    have hhp := half_pow_tt_log_le L
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    calc (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L
        ≤ (L : ℝ) * (1 / (2 * ((L : ℝ) + 2))) := mul_le_mul_of_nonneg_left hhp hL_pos.le
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  calc (M : ℝ) * (27 / 32 : ℝ) ^ M
      ≤ (L : ℝ) * ((1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (2 * tt_log L)) := by
        have : (1 / 2 : ℝ) ^ (3 * tt_log L) = (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
          rw [← pow_add]; congr 1; omega
        rwa [← this]
    _ = ((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
    _ ≤ 1 * (1 / 2 : ℝ) ^ (2 * tt_log L) := mul_le_mul_of_nonneg_right hhalf1 (by positivity)
    _ = (1 / 2 : ℝ) ^ (2 * tt_log L) := one_mul _

private theorem passDist_none_le_of_shell {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    passDist ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) none ≤
      2000 * (Real.log x) ^ (-c_stab) := by
  let B : ℕ := ⌊x⌋₊
  let L : ℕ := Nat.log 2 B
  let M : ℕ := tM_max L
  let Δ : ℕ := tDelta_S L
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  have hL_ge : 2 ^ 32 ≤ L := hf.1
  have hB_ge : 2 ^ 32 ≤ B := hf.2.1
  have hY_ge2 : 2 ≤ Y := hf.2.2.1
  have hgap : ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ := hf.2.2.2.1
  have ha_ge1 : 1 ≤ ⌈Y⌉₊ := by
    have : (2 : ℝ) ≤ (⌈Y⌉₊ : ℝ) := le_trans hY_ge2 (Nat.le_ceil Y)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (⌈Y⌉₊ : ℝ))
  have hab : ⌈Y⌉₊ ≤ ⌈Y ^ α_stab⌉₊ := by omega
  have hnone_sub :
      (oddShell Y α_stab).filter (fun n => passOpt B n = none) ⊆
        (Finset.Ico ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊).filter
          (fun n => n % 2 = 1 ∧ sumSyracuseVal M n + Δ + 1 ≤ 2 * M) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_shell, hnone⟩
    have hn_parts := Finset.mem_filter.mp hn_shell
    refine Finset.mem_filter.mpr ⟨hn_parts.1, hn_parts.2, ?_⟩
    have hnot : ¬ ∃ t, iterSyracuse t n ≤ B := (passOpt_eq_none_iff B n).mp hnone
    have hgt : B < iterSyracuse M n := by
      by_contra hle
      exact hnot ⟨M, by omega⟩
    by_contra hge
    have hge' : 2 * M - Δ ≤ sumSyracuseVal M n := by omega
    have hle : iterSyracuse M n ≤ B := iterSyracuse_le_B_of_sum_ge hx hY_lo hY_hi hn_shell hge'
    omega
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY_ge2 (by omega)
  have hbad := oddShell_bad_tuple_weight_le (a := ⌈Y⌉₊) (b := ⌈Y ^ α_stab⌉₊)
    (m := M) (M_max := M) ha_ge1 hab le_rfl (fun l => l.sum + Δ + 1 ≤ 2 * M)
  have hexp_bad :
      geomRealTupleExpect M (fun l => if l.sum + Δ + 1 ≤ 2 * M then (1 : ℝ) else 0) ≤
        2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
    have hle_dev :
        geomRealTupleExpect M (fun l => if l.sum + Δ + 1 ≤ 2 * M then (1 : ℝ) else 0) ≤
          geomRealTupleExpect M (fun l => if 2 * M + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * M then (1 : ℝ) else 0) := by
      refine geomRealTupleExpect_mono_of_bd M 1 (by norm_num) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun _ _ _ => by split_ifs <;> norm_num)
        fun l _ _ => by
          by_cases h1 : l.sum + Δ + 1 ≤ 2 * M
          · have h2 : 2 * M + Δ ≤ l.sum ∨ l.sum + Δ ≤ 2 * M := Or.inr (by omega)
            simp [h1, h2]
          · simp [h1]; split_ifs <;> norm_num
    have hM_pos : 1 ≤ M := by dsimp [M, tM_max]; omega
    exact le_trans hle_dev (le_trans (geomRealTupleExpect_dev_two_mul_le M Δ hM_pos)
      (exp_dev_tDelta_S_le hL_ge))
  have hM_2732 : (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) :=
    M_mul_2732_le hL_ge
  have hshell_w := oddShellWeight_shell_ge hx hY_lo hY_hi
  have hw4 : Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / 2 ≤ 4 * oddShellWeight Y α_stab :=
    hshell_w.2
  have hw_ge1 : 1 ≤ oddShellWeight Y α_stab := by
    have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    have hw1 : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab := hshell_w.1
    linarith
  have hsum_num :
      ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = none), (n : ℝ)⁻¹ ≤
        4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1) := by
    have h1 :
        ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = none), (n : ℝ)⁻¹ ≤
          ∑ n ∈ (Finset.Ico ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊).filter
            (fun n => n % 2 = 1 ∧ sumSyracuseVal M n + Δ + 1 ≤ 2 * M), (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hnone_sub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    have h2 : ∑ n ∈ (Finset.Ico ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊).filter
        (fun n => n % 2 = 1 ∧ sumSyracuseVal M n + Δ + 1 ≤ 2 * M), (n : ℝ)⁻¹ ≤
        ∑ n ∈ (Finset.Ico ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊).filter
          (fun n => n % 2 = 1 ∧ (syracuseValTuple M n).sum + Δ + 1 ≤ 2 * M), (n : ℝ)⁻¹ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨h1, h2, h3⟩
      refine Finset.mem_filter.mpr ⟨h1, h2, ?_⟩
      rwa [syracuseValTuple_sum]
    have hhalf_ge : (1 / 2 : ℝ) ^ (96 * tt_log L) ≤ (1 / 2 : ℝ) ^ tt_log L :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hhalf_2 : (1 / 2 : ℝ) ^ (2 * tt_log L) ≤ (1 / 2 : ℝ) ^ tt_log L :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have htail := tail_3M_plus_1_div_a_le hx hY_lo
    dsimp only at htail
    have hcoeff1 : (M : ℝ) * (27 / 32 : ℝ) ^ M +
        geomRealTupleExpect M (fun l => if l.sum + Δ + 1 ≤ 2 * M then (1 : ℝ) else 0) ≤
        3 * (1 / 2 : ℝ) ^ tt_log L := by linarith [hM_2732, hexp_bad, hhalf_ge, hhalf_2]
    have hcoeff2 : (1 + (M : ℝ) * (27 / 32 : ℝ) ^ M) * ((2 : ℝ) ^ (3 * M + 1) / (⌈Y⌉₊ : ℝ)) ≤
        2 * (1 / 2 : ℝ) ^ tt_log L := by
      have hM_le_1 : (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ 1 :=
        le_trans hM_2732 (pow_le_one₀ (by norm_num) (by norm_num))
      exact mul_le_mul (by linarith) htail (by positivity) (by norm_num)
    have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) := by
      have ha_pos : (0 : ℝ) < (⌈Y⌉₊ : ℝ) := by positivity
      have h1ab : 1 ≤ (⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ) :=
        (one_le_div ha_pos).mpr (by exact_mod_cast hab)
      exact mul_nonneg (by norm_num) (Real.log_nonneg h1ab)
    have hprod1 :
        ((M : ℝ) * (27 / 32 : ℝ) ^ M +
          geomRealTupleExpect M (fun l => if l.sum + Δ + 1 ≤ 2 * M then (1 : ℝ) else 0)) *
            ((1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ))) ≤
          3 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) :=
      mul_le_mul hcoeff1 (by linarith) hlog_nn (by positivity)
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ tt_log L := by positivity
    have h34 : 3 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) +
        2 * (1 / 2 : ℝ) ^ tt_log L ≤
        4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1) := by
      have hA : 3 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) ≤
          4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) hw_pos.le)
      have hB : 2 * (1 / 2 : ℝ) ^ tt_log L ≤ 4 * (1 / 2 : ℝ) ^ tt_log L := by linarith
      calc 3 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) + 2 * (1 / 2 : ℝ) ^ tt_log L
          ≤ 4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) + 4 * (1 / 2 : ℝ) ^ tt_log L :=
            add_le_add hA hB
        _ = 4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1) := by ring
    exact le_trans (le_trans h1 h2) (le_trans hbad (le_trans (add_le_add hprod1 hcoeff2) h34))
  have hpass_eq :
      passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) none =
        (∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = none), (n : ℝ)⁻¹) /
          oddShellWeight Y α_stab := by
    unfold passDist oddShellPMF
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [hn, ↓reduceIte]
    split_ifs <;> ring
  rw [hpass_eq]
  have hdiv1 :
      (4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)) / oddShellWeight Y α_stab ≤
        4 * (1 / 2 : ℝ) ^ tt_log L * 5 := by
    rw [div_le_iff₀ hw_pos]
    calc 4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)
        ≤ 4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + oddShellWeight Y α_stab) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hw_ge1 (4 * oddShellWeight Y α_stab)) (by positivity)
      _ = 4 * (1 / 2 : ℝ) ^ tt_log L * 5 * oddShellWeight Y α_stab := by ring
  have hhp : (1 / 2 : ℝ) ^ tt_log L ≤ (L : ℝ)⁻¹ := by
    have h1 := half_pow_tt_log_le L
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have h2 : 1 / (2 * ((L : ℝ) + 2)) ≤ (L : ℝ)⁻¹ := by
      rw [← one_div]; exact one_div_le_one_div_of_le hL_pos (by linarith)
    exact le_trans h1 h2
  have hinvL := inv_L_le_log_pow_neg hx
  dsimp only at hinvL
  have hlogx_nonneg : 0 ≤ (Real.log x) ^ (-c_stab) := by
    have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
      dsimp [X₀_stab]
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  have hstep1 :
      (∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = none), (n : ℝ)⁻¹) / oddShellWeight Y α_stab ≤
        (4 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)) / oddShellWeight Y α_stab :=
    div_le_div_of_nonneg_right hsum_num hw_pos.le
  have hstep2 : 4 * (1 / 2 : ℝ) ^ tt_log L * 5 ≤ 40 * (Real.log x) ^ (-c_stab) := by
    calc 4 * (1 / 2 : ℝ) ^ tt_log L * 5
        = 20 * (1 / 2 : ℝ) ^ tt_log L := by ring
      _ ≤ 20 * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hhp (by norm_num)
      _ ≤ 20 * (2 * (Real.log x) ^ (-c_stab)) := mul_le_mul_of_nonneg_left hinvL (by norm_num)
      _ = 40 * (Real.log x) ^ (-c_stab) := by ring
  exact le_trans hstep1 (le_trans hdiv1 (le_trans hstep2
    (mul_le_mul_of_nonneg_right (by norm_num) hlogx_nonneg)))

/-! ### 4.3 Two-Stage Backward Syracuse Coupling, `K_coarse`, and `M3` / Boundary Bounds -/

private theorem neZero_three_pow (k : ℕ) : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩

private def MaxJumpGood (D : ℕ) (l : List ℕ) : Prop := ∀ a ∈ l, a ≤ D

private def FineTupleGood (L m' : ℕ) (l₂ : List ℕ) : Prop :=
  l₂.length = m' ∧ (∀ a ∈ l₂, 1 ≤ a) ∧ l₂.sum ≤ tK_sum L ∧
    PrefixGood (tD0 L) l₂ ∧ 2 * m' ≤ l₂.sum + tDelta_S L ∧ l₂.sum ≤ 2 * m' + tDelta_S L

private def CoarseTupleGood (L : ℕ) (l₁ : List ℕ) : Prop :=
  l₁.length = tk_coarse L ∧ (∀ a ∈ l₁, 1 ≤ a) ∧ l₁.sum ≤ tK_sum L ∧
    PrefixGood (tD0 L) l₁ ∧ 2 * tk_coarse L ≤ l₁.sum + tDelta_1 L ∧
    l₁.sum ≤ 2 * tk_coarse L + tDelta_1 L

private theorem sum_range_three_pow_lt (m : ℕ) :
    ∑ r ∈ Finset.range m, 3 ^ r < 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem syracIterScaledNat_lt_three_pow_mul_two_pow (l : List ℕ) :
    syracIterScaledNat l.sum l < 3 ^ l.length * 2 ^ l.sum := by
  rw [syracIterScaledNat_eq_sum]
  have hle : ∑ r ∈ Finset.range l.length, 3 ^ r * 2 ^ (l.sum - (l.take (r + 1)).sum) ≤
      ∑ r ∈ Finset.range l.length, 3 ^ r * 2 ^ l.sum := by
    refine Finset.sum_le_sum fun r _ => ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  rw [← Finset.sum_mul] at hle
  exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_right (sum_range_three_pow_lt l.length)
    (Nat.pow_pos (by decide)))

private theorem three_pow_le_two_pow_eight_fifth (k : ℕ) :
    3 ^ k ≤ 2 ^ (8 * (k / 5 + 1)) := by
  have hk : k ≤ 5 * (k / 5 + 1) := by have := Nat.lt_div_mul_add (by decide : 0 < 5) (a := k); omega
  have h243 : 3 ^ 5 ≤ 2 ^ 8 := by decide
  calc 3 ^ k ≤ 3 ^ (5 * (k / 5 + 1)) := Nat.pow_le_pow_right (by decide) hk
    _ = (3 ^ 5) ^ (k / 5 + 1) := by rw [pow_mul]
    _ ≤ (2 ^ 8) ^ (k / 5 + 1) := Nat.pow_le_pow_left h243 _
    _ = 2 ^ (8 * (k / 5 + 1)) := by rw [← pow_mul]

private theorem million_mul_tt_log_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    1000000 * tt_log L ≤ L := by
  set r : ℕ := Nat.log 2 L
  have hr_ge : 32 ≤ r := by
    have hlog := Nat.log_mono_right (b := 2) hL
    have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
    omega
  have hr_pow : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hlog2_r : tt_log L ≤ r + 3 := by
    dsimp [tt_log]
    have hL2_lt : L + 2 < 2 ^ (r + 2) := by
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      have h2r : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
      omega
    have hlt_log := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2_lt
    omega
  have hstep := rpow_poly_decay_two_step r hr_ge
  have h216 : 2 ^ 16 ≤ 2 ^ (r / 2 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  calc 1000000 * tt_log L ≤ 1000000 * (r + 3) := Nat.mul_le_mul_left _ hlog2_r
    _ ≤ (800 * (r + 3)) * 2 ^ 16 := by omega
    _ ≤ 2 ^ (r - (r / 2 + 1)) * 2 ^ (r / 2 + 1) := Nat.mul_le_mul hstep h216
    _ = 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    _ ≤ L := hr_pow

private theorem coarseTupleGood_scale_gap {L : ℕ} (hL : 2 ^ 32 ≤ L) {l₁ : List ℕ}
    (hc : CoarseTupleGood L l₁) :
    3 ^ tk_coarse L * 2 ^ (tD_jump L + 2 * tD0 L + 18) ≤ 2 ^ l₁.sum := by
  have h1m := million_mul_tt_log_le hL
  have hΔ1 := tDelta_1_le_div_800 hL
  have h800Δ : 800 * tDelta_1 L ≤ L := le_trans (Nat.mul_le_mul_left 800 hΔ1) (Nat.mul_div_le L 800)
  have hk_lt : L ≤ 200 * tk_coarse L + 199 := by
    dsimp [tk_coarse]
    have hlt := Nat.lt_div_mul_add (by decide : 0 < 200) (a := L)
    omega
  have hk5 : 5 * (tk_coarse L / 5) ≤ tk_coarse L := Nat.mul_div_le _ 5
  have hsum_lo : 2 * tk_coarse L ≤ l₁.sum + tDelta_1 L := hc.2.2.2.2.1
  have hexp : 8 * (tk_coarse L / 5 + 1) + (tD_jump L + 2 * tD0 L + 18) ≤ l₁.sum := by
    dsimp [tD_jump, tD0] at *
    omega
  calc 3 ^ tk_coarse L * 2 ^ (tD_jump L + 2 * tD0 L + 18)
      ≤ 2 ^ (8 * (tk_coarse L / 5 + 1)) * 2 ^ (tD_jump L + 2 * tD0 L + 18) :=
        Nat.mul_le_mul_right _ (three_pow_le_two_pow_eight_fifth (tk_coarse L))
    _ = 2 ^ (8 * (tk_coarse L / 5 + 1) + (tD_jump L + 2 * tD0 L + 18)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ l₁.sum := Nat.pow_le_pow_right (by decide) hexp

private theorem three_pow_kc_add_Mmax_le_half_B {B : ℕ} (hL : 2 ^ 32 ≤ Nat.log 2 B) :
    3 ^ (tk_coarse (Nat.log 2 B) + tM_max (Nat.log 2 B)) ≤ B / 2 := by
  set L : ℕ := Nat.log 2 B
  have hB_pos : B ≠ 0 := by
    intro h0; have : Nat.log 2 B = 0 := by rw [h0]; rfl
    omega
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 hB_pos
  have h_km : tk_coarse L + tM_max L ≤ 31 * L / 100 := by
    dsimp [tk_coarse, tM_max]; omega
  have hexp : 8 * ((tk_coarse L + tM_max L) / 5 + 1) ≤ L - 1 := by omega
  have h2L1 : 2 ^ (L - 1) ≤ B / 2 := by
    have hL1 : 1 ≤ L := by omega
    have heq : 2 ^ L = 2 * 2 ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    omega
  calc 3 ^ (tk_coarse L + tM_max L)
      ≤ 2 ^ (8 * ((tk_coarse L + tM_max L) / 5 + 1)) := three_pow_le_two_pow_eight_fifth _
    _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) hexp
    _ ≤ B / 2 := h2L1

private def zMidOf (L z : ℕ) (l₁ : List ℕ) : ℕ :=
  (2 ^ l₁.sum * z - syracIterScaledNat l₁.sum l₁) / 3 ^ tk_coarse L

private def CoarseValid (B z : ℕ) (l₁ : List ℕ) : Prop :=
  let L := Nat.log 2 B
  letI := neZero_three_pow (tk_coarse L)
  1 ≤ z ∧ z ≤ B ∧ z % 2 = 1 ∧ 3 * B < 2 ^ tD_jump L * z ∧
    CoarseTupleGood L l₁ ∧
    (z : ZMod (3 ^ tk_coarse L)) = syracIterOffset (halfMod3Pow (tk_coarse L)) l₁ ∧
    ∀ j < tk_coarse L, B < iterSyracuse j (zMidOf L z l₁)

private theorem coarseValid_zMid_props {B z : ℕ} {l₁ : List ℕ}
    (hL : 2 ^ 32 ≤ Nat.log 2 B) (hcv : CoarseValid B z l₁) :
    let L := Nat.log 2 B
    let k_c := tk_coarse L
    let z_mid := zMidOf L z l₁
    1 ≤ z_mid ∧ z_mid % 2 = 1 ∧
      (syracuseValTuple k_c z_mid).reverse = l₁ ∧
      iterSyracuse k_c z_mid = z ∧
      3 ^ k_c * z_mid + syracIterScaledNat l₁.sum l₁ = 2 ^ l₁.sum * z ∧
      2 ^ (2 * tD0 L + 14) * B ≤ z_mid ∧
      2 ^ l₁.sum * z ≤ 2 * 3 ^ k_c * z_mid := by
  dsimp only
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set z_mid : ℕ := zMidOf L z l₁
  rcases hcv with ⟨hz_pos, hz_le, hz_odd, hjump, hcg, hmod, _⟩
  have hk_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hgap := coarseTupleGood_scale_gap hL hcg
  have hlt_sc := syracIterScaledNat_lt_three_pow_mul_two_pow l₁
  have hB_pos : B ≠ 0 := by
    intro h0; subst h0; exact absurd hL (by decide)
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 hB_pos
  have hk_le_L : 200 * k_c ≤ L := by
    dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
  have hk5 : 5 * (k_c / 5) ≤ k_c := Nat.mul_div_le k_c 5
  have h1m : 1000000 * tt_log L ≤ L := million_mul_tt_log_le hL
  have h3kc_le_z : 2 * 3 ^ k_c ≤ z := by
    have hexp_z : 1 + 8 * (k_c / 5 + 1) + tD_jump L ≤ L := by
      dsimp [tD_jump]; omega
    have hpow_z : 2 * 3 ^ k_c * 2 ^ tD_jump L ≤ z * 2 ^ tD_jump L := by
      change 3 * B < 2 ^ tD_jump L * z at hjump
      calc 2 * 3 ^ k_c * 2 ^ tD_jump L
          ≤ 2 * 2 ^ (8 * (k_c / 5 + 1)) * 2 ^ tD_jump L :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (three_pow_le_two_pow_eight_fifth k_c))
        _ = 2 ^ (1 + 8 * (k_c / 5 + 1) + tD_jump L) := by rw [pow_add, pow_add, pow_one]
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hexp_z
        _ ≤ B := h2L
        _ ≤ 3 * B := by omega
        _ ≤ z * 2 ^ tD_jump L := by rw [mul_comm z]; exact hjump.le
    exact Nat.le_of_mul_le_mul_right hpow_z (Nat.pow_pos (by decide))
  have hsc_lt_half : 2 * syracIterScaledNat l₁.sum l₁ ≤ 2 ^ l₁.sum * z := by
    have hlt1 : syracIterScaledNat l₁.sum l₁ < 3 ^ k_c * 2 ^ l₁.sum := by
      simpa [hcg.1] using hlt_sc
    calc 2 * syracIterScaledNat l₁.sum l₁
        ≤ 2 * (3 ^ k_c * 2 ^ l₁.sum) := Nat.mul_le_mul_left 2 hlt1.le
      _ = (2 * 3 ^ k_c) * 2 ^ l₁.sum := by ring
      _ ≤ z * 2 ^ l₁.sum := Nat.mul_le_mul_right _ h3kc_le_z
      _ = 2 ^ l₁.sum * z := by ring
  have hsc_lt : syracIterScaledNat l₁.sum l₁ < 2 ^ l₁.sum * z := by
    have hlt1 : syracIterScaledNat l₁.sum l₁ < 3 ^ k_c * 2 ^ l₁.sum := by
      simpa [hcg.1] using hlt_sc
    have h1z : 3 ^ k_c ≤ z := by omega
    rw [mul_comm (2 ^ l₁.sum) z]
    exact lt_of_lt_of_le hlt1 (Nat.mul_le_mul_right _ h1z)
  have hbij := backward_syracuse_bijection hk_pos hz_pos hz_odd l₁ hcg.1 hcg.2.1
  have hex : ∃ m : ℕ, 1 ≤ m ∧ m % 2 = 1 ∧ (syracuseValTuple k_c m).reverse = l₁ ∧
      iterSyracuse k_c m = z := hbij.1.mpr ⟨hmod, hsc_lt⟩
  rcases hex with ⟨m, hm_pos, hm_odd, hm_tup, hm_iter⟩
  have hm_eq : m = z_mid := hbij.2 m hm_pos hm_odd hm_tup hm_iter
  rw [hm_eq] at hm_pos hm_odd hm_tup hm_iter
  have hfwd := forward_syracuse_scaled_eq k_c z_mid
  have hsum_eq : sumSyracuseVal k_c z_mid = l₁.sum := by
    rw [← syracuseValTuple_sum, ← List.sum_reverse, hm_tup]
  rw [hm_iter, hm_tup, hsum_eq] at hfwd
  have h2zmid : 2 ^ l₁.sum * z ≤ 2 * 3 ^ k_c * z_mid := by
    have hsub_le : syracIterScaledNat l₁.sum l₁ ≤ 3 ^ k_c * z_mid := by
      have : 2 * syracIterScaledNat l₁.sum l₁ ≤ 3 ^ k_c * z_mid + syracIterScaledNat l₁.sum l₁ := by
        simpa [hfwd] using hsc_lt_half
      rw [two_mul] at this
      exact Nat.le_of_add_le_add_right this
    have h1 : 2 ^ l₁.sum * z ≤ 2 * (3 ^ k_c * z_mid) := by
      calc 2 ^ l₁.sum * z = 3 ^ k_c * z_mid + syracIterScaledNat l₁.sum l₁ := hfwd
        _ ≤ 3 ^ k_c * z_mid + 3 ^ k_c * z_mid := Nat.add_le_add_left hsub_le _
        _ = 2 * (3 ^ k_c * z_mid) := by ring
    simpa [mul_assoc] using h1
  have hzmid_big : 2 ^ (2 * tD0 L + 14) * B ≤ z_mid := by
    have hpos3 : 0 < 2 * 3 ^ k_c := by positivity
    have h16 : 2 * 2 ^ (2 * tD0 L + 14) ≤ 3 * 2 ^ (2 * tD0 L + 18) := by
      calc 2 * 2 ^ (2 * tD0 L + 14) ≤ 48 * 2 ^ (2 * tD0 L + 14) :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 3 * (2 ^ (2 * tD0 L + 14) * 2 ^ 4) := by ring
        _ = 3 * 2 ^ (2 * tD0 L + 18) := by rw [← pow_add]
    have hstep : 2 * 3 ^ k_c * (2 ^ (2 * tD0 L + 14) * B) ≤ 2 * 3 ^ k_c * z_mid := by
      calc 2 * 3 ^ k_c * (2 ^ (2 * tD0 L + 14) * B)
          = 3 ^ k_c * (2 * 2 ^ (2 * tD0 L + 14) * B) := by ring
        _ ≤ 3 ^ k_c * (3 * 2 ^ (2 * tD0 L + 18) * B) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h16)
        _ = 3 ^ k_c * (2 ^ (2 * tD0 L + 18) * (3 * B)) := by ring
        _ ≤ 3 ^ k_c * (2 ^ (2 * tD0 L + 18) * (2 ^ tD_jump L * z)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hjump.le)
        _ = (3 ^ k_c * 2 ^ (tD_jump L + 2 * tD0 L + 18)) * z := by
            rw [pow_add, pow_add]; ring
        _ ≤ 2 ^ l₁.sum * z := Nat.mul_le_mul_right z hgap
        _ ≤ 2 * 3 ^ k_c * z_mid := h2zmid
    exact Nat.le_of_mul_le_mul_left hstep hpos3
  exact ⟨hm_pos, hm_odd, hm_tup, hm_iter, hfwd.symm, hzmid_big, h2zmid⟩

private def GoodCoarseFinset (B z : ℕ) : Finset (List ℕ) :=
  open Classical in
  let L := Nat.log 2 B
  (boundedLists (tk_coarse L) (tK_sum L)).filter (fun l₁ => CoarseValid B z l₁)

private theorem mem_goodCoarseFinset_iff {B z : ℕ} {l₁ : List ℕ} :
    l₁ ∈ GoodCoarseFinset B z ↔
      l₁ ∈ boundedLists (tk_coarse (Nat.log 2 B)) (tK_sum (Nat.log 2 B)) ∧ CoarseValid B z l₁ := by
  classical
  unfold GoodCoarseFinset
  simp

private def K_coarse (B z : ℕ) : ℝ :=
  let L := Nat.log 2 B
  let k_c := tk_coarse L
  letI := neZero_three_pow k_c
  ∑ l₁ ∈ GoodCoarseFinset B z,
    syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)) * ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ))

private theorem K_coarse_nonneg (B z : ℕ) : 0 ≤ K_coarse B z := by
  unfold K_coarse
  refine Finset.sum_nonneg fun l₁ _ => mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity)

private theorem card_Ico_mod_eq_le (a b Q r : ℕ) (hQ : 1 ≤ Q) :
    (((Finset.Ico a b).filter (fun z => z % Q = r)).card : ℝ) ≤ (b : ℝ) / (Q : ℝ) + 1 := by
  let f : ℕ → ℕ := fun z => z / Q
  have hinj : Set.InjOn f (((Finset.Ico a b).filter (fun z => z % Q = r)) : Set ℕ) := by
    intro x hx y hy heq
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hx_div := Nat.div_add_mod x Q
    have hy_div := Nat.div_add_mod y Q
    dsimp [f] at heq
    rw [← hx_div, ← hy_div, heq, hx', hy']
  have himg : Set.MapsTo f (((Finset.Ico a b).filter (fun z => z % Q = r)) : Set ℕ)
      ((Finset.range (b / Q + 1)) : Set ℕ) := by
    intro z hz
    have hzb := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).1).2
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hzb.le)
  have hcard : ((Finset.Ico a b).filter (fun z => z % Q = r)).card ≤ b / Q + 1 := by
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn f himg hinj
  have hdiv_r : ((b / Q : ℕ) : ℝ) ≤ (b : ℝ) / (Q : ℝ) := by
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    rw [le_div_iff₀ hQpos]
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le b Q : b / Q * Q ≤ b)
  have hcard_r : (((Finset.Ico a b).filter (fun z => z % Q = r)).card : ℝ) ≤ ((b / Q : ℕ) : ℝ) + 1 := by
    exact_mod_cast hcard
  linarith

private theorem z_mod_three_pow_unique {k₁ k₂ S₁ sc : ℕ} {w : ZMod (3 ^ k₂)} :
    ∃ r₀ : ℕ, ∀ z : ℕ,
      (let z_mid := (2 ^ S₁ * z - sc) / 3 ^ k₁
       sc ≤ 2 ^ S₁ * z ∧ 3 ^ k₁ ∣ (2 ^ S₁ * z - sc) ∧
         (z_mid : ZMod (3 ^ k₂)) = w) →
      z % 3 ^ (k₁ + k₂) = r₀ := by
  have : NeZero (3 ^ (k₁ + k₂)) := neZero_three_pow (k₁ + k₂)
  have : NeZero (3 ^ k₂) := neZero_three_pow k₂
  let P (z : ℕ) : Prop :=
    let z_mid := (2 ^ S₁ * z - sc) / 3 ^ k₁
    sc ≤ 2 ^ S₁ * z ∧ 3 ^ k₁ ∣ (2 ^ S₁ * z - sc) ∧ (z_mid : ZMod (3 ^ k₂)) = w
  by_cases hex : ∃ z₀ : ℕ, P z₀
  · rcases hex with ⟨z₀, hz₀⟩
    refine ⟨z₀ % 3 ^ (k₁ + k₂), fun z hz => ?_⟩
    have hcop : Nat.Coprime (2 ^ S₁) (3 ^ (k₁ + k₂)) :=
      (by decide : Nat.Coprime 2 3).pow S₁ (k₁ + k₂)
    have hunit : IsUnit ((2 ^ S₁ : ℕ) : ZMod (3 ^ (k₁ + k₂))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop
    have heq_rhs : ∀ u : ℕ, P u →
        ((2 ^ S₁ : ℕ) : ZMod (3 ^ (k₁ + k₂))) * (u : ZMod (3 ^ (k₁ + k₂))) =
          ((3 ^ k₁ * w.val + sc : ℕ) : ZMod (3 ^ (k₁ + k₂))) := by
      intro u ⟨hle, hdvd, hw⟩
      set z_mid := (2 ^ S₁ * u - sc) / 3 ^ k₁
      have hdiv_eq : 3 ^ k₁ * z_mid + sc = 2 ^ S₁ * u := by
        calc 3 ^ k₁ * z_mid + sc
            = 3 ^ k₁ * ((2 ^ S₁ * u - sc) / 3 ^ k₁) + sc := rfl
          _ = (2 ^ S₁ * u - sc) + sc := by rw [Nat.mul_div_cancel' hdvd]
          _ = 2 ^ S₁ * u := Nat.sub_add_cancel hle
      have hzmod_eq : (z_mid : ZMod (3 ^ k₂)) = (w.val : ZMod (3 ^ k₂)) := by
        simpa using hw
      have hmod_val : z_mid % 3 ^ k₂ = w.val := by
        have := congrArg ZMod.val hzmod_eq
        simpa [ZMod.val_natCast, ZMod.val_lt] using this
      have hdiv_zmid : z_mid = w.val + 3 ^ k₂ * (z_mid / 3 ^ k₂) := by
        calc z_mid = 3 ^ k₂ * (z_mid / 3 ^ k₂) + z_mid % 3 ^ k₂ := (Nat.div_add_mod z_mid (3 ^ k₂)).symm
          _ = w.val + 3 ^ k₂ * (z_mid / 3 ^ k₂) := by rw [hmod_val, add_comm]
      have hnat_eq : 2 ^ S₁ * u = (3 ^ k₁ * w.val + sc) + 3 ^ (k₁ + k₂) * (z_mid / 3 ^ k₂) := by
        calc 2 ^ S₁ * u = 3 ^ k₁ * z_mid + sc := hdiv_eq.symm
          _ = 3 ^ k₁ * (w.val + 3 ^ k₂ * (z_mid / 3 ^ k₂)) + sc := by conv_lhs => rw [hdiv_zmid]
          _ = (3 ^ k₁ * w.val + sc) + (3 ^ k₁ * 3 ^ k₂) * (z_mid / 3 ^ k₂) := by ring
          _ = (3 ^ k₁ * w.val + sc) + 3 ^ (k₁ + k₂) * (z_mid / 3 ^ k₂) := by rw [← pow_add]
      have hcast := congrArg (Nat.cast : ℕ → ZMod (3 ^ (k₁ + k₂))) hnat_eq
      have hmod0 : ((3 ^ (k₁ + k₂) : ℕ) : ZMod (3 ^ (k₁ + k₂))) = 0 := ZMod.natCast_self _
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hmod0, zero_mul, add_zero] at hcast
      exact hcast
    have hmul_eq : ((2 ^ S₁ : ℕ) : ZMod (3 ^ (k₁ + k₂))) * (z : ZMod (3 ^ (k₁ + k₂))) =
        ((2 ^ S₁ : ℕ) : ZMod (3 ^ (k₁ + k₂))) * (z₀ : ZMod (3 ^ (k₁ + k₂))) := by
      rw [heq_rhs z hz, heq_rhs z₀ hz₀]
    have hz_eq : (z : ZMod (3 ^ (k₁ + k₂))) = (z₀ : ZMod (3 ^ (k₁ + k₂))) :=
      hunit.mul_left_cancel hmul_eq
    have hv := congrArg ZMod.val hz_eq
    simpa [ZMod.val_natCast] using hv
  · refine ⟨0, fun z hz => absurd ⟨z, hz⟩ hex⟩

private theorem sum_K_coarse_le {B : ℕ} (hL : 2 ^ 32 ≤ Nat.log 2 B) :
    ∑ z ∈ Finset.Icc 0 B, K_coarse B z ≤ 50 * (tt_log (Nat.log 2 B) : ℝ) := by
  classical
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  let K_s : ℕ := tK_sum L
  let Q : ℕ := 3 ^ (2 * k_c)
  let a₀ : ℕ := max 1 (3 * B / 2 ^ tD_jump L + 1)
  have : NeZero (3 ^ k_c) := neZero_three_pow k_c
  have : NeZero (3 ^ (k_c + k_c)) := neZero_three_pow (k_c + k_c)
  have hQ_eq : Q = 3 ^ (k_c + k_c) := by dsimp [Q]; ring_nf
  have ha₀_pos : 1 ≤ a₀ := le_max_left 1 _
  have hB_pos : B ≠ 0 := by intro h0; subst h0; exact absurd hL (by decide)
  have hB1 : 1 ≤ B := Nat.pos_of_ne_zero hB_pos
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 hB_pos
  have ha₀_le_B : a₀ ≤ B + 1 := by
    have h2D : 4 ≤ 2 ^ tD_jump L := by
      have : 2 ≤ tD_jump L := by dsimp [tD_jump, tt_log]; omega
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ tD_jump L := Nat.pow_le_pow_right (by decide) this
    have hdiv : 3 * B / 2 ^ tD_jump L < B := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
      nlinarith
    omega
  have hk_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hlog_ba : Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ)) ≤ (tD_jump L : ℝ) * Real.log 2 + 1 := by
    have ha₀_r_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀_pos
    have h3B_lt : (3 * B : ℝ) < (2 : ℝ) ^ tD_jump L * (a₀ : ℝ) := by
      have hdiv_lt : 3 * B < 2 ^ tD_jump L * (3 * B / 2 ^ tD_jump L + 1) := by
        have := Nat.lt_div_mul_add (by positivity : 0 < 2 ^ tD_jump L) (a := 3 * B)
        linarith [mul_comm (2 ^ tD_jump L) (3 * B / 2 ^ tD_jump L + 1)]
      have ha_ge : 3 * B / 2 ^ tD_jump L + 1 ≤ a₀ := le_max_right _ _
      have hnat : 3 * B < 2 ^ tD_jump L * a₀ := lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_left _ ha_ge)
      exact_mod_cast hnat
    have hB1_le : ((B + 1 : ℕ) : ℝ) / (a₀ : ℝ) ≤ 2 * (2 : ℝ) ^ tD_jump L := by
      rw [div_le_iff₀ ha₀_r_pos]
      have hB_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
      have ha₀_ge1 : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀_pos
      have h2D_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ tD_jump L := one_le_pow₀ (by norm_num)
      push_cast; nlinarith
    calc Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ))
        ≤ Real.log (2 * (2 : ℝ) ^ tD_jump L) :=
          Real.log_le_log (div_pos (by positivity) ha₀_r_pos) hB1_le
      _ = Real.log 2 + (tD_jump L : ℝ) * Real.log 2 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ 1 + (tD_jump L : ℝ) * Real.log 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      _ = (tD_jump L : ℝ) * Real.log 2 + 1 := by ring
  have hQ_div_a₀ : 4 * (Q : ℝ) / (a₀ : ℝ) ≤ 1 := by
    have h1m := million_mul_tt_log_le hL
    have hk_le_L : 200 * k_c ≤ L := by
      dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
    have hexpQ : 4 * k_c + tD_jump L + 4 ≤ L := by
      dsimp [tD_jump]; omega
    have hQ_nat : Q ≤ 2 ^ (4 * k_c) := by
      dsimp [Q]; calc 3 ^ (2 * k_c) ≤ 4 ^ (2 * k_c) := Nat.pow_le_pow_left (by decide) _
        _ = (2 ^ 2) ^ (2 * k_c) := by norm_num
        _ = 2 ^ (4 * k_c) := by rw [← pow_mul]; congr 1; ring
    have ha₀_ge : B ≤ 2 ^ tD_jump L * a₀ := by
      have hdiv_lt : 3 * B < 2 ^ tD_jump L * (3 * B / 2 ^ tD_jump L + 1) := by
        have := Nat.lt_div_mul_add (by positivity : 0 < 2 ^ tD_jump L) (a := 3 * B)
        linarith [mul_comm (2 ^ tD_jump L) (3 * B / 2 ^ tD_jump L + 1)]
      have hnat : 3 * B ≤ 2 ^ tD_jump L * a₀ := le_of_lt (lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_left _ (le_max_right _ _)))
      omega
    have hnat_bd : 4 * Q ≤ a₀ := by
      have h1 : 4 * Q * 2 ^ tD_jump L ≤ 2 ^ L := by
        calc 4 * Q * 2 ^ tD_jump L ≤ 2 ^ 2 * 2 ^ (4 * k_c) * 2 ^ tD_jump L := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hQ_nat)
          _ = 2 ^ (4 * k_c + tD_jump L + 2) := by rw [pow_add, pow_add]; ring
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ tD_jump L * (4 * Q) ≤ 2 ^ tD_jump L * a₀ := by
        rw [mul_comm (2 ^ tD_jump L) (4 * Q)]
        exact le_trans h1 (le_trans h2L ha₀_ge)
      exact Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (by decide))
    have ha₀_r_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀_pos
    rw [div_le_one ha₀_r_pos]
    exact_mod_cast hnat_bd
  let L_c : Finset (List ℕ) := (boundedLists k_c K_s).filter (fun l₁ => CoarseTupleGood L l₁)
  have hterm_le : ∀ z ∈ Finset.Icc 0 B, ∀ l₁ ∈ GoodCoarseFinset B z,
      syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)) * ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ)) ≤
        ∑ w : ZMod (3 ^ k_c),
          if (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
            syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹))
          else 0 := by
    intro z _ l₁ hl₁
    have hcv : CoarseValid B z l₁ := (mem_goodCoarseFinset_iff.mp hl₁).2
    have hp := coarseValid_zMid_props hL hcv
    dsimp only at hp
    have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hcv.1
    have hzmid_pos : (0 : ℝ) < (zMidOf L z l₁ : ℝ) := Nat.cast_pos.mpr hp.1
    have hfrac : (3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ) ≤
        (1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹) := by
      have h2zm : (2 : ℝ) ^ l₁.sum * (z : ℝ) ≤ 2 * (3 : ℝ) ^ k_c * (zMidOf L z l₁ : ℝ) := by
        exact_mod_cast hp.2.2.2.2.2.2
      have hQ_r : (Q : ℝ) = (3 : ℝ) ^ k_c * (3 : ℝ) ^ k_c := by
        dsimp [Q]; rw [show 2 * k_c = k_c + k_c by omega, pow_add]; push_cast; ring
      have hmul : (3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ) * ((2 : ℝ) ^ l₁.sum * (z : ℝ)) ≤
          (2 * (3 : ℝ) ^ k_c * (3 : ℝ) ^ k_c) := by
        calc (3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ) * ((2 : ℝ) ^ l₁.sum * (z : ℝ))
            ≤ (3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ) * (2 * (3 : ℝ) ^ k_c * (zMidOf L z l₁ : ℝ)) :=
              mul_le_mul_of_nonneg_left h2zm (by positivity)
          _ = 2 * (3 : ℝ) ^ k_c * (3 : ℝ) ^ k_c := by field_simp [hzmid_pos.ne']
      calc (3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ)
          = ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ) * ((2 : ℝ) ^ l₁.sum * (z : ℝ))) *
              ((1 / 2 : ℝ) ^ l₁.sum * (z : ℝ)⁻¹) := by
            rw [one_div, inv_pow]; field_simp [hz_pos.ne']
        _ ≤ (2 * (3 : ℝ) ^ k_c * (3 : ℝ) ^ k_c) * ((1 / 2 : ℝ) ^ l₁.sum * (z : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹) := by rw [hQ_r]; ring
    rw [Finset.sum_ite_eq Finset.univ ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c))]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left hfrac (syracIterDist_nonneg _ _ _)
  have hz_bound : ∀ l₁ ∈ L_c, ∀ w : ZMod (3 ^ k_c),
      (∑ z ∈ Finset.Icc 0 B,
        if CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
          (z : ℝ)⁻¹
        else 0) ≤ 22 * (tt_log L : ℝ) / (Q : ℝ) := by
    intro l₁ hl₁ w
    have hcg : CoarseTupleGood L l₁ := (Finset.mem_filter.mp hl₁).2
    obtain ⟨r₀, hr₀⟩ := z_mod_three_pow_unique (k₁ := k_c) (k₂ := k_c) (S₁ := l₁.sum)
      (sc := syracIterScaledNat l₁.sum l₁) (w := w)
    have hsub_z : (Finset.Icc 0 B).filter (fun z => CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w) ⊆
        (Finset.Ico a₀ (B + 1)).filter (fun z => z % Q = r₀ % Q) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hz_icc, hcv, hw⟩
      have hzp := coarseValid_zMid_props hL hcv
      have heq_sc : 3 ^ k_c * zMidOf L z l₁ + syracIterScaledNat l₁.sum l₁ = 2 ^ l₁.sum * z := hzp.2.2.2.2.1
      have hz_ico : z ∈ Finset.Ico a₀ (B + 1) := by
        rw [Finset.mem_Ico]
        have hzB := (Finset.mem_Icc.mp hz_icc).2
        have hjump_comm : 3 * B < z * 2 ^ tD_jump L := by
          rw [mul_comm z]; exact hcv.2.2.2.1
        have hdiv : 3 * B / 2 ^ tD_jump L + 1 ≤ z :=
          Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hjump_comm)
        exact ⟨max_le hcv.1 hdiv, Nat.lt_succ_of_le hzB⟩
      have hdvd : 3 ^ k_c ∣ (2 ^ l₁.sum * z - syracIterScaledNat l₁.sum l₁) := by
        refine ⟨zMidOf L z l₁, ?_⟩
        rw [← heq_sc, Nat.add_sub_cancel, mul_comm]
      have hsc_le : syracIterScaledNat l₁.sum l₁ ≤ 2 ^ l₁.sum * z :=
        le_trans (Nat.le_add_left _ _) heq_sc.le
      have hz_mod := hr₀ z ⟨hsc_le, hdvd, hw⟩
      rw [← hQ_eq] at hz_mod
      exact Finset.mem_filter.mpr ⟨hz_ico, by rw [← hz_mod, Nat.mod_mod]⟩
    have hsum_step := sum_mod_step_inv_le (a := a₀) (b := B + 1) (Q := Q) ha₀_pos ha₀_le_B
      (Nat.pow_pos (by decide)) r₀
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have ha₀_r_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀_pos
    have hsum_le : (∑ z ∈ Finset.Icc 0 B,
        if CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then (z : ℝ)⁻¹ else 0) ≤
        (1 / (Q : ℝ)) * Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ)) + 2 / (a₀ : ℝ) := by
      rw [← Finset.sum_filter]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_z
        (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))) ?_
      refine le_trans hsum_step (le_of_eq ?_)
      field_simp [hQpos.ne', ha₀_r_pos.ne']
    have hlog_le : Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ)) ≤ 20 * (tt_log L : ℝ) + 1 := by
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hdj : (tD_jump L : ℝ) = 20 * (tt_log L : ℝ) := by dsimp [tD_jump]; push_cast; ring
      have : (tD_jump L : ℝ) * Real.log 2 ≤ 20 * (tt_log L : ℝ) * 1 := by
        rw [← hdj]
        exact mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
      linarith
    have hterm2 : 2 / (a₀ : ℝ) ≤ (1 / 2) / (Q : ℝ) := by
      have ha₀_r_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀_pos
      have h4Q_le : 4 * (Q : ℝ) ≤ (a₀ : ℝ) := (div_le_one ha₀_r_pos).mp hQ_div_a₀
      rw [div_le_div_iff₀ ha₀_r_pos hQpos]
      linarith
    have hterm1 : (1 / (Q : ℝ)) * Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ)) ≤
        (20 * (tt_log L : ℝ) + 1) / (Q : ℝ) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hlog_le hQpos.le
    have htt_ge : (1 : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast (by dsimp [tt_log]; omega : 1 ≤ tt_log L)
    calc (∑ z ∈ Finset.Icc 0 B,
          if CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then (z : ℝ)⁻¹ else 0)
        ≤ (1 / (Q : ℝ)) * Real.log (((B + 1 : ℕ) : ℝ) / (a₀ : ℝ)) + 2 / (a₀ : ℝ) := hsum_le
      _ ≤ (20 * (tt_log L : ℝ) + 1) / (Q : ℝ) + (1 / 2) / (Q : ℝ) := add_le_add hterm1 hterm2
      _ = (20 * (tt_log L : ℝ) + 3 / 2) / (Q : ℝ) := by ring
      _ ≤ 22 * (tt_log L : ℝ) / (Q : ℝ) := div_le_div_of_nonneg_right (by linarith) hQpos.le
  have hKc_le : ∑ z ∈ Finset.Icc 0 B, K_coarse B z ≤
      ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ k_c),
        syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) *
          ∑ z ∈ Finset.Icc 0 B,
            (if CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then (z : ℝ)⁻¹ else 0) := by
    calc ∑ z ∈ Finset.Icc 0 B, K_coarse B z
        ≤ ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ L_c,
            if CoarseValid B z l₁ then
              ∑ w : ZMod (3 ^ k_c),
                if (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
                  syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹))
                else 0
            else 0 := by
          refine Finset.sum_le_sum fun z hz => ?_
          unfold K_coarse
          have hsub_gl : GoodCoarseFinset B z ⊆ L_c := by
            intro l₁ hl₁
            rcases mem_goodCoarseFinset_iff.mp hl₁ with ⟨hmem, hcv⟩
            exact Finset.mem_filter.mpr ⟨hmem, hcv.2.2.2.2.1⟩
          have h1 : ∑ l₁ ∈ GoodCoarseFinset B z,
              syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)) * ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ)) ≤
              ∑ l₁ ∈ GoodCoarseFinset B z,
                if CoarseValid B z l₁ then
                  ∑ w : ZMod (3 ^ k_c),
                    if (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
                      syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹))
                    else 0
                else 0 := by
            refine Finset.sum_le_sum fun l₁ hl₁ => ?_
            have hcv := (mem_goodCoarseFinset_iff.mp hl₁).2
            simp only [hcv, ↓reduceIte]
            exact hterm_le z hz l₁ hl₁
          have h2 : ∑ l₁ ∈ GoodCoarseFinset B z,
              (if CoarseValid B z l₁ then
                ∑ w : ZMod (3 ^ k_c),
                  if (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
                    syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹))
                  else 0
              else 0) ≤
              ∑ l₁ ∈ L_c,
                if CoarseValid B z l₁ then
                  ∑ w : ZMod (3 ^ k_c),
                    if (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
                      syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ) * (z : ℝ)⁻¹))
                    else 0
                else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub_gl fun l₁ _ _ => ?_
            split_ifs
            · exact Finset.sum_nonneg fun w _ => by
                split_ifs
                · exact mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity)
                · exact le_rfl
            · exact le_rfl
          exact le_trans h1 h2
      _ = ∑ l₁ ∈ L_c, ∑ z ∈ Finset.Icc 0 B, ∑ w : ZMod (3 ^ k_c),
            if CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
              syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) * (z : ℝ)⁻¹
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun z _ => ?_
          by_cases hcv : CoarseValid B z l₁
          · simp only [hcv, true_and, ↓reduceIte]
            refine Finset.sum_congr rfl fun w _ => ?_
            split_ifs <;> ring
          · simp [hcv]
      _ = ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ k_c), ∑ z ∈ Finset.Icc 0 B,
            if CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then
              syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) * (z : ℝ)⁻¹
            else 0 := by
          refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_comm
      _ = ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ k_c),
            syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) *
              ∑ z ∈ Finset.Icc 0 B,
                (if CoarseValid B z l₁ ∧ (zMidOf L z l₁ : ZMod (3 ^ k_c)) = w then (z : ℝ)⁻¹ else 0) := by
          refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          split_ifs <;> ring
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hfactor :
      (∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ k_c),
        syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) *
          (22 * (tt_log L : ℝ) / (Q : ℝ))) =
        (∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum) * (∑ w : ZMod (3 ^ k_c), syracIterDist k_c k_c w) *
          (44 * (tt_log L : ℝ)) := by
    have h44 : ∀ l₁ : List ℕ, ∀ w : ZMod (3 ^ k_c),
        syracIterDist k_c k_c w * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (Q : ℝ))) * (22 * (tt_log L : ℝ) / (Q : ℝ)) =
          ((1 / 2 : ℝ) ^ l₁.sum * (syracIterDist k_c k_c w * (44 * (tt_log L : ℝ)))) := by
      intro l₁ w; field_simp [hQpos.ne']; ring
    simp_rw [h44, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hbd_main : ∑ z ∈ Finset.Icc 0 B, K_coarse B z ≤
      (∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum) * (∑ w : ZMod (3 ^ k_c), syracIterDist k_c k_c w) *
        (44 * (tt_log L : ℝ)) := by
    refine le_trans hKc_le (le_trans ?_ hfactor.le)
    refine Finset.sum_le_sum fun l₁ hl₁ => Finset.sum_le_sum fun w _ => ?_
    exact mul_le_mul_of_nonneg_left (hz_bound l₁ hl₁ w)
      (mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity))
  have hw_sum : ∑ w : ZMod (3 ^ k_c), syracIterDist k_c k_c w = 1 := syracIterDist_sum_eq_one k_c k_c
  have hl1_sum : ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum ≤ 1 := by
    calc ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum
        ≤ ∑ l₁ ∈ boundedLists k_c K_s, (1 / 2 : ℝ) ^ l₁.sum * 1 := by
          have hsub : L_c ⊆ boundedLists k_c K_s := Finset.filter_subset _ _
          have h1 : ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum ≤ ∑ l₁ ∈ boundedLists k_c K_s, (1 / 2 : ℝ) ^ l₁.sum :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          simpa using h1
      _ ≤ geomRealTupleExpect k_c (fun _ => 1) :=
          sum_boundedLists_le_geomRealTupleExpect k_c K_s _ (fun _ _ _ => by norm_num)
      _ = 1 := geomRealTupleExpect_const_one k_c
  rw [hw_sum, mul_one] at hbd_main
  have htt_nn : 0 ≤ (tt_log L : ℝ) := by positivity
  calc ∑ z ∈ Finset.Icc 0 B, K_coarse B z
      ≤ (∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum) * (44 * (tt_log L : ℝ)) := hbd_main
    _ ≤ 1 * (44 * (tt_log L : ℝ)) := mul_le_mul_of_nonneg_right hl1_sum (by positivity)
    _ = 44 * (tt_log L : ℝ) := one_mul _
    _ ≤ 50 * (tt_log L : ℝ) := by linarith

private theorem sum_z_l1_zmid_error_le {B m' : ℕ} (hL : 2 ^ 32 ≤ Nat.log 2 B)
    (_hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max (Nat.log 2 B))
    (errFun : ZMod (3 ^ m') → ℝ) (herr_nn : ∀ w, 0 ≤ errFun w) :
    let L := Nat.log 2 B
    letI := neZero_three_pow m'
    ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z,
      ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * errFun ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) ≤
        2 * (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w := by
  classical
  dsimp only
  set L : ℕ := Nat.log 2 B
  let k_c : ℕ := tk_coarse L
  let K_s : ℕ := tK_sum L
  let Q : ℕ := 3 ^ (k_c + m')
  have : NeZero (3 ^ m') := neZero_three_pow m'
  have : NeZero (3 ^ (k_c + m')) := neZero_three_pow (k_c + m')
  have hk_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hQ_le_halfB : Q ≤ B / 2 := by
    have h1 := three_pow_kc_add_Mmax_le_half_B hL
    have hexp : k_c + m' ≤ tk_coarse L + tM_max L := by
      dsimp [k_c]; exact Nat.add_le_add_left hm_hi _
    exact le_trans (Nat.pow_le_pow_right (by decide) hexp) h1
  have hB_pos : 1 ≤ B := by
    have : B ≠ 0 := by intro h0; subst h0; exact absurd hL (by decide)
    omega
  have hQ_pos : 1 ≤ Q := Nat.pow_pos (by decide)
  let L_c : Finset (List ℕ) := (boundedLists k_c K_s).filter (fun l₁ => CoarseTupleGood L l₁)
  have hcount_bd : ∀ l₁ ∈ L_c, ∀ w : ZMod (3 ^ m'),
      (((Finset.Icc 0 B).filter (fun z => CoarseValid B z l₁ ∧
          ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) ≤
        2 * (B : ℝ) / (Q : ℝ) := by
    intro l₁ hl₁ w
    obtain ⟨r₀, hr₀⟩ := z_mod_three_pow_unique (k₁ := k_c) (k₂ := m') (S₁ := l₁.sum)
      (sc := syracIterScaledNat l₁.sum l₁) (w := w)
    have hsub : (Finset.Icc 0 B).filter (fun z => CoarseValid B z l₁ ∧
        ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w) ⊆
        (Finset.Ico 0 (B + 1)).filter (fun z => z % Q = r₀) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hz_icc, hcv, hw⟩
      have hzp := coarseValid_zMid_props hL hcv
      have heq_sc : 3 ^ k_c * zMidOf L z l₁ + syracIterScaledNat l₁.sum l₁ = 2 ^ l₁.sum * z := hzp.2.2.2.2.1
      have hdvd : 3 ^ k_c ∣ (2 ^ l₁.sum * z - syracIterScaledNat l₁.sum l₁) := by
        refine ⟨zMidOf L z l₁, ?_⟩
        rw [← heq_sc, Nat.add_sub_cancel, mul_comm]
      have hsc_le : syracIterScaledNat l₁.sum l₁ ≤ 2 ^ l₁.sum * z :=
        le_trans (Nat.le_add_left _ _) heq_sc.le
      have hz_ico : z ∈ Finset.Ico 0 (B + 1) :=
        Finset.mem_Ico.mpr ⟨Nat.zero_le z, Nat.lt_succ_of_le (Finset.mem_Icc.mp hz_icc).2⟩
      exact Finset.mem_filter.mpr ⟨hz_ico, hr₀ z ⟨hsc_le, hdvd, hw⟩⟩
    have hcard1 : (((Finset.Icc 0 B).filter (fun z => CoarseValid B z l₁ ∧
        ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) ≤
        (((Finset.Ico 0 (B + 1)).filter (fun z => z % Q = r₀)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hcard2 := card_Ico_mod_eq_le 0 (B + 1) Q r₀ hQ_pos
    have hQr_mul : 2 * Q ≤ B := by
      have := hQ_le_halfB; omega
    have hQr : (Q : ℝ) ≤ (B : ℝ) / 2 := by
      have h' : 2 * (Q : ℝ) ≤ (B : ℝ) := by exact_mod_cast hQr_mul
      linarith
    have hQr_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
    have h1_le : (1 : ℝ) ≤ (B : ℝ) / (2 * (Q : ℝ)) := by
      rw [one_le_div (by positivity)]; linarith
    have hB1 : ((B + 1 : ℕ) : ℝ) / (Q : ℝ) + 1 ≤ 2 * (B : ℝ) / (Q : ℝ) := by
      have hsub2 : ((B + 1 : ℕ) : ℝ) / (Q : ℝ) = (B : ℝ) / (Q : ℝ) + 1 / (Q : ℝ) := by
        push_cast; rw [add_div]
      have hQ1 : 1 / (Q : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hQ_pos) (by positivity)
      have h2Q : (2 : ℝ) ≤ (B : ℝ) / (Q : ℝ) := by
        rw [le_div_iff₀ hQr_pos]; linarith
      have heq2 : 2 * (B : ℝ) / (Q : ℝ) = (B : ℝ) / (Q : ℝ) + (B : ℝ) / (Q : ℝ) := by ring
      linarith
    exact le_trans hcard1 (le_trans hcard2 hB1)
  have hpoint_bd : ∀ z ∈ Finset.Icc 0 B, ∀ l₁ ∈ GoodCoarseFinset B z,
      (3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ) ≤
        2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ)) := by
    intro z hz l₁ hl₁
    have hcv := (mem_goodCoarseFinset_iff.mp hl₁).2
    have hzp := coarseValid_zMid_props hL hcv
    dsimp only at hzp
    have hzmid_pos : (0 : ℝ) < (zMidOf L z l₁ : ℝ) := Nat.cast_pos.mpr hzp.1
    have h2zm : (2 : ℝ) ^ l₁.sum * (z : ℝ) ≤ 2 * (3 : ℝ) ^ k_c * (zMidOf L z l₁ : ℝ) := by
      exact_mod_cast hzp.2.2.2.2.2.2
    have h3B_le : 3 * (B : ℝ) ≤ (2 : ℝ) ^ tD_jump L * (z : ℝ) := by
      exact_mod_cast hcv.2.2.2.1.le
    have hB_r_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
    have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hcv.1
    have hQ_r : (Q : ℝ) = (3 : ℝ) ^ k_c * (3 : ℝ) ^ m' := by
      dsimp [Q]; rw [pow_add]; push_cast; ring
    have h1 : (3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ) ≤
        2 * (3 : ℝ) ^ k_c * (3 : ℝ) ^ m' * (1 / 2 : ℝ) ^ l₁.sum / (z : ℝ) := by
      rw [div_le_div_iff₀ hzmid_pos hz_pos]
      calc (3 : ℝ) ^ m' * (z : ℝ)
          = (3 : ℝ) ^ m' * ((1 / 2 : ℝ) ^ l₁.sum * ((2 : ℝ) ^ l₁.sum * (z : ℝ))) := by
            rw [one_div, inv_pow, inv_mul_cancel_left₀ (by positivity)]
        _ ≤ (3 : ℝ) ^ m' * ((1 / 2 : ℝ) ^ l₁.sum * (2 * (3 : ℝ) ^ k_c * (zMidOf L z l₁ : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2zm (by positivity)) (by positivity)
        _ = 2 * (3 : ℝ) ^ k_c * (3 : ℝ) ^ m' * (1 / 2 : ℝ) ^ l₁.sum * (zMidOf L z l₁ : ℝ) := by ring
    have h2 : 2 * (3 : ℝ) ^ k_c * (3 : ℝ) ^ m' * (1 / 2 : ℝ) ^ l₁.sum / (z : ℝ) ≤
        2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ)) := by
      rw [mul_assoc (2 : ℝ) ((3 : ℝ) ^ k_c) ((3 : ℝ) ^ m'), ← hQ_r, div_le_div_iff₀ hz_pos (by positivity)]
      calc 2 * (Q : ℝ) * (1 / 2 : ℝ) ^ l₁.sum * (3 * (B : ℝ))
          ≤ 2 * (Q : ℝ) * (1 / 2 : ℝ) ^ l₁.sum * ((2 : ℝ) ^ tD_jump L * (z : ℝ)) :=
            mul_le_mul_of_nonneg_left h3B_le (by positivity)
        _ = 2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum * (z : ℝ) := by ring
    exact le_trans h1 h2
  have hmain_swap :
      ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z,
        ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * errFun ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) ≤
      ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ m'),
        (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w *
          (((Finset.Icc 0 B).filter (fun z => CoarseValid B z l₁ ∧
            ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) := by
    have h1 :
        ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z,
          ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * errFun ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) ≤
        ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ L_c,
          if CoarseValid B z l₁ then
            ∑ w : ZMod (3 ^ m'),
              if ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
                (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w
              else 0
          else 0 := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hsub_gl : GoodCoarseFinset B z ⊆ L_c := by
        intro l₁ hl₁; rcases mem_goodCoarseFinset_iff.mp hl₁ with ⟨hmem, hcv⟩
        exact Finset.mem_filter.mpr ⟨hmem, hcv.2.2.2.2.1⟩
      have ha : ∑ l₁ ∈ GoodCoarseFinset B z,
          ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * errFun ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) ≤
          ∑ l₁ ∈ GoodCoarseFinset B z,
            if CoarseValid B z l₁ then
              ∑ w : ZMod (3 ^ m'),
                if ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
                  (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w
                else 0
            else 0 := by
        refine Finset.sum_le_sum fun l₁ hl₁ => ?_
        have hcv := (mem_goodCoarseFinset_iff.mp hl₁).2
        simp only [hcv, ↓reduceIte, Finset.sum_ite_eq Finset.univ ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')),
          Finset.mem_univ]
        exact mul_le_mul_of_nonneg_right (hpoint_bd z hz l₁ hl₁) (herr_nn _)
      have hb : ∑ l₁ ∈ GoodCoarseFinset B z,
          (if CoarseValid B z l₁ then
            ∑ w : ZMod (3 ^ m'),
              if ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
                (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w
              else 0
          else 0) ≤
          ∑ l₁ ∈ L_c,
            if CoarseValid B z l₁ then
              ∑ w : ZMod (3 ^ m'),
                if ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
                  (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w
                else 0
            else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub_gl fun l₁ _ _ => ?_
        split_ifs
        · exact Finset.sum_nonneg fun w _ => by
            split_ifs
            · exact mul_nonneg (by positivity) (herr_nn _)
            · exact le_rfl
        · exact le_rfl
      exact le_trans ha hb
    refine le_trans h1 (le_of_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    calc ∑ z ∈ Finset.Icc 0 B,
          (if CoarseValid B z l₁ then
            ∑ w : ZMod (3 ^ m'),
              if ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
                (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w
              else 0
          else 0)
        = ∑ z ∈ Finset.Icc 0 B, ∑ w : ZMod (3 ^ m'),
            if CoarseValid B z l₁ ∧ ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
              (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w
            else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hcv : CoarseValid B z l₁
          · simp [hcv]
          · simp [hcv]
      _ = ∑ w : ZMod (3 ^ m'), ∑ z ∈ Finset.Icc 0 B,
            if CoarseValid B z l₁ ∧ ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w then
              (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w
            else 0 := Finset.sum_comm
      _ = ∑ w : ZMod (3 ^ m'),
            (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w *
              (((Finset.Icc 0 B).filter (fun z => CoarseValid B z l₁ ∧
                ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = w)).card : ℝ) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hB_r_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hQr_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hl1_sum : ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum ≤ 1 := by
    calc ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum
        ≤ ∑ l₁ ∈ boundedLists k_c K_s, (1 / 2 : ℝ) ^ l₁.sum * 1 := by
          have h1 : ∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum ≤ ∑ l₁ ∈ boundedLists k_c K_s, (1 / 2 : ℝ) ^ l₁.sum :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          simpa using h1
      _ ≤ geomRealTupleExpect k_c (fun _ => 1) :=
          sum_boundedLists_le_geomRealTupleExpect k_c K_s _ (fun _ _ _ => by norm_num)
      _ = 1 := geomRealTupleExpect_const_one k_c
  have herr_sum_nn : 0 ≤ ∑ w : ZMod (3 ^ m'), errFun w := Finset.sum_nonneg fun w _ => herr_nn w
  calc ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z,
        ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * errFun ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))
      ≤ ∑ l₁ ∈ L_c, ∑ w : ZMod (3 ^ m'),
          (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w *
            (2 * (B : ℝ) / (Q : ℝ)) := by
        refine le_trans hmain_swap (Finset.sum_le_sum fun l₁ hl₁ => Finset.sum_le_sum fun w _ => ?_)
        exact mul_le_mul_of_nonneg_left (hcount_bd l₁ hl₁ w) (mul_nonneg (by positivity) (herr_nn w))
    _ = (∑ l₁ ∈ L_c, (1 / 2 : ℝ) ^ l₁.sum) *
          ((4 / 3 : ℝ) * (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w) := by
        have heq : ∀ l₁ : List ℕ, ∀ w : ZMod (3 ^ m'),
            (2 * (Q : ℝ) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ l₁.sum / (3 * (B : ℝ))) * errFun w *
              (2 * (B : ℝ) / (Q : ℝ)) =
            (1 / 2 : ℝ) ^ l₁.sum * ((4 / 3 : ℝ) * (2 : ℝ) ^ tD_jump L * errFun w) := by
          intro l₁ w; field_simp [hB_r_pos.ne', hQr_pos.ne']; ring
        simp_rw [heq, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 1 * ((4 / 3 : ℝ) * (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w) :=
        mul_le_mul_of_nonneg_right hl1_sum (by positivity)
    _ ≤ 2 * (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w := by
        have h2nn : 0 ≤ (2 : ℝ) ^ tD_jump L * ∑ w : ZMod (3 ^ m'), errFun w :=
          mul_nonneg (by positivity) herr_sum_nn
        linarith

private theorem geomRealExpect_const (c : ℝ) :
    geomRealExpect (fun _ => c) = c := by
  rw [show (fun _ : ℕ => c) = fun _ => c * 1 by funext _; ring,
    geomRealExpect_mul_left, geomRealExpect_const_one, mul_one]

private theorem geomRealTupleExpect_take_eq (v r : ℕ) (G : List ℕ → ℝ) :
    geomRealTupleExpect (v + r) (fun l => G (l.take v)) = geomRealTupleExpect v G := by
  induction v generalizing r G with
  | zero =>
    simp only [Nat.zero_add, List.take_zero, geomRealTupleExpect]
    rw [show (fun _ : List ℕ => G []) = fun _ => G [] * 1 by funext _; ring,
      geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]
  | succ v ih =>
    rw [Nat.succ_add]
    simp only [geomRealTupleExpect, geomRealExpect]
    congr 1; funext k
    congr 1
    exact ih r (fun l => G ((k + 1) :: l))

private theorem geomRealTupleExpect_drop_eq (u v : ℕ) (G : List ℕ → ℝ) :
    geomRealTupleExpect (u + v) (fun l => G (l.drop u)) = geomRealTupleExpect v G := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.succ_add]
    change geomRealExpect (fun _ => geomRealTupleExpect (u + v) (fun l => G (l.drop u))) =
      geomRealTupleExpect v G
    rw [geomRealExpect_const]
    exact ih

private theorem geomRealTupleExpect_take_drop_eq {u v m : ℕ} (huv : u + v ≤ m) (G : List ℕ → ℝ) :
    geomRealTupleExpect m (fun l => G ((l.drop u).take v)) = geomRealTupleExpect v G := by
  rw [show m = u + (v + (m - u - v)) by omega,
    geomRealTupleExpect_drop_eq u (v + (m - u - v)) (fun t => G (t.take v)),
    geomRealTupleExpect_take_eq v (m - u - v) G]

private theorem geomRealTupleExpect_congr_len {m : ℕ} {G₁ G₂ : List ℕ → ℝ}
    (h : ∀ l : List ℕ, l.length = m → (∀ a ∈ l, 1 ≤ a) → G₁ l = G₂ l) :
    geomRealTupleExpect m G₁ = geomRealTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact h [] rfl (fun _ hx => by simp at hx)
  | succ m ih =>
    simp only [geomRealTupleExpect, geomRealExpect]
    congr 1; funext k; congr 1
    exact ih (fun l hl ha => h ((k + 1) :: l) (by simp [hl]) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hmem <;> [omega; exact ha x hmem])

private theorem geomRealTupleExpect_maxJumpBad_le (m D : ℕ) :
    letI : DecidablePred (MaxJumpGood D) := Classical.decPred _
    geomRealTupleExpect m (fun l => if ¬ MaxJumpGood D l then (1 : ℝ) else 0) ≤
      (m : ℝ) * (1 / 2 : ℝ) ^ D := by
  classical
  have h1 : ∀ l : List ℕ, l.length = m → (∀ c ∈ l, 1 ≤ c) →
      (if ¬ MaxJumpGood D l then (1 : ℝ) else 0) ≤
        ∑ i ∈ Finset.range m, if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0 := by
    intro l hlen _
    by_cases hg : MaxJumpGood D l
    · simp only [hg, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · simp only [hg, not_false_eq_true, ↓reduceIte]
      dsimp [MaxJumpGood] at hg
      push Not at hg
      obtain ⟨a, ha_mem, ha_gt⟩ := hg
      obtain ⟨i, hi_len, rfl⟩ := List.mem_iff_get.mp ha_mem
      have hi_m : (i : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hget : l.getD (i : ℕ) 0 = l.get i := by
        simp [List.getD_eq_getElem?_getD, i.isLt]
      have ha_ge : D + 1 ≤ l.getD (i : ℕ) 0 := by rw [hget]; exact ha_gt
      calc (1 : ℝ) = if D + 1 ≤ l.getD (i : ℕ) 0 then 1 else 0 := by simp only [ha_ge, ↓reduceIte]
        _ ≤ ∑ j ∈ Finset.range m, if D + 1 ≤ l.getD j 0 then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun j => if D + 1 ≤ l.getD j 0 then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hi_m
  have h01_bd : ∀ l : List ℕ, l.length = m → (∀ c ∈ l, 1 ≤ c) →
      0 ≤ (if ¬ MaxJumpGood D l then (1 : ℝ) else 0) ∧
        (if ¬ MaxJumpGood D l then (1 : ℝ) else 0) ≤ (m : ℝ) := by
    intro l hl hm
    by_cases hm0 : m = 0
    · subst hm0; have : l = [] := List.eq_nil_of_length_eq_zero hl
      subst this; have hg : MaxJumpGood D [] := fun _ h => by simp at h
      simp [hg]
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      split_ifs <;> constructor <;> linarith
  have hsum_bd : ∀ l : List ℕ, l.length = m → (∀ c ∈ l, 1 ≤ c) →
      0 ≤ ∑ i ∈ Finset.range m, (if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) ∧
        (∑ i ∈ Finset.range m, (if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0)) ≤ (m : ℝ) := by
    intro l _ _
    refine ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num, ?_⟩
    calc ∑ i ∈ Finset.range m, (if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0)
        ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = (m : ℝ) := by simp
  have hm_eq := geomRealTupleExpect_mono_of_bd m (m : ℝ) (Nat.cast_nonneg m) _ _ h01_bd hsum_bd h1
  have hfin_eq : geomRealTupleExpect m
      (fun l => ∑ i ∈ Finset.range m, if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.range m, geomRealTupleExpect m (fun l => if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) :=
    geomRealTupleExpect_finset_sum_of_bd (Finset.range m) m 1 (by norm_num) _
      (fun _ _ _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  have hterm : ∀ i ∈ Finset.range m,
      geomRealTupleExpect m (fun l => if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ D := by
    intro i hi
    have hi_m : i < m := Finset.mem_range.mp hi
    have hcongr : geomRealTupleExpect m (fun l => if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) =
        geomRealTupleExpect m (fun l => if D + 1 ≤ ((l.drop i).take 1).headD 0 then (1 : ℝ) else 0) := by
      refine geomRealTupleExpect_congr_len fun l hlen _ => ?_
      have hi_len : i < l.length := by omega
      have hhead : ((l.drop i).take 1).headD 0 = l.getD i 0 := by
        cases hd : l.drop i with
        | nil =>
          have h0 : (l.drop i).length = 0 := by rw [hd]; simp
          rw [List.length_drop] at h0; omega
        | cons a t =>
          simp only [List.take_succ_cons, List.take_zero, List.headD_cons]
          have hget : l.getD i 0 = a := by
            have := List.getElem?_drop (xs := l) (i := i) (j := 0)
            rw [hd] at this
            simp only [add_zero, List.getElem?_cons_zero] at this
            simp [List.getD_eq_getElem?_getD, ← this]
          exact hget.symm
      rw [hhead]
    rw [hcongr, geomRealTupleExpect_take_drop_eq (by omega : i + 1 ≤ m)
      (fun t => if D + 1 ≤ t.headD 0 then (1 : ℝ) else 0)]
    simp only [geomRealTupleExpect, List.headD_cons]
    simpa [Nat.add_sub_cancel] using geomRealExpect_tail_ge (D + 1)
  calc geomRealTupleExpect m (fun l => if ¬ MaxJumpGood D l then (1 : ℝ) else 0)
      ≤ geomRealTupleExpect m (fun l => ∑ i ∈ Finset.range m, if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) := hm_eq
    _ = ∑ i ∈ Finset.range m, geomRealTupleExpect m (fun l => if D + 1 ≤ l.getD i 0 then (1 : ℝ) else 0) := hfin_eq
    _ ≤ ∑ _i ∈ Finset.range m, (1 / 2 : ℝ) ^ D := Finset.sum_le_sum hterm
    _ = (m : ℝ) * (1 / 2 : ℝ) ^ D := by simp

private theorem exp_dev_two_tDelta_1_le {L t : ℕ} (hL : 2 ^ 32 ≤ L) (ht_lo : 1 ≤ t)
    (ht_hi : t ≤ 2 * tk_coarse L) :
    2 * Real.exp (-(min (((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 / (32 * (t : ℝ))) (((2 * tDelta_1 L : ℕ) : ℝ) / 8))) ≤
      2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
  have h34 := tt_log_ge_34 hL
  have hsq := half_L_le_sq_tq_sqrt hL
  have hk_le : 200 * tk_coarse L ≤ L := by dsimp [tk_coarse]; exact Nat.mul_div_le L 200
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_lo
  have ht_le_r : (t : ℝ) ≤ 2 * (tk_coarse L : ℝ) := by exact_mod_cast ht_hi
  have hbranch1 : (96 * (tt_log L : ℝ)) ≤ ((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 / (32 * (t : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hk_r : 200 * (tk_coarse L : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk_le
    have hsq_r : (L : ℝ) ≤ 2 * (tq_sqrt L : ℝ) ^ 2 := by exact_mod_cast hsq
    have h34_r : (34 : ℝ) ≤ (tt_log L : ℝ) := by exact_mod_cast h34
    have hd_eq : ((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 = 4 * (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ^ 2 := by
      dsimp [tDelta_1]; push_cast; ring
    rw [hd_eq]
    nlinarith [sq_nonneg (tq_sqrt L : ℝ), sq_nonneg (tt_log L : ℝ)]
  have hbranch2 : (96 * (tt_log L : ℝ)) ≤ ((2 * tDelta_1 L : ℕ) : ℝ) / 8 := by
    dsimp [tDelta_1]
    have hsq_ge : 2 ^ 16 ≤ tq_sqrt L := by dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
    have hsq_r : (65536 : ℝ) ≤ (tq_sqrt L : ℝ) := by exact_mod_cast hsq_ge
    push_cast
    nlinarith [show (0 : ℝ) ≤ (tt_log L : ℝ) by positivity]
  have hmin : (96 * tt_log L : ℕ) ≤
      min (((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 / (32 * (t : ℝ))) (((2 * tDelta_1 L : ℕ) : ℝ) / 8) := by
    rw [Nat.cast_mul, Nat.cast_ofNat] at hbranch1 hbranch2
    push_cast; exact le_min hbranch1 hbranch2
  have hexp : Real.exp (-(min (((2 * tDelta_1 L : ℕ) : ℝ) ^ 2 / (32 * (t : ℝ))) (((2 * tDelta_1 L : ℕ) : ℝ) / 8))) ≤
      Real.exp (-((96 * tt_log L : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg hmin)
  exact mul_le_mul_of_nonneg_left (le_trans hexp (exp_neg_nat_le_half_pow (96 * tt_log L))) (by norm_num)

private theorem geomRealTupleExpect_coarseTupleBad_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    letI : DecidablePred (CoarseTupleGood L) := Classical.decPred _
    geomRealTupleExpect (tk_coarse L) (fun l => if ¬ CoarseTupleGood L l then (1 : ℝ) else 0) ≤
      ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
  classical
  let k_c : ℕ := tk_coarse L
  have hk_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hsum_le_K : ∀ l : List ℕ, l.length = k_c → l.sum ≤ 2 * k_c + tDelta_1 L → l.sum ≤ tK_sum L := by
    intro l _ hls
    have hΔ1 := tDelta_1_le_div_800 hL
    have hk_le : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
    have hM_ge : 10 * L ≤ 33 * tM_max L + 320 := by
      dsimp [tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
    dsimp [tK_sum]; omega
  have himp : ∀ l : List ℕ, l.length = k_c → (∀ a ∈ l, 1 ≤ a) →
      (if ¬ CoarseTupleGood L l then (1 : ℝ) else 0) ≤
        (if ¬ PrefixGood (tD0 L) l then (1 : ℝ) else 0) +
          (if 2 * k_c + tDelta_1 L ≤ l.sum ∨ l.sum + tDelta_1 L ≤ 2 * k_c then (1 : ℝ) else 0) := by
    intro l hlen hpos
    by_cases hcg : CoarseTupleGood L l
    · simp only [hcg, not_true_eq_false, ↓reduceIte]
      exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    · simp only [hcg, not_false_eq_true, ↓reduceIte]
      by_cases hp : PrefixGood (tD0 L) l
      · have hfail : ¬ (2 * k_c ≤ l.sum + tDelta_1 L ∧ l.sum ≤ 2 * k_c + tDelta_1 L) := by
          intro hpair; exact hcg ⟨hlen, hpos, hsum_le_K l hlen hpair.2, hp, hpair⟩
        have hdisj : 2 * k_c + tDelta_1 L ≤ l.sum ∨ l.sum + tDelta_1 L ≤ 2 * k_c := by omega
        simp [hp, hdisj]
      · simp only [hp, not_false_eq_true, ↓reduceIte]
        have hnn : 0 ≤ (if 2 * k_c + tDelta_1 L ≤ l.sum ∨ l.sum + tDelta_1 L ≤ 2 * k_c then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        linarith
  have hmono := geomRealTupleExpect_mono_of_bd k_c 2 (by norm_num) _ _
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun _ _ _ => ⟨add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num),
      by split_ifs <;> norm_num⟩)
    himp
  have hadd := geomRealTupleExpect_add_of_bd k_c 1 (by norm_num)
    (fun l => if ¬ PrefixGood (tD0 L) l then (1 : ℝ) else 0)
    (fun l => if 2 * k_c + tDelta_1 L ≤ l.sum ∨ l.sum + tDelta_1 L ≤ 2 * k_c then (1 : ℝ) else 0)
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  have hpref := geomRealTupleExpect_prefixBad_union k_c (tD0 L)
  have hdev := le_trans (geomRealTupleExpect_dev_two_mul_le k_c (tDelta_1 L) hk_pos)
    (exp_dev_tDelta_1_le hL)
  have hg34 : (3 / 4 : ℝ) ^ tD0 L ≤ (1 / 2 : ℝ) ^ (32 * tt_log L) := by
    dsimp [tD0]; exact geom_34_pow_96_le_half_pow_32 (tt_log L)
  have h96_32 : (1 / 2 : ℝ) ^ (96 * tt_log L) ≤ (1 / 2 : ℝ) ^ (32 * tt_log L) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hk_le_L : (k_c : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (by dsimp [k_c, tk_coarse]; exact Nat.div_le_self L 200)
  calc geomRealTupleExpect k_c (fun l => if ¬ CoarseTupleGood L l then (1 : ℝ) else 0)
      ≤ geomRealTupleExpect k_c (fun l => if ¬ PrefixGood (tD0 L) l then (1 : ℝ) else 0) +
          geomRealTupleExpect k_c (fun l => if 2 * k_c + tDelta_1 L ≤ l.sum ∨ l.sum + tDelta_1 L ≤ 2 * k_c then (1 : ℝ) else 0) := by
        rw [← hadd]; exact hmono
    _ ≤ (k_c : ℝ) * (3 / 4 : ℝ) ^ tD0 L + 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := add_le_add hpref hdev
    _ ≤ (L : ℝ) * (1 / 2 : ℝ) ^ (32 * tt_log L) + 2 * (1 / 2 : ℝ) ^ (32 * tt_log L) :=
        add_le_add (mul_le_mul hk_le_L hg34 (by positivity) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left h96_32 (by norm_num))
    _ = ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by ring

private theorem geomRealTupleExpect_fineTupleBad_le {L m' : ℕ} (hL : 2 ^ 32 ≤ L)
    (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max L) :
    letI : DecidablePred (FineTupleGood L m') := Classical.decPred _
    geomRealTupleExpect m' (fun l => if ¬ FineTupleGood L m' l then (1 : ℝ) else 0) ≤
      ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
  classical
  have hsum_le_K : ∀ l : List ℕ, l.length = m' → l.sum ≤ 2 * m' + tDelta_S L → l.sum ≤ tK_sum L := by
    intro l _ hls
    have hΔS := tDelta_S_le_div_50 hL
    have hM_ge : 10 * L ≤ 33 * tM_max L + 320 := by
      dsimp [tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
    dsimp [tK_sum]; omega
  have himp : ∀ l : List ℕ, l.length = m' → (∀ a ∈ l, 1 ≤ a) →
      (if ¬ FineTupleGood L m' l then (1 : ℝ) else 0) ≤
        (if ¬ PrefixGood (tD0 L) l then (1 : ℝ) else 0) +
          (if 2 * m' + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * m' then (1 : ℝ) else 0) := by
    intro l hlen hpos
    by_cases hfg : FineTupleGood L m' l
    · simp only [hfg, not_true_eq_false, ↓reduceIte]
      exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    · simp only [hfg, not_false_eq_true, ↓reduceIte]
      by_cases hp : PrefixGood (tD0 L) l
      · have hfail : ¬ (2 * m' ≤ l.sum + tDelta_S L ∧ l.sum ≤ 2 * m' + tDelta_S L) := by
          intro hpair; exact hfg ⟨hlen, hpos, hsum_le_K l hlen hpair.2, hp, hpair⟩
        have hdisj : 2 * m' + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * m' := by omega
        simp [hp, hdisj]
      · simp only [hp, not_false_eq_true, ↓reduceIte]
        have hnn : 0 ≤ (if 2 * m' + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * m' then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        linarith
  have hmono := geomRealTupleExpect_mono_of_bd m' 2 (by norm_num) _ _
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun _ _ _ => ⟨add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num),
      by split_ifs <;> norm_num⟩)
    himp
  have hadd := geomRealTupleExpect_add_of_bd m' 1 (by norm_num)
    (fun l => if ¬ PrefixGood (tD0 L) l then (1 : ℝ) else 0)
    (fun l => if 2 * m' + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * m' then (1 : ℝ) else 0)
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  have hpref := geomRealTupleExpect_prefixBad_union m' (tD0 L)
  have hm_pos_r : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm_lo
  have hm_le_M : (m' : ℝ) ≤ (tM_max L : ℝ) := by exact_mod_cast hm_hi
  have hmin_le : min ((tDelta_S L : ℝ) ^ 2 / (32 * (tM_max L : ℝ))) ((tDelta_S L : ℝ) / 8) ≤
      min ((tDelta_S L : ℝ) ^ 2 / (32 * (m' : ℝ))) ((tDelta_S L : ℝ) / 8) := by
    exact min_le_min_right _ (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hm_le_M (by norm_num)))
  have hexp_m : 2 * Real.exp (-(min ((tDelta_S L : ℝ) ^ 2 / (32 * (m' : ℝ))) ((tDelta_S L : ℝ) / 8))) ≤
      2 * (1 / 2 : ℝ) ^ (96 * tt_log L) :=
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hmin_le)) (by norm_num))
      (exp_dev_tDelta_S_le hL)
  have hdev := le_trans (geomRealTupleExpect_dev_two_mul_le m' (tDelta_S L) hm_lo) hexp_m
  have hg34 : (3 / 4 : ℝ) ^ tD0 L ≤ (1 / 2 : ℝ) ^ (32 * tt_log L) := by
    dsimp [tD0]; exact geom_34_pow_96_le_half_pow_32 (tt_log L)
  have h96_32 : (1 / 2 : ℝ) ^ (96 * tt_log L) ≤ (1 / 2 : ℝ) ^ (32 * tt_log L) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hm_le_L : (m' : ℝ) ≤ (L : ℝ) := by
    have hM_le : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
    exact_mod_cast le_trans hm_hi hM_le
  calc geomRealTupleExpect m' (fun l => if ¬ FineTupleGood L m' l then (1 : ℝ) else 0)
      ≤ geomRealTupleExpect m' (fun l => if ¬ PrefixGood (tD0 L) l then (1 : ℝ) else 0) +
          geomRealTupleExpect m' (fun l => if 2 * m' + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * m' then (1 : ℝ) else 0) := by
        rw [← hadd]; exact hmono
    _ ≤ (m' : ℝ) * (3 / 4 : ℝ) ^ tD0 L + 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := add_le_add hpref hdev
    _ ≤ (L : ℝ) * (1 / 2 : ℝ) ^ (32 * tt_log L) + 2 * (1 / 2 : ℝ) ^ (32 * tt_log L) :=
        add_le_add (mul_le_mul hm_le_L hg34 (by positivity) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left h96_32 (by norm_num))
    _ = ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by ring

private def TrajTupleGood (L : ℕ) (l : List ℕ) : Prop :=
  l.sum ≤ tK_sum L ∧
  MaxJumpGood (tD_jump L) l ∧
  (2 * tM_max L ≤ l.sum + tDelta_S L ∧ l.sum ≤ 2 * tM_max L + tDelta_S L) ∧
  (∀ t ∈ Finset.Icc 1 (2 * tk_coarse L), (l.take t).sum ≤ 2 * t + 2 * tDelta_1 L) ∧
  (∀ t ∈ Finset.Icc (2 * tk_coarse L + 1) (tM_max L),
    CoarseTupleGood L ((l.drop (t - tk_coarse L)).take (tk_coarse L)).reverse ∧
    FineTupleGood L (t - tk_coarse L) (l.take (t - tk_coarse L)).reverse)

private theorem geomRealTupleExpect_trajTupleBad_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    letI : DecidablePred (TrajTupleGood L) := Classical.decPred _
    geomRealTupleExpect (tM_max L) (fun l => if ¬ TrajTupleGood L l then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ (2 * tt_log L) := by
  classical
  let M : ℕ := tM_max L
  let k_c : ℕ := tk_coarse L
  have hM_pos : 1 ≤ M := by dsimp [M, tM_max]; omega
  have hM_le_L : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
  have hk_le_M : 2 * k_c ≤ M := by
    have hk_le : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
    have hM_ge : 10 * L ≤ 33 * M + 320 := by
      dsimp [M, tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
    omega
  have hsum_le_K : ∀ l : List ℕ, l.sum ≤ 2 * M + tDelta_S L → l.sum ≤ tK_sum L := by
    intro l hls
    have hΔS := tDelta_S_le_div_50 hL
    have hM_ge : 10 * L ≤ 33 * M + 320 := by
      dsimp [M, tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
    dsimp [tK_sum, M] at *; omega
  let F_jump : List ℕ → ℝ := fun l => if ¬ MaxJumpGood (tD_jump L) l then 1 else 0
  let F_sum : List ℕ → ℝ := fun l => if 2 * M + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * M then 1 else 0
  let F_early : ℕ → List ℕ → ℝ := fun t l =>
    if 2 * t + 2 * tDelta_1 L ≤ (l.take t).sum ∨ (l.take t).sum + 2 * tDelta_1 L ≤ 2 * t then 1 else 0
  let F_coarse : ℕ → List ℕ → ℝ := fun t l =>
    if ¬ CoarseTupleGood L ((l.drop (t - k_c)).take k_c).reverse then 1 else 0
  let F_fine : ℕ → List ℕ → ℝ := fun t l =>
    if ¬ FineTupleGood L (t - k_c) (l.take (t - k_c)).reverse then 1 else 0
  let S_early := Finset.Icc 1 (2 * k_c)
  let S_late := Finset.Icc (2 * k_c + 1) M
  let F_tot : List ℕ → ℝ := fun l =>
    F_jump l + F_sum l + (∑ t ∈ S_early, F_early t l) + (∑ t ∈ S_late, (F_coarse t l + F_fine t l))
  have hF_le : ∀ l : List ℕ, l.length = M → (∀ a ∈ l, 1 ≤ a) →
      (if ¬ TrajTupleGood L l then (1 : ℝ) else 0) ≤ F_tot l := by
    intro l _ _
    by_cases htg : TrajTupleGood L l
    · simp only [htg, not_true_eq_false, ↓reduceIte]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · dsimp [F_jump]; split_ifs <;> norm_num
      · dsimp [F_sum]; split_ifs <;> norm_num
      · exact Finset.sum_nonneg fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num
      · exact Finset.sum_nonneg fun _ _ => add_nonneg (by dsimp [F_coarse]; split_ifs <;> norm_num)
          (by dsimp [F_fine]; split_ifs <;> norm_num)
    · simp only [htg, not_false_eq_true, ↓reduceIte]
      have h0_jump : 0 ≤ F_jump l := by dsimp [F_jump]; split_ifs <;> norm_num
      have h0_sum : 0 ≤ F_sum l := by dsimp [F_sum]; split_ifs <;> norm_num
      have h0_early : 0 ≤ ∑ t ∈ S_early, F_early t l :=
        Finset.sum_nonneg fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num
      have h0_late : 0 ≤ ∑ t ∈ S_late, (F_coarse t l + F_fine t l) :=
        Finset.sum_nonneg fun _ _ => add_nonneg (by dsimp [F_coarse]; split_ifs <;> norm_num)
          (by dsimp [F_fine]; split_ifs <;> norm_num)
      by_cases hj : MaxJumpGood (tD_jump L) l
      · by_cases hs : 2 * M ≤ l.sum + tDelta_S L ∧ l.sum ≤ 2 * M + tDelta_S L
        · by_cases he : ∀ t ∈ S_early, (l.take t).sum ≤ 2 * t + 2 * tDelta_1 L
          · have hlate : ¬ ∀ t ∈ S_late,
                CoarseTupleGood L ((l.drop (t - k_c)).take k_c).reverse ∧
                FineTupleGood L (t - k_c) (l.take (t - k_c)).reverse := by
              intro hl; exact htg ⟨hsum_le_K l hs.2, hj, hs, he, hl⟩
            push Not at hlate
            obtain ⟨t, ht_mem, ht_bad⟩ := hlate
            have h1_cf : 1 ≤ F_coarse t l + F_fine t l := by
              dsimp [F_coarse, F_fine]
              by_cases hc : CoarseTupleGood L ((l.drop (t - k_c)).take k_c).reverse
              · have hf : ¬ FineTupleGood L (t - k_c) (l.take (t - k_c)).reverse := ht_bad hc
                simp [hc, hf]
              · split_ifs <;> norm_num
            have h1_late : 1 ≤ ∑ u ∈ S_late, (F_coarse u l + F_fine u l) :=
              le_trans h1_cf (Finset.single_le_sum (f := fun u => F_coarse u l + F_fine u l)
                (fun _ _ => add_nonneg (by dsimp [F_coarse]; split_ifs <;> norm_num)
                  (by dsimp [F_fine]; split_ifs <;> norm_num)) ht_mem)
            dsimp [F_tot]; linarith
          · push Not at he
            obtain ⟨t, ht_mem, ht_bad⟩ := he
            have h1_e : F_early t l = 1 := by
              have hdisj : 2 * t + 2 * tDelta_1 L ≤ (l.take t).sum ∨ (l.take t).sum + 2 * tDelta_1 L ≤ 2 * t :=
                Or.inl (by omega)
              simp [F_early, hdisj]
            have h1_se : 1 ≤ ∑ u ∈ S_early, F_early u l :=
              le_trans (by linarith) (Finset.single_le_sum (f := fun u => F_early u l)
                (fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num) ht_mem)
            dsimp [F_tot]; linarith
        · have h1_s : F_sum l = 1 := by
            have hdisj : 2 * M + tDelta_S L ≤ l.sum ∨ l.sum + tDelta_S L ≤ 2 * M := by omega
            simp [F_sum, hdisj]
          dsimp [F_tot]; linarith
      · have h1_j : F_jump l = 1 := by simp [F_jump, hj]
        dsimp [F_tot]; linarith
  have hB : 0 ≤ (L : ℝ) * 4 + 2 := by positivity
  have hbd_tot : ∀ l : List ℕ, l.length = M → (∀ a ∈ l, 1 ≤ a) → 0 ≤ F_tot l ∧ F_tot l ≤ (L : ℝ) * 4 + 2 := by
    intro l _ _
    have h1 : F_jump l ≤ 1 := by dsimp [F_jump]; split_ifs <;> norm_num
    have h2 : F_sum l ≤ 1 := by dsimp [F_sum]; split_ifs <;> norm_num
    have h3 : ∑ t ∈ S_early, F_early t l ≤ (S_early.card : ℝ) := by
      calc ∑ t ∈ S_early, F_early t l ≤ ∑ _t ∈ S_early, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num
        _ = (S_early.card : ℝ) := by simp
    have h4 : ∑ t ∈ S_late, (F_coarse t l + F_fine t l) ≤ 2 * (S_late.card : ℝ) := by
      calc ∑ t ∈ S_late, (F_coarse t l + F_fine t l) ≤ ∑ _t ∈ S_late, (2 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by dsimp [F_coarse, F_fine]; split_ifs <;> norm_num
        _ = 2 * (S_late.card : ℝ) := by simp [mul_comm]
    have hcard1 : (S_early.card : ℝ) ≤ (L : ℝ) := by
      have : S_early.card ≤ M := by
        calc S_early.card ≤ (2 * k_c) := by simp [S_early]
          _ ≤ M := hk_le_M
      exact_mod_cast le_trans this hM_le_L
    have hcard2 : (S_late.card : ℝ) ≤ (L : ℝ) := by
      have : S_late.card ≤ M := by
        calc S_late.card ≤ M + 1 - (2 * k_c + 1) := by simp [S_late]
          _ ≤ M := by omega
      exact_mod_cast le_trans this hM_le_L
    refine ⟨add_nonneg (add_nonneg (add_nonneg (by dsimp [F_jump]; split_ifs <;> norm_num)
      (by dsimp [F_sum]; split_ifs <;> norm_num))
      (Finset.sum_nonneg fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num))
      (Finset.sum_nonneg fun _ _ => add_nonneg (by dsimp [F_coarse]; split_ifs <;> norm_num)
        (by dsimp [F_fine]; split_ifs <;> norm_num)), ?_⟩
    dsimp [F_tot]; linarith
  have hmono := geomRealTupleExpect_mono_of_bd M ((L : ℝ) * 4 + 2) hB _ _
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> linarith⟩) hbd_tot hF_le
  have hexp_eq : geomRealTupleExpect M F_tot =
      geomRealTupleExpect M F_jump + geomRealTupleExpect M F_sum +
        ∑ t ∈ S_early, geomRealTupleExpect M (F_early t) +
        ∑ t ∈ S_late, (geomRealTupleExpect M (F_coarse t) + geomRealTupleExpect M (F_fine t)) := by
    have hB1 : 0 ≤ max ((1 : ℝ) + 1) ((L : ℝ) * 4) := by positivity
    have hadd1 := geomRealTupleExpect_add_of_bd M ((L : ℝ) * 4 + 2) hB
      (fun l => F_jump l + F_sum l + ∑ t ∈ S_early, F_early t l)
      (fun l => ∑ t ∈ S_late, (F_coarse t l + F_fine t l))
      (fun l _ _ => ⟨add_nonneg (add_nonneg (by dsimp [F_jump]; split_ifs <;> norm_num)
        (by dsimp [F_sum]; split_ifs <;> norm_num))
        (Finset.sum_nonneg fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num),
        by have : (S_early.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by simp [S_early]; omega : S_early.card ≤ L)
           calc F_jump l + F_sum l + ∑ t ∈ S_early, F_early t l
               ≤ 1 + 1 + (S_early.card : ℝ) := by
                 have h1 : F_jump l ≤ 1 := by dsimp [F_jump]; split_ifs <;> norm_num
                 have h2 : F_sum l ≤ 1 := by dsimp [F_sum]; split_ifs <;> norm_num
                 have h3 : ∑ t ∈ S_early, F_early t l ≤ (S_early.card : ℝ) := by
                   calc ∑ t ∈ S_early, F_early t l ≤ ∑ _t ∈ S_early, (1 : ℝ) :=
                         Finset.sum_le_sum fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num
                     _ = (S_early.card : ℝ) := by simp
                 linarith
             _ ≤ (L : ℝ) * 4 + 2 := by linarith⟩)
      (fun l _ _ => ⟨Finset.sum_nonneg fun _ _ => add_nonneg (by dsimp [F_coarse]; split_ifs <;> norm_num)
        (by dsimp [F_fine]; split_ifs <;> norm_num),
        by have : (S_late.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by simp [S_late]; omega : S_late.card ≤ L)
           calc ∑ t ∈ S_late, (F_coarse t l + F_fine t l) ≤ ∑ _t ∈ S_late, (2 : ℝ) :=
                 Finset.sum_le_sum fun _ _ => by dsimp [F_coarse, F_fine]; split_ifs <;> norm_num
             _ = 2 * (S_late.card : ℝ) := by simp [mul_comm]
             _ ≤ (L : ℝ) * 4 + 2 := by linarith⟩)
    have hadd2 := geomRealTupleExpect_add_of_bd M ((L : ℝ) + 2) (by positivity)
      (fun l => F_jump l + F_sum l) (fun l => ∑ t ∈ S_early, F_early t l)
      (fun l _ _ => ⟨add_nonneg (by dsimp [F_jump]; split_ifs <;> norm_num)
        (by dsimp [F_sum]; split_ifs <;> norm_num),
        by have h1 : F_jump l ≤ 1 := by dsimp [F_jump]; split_ifs <;> norm_num
           have h2 : F_sum l ≤ 1 := by dsimp [F_sum]; split_ifs <;> norm_num
           linarith⟩)
      (fun l _ _ => ⟨Finset.sum_nonneg fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num,
        by have : (S_early.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by simp [S_early]; omega : S_early.card ≤ L)
           calc ∑ t ∈ S_early, F_early t l ≤ ∑ _t ∈ S_early, (1 : ℝ) :=
                 Finset.sum_le_sum fun _ _ => by dsimp [F_early]; split_ifs <;> norm_num
             _ = (S_early.card : ℝ) := by simp
             _ ≤ (L : ℝ) + 2 := by linarith⟩)
    have hadd3 := geomRealTupleExpect_add_of_bd M 1 (by norm_num) F_jump F_sum
      (fun _ _ _ => ⟨by dsimp [F_jump]; split_ifs <;> norm_num, by dsimp [F_jump]; split_ifs <;> norm_num⟩)
      (fun _ _ _ => ⟨by dsimp [F_sum]; split_ifs <;> norm_num, by dsimp [F_sum]; split_ifs <;> norm_num⟩)
    have hse := geomRealTupleExpect_finset_sum_of_bd S_early M 1 (by norm_num) F_early
      (fun _ _ _ _ _ => ⟨by dsimp [F_early]; split_ifs <;> norm_num, by dsimp [F_early]; split_ifs <;> norm_num⟩)
    have hsl := geomRealTupleExpect_finset_sum_of_bd S_late M 2 (by norm_num)
      (fun t l => F_coarse t l + F_fine t l)
      (fun _ _ _ _ _ => ⟨add_nonneg (by dsimp [F_coarse]; split_ifs <;> norm_num)
        (by dsimp [F_fine]; split_ifs <;> norm_num),
        by dsimp [F_coarse, F_fine]; split_ifs <;> norm_num⟩)
    have hcf_split : ∀ t ∈ S_late, geomRealTupleExpect M (fun l => F_coarse t l + F_fine t l) =
        geomRealTupleExpect M (F_coarse t) + geomRealTupleExpect M (F_fine t) := by
      intro t _
      exact geomRealTupleExpect_add_of_bd M 1 (by norm_num) (F_coarse t) (F_fine t)
        (fun _ _ _ => ⟨by dsimp [F_coarse]; split_ifs <;> norm_num, by dsimp [F_coarse]; split_ifs <;> norm_num⟩)
        (fun _ _ _ => ⟨by dsimp [F_fine]; split_ifs <;> norm_num, by dsimp [F_fine]; split_ifs <;> norm_num⟩)
    rw [show F_tot = fun l => (F_jump l + F_sum l + ∑ t ∈ S_early, F_early t l) +
        ∑ t ∈ S_late, (F_coarse t l + F_fine t l) from rfl, hadd1, hadd2, hadd3, hse, hsl,
      Finset.sum_congr rfl hcf_split]
  have hE_jump : geomRealTupleExpect M F_jump ≤ (L : ℝ) * (1 / 2 : ℝ) ^ (tD_jump L) :=
    le_trans (geomRealTupleExpect_maxJumpBad_le M (tD_jump L))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hM_le_L) (by positivity))
  have hE_sum : geomRealTupleExpect M F_sum ≤ 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) :=
    le_trans (geomRealTupleExpect_dev_two_mul_le M (tDelta_S L) hM_pos) (exp_dev_tDelta_S_le hL)
  have hE_early : ∑ t ∈ S_early, geomRealTupleExpect M (F_early t) ≤
      2 * (L : ℝ) * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
    have hterm : ∀ t ∈ S_early, geomRealTupleExpect M (F_early t) ≤ 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) := by
      intro t ht
      have htc := Finset.mem_Icc.mp ht
      have heq : geomRealTupleExpect M (F_early t) =
          geomRealTupleExpect t (fun u => if 2 * t + 2 * tDelta_1 L ≤ u.sum ∨ u.sum + 2 * tDelta_1 L ≤ 2 * t then 1 else 0) :=
        geomRealTupleExpect_take_drop_eq (u := 0) (v := t) (by omega)
          (fun u => if 2 * t + 2 * tDelta_1 L ≤ u.sum ∨ u.sum + 2 * tDelta_1 L ≤ 2 * t then 1 else 0)
      rw [heq]
      exact le_trans (geomRealTupleExpect_dev_two_mul_le t (2 * tDelta_1 L) htc.1)
        (exp_dev_two_tDelta_1_le hL htc.1 htc.2)
    have hcard : (S_early.card : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by simp [S_early]; omega : S_early.card ≤ L)
    calc ∑ t ∈ S_early, geomRealTupleExpect M (F_early t)
        ≤ ∑ _t ∈ S_early, (2 * (1 / 2 : ℝ) ^ (96 * tt_log L)) := Finset.sum_le_sum hterm
      _ = (S_early.card : ℝ) * (2 * (1 / 2 : ℝ) ^ (96 * tt_log L)) := by simp
      _ ≤ (L : ℝ) * (2 * (1 / 2 : ℝ) ^ (96 * tt_log L)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (L : ℝ) * (1 / 2 : ℝ) ^ (96 * tt_log L) := by ring
  have hE_late : ∑ t ∈ S_late, (geomRealTupleExpect M (F_coarse t) + geomRealTupleExpect M (F_fine t)) ≤
      2 * (L : ℝ) * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
    have hterm : ∀ t ∈ S_late,
        geomRealTupleExpect M (F_coarse t) + geomRealTupleExpect M (F_fine t) ≤
          2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
      intro t ht
      have htc := Finset.mem_Icc.mp ht
      have hc_eq : geomRealTupleExpect M (F_coarse t) =
          geomRealTupleExpect k_c (fun u => if ¬ CoarseTupleGood L u then (1 : ℝ) else 0) := by
        have htd := geomRealTupleExpect_take_drop_eq (u := t - k_c) (v := k_c) (m := M) (by omega)
          (fun u => if ¬ CoarseTupleGood L u.reverse then (1 : ℝ) else 0)
        dsimp [F_coarse]
        rw [htd, ← geomRealTupleExpect_reverse k_c (fun u => if ¬ CoarseTupleGood L u then (1 : ℝ) else 0)
          (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
      have hf_eq : geomRealTupleExpect M (F_fine t) =
          geomRealTupleExpect (t - k_c) (fun u => if ¬ FineTupleGood L (t - k_c) u then (1 : ℝ) else 0) := by
        have htk := geomRealTupleExpect_take_eq (t - k_c) (M - (t - k_c))
          (fun u => if ¬ FineTupleGood L (t - k_c) u.reverse then (1 : ℝ) else 0)
        dsimp [F_fine]
        rw [show M = (t - k_c) + (M - (t - k_c)) by omega, htk,
          ← geomRealTupleExpect_reverse (t - k_c) (fun u => if ¬ FineTupleGood L (t - k_c) u then (1 : ℝ) else 0)
            (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
      rw [hc_eq, hf_eq]
      have hcb := geomRealTupleExpect_coarseTupleBad_le hL
      have hfb := geomRealTupleExpect_fineTupleBad_le hL (m' := t - k_c)
        (by omega) (by omega)
      linarith
    have hcard : (S_late.card : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by simp [S_late]; omega : S_late.card ≤ L)
    calc ∑ t ∈ S_late, (geomRealTupleExpect M (F_coarse t) + geomRealTupleExpect M (F_fine t))
        ≤ ∑ _t ∈ S_late, (2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L)) := Finset.sum_le_sum hterm
      _ = (S_late.card : ℝ) * (2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L)) := by simp
      _ ≤ (L : ℝ) * (2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (L : ℝ) * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by ring
  have hhp1 : (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 := by
    have h1 := half_pow_tt_log_le L
    have hL2_nonneg : (0 : ℝ) ≤ (L : ℝ) + 2 := by positivity
    calc (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L
        ≤ (L : ℝ) * (1 / (2 * ((L : ℝ) + 2))) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ (2 * ((L : ℝ) + 2)) * (1 / (2 * ((L : ℝ) + 2))) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 := by field_simp [(show (0 : ℝ) < 2 * ((L : ℝ) + 2) by positivity).ne']
  have hhp2 : ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 := by
    have h1 := half_pow_tt_log_le L
    calc ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L
        ≤ ((L : ℝ) + 2) * (1 / (2 * ((L : ℝ) + 2))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by field_simp [(show (0 : ℝ) < (L : ℝ) + 2 by positivity).ne']
      _ ≤ 1 := by norm_num
  have htt_ge : 34 ≤ tt_log L := tt_log_ge_34 hL
  have h1_term : (L : ℝ) * (1 / 2 : ℝ) ^ (tD_jump L) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
    have hsplit : (1 / 2 : ℝ) ^ (tD_jump L) =
        (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (17 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
      dsimp [tD_jump]
      rw [show 20 * tt_log L = tt_log L + 17 * tt_log L + 2 * tt_log L by omega, pow_add, pow_add]
    have h17 : (1 / 2 : ℝ) ^ (17 * tt_log L) ≤ (1 / 4 : ℝ) := by
      calc (1 / 2 : ℝ) ^ (17 * tt_log L) ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    rw [hsplit]
    calc (L : ℝ) * ((1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (17 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L))
        = ((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (1 / 2 : ℝ) ^ (17 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
      _ ≤ 1 * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hhp1 h17 (by positivity) (by positivity)) (by positivity)
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
  have h2_term : 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
    have hsplit : (1 / 2 : ℝ) ^ (96 * tt_log L) =
        (1 / 2 : ℝ) ^ (94 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
      rw [show 96 * tt_log L = 94 * tt_log L + 2 * tt_log L by omega, pow_add]
    have h94 : (1 / 2 : ℝ) ^ (94 * tt_log L) ≤ (1 / 8 : ℝ) := by
      calc (1 / 2 : ℝ) ^ (94 * tt_log L) ≤ (1 / 2 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 8 := by norm_num
    rw [hsplit]
    calc 2 * ((1 / 2 : ℝ) ^ (94 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L))
        ≤ 2 * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h94 (by positivity)) (by norm_num)
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
  have h3_term : 2 * (L : ℝ) * (1 / 2 : ℝ) ^ (96 * tt_log L) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
    have hsplit : (1 / 2 : ℝ) ^ (96 * tt_log L) =
        (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (93 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
      rw [show 96 * tt_log L = tt_log L + 93 * tt_log L + 2 * tt_log L by omega, pow_add, pow_add]
    have h93 : (1 / 2 : ℝ) ^ (93 * tt_log L) ≤ (1 / 8 : ℝ) := by
      calc (1 / 2 : ℝ) ^ (93 * tt_log L) ≤ (1 / 2 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 8 := by norm_num
    rw [hsplit]
    calc 2 * (L : ℝ) * ((1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (93 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L))
        = 2 * ((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (1 / 2 : ℝ) ^ (93 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
      _ ≤ 2 * 1 * (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hhp1 (by norm_num)) h93 (by positivity) (by positivity)) (by positivity)
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
  have h4_term : 2 * (L : ℝ) * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
    have hsplit : (1 / 2 : ℝ) ^ (32 * tt_log L) =
        (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (28 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
      rw [show 32 * tt_log L = tt_log L + tt_log L + 28 * tt_log L + 2 * tt_log L by omega,
        pow_add, pow_add, pow_add]
    have h28 : (1 / 2 : ℝ) ^ (28 * tt_log L) ≤ (1 / 8 : ℝ) := by
      calc (1 / 2 : ℝ) ^ (28 * tt_log L) ≤ (1 / 2 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 8 := by norm_num
    rw [hsplit]
    calc 2 * (L : ℝ) * ((L : ℝ) + 2) *
          ((1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (28 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L))
        = 2 * (((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L)) *
            (1 / 2 : ℝ) ^ (28 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
      _ ≤ 2 * (1 * 1) * (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul hhp1 hhp2 (by positivity) (by positivity)) (by norm_num)) h28
            (by positivity) (by positivity)) (by positivity)
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
  calc geomRealTupleExpect M (fun l => if ¬ TrajTupleGood L l then (1 : ℝ) else 0)
      ≤ geomRealTupleExpect M F_tot := hmono
    _ ≤ (L : ℝ) * (1 / 2 : ℝ) ^ (tD_jump L) + 2 * (1 / 2 : ℝ) ^ (96 * tt_log L) +
          2 * (L : ℝ) * (1 / 2 : ℝ) ^ (96 * tt_log L) +
          2 * (L : ℝ) * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
        rw [hexp_eq]; linarith [hE_jump, hE_sum, hE_early, hE_late]
    _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) +
          (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
        linarith [h1_term, h2_term, h3_term, h4_term]
    _ = (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring

private theorem oddShell_bad_traj_le {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    open Classical in
    let B : ℕ := ⌊x⌋₊
    let L : ℕ := Nat.log 2 B
    let M : ℕ := tM_max L
    (∑ n ∈ (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syracuseValTuple M n)),
        (n : ℝ)⁻¹) / oddShellWeight Y α_stab ≤ 25 * (Real.log x) ^ (-c_stab) := by
  classical
  dsimp only
  set B : ℕ := ⌊x⌋₊
  set L : ℕ := Nat.log 2 B
  set M : ℕ := tM_max L
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  have hL_ge : 2 ^ 32 ≤ L := hf.1
  have hY_ge2 : 2 ≤ Y := hf.2.2.1
  have hgap : ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α_stab⌉₊ := hf.2.2.2.1
  have ha_ge1 : 1 ≤ ⌈Y⌉₊ := by
    have : (2 : ℝ) ≤ (⌈Y⌉₊ : ℝ) := le_trans hY_ge2 (Nat.le_ceil Y)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (⌈Y⌉₊ : ℝ))
  have hab : ⌈Y⌉₊ ≤ ⌈Y ^ α_stab⌉₊ := by omega
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY_ge2 (by omega)
  have hbad := oddShell_bad_tuple_weight_le (a := ⌈Y⌉₊) (b := ⌈Y ^ α_stab⌉₊)
    (m := M) (M_max := M) ha_ge1 hab le_rfl (fun l => ¬ TrajTupleGood L l)
  have hexp_bad := geomRealTupleExpect_trajTupleBad_le hL_ge
  have hM_2732 : (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) := M_mul_2732_le hL_ge
  have hshell_w := oddShellWeight_shell_ge hx hY_lo hY_hi
  have hw4 : Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / 2 ≤ 4 * oddShellWeight Y α_stab := hshell_w.2
  have hw_ge1 : 1 ≤ oddShellWeight Y α_stab := by
    have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    have hw1 : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab := hshell_w.1
    linarith
  have hhalf_2 : (1 / 2 : ℝ) ^ (2 * tt_log L) ≤ (1 / 2 : ℝ) ^ tt_log L :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have htail := tail_3M_plus_1_div_a_le hx hY_lo
  dsimp only at htail
  have hcoeff1 : (M : ℝ) * (27 / 32 : ℝ) ^ M +
      geomRealTupleExpect M (fun l => if ¬ TrajTupleGood L l then (1 : ℝ) else 0) ≤
      2 * (1 / 2 : ℝ) ^ tt_log L := by linarith [hM_2732, hexp_bad, hhalf_2]
  have hcoeff2 : (1 + (M : ℝ) * (27 / 32 : ℝ) ^ M) * ((2 : ℝ) ^ (3 * M + 1) / (⌈Y⌉₊ : ℝ)) ≤
      2 * (1 / 2 : ℝ) ^ tt_log L := by
    have hM_le_1 : (M : ℝ) * (27 / 32 : ℝ) ^ M ≤ 1 :=
      le_trans hM_2732 (pow_le_one₀ (by norm_num) (by norm_num))
    exact mul_le_mul (by linarith) htail (by positivity) (by norm_num)
  have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) := by
    have ha_pos : (0 : ℝ) < (⌈Y⌉₊ : ℝ) := Nat.cast_pos.mpr ha_ge1
    have h1ab : 1 ≤ (⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ) :=
      (one_le_div ha_pos).mpr (by exact_mod_cast hab)
    exact mul_nonneg (by norm_num) (Real.log_nonneg h1ab)
  have hprod1 :
      ((M : ℝ) * (27 / 32 : ℝ) ^ M +
        geomRealTupleExpect M (fun l => if ¬ TrajTupleGood L l then (1 : ℝ) else 0)) *
          ((1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ))) ≤
        2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) :=
    mul_le_mul hcoeff1 (by linarith) hlog_nn (by positivity)
  have hsum_num :
      ∑ n ∈ (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syracuseValTuple M n)), (n : ℝ)⁻¹ ≤
        2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1) := by
    have heq_f : (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syracuseValTuple M n)) =
        (Finset.Ico ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊).filter (fun n => n % 2 = 1 ∧ ¬ TrajTupleGood L (syracuseValTuple M n)) := by
      ext n; unfold oddShell; simp only [Finset.mem_filter]; tauto
    rw [heq_f]
    refine le_trans hbad ?_
    calc ((M : ℝ) * (27 / 32 : ℝ) ^ M +
          geomRealTupleExpect M (fun l => if ¬ TrajTupleGood L l then (1 : ℝ) else 0)) *
            ((1 / 2 : ℝ) * Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ))) +
          (1 + (M : ℝ) * (27 / 32 : ℝ) ^ M) * ((2 : ℝ) ^ (3 * M + 1) / (⌈Y⌉₊ : ℝ))
        ≤ 2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab) + 2 * (1 / 2 : ℝ) ^ tt_log L :=
          add_le_add hprod1 hcoeff2
      _ = 2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1) := by ring
  have hdiv1 :
      (2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)) / oddShellWeight Y α_stab ≤
        2 * (1 / 2 : ℝ) ^ tt_log L * 5 := by
    rw [div_le_iff₀ hw_pos]
    calc 2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)
        ≤ 2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + oddShellWeight Y α_stab) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hw_ge1 _) (by positivity)
      _ = 2 * (1 / 2 : ℝ) ^ tt_log L * 5 * oddShellWeight Y α_stab := by ring
  have hhp : (1 / 2 : ℝ) ^ tt_log L ≤ (L : ℝ)⁻¹ := by
    have h1 := half_pow_tt_log_le L
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have h2 : 1 / (2 * ((L : ℝ) + 2)) ≤ (L : ℝ)⁻¹ := by
      rw [← one_div]; exact one_div_le_one_div_of_le hL_pos (by linarith)
    exact le_trans h1 h2
  have hinvL := inv_L_le_log_pow_neg hx
  dsimp only at hinvL
  have hlogx_nonneg : 0 ≤ (Real.log x) ^ (-c_stab) := by
    have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
      dsimp [X₀_stab]
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  calc (∑ n ∈ (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syracuseValTuple M n)),
          (n : ℝ)⁻¹) / oddShellWeight Y α_stab
      ≤ (2 * (1 / 2 : ℝ) ^ tt_log L * (4 * oddShellWeight Y α_stab + 1)) / oddShellWeight Y α_stab :=
        div_le_div_of_nonneg_right hsum_num hw_pos.le
    _ ≤ 2 * (1 / 2 : ℝ) ^ tt_log L * 5 := hdiv1
    _ = 10 * (1 / 2 : ℝ) ^ tt_log L := by ring
    _ ≤ 10 * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hhp (by norm_num)
    _ ≤ 10 * (2 * (Real.log x) ^ (-c_stab)) := mul_le_mul_of_nonneg_left hinvL (by norm_num)
    _ ≤ 25 * (Real.log x) ^ (-c_stab) := by linarith

private theorem passOpt_eq_some_of_first {B n t z : ℕ}
    (ht : iterSyracuse t n = z) (hz : z ≤ B) (hmin : ∀ s < t, B < iterSyracuse s n) :
    passOpt B n = some z := by
  classical
  have hex : ∃ u, iterSyracuse u n ≤ B := ⟨t, ht ▸ hz⟩
  have hfind : Nat.find hex = t := by
    refine le_antisymm (Nat.find_min' hex (ht ▸ hz)) ?_
    by_contra hlt
    exact absurd (Nat.find_spec hex) (not_le_of_gt (hmin _ (by omega)))
  unfold passOpt
  simp only [hex, ↓reduceDIte, hfind, ht]

private theorem syracuseValTuple_reverse_sub_take {s u n : ℕ} :
    (syracuseValTuple u (iterSyracuse s n)).reverse =
      ((syracuseValTuple (s + u) n).reverse).take u := by
  rw [syracuseValTuple_add, List.reverse_append]
  have hlen : (syracuseValTuple u (iterSyracuse s n)).reverse.length = u := by
    simp [syracuseValTuple_length]
  have hle1 : u ≤ (syracuseValTuple u (iterSyracuse s n)).reverse.length := hlen.ge
  have hle2 : (syracuseValTuple u (iterSyracuse s n)).reverse.length ≤ u := hlen.le
  rw [List.take_append_of_le_length hle1, List.take_of_length_le hle2]

private theorem prefixGood_take {D₀ u : ℕ} {l : List ℕ} (hpg : PrefixGood D₀ l) :
    PrefixGood D₀ (l.take u) := by
  intro r hr
  rw [List.length_take] at hr
  obtain ⟨hru, hr_l⟩ := Nat.lt_min.mp hr
  rw [List.take_take, min_eq_left hru]
  exact hpg r hr_l

private theorem pow_le_pow_two_of_prefixGood {D₀ : ℕ} {l : List ℕ}
    (hpg : PrefixGood D₀ l) (hl : l ≠ []) :
    3 ^ l.length ≤ 2 ^ D₀ * 2 ^ l.sum := by
  have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hl
  have hpg_last := hpg (l.length - 1) (by omega)
  rw [Nat.sub_add_cancel hlen_pos, List.take_length] at hpg_last
  have h81 : 3 ^ 4 ≤ 2 ^ 7 := by decide
  have hpow4 : (3 ^ l.length) ^ 4 ≤ (2 ^ (D₀ + l.sum)) ^ 4 := by
    calc (3 ^ l.length) ^ 4 = (3 ^ 4) ^ l.length := by rw [← pow_mul, ← pow_mul, mul_comm l.length 4]
      _ ≤ (2 ^ 7) ^ l.length := Nat.pow_le_pow_left h81 _
      _ = 2 ^ (7 * l.length) := by rw [← pow_mul]
      _ ≤ 2 ^ (4 * (D₀ + l.sum)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ (D₀ + l.sum)) ^ 4 := by rw [← pow_mul, mul_comm]
  have hle : 3 ^ l.length ≤ 2 ^ (D₀ + l.sum) :=
    (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp hpow4
  simpa [pow_add] using hle

private def nBackOf (z_mid m' : ℕ) (l₂ : List ℕ) : ℕ :=
  (2 ^ l₂.sum * z_mid - syracIterScaledNat l₂.sum l₂) / 3 ^ m'

private theorem early_clearance_and_inv_approx {B z m' n : ℕ} {l₁ l₂ : List ℕ}
    (hL : 2 ^ 32 ≤ Nat.log 2 B) (hcv : CoarseValid B z l₁)
    (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max (Nat.log 2 B))
    (hfg : FineTupleGood (Nat.log 2 B) m' l₂)
    (hn_pos : 1 ≤ n) (_hn_odd : n % 2 = 1)
    (hn_tup : (syracuseValTuple m' n).reverse = l₂)
    (hn_iter : iterSyracuse m' n = zMidOf (Nat.log 2 B) z l₁) :
    (∀ s < m', B < iterSyracuse s n) ∧
      passOpt B n = some z ∧
      2 ^ l₂.sum * zMidOf (Nat.log 2 B) z l₁ ≤ 2 * 3 ^ m' * n ∧
      3 ^ m' * n ≤ 2 ^ l₂.sum * zMidOf (Nat.log 2 B) z l₁ ∧
      0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (zMidOf (Nat.log 2 B) z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ∧
      (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (zMidOf (Nat.log 2 B) z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤
        (1 / 2 : ℝ) ^ (90 * tt_log (Nat.log 2 B)) * (n : ℝ)⁻¹ := by
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set z_mid : ℕ := zMidOf L z l₁
  have hzp := coarseValid_zMid_props hL hcv
  dsimp only at hzp
  have hzmid_big : 2 ^ (2 * tD0 L + 14) * B ≤ z_mid := hzp.2.2.2.2.2.1
  have hzmid_pos : 1 ≤ z_mid := hzp.1
  have hB_pos : 1 ≤ B := by
    have : B ≠ 0 := by intro h0; subst h0; exact absurd hL (by decide)
    omega
  have hM_le_L : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  have hL_pow : L + 2 < 2 ^ tt_log L := by
    dsimp [tt_log]
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L + 2)
    have h4 : 2 ^ (Nat.log 2 (L + 2) + 1) ≤ 2 ^ (Nat.log 2 (L + 2) + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have htt_ge34 : 34 ≤ tt_log L := tt_log_ge_34 hL
  have hm_pow : m' * 2 ^ tD0 L ≤ 2 ^ (tD0 L + tt_log L) := by
    calc m' * 2 ^ tD0 L ≤ L * 2 ^ tD0 L := Nat.mul_le_mul_right _ (le_trans hm_hi hM_le_L)
      _ ≤ 2 ^ tt_log L * 2 ^ tD0 L := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (tD0 L + tt_log L) := by rw [add_comm, pow_add]
  have hu_step : ∀ u : ℕ, 1 ≤ u → u ≤ m' →
      let l_u := l₂.take u
      l_u.length = u ∧ PrefixGood (tD0 L) l_u ∧
        syracIterScaledNat l_u.sum l_u ≤ u * 2 ^ tD0 L * 2 ^ l_u.sum ∧
        3 ^ u ≤ 2 ^ tD0 L * 2 ^ l_u.sum := by
    intro u hu1 hum
    have hlu_len : (l₂.take u).length = u := List.length_take_of_le (by rw [hfg.1]; exact hum)
    have hpg_u : PrefixGood (tD0 L) (l₂.take u) := prefixGood_take hfg.2.2.2.1
    have hsc_u := syracIterScaledNat_le_of_prefixGood hpg_u
    rw [hlu_len] at hsc_u
    have hne : l₂.take u ≠ [] := by
      intro h0; rw [h0] at hlu_len; simp at hlu_len; omega
    have h3u := pow_le_pow_two_of_prefixGood hpg_u hne
    rw [hlu_len] at h3u
    exact ⟨hlu_len, hpg_u, hsc_u, h3u⟩
  have hclear : ∀ s < m', B < iterSyracuse s n := by
    intro s hs
    let u := m' - s
    have hu1 : 1 ≤ u := by omega
    have hum : u ≤ m' := by omega
    have hs_add : s + u = m' := by omega
    have hus := hu_step u hu1 hum
    dsimp only at hus
    have hiter_u : iterSyracuse u (iterSyracuse s n) = z_mid := by
      rw [← iterSyracuse_add, hs_add, hn_iter]
    have htup_u : (syracuseValTuple u (iterSyracuse s n)).reverse = l₂.take u := by
      rw [syracuseValTuple_reverse_sub_take, hs_add, hn_tup]
    have hfwd := forward_syracuse_scaled_eq u (iterSyracuse s n)
    have hsum_u : sumSyracuseVal u (iterSyracuse s n) = (l₂.take u).sum := by
      rw [← syracuseValTuple_sum, ← List.sum_reverse, htup_u]
    rw [hiter_u, htup_u, hsum_u] at hfwd
    have h2sc : 2 * syracIterScaledNat (l₂.take u).sum (l₂.take u) ≤ 2 ^ (l₂.take u).sum * z_mid := by
      have hu2 : 2 * u * 2 ^ tD0 L ≤ z_mid := by
        have h1 : 2 * u * 2 ^ tD0 L ≤ 2 * (m' * 2 ^ tD0 L) := by
          calc 2 * u * 2 ^ tD0 L = 2 * (u * 2 ^ tD0 L) := by ring
            _ ≤ 2 * (m' * 2 ^ tD0 L) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hum)
        have h2 : 2 * 2 ^ (tD0 L + tt_log L) ≤ 2 ^ (2 * tD0 L + 14) := by
          rw [← pow_succ']
          refine Nat.pow_le_pow_right (by decide) ?_
          dsimp [tD0]; omega
        calc 2 * u * 2 ^ tD0 L ≤ 2 * (m' * 2 ^ tD0 L) := h1
          _ ≤ 2 * 2 ^ (tD0 L + tt_log L) := Nat.mul_le_mul_left 2 hm_pow
          _ ≤ 2 ^ (2 * tD0 L + 14) := h2
          _ ≤ 2 ^ (2 * tD0 L + 14) * B := Nat.le_mul_of_pos_right _ hB_pos
          _ ≤ z_mid := hzmid_big
      calc 2 * syracIterScaledNat (l₂.take u).sum (l₂.take u)
          ≤ 2 * (u * 2 ^ tD0 L * 2 ^ (l₂.take u).sum) := Nat.mul_le_mul_left 2 hus.2.2.1
        _ = (2 * u * 2 ^ tD0 L) * 2 ^ (l₂.take u).sum := by ring
        _ ≤ z_mid * 2 ^ (l₂.take u).sum := Nat.mul_le_mul_right _ hu2
        _ = 2 ^ (l₂.take u).sum * z_mid := by ring
    have h3uy : 2 ^ (l₂.take u).sum * z_mid ≤ 2 * 3 ^ u * iterSyracuse s n := by
      have hsc_le : syracIterScaledNat (l₂.take u).sum (l₂.take u) ≤ 3 ^ u * iterSyracuse s n := by
        have h' : 2 * syracIterScaledNat (l₂.take u).sum (l₂.take u) ≤
            3 ^ u * iterSyracuse s n + syracIterScaledNat (l₂.take u).sum (l₂.take u) := by
          simpa [hfwd] using h2sc
        rw [two_mul] at h'; exact Nat.le_of_add_le_add_right h'
      calc 2 ^ (l₂.take u).sum * z_mid = 3 ^ u * iterSyracuse s n + syracIterScaledNat (l₂.take u).sum (l₂.take u) := hfwd
        _ ≤ 3 ^ u * iterSyracuse s n + 3 ^ u * iterSyracuse s n := Nat.add_le_add_left hsc_le _
        _ = 2 * 3 ^ u * iterSyracuse s n := by ring
    have hlt_B : 2 * 3 ^ u * B < 2 ^ (l₂.take u).sum * z_mid := by
      have h2t : 2 ^ (tD0 L + 1) < 2 ^ (2 * tD0 L + 14) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      calc 2 * 3 ^ u * B ≤ 2 * (2 ^ tD0 L * 2 ^ (l₂.take u).sum) * B :=
            Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 hus.2.2.2)
        _ = 2 ^ (tD0 L + 1) * B * 2 ^ (l₂.take u).sum := by rw [pow_succ']; ring
        _ < 2 ^ (2 * tD0 L + 14) * B * 2 ^ (l₂.take u).sum :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h2t hB_pos) (Nat.pow_pos (by decide))
        _ ≤ z_mid * 2 ^ (l₂.take u).sum := Nat.mul_le_mul_right _ hzmid_big
        _ = 2 ^ (l₂.take u).sum * z_mid := by ring
    have hmul_lt : 2 * 3 ^ u * B < 2 * 3 ^ u * iterSyracuse s n := lt_of_lt_of_le hlt_B h3uy
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hpass : passOpt B n = some z := by
    refine passOpt_eq_some_of_first (t := m' + k_c) ?_ hcv.2.1 ?_
    · rw [iterSyracuse_add, hn_iter, hzp.2.2.2.1]
    · intro s hs
      by_cases hsm : s < m'
      · exact hclear s hsm
      · have hjm : s - m' < k_c := by omega
        have hadd_s : m' + (s - m') = s := by omega
        rw [← hadd_s, iterSyracuse_add, hn_iter]
        exact hcv.2.2.2.2.2.2 (s - m') hjm
  have hfwd0 := forward_syracuse_scaled_eq m' n
  have hsum0 : sumSyracuseVal m' n = l₂.sum := by
    rw [← syracuseValTuple_sum, ← List.sum_reverse, hn_tup]
  rw [hn_iter, hn_tup, hsum0] at hfwd0
  have hum0 := hu_step m' hm_lo le_rfl
  dsimp only at hum0
  rw [List.take_of_length_le (by rw [hfg.1])] at hum0
  have h2sc0 : 2 * syracIterScaledNat l₂.sum l₂ ≤ 2 ^ l₂.sum * z_mid := by
    have hm2 : 2 * m' * 2 ^ tD0 L ≤ z_mid := by
      have h2 : 2 * 2 ^ (tD0 L + tt_log L) ≤ 2 ^ (2 * tD0 L + 14) := by
        rw [← pow_succ']; refine Nat.pow_le_pow_right (by decide) ?_; dsimp [tD0]; omega
      calc 2 * m' * 2 ^ tD0 L = 2 * (m' * 2 ^ tD0 L) := by ring
        _ ≤ 2 * 2 ^ (tD0 L + tt_log L) := Nat.mul_le_mul_left 2 hm_pow
        _ ≤ 2 ^ (2 * tD0 L + 14) := h2
        _ ≤ 2 ^ (2 * tD0 L + 14) * B := Nat.le_mul_of_pos_right _ hB_pos
        _ ≤ z_mid := hzmid_big
    calc 2 * syracIterScaledNat l₂.sum l₂ ≤ 2 * (m' * 2 ^ tD0 L * 2 ^ l₂.sum) := Nat.mul_le_mul_left 2 hum0.2.2.1
      _ = (2 * m' * 2 ^ tD0 L) * 2 ^ l₂.sum := by ring
      _ ≤ z_mid * 2 ^ l₂.sum := Nat.mul_le_mul_right _ hm2
      _ = 2 ^ l₂.sum * z_mid := by ring
  have h2zm0 : 2 ^ l₂.sum * z_mid ≤ 2 * 3 ^ m' * n := by
    have hsc_le : syracIterScaledNat l₂.sum l₂ ≤ 3 ^ m' * n := by
      have h' : 2 * syracIterScaledNat l₂.sum l₂ ≤ 3 ^ m' * n + syracIterScaledNat l₂.sum l₂ := by
        simpa [hfwd0] using h2sc0
      rw [two_mul] at h'; exact Nat.le_of_add_le_add_right h'
    calc 2 ^ l₂.sum * z_mid = 3 ^ m' * n + syracIterScaledNat l₂.sum l₂ := hfwd0
      _ ≤ 3 ^ m' * n + 3 ^ m' * n := Nat.add_le_add_left hsc_le _
      _ = 2 * 3 ^ m' * n := by ring
  have h3mn0 : 3 ^ m' * n ≤ 2 ^ l₂.sum * z_mid := by
    rw [hfwd0]; exact Nat.le_add_right _ _
  have hz_r_pos : (0 : ℝ) < (z_mid : ℝ) := Nat.cast_pos.mpr hzmid_pos
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ l₂.sum := by positivity
  have hdiff_eq : (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum =
      ((syracIterScaledNat l₂.sum l₂ : ℝ) / ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ))) * (n : ℝ)⁻¹ := by
    have hfwd_r : (2 : ℝ) ^ l₂.sum * (z_mid : ℝ) = (3 : ℝ) ^ m' * (n : ℝ) + (syracIterScaledNat l₂.sum l₂ : ℝ) := by
      exact_mod_cast hfwd0
    rw [one_div, inv_pow]
    field_simp [hn_r_pos.ne', hz_r_pos.ne', h2s_pos.ne']
    linarith [hfwd_r]
  have h0_le : 0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum := by
    rw [hdiff_eq]; positivity
  have h_err_le : (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤
      (1 / 2 : ℝ) ^ (90 * tt_log L) * (n : ℝ)⁻¹ := by
    rw [hdiff_eq]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hrat_nat : m' * 2 ^ tD0 L * 2 ^ (90 * tt_log L) ≤ z_mid := by
      have hexp90 : tD0 L + tt_log L + 90 * tt_log L ≤ 2 * tD0 L + 14 := by
        dsimp [tD0]; omega
      calc m' * 2 ^ tD0 L * 2 ^ (90 * tt_log L)
          ≤ 2 ^ (tD0 L + tt_log L) * 2 ^ (90 * tt_log L) := Nat.mul_le_mul_right _ hm_pow
        _ = 2 ^ (tD0 L + tt_log L + 90 * tt_log L) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (2 * tD0 L + 14) := Nat.pow_le_pow_right (by decide) hexp90
        _ ≤ 2 ^ (2 * tD0 L + 14) * B := Nat.le_mul_of_pos_right _ hB_pos
        _ ≤ z_mid := hzmid_big
    have hsc_r : (syracIterScaledNat l₂.sum l₂ : ℝ) ≤ (m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ l₂.sum := by
      exact_mod_cast hum0.2.2.1
    have hrat_r : (m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ (90 * tt_log L) ≤ (z_mid : ℝ) := by
      exact_mod_cast hrat_nat
    have hcancel : (1 / 2 : ℝ) ^ (90 * tt_log L) * (2 : ℝ) ^ (90 * tt_log L) = 1 := by
      rw [← mul_pow]; norm_num
    rw [div_le_iff₀ (mul_pos h2s_pos hz_r_pos)]
    calc (syracIterScaledNat l₂.sum l₂ : ℝ)
        ≤ (m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ l₂.sum := hsc_r
      _ = ((1 / 2 : ℝ) ^ (90 * tt_log L) * (2 : ℝ) ^ (90 * tt_log L)) *
            ((m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ l₂.sum) := by rw [hcancel, one_mul]
      _ = (1 / 2 : ℝ) ^ (90 * tt_log L) * ((2 : ℝ) ^ l₂.sum * ((m' : ℝ) * (2 : ℝ) ^ tD0 L * (2 : ℝ) ^ (90 * tt_log L))) := by
          ring
      _ ≤ (1 / 2 : ℝ) ^ (90 * tt_log L) * ((2 : ℝ) ^ l₂.sum * (z_mid : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat_r h2s_pos.le) (by positivity)
  exact ⟨hclear, hpass, h2zm0, h3mn0, h0_le, h_err_le⟩

private def InteriorSteps (a b z_mid L : ℕ) : Finset ℕ :=
  (Finset.Icc (tk_coarse L + 1) (tM_max L - tk_coarse L)).filter
    (fun m' => 3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 2 ^ (2 * m') * z_mid ∧
      2 ^ (2 * m' + tDelta_S L) * z_mid < 3 ^ m' * b)

private theorem nat_two_sq_pow_le (m : ℕ) :
    (2 ^ (2 * m)) ^ 2 ≤ (3 ^ m) ^ 2 * 2 ^ m := by
  have h16 : (2 ^ 4 : ℕ) ≤ 3 ^ 2 * 2 := by decide
  calc (2 ^ (2 * m)) ^ 2 = (2 ^ 4) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm (2 * m) 2]; ring_nf
    _ ≤ (3 ^ 2 * 2) ^ m := Nat.pow_le_pow_left h16 m
    _ = (3 ^ m) ^ 2 * 2 ^ m := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]

private theorem nat_three_pow_five_mul_le (m : ℕ) :
    (3 ^ m) ^ 5 * 2 ^ (2 * m) ≤ (2 ^ (2 * m)) ^ 5 := by
  have h972 : (3 ^ 5 * 2 ^ 2 : ℕ) ≤ 2 ^ 10 := by decide
  calc (3 ^ m) ^ 5 * 2 ^ (2 * m)
      = (3 ^ 5) ^ m * (2 ^ 2) ^ m := by rw [← pow_mul (3 : ℕ) m 5, ← pow_mul (3 : ℕ) 5 m, ← pow_mul (2 : ℕ) 2 m, mul_comm 5 m]
    _ = (3 ^ 5 * 2 ^ 2) ^ m := (mul_pow _ _ m).symm
    _ ≤ (2 ^ 10) ^ m := Nat.pow_le_pow_left h972 m
    _ = (2 ^ (2 * m)) ^ 5 := by rw [← pow_mul, ← pow_mul]; congr 1; omega

private theorem interiorSteps_range_auto {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    {z m' : ℕ} {l₁ : List ℕ} (hcv : CoarseValid ⌊x⌋₊ z l₁)
    (hlo : 3 ^ m' * 2 ^ (tDelta_S (Nat.log 2 ⌊x⌋₊) + 1) * ⌈Y⌉₊ ≤
      2 ^ (2 * m') * zMidOf (Nat.log 2 ⌊x⌋₊) z l₁)
    (hhi : 2 ^ (2 * m' + tDelta_S (Nat.log 2 ⌊x⌋₊)) * zMidOf (Nat.log 2 ⌊x⌋₊) z l₁ <
      3 ^ m' * ⌈Y ^ α_stab⌉₊) :
    tk_coarse (Nat.log 2 ⌊x⌋₊) + 1 ≤ m' ∧ m' ≤ tM_max (Nat.log 2 ⌊x⌋₊) - tk_coarse (Nat.log 2 ⌊x⌋₊) := by
  set B : ℕ := ⌊x⌋₊
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set M : ℕ := tM_max L
  set a : ℕ := ⌈Y⌉₊
  set b : ℕ := ⌈Y ^ α_stab⌉₊
  set z_mid : ℕ := zMidOf L z l₁
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  dsimp only at hf
  have hL : 2 ^ 32 ≤ L := hf.1
  have hB : 2 ^ 32 ≤ B := hf.2.1
  have hB_pos : 1 ≤ B := by omega
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hB_lt : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
  have hzp := coarseValid_zMid_props hL hcv
  dsimp only at hzp
  have hcg := hcv.2.2.2.2.1
  have hΔS := tDelta_S_le_div_50 hL
  have hΔ1 := tDelta_1_le_div_800 hL
  have hk_le : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
  have hM_ge : 10 * L ≤ 33 * M + 320 := by
    dsimp [M, tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
  have hzmid_hi_sq : z_mid ^ 2 ≤ 2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2 := by
    have h3z : (3 ^ k_c * z_mid) ^ 2 ≤ (2 ^ (2 * k_c + tDelta_1 L) * B) ^ 2 := by
      have h1 : 3 ^ k_c * z_mid ≤ 2 ^ l₁.sum * z := by
        dsimp only [z_mid, k_c]
        exact le_trans (Nat.le_add_right _ _) hzp.2.2.2.2.1.le
      have h2 : 2 ^ l₁.sum * z ≤ 2 ^ (2 * k_c + tDelta_1 L) * B :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hcg.2.2.2.2.2) hcv.2.1
      exact Nat.pow_le_pow_left (le_trans h1 h2) 2
    have h2sq := nat_two_sq_pow_le k_c
    have hpow_z : (3 ^ k_c) ^ 2 * z_mid ^ 2 ≤ (3 ^ k_c) ^ 2 * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2) := by
      calc (3 ^ k_c) ^ 2 * z_mid ^ 2 = (3 ^ k_c * z_mid) ^ 2 := (mul_pow _ _ 2).symm
        _ ≤ (2 ^ (2 * k_c + tDelta_1 L) * B) ^ 2 := h3z
        _ = (2 ^ (2 * k_c)) ^ 2 * 2 ^ (2 * tDelta_1 L) * B ^ 2 := by
            rw [mul_pow, pow_add, mul_pow, ← pow_mul 2 (tDelta_1 L) 2, mul_comm (tDelta_1 L) 2]
        _ ≤ ((3 ^ k_c) ^ 2 * 2 ^ k_c) * 2 ^ (2 * tDelta_1 L) * B ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2sq)
        _ ≤ ((3 ^ k_c) ^ 2 * 2 ^ (k_c + 1)) * 2 ^ (2 * tDelta_1 L) * B ^ 2 := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
        _ = (3 ^ k_c) ^ 2 * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2) := by
            rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hpow_z (pow_pos (pow_pos (by decide) _) 2)
  have ha_sq_ge : 2 ^ (L / 50) * B ^ 2 ≤ a ^ 2 := by
    have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
      dsimp [X₀_stab]
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hx_pos : 0 < x := by linarith
    have hx_ge : (2 : ℝ) ^ (L : ℝ) ≤ x := by
      rw [Real.rpow_natCast]
      exact le_trans (by exact_mod_cast h2L) (Nat.floor_le hx_pos.le)
    have ha_r : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) ≤ (a : ℝ) := by
      have h1 : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab := by
        dsimp [α_stab]; rw [Real.rpow_mul (by norm_num)]
      have hx_pos : (0 : ℝ) ≤ x := by positivity
      calc (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab := h1
        _ ≤ x ^ α_stab := Real.rpow_le_rpow (by positivity) hx_ge (by norm_num [α_stab])
        _ ≤ Y := hY_lo
        _ ≤ (a : ℝ) := Nat.le_ceil Y
    have ha_sq_r : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by
      have hB_r : (B : ℝ) ≤ (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast hB_lt.le
      have hL50 : ((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) * (51 / 50)) := by
        have h1 : ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) / 50 := by
          have : 50 * (L / 50) ≤ L := Nat.mul_div_le L 50
          have : (50 : ℝ) * ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
          linarith
        have hL_ge_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        push_cast; linarith
      calc (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2
          ≤ (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * ((2 : ℝ) ^ ((L + 1 : ℕ) : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_r 2) (by positivity)
        _ = (2 : ℝ) ^ (((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; push_cast; ring
        _ ≤ (2 : ℝ) ^ (2 * ((L : ℝ) * (51 / 50))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hL50
        _ = ((2 : ℝ) ^ ((L : ℝ) * (51 / 50))) ^ 2 := by
            rw [mul_comm 2, Real.rpow_mul (by norm_num), show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast]
        _ ≤ (a : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ha_r 2
    rw [← Real.rpow_natCast] at ha_sq_r
    exact_mod_cast ha_sq_r
  have hm_lo_ge : k_c + 1 ≤ m' := by
    have hpow2 : (3 ^ m') ^ 2 * (2 ^ (L / 50) * B ^ 2) ≤ (3 ^ m') ^ 2 * (2 ^ m' * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2)) := by
      calc (3 ^ m') ^ 2 * (2 ^ (L / 50) * B ^ 2)
          ≤ (3 ^ m') ^ 2 * a ^ 2 := Nat.mul_le_mul_left _ ha_sq_ge
        _ ≤ (3 ^ m' * 2 ^ (tDelta_S L + 1) * a) ^ 2 := by
            rw [mul_pow, mul_pow, mul_comm ((3 ^ m') ^ 2) ((2 ^ (tDelta_S L + 1)) ^ 2)]
            exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
        _ ≤ (2 ^ (2 * m') * z_mid) ^ 2 := Nat.pow_le_pow_left hlo 2
        _ = (2 ^ (2 * m')) ^ 2 * z_mid ^ 2 := mul_pow _ _ 2
        _ ≤ ((3 ^ m') ^ 2 * 2 ^ m') * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2) :=
            Nat.mul_le_mul (nat_two_sq_pow_le m') hzmid_hi_sq
        _ = (3 ^ m') ^ 2 * (2 ^ m' * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2)) := by ring
    have hpow_B : 2 ^ (L / 50) * B ^ 2 ≤ 2 ^ (m' + (k_c + 1 + 2 * tDelta_1 L)) * B ^ 2 := by
      rw [← mul_assoc (2 ^ m'), ← pow_add] at hpow2
      exact Nat.le_of_mul_le_mul_left hpow2 (pow_pos (Nat.pow_pos (by decide : 0 < 3)) 2)
    have hpow_exp : 2 ^ (L / 50) ≤ 2 ^ (m' + (k_c + 1 + 2 * tDelta_1 L)) :=
      Nat.le_of_mul_le_mul_right hpow_B (pow_pos hB_pos 2)
    have hexp_le : L / 50 ≤ m' + (k_c + 1 + 2 * tDelta_1 L) :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_exp
    have hL50 : L ≤ 50 * (L / 50) + 49 := by
      have := Nat.lt_div_mul_add (by decide : 0 < 50) (a := L); omega
    omega
  have hm_hi_le : m' ≤ M - k_c := by
    have hb_5 : b ^ 5 ≤ 2 ^ (54 * L / 10 + 16) := by
      have hbp : (b : ℝ) ≤ (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1) := by
        calc (b : ℝ) ≤ 2 * Y ^ α_stab := hf.2.2.2.2.2.1
          _ ≤ 2 * (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ)) :=
              mul_le_mul_of_nonneg_left hf.2.2.2.2.2.2 (by norm_num)
          _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ)) := by norm_num
          _ = (2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1) := by
              rw [← Real.rpow_add (by norm_num)]; ring_nf
      have h5_exp : 5 * ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1) ≤ ((54 * L / 10 + 16 : ℕ) : ℝ) := by
        have hdiv10 : (54 * (L : ℝ)) / 10 ≤ ((54 * L / 10 : ℕ) : ℝ) + 1 := by
          have hlt10 := Nat.lt_div_mul_add (by decide : 0 < 10) (a := 54 * L)
          have : (54 * (L : ℝ)) < ((54 * L / 10 : ℕ) : ℝ) * 10 + 10 := by exact_mod_cast hlt10
          linarith
        have hL_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        push_cast; linarith
      have hb_5_r : (b : ℝ) ^ 5 ≤ (2 : ℝ) ^ ((54 * L / 10 + 16 : ℕ) : ℝ) := by
        calc (b : ℝ) ^ 5 ≤ ((2 : ℝ) ^ ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1)) ^ 5 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hbp 5
          _ = (2 : ℝ) ^ (5 * ((L + 1 : ℝ) * (1062 / 1000 : ℝ) + 1)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring
          _ ≤ (2 : ℝ) ^ ((54 * L / 10 + 16 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h5_exp
      rw [Real.rpow_natCast] at hb_5_r
      exact_mod_cast hb_5_r
    have hz_5 : 2 ^ (5 * L) ≤ z_mid ^ 5 := by
      have hBz : B ≤ z_mid := le_trans (Nat.le_mul_of_pos_left B (Nat.pow_pos (by decide))) hzp.2.2.2.2.2.1
      have hL_B : 2 ^ L ≤ z_mid := le_trans h2L hBz
      calc 2 ^ (5 * L) = (2 ^ L) ^ 5 := by rw [← pow_mul, mul_comm L 5]
        _ ≤ z_mid ^ 5 := Nat.pow_le_pow_left hL_B 5
    have hpow5 : (3 ^ m') ^ 5 * (2 ^ (2 * m') * z_mid ^ 5) < (3 ^ m') ^ 5 * b ^ 5 := by
      calc (3 ^ m') ^ 5 * (2 ^ (2 * m') * z_mid ^ 5)
          = ((3 ^ m') ^ 5 * 2 ^ (2 * m')) * z_mid ^ 5 := by ring
        _ ≤ (2 ^ (2 * m')) ^ 5 * z_mid ^ 5 := Nat.mul_le_mul_right _ (nat_three_pow_five_mul_le m')
        _ = (2 ^ (2 * m') * z_mid) ^ 5 := (mul_pow _ _ 5).symm
        _ ≤ (2 ^ (2 * m' + tDelta_S L) * z_mid) ^ 5 := by
            refine Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))) 5
        _ < (3 ^ m' * b) ^ 5 := Nat.pow_lt_pow_left hhi (by decide)
        _ = (3 ^ m') ^ 5 * b ^ 5 := mul_pow _ _ 5
    have hlt2 : 2 ^ (2 * m') * 2 ^ (5 * L) < 2 ^ (54 * L / 10 + 16) := by
      have h1 : 2 ^ (2 * m') * z_mid ^ 5 < b ^ 5 := Nat.lt_of_mul_lt_mul_left hpow5
      have h2 : 2 ^ (2 * m') * 2 ^ (5 * L) ≤ 2 ^ (2 * m') * z_mid ^ 5 := Nat.mul_le_mul_left _ hz_5
      exact lt_of_le_of_lt h2 (lt_of_lt_of_le h1 hb_5)
    rw [← pow_add] at hlt2
    have hexp_lt : 2 * m' + 5 * L < 54 * L / 10 + 16 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
    have hdiv54 : 10 * (54 * L / 10) ≤ 54 * L := Nat.mul_div_le (54 * L) 10
    omega
  exact ⟨hm_lo_ge, hm_hi_le⟩

private theorem two_hundred_mul_tDelta_S_le {L : ℕ} (hL : 2 ^ 32 ≤ L) :
    200 * tDelta_S L ≤ L := by
  have hlog := Nat.log_mono_right (b := 2) hL
  have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
  set r : ℕ := Nat.log 2 L
  have hr_ge : 32 ≤ r := by omega
  have hr_pow : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have htt_le : tt_log L ≤ r + 3 := by
    dsimp [tt_log]
    have hL2 : L + 2 < 2 ^ (r + 2) := by
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      have h2r : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
      omega
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2
    omega
  have hsq : tq_sqrt L * tq_sqrt L ≤ L := by dsimp [tq_sqrt]; exact Nat.sqrt_le L
  have hlin : (1600 * tt_log L) ≤ 2 ^ (r / 2) := by
    have hstep : ∀ k : ℕ, 1600 * (2 * (k + 16) + 4) ≤ 2 ^ (k + 16) := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ']
        omega
    calc 1600 * tt_log L ≤ 1600 * (2 * (r / 2) + 4) := by
          refine Nat.mul_le_mul_left 1600 ?_; omega
      _ = 1600 * (2 * ((r / 2 - 16) + 16) + 4) := by congr 2; omega
      _ ≤ 2 ^ ((r / 2 - 16) + 16) := hstep (r / 2 - 16)
      _ = 2 ^ (r / 2) := by congr 1; omega
  have hsq_step : (200 * tDelta_S L) * (200 * tDelta_S L) ≤ L * L := by
    dsimp [tDelta_S]
    have h2r : 2 ^ (r / 2) * 2 ^ (r / 2) ≤ L := by
      rw [← pow_add]
      exact le_trans (Nat.pow_le_pow_right (by decide) (by omega : r / 2 + r / 2 ≤ r)) hr_pow
    calc (200 * (8 * tt_log L * tq_sqrt L)) * (200 * (8 * tt_log L * tq_sqrt L))
        = (1600 * tt_log L * (1600 * tt_log L)) * (tq_sqrt L * tq_sqrt L) := by ring
      _ ≤ (2 ^ (r / 2) * 2 ^ (r / 2)) * L := Nat.mul_le_mul (Nat.mul_le_mul hlin hlin) hsq
      _ ≤ L * L := Nat.mul_le_mul_right L h2r
  exact (Nat.mul_self_le_mul_self_iff).mp hsq_step

private theorem interiorSteps_card_approx {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    {z : ℕ} {l₁ : List ℕ} (hcv : CoarseValid ⌊x⌋₊ z l₁) :
    |((InteriorSteps ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊ (zMidOf (Nat.log 2 ⌊x⌋₊) z l₁) (Nat.log 2 ⌊x⌋₊)).card : ℝ) -
        Real.log ((⌈Y ^ α_stab⌉₊ : ℝ) / (⌈Y⌉₊ : ℝ)) / Real.log (4 / 3)| ≤
      6 * (tDelta_S (Nat.log 2 ⌊x⌋₊) : ℝ) + 5 := by
  set B : ℕ := ⌊x⌋₊
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set M : ℕ := tM_max L
  set a : ℕ := ⌈Y⌉₊
  set b : ℕ := ⌈Y ^ α_stab⌉₊
  set z_mid : ℕ := zMidOf L z l₁
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  dsimp only at hf
  have hL : 2 ^ 32 ≤ L := hf.1
  have hB : 2 ^ 32 ≤ B := hf.2.1
  have hY2 : 2 ≤ Y := hf.2.2.1
  have hgap : a + 4 ≤ b := hf.2.2.2.1
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    have : (2 : ℝ) ≤ (a : ℝ) := le_trans hY2 (Nat.le_ceil Y); linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have hgap_r : (a : ℝ) + 4 ≤ (b : ℝ) := by exact_mod_cast hgap
    linarith
  have hzp := coarseValid_zMid_props hL hcv
  dsimp only at hzp
  have hz_pos : (0 : ℝ) < (z_mid : ℝ) := Nat.cast_pos.mpr hzp.1
  have h43_gt1 : (1 : ℝ) < (4 / 3 : ℝ) := by norm_num
  have hc43 : 0 < Real.log (4 / 3) := Real.log_pos h43_gt1
  have hlog2_le_343 : Real.log 2 ≤ 3 * Real.log (4 / 3) := by
    have h1 : (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 := by norm_num
    have hlog := Real.log_le_log (by norm_num) h1
    rwa [Real.log_pow] at hlog
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hB_lt : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
  have hcg := hcv.2.2.2.2.1
  have hΔ1 := tDelta_1_le_div_800 hL
  have hk_le : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
  have hzmid_hi_sq : z_mid ^ 2 ≤ 2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2 := by
    have h3z : (3 ^ k_c * z_mid) ^ 2 ≤ (2 ^ (2 * k_c + tDelta_1 L) * B) ^ 2 := by
      have h1 : 3 ^ k_c * z_mid ≤ 2 ^ l₁.sum * z := by
        dsimp only [z_mid, k_c]
        exact le_trans (Nat.le_add_right _ _) hzp.2.2.2.2.1.le
      have h2 : 2 ^ l₁.sum * z ≤ 2 ^ (2 * k_c + tDelta_1 L) * B :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hcg.2.2.2.2.2) hcv.2.1
      exact Nat.pow_le_pow_left (le_trans h1 h2) 2
    have h2sq := nat_two_sq_pow_le k_c
    have hpow_z : (3 ^ k_c) ^ 2 * z_mid ^ 2 ≤ (3 ^ k_c) ^ 2 * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2) := by
      calc (3 ^ k_c) ^ 2 * z_mid ^ 2 = (3 ^ k_c * z_mid) ^ 2 := (mul_pow _ _ 2).symm
        _ ≤ (2 ^ (2 * k_c + tDelta_1 L) * B) ^ 2 := h3z
        _ = (2 ^ (2 * k_c)) ^ 2 * 2 ^ (2 * tDelta_1 L) * B ^ 2 := by
            rw [mul_pow, pow_add, mul_pow, ← pow_mul 2 (tDelta_1 L) 2, mul_comm (tDelta_1 L) 2]
        _ ≤ ((3 ^ k_c) ^ 2 * 2 ^ k_c) * 2 ^ (2 * tDelta_1 L) * B ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2sq)
        _ ≤ ((3 ^ k_c) ^ 2 * 2 ^ (k_c + 1)) * 2 ^ (2 * tDelta_1 L) * B ^ 2 := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
        _ = (3 ^ k_c) ^ 2 * (2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2) := by
            rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hpow_z (pow_pos (pow_pos (by decide) _) 2)
  have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hx_ge_2L : (2 : ℝ) ^ (L : ℝ) ≤ x := by
    rw [Real.rpow_natCast]
    exact le_trans (by exact_mod_cast h2L) (Nat.floor_le hx_pos.le)
  have ha_sq_ge : 2 ^ (L / 50) * B ^ 2 ≤ a ^ 2 := by
    have ha_r : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) ≤ (a : ℝ) := by
      have h1 : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab := by
        dsimp [α_stab]; rw [Real.rpow_mul (by norm_num)]
      calc (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab := h1
        _ ≤ x ^ α_stab := Real.rpow_le_rpow (by positivity) hx_ge_2L (by norm_num [α_stab])
        _ ≤ Y := hY_lo
        _ ≤ (a : ℝ) := Nat.le_ceil Y
    have ha_sq_r : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by
      have hB_r : (B : ℝ) ≤ (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast hB_lt.le
      have hL50 : ((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) * (51 / 50)) := by
        have h1 : ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) / 50 := by
          have : 50 * (L / 50) ≤ L := Nat.mul_div_le L 50
          have : (50 : ℝ) * ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
          linarith
        have hL_ge_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        push_cast; linarith
      calc (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2
          ≤ (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * ((2 : ℝ) ^ ((L + 1 : ℕ) : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_r 2) (by positivity)
        _ = (2 : ℝ) ^ (((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; push_cast; ring
        _ ≤ (2 : ℝ) ^ (2 * ((L : ℝ) * (51 / 50))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hL50
        _ = ((2 : ℝ) ^ ((L : ℝ) * (51 / 50))) ^ 2 := by
            rw [mul_comm 2, Real.rpow_mul (by norm_num), show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast]
        _ ≤ (a : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ha_r 2
    rw [← Real.rpow_natCast] at ha_sq_r
    exact_mod_cast ha_sq_r
  have hzmid_le_a : z_mid ≤ a := by
    have hexp_le : k_c + 1 + 2 * tDelta_1 L ≤ L / 50 := by
      have hL50 : L ≤ 50 * (L / 50) + 49 := by
        have := Nat.lt_div_mul_add (by decide : 0 < 50) (a := L); omega
      omega
    have hsq_le : z_mid ^ 2 ≤ a ^ 2 := by
      calc z_mid ^ 2 ≤ 2 ^ (k_c + 1 + 2 * tDelta_1 L) * B ^ 2 := hzmid_hi_sq
        _ ≤ 2 ^ (L / 50) * B ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le)
        _ ≤ a ^ 2 := ha_sq_ge
    exact (Nat.mul_self_le_mul_self_iff).mp (by simpa [sq] using hsq_le)
  let lo_r : ℝ :=
    (Real.log ((a : ℝ) / (z_mid : ℝ)) + ((tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2) / Real.log (4 / 3)
  let hi_r : ℝ :=
    (Real.log ((b : ℝ) / (z_mid : ℝ)) - ((tDelta_S L : ℕ) : ℝ) * Real.log 2) / Real.log (4 / 3)
  have hpred_iff : ∀ m' : ℕ,
      (3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 2 ^ (2 * m') * z_mid ∧
        2 ^ (2 * m' + tDelta_S L) * z_mid < 3 ^ m' * b) ↔
      (lo_r ≤ (m' : ℝ) ∧ (m' : ℝ) < hi_r) := by
    intro m'
    have hpow43 : ((4 / 3 : ℝ) ^ m') = (2 : ℝ) ^ (2 * m') / (3 : ℝ) ^ m' := by
      calc ((4 / 3 : ℝ) ^ m') = (4 : ℝ) ^ m' / (3 : ℝ) ^ m' := div_pow 4 3 m'
        _ = ((2 : ℝ) ^ 2) ^ m' / (3 : ℝ) ^ m' := by norm_num
        _ = (2 : ℝ) ^ (2 * m') / (3 : ℝ) ^ m' := by rw [← pow_mul]
    have hlog43_eq : (m' : ℝ) * Real.log (4 / 3) = Real.log ((2 : ℝ) ^ (2 * m') / (3 : ℝ) ^ m') := by
      rw [← hpow43, Real.log_pow]
    have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m' := by positivity
    have hlo_iff :
        3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 2 ^ (2 * m') * z_mid ↔ lo_r ≤ (m' : ℝ) := by
      dsimp [lo_r]
      rw [div_le_iff₀ hc43, hlog43_eq]
      have h1 : Real.log ((a : ℝ) / (z_mid : ℝ)) + ((tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2 =
          Real.log ((2 : ℝ) ^ (tDelta_S L + 1) * (a : ℝ) / (z_mid : ℝ)) := by
        conv_rhs => rw [Real.log_div (by positivity) hz_pos.ne', Real.log_mul (by positivity) ha_pos.ne',
          Real.log_pow]
        rw [Real.log_div ha_pos.ne' hz_pos.ne']; ring
      rw [h1, Real.log_le_log_iff (by positivity) (by positivity)]
      rw [div_le_div_iff₀ hz_pos h3m_pos]
      constructor
      · intro hnat
        have hr : ((3 ^ m' * 2 ^ (tDelta_S L + 1) * a : ℕ) : ℝ) ≤ ((2 ^ (2 * m') * z_mid : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hr; linarith
      · intro hreal
        have hr : ((3 ^ m' * 2 ^ (tDelta_S L + 1) * a : ℕ) : ℝ) ≤ ((2 ^ (2 * m') * z_mid : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hr
    have hhi_iff :
        2 ^ (2 * m' + tDelta_S L) * z_mid < 3 ^ m' * b ↔ (m' : ℝ) < hi_r := by
      dsimp [hi_r]
      rw [lt_div_iff₀ hc43, hlog43_eq, lt_sub_iff_add_lt]
      have h1 : Real.log ((2 : ℝ) ^ (2 * m') / (3 : ℝ) ^ m') + ((tDelta_S L : ℕ) : ℝ) * Real.log 2 =
          Real.log ((2 : ℝ) ^ (2 * m' + tDelta_S L) / (3 : ℝ) ^ m') := by
        rw [Real.log_div (by positivity) h3m_pos.ne', Real.log_div (by positivity) h3m_pos.ne',
          Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring
      rw [h1, Real.log_lt_log_iff (by positivity) (div_pos hb_pos hz_pos)]
      rw [div_lt_div_iff₀ h3m_pos hz_pos]
      constructor
      · intro hnat
        have hr : ((2 ^ (2 * m' + tDelta_S L) * z_mid : ℕ) : ℝ) < ((3 ^ m' * b : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hr; linarith
      · intro hreal
        have hr : ((2 ^ (2 * m' + tDelta_S L) * z_mid : ℕ) : ℝ) < ((3 ^ m' * b : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hr
    exact and_congr hlo_iff hhi_iff
  have hhi_sub_lo :
      hi_r - lo_r = Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) -
        (((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2) / Real.log (4 / 3) := by
    have hba : Real.log ((b : ℝ) / (z_mid : ℝ)) - Real.log ((a : ℝ) / (z_mid : ℝ)) =
        Real.log ((b : ℝ) / (a : ℝ)) := by
      rw [Real.log_div hb_pos.ne' hz_pos.ne', Real.log_div ha_pos.ne' hz_pos.ne',
        Real.log_div hb_pos.ne' ha_pos.ne']; ring
    dsimp [hi_r, lo_r]
    rw [← sub_div]
    have hnum : (Real.log ((b : ℝ) / (z_mid : ℝ)) - ((tDelta_S L : ℕ) : ℝ) * Real.log 2) -
        (Real.log ((a : ℝ) / (z_mid : ℝ)) + ((tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2) =
        Real.log ((b : ℝ) / (a : ℝ)) - ((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast; linarith [hba]
    rw [hnum, sub_div]
  have hlo_ge0 : 0 ≤ lo_r := by
    have hza : (1 : ℝ) ≤ (a : ℝ) / (z_mid : ℝ) :=
      (one_le_div hz_pos).mpr (by exact_mod_cast hzmid_le_a)
    have hlog_nn : 0 ≤ Real.log ((a : ℝ) / (z_mid : ℝ)) := Real.log_nonneg hza
    have hlog2_nn : 0 ≤ ((tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
    dsimp [lo_r]
    exact div_nonneg (add_nonneg hlog_nn hlog2_nn) hc43.le
  have hlo_lt_hi : lo_r ≤ hi_r := by
    have h200 := two_hundred_mul_tDelta_S_le hL
    have hYa_div_Y : (Y ^ α_stab) / Y = Y ^ (α_stab - 1) := by
      have hY_pos : 0 < Y := by linarith
      rw [← Real.rpow_sub_one hY_pos.ne']
    have hba_ge : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) / 2 ≤ (b : ℝ) / (a : ℝ) := by
      have hY_rpow : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) ≤ Y ^ (α_stab - 1) := by
        have h1 : ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) * (1 / 50) := by
          have : 50 * (L / 50) ≤ L := Nat.mul_div_le L 50
          have : (50 : ℝ) * ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
          linarith
        calc (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * (1 / 50 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
          _ = ((2 : ℝ) ^ (L : ℝ)) ^ (α_stab - 1) := by
              rw [show α_stab - 1 = (1 / 50 : ℝ) by norm_num [α_stab], Real.rpow_mul (by norm_num)]
          _ ≤ x ^ (α_stab - 1) := Real.rpow_le_rpow (by positivity) hx_ge_2L (by norm_num [α_stab])
          _ ≤ Y ^ (α_stab - 1) := by
              have hx_le_Y : x ≤ Y := by
                calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
                  _ ≤ x ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
                  _ ≤ Y := hY_lo
              exact Real.rpow_le_rpow hx_pos.le hx_le_Y (by norm_num [α_stab])
      have hY_pos : 0 < Y := by linarith
      have ha_lt_2Y : (a : ℝ) ≤ 2 * Y := by
        have := Nat.ceil_lt_add_one hY_pos.le
        linarith
      calc (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) / 2 ≤ Y ^ (α_stab - 1) / 2 :=
            div_le_div_of_nonneg_right hY_rpow (by norm_num)
        _ = Y ^ α_stab / (2 * Y) := by rw [← hYa_div_Y]; ring
        _ ≤ (b : ℝ) / (a : ℝ) :=
            div_le_div₀ (by positivity) (Nat.le_ceil _) ha_pos ha_lt_2Y
    have hlog_ba : ((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
      have hpow_le : (2 : ℝ) ^ ((2 * tDelta_S L + 1 : ℕ) : ℝ) ≤ (b : ℝ) / (a : ℝ) := by
        have hexp : (2 * tDelta_S L + 1 : ℕ) + 1 ≤ L / 50 := by omega
        have hexp_r : ((2 * tDelta_S L + 1 : ℕ) : ℝ) + 1 ≤ ((L / 50 : ℕ) : ℝ) := by exact_mod_cast hexp
        calc (2 : ℝ) ^ ((2 * tDelta_S L + 1 : ℕ) : ℝ)
            = (2 : ℝ) ^ (((2 * tDelta_S L + 1 : ℕ) : ℝ) + 1) / 2 := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
          _ ≤ (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) / 2 :=
              div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_r) (by norm_num)
          _ ≤ (b : ℝ) / (a : ℝ) := hba_ge
      have hlog := Real.log_le_log (by positivity) hpow_le
      rwa [Real.log_rpow (by norm_num)] at hlog
    rw [← sub_nonneg, hhi_sub_lo, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr hlog_ba) hc43.le
  let n_lo : ℕ := Nat.ceil lo_r
  let n_hi : ℕ := Nat.ceil hi_r
  have hn_lo_le_hi : n_lo ≤ n_hi := Nat.ceil_mono hlo_lt_hi
  have hIco_eq : InteriorSteps a b z_mid L = Finset.Ico n_lo n_hi := by
    ext m'
    rw [InteriorSteps, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, hpred_iff m']
    constructor
    · rintro ⟨_, hlo, hhi⟩
      refine ⟨Nat.ceil_le.mpr hlo, ?_⟩
      by_contra hge
      have h1 : hi_r ≤ (m' : ℝ) := le_trans (Nat.le_ceil hi_r) (by exact_mod_cast (not_lt.mp hge))
      linarith
    · rintro ⟨hm_lo, hm_hi⟩
      have hlo : lo_r ≤ (m' : ℝ) := Nat.ceil_le.mp hm_lo
      have hhi : (m' : ℝ) < hi_r := by
        by_contra hge
        have hceil : n_hi ≤ m' := Nat.ceil_le.mpr (not_lt.mp hge)
        omega
      have hnat := (hpred_iff m').mpr ⟨hlo, hhi⟩
      have hrange := interiorSteps_range_auto hx hY_lo hY_hi hcv hnat.1 hnat.2
      exact ⟨⟨hrange.1, hrange.2⟩, hlo, hhi⟩
  rw [hIco_eq, Nat.card_Ico]
  have hcard_r : ((n_hi - n_lo : ℕ) : ℝ) = (n_hi : ℝ) - (n_lo : ℝ) := by
    rw [Nat.cast_sub hn_lo_le_hi]
  rw [hcard_r]
  have hlo_diff : lo_r ≤ (n_lo : ℝ) ∧ (n_lo : ℝ) < lo_r + 1 :=
    ⟨Nat.le_ceil lo_r, Nat.ceil_lt_add_one hlo_ge0⟩
  have hhi_diff : hi_r ≤ (n_hi : ℝ) ∧ (n_hi : ℝ) < hi_r + 1 :=
    ⟨Nat.le_ceil hi_r, Nat.ceil_lt_add_one (le_trans hlo_ge0 hlo_lt_hi)⟩
  have hdiff1 : |((n_hi : ℝ) - (n_lo : ℝ)) - (hi_r - lo_r)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hdiff2 : |(hi_r - lo_r) - Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3)| ≤
      6 * (tDelta_S L : ℝ) + 3 := by
    rw [hhi_sub_lo, sub_sub_cancel_left, abs_neg]
    have hnn : 0 ≤ (((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2) / Real.log (4 / 3) := by positivity
    rw [abs_of_nonneg hnn, div_le_iff₀ hc43]
    calc ((2 * tDelta_S L + 1 : ℕ) : ℝ) * Real.log 2
        ≤ ((2 * tDelta_S L + 1 : ℕ) : ℝ) * (3 * Real.log (4 / 3)) :=
          mul_le_mul_of_nonneg_left hlog2_le_343 (Nat.cast_nonneg _)
      _ = (6 * (tDelta_S L : ℝ) + 3) * Real.log (4 / 3) := by push_cast; ring
  have htri := abs_add_le (((n_hi : ℝ) - (n_lo : ℝ)) - (hi_r - lo_r))
    ((hi_r - lo_r) - Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3))
  have hsum_eq : (((n_hi : ℝ) - (n_lo : ℝ)) - (hi_r - lo_r)) +
      ((hi_r - lo_r) - Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3)) =
      ((n_hi : ℝ) - (n_lo : ℝ)) - Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) := by ring
  rw [hsum_eq] at htri
  linarith

private theorem boundary_strips_weight_le {a b W : ℕ} (ha : 1 ≤ a) (_hab : a + 4 ≤ b) :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ (n < 2 ^ W * a ∨ b ≤ 2 ^ W * n)), (n : ℝ)⁻¹ ≤
      2 * (W : ℝ) + 5 := by
  let S1 := Finset.Ico a (min b (2 ^ W * a))
  let S2 := Finset.Ico (max a (b / 2 ^ W)) b
  have hsub : (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ (n < 2 ^ W * a ∨ b ≤ 2 ^ W * n)) ⊆ S1 ∪ S2 := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ico, _, hlt | hge⟩
    · rw [Finset.mem_Ico] at hn_ico
      exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hn_ico.1, lt_min hn_ico.2 hlt⟩)
    · rw [Finset.mem_Ico] at hn_ico
      have hdiv : b / 2 ^ W ≤ n :=
        (Nat.div_le_iff_le_mul_add_pred (Nat.pow_pos (by decide : 0 < 2))).mpr (by omega)
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨max_le hn_ico.1 hdiv, hn_ico.2⟩)
  have hS1 : ∑ n ∈ S1, (n : ℝ)⁻¹ ≤ (W : ℝ) + 2 := by
    by_cases h1 : a ≤ min b (2 ^ W * a)
    · have hsum := sum_Ico_inv_le_log_add ha h1
      have hmin_pos : (0 : ℝ) < ((min b (2 ^ W * a) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog : Real.log (((min b (2 ^ W * a) : ℕ) : ℝ) / (a : ℝ)) ≤ (W : ℝ) := by
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
        have hmin_le : ((min b (2 ^ W * a) : ℕ) : ℝ) ≤ (2 : ℝ) ^ W * (a : ℝ) := by
          calc ((min b (2 ^ W * a) : ℕ) : ℝ) ≤ ((2 ^ W * a : ℕ) : ℝ) := by exact_mod_cast min_le_right b (2 ^ W * a)
            _ = (2 : ℝ) ^ W * (a : ℝ) := by push_cast; rfl
        have hdiv_le : ((min b (2 ^ W * a) : ℕ) : ℝ) / (a : ℝ) ≤ (2 : ℝ) ^ W := by
          rw [div_le_iff₀ ha_pos]; exact hmin_le
        have hl2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        calc Real.log (((min b (2 ^ W * a) : ℕ) : ℝ) / (a : ℝ)) ≤ Real.log ((2 : ℝ) ^ W) :=
              Real.log_le_log (div_pos hmin_pos ha_pos) hdiv_le
          _ = (W : ℝ) * Real.log 2 := Real.log_pow 2 W
          _ ≤ (W : ℝ) * 1 := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
          _ = (W : ℝ) := mul_one _
      have ha1 : (a : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast ha)
      linarith
    · have hS1_empty : S1 = ∅ := Finset.Ico_eq_empty_of_le (le_of_not_ge h1)
      rw [hS1_empty, Finset.sum_empty]
      linarith [show (0 : ℝ) ≤ (W : ℝ) by positivity]
  have hS2 : ∑ n ∈ S2, (n : ℝ)⁻¹ ≤ (W : ℝ) + 3 := by
    let c₀ := max a (b / 2 ^ W)
    by_cases h2 : c₀ ≤ b
    · have hc₀_ge1 : 1 ≤ c₀ := le_trans ha (le_max_left _ _)
      have hsum := sum_Ico_inv_le_log_add hc₀_ge1 h2
      have hdiv_le : (b : ℝ) / (c₀ : ℝ) ≤ (2 : ℝ) ^ (W + 1) := by
        have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := Nat.cast_pos.mpr hc₀_ge1
        have hdiv_lt : (b : ℝ) < (2 : ℝ) ^ W * ((c₀ : ℝ) + 1) := by
          have h1 : b < 2 ^ W * (b / 2 ^ W + 1) :=
            Nat.lt_mul_div_succ b (Nat.pow_pos (by decide))
          have h2' : b / 2 ^ W ≤ c₀ := le_max_right _ _
          have hnat : b < 2 ^ W * (c₀ + 1) := lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (by omega))
          exact_mod_cast hnat
        have h2c : (c₀ : ℝ) + 1 ≤ 2 * (c₀ : ℝ) := by
          have hc_r : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc₀_ge1
          linarith
        rw [div_le_iff₀ hc₀_pos]
        calc (b : ℝ) ≤ (2 : ℝ) ^ W * ((c₀ : ℝ) + 1) := hdiv_lt.le
          _ ≤ (2 : ℝ) ^ W * (2 * (c₀ : ℝ)) := mul_le_mul_of_nonneg_left h2c (by positivity)
          _ = (2 : ℝ) ^ (W + 1) * (c₀ : ℝ) := by rw [pow_succ']; ring
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hlog : Real.log ((b : ℝ) / (c₀ : ℝ)) ≤ (W : ℝ) + 1 := by
        have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := Nat.cast_pos.mpr hc₀_ge1
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
        calc Real.log ((b : ℝ) / (c₀ : ℝ)) ≤ Real.log ((2 : ℝ) ^ (W + 1)) :=
              Real.log_le_log (div_pos hb_pos hc₀_pos) hdiv_le
          _ = ((W + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (W + 1)
          _ ≤ ((W + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
          _ = (W : ℝ) + 1 := by push_cast; ring
      have hc1 : (c₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hc₀_ge1)
      linarith
    · have hS2_empty : S2 = ∅ := Finset.Ico_eq_empty_of_le (le_of_not_ge h2)
      rw [hS2_empty, Finset.sum_empty]
      linarith [show (0 : ℝ) ≤ (W : ℝ) by positivity]
  calc ∑ n ∈ (Finset.Ico a b).filter (fun n => n % 2 = 1 ∧ (n < 2 ^ W * a ∨ b ≤ 2 ^ W * n)), (n : ℝ)⁻¹
      ≤ ∑ n ∈ S1 ∪ S2, (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ ∑ n ∈ S1, (n : ℝ)⁻¹ + ∑ n ∈ S2, (n : ℝ)⁻¹ := by
        have := Finset.sum_union_inter (f := fun n : ℕ => (n : ℝ)⁻¹) (s₁ := S1) (s₂ := S2)
        have hinter : 0 ≤ ∑ n ∈ S1 ∩ S2, (n : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
        linarith
    _ ≤ ((W : ℝ) + 2) + ((W : ℝ) + 3) := add_le_add hS1 hS2
    _ = 2 * (W : ℝ) + 5 := by ring

private theorem iterSyracuse_odd_local (k x : ℕ) (hx : x % 2 = 1) : iterSyracuse k x % 2 = 1 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (syracuseStep x) (syracuseStep_odd x)

private theorem passOpt_eq_some_find {B n z : ℕ} (h : passOpt B n = some z) :
    ∃ hex : ∃ t, iterSyracuse t n ≤ B,
      iterSyracuse (Nat.find hex) n = z ∧ z ≤ B ∧
      ∀ s < Nat.find hex, B < iterSyracuse s n := by
  classical
  have hex : ∃ t, iterSyracuse t n ≤ B := by
    by_contra hnot
    have hnone := (passOpt_eq_none_iff B n).mpr hnot
    rw [hnone] at h; cases h
  refine ⟨hex, ?_, passOpt_some_le h, fun s hs => ?_⟩
  · unfold passOpt at h
    simp only [hex, ↓reduceDIte, Option.some.injEq] at h
    exact h
  · exact not_le.mp (Nat.find_min hex hs)

private theorem oddShell_mem_of_lt {Y α : ℝ} {n : ℕ}
    (ha : ⌈Y⌉₊ ≤ n) (hb : n < ⌈Y ^ α⌉₊) (hodd : n % 2 = 1) :
    n ∈ oddShell Y α := by
  unfold oddShell
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha, hb⟩, hodd⟩

private theorem fineTupleGood_inv_approx_nBack {B z m' : ℕ} {l₁ l₂ : List ℕ}
    (hL : 2 ^ 32 ≤ Nat.log 2 B) (hcv : CoarseValid B z l₁)
    (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max (Nat.log 2 B))
    (hfg : FineTupleGood (Nat.log 2 B) m' l₂)
    (hmod : letI := neZero_three_pow m'; ((zMidOf (Nat.log 2 B) z l₁ : ℕ) : ZMod (3 ^ m')) =
      syracIterOffset (halfMod3Pow m') l₂) :
    let z_mid := zMidOf (Nat.log 2 B) z l₁
    let n := nBackOf z_mid m' l₂
    1 ≤ n ∧ n % 2 = 1 ∧ (syracuseValTuple m' n).reverse = l₂ ∧ iterSyracuse m' n = z_mid ∧
      3 ^ m' * n + syracIterScaledNat l₂.sum l₂ = 2 ^ l₂.sum * z_mid ∧
      passOpt B n = some z ∧
      (∀ s < m' + tk_coarse (Nat.log 2 B), B < iterSyracuse s n) ∧
      2 ^ l₂.sum * z_mid ≤ 2 * 3 ^ m' * n ∧
      3 ^ m' * n ≤ 2 ^ l₂.sum * z_mid ∧
      0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ∧
      (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (z_mid : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤
        (1 / 2 : ℝ) ^ (90 * tt_log (Nat.log 2 B)) * (n : ℝ)⁻¹ := by
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set z_mid : ℕ := zMidOf L z l₁
  set n : ℕ := nBackOf z_mid m' l₂
  have hzp := coarseValid_zMid_props hL hcv
  dsimp only at hzp
  have hz_pos : 1 ≤ z_mid := hzp.1
  have hz_odd : z_mid % 2 = 1 := hzp.2.1
  have hB_pos : 1 ≤ B := by
    have : B ≠ 0 := by intro h0; subst h0; exact absurd hL (by decide)
    omega
  have hM_le_L : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
  have hL_pow : L + 2 < 2 ^ tt_log L := by
    dsimp [tt_log]
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L + 2)
    have h4 : 2 ^ (Nat.log 2 (L + 2) + 1) ≤ 2 ^ (Nat.log 2 (L + 2) + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hm_pow : m' * 2 ^ tD0 L ≤ 2 ^ (tD0 L + tt_log L) := by
    calc m' * 2 ^ tD0 L ≤ L * 2 ^ tD0 L := Nat.mul_le_mul_right _ (le_trans hm_hi hM_le_L)
      _ ≤ 2 ^ tt_log L * 2 ^ tD0 L := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (tD0 L + tt_log L) := by rw [add_comm, pow_add]
  have htt_ge : 34 ≤ tt_log L := tt_log_ge_34 hL
  have hsc_lt : syracIterScaledNat l₂.sum l₂ < 2 ^ l₂.sum * z_mid := by
    have hsc1 := syracIterScaledNat_le_of_prefixGood hfg.2.2.2.1
    rw [hfg.1] at hsc1
    have h1 : m' * 2 ^ tD0 L < z_mid := by
      have hexp : tD0 L + tt_log L < 2 * tD0 L + 14 := by dsimp [tD0]; omega
      calc m' * 2 ^ tD0 L ≤ 2 ^ (tD0 L + tt_log L) := hm_pow
        _ < 2 ^ (2 * tD0 L + 14) := Nat.pow_lt_pow_right (by decide) hexp
        _ ≤ 2 ^ (2 * tD0 L + 14) * B := Nat.le_mul_of_pos_right _ hB_pos
        _ ≤ z_mid := hzp.2.2.2.2.2.1
    calc syracIterScaledNat l₂.sum l₂ ≤ m' * 2 ^ tD0 L * 2 ^ l₂.sum := hsc1
      _ < z_mid * 2 ^ l₂.sum := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
      _ = 2 ^ l₂.sum * z_mid := by ring
  have hbij := backward_syracuse_bijection hm_lo hz_pos hz_odd l₂ hfg.1 hfg.2.1
  have hex : ∃ u : ℕ, 1 ≤ u ∧ u % 2 = 1 ∧ (syracuseValTuple m' u).reverse = l₂ ∧
      iterSyracuse m' u = z_mid := hbij.1.mpr ⟨hmod, hsc_lt⟩
  rcases hex with ⟨u, hu_pos, hu_odd, hu_tup, hu_iter⟩
  have hu_eq : u = n := hbij.2 u hu_pos hu_odd hu_tup hu_iter
  rw [hu_eq] at hu_pos hu_odd hu_tup hu_iter
  have hfwd := forward_syracuse_scaled_eq m' n
  have hsum : sumSyracuseVal m' n = l₂.sum := by
    rw [← syracuseValTuple_sum, ← List.sum_reverse, hu_tup]
  rw [hu_iter, hu_tup, hsum] at hfwd
  have hec := early_clearance_and_inv_approx hL hcv hm_lo hm_hi hfg hu_pos hu_odd hu_tup hu_iter
  have hmin : ∀ s < m' + k_c, B < iterSyracuse s n := by
    intro s hs
    by_cases hsm : s < m'
    · exact hec.1 s hsm
    · have hjm : s - m' < k_c := by omega
      have hadd_s : m' + (s - m') = s := by omega
      rw [← hadd_s, iterSyracuse_add, hu_iter]
      exact hcv.2.2.2.2.2.2 (s - m') hjm
  exact ⟨hu_pos, hu_odd, hu_tup, hu_iter, hfwd.symm, hec.2.1, hmin,
    hec.2.2.1, hec.2.2.2.1, hec.2.2.2.2.1, hec.2.2.2.2.2⟩

private theorem interior_pair_forward {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    {z m' : ℕ} {l₁ l₂ : List ℕ} (hcv : CoarseValid ⌊x⌋₊ z l₁)
    (hm_int : m' ∈ InteriorSteps ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊ (zMidOf (Nat.log 2 ⌊x⌋₊) z l₁) (Nat.log 2 ⌊x⌋₊))
    (hfg : FineTupleGood (Nat.log 2 ⌊x⌋₊) m' l₂)
    (hmod : letI := neZero_three_pow m'; ((zMidOf (Nat.log 2 ⌊x⌋₊) z l₁ : ℕ) : ZMod (3 ^ m')) =
      syracIterOffset (halfMod3Pow m') l₂) :
    let L := Nat.log 2 ⌊x⌋₊
    let n := nBackOf (zMidOf L z l₁) m' l₂
    n ∈ oddShell Y α_stab ∧ passOpt ⌊x⌋₊ n = some z ∧
      (∀ s < m' + tk_coarse L, ⌊x⌋₊ < iterSyracuse s n) ∧
      iterSyracuse m' n = zMidOf L z l₁ ∧
      (syracuseValTuple m' n).reverse = l₂ ∧
      0 ≤ (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ∧
      (n : ℝ)⁻¹ - ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum ≤
        (1 / 2 : ℝ) ^ (90 * tt_log L) * (n : ℝ)⁻¹ := by
  set B : ℕ := ⌊x⌋₊
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set a : ℕ := ⌈Y⌉₊
  set b : ℕ := ⌈Y ^ α_stab⌉₊
  set z_mid : ℕ := zMidOf L z l₁
  set n : ℕ := nBackOf z_mid m' l₂
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  dsimp only at hf
  have hL : 2 ^ 32 ≤ L := hf.1
  rcases Finset.mem_filter.mp hm_int with ⟨hm_icc, hlo, hhi⟩
  rcases Finset.mem_Icc.mp hm_icc with ⟨hm_lo1, hm_hi1⟩
  have hres := fineTupleGood_inv_approx_nBack hL hcv (by omega) (le_trans hm_hi1 (Nat.sub_le _ _)) hfg hmod
  dsimp only at hres
  have hn_odd : n % 2 = 1 := hres.2.1
  have h2zm : 2 ^ l₂.sum * z_mid ≤ 2 * 3 ^ m' * n := hres.2.2.2.2.2.2.2.1
  have h3mn : 3 ^ m' * n ≤ 2 ^ l₂.sum * z_mid := hres.2.2.2.2.2.2.2.2.1
  have hsum_lo : 2 * m' ≤ l₂.sum + tDelta_S L := hfg.2.2.2.2.1
  have hsum_hi : l₂.sum ≤ 2 * m' + tDelta_S L := hfg.2.2.2.2.2
  have ha_le_n : a ≤ n := by
    have hpow_le : 3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 3 ^ m' * 2 ^ (tDelta_S L + 1) * n := by
      calc 3 ^ m' * 2 ^ (tDelta_S L + 1) * a
          ≤ 2 ^ (2 * m') * z_mid := hlo
        _ ≤ 2 ^ (l₂.sum + tDelta_S L) * z_mid :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsum_lo)
        _ = 2 ^ tDelta_S L * (2 ^ l₂.sum * z_mid) := by rw [add_comm l₂.sum, pow_add]; ring
        _ ≤ 2 ^ tDelta_S L * (2 * 3 ^ m' * n) := Nat.mul_le_mul_left _ h2zm
        _ = 3 ^ m' * 2 ^ (tDelta_S L + 1) * n := by rw [pow_succ']; ring
    exact Nat.le_of_mul_le_mul_left hpow_le
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have hn_lt_b : n < b := by
    have hpow_lt : 3 ^ m' * n < 3 ^ m' * b := by
      calc 3 ^ m' * n ≤ 2 ^ l₂.sum * z_mid := h3mn
        _ ≤ 2 ^ (2 * m' + tDelta_S L) * z_mid :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsum_hi)
        _ < 3 ^ m' * b := hhi
    exact Nat.lt_of_mul_lt_mul_left hpow_lt
  exact ⟨oddShell_mem_of_lt ha_le_n hn_lt_b hn_odd,
    hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.1, hres.2.2.2.1, hres.2.2.1,
    hres.2.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2⟩

private theorem trajGood_passOpt_backward {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    {n z : ℕ} (hn_shell : n ∈ oddShell Y α_stab)
    (hpass : passOpt ⌊x⌋₊ n = some z)
    (htg : TrajTupleGood (Nat.log 2 ⌊x⌋₊) (syracuseValTuple (tM_max (Nat.log 2 ⌊x⌋₊)) n)) :
    let B := ⌊x⌋₊
    let L := Nat.log 2 B
    let k_c := tk_coarse L
    let a := ⌈Y⌉₊
    let b := ⌈Y ^ α_stab⌉₊
    ∃ (l₁ : List ℕ) (m' : ℕ) (l₂ : List ℕ),
      l₁ ∈ GoodCoarseFinset B z ∧
      k_c + 1 ≤ m' ∧ m' ≤ tM_max L - k_c ∧
      l₂ ∈ boundedLists m' (tK_sum L) ∧
      FineTupleGood L m' l₂ ∧
      (letI := neZero_three_pow m';
        ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')) = syracIterOffset (halfMod3Pow m') l₂) ∧
      n = nBackOf (zMidOf L z l₁) m' l₂ ∧
      iterSyracuse m' n = zMidOf L z l₁ ∧
      (∀ s < m' + k_c, B < iterSyracuse s n) ∧
      (m' ∉ InteriorSteps a b (zMidOf L z l₁) L →
        n < 2 ^ (2 * tDelta_S L + 1) * a ∨ b ≤ 2 ^ (2 * tDelta_S L + 1) * n) := by
  set B : ℕ := ⌊x⌋₊
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set M : ℕ := tM_max L
  set a : ℕ := ⌈Y⌉₊
  set b : ℕ := ⌈Y ^ α_stab⌉₊
  set l : List ℕ := syracuseValTuple M n
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  dsimp only at hf
  have hL : 2 ^ 32 ≤ L := hf.1
  have hB : 2 ^ 32 ≤ B := hf.2.1
  have hB_pos : 1 ≤ B := by omega
  have h2L : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hB_lt : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
  have hn_ico := (Finset.mem_filter.mp hn_shell).1
  have hn_odd : n % 2 = 1 := (Finset.mem_filter.mp hn_shell).2
  have ha_le_n : a ≤ n := (Finset.mem_Ico.mp hn_ico).1
  have hn_lt_b : n < b := (Finset.mem_Ico.mp hn_ico).2
  have hBa : B + 4 ≤ a := by
    have ha_ge : Y ≤ (a : ℝ) := Nat.le_ceil Y
    have h4 : (4 : ℝ) ≤ Y - x := by
      have hx_ge : (2 : ℝ) ^ ((2 : ℝ) ^ 33) ≤ x := hx
      have h1 : 16 * x ≤ x ^ α_stab := by
        have h4x : (2 : ℝ) ^ (200 : ℝ) ≤ x := by
          have : (2 : ℝ) ^ (200 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          linarith
        have hx02 : (2 : ℝ) ^ 4 ≤ x ^ (α_stab - 1) := by
          calc (2 : ℝ) ^ 4 = ((2 : ℝ) ^ (200 : ℝ)) ^ (1 / 50 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num), show (200 : ℝ) * (1 / 50 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
            _ ≤ x ^ (α_stab - 1) := by
                rw [show α_stab - 1 = (1 / 50 : ℝ) by norm_num [α_stab]]
                exact Real.rpow_le_rpow (by positivity) h4x (by norm_num)
        have hxpos : 0 < x := by linarith
        calc 16 * x = (2 : ℝ) ^ 4 * x ^ (1 : ℝ) := by rw [Real.rpow_one]; norm_num
          _ ≤ x ^ (α_stab - 1) * x ^ (1 : ℝ) := mul_le_mul_of_nonneg_right hx02 (Real.rpow_nonneg hxpos.le _)
          _ = x ^ α_stab := by rw [← Real.rpow_add hxpos]; norm_num
      have hxge2 : (2 : ℝ) ≤ x := by
        have : (2 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        linarith
      linarith
    have hx0 : 0 ≤ x := le_trans (by dsimp [X₀_stab]; positivity) hx
    have hBr : (B : ℝ) ≤ x := Nat.floor_le hx0
    exact_mod_cast (by linarith : (B : ℝ) + 4 ≤ (a : ℝ))
  have hn_pos : 1 ≤ n := by omega
  obtain ⟨hex, ht_eq, hz_le, ht_min⟩ := passOpt_eq_some_find hpass
  let t : ℕ := Nat.find hex
  have ht_le_M : t ≤ M := by
    refine Nat.find_min' hex ?_
    refine iterSyracuse_le_B_of_sum_ge hx hY_lo hY_hi hn_shell ?_
    have hsum_tg := htg.2.2.1.1
    change 2 * M ≤ (syracuseValTuple M n).sum + tDelta_S L at hsum_tg
    rw [syracuseValTuple_sum] at hsum_tg
    change 2 * M - tDelta_S L ≤ sumSyracuseVal M n
    omega
  have ht_ne0 : t ≠ 0 := by
    intro h0
    have hz0 : n ≤ B := by
      have h00 : iterSyracuse 0 n = n := rfl
      have : iterSyracuse 0 n = z := by simpa [t, h0] using ht_eq
      omega
    omega
  have hΔ1 := tDelta_1_le_div_800 hL
  have hk_le : 200 * k_c ≤ L := by dsimp [k_c, tk_coarse]; exact Nat.mul_div_le L 200
  have ht_gt_2kc : 2 * k_c + 1 ≤ t := by
    by_contra hle
    have ht_lo : 1 ≤ t := by omega
    have ht_hi : t ≤ 2 * k_c := by omega
    have hearly : (l.take t).sum ≤ 2 * t + 2 * tDelta_1 L :=
      htg.2.2.2.1 t (Finset.mem_Icc.mpr ⟨ht_lo, ht_hi⟩)
    have htup_take : l.take t = syracuseValTuple t n := by
      change (syracuseValTuple M n).take t = syracuseValTuple t n
      rw [show M = t + (M - t) by omega, syracuseValTuple_add]
      have hlen : (syracuseValTuple t n).length = t := syracuseValTuple_length t n
      rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
    have hsum_t : sumSyracuseVal t n ≤ 2 * t + 2 * tDelta_1 L := by
      rw [← syracuseValTuple_sum, ← htup_take]; exact hearly
    have hfwd_t := forward_syracuse_scaled_eq t n
    have h3n_le : 3 ^ t * n ≤ 2 ^ (2 * t + 2 * tDelta_1 L) * B := by
      calc 3 ^ t * n ≤ 3 ^ t * n + syracIterScaledNat (sumSyracuseVal t n) (syracuseValTuple t n).reverse :=
            Nat.le_add_right _ _
        _ = 2 ^ sumSyracuseVal t n * iterSyracuse t n := hfwd_t.symm
        _ = 2 ^ sumSyracuseVal t n * z := by rw [ht_eq]
        _ ≤ 2 ^ (2 * t + 2 * tDelta_1 L) * B :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hsum_t) hz_le
    have h2sq := nat_two_sq_pow_le t
    have ha_sq : 2 ^ (L / 50) * B ^ 2 ≤ n ^ 2 := by
      have ha_r : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) ≤ (a : ℝ) := by
        have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
          dsimp [X₀_stab]
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have hx_pos : 0 < x := by linarith
        have hx_ge : (2 : ℝ) ^ (L : ℝ) ≤ x := by
          rw [Real.rpow_natCast]; exact le_trans (by exact_mod_cast h2L) (Nat.floor_le hx_pos.le)
        calc (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) = ((2 : ℝ) ^ (L : ℝ)) ^ α_stab := by
              dsimp [α_stab]; rw [Real.rpow_mul (by norm_num)]
          _ ≤ x ^ α_stab := Real.rpow_le_rpow (by positivity) hx_ge (by norm_num [α_stab])
          _ ≤ Y := hY_lo
          _ ≤ (a : ℝ) := Nat.le_ceil Y
      have hB_r : (B : ℝ) ≤ (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast hB_lt.le
      have hL50 : ((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) * (51 / 50)) := by
        have h1 : ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) / 50 := by
          have : 50 * (L / 50) ≤ L := Nat.mul_div_le L 50
          have : (50 : ℝ) * ((L / 50 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
          linarith
        have hL_ge_r : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        push_cast; linarith
      have ha_sq_r : (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by
        calc (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * (B : ℝ) ^ 2
            ≤ (2 : ℝ) ^ ((L / 50 : ℕ) : ℝ) * ((2 : ℝ) ^ ((L + 1 : ℕ) : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_r 2) (by positivity)
          _ = (2 : ℝ) ^ (((L / 50 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; push_cast; ring
          _ ≤ (2 : ℝ) ^ (2 * ((L : ℝ) * (51 / 50))) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hL50
          _ = ((2 : ℝ) ^ ((L : ℝ) * (51 / 50))) ^ 2 := by
              rw [mul_comm 2, Real.rpow_mul (by norm_num), show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast]
          _ ≤ (a : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ha_r 2
      rw [← Real.rpow_natCast] at ha_sq_r
      have ha2 : 2 ^ (L / 50) * B ^ 2 ≤ a ^ 2 := by exact_mod_cast ha_sq_r
      exact le_trans ha2 (Nat.pow_le_pow_left ha_le_n 2)
    have hpow_n : (3 ^ t) ^ 2 * (2 ^ (L / 50) * B ^ 2) ≤ (3 ^ t) ^ 2 * (2 ^ (t + 4 * tDelta_1 L) * B ^ 2) := by
      calc (3 ^ t) ^ 2 * (2 ^ (L / 50) * B ^ 2)
          ≤ (3 ^ t) ^ 2 * n ^ 2 := Nat.mul_le_mul_left _ ha_sq
        _ = (3 ^ t * n) ^ 2 := (mul_pow _ _ 2).symm
        _ ≤ (2 ^ (2 * t + 2 * tDelta_1 L) * B) ^ 2 := Nat.pow_le_pow_left h3n_le 2
        _ = (2 ^ (2 * t)) ^ 2 * 2 ^ (4 * tDelta_1 L) * B ^ 2 := by
            rw [mul_pow, pow_add, mul_pow, ← pow_mul 2 (2 * tDelta_1 L) 2,
              show 2 * tDelta_1 L * 2 = 4 * tDelta_1 L by ring]
        _ ≤ ((3 ^ t) ^ 2 * 2 ^ t) * 2 ^ (4 * tDelta_1 L) * B ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2sq)
        _ = (3 ^ t) ^ 2 * (2 ^ (t + 4 * tDelta_1 L) * B ^ 2) := by rw [pow_add]; ring
    have hpow_B : 2 ^ (L / 50) * B ^ 2 ≤ 2 ^ (t + 4 * tDelta_1 L) * B ^ 2 :=
      Nat.le_of_mul_le_mul_left hpow_n (pow_pos (Nat.pow_pos (by decide : 0 < 3)) 2)
    have hpow_exp : 2 ^ (L / 50) ≤ 2 ^ (t + 4 * tDelta_1 L) :=
      Nat.le_of_mul_le_mul_right hpow_B (pow_pos hB_pos 2)
    have hexp_le : L / 50 ≤ t + 4 * tDelta_1 L :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_exp
    have hL50 : L ≤ 50 * (L / 50) + 49 := by
      have := Nat.lt_div_mul_add (by decide : 0 < 50) (a := L); omega
    omega
  set m' : ℕ := t - k_c
  have hm_lo : k_c + 1 ≤ m' := by omega
  have hm_hi : m' ≤ M - k_c := by omega
  have hmk : m' + k_c = t := by omega
  have ht_mem : t ∈ Finset.Icc (2 * k_c + 1) M := Finset.mem_Icc.mpr ⟨ht_gt_2kc, ht_le_M⟩
  have hcf := htg.2.2.2.2 t ht_mem
  have hl2_eq : (l.take m').reverse = (syracuseValTuple m' n).reverse := by
    congr 1
    change (syracuseValTuple M n).take m' = syracuseValTuple m' n
    rw [show M = m' + (M - m') by omega, syracuseValTuple_add]
    have hlen : (syracuseValTuple m' n).length = m' := syracuseValTuple_length m' n
    rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
  have hl1_eq : ((l.drop m').take k_c).reverse = (syracuseValTuple k_c (iterSyracuse m' n)).reverse := by
    congr 1
    change ((syracuseValTuple M n).drop m').take k_c = syracuseValTuple k_c (iterSyracuse m' n)
    have hlen : (syracuseValTuple m' n).length = m' := syracuseValTuple_length m' n
    have hlen_kc : (syracuseValTuple k_c (iterSyracuse m' n)).length = k_c := syracuseValTuple_length k_c _
    rw [show M = m' + (M - m') by omega, syracuseValTuple_add,
      List.drop_append_of_le_length hlen.ge, List.drop_eq_nil_of_le hlen.le, List.nil_append]
    rw [show M - m' = k_c + (M - t) by omega, syracuseValTuple_add,
      List.take_append_of_le_length hlen_kc.ge, List.take_of_length_le hlen_kc.le]
  set l₂ : List ℕ := (syracuseValTuple m' n).reverse
  set l₁ : List ℕ := (syracuseValTuple k_c (iterSyracuse m' n)).reverse
  have hcg : CoarseTupleGood L l₁ := by simpa [l₁, hl1_eq, m', k_c] using hcf.1
  have hfg : FineTupleGood L m' l₂ := by simpa [l₂, hl2_eq, m', k_c] using hcf.2
  have hz_odd : z % 2 = 1 := by
    rw [← ht_eq]; exact iterSyracuse_odd_local t n hn_odd
  have hprev_gt : B < iterSyracuse (t - 1) n := ht_min (t - 1) (by omega)
  have hv_mem : val2 (3 * iterSyracuse (t - 1) n + 1) ∈ l := by
    have ht_lt_M : t - 1 < M := by omega
    have htake : ∀ u k x, (hk : k < u) →
        (syracuseValTuple u x)[k]'(by simp [syracuseValTuple_length, hk]) =
          val2 (3 * iterSyracuse k x + 1) := by
      intro u
      induction u with
      | zero => intro k x hk; omega
      | succ u ih =>
        intro k x hk
        cases k with
        | zero => rfl
        | succ k =>
          simp only [syracuseValTuple, List.getElem_cons_succ, iterSyracuse]
          exact ih k (syracuseStep x) (by omega)
    have hval_eq : l[t - 1]'(by simp [l, syracuseValTuple_length, ht_lt_M]) =
        val2 (3 * iterSyracuse (t - 1) n + 1) := htake M (t - 1) n ht_lt_M
    rw [← hval_eq]
    exact List.getElem_mem _
  have hv_le_D : val2 (3 * iterSyracuse (t - 1) n + 1) ≤ tD_jump L := htg.2.1 _ hv_mem
  have hjump_B : 3 * B < 2 ^ tD_jump L * z := by
    have hfwd1 := forward_syracuse_scaled_eq 1 (iterSyracuse (t - 1) n)
    have hsum1 : sumSyracuseVal 1 (iterSyracuse (t - 1) n) = val2 (3 * iterSyracuse (t - 1) n + 1) := by
      rw [← syracuseValTuple_sum]; rfl
    have hiter1 : iterSyracuse 1 (iterSyracuse (t - 1) n) = z := by
      rw [← iterSyracuse_add, show t - 1 + 1 = t by omega]; exact ht_eq
    rw [hsum1, hiter1] at hfwd1
    have h3y_le : 3 * iterSyracuse (t - 1) n ≤ 2 ^ val2 (3 * iterSyracuse (t - 1) n + 1) * z := by
      calc 3 * iterSyracuse (t - 1) n
          ≤ 3 ^ 1 * iterSyracuse (t - 1) n + syracIterScaledNat (val2 (3 * iterSyracuse (t - 1) n + 1))
              (syracuseValTuple 1 (iterSyracuse (t - 1) n)).reverse := by
            rw [pow_one]; exact Nat.le_add_right _ _
        _ = 2 ^ val2 (3 * iterSyracuse (t - 1) n + 1) * z := hfwd1.symm
    have hz_pos : 1 ≤ z := by
      by_contra hz0
      have : z = 0 := by omega
      rw [this, mul_zero] at h3y_le; omega
    calc 3 * B < 3 * iterSyracuse (t - 1) n := Nat.mul_lt_mul_of_pos_left hprev_gt (by decide)
      _ ≤ 2 ^ val2 (3 * iterSyracuse (t - 1) n + 1) * z := h3y_le
      _ ≤ 2 ^ tD_jump L * z :=
          Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide) hv_le_D)
  have hz_pos : 1 ≤ z := by
    by_contra hz0
    have : z = 0 := by omega
    rw [this, mul_zero] at hjump_B; omega
  have hk_c_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
  have hbij_kc := backward_syracuse_bijection hk_c_pos hz_pos hz_odd l₁ hcg.1 hcg.2.1
  have hzmid_pos : 1 ≤ iterSyracuse m' n := by
    calc 1 ≤ B + 1 := by omega
      _ ≤ iterSyracuse m' n := ht_min m' (by omega)
  have hzmid_odd : iterSyracuse m' n % 2 = 1 := iterSyracuse_odd_local m' n hn_odd
  have hkc_iter : iterSyracuse k_c (iterSyracuse m' n) = z := by
    rw [← iterSyracuse_add, hmk]; exact ht_eq
  have hbij_kc_out := hbij_kc.1.mp ⟨iterSyracuse m' n, hzmid_pos, hzmid_odd, rfl, hkc_iter⟩
  have hzmid_eq : iterSyracuse m' n = zMidOf L z l₁ :=
    hbij_kc.2 (iterSyracuse m' n) hzmid_pos hzmid_odd rfl hkc_iter
  have hcv : CoarseValid B z l₁ := by
    refine ⟨hz_pos, hz_le, hz_odd, hjump_B, hcg, hbij_kc_out.1, fun j hj => ?_⟩
    dsimp only [L] at hzmid_eq
    rw [← hzmid_eq, ← iterSyracuse_add, add_comm m' j]
    exact ht_min (j + m') (by dsimp only [k_c, L] at hmk; omega)
  have hl1_mem : l₁ ∈ GoodCoarseFinset B z :=
    mem_goodCoarseFinset_iff.mpr ⟨(boundedLists_mem_iff k_c (tK_sum L) l₁).mpr
      ⟨hcg.1, fun x hx => ⟨hcg.2.1 x hx, le_trans (List.le_sum_of_mem hx) hcg.2.2.1⟩⟩, hcv⟩
  have hzp := coarseValid_zMid_props hL hcv
  dsimp only at hzp
  have hm'_pos : 1 ≤ m' := by omega
  have hbij_m' := backward_syracuse_bijection hm'_pos hzp.1 hzp.2.1 l₂ hfg.1 hfg.2.1
  have hbij_m'_out := hbij_m'.1.mp ⟨n, hn_pos, hn_odd, rfl, hzmid_eq⟩
  have hn_eq : n = nBackOf (zMidOf L z l₁) m' l₂ :=
    hbij_m'.2 n hn_pos hn_odd rfl hzmid_eq
  have hl2_mem : l₂ ∈ boundedLists m' (tK_sum L) :=
    (boundedLists_mem_iff m' (tK_sum L) l₂).mpr
      ⟨hfg.1, fun x hx => ⟨hfg.2.1 x hx, le_trans (List.le_sum_of_mem hx) hfg.2.2.1⟩⟩
  refine ⟨l₁, m', l₂, hl1_mem, hm_lo, hm_hi, hl2_mem, hfg, hbij_m'_out.1,
    hn_eq, hzmid_eq,
    fun s hs => ht_min s (by dsimp only [k_c, L] at hmk; omega), fun hnot_int => ?_⟩
  have hm_icc : m' ∈ Finset.Icc (k_c + 1) (M - k_c) := Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩
  have hfail : ¬ (3 ^ m' * 2 ^ (tDelta_S L + 1) * a ≤ 2 ^ (2 * m') * zMidOf L z l₁ ∧
      2 ^ (2 * m' + tDelta_S L) * zMidOf L z l₁ < 3 ^ m' * b) := by
    intro hpair
    exact hnot_int (Finset.mem_filter.mpr ⟨hm_icc, hpair⟩)
  have hM_ge : m' ≤ M := by omega
  have hec := early_clearance_and_inv_approx hL hcv hm'_pos hM_ge hfg hn_pos hn_odd rfl hzmid_eq
  have h2zm : 2 ^ l₂.sum * zMidOf L z l₁ ≤ 2 * 3 ^ m' * n := hec.2.2.1
  have h3mn : 3 ^ m' * n ≤ 2 ^ l₂.sum * zMidOf L z l₁ := hec.2.2.2.1
  have hsum_lo : 2 * m' ≤ l₂.sum + tDelta_S L := hfg.2.2.2.2.1
  have hsum_hi : l₂.sum ≤ 2 * m' + tDelta_S L := hfg.2.2.2.2.2
  rw [not_and_or, not_le, not_lt] at hfail
  rcases hfail with hlo_lt | hhi_le
  · left
    have hpow_lt : 3 ^ m' * n < 3 ^ m' * (2 ^ (2 * tDelta_S L + 1) * a) := by
      calc 3 ^ m' * n ≤ 2 ^ l₂.sum * zMidOf L z l₁ := h3mn
        _ ≤ 2 ^ (2 * m' + tDelta_S L) * zMidOf L z l₁ :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsum_hi)
        _ = 2 ^ tDelta_S L * (2 ^ (2 * m') * zMidOf L z l₁) := by rw [add_comm (2 * m'), pow_add]; ring
        _ < 2 ^ tDelta_S L * (3 ^ m' * 2 ^ (tDelta_S L + 1) * a) :=
            Nat.mul_lt_mul_of_pos_left hlo_lt (Nat.pow_pos (by decide))
        _ = 3 ^ m' * ((2 ^ tDelta_S L * 2 ^ (tDelta_S L + 1)) * a) := by ring
        _ = 3 ^ m' * (2 ^ (2 * tDelta_S L + 1) * a) := by
            rw [← pow_add, show tDelta_S L + (tDelta_S L + 1) = 2 * tDelta_S L + 1 by omega]
    exact Nat.lt_of_mul_lt_mul_left hpow_lt
  · right
    have hpow_le : 3 ^ m' * b ≤ 3 ^ m' * (2 ^ (2 * tDelta_S L + 1) * n) := by
      calc 3 ^ m' * b ≤ 2 ^ (2 * m' + tDelta_S L) * zMidOf L z l₁ := hhi_le
        _ ≤ 2 ^ (l₂.sum + 2 * tDelta_S L) * zMidOf L z l₁ :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2 ^ (2 * tDelta_S L) * (2 ^ l₂.sum * zMidOf L z l₁) := by
            rw [add_comm l₂.sum, pow_add]; ring
        _ ≤ 2 ^ (2 * tDelta_S L) * (2 * 3 ^ m' * n) := Nat.mul_le_mul_left _ h2zm
        _ = 3 ^ m' * ((2 ^ (2 * tDelta_S L) * 2) * n) := by ring
        _ = 3 ^ m' * (2 ^ (2 * tDelta_S L + 1) * n) := by rw [pow_add, pow_one]
    exact Nat.le_of_mul_le_mul_left hpow_le (Nat.pow_pos (by decide))

private def InteriorFineLists (B m' z_mid : ℕ) : Finset (List ℕ) :=
  open Classical in
  let L := Nat.log 2 B
  letI := neZero_three_pow m'
  (boundedLists m' (tK_sum L)).filter
    (fun l₂ => FineTupleGood L m' l₂ ∧
      ((z_mid : ℕ) : ZMod (3 ^ m')) = syracIterOffset (halfMod3Pow m') l₂)

private theorem mem_interiorFineLists_iff {B m' z_mid : ℕ} {l₂ : List ℕ} :
    l₂ ∈ InteriorFineLists B m' z_mid ↔
      l₂ ∈ boundedLists m' (tK_sum (Nat.log 2 B)) ∧
        FineTupleGood (Nat.log 2 B) m' l₂ ∧
        (have := neZero_three_pow m';
          ((z_mid : ℕ) : ZMod (3 ^ m')) = syracIterOffset (halfMod3Pow m') l₂) := by
  classical
  unfold InteriorFineLists
  simp

private def InteriorTriples (B a b z : ℕ) : Finset (Σ (_ : List ℕ) (_ : ℕ), List ℕ) :=
  (GoodCoarseFinset B z).sigma fun l₁ =>
    (InteriorSteps a b (zMidOf (Nat.log 2 B) z l₁) (Nat.log 2 B)).sigma fun m' =>
      InteriorFineLists B m' (zMidOf (Nat.log 2 B) z l₁)

private theorem interiorTriples_injOn {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) (z : ℕ) :
    let L := Nat.log 2 ⌊x⌋₊
    Set.InjOn
      (fun p : Σ (_ : List ℕ) (_ : ℕ), List ℕ =>
        nBackOf (zMidOf L z p.1) p.2.1 p.2.2)
      ((InteriorTriples ⌊x⌋₊ ⌈Y⌉₊ ⌈Y ^ α_stab⌉₊ z : Finset (Σ (_ : List ℕ) (_ : ℕ), List ℕ)) : Set _) := by
  intro L p₁ hp₁ p₂ hp₂ heq
  rw [Finset.mem_coe, InteriorTriples] at hp₁ hp₂
  rcases Finset.mem_sigma.mp hp₁ with ⟨hl1_1, hp1'⟩
  rcases Finset.mem_sigma.mp hp1' with ⟨hm_1, hl2_1⟩
  rcases Finset.mem_sigma.mp hp₂ with ⟨hl1_2, hp2'⟩
  rcases Finset.mem_sigma.mp hp2' with ⟨hm_2, hl2_2⟩
  have hcv1 := (mem_goodCoarseFinset_iff.mp hl1_1).2
  have hcv2 := (mem_goodCoarseFinset_iff.mp hl1_2).2
  have hfl1 := mem_interiorFineLists_iff.mp hl2_1
  have hfl2 := mem_interiorFineLists_iff.mp hl2_2
  have hf1 := interior_pair_forward hx hY_lo hY_hi hcv1 hm_1 hfl1.2.1 hfl1.2.2
  have hf2 := interior_pair_forward hx hY_lo hY_hi hcv2 hm_2 hfl2.2.1 hfl2.2.2
  dsimp only at hf1 hf2 heq
  rw [← heq] at hf2
  set n := nBackOf (zMidOf L z p₁.1) p₁.2.1 p₁.2.2
  have hm_eq : p₁.2.1 = p₂.2.1 := by
    have ht1 : ∀ s < p₁.2.1 + tk_coarse L, ⌊x⌋₊ < iterSyracuse s n := hf1.2.2.1
    have ht2 : ∀ s < p₂.2.1 + tk_coarse L, ⌊x⌋₊ < iterSyracuse s n := hf2.2.2.1
    have hhit1 : iterSyracuse (p₁.2.1 + tk_coarse L) n ≤ ⌊x⌋₊ := by
      have hzp := coarseValid_zMid_props (two_pow_32_shell_facts hx hY_lo hY_hi).1 hcv1
      rw [iterSyracuse_add, hf1.2.2.2.1, hzp.2.2.2.1]; exact hcv1.2.1
    have hhit2 : iterSyracuse (p₂.2.1 + tk_coarse L) n ≤ ⌊x⌋₊ := by
      have hzp := coarseValid_zMid_props (two_pow_32_shell_facts hx hY_lo hY_hi).1 hcv2
      rw [iterSyracuse_add, hf2.2.2.2.1, hzp.2.2.2.1]; exact hcv2.2.1
    have hle1 : p₁.2.1 + tk_coarse L ≤ p₂.2.1 + tk_coarse L := by
      by_contra hgt; exact absurd hhit2 (not_le_of_gt (ht1 _ (by omega)))
    have hle2 : p₂.2.1 + tk_coarse L ≤ p₁.2.1 + tk_coarse L := by
      by_contra hgt; exact absurd hhit1 (not_le_of_gt (ht2 _ (by omega)))
    omega
  have hl2_eq : p₁.2.2 = p₂.2.2 := by
    rw [← hf1.2.2.2.2.1, ← hf2.2.2.2.2.1, hm_eq]
  have hzmid_eq : zMidOf L z p₁.1 = zMidOf L z p₂.1 := by
    rw [← hf1.2.2.2.1, ← hf2.2.2.2.1, hm_eq]
  have hl1_eq : p₁.1 = p₂.1 := by
    have hzp1 := coarseValid_zMid_props (two_pow_32_shell_facts hx hY_lo hY_hi).1 hcv1
    have hzp2 := coarseValid_zMid_props (two_pow_32_shell_facts hx hY_lo hY_hi).1 hcv2
    rw [← hzp1.2.2.1, ← hzp2.2.2.1, hzmid_eq]
  rcases p₁ with ⟨l1a, ⟨m1a, l2a⟩⟩
  rcases p₂ with ⟨l1b, ⟨m1b, l2b⟩⟩
  dsimp only at hl1_eq hm_eq hl2_eq
  subst hl1_eq; subst hm_eq; subst hl2_eq; rfl

private theorem sum_interiorTriples_eq_image {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) (z : ℕ) :
    let B := ⌊x⌋₊
    let L := Nat.log 2 B
    let a := ⌈Y⌉₊
    let b := ⌈Y ^ α_stab⌉₊
    ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ InteriorSteps a b (zMidOf L z l₁) L,
      ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (nBackOf (zMidOf L z l₁) m' l₂ : ℝ)⁻¹ =
      ∑ n ∈ (InteriorTriples B a b z).image (fun p => nBackOf (zMidOf L z p.1) p.2.1 p.2.2), (n : ℝ)⁻¹ := by
  intro B L a b
  have himg := Finset.sum_image (f := fun n : ℕ => (n : ℝ)⁻¹)
    (s := InteriorTriples B a b z) (g := fun p => nBackOf (zMidOf L z p.1) p.2.1 p.2.2)
    (fun p₁ hp₁ p₂ hp₂ heq => interiorTriples_injOn hx hY_lo hY_hi z hp₁ hp₂ heq)
  rw [himg]
  unfold InteriorTriples
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  rw [Finset.sum_sigma]

private theorem shell_hit_sub_interiorTriples_le {x Y : ℝ} (hx : X₀_stab ≤ x)
    (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    open Classical in
    let B := ⌊x⌋₊
    let L := Nat.log 2 B
    let M := tM_max L
    let a := ⌈Y⌉₊
    let b := ⌈Y ^ α_stab⌉₊
    (∀ z ∈ Finset.Icc 0 B,
      ∑ n ∈ (InteriorTriples B a b z).image (fun p => nBackOf (zMidOf L z p.1) p.2.1 p.2.2), (n : ℝ)⁻¹ ≤
        ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = some z), (n : ℝ)⁻¹) ∧
    ∑ z ∈ Finset.Icc 0 B,
      |∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = some z), (n : ℝ)⁻¹ -
        ∑ n ∈ (InteriorTriples B a b z).image (fun p => nBackOf (zMidOf L z p.1) p.2.1 p.2.2), (n : ℝ)⁻¹| ≤
      ∑ n ∈ (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syracuseValTuple M n)), (n : ℝ)⁻¹ +
      ∑ n ∈ (Finset.Ico a b).filter
        (fun n => n % 2 = 1 ∧ (n < 2 ^ (2 * tDelta_S L + 1) * a ∨ b ≤ 2 ^ (2 * tDelta_S L + 1) * n)),
        (n : ℝ)⁻¹ := by
  classical
  intro B L M a b
  let ImZ : ℕ → Finset ℕ := fun z =>
    (InteriorTriples B a b z).image (fun p => nBackOf (zMidOf L z p.1) p.2.1 p.2.2)
  let HitZ : ℕ → Finset ℕ := fun z => (oddShell Y α_stab).filter (fun n => passOpt B n = some z)
  have him_sub : ∀ z, ImZ z ⊆ HitZ z := by
    intro z n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    rw [InteriorTriples] at hp
    rcases Finset.mem_sigma.mp hp with ⟨hl1, hp'⟩
    rcases Finset.mem_sigma.mp hp' with ⟨hm, hl2⟩
    have hcv := (mem_goodCoarseFinset_iff.mp hl1).2
    have hfl := mem_interiorFineLists_iff.mp hl2
    have hf := interior_pair_forward hx hY_lo hY_hi hcv hm hfl.2.1 hfl.2.2
    exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩
  have hle_z : ∀ z ∈ Finset.Icc 0 B, ∑ n ∈ ImZ z, (n : ℝ)⁻¹ ≤ ∑ n ∈ HitZ z, (n : ℝ)⁻¹ :=
    fun z _ => Finset.sum_le_sum_of_subset_of_nonneg (him_sub z) (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  refine ⟨hle_z, ?_⟩
  let BadT := (oddShell Y α_stab).filter (fun n => ¬ TrajTupleGood L (syracuseValTuple M n))
  let Strip := (Finset.Ico a b).filter
    (fun n => n % 2 = 1 ∧ (n < 2 ^ (2 * tDelta_S L + 1) * a ∨ b ≤ 2 ^ (2 * tDelta_S L + 1) * n))
  have hdiff_sub : ∀ z ∈ Finset.Icc 0 B, HitZ z \ ImZ z ⊆ HitZ z ∩ (BadT ∪ Strip) := by
    intro z _ n hn
    rcases Finset.mem_sdiff.mp hn with ⟨hn_hit, hn_not_im⟩
    rcases Finset.mem_filter.mp hn_hit with ⟨hn_shell, hpass⟩
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hn_shell, hpass⟩, ?_⟩
    rw [Finset.mem_union]
    by_cases htg : TrajTupleGood L (syracuseValTuple M n)
    · right
      obtain ⟨l₁, m', l₂, hl1, _, _, hl2, hfg, hmod, hn_eq, _, _, hstrip⟩ :=
        trajGood_passOpt_backward hx hY_lo hY_hi hn_shell hpass htg
      have hm_not_int : m' ∉ InteriorSteps a b (zMidOf L z l₁) L := by
        intro hm_int
        apply hn_not_im
        refine Finset.mem_image.mpr ⟨⟨l₁, ⟨m', l₂⟩⟩, ?_, hn_eq.symm⟩
        rw [InteriorTriples]
        exact Finset.mem_sigma.mpr ⟨hl1, Finset.mem_sigma.mpr ⟨hm_int,
          mem_interiorFineLists_iff.mpr ⟨hl2, hfg, hmod⟩⟩⟩
      have hn_parts := Finset.mem_filter.mp hn_shell
      exact Finset.mem_filter.mpr ⟨hn_parts.1, hn_parts.2, hstrip hm_not_int⟩
    · left; exact Finset.mem_filter.mpr ⟨hn_shell, htg⟩
  have hterm_eq : ∀ z ∈ Finset.Icc 0 B,
      |∑ n ∈ HitZ z, (n : ℝ)⁻¹ - ∑ n ∈ ImZ z, (n : ℝ)⁻¹| = ∑ n ∈ HitZ z \ ImZ z, (n : ℝ)⁻¹ := by
    intro z hz
    rw [abs_of_nonneg (sub_nonneg.mpr (hle_z z hz))]
    have hsdiff := Finset.sum_sdiff (him_sub z) (f := fun n : ℕ => (n : ℝ)⁻¹)
    linarith
  have hstep1 : ∑ z ∈ Finset.Icc 0 B, |∑ n ∈ HitZ z, (n : ℝ)⁻¹ - ∑ n ∈ ImZ z, (n : ℝ)⁻¹| ≤
      ∑ z ∈ Finset.Icc 0 B, ∑ n ∈ HitZ z ∩ (BadT ∪ Strip), (n : ℝ)⁻¹ := by
    refine Finset.sum_le_sum fun z hz => ?_
    rw [hterm_eq z hz]
    exact Finset.sum_le_sum_of_subset_of_nonneg (hdiff_sub z hz)
      (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hdisj_eq : ∑ z ∈ Finset.Icc 0 B, ∑ n ∈ HitZ z ∩ (BadT ∪ Strip), (n : ℝ)⁻¹ ≤
      ∑ n ∈ BadT ∪ Strip, (n : ℝ)⁻¹ := by
    have hdisj : (Finset.Icc 0 B : Set ℕ).PairwiseDisjoint (fun z => HitZ z ∩ (BadT ∪ Strip)) := by
      intro z₁ _ z₂ _ hne
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ => ?_
      have hp1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hn₁).1).2
      have hp2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hn₂).1).2
      rw [hp1] at hp2
      exact hne (Option.some.inj hp2)
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
      (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hunion_le : ∑ n ∈ BadT ∪ Strip, (n : ℝ)⁻¹ ≤ ∑ n ∈ BadT, (n : ℝ)⁻¹ + ∑ n ∈ Strip, (n : ℝ)⁻¹ := by
    have := Finset.sum_union_inter (f := fun n : ℕ => (n : ℝ)⁻¹) (s₁ := BadT) (s₂ := Strip)
    have hinter : 0 ≤ ∑ n ∈ BadT ∩ Strip, (n : ℝ)⁻¹ :=
      Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  exact le_trans hstep1 (le_trans hdisj_eq hunion_le)

private theorem tt_log_sq_mul_tq_sqrt_div_le {x : ℝ} (hx : X₀_stab ≤ x) :
    let L : ℕ := Nat.log 2 ⌊x⌋₊
    ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ 1024 * (Real.log x) ^ (-c_stab) := by
  intro L
  set B : ℕ := ⌊x⌋₊
  have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h1x : 1 ≤ x := by linarith
  have hf := two_pow_32_shell_facts hx (le_rfl : x ^ α_stab ≤ x ^ α_stab)
    (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num [α_stab]))
  have hL_ge : 2 ^ 32 ≤ L := hf.1
  set r : ℕ := Nat.log 2 L
  have hr_ge : 32 ≤ r := by
    have hlog := Nat.log_mono_right (b := 2) hL_ge
    have h32 : Nat.log 2 (2 ^ 32) = 32 := Nat.log_pow (by decide) 32
    omega
  have hr_pow_le : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hlog2_le : tt_log L ≤ r + 3 := by
    dsimp [tt_log]
    have hL2_lt : L + 2 < 2 ^ (r + 2) := by
      have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
      have h2r : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
      omega
    have hlt_log := (Nat.log_lt_iff_lt_pow (by decide) (by omega : L + 2 ≠ 0)).mpr hL2_lt
    omega
  have hsqrt_lt : tq_sqrt L < 2 ^ (r / 2 + 1) := by
    dsimp [tq_sqrt]
    refine Nat.sqrt_lt'.mpr ?_
    calc L < 2 ^ (r + 1) := hL_lt
      _ ≤ 2 ^ (2 * (r / 2 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ (r / 2 + 1)) ^ 2 := by rw [Nat.pow_mul']
  have hlin_r8 : ∀ k : ℕ, k + 35 ≤ 4 * 2 ^ (k / 8 + 4) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases lt_or_ge k 8 with hk | hk
      · interval_cases k <;> decide
      · have ih8 := ih (k - 8) (by omega)
        have hdiv : k / 8 + 4 = ((k - 8) / 8 + 4) + 1 := by omega
        rw [hdiv, pow_succ]
        omega
  have htt_bd : tt_log L ≤ 2 ^ (r / 8 + 6) := by
    set k := r - 32
    have h1 := hlin_r8 k
    rw [show 4 * 2 ^ (k / 8 + 4) = 2 ^ (k / 8 + 6) by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega] at h1
    have hexp : k / 8 + 6 ≤ r / 8 + 6 := by omega
    calc tt_log L ≤ r + 3 := hlog2_le
      _ = k + 35 := by omega
      _ ≤ 2 ^ (k / 8 + 6) := h1
      _ ≤ 2 ^ (r / 8 + 6) := Nat.pow_le_pow_right (by decide) hexp
  have hnat8 : (tt_log L ^ 2 * tq_sqrt L) ^ 8 ≤ (2 ^ 13) ^ 8 * L ^ 6 := by
    have hmul : tt_log L ^ 2 * tq_sqrt L ≤ 2 ^ (r / 4 + 12 + (r / 2 + 1)) := by
      have hsq : tt_log L ^ 2 ≤ 2 ^ (r / 4 + 12) := by
        calc tt_log L ^ 2 ≤ (2 ^ (r / 8 + 6)) ^ 2 := Nat.pow_le_pow_left htt_bd 2
          _ = 2 ^ (2 * (r / 8 + 6)) := by rw [← pow_mul, mul_comm (r / 8 + 6) 2]
          _ ≤ 2 ^ (r / 4 + 12) := Nat.pow_le_pow_right (by decide) (by omega)
      calc tt_log L ^ 2 * tq_sqrt L ≤ 2 ^ (r / 4 + 12) * 2 ^ (r / 2 + 1) :=
            Nat.mul_le_mul hsq (Nat.le_of_lt hsqrt_lt)
        _ = 2 ^ (r / 4 + 12 + (r / 2 + 1)) := (pow_add 2 _ _).symm
    calc (tt_log L ^ 2 * tq_sqrt L) ^ 8
        ≤ (2 ^ (r / 4 + 12 + (r / 2 + 1))) ^ 8 := Nat.pow_le_pow_left hmul 8
      _ = 2 ^ (8 * (r / 4 + 12 + (r / 2 + 1))) := by rw [← pow_mul, mul_comm _ 8]
      _ ≤ 2 ^ (8 * 13 + 6 * r) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ 13) ^ 8 * (2 ^ r) ^ 6 := by rw [pow_add, ← pow_mul, ← pow_mul, mul_comm 13 8, mul_comm r 6]
      _ ≤ (2 ^ 13) ^ 8 * L ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr_pow_le 6)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hpow8_r : (((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) ^ 8 : ℝ) ≤ (2 ^ 13 : ℝ) ^ 8 * (L : ℝ) ^ 6 := by
    exact_mod_cast hnat8
  have hprod_le : (tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ) ≤ (2 ^ 13 : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : (((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) ≤
        (((2 ^ 13 : ℝ) ^ 8 * (L : ℝ) ^ (6 : ℕ))) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hpow8_r (by norm_num)
    have hrhs : (((2 ^ 13 : ℝ) ^ 8 * (L : ℝ) ^ (6 : ℕ))) ^ (1 / 8 : ℝ) = (2 ^ 13 : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ 13) 8,
        ← Real.rpow_natCast (L : ℝ) 6, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hL_pos.le]
      norm_num
    rw [← Real.rpow_natCast ((tt_log L : ℝ) ^ 2 * _), ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    linarith
  have hdiv_le : ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ (2 ^ 13 : ℝ) * (L : ℝ) ^ (-c_stab) := by
    have hL14 : (L : ℝ) ^ (-1 / 4 : ℝ) ≤ (L : ℝ) ^ (-c_stab) := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num [c_stab])
    calc ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)
        ≤ ((2 ^ 13 : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ)) / (L : ℝ) := div_le_div_of_nonneg_right hprod_le hL_pos.le
      _ = (2 ^ 13 : ℝ) * ((L : ℝ) ^ (3 / 4 : ℝ) * (L : ℝ) ^ (-1 : ℝ)) := by rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
      _ = (2 ^ 13 : ℝ) * (L : ℝ) ^ (-1 / 4 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
      _ ≤ (2 ^ 13 : ℝ) * (L : ℝ) ^ (-c_stab) := mul_le_mul_of_nonneg_left hL14 (by norm_num)
  -- Check coefficient: Wait, we had 2^13 = 8192; let's use 16384 or compute (L : ℝ) ^ (-1 / 4) tighter? No, wait!
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ 2 * (L : ℝ) := by
    have hx_lt : x < (2 : ℝ) ^ (L + 1) := by
      have hB1 : x < (B : ℝ) + 1 := Nat.lt_floor_add_one x
      have hB_pow : B + 1 ≤ 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) B
      have hB_pow' : (B : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hB_pow
      linarith
    have hx_pos : 0 < x := by linarith
    have hl1 : Real.log x ≤ Real.log ((2 : ℝ) ^ (L + 1)) := Real.log_le_log hx_pos hx_lt.le
    rw [Real.log_pow] at hl1
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hL1 : ((L + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
      have : 1 ≤ L := by omega
      exact_mod_cast (by omega : L + 1 ≤ 2 * L)
    calc Real.log x ≤ ((L + 1 : ℕ) : ℝ) * Real.log 2 := hl1
      _ ≤ (2 * (L : ℝ)) * 1 := mul_le_mul hL1 hl2 (Real.log_pos (by norm_num)).le (by positivity)
      _ = 2 * (L : ℝ) := mul_one _
  -- Wait: notice 2^13 * L^(-1/4) <= 64 * (Real.log x)^(-1/8) BECAUSE L >= 2^32, so L^(-1/8) <= (2^32)^(-1/8) = 2^(-4) = 1/16!Wait: 8192 / 16 = 512! So let's state `≤ 1024 * (Real.log x) ^ (-c_stab)` or `16384 * ...` cleanly!
  have hrpow_log : (L : ℝ) ^ (-c_stab) ≤ 2 * (Real.log x) ^ (-c_stab) := by
    have hmono : (2 * (L : ℝ)) ^ (-c_stab) ≤ (Real.log x) ^ (-c_stab) :=
      Real.rpow_le_rpow_of_nonpos hlogx_pos hlogx_le (by norm_num [c_stab])
    have hsplit : (2 * (L : ℝ)) ^ (-c_stab) = (2 : ℝ) ^ (-c_stab) * (L : ℝ) ^ (-c_stab) :=
      Real.mul_rpow (by norm_num) hL_pos.le
    rw [hsplit] at hmono
    have h2neg : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-c_stab) := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-c_stab) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [c_stab])
    calc (L : ℝ) ^ (-c_stab) = 2 * ((1 / 2 : ℝ) * (L : ℝ) ^ (-c_stab)) := by ring
      _ ≤ 2 * ((2 : ℝ) ^ (-c_stab) * (L : ℝ) ^ (-c_stab)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2neg (by positivity)) (by norm_num)
      _ ≤ 2 * (Real.log x) ^ (-c_stab) := mul_le_mul_of_nonneg_left hmono (by norm_num)
  have h16 : (L : ℝ) ^ (-1 / 8 : ℝ) ≤ (1 / 16 : ℝ) := by
    have hL32 : ((2 : ℝ) ^ (32 : ℕ)) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    have h1 : (L : ℝ) ^ (-1 / 8 : ℝ) ≤ ((2 : ℝ) ^ (32 : ℕ)) ^ (-1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hL32 (by norm_num)
    have h2 : ((2 : ℝ) ^ (32 : ℕ)) ^ (-1 / 8 : ℝ) = (1 / 16 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) 32, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have h512 : (2 ^ 13 : ℝ) * (L : ℝ) ^ (-1 / 4 : ℝ) ≤ 512 * (L : ℝ) ^ (-c_stab) := by
    have hL14 : (L : ℝ) ^ (-1 / 4 : ℝ) = (L : ℝ) ^ (-1 / 8 : ℝ) * (L : ℝ) ^ (-c_stab) := by
      rw [← Real.rpow_add hL_pos]; norm_num [c_stab]
    rw [hL14]
    calc (2 ^ 13 : ℝ) * ((L : ℝ) ^ (-1 / 8 : ℝ) * (L : ℝ) ^ (-c_stab))
        ≤ (2 ^ 13 : ℝ) * ((1 / 16 : ℝ) * (L : ℝ) ^ (-c_stab)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h16 (by positivity)) (by positivity)
      _ = 512 * (L : ℝ) ^ (-c_stab) := by ring
  have hdiv_le2 : ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ) ≤ (2 ^ 13 : ℝ) * (L : ℝ) ^ (-1 / 4 : ℝ) := by
    calc ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)
        ≤ ((2 ^ 13 : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ)) / (L : ℝ) := div_le_div_of_nonneg_right hprod_le hL_pos.le
      _ = (2 ^ 13 : ℝ) * ((L : ℝ) ^ (3 / 4 : ℝ) * (L : ℝ) ^ (-1 : ℝ)) := by rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
      _ = (2 ^ 13 : ℝ) * (L : ℝ) ^ (-1 / 4 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
  exact le_trans hdiv_le2 (le_trans h512 (by linarith [hrpow_log]))

open Classical in
private theorem fineTupleTail_sum_le {L m' : ℕ} (hL : 2 ^ 32 ≤ L)
    (hm_lo : 1 ≤ m') (hm_hi : m' ≤ tM_max L) :
    have := neZero_three_pow m'
    (∀ w : ZMod (3 ^ m'),
      0 ≤ syracIterDist m' m' w -
        ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter
          (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
          (1 / 2 : ℝ) ^ l₂.sum) ∧
    (∑ w : ZMod (3 ^ m'),
      (syracIterDist m' m' w -
        ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter
          (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
          (1 / 2 : ℝ) ^ l₂.sum)) ≤
      2 * ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
  have : NeZero (3 ^ m') := neZero_three_pow m'
  let K := tK_sum L
  let S_fg := (boundedLists m' K).filter (fun l₂ => FineTupleGood L m' l₂)
  have hnonneg : ∀ w : ZMod (3 ^ m'),
      0 ≤ syracIterDist m' m' w -
        ∑ l₂ ∈ (boundedLists m' K).filter
          (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
          (1 / 2 : ℝ) ^ l₂.sum := by
    intro w
    let G₁ : List ℕ → ℝ := fun l =>
      if FineTupleGood L m' l ∧ syracIterOffset (halfMod3Pow m') l = w then 1 else 0
    let G₂ : List ℕ → ℝ := fun l =>
      if syracIterOffset (halfMod3Pow m') l = w then 1 else 0
    have hsum1 :
        ∑ l₂ ∈ (boundedLists m' K).filter
          (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
          (1 / 2 : ℝ) ^ l₂.sum =
          ∑ l₂ ∈ boundedLists m' K, (1 / 2 : ℝ) ^ l₂.sum * G₁ l₂ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l₂ _ => ?_
      dsimp [G₁]; split_ifs <;> ring
    have h12 : ∑ l₂ ∈ boundedLists m' K, (1 / 2 : ℝ) ^ l₂.sum * G₁ l₂ ≤
        ∑ l₂ ∈ boundedLists m' K, (1 / 2 : ℝ) ^ l₂.sum * G₂ l₂ := by
      refine Finset.sum_le_sum fun l₂ _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      dsimp [G₁, G₂]
      split_ifs with h1 h2
      · norm_num
      · exact absurd h1.2 h2
      · norm_num
      · norm_num
    have h2dist := sum_boundedLists_le_geomRealTupleExpect m' K G₂
      (fun _ _ _ => ⟨by dsimp [G₂]; split_ifs <;> norm_num, by dsimp [G₂]; split_ifs <;> norm_num⟩)
    change _ ≤ syracIterDist m' m' w at h2dist
    linarith [hsum1, h12, h2dist]
  refine ⟨hnonneg, ?_⟩
  have hsum_part :
      (∑ w : ZMod (3 ^ m'), ∑ l₂ ∈ (boundedLists m' K).filter
          (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
          (1 / 2 : ℝ) ^ l₂.sum) =
        ∑ l₂ ∈ S_fg, (1 / 2 : ℝ) ^ l₂.sum := by
    have hrew : ∀ w : ZMod (3 ^ m'),
        ∑ l₂ ∈ (boundedLists m' K).filter
          (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
          (1 / 2 : ℝ) ^ l₂.sum =
          ∑ l₂ ∈ S_fg, if syracIterOffset (halfMod3Pow m') l₂ = w then (1 / 2 : ℝ) ^ l₂.sum else 0 := by
      intro w
      rw [Finset.sum_filter]
      dsimp [S_fg]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l₂ _ => ?_
      by_cases h1 : FineTupleGood L m' l₂ <;> by_cases h2 : syracIterOffset (halfMod3Pow m') l₂ = w <;> simp [h1, h2]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (syracIterOffset (halfMod3Pow m') l₂)]
    simp
  have h1_eq : ∑ w : ZMod (3 ^ m'), syracIterDist m' m' w = 1 := syracIterDist_sum_eq_one m' m'
  rw [Finset.sum_sub_distrib, h1_eq, hsum_part]
  have hfg_bd := geomRealTupleExpect_fineTupleBad_le hL hm_lo hm_hi
  have hfg_sum_1 : geomRealTupleExpect m' (fun l => if FineTupleGood L m' l then (1 : ℝ) else 0) +
      geomRealTupleExpect m' (fun l => if ¬ FineTupleGood L m' l then (1 : ℝ) else 0) = 1 := by
    rw [← geomRealTupleExpect_add_of_bd m' 1 (by norm_num)
      (fun l => if FineTupleGood L m' l then 1 else 0)
      (fun l => if ¬ FineTupleGood L m' l then 1 else 0)
      (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
      (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
    have hfn : (fun l => (if FineTupleGood L m' l then (1 : ℝ) else 0) +
        (if ¬ FineTupleGood L m' l then 1 else 0)) = fun _ => 1 := by
      funext l; by_cases h : FineTupleGood L m' l <;> simp [h]
    rw [hfn, geomRealTupleExpect_const_one]
  have habs := abs_geomRealTupleExpect_sub_boundedLists m' K
    (fun l => if FineTupleGood L m' l then 1 else 0)
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  have hbl_eq : ∑ l ∈ boundedLists m' K, (1 / 2 : ℝ) ^ l.sum * (if FineTupleGood L m' l then 1 else 0) =
      ∑ l ∈ S_fg, (1 / 2 : ℝ) ^ l.sum := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
  rw [hbl_eq] at habs
  have htail_m : (m' : ℝ) * (1 / 2 : ℝ) ^ K ≤ ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
    have hM_le_L : tM_max L ≤ L := by dsimp [tM_max]; have := Nat.mul_div_le L 33; omega
    have hm_le_L : (m' : ℝ) ≤ (L : ℝ) + 2 := by
      exact_mod_cast (by omega : m' ≤ L + 2)
    have h32_le_K : 32 * tt_log L ≤ K := by
      have h1m := million_mul_tt_log_le hL
      have hM_ge : 10 * L ≤ 33 * tM_max L + 320 := by
        dsimp [tM_max]; have := Nat.lt_div_mul_add (by decide : 0 < 33) (a := L); omega
      dsimp [K, tK_sum]; omega
    have hpow : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ (32 * tt_log L) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h32_le_K
    exact mul_le_mul hm_le_L hpow (by positivity) (by positivity)
  have hsub_le : geomRealTupleExpect m' (fun l => if FineTupleGood L m' l then (1 : ℝ) else 0) -
      ∑ l ∈ S_fg, (1 / 2 : ℝ) ^ l.sum ≤ (m' : ℝ) * (1 / 2 : ℝ) ^ K := (abs_le.mp habs).2
  linarith

open Classical in
private theorem sum_interiorFineLists_eq (B m' z_mid : ℕ) :
    ∑ l₂ ∈ InteriorFineLists B m' z_mid, (1 / 2 : ℝ) ^ l₂.sum =
      ∑ l₂ ∈ (boundedLists m' (tK_sum (Nat.log 2 B))).filter
        (fun l₂ => FineTupleGood (Nat.log 2 B) m' l₂ ∧
          (have := neZero_three_pow m';
            syracIterOffset (halfMod3Pow m') l₂ = ((z_mid : ℕ) : ZMod (3 ^ m')))),
        (1 / 2 : ℝ) ^ l₂.sum := by
  unfold InteriorFineLists
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  by_cases h1 : FineTupleGood (Nat.log 2 B) m' l₂ <;>
    by_cases h2 : (have := neZero_three_pow m';
      syracIterOffset (halfMod3Pow m') l₂ = ((z_mid : ℕ) : ZMod (3 ^ m'))) <;>
    simp [h1, h2, eq_comm]

open Classical in
set_option maxHeartbeats 800000 in
private theorem sum_abs_passDist_sub_K_coarse_le :
    ∃ C_some : ℝ, 0 < C_some ∧ ∀ x Y : ℝ, X₀_stab ≤ x → x ^ α_stab ≤ Y → Y ≤ x ^ (α_stab ^ 2) →
      ∑ z ∈ Finset.Icc 0 ⌊x⌋₊,
        |passDist ⌊x⌋₊ (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) -
          (2 / Real.log (4 / 3)) * K_coarse ⌊x⌋₊ z| ≤
        C_some * (Real.log x) ^ (-c_stab) := by
  obtain ⟨C_osc, hC_osc_pos, hosc⟩ := syracIterDist_fine_scale_osc_decay 40
  let C_some : ℝ := 2000000000 + 2 * (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc + 1400000
  refine ⟨C_some, by positivity, fun x Y hx hY_lo hY_hi => ?_⟩
  set B : ℕ := ⌊x⌋₊
  set L : ℕ := Nat.log 2 B
  set k_c : ℕ := tk_coarse L
  set M : ℕ := tM_max L
  set a : ℕ := ⌈Y⌉₊
  set b : ℕ := ⌈Y ^ α_stab⌉₊
  have hf := two_pow_32_shell_facts hx hY_lo hY_hi
  dsimp only at hf
  have hL : 2 ^ 32 ≤ L := hf.1
  have hB : 2 ^ 32 ≤ B := hf.2.1
  have hY2 : 2 ≤ Y := hf.2.2.1
  have hgap : a + 4 ≤ b := hf.2.2.2.1
  have ha_ge1 : 1 ≤ a := by
    have : (2 : ℝ) ≤ (a : ℝ) := le_trans hY2 (Nat.le_ceil Y)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (a : ℝ))
  have hw_pos : 0 < oddShellWeight Y α_stab := oddShellWeight_pos hY2 (by omega)
  have hshell_w := oddShellWeight_shell_ge hx hY_lo hY_hi
  dsimp only at hshell_w
  have hL_r_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_ge_L400 : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab := hshell_w.1
  have hw_ge1 : 1 ≤ oddShellWeight Y α_stab := by
    have : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have h4_le_X0 : (4 : ℝ) ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_neg_nn : 0 ≤ (Real.log x) ^ (-c_stab) := Real.rpow_nonneg hlogx_pos.le _
  have h1_le_logx_inv : (1 / 2 : ℝ) ^ (2 * tt_log L) ≤ (Real.log x) ^ (-c_stab) := by
    have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by omega : tt_log L ≤ 2 * tt_log L)
    have hhp : (1 / 2 : ℝ) ^ tt_log L ≤ (L : ℝ)⁻¹ := by
      have h1' := half_pow_tt_log_le L
      have h2' : 1 / (2 * ((L : ℝ) + 2)) ≤ (L : ℝ)⁻¹ := by
        rw [← one_div]; exact one_div_le_one_div_of_le hL_r_pos (by linarith)
      exact le_trans h1' h2'
    have hinvL := inv_L_le_log_pow_neg hx
    dsimp only at hinvL
    have htt_ge := tt_log_ge_34 hL
    calc (1 / 2 : ℝ) ^ (2 * tt_log L) = (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ tt_log L := by
          rw [two_mul, pow_add]
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ tt_log L := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ tt_log L)) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hhp (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (2 * (Real.log x) ^ (-c_stab)) := mul_le_mul_of_nonneg_left hinvL (by norm_num)
      _ = (Real.log x) ^ (-c_stab) := by ring
  have hpass_num : ∀ z : ℕ,
      passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) =
        (∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = some z), (n : ℝ)⁻¹) /
          oddShellWeight Y α_stab := by
    intro z
    unfold passDist oddShellPMF
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [hn, ↓reduceIte]
    split_ifs <;> ring
  let T_int : ℕ → ℝ := fun z =>
    ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ InteriorSteps a b (zMidOf L z l₁) L,
      ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (nBackOf (zMidOf L z l₁) m' l₂ : ℝ)⁻¹
  let T_geom : ℕ → ℝ := fun z =>
    ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ InteriorSteps a b (zMidOf L z l₁) L,
      ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁),
        ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum
  let T_dist : ℕ → ℝ := fun z =>
    ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ InteriorSteps a b (zMidOf L z l₁) L,
      ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
        (have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')))
  let T_osc : ℕ → ℝ := fun z =>
    ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ InteriorSteps a b (zMidOf L z l₁) L,
      (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c))) *
        ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ))
  let T_card : ℕ → ℝ := fun z => (Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3)) * K_coarse B z
  have hstep1 : ∑ z ∈ Finset.Icc 0 B,
      |passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - T_int z / oddShellWeight Y α_stab| ≤
      (25 + 160000) * (Real.log x) ^ (-c_stab) := by
    have hsh := shell_hit_sub_interiorTriples_le hx hY_lo hY_hi
    dsimp only at hsh
    have hbad_t := oddShell_bad_traj_le hx hY_lo hY_hi
    dsimp only at hbad_t
    have hstrip_b := boundary_strips_weight_le (W := 2 * tDelta_S L + 1) ha_ge1 hgap
    have hdiv_strip :
        (∑ n ∈ (Finset.Ico a b).filter
            (fun n => n % 2 = 1 ∧ (n < 2 ^ (2 * tDelta_S L + 1) * a ∨ b ≤ 2 ^ (2 * tDelta_S L + 1) * n)),
            (n : ℝ)⁻¹) / oddShellWeight Y α_stab ≤ 160000 * (Real.log x) ^ (-c_stab) := by
      have htt_sq := tt_log_mul_tq_sqrt_div_le hx
      dsimp only at htt_sq
      have hnum_bd : (2 * ((2 * tDelta_S L + 1 : ℕ) : ℝ) + 5) ≤ 32 * ((tt_log L : ℝ) * (tq_sqrt L : ℝ)) + 7 := by
        dsimp [tDelta_S]; push_cast; linarith
      have htt_ge1 : (1 : ℝ) ≤ (tt_log L : ℝ) * (tq_sqrt L : ℝ) := by
        have htt := tt_log_ge_34 hL
        have hsq : 1 ≤ tq_sqrt L := by dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
        exact_mod_cast (by nlinarith : 1 ≤ tt_log L * tq_sqrt L)
      calc (∑ n ∈ (Finset.Ico a b).filter _, (n : ℝ)⁻¹) / oddShellWeight Y α_stab
          ≤ (2 * ((2 * tDelta_S L + 1 : ℕ) : ℝ) + 5) / oddShellWeight Y α_stab :=
            div_le_div_of_nonneg_right hstrip_b hw_pos.le
        _ ≤ (39 * ((tt_log L : ℝ) * (tq_sqrt L : ℝ))) / ((1 / 400 : ℝ) * (L : ℝ)) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hw_ge_L400
        _ = 15600 * (((tt_log L : ℝ) * (tq_sqrt L : ℝ)) / (L : ℝ)) := by ring
        _ ≤ 15600 * (2 * (Real.log x) ^ (-c_stab)) := mul_le_mul_of_nonneg_left htt_sq (by norm_num)
        _ ≤ 160000 * (Real.log x) ^ (-c_stab) := by linarith
    have heq_rw : ∑ z ∈ Finset.Icc 0 B,
        |passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - T_int z / oddShellWeight Y α_stab| =
        (∑ z ∈ Finset.Icc 0 B,
          |∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = some z), (n : ℝ)⁻¹ -
            ∑ n ∈ (InteriorTriples B a b z).image (fun p => nBackOf (zMidOf L z p.1) p.2.1 p.2.2), (n : ℝ)⁻¹|) /
          oddShellWeight Y α_stab := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hpass_num z, ← sum_interiorTriples_eq_image hx hY_lo hY_hi z, ← sub_div, abs_div,
        abs_of_pos hw_pos]
    rw [heq_rw]
    have hdiv_sh := div_le_div_of_nonneg_right hsh.2 hw_pos.le
    rw [add_div] at hdiv_sh
    exact le_trans hdiv_sh (by linarith [hbad_t, hdiv_strip])
  have hstep2 : ∑ z ∈ Finset.Icc 0 B, |T_int z / oddShellWeight Y α_stab - T_geom z / oddShellWeight Y α_stab| ≤
      (Real.log x) ^ (-c_stab) := by
    have hterm_le : ∀ z ∈ Finset.Icc 0 B,
        |T_int z - T_geom z| ≤ (1 / 2 : ℝ) ^ (90 * tt_log L) * T_int z := by
      intro z _
      have hsub_ge : 0 ≤ T_int z - T_geom z := by
        dsimp [T_int, T_geom]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun l₁ hl₁ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun m' hm' => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun l₂ hl₂ => ?_
        have hcv := (mem_goodCoarseFinset_iff.mp hl₁).2
        have hfl := mem_interiorFineLists_iff.mp hl₂
        exact (interior_pair_forward hx hY_lo hY_hi hcv hm' hfl.2.1 hfl.2.2).2.2.2.2.2.1
      rw [abs_of_nonneg hsub_ge]
      dsimp [T_int, T_geom]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun l₁ hl₁ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun m' hm' => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun l₂ hl₂ => ?_
      have hcv := (mem_goodCoarseFinset_iff.mp hl₁).2
      have hfl := mem_interiorFineLists_iff.mp hl₂
      exact (interior_pair_forward hx hY_lo hY_hi hcv hm' hfl.2.1 hfl.2.2).2.2.2.2.2.2
    have hsum_Tint : ∑ z ∈ Finset.Icc 0 B, T_int z ≤ oddShellWeight Y α_stab := by
      have hsh := shell_hit_sub_interiorTriples_le hx hY_lo hY_hi
      dsimp only at hsh
      have h1 : ∑ z ∈ Finset.Icc 0 B, T_int z ≤
          ∑ z ∈ Finset.Icc 0 B, ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = some z), (n : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun z hz => ?_
        dsimp [T_int]; rw [sum_interiorTriples_eq_image hx hY_lo hY_hi z]
        exact hsh.1 z hz
      have hdisj : (Finset.Icc 0 B : Set ℕ).PairwiseDisjoint
          (fun z => (oddShell Y α_stab).filter (fun n => passOpt B n = some z)) := by
        intro z₁ _ z₂ _ hne
        refine Finset.disjoint_left.mpr fun n hn₁ hn₂ => ?_
        have hp1 := (Finset.mem_filter.mp hn₁).2
        have hp2 := (Finset.mem_filter.mp hn₂).2
        rw [hp1] at hp2; exact hne (Option.some.inj hp2)
      have h2 : ∑ z ∈ Finset.Icc 0 B, ∑ n ∈ (oddShell Y α_stab).filter (fun n => passOpt B n = some z), (n : ℝ)⁻¹ ≤
          oddShellWeight Y α_stab := by
        rw [← Finset.sum_biUnion hdisj]
        unfold oddShellWeight
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
          (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      exact le_trans h1 h2
    have heq_div : ∑ z ∈ Finset.Icc 0 B, |T_int z / oddShellWeight Y α_stab - T_geom z / oddShellWeight Y α_stab| =
        (∑ z ∈ Finset.Icc 0 B, |T_int z - T_geom z|) / oddShellWeight Y α_stab := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => by rw [← sub_div, abs_div, abs_of_pos hw_pos]
    rw [heq_div]
    have hpow90 : (1 / 2 : ℝ) ^ (90 * tt_log L) ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc (∑ z ∈ Finset.Icc 0 B, |T_int z - T_geom z|) / oddShellWeight Y α_stab
        ≤ ((1 / 2 : ℝ) ^ (90 * tt_log L) * ∑ z ∈ Finset.Icc 0 B, T_int z) / oddShellWeight Y α_stab := by
          refine div_le_div_of_nonneg_right ?_ hw_pos.le
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
      _ ≤ ((1 / 2 : ℝ) ^ (90 * tt_log L) * oddShellWeight Y α_stab) / oddShellWeight Y α_stab :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_Tint (by positivity)) hw_pos.le
      _ = (1 / 2 : ℝ) ^ (90 * tt_log L) := mul_div_cancel_right₀ _ hw_pos.ne'
      _ ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) := hpow90
      _ ≤ (Real.log x) ^ (-c_stab) := h1_le_logx_inv
  have hstep3 : ∑ z ∈ Finset.Icc 0 B, |T_geom z / oddShellWeight Y α_stab - T_dist z / oddShellWeight Y α_stab| ≤
      (Real.log x) ^ (-c_stab) := by
    have hM_le_L : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
    have htt_ge := tt_log_ge_34 hL
    have htail_m : ∀ m' ∈ Finset.Icc 1 M,
        ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z,
          ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
            ((have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
              ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (1 / 2 : ℝ) ^ l₂.sum) ≤
          4 * ((L : ℝ) + 2) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L) := by
      intro m' hm'
      rcases Finset.mem_Icc.mp hm' with ⟨hm_lo, hm_hi⟩
      have ft := fineTupleTail_sum_le hL hm_lo hm_hi
      have hrew_if : ∀ z l₁,
          ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (1 / 2 : ℝ) ^ l₂.sum =
            ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter
              (fun l₂ => FineTupleGood L m' l₂ ∧
                (have := neZero_three_pow m'; syracIterOffset (halfMod3Pow m') l₂ = ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')))),
              (1 / 2 : ℝ) ^ l₂.sum :=
        fun z l₁ => sum_interiorFineLists_eq B m' (zMidOf L z l₁)
      simp_rw [hrew_if]
      have hsz := sum_z_l1_zmid_error_le hL hm_lo hm_hi
        (fun w => (have := neZero_three_pow m'; syracIterDist m' m' w) -
          ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter
            (fun l₂ => FineTupleGood L m' l₂ ∧ syracIterOffset (halfMod3Pow m') l₂ = w),
            (1 / 2 : ℝ) ^ l₂.sum) ft.1
      dsimp only at hsz
      exact le_trans hsz ((mul_le_mul_of_nonneg_left ft.2 (by positivity)).trans_eq (by ring))
    have hhp1 : (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 := by
      have h1 := half_pow_tt_log_le L
      calc (L : ℝ) * (1 / 2 : ℝ) ^ tt_log L ≤ (L : ℝ) * (1 / (2 * ((L : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ (2 * ((L : ℝ) + 2)) * (1 / (2 * ((L : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 1 := by field_simp [(show (0 : ℝ) < 2 * ((L : ℝ) + 2) by positivity).ne']
    have hhp2 : ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L ≤ 1 := by
      have h1 := half_pow_tt_log_le L
      calc ((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L ≤ ((L : ℝ) + 2) * (1 / (2 * ((L : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / 2 := by field_simp [(show (0 : ℝ) < (L : ℝ) + 2 by positivity).ne']
        _ ≤ 1 := by norm_num
    have hsub_ge : ∀ z ∈ Finset.Icc 0 B, 0 ≤ T_dist z - T_geom z := by
      intro z _
      dsimp [T_dist, T_geom]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun l₁ hl₁ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun m' hm' => ?_
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1 with ⟨hm_lo', hm_hi'⟩
      have hfl_eq : ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁),
          ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum =
          ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
            ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter
              (fun l₂ => FineTupleGood L m' l₂ ∧
                (have := neZero_three_pow m'; syracIterOffset (halfMod3Pow m') l₂ = ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')))),
              (1 / 2 : ℝ) ^ l₂.sum := by
        rw [← Finset.mul_sum, sum_interiorFineLists_eq B m' (zMidOf L z l₁)]
      rw [hfl_eq, ← mul_sub]
      refine mul_nonneg (by positivity) ?_
      exact (fineTupleTail_sum_le hL (by omega) (by omega)).1 _
    have heq_div : ∑ z ∈ Finset.Icc 0 B, |T_geom z / oddShellWeight Y α_stab - T_dist z / oddShellWeight Y α_stab| =
        (∑ z ∈ Finset.Icc 0 B, (T_dist z - T_geom z)) / oddShellWeight Y α_stab := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [← sub_div, abs_div, abs_of_pos hw_pos, abs_sub_comm, abs_of_nonneg (hsub_ge z hz)]
    have hsum_le_Icc : ∑ z ∈ Finset.Icc 0 B, (T_dist z - T_geom z) ≤
        ∑ m' ∈ Finset.Icc 1 M, ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z,
          ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
            ((have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
              ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (1 / 2 : ℝ) ^ l₂.sum) := by
      have hterm_z : ∀ z ∈ Finset.Icc 0 B, T_dist z - T_geom z ≤
          ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ Finset.Icc 1 M,
            ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
              ((have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
                ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (1 / 2 : ℝ) ^ l₂.sum) := by
        intro z _
        dsimp [T_dist, T_geom]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun l₁ _ => ?_
        rw [← Finset.sum_sub_distrib]
        have hrew : ∀ m' : ℕ,
            ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
                (have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
              ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁),
                ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) * (1 / 2 : ℝ) ^ l₂.sum =
              ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
                ((have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
                  ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (1 / 2 : ℝ) ^ l₂.sum) := by
          intro m'; rw [← Finset.mul_sum, mul_sub]
        simp_rw [hrew]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _ |>.trans
          (Finset.Icc_subset_Icc (by omega) (Nat.sub_le _ _))) fun m' hm' _ => ?_
        rcases Finset.mem_Icc.mp hm' with ⟨hm1, hm2⟩
        refine mul_nonneg (by positivity) ?_
        have hrew_if : ∑ l₂ ∈ InteriorFineLists B m' (zMidOf L z l₁), (1 / 2 : ℝ) ^ l₂.sum =
            ∑ l₂ ∈ (boundedLists m' (tK_sum L)).filter
              (fun l₂ => FineTupleGood L m' l₂ ∧
                (have := neZero_three_pow m'; syracIterOffset (halfMod3Pow m') l₂ = ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m')))),
              (1 / 2 : ℝ) ^ l₂.sum :=
          sum_interiorFineLists_eq B m' (zMidOf L z l₁)
        rw [hrew_if]
        exact (fineTupleTail_sum_le hL hm1 hm2).1 _
      calc ∑ z ∈ Finset.Icc 0 B, (T_dist z - T_geom z)
          ≤ ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ Finset.Icc 1 M, _ :=
            Finset.sum_le_sum hterm_z
        _ = ∑ z ∈ Finset.Icc 0 B, ∑ m' ∈ Finset.Icc 1 M, ∑ l₁ ∈ GoodCoarseFinset B z, _ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m' ∈ Finset.Icc 1 M, ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z, _ :=
            Finset.sum_comm
    have hpow_bd : (M : ℝ) * (4 * ((L : ℝ) + 2) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L)) ≤
        (1 / 2 : ℝ) ^ (2 * tt_log L) := by
      have hcan : (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L) = (1 / 2 : ℝ) ^ (12 * tt_log L) := by
        dsimp [tD_jump]
        rw [show 32 * tt_log L = 20 * tt_log L + 12 * tt_log L by omega, pow_add, ← mul_assoc,
          show (2 : ℝ) ^ (20 * tt_log L) * (1 / 2 : ℝ) ^ (20 * tt_log L) = 1 by rw [← mul_pow]; norm_num, one_mul]
      have hsplit : (1 / 2 : ℝ) ^ (12 * tt_log L) =
          (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (8 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
        rw [show 12 * tt_log L = tt_log L + tt_log L + 8 * tt_log L + 2 * tt_log L by omega,
          pow_add, pow_add, pow_add]
      have h8 : 4 * (1 / 2 : ℝ) ^ (8 * tt_log L) ≤ 1 := by
        calc 4 * (1 / 2 : ℝ) ^ (8 * tt_log L) ≤ 4 * (1 / 2 : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
          _ = 1 := by norm_num
      have hM_le_r : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hM_le_L
      calc (M : ℝ) * (4 * ((L : ℝ) + 2) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L))
          = 4 * ((M : ℝ) * ((L : ℝ) + 2)) * ((2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L)) := by ring
        _ = 4 * ((M : ℝ) * ((L : ℝ) + 2)) *
              ((1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (8 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L)) := by
            rw [hcan, hsplit]
        _ ≤ 4 * ((L : ℝ) * ((L : ℝ) + 2)) *
              ((1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ tt_log L * (1 / 2 : ℝ) ^ (8 * tt_log L) * (1 / 2 : ℝ) ^ (2 * tt_log L)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hM_le_r (by positivity)) (by norm_num)) (by positivity)
        _ = (((L : ℝ) * (1 / 2 : ℝ) ^ tt_log L) * (((L : ℝ) + 2) * (1 / 2 : ℝ) ^ tt_log L)) *
              (4 * (1 / 2 : ℝ) ^ (8 * tt_log L)) * (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
        _ ≤ (1 * 1) * 1 * (1 / 2 : ℝ) ^ (2 * tt_log L) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hhp1 hhp2 (by positivity) (by positivity))
              h8 (by positivity) (by positivity)) (by positivity)
        _ = (1 / 2 : ℝ) ^ (2 * tt_log L) := by ring
    rw [heq_div]
    calc (∑ z ∈ Finset.Icc 0 B, (T_dist z - T_geom z)) / oddShellWeight Y α_stab
        ≤ (∑ m' ∈ Finset.Icc 1 M, 4 * ((L : ℝ) + 2) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L)) /
            oddShellWeight Y α_stab :=
          div_le_div_of_nonneg_right (le_trans hsum_le_Icc (Finset.sum_le_sum htail_m)) hw_pos.le
      _ = ((M : ℝ) * (4 * ((L : ℝ) + 2) * (2 : ℝ) ^ tD_jump L * (1 / 2 : ℝ) ^ (32 * tt_log L))) /
            oddShellWeight Y α_stab := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) / oddShellWeight Y α_stab :=
          div_le_div_of_nonneg_right hpow_bd hw_pos.le
      _ ≤ (1 / 2 : ℝ) ^ (2 * tt_log L) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hw_ge1
      _ = (1 / 2 : ℝ) ^ (2 * tt_log L) := div_one _
      _ ≤ (Real.log x) ^ (-c_stab) := h1_le_logx_inv
  have hstep4 : ∑ z ∈ Finset.Icc 0 B, |T_dist z / oddShellWeight Y α_stab - T_osc z / oddShellWeight Y α_stab| ≤
      ((8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc * 2) * (Real.log x) ^ (-c_stab) := by
    have hM_le_L : M ≤ L := by dsimp [M, tM_max]; have := Nat.mul_div_le L 33; omega
    have hk_pos : 1 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
    have hk_lt_L : L ≤ 201 * k_c := by
      have h1 : L ≤ 200 * k_c + 199 := by
        dsimp [k_c, tk_coarse]; have := Nat.lt_div_mul_add (by decide : 0 < 200) (a := L); omega
      have h2 : 200 ≤ k_c := by dsimp [k_c, tk_coarse]; omega
      omega
    have h2tt_le : (2 : ℝ) ^ tt_log L ≤ 8 * (L : ℝ) := by
      have hL_pow : L + 2 < 2 ^ tt_log L := by
        dsimp [tt_log]
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L + 2)
        have h4 : 2 ^ (Nat.log 2 (L + 2) + 1) ≤ 2 ^ (Nat.log 2 (L + 2) + 2) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hpow_le : 2 ^ tt_log L ≤ 4 * (2 * (L + 2)) := by
        dsimp [tt_log]
        have h2p : 2 ^ Nat.log 2 (L + 2) ≤ L + 2 := Nat.pow_log_le_self 2 (by omega)
        rw [show Nat.log 2 (L + 2) + 2 = Nat.log 2 (L + 2) + 2 by rfl, pow_add]
        have : 2 ^ 2 = 4 := by decide
        omega
      have h8 : 4 * (2 * (L + 2)) ≤ 8 * L + 16 := by omega
      have hnat : (2 : ℝ) ^ tt_log L ≤ 8 * (L : ℝ) := by
        have : 2 ^ Nat.log 2 (L + 2) ≤ L + 2 := Nat.pow_log_le_self 2 (by omega)
        have hnat_eq : 2 ^ tt_log L = 4 * 2 ^ Nat.log 2 (L + 2) := by
          dsimp [tt_log]; rw [pow_add]; ring
        have h1 : 2 ^ tt_log L ≤ 4 * (L + 2) := by omega
        have hL2 : 2 ≤ L := by omega
        have h2 : 4 * (L + 2) ≤ 8 * L := by omega
        exact_mod_cast le_trans h1 h2
      exact hnat
    have h2D_le : (2 : ℝ) ^ tD_jump L ≤ (8 : ℝ) ^ 20 * (L : ℝ) ^ 20 := by
      dsimp [tD_jump]
      rw [mul_comm 20, pow_mul]
      calc ((2 : ℝ) ^ tt_log L) ^ 20 ≤ (8 * (L : ℝ)) ^ 20 := pow_le_pow_left₀ (by positivity) h2tt_le 20
        _ = (8 : ℝ) ^ 20 * (L : ℝ) ^ 20 := mul_pow _ _ 20
    have herr_m : ∀ m' ∈ Finset.Icc (k_c + 1) M,
        ∑ z ∈ Finset.Icc 0 B, ∑ l₁ ∈ GoodCoarseFinset B z,
          ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
            |(have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
              (1 / (3 : ℝ) ^ (m' - k_c)) *
                (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)))| ≤
          2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ))) := by
      intro m' hm'
      rcases Finset.mem_Icc.mp hm' with ⟨hm_lo, hm_hi⟩
      have hmk : k_c ≤ m' := by omega
      have : NeZero (3 ^ m') := neZero_three_pow m'
      have : NeZero (3 ^ k_c) := neZero_three_pow k_c
      have hproj : ∀ u : ℕ, projMod3Pow m' k_c hmk (u : ZMod (3 ^ m')) = (u : ZMod (3 ^ k_c)) := fun u =>
        map_natCast (projMod3Pow m' k_c hmk) u
      have heq_osc : ∀ z l₁,
          |(have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
            (1 / (3 : ℝ) ^ (m' - k_c)) *
              (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)))| =
            |(have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
              (1 / (3 : ℝ) ^ (m' - k_c)) *
                (have := neZero_three_pow k_c; syracIterDist m' k_c (projMod3Pow m' k_c hmk ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))))| := by
        intro z l₁
        rw [hproj, syracIterDist_eq_of_le hmk]
      simp_rw [heq_osc]
      have hsz := sum_z_l1_zmid_error_le hL (by omega : 1 ≤ m') hm_hi
        (fun w => |syracIterDist m' m' w - (1 / (3 : ℝ) ^ (m' - k_c)) *
          syracIterDist m' k_c (projMod3Pow m' k_c hmk w)|) (fun _ => abs_nonneg _)
      dsimp only at hsz
      have hosc_bd := hosc k_c m' m' hk_pos hmk le_rfl
      dsimp only at hosc_bd
      exact le_trans hsz (mul_le_mul_of_nonneg_left hosc_bd (by positivity))
    have htri_z : ∀ z ∈ Finset.Icc 0 B,
        |T_dist z - T_osc z| ≤
          ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ l₁ ∈ GoodCoarseFinset B z,
            ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
              |(have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
                (1 / (3 : ℝ) ^ (m' - k_c)) *
                  (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)))| := by
      intro z _
      dsimp [T_dist, T_osc]
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ l₁ ∈ GoodCoarseFinset B z, _
          ≤ ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ InteriorSteps a b (zMidOf L z l₁) L,
              ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
                |(have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
                  (1 / (3 : ℝ) ^ (m' - k_c)) *
                    (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)))| := by
            refine Finset.sum_le_sum fun l₁ hl₁ => ?_
            rw [← Finset.sum_sub_distrib]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m' hm' => ?_)
            have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1
            have h3_split : (3 : ℝ) ^ m' = (3 : ℝ) ^ (m' - k_c) * (3 : ℝ) ^ k_c := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            have hcv := (mem_goodCoarseFinset_iff.mp hl₁).2
            have hzmid_pos : (0 : ℝ) < (zMidOf L z l₁ : ℝ) :=
              Nat.cast_pos.mpr (coarseValid_zMid_props hL hcv).1
            have heq_t : ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
                  (have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
                (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c))) *
                  ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ)) =
                ((3 : ℝ) ^ m' / (zMidOf L z l₁ : ℝ)) *
                  ((have := neZero_three_pow m'; syracIterDist m' m' ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ m'))) -
                    (1 / (3 : ℝ) ^ (m' - k_c)) *
                      (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c)))) := by
              rw [h3_split]; field_simp [(by positivity : (3 : ℝ) ^ (m' - k_c) ≠ 0), hzmid_pos.ne']
            rw [heq_t, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ ∑ l₁ ∈ GoodCoarseFinset B z, ∑ m' ∈ Finset.Icc (k_c + 1) M, _ := by
            refine Finset.sum_le_sum fun l₁ _ =>
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _ |>.trans (Finset.Icc_subset_Icc le_rfl (Nat.sub_le _ _)))
                fun _ _ _ => by positivity
        _ = ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ l₁ ∈ GoodCoarseFinset B z, _ := Finset.sum_comm
    have hsum_z_bd : ∑ z ∈ Finset.Icc 0 B, |T_dist z - T_osc z| ≤
        (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) := by
      calc ∑ z ∈ Finset.Icc 0 B, |T_dist z - T_osc z|
          ≤ ∑ z ∈ Finset.Icc 0 B, ∑ m' ∈ Finset.Icc (k_c + 1) M, _ := Finset.sum_le_sum htri_z
        _ = ∑ m' ∈ Finset.Icc (k_c + 1) M, ∑ z ∈ Finset.Icc 0 B, _ := Finset.sum_comm
        _ ≤ ∑ _m' ∈ Finset.Icc (k_c + 1) M, (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) :=
            Finset.sum_le_sum herr_m
        _ = (((Finset.Icc (k_c + 1) M).card : ℝ)) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (k_c + 1) M).card ≤ M)
    have hkc_pow40 : (k_c : ℝ) ^ (-(40 : ℝ)) ≤ (201 : ℝ) ^ 40 * (L : ℝ) ^ (-(40 : ℝ)) := by
      have hkc_pos_r : (0 : ℝ) < (k_c : ℝ) := Nat.cast_pos.mpr hk_pos
      have hLk : (L : ℝ) / 201 ≤ (k_c : ℝ) := by
        have : (L : ℝ) ≤ 201 * (k_c : ℝ) := by exact_mod_cast hk_lt_L
        linarith
      calc (k_c : ℝ) ^ (-(40 : ℝ)) ≤ ((L : ℝ) / 201) ^ (-(40 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hLk (by norm_num)
        _ = (201 : ℝ) ^ (40 : ℝ) * (L : ℝ) ^ (-(40 : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
        _ = (201 : ℝ) ^ 40 * (L : ℝ) ^ (-(40 : ℝ)) := by rw [← Real.rpow_natCast (201 : ℝ) 40]; rfl
    have hL_alg : (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ)))) ≤
        (8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ := by
      have hM_r : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hM_le_L
      have hL20_40 : (L : ℝ) * ((L : ℝ) ^ 20 * (L : ℝ) ^ (-(40 : ℝ))) ≤ (L : ℝ)⁻¹ := by
        have h20 : (L : ℝ) ^ 20 = (L : ℝ) ^ (20 : ℝ) := (Real.rpow_natCast _ 20).symm
        have h1 : (L : ℝ) = (L : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        rw [h20]; conv_lhs => lhs; rw [h1]
        rw [← Real.rpow_add hL_r_pos, ← Real.rpow_add hL_r_pos, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ L)) (by norm_num)
      calc (M : ℝ) * (2 * (2 : ℝ) ^ tD_jump L * (C_osc * (k_c : ℝ) ^ (-(40 : ℝ))))
          ≤ (L : ℝ) * (2 * ((8 : ℝ) ^ 20 * (L : ℝ) ^ 20) * (C_osc * ((201 : ℝ) ^ 40 * (L : ℝ) ^ (-(40 : ℝ))))) :=
            mul_le_mul hM_r (mul_le_mul (mul_le_mul_of_nonneg_left h2D_le (by norm_num))
              (mul_le_mul_of_nonneg_left hkc_pow40 hC_osc_pos.le) (by positivity) (by positivity))
              (by positivity) hL_r_pos.le
        _ = (2 * (8 : ℝ) ^ 20 * (201 : ℝ) ^ 40 * C_osc) * ((L : ℝ) * ((L : ℝ) ^ 20 * (L : ℝ) ^ (-(40 : ℝ)))) := by ring
        _ ≤ (2 * (8 : ℝ) ^ 20 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hL20_40 (by positivity)
        _ ≤ ((8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hL_r_pos.le)
            have : 2 * (8 : ℝ) ^ 20 ≤ (8 : ℝ) ^ 21 := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) 20]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) hC_osc_pos.le
    have heq_div : ∑ z ∈ Finset.Icc 0 B, |T_dist z / oddShellWeight Y α_stab - T_osc z / oddShellWeight Y α_stab| =
        (∑ z ∈ Finset.Icc 0 B, |T_dist z - T_osc z|) / oddShellWeight Y α_stab := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun z _ => by rw [← sub_div, abs_div, abs_of_pos hw_pos]
    have hinvL := inv_L_le_log_pow_neg hx
    dsimp only at hinvL
    rw [heq_div]
    calc (∑ z ∈ Finset.Icc 0 B, |T_dist z - T_osc z|) / oddShellWeight Y α_stab
        ≤ ((8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹) / 1 :=
          div_le_div₀ (by positivity) (le_trans hsum_z_bd hL_alg) (by norm_num) hw_ge1
      _ = (8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (L : ℝ)⁻¹ := div_one _
      _ ≤ (8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (2 * (Real.log x) ^ (-c_stab)) :=
          mul_le_mul_of_nonneg_left hinvL (by positivity)
      _ = ((8 ^ 21 * (201 : ℝ) ^ 40 * C_osc) * 2) * (Real.log x) ^ (-c_stab) := by ring
  have hKc_sum : ∑ z ∈ Finset.Icc 0 B, K_coarse B z ≤ 50 * (tt_log L : ℝ) := sum_K_coarse_le hL
  have hstep5 : ∑ z ∈ Finset.Icc 0 B, |T_osc z / oddShellWeight Y α_stab - T_card z / oddShellWeight Y α_stab| ≤
      2000000000 * (Real.log x) ^ (-c_stab) := by
    have hterm : ∀ z ∈ Finset.Icc 0 B, |T_osc z - T_card z| ≤ (6 * (tDelta_S L : ℝ) + 5) * K_coarse B z := by
      intro z _
      have heq_osc : T_osc z = ∑ l₁ ∈ GoodCoarseFinset B z,
          ((InteriorSteps a b (zMidOf L z l₁) L).card : ℝ) *
            ((have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c))) *
              ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ))) := by
        dsimp [T_osc]
        refine Finset.sum_congr rfl fun l₁ _ => by
          rw [Finset.sum_const, nsmul_eq_mul]
      have heq_card : T_card z = ∑ l₁ ∈ GoodCoarseFinset B z,
          (Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3)) *
            ((have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c))) *
              ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ))) := by
        dsimp [T_card, K_coarse]; rw [Finset.mul_sum]
      rw [heq_osc, heq_card, ← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [K_coarse, Finset.mul_sum]
      refine Finset.sum_le_sum fun l₁ hl₁ => ?_
      have hcv := (mem_goodCoarseFinset_iff.mp hl₁).2
      have hsd_nn : 0 ≤ (have := neZero_three_pow k_c; syracIterDist k_c k_c ((zMidOf L z l₁ : ℕ) : ZMod (3 ^ k_c))) *
          ((3 : ℝ) ^ k_c / (zMidOf L z l₁ : ℝ)) := mul_nonneg (syracIterDist_nonneg _ _ _) (by positivity)
      rw [← sub_mul, abs_mul, abs_of_nonneg hsd_nn]
      dsimp only [L, k_c, B, a, b] at hsd_nn ⊢
      exact mul_le_mul_of_nonneg_right (interiorSteps_card_approx hx hY_lo hY_hi hcv) hsd_nn
    have htt2 := tt_log_sq_mul_tq_sqrt_div_le hx
    dsimp only at htt2
    have hnum_bd : (6 * (tDelta_S L : ℝ) + 5) * (50 * (tt_log L : ℝ)) ≤ 3000 * ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) := by
      have htt := tt_log_ge_34 hL
      have hsq : 1 ≤ tq_sqrt L := by dsimp [tq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
      exact_mod_cast (by
        dsimp [tDelta_S]
        nlinarith only [htt, hsq] :
        (6 * tDelta_S L + 5) * (50 * tt_log L) ≤ 3000 * (tt_log L ^ 2 * tq_sqrt L))
    have heq_div : ∑ z ∈ Finset.Icc 0 B, |T_osc z / oddShellWeight Y α_stab - T_card z / oddShellWeight Y α_stab| =
        (∑ z ∈ Finset.Icc 0 B, |T_osc z - T_card z|) / oddShellWeight Y α_stab := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun z _ => by rw [← sub_div, abs_div, abs_of_pos hw_pos]
    rw [heq_div]
    calc (∑ z ∈ Finset.Icc 0 B, |T_osc z - T_card z|) / oddShellWeight Y α_stab
        ≤ ((6 * (tDelta_S L : ℝ) + 5) * ∑ z ∈ Finset.Icc 0 B, K_coarse B z) / oddShellWeight Y α_stab := by
          refine div_le_div_of_nonneg_right ?_ hw_pos.le
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ ((6 * (tDelta_S L : ℝ) + 5) * (50 * (tt_log L : ℝ))) / ((1 / 400 : ℝ) * (L : ℝ)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hKc_sum (by positivity)) (by positivity) hw_ge_L400
      _ ≤ (3000 * ((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ))) / ((1 / 400 : ℝ) * (L : ℝ)) :=
          div_le_div_of_nonneg_right hnum_bd (by positivity)
      _ = 1200000 * (((tt_log L : ℝ) ^ 2 * (tq_sqrt L : ℝ)) / (L : ℝ)) := by ring
      _ ≤ 1200000 * (1024 * (Real.log x) ^ (-c_stab)) := mul_le_mul_of_nonneg_left htt2 (by norm_num)
      _ = 1228800000 * (Real.log x) ^ (-c_stab) := by ring
      _ ≤ 2000000000 * (Real.log x) ^ (-c_stab) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hstep6 : ∑ z ∈ Finset.Icc 0 B,
      |T_card z / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarse B z| ≤
      1200000 * (Real.log x) ^ (-c_stab) := by
    have h43_gt1 : (1 : ℝ) < (4 / 3 : ℝ) := by norm_num
    have hc43 : 0 < Real.log (4 / 3) := Real.log_pos h43_gt1
    have hc43_6 : (1 / 6 : ℝ) ≤ Real.log (4 / 3) := by
      have hl2 := half_le_log_two
      have h1 : (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 := by norm_num
      have hlog := Real.log_le_log (by norm_num) h1
      rw [Real.log_pow] at hlog
      linarith
    have hwb := oddShellWeight_bounds hY2 (by norm_num [α_stab]) hgap
    have hY_pos : 0 < Y := by linarith
    have hYa_pos : 0 < Y ^ α_stab := Real.rpow_pos_of_pos hY_pos _
    have hba_diff : |Real.log ((b : ℝ) / (a : ℝ)) - 2 * oddShellWeight Y α_stab| ≤ 5 := by
      have ha_pos : (0 : ℝ) < (a : ℝ) := by have : Y ≤ (a : ℝ) := Nat.le_ceil Y; linarith
      have hb_pos : (0 : ℝ) < (b : ℝ) := by have : Y ^ α_stab ≤ (b : ℝ) := Nat.le_ceil _; linarith
      have ha_lt : (a : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY_pos.le
      have hb_lt : (b : ℝ) < Y ^ α_stab + 1 := Nat.ceil_lt_add_one hYa_pos.le
      have hlog_eq : Real.log (Y ^ α_stab / Y) = (α_stab - 1) * Real.log Y := by
        rw [Real.log_div hYa_pos.ne' hY_pos.ne', Real.log_rpow hY_pos]; ring
      have hhi_log : Real.log ((b : ℝ) / (a : ℝ)) ≤ (α_stab - 1) * Real.log Y + 1 / Y := by
        have hba_le : (b : ℝ) / (a : ℝ) ≤ (Y ^ α_stab / Y) * (1 + 1 / Y ^ α_stab) := by
          have ha_ge : Y ≤ (a : ℝ) := Nat.le_ceil Y
          calc (b : ℝ) / (a : ℝ) ≤ (Y ^ α_stab + 1) / Y := div_le_div₀ (by positivity) hb_lt.le hY_pos ha_ge
            _ = (Y ^ α_stab / Y) * (1 + 1 / Y ^ α_stab) := by field_simp [hY_pos.ne', hYa_pos.ne']
        have hlog1 : Real.log (1 + 1 / Y ^ α_stab) ≤ 1 / Y ^ α_stab := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Y ^ α_stab); linarith
        have hYa_ge_Y : Y ≤ Y ^ α_stab := by
          calc Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
            _ ≤ Y ^ α_stab := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [α_stab])
        have hinv_le : 1 / Y ^ α_stab ≤ 1 / Y := one_div_le_one_div_of_le hY_pos hYa_ge_Y
        calc Real.log ((b : ℝ) / (a : ℝ)) ≤ Real.log ((Y ^ α_stab / Y) * (1 + 1 / Y ^ α_stab)) :=
              Real.log_le_log (div_pos hb_pos ha_pos) hba_le
          _ = Real.log (Y ^ α_stab / Y) + Real.log (1 + 1 / Y ^ α_stab) :=
              Real.log_mul (div_pos hYa_pos hY_pos).ne' (by positivity)
          _ ≤ (α_stab - 1) * Real.log Y + 1 / Y := by linarith [hlog_eq, hlog1, hinv_le]
      have hlo_log : (α_stab - 1) * Real.log Y - 1 / Y ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
        have hba_ge : (Y ^ α_stab / Y) / (1 + 1 / Y) ≤ (b : ℝ) / (a : ℝ) := by
          have hb_ge : Y ^ α_stab ≤ (b : ℝ) := Nat.le_ceil _
          calc (Y ^ α_stab / Y) / (1 + 1 / Y) = Y ^ α_stab / (Y + 1) := by field_simp [hY_pos.ne']
            _ ≤ (b : ℝ) / (a : ℝ) := div_le_div₀ hb_pos.le hb_ge ha_pos ha_lt.le
        have hlog1 : Real.log (1 + 1 / Y) ≤ 1 / Y := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Y); linarith only [this]
        calc (α_stab - 1) * Real.log Y - 1 / Y ≤ Real.log (Y ^ α_stab / Y) - Real.log (1 + 1 / Y) := by linarith only [hlog_eq, hlog1]
          _ = Real.log ((Y ^ α_stab / Y) / (1 + 1 / Y)) := (Real.log_div (div_pos hYa_pos hY_pos).ne' (by positivity)).symm
          _ ≤ Real.log ((b : ℝ) / (a : ℝ)) := Real.log_le_log (by positivity) hba_ge
      have hinvY : 1 / Y ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hY2
      have h4Y : 4 / Y ≤ 2 := by rw [show 4 / Y = 4 * (1 / Y) by ring]; linarith only [hinvY]
      rw [abs_le]; constructor <;> linarith only [hlo_log, hhi_log, hinvY, h4Y, hwb.1, hwb.2]
    have hcoeff_bd : |Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)| ≤
        12000 / (L : ℝ) := by
      have heq : Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3) =
          (Real.log ((b : ℝ) / (a : ℝ)) - 2 * oddShellWeight Y α_stab) / (Real.log (4 / 3) * oddShellWeight Y α_stab) := by
        field_simp [hc43.ne', hw_pos.ne']
      rw [heq, abs_div, abs_of_pos (mul_pos hc43 hw_pos)]
      have hden : (1 / 2400 : ℝ) * (L : ℝ) ≤ Real.log (4 / 3) * oddShellWeight Y α_stab := by
        calc (1 / 2400 : ℝ) * (L : ℝ) = (1 / 6 : ℝ) * ((1 / 400 : ℝ) * (L : ℝ)) := by ring
          _ ≤ Real.log (4 / 3) * oddShellWeight Y α_stab :=
              mul_le_mul hc43_6 hw_ge_L400 (by positivity) (by positivity)
      calc |Real.log ((b : ℝ) / (a : ℝ)) - 2 * oddShellWeight Y α_stab| / (Real.log (4 / 3) * oddShellWeight Y α_stab)
          ≤ 5 / ((1 / 2400 : ℝ) * (L : ℝ)) := div_le_div₀ (by positivity) hba_diff (by positivity) hden
        _ = 12000 / (L : ℝ) := by ring
    have htt_le_2L : (50 * (tt_log L : ℝ)) / (L : ℝ) ≤ 50 * ((tt_log L : ℝ) * (tq_sqrt L : ℝ) / (L : ℝ)) := by
      have hsq : (1 : ℝ) ≤ (tq_sqrt L : ℝ) := by
        dsimp [tq_sqrt]; exact_mod_cast (Nat.le_sqrt.mpr (by omega) : 1 ≤ Nat.sqrt L)
      have hnum : (tt_log L : ℝ) ≤ (tt_log L : ℝ) * (tq_sqrt L : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hsq
      calc (50 * (tt_log L : ℝ)) / (L : ℝ) = 50 * ((tt_log L : ℝ) / (L : ℝ)) := by ring
        _ ≤ 50 * ((tt_log L : ℝ) * (tq_sqrt L : ℝ) / (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hL_r_pos.le) (by norm_num)
    have htt_div := tt_log_mul_tq_sqrt_div_le hx
    dsimp only at htt_div
    have heq_sum : ∑ z ∈ Finset.Icc 0 B, |T_card z / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarse B z| =
        |Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)| *
          ∑ z ∈ Finset.Icc 0 B, K_coarse B z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hKz := K_coarse_nonneg B z
      have h1 : T_card z / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarse B z =
          (Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)) *
            K_coarse B z := by
        dsimp [T_card]; ring
      rw [h1, abs_mul, abs_of_nonneg hKz]
    rw [heq_sum]
    calc |Real.log ((b : ℝ) / (a : ℝ)) / Real.log (4 / 3) / oddShellWeight Y α_stab - 2 / Real.log (4 / 3)| *
          ∑ z ∈ Finset.Icc 0 B, K_coarse B z
        ≤ (12000 / (L : ℝ)) * (50 * (tt_log L : ℝ)) :=
          mul_le_mul hcoeff_bd hKc_sum (Finset.sum_nonneg fun z _ => K_coarse_nonneg B z) (by positivity)
      _ = 12000 * ((50 * (tt_log L : ℝ)) / (L : ℝ)) := by ring
      _ ≤ 12000 * (50 * ((tt_log L : ℝ) * (tq_sqrt L : ℝ) / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left htt_le_2L (by norm_num)
      _ ≤ 12000 * (50 * (2 * (Real.log x) ^ (-c_stab))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htt_div (by norm_num)) (by norm_num)
      _ = 1200000 * (Real.log x) ^ (-c_stab) := by ring
  have htri_z : ∀ z ∈ Finset.Icc 0 B,
      |passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - (2 / Real.log (4 / 3)) * K_coarse B z| ≤
        |passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - T_int z / oddShellWeight Y α_stab| +
        |T_int z / oddShellWeight Y α_stab - T_geom z / oddShellWeight Y α_stab| +
        |T_geom z / oddShellWeight Y α_stab - T_dist z / oddShellWeight Y α_stab| +
        |T_dist z / oddShellWeight Y α_stab - T_osc z / oddShellWeight Y α_stab| +
        |T_osc z / oddShellWeight Y α_stab - T_card z / oddShellWeight Y α_stab| +
        |T_card z / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarse B z| := by
    intro z _
    have h1 := abs_sub_le (passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z))
      (T_int z / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarse B z)
    have h2 := abs_sub_le (T_int z / oddShellWeight Y α_stab)
      (T_geom z / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarse B z)
    have h3 := abs_sub_le (T_geom z / oddShellWeight Y α_stab)
      (T_dist z / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarse B z)
    have h4 := abs_sub_le (T_dist z / oddShellWeight Y α_stab)
      (T_osc z / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarse B z)
    have h5 := abs_sub_le (T_osc z / oddShellWeight Y α_stab)
      (T_card z / oddShellWeight Y α_stab) ((2 / Real.log (4 / 3)) * K_coarse B z)
    linarith
  calc ∑ z ∈ Finset.Icc 0 B,
        |passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - (2 / Real.log (4 / 3)) * K_coarse B z|
      ≤ ∑ z ∈ Finset.Icc 0 B,
          (|passDist B (oddShellPMF Y α_stab) (oddShell Y α_stab) (some z) - T_int z / oddShellWeight Y α_stab| +
           |T_int z / oddShellWeight Y α_stab - T_geom z / oddShellWeight Y α_stab| +
           |T_geom z / oddShellWeight Y α_stab - T_dist z / oddShellWeight Y α_stab| +
           |T_dist z / oddShellWeight Y α_stab - T_osc z / oddShellWeight Y α_stab| +
           |T_osc z / oddShellWeight Y α_stab - T_card z / oddShellWeight Y α_stab| +
           |T_card z / oddShellWeight Y α_stab - (2 / Real.log (4 / 3)) * K_coarse B z|) :=
        Finset.sum_le_sum htri_z
    _ ≤ C_some * (Real.log x) ^ (-c_stab) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_add_distrib]
        refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hstep1 hstep2) hstep3) hstep4) hstep5) hstep6) ?_
        have h27 : (25 + 160000 : ℝ) * (Real.log x) ^ (-c_stab) + (Real.log x) ^ (-c_stab) +
            (Real.log x) ^ (-c_stab) + (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc * 2 * (Real.log x) ^ (-c_stab) +
            2000000000 * (Real.log x) ^ (-c_stab) + 1200000 * (Real.log x) ^ (-c_stab) =
            (2001360027 + 2 * (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc) * (Real.log x) ^ (-c_stab) := by ring
        rw [h27]
        refine mul_le_mul_of_nonneg_right ?_ hlogx_neg_nn
        dsimp [C_some]
        have hCeq : (2000000000 : ℝ) + 2 * (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc + 1400000 =
            2001400000 + 2 * (8 : ℝ) ^ 21 * (201 : ℝ) ^ 40 * C_osc := by ring
        rw [hCeq]
        exact add_le_add (show (2001360027 : ℝ) ≤ 2001400000 by norm_num) le_rfl

/-! ### 4.4 `SyracuseFirstPassageStabilization`, `tao_almost_bounded_orbits`, and Verification -/

/-- Unconditional logarithmic first-passage stabilization (`SyracuseFirstPassageStabilization`)
    established via the two-stage backward Syracuse coupling, `K_coarse`, `syracIterDist_fine_scale_osc_decay`,
    and harmonic shell deviation bounds. -/
theorem syracuse_first_passage_stabilization : SyracuseFirstPassageStabilization := by
  obtain ⟨C_some, hC_some_pos, hsome⟩ := sum_abs_passDist_sub_K_coarse_le
  let C_tot : ℝ := 4000 + 2 * C_some
  have h4_le_X0 : 4 ≤ X₀_stab := by
    dsimp [X₀_stab]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ 33) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine ⟨α_stab, c_stab, C_tot, X₀_stab, by norm_num [α_stab], by norm_num [c_stab],
    by positivity, h4_le_X0, fun x hx => ?_⟩
  have hx_pos : 0 < x := by linarith
  have h1x : 1 ≤ x := by linarith
  have hY1_hi : x ^ α_stab ≤ x ^ (α_stab ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le h1x (by norm_num [α_stab])
  have hnone1 := passDist_none_le_of_shell hx (le_rfl : x ^ α_stab ≤ x ^ α_stab) hY1_hi
  have hnone2 := passDist_none_le_of_shell hx hY1_hi (le_rfl : x ^ (α_stab ^ 2) ≤ x ^ (α_stab ^ 2))
  have hsome1 := hsome x (x ^ α_stab) hx le_rfl hY1_hi
  have hsome2 := hsome x (x ^ (α_stab ^ 2)) hx hY1_hi le_rfl
  have hlog_nn : 0 ≤ (Real.log x) ^ (-c_stab) :=
    Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  refine ⟨le_trans hnone1 (mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith) hlog_nn), ?_⟩
  unfold optTvDist
  have hnone_diff :
      |passDist ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) none -
        passDist ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) none| ≤
      4000 * (Real.log x) ^ (-c_stab) := by
    have h01 : 0 ≤ passDist ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) none := by
      unfold passDist oddShellPMF oddShellWeight
      exact Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        · exact le_rfl
    have h02 : 0 ≤ passDist ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) none := by
      unfold passDist oddShellPMF oddShellWeight
      exact Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        · exact le_rfl
    rw [abs_le]; constructor <;> linarith
  have hsome_diff :
      ∑ z ∈ Finset.Icc 0 ⌊x⌋₊,
        |passDist ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z) -
          passDist ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z)| ≤
      2 * C_some * (Real.log x) ^ (-c_stab) := by
    calc ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, _
        ≤ ∑ z ∈ Finset.Icc 0 ⌊x⌋₊,
            (|passDist ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z) -
                (2 / Real.log (4 / 3)) * K_coarse ⌊x⌋₊ z| +
             |passDist ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z) -
                (2 / Real.log (4 / 3)) * K_coarse ⌊x⌋₊ z|) :=
          Finset.sum_le_sum fun z _ => by
            have := abs_sub_le
              (passDist ⌊x⌋₊ (oddShellPMF (x ^ α_stab) α_stab) (oddShell (x ^ α_stab) α_stab) (some z))
              ((2 / Real.log (4 / 3)) * K_coarse ⌊x⌋₊ z)
              (passDist ⌊x⌋₊ (oddShellPMF (x ^ (α_stab ^ 2)) α_stab) (oddShell (x ^ (α_stab ^ 2)) α_stab) (some z))
            rw [abs_sub_comm ((2 / Real.log (4 / 3)) * K_coarse ⌊x⌋₊ z)] at this
            exact this
      _ = ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, _ + ∑ z ∈ Finset.Icc 0 ⌊x⌋₊, _ := Finset.sum_add_distrib
      _ ≤ C_some * (Real.log x) ^ (-c_stab) + C_some * (Real.log x) ^ (-c_stab) := add_le_add hsome1 hsome2
      _ = 2 * C_some * (Real.log x) ^ (-c_stab) := by ring
  dsimp [C_tot]; linarith

/-- **Unconditional Formalization of Terence Tao (2019), Theorem 1.3 (`TaoAlmostBoundedOrbits`):**
    Almost all Collatz orbits in logarithmic density attain arbitrarily small values (`minCollatz n < f n`)
    for every unbounded monotone-eventually cutoff `f : ℕ → ℕ`. -/
theorem tao_almost_bounded_orbits : TaoAlmostBoundedOrbits :=
  firstPassageStabilization_implies_taoAlmostBoundedOrbits syracuse_first_passage_stabilization

/-- Explicit non-vacuity witness above `2 ^ 27`: `n = 2 ^ 27 + 1` satisfies oddness, the `X₀_stab`
    stabilization threshold holds non-vacuously (`X₀_stab ≥ 4`), and `TaoAlmostBoundedOrbits` holds. -/
example : ∃ n : ℕ, 2 ^ 27 < n ∧ n % 2 = 1 ∧ TaoAlmostBoundedOrbits :=
  ⟨2 ^ 27 + 1, by omega, by omega, tao_almost_bounded_orbits⟩

end

#print axioms syracuse_first_passage_stabilization
#print axioms tao_almost_bounded_orbits

end CollatzSynthesis


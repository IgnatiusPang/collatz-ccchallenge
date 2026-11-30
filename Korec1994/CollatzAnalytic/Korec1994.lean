/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.ArbitrarySublinear
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Korec (1994): Optimal `log₄(3)` Asymptotic Density Estimate for the `3x + 1` Problem

Clean-room formalization of every numbered lemma, theorem, and example of Ivan Korec,
*"A density estimate for the 3x + 1 problem"*, *Mathematica Slovaca* **44**(1) (1994), 85–89
(`references.md` key `korec1994`), directly on `CollatzLean.shortcutStep` (`iterShortcut`) and
`CollatzLean.collatzStep` (`iterCollatz`):

- **Notation (`korecX`, `korecE`, `korecS`, `korecU`):**
  Matches Korec's `X_k(y)`, `E_m(y)`, `S_m(y) = oddShortcutCount m y`, and `U(m, d)`.
- **Lemma 1 (`korec_lemma1_iff`, `korec_lemma1_bijection`, `korec_lemma1_shift_card`,
  `korec_lemma1_binom`):**
  `korecE m x = korecE m y ↔ x ≡ y [MOD 2 ^ m]`, explicit bijection
  `Finset.Ico b (b + 2 ^ m) ≃ (Fin m → Bool)`, shift-invariance of block counts `U(m, d)`, and
  the exact binomial sum `U(m, d) = ∑_{k < m d} binom(m, k)`.
- **Lemma 2 (`korec_lemma2`):**
  `Tendsto (fun m => (korecU m d : ℝ) / 2 ^ m) atTop (nhds 1)` for every real `d > 1 / 2`
  (proved unconditionally via exact `Fin m → Bool` variance `m · 2^(m - 2)` and Chebyshev).
- **Theorem 1 (`korec_theorem1`, `korec_theorem1_collatz`):**
  For **every real** `c > Real.log 3 / Real.log 4`, `M_c = {y | ∃ n, T^n(y) < y^c}` has
  full asymptotic natural density `1` on `[0, a)` as `a → ∞` (both for `iterShortcut` and for
  `iterCollatz`).
- **Examples 1 & 2 (`korec_example1`, `korec_example2`) & Barrier `B-06` Scope:**
  Both counterexample maps from Korec pp. 88–89 showing why `HasNatDensityOne` sublinear contraction
  does not control zero-density fixed-point/outlier sets (`B-06`).
- **Non-Vacuity (`korec_above_sieve_witness`):**
  Concrete witness strictly above `2 ^ 27`.
-/

namespace CollatzAnalytic.Korec1994

open scoped BigOperators
open Filter Topology CollatzLean

/-! ## 1. Korec's Parity-Vector & Block-Count Definitions -/

/-- Korec's `X_k(y)`: parity of `T^k(y)` (`1` if odd, `0` if even). -/
def korecX (k y : ℕ) : ℕ := iterShortcut k y % 2

/-- Korec's `E_m(y)`: boolean parity vector `(X_0(y), ..., X_{m-1}(y))` as `Fin m → Bool`. -/
def korecE (m y : ℕ) : Fin m → Bool :=
  fun i => decide (korecX i.1 y = 1)

/-- Korec's `S_m(y)`: count of odd shortcut steps among the first `m` steps. -/
def korecS (m y : ℕ) : ℕ := oddShortcutCount m y

/-- Korec's `U(m, d)`: number of `y < 2^m` with `S_m(y) < m * d`. -/
noncomputable def korecU (m : ℕ) (d : ℝ) : ℕ :=
  ((Finset.range (2 ^ m)).filter (fun y => (korecS m y : ℝ) < (m : ℝ) * d)).card

/-! ## 2. Lemma 1: Periodicity, Interval Bijection, Shift-Invariance & Binomial Formula -/

lemma korecE_eq_parityVec_get (m y : ℕ) (i : Fin m) :
    korecE m y i = (parityVec m y)[i.1]'(by rw [parityVec_length]; exact i.2) := by
  induction m generalizing y with
  | zero => exact i.elim0
  | succ m ih =>
    rcases i with ⟨_ | idx, hidx⟩
    · simp only [korecE, korecX, iterShortcut, parityVec]
      rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h]
    · exact ih (shortcutStep y) ⟨idx, Nat.lt_of_succ_lt_succ hidx⟩

lemma korecE_eq_iff_parityVec (m x y : ℕ) :
    korecE m x = korecE m y ↔ parityVec m x = parityVec m y := by
  constructor
  · intro h
    refine List.ext_get ?_ ?_
    · rw [parityVec_length, parityVec_length]
    · intro i hi1 _
      have hi : i < m := by rw [parityVec_length] at hi1; exact hi1
      have h1 := congrFun h ⟨i, hi⟩
      rw [korecE_eq_parityVec_get, korecE_eq_parityVec_get] at h1
      exact h1
  · intro h
    funext i
    rw [korecE_eq_parityVec_get, korecE_eq_parityVec_get]
    simp only [h]

lemma korecS_eq_card_korecE (m y : ℕ) :
    korecS m y = (Finset.univ.filter (fun i : Fin m => korecE m y i = true)).card := by
  induction m generalizing y with
  | zero => simp [korecS, oddShortcutCount]
  | succ m ih =>
    have hsplit :
        (Finset.univ.filter (fun i : Fin (m + 1) => korecE (m + 1) y i = true)).card =
          (if korecE (m + 1) y 0 = true then 1 else 0) +
            (Finset.univ.filter (fun i : Fin m => korecE m (shortcutStep y) i = true)).card := by
      have hcard := Finset.card_filter (fun i : Fin (m + 1) => korecE (m + 1) y i = true)
        Finset.univ
      have hsum :
          ∑ i : Fin (m + 1), (if korecE (m + 1) y i = true then 1 else 0) =
            (if korecE (m + 1) y 0 = true then 1 else 0) +
              ∑ i : Fin m, (if korecE m (shortcutStep y) i = true then 1 else 0) := by
        rw [Fin.sum_univ_succ]
        congr 1
      rw [hcard, hsum, ← Finset.card_filter]
    rw [korecS, oddShortcutCount_cons, hsplit, ← korecS, ← ih (shortcutStep y)]
    have h0 : korecE (m + 1) y 0 = decide (y % 2 = 1) := by
      simp [korecE, korecX, iterShortcut]
    rw [h0]
    by_cases hpar : y % 2 = 1 <;> simp [hpar]

lemma korecS_eq_of_korecE {m x y : ℕ} (h : korecE m x = korecE m y) :
    korecS m x = korecS m y := by
  rw [korecS_eq_card_korecE, korecS_eq_card_korecE, h]

/-- **Korec (1994) Lemma 1 (ModEq characterization):**
`E_m(x) = E_m(y) ↔ x ≡ y [MOD 2 ^ m]`. -/
theorem korec_lemma1_iff (m x y : ℕ) :
    korecE m x = korecE m y ↔ x ≡ y [MOD 2 ^ m] := by
  rw [Nat.ModEq, korecE_eq_iff_parityVec]
  constructor
  · intro h
    have hmod_x := Nat.mod_lt x (pow_pos (by decide : 0 < 2) m)
    have hmod_y := Nat.mod_lt y (pow_pos (by decide : 0 < 2) m)
    have hp : parityVec m (x % 2 ^ m) = parityVec m (y % 2 ^ m) := by
      rw [terras_parity_periodicity m (x % 2 ^ m) x (Nat.mod_mod x (2 ^ m)),
        terras_parity_periodicity m (y % 2 ^ m) y (Nat.mod_mod y (2 ^ m))]
      exact h
    exact terras_parity_injective m (x % 2 ^ m) (y % 2 ^ m) hmod_x hmod_y hp
  · intro h
    exact terras_parity_periodicity m x y h

private lemma list_ofFn_korecE_eq_parityVec (m y : ℕ) :
    List.ofFn (korecE m y) = parityVec m y := by
  refine List.ext_get ?_ ?_
  · rw [List.length_ofFn, parityVec_length]
  · intro i hi1 _
    rw [List.length_ofFn] at hi1
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact korecE_eq_parityVec_get m y ⟨i, hi1⟩

private noncomputable def modPowEquiv (b m : ℕ) : ↥(Finset.Ico b (b + 2 ^ m)) ≃ Fin (2 ^ m) where
  toFun y := ⟨y.1 % 2 ^ m, Nat.mod_lt y.1 (pow_pos (by decide : 0 < 2) m)⟩
  invFun r :=
    let off := (r.1 + 2 ^ m - b % 2 ^ m) % 2 ^ m
    ⟨b + off, Finset.mem_Ico.mpr ⟨by omega, by
      have hlt : off < 2 ^ m := Nat.mod_lt _ (pow_pos (by decide : 0 < 2) m)
      omega⟩⟩
  left_inv y := by
    obtain ⟨y, hy⟩ := y
    obtain ⟨hby, hyb⟩ := Finset.mem_Ico.mp hy
    ext
    dsimp
    set p := 2 ^ m
    have hp : 0 < p := pow_pos (by decide : 0 < 2) m
    have hbmod : b % p < p := Nat.mod_lt b hp
    set off := (y % p + p - b % p) % p
    have hoff_lt : off < p := Nat.mod_lt _ hp
    have hmod_eq : (b + off) % p = y % p := by
      dsimp [off]
      rw [Nat.add_mod_mod]
      have hb_eq : p * (b / p) + b % p = b := Nat.div_add_mod b p
      have hlin : b + (y % p + p - b % p) = p * (b / p + 1) + y % p := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hlin, Nat.mul_add_mod_self_left, Nat.mod_mod]
    have hsame_div : ∀ u v : ℕ, b ≤ u → u < b + p → b ≤ v → v < b + p → u % p = v % p → u = v := by
      intro u v hbu hub hbv hvb hmod
      have hum : u % p < p := Nat.mod_lt u hp
      have hvm : v % p < p := Nat.mod_lt v hp
      have hdiv_eq : u / p = v / p := by
        by_contra hne
        have hu_eq : p * (u / p) + u % p = u := Nat.div_add_mod u p
        have hv_eq : p * (v / p) + v % p = v := Nat.div_add_mod v p
        rcases lt_or_gt_of_ne hne with hq | hq
        · have h1 : p * (u / p) + p ≤ p * (v / p) := by
            simpa [Nat.mul_succ] using Nat.mul_le_mul_left p hq
          omega
        · have h1 : p * (v / p) + p ≤ p * (u / p) := by
            simpa [Nat.mul_succ] using Nat.mul_le_mul_left p hq
          omega
      rw [← Nat.div_add_mod u p, ← Nat.div_add_mod v p, hdiv_eq, hmod]
    exact hsame_div (b + off) y (by omega) (by omega) hby hyb hmod_eq
  right_inv r := by
    obtain ⟨r, hr⟩ := r
    ext
    dsimp
    set p := 2 ^ m
    have hp : 0 < p := pow_pos (by decide : 0 < 2) m
    have hbmod : b % p < p := Nat.mod_lt b hp
    rw [Nat.add_mod_mod]
    have hb_eq : p * (b / p) + b % p = b := Nat.div_add_mod b p
    have hlin : b + (r + p - b % p) = p * (b / p + 1) + r := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hlin, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]

private noncomputable def rangeParityEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) :=
  Equiv.ofBijective (fun r : Fin (2 ^ m) => korecE m r.1)
    ((Fintype.bijective_iff_injective_and_card (fun r : Fin (2 ^ m) => korecE m r.1)).mpr
      ⟨fun r₁ r₂ h => Fin.ext (terras_parity_injective m r₁.1 r₂.1 r₁.2 r₂.2
          ((korecE_eq_iff_parityVec m r₁.1 r₂.1).mp h)),
        by simp [Fintype.card_fin]⟩)

/-- **Korec (1994) Lemma 1 (Bijection):**
`y ↦ E_m(y)` is a bijection from any block of `2 ^ m` consecutive integers `[b, b + 2 ^ m)`
onto `Fin m → Bool`. -/
noncomputable def korec_lemma1_bijection (b m : ℕ) :
    ↥(Finset.Ico b (b + 2 ^ m)) ≃ (Fin m → Bool) :=
  (modPowEquiv b m).trans (rangeParityEquiv m)

lemma korec_lemma1_bijection_apply (b m : ℕ) (y : ↥(Finset.Ico b (b + 2 ^ m))) :
    korec_lemma1_bijection b m y = korecE m y.1 := by
  funext i
  have hmod : korecE m (y.1 % 2 ^ m) = korecE m y.1 :=
    (korec_lemma1_iff m (y.1 % 2 ^ m) y.1).mpr (Nat.mod_modEq y.1 (2 ^ m))
  exact congrFun hmod i

/-- **Korec (1994) Lemma 1 (Shift-Invariance):**
For every `b m : ℕ` and `d : ℝ`, the count of `y ∈ [b, b + 2 ^ m)` with `S_m(y) < m * d`
equals `U(m, d)` independently of `b`. -/
theorem korec_lemma1_shift_card (b m : ℕ) (d : ℝ) :
    ((Finset.Ico b (b + 2 ^ m)).filter (fun y => (korecS m y : ℝ) < (m : ℝ) * d)).card =
      korecU m d := by
  have heq : ∀ b' : ℕ,
      ((Finset.Ico b' (b' + 2 ^ m)).filter (fun y => (korecS m y : ℝ) < (m : ℝ) * d)).card =
        (Finset.univ.filter (fun f : Fin m → Bool =>
          ((Finset.univ.filter (fun i : Fin m => f i = true)).card : ℝ) < (m : ℝ) * d)).card := by
    intro b'
    refine Finset.card_bij
      (fun y hy => korec_lemma1_bijection b' m ⟨y, (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [korec_lemma1_bijection_apply, ← korecS_eq_card_korecE]
      exact hy.2
    · intro y₁ hy₁ y₂ hy₂ hinj
      have h := (korec_lemma1_bijection b' m).injective hinj
      exact congrArg Subtype.val h
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      set y := (korec_lemma1_bijection b' m).symm f
      refine ⟨y.1, Finset.mem_filter.mpr ⟨y.2, ?_⟩, ?_⟩
      · have hbi : korecE m y.1 = f := by
          rw [← korec_lemma1_bijection_apply b' m y]
          exact (korec_lemma1_bijection b' m).apply_symm_apply f
        rw [korecS_eq_card_korecE, hbi]
        exact hf
      · exact (korec_lemma1_bijection b' m).apply_symm_apply f
  rw [heq b]
  unfold korecU
  have hrange : Finset.range (2 ^ m) = Finset.Ico 0 (0 + 2 ^ m) := by
    rw [Nat.zero_add, Nat.Ico_zero_eq_range]
  rw [hrange, heq 0]

/-- **Korec (1994) Lemma 1 (Binomial Count):**
`U(m, d) = ∑_{k < m · d} Nat.choose m k`. -/
theorem korec_lemma1_binom (m : ℕ) (d : ℝ) :
    open Classical in
    korecU m d =
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) < (m : ℝ) * d), Nat.choose m k := by
  classical
  have heq_f :
      korecU m d =
        (Finset.univ.filter (fun f : Fin m → Bool =>
          ((Finset.univ.filter (fun i : Fin m => f i = true)).card : ℝ) < (m : ℝ) * d)).card := by
    unfold korecU
    rw [← Nat.Ico_zero_eq_range]
    rw [← Nat.zero_add (2 ^ m)]
    refine Finset.card_bij
      (fun y hy => korec_lemma1_bijection 0 m ⟨y, (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [korec_lemma1_bijection_apply, ← korecS_eq_card_korecE]
      exact hy.2
    · intro y₁ hy₁ y₂ hy₂ hinj
      exact congrArg Subtype.val ((korec_lemma1_bijection 0 m).injective hinj)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      set y := (korec_lemma1_bijection 0 m).symm f
      refine ⟨y.1, Finset.mem_filter.mpr ⟨y.2, ?_⟩, ?_⟩
      · have hbi : korecE m y.1 = f := by
          rw [← korec_lemma1_bijection_apply 0 m y]
          exact (korec_lemma1_bijection 0 m).apply_symm_apply f
        rw [korecS_eq_card_korecE, hbi]
        exact hf
      · exact (korec_lemma1_bijection 0 m).apply_symm_apply f
  rw [heq_f]
  let equivSet : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun f => Finset.univ.filter (fun i => f i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun f => by
        funext i
        cases hfi : f i <;> simp [hfi]
      right_inv := fun s => by
        ext i
        simp }
  have hcard_set :
      (Finset.univ.filter (fun f : Fin m → Bool =>
        ((Finset.univ.filter (fun i : Fin m => f i = true)).card : ℝ) < (m : ℝ) * d)).card =
        (Finset.univ.filter (fun s : Finset (Fin m) => (s.card : ℝ) < (m : ℝ) * d)).card := by
    refine Finset.card_bij (fun f _ => equivSet f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact hf
    · intro _ _ _ _ hinj
      exact equivSet.injective hinj
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨equivSet.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, equivSet.apply_symm_apply s⟩
      have he : equivSet (equivSet.symm s) = s := equivSet.apply_symm_apply s
      change ((equivSet (equivSet.symm s)).card : ℝ) < (m : ℝ) * d
      rw [he]
      exact hs
  rw [hcard_set]
  let S := (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) < (m : ℝ) * d)
  have hpart :
      Finset.univ.filter (fun s : Finset (Fin m) => (s.card : ℝ) < (m : ℝ) * d) =
        S.biUnion (fun k => (Finset.univ : Finset (Fin m)).powersetCard k) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, S]
    constructor
    · intro hs
      have hcard_le : s.card < m + 1 :=
        Nat.lt_succ_of_le ((Finset.card_le_univ s).trans_eq (Fintype.card_fin m))
      exact ⟨s.card, ⟨Finset.mem_range.mpr hcard_le, hs⟩, Finset.subset_univ s, rfl⟩
    · rintro ⟨k, ⟨_, hkd⟩, _, rfl⟩
      exact hkd
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_powersetCard] at hs1 hs2
    exact hab (hs1.2.symm.trans hs2.2)

/-! ## 3. Lemma 2: Concentration of `U(m, d) / 2^m → 1` for All Real `d > 1 / 2` -/

private noncomputable def onesWeight {m : ℕ} (f : Fin m → Bool) : ℝ :=
  (Finset.univ.filter (fun i : Fin m => f i = true)).card

private lemma onesWeight_variance (m : ℕ) :
    ∑ f : Fin m → Bool, (onesWeight f - (m : ℝ) / 2) ^ 2 = (m : ℝ) * (2 : ℝ) ^ m / 4 := by
  induction m with
  | zero =>
    simp [onesWeight]
  | succ m ih =>
    let splitEquiv : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun ⟨b, g⟩ => Fin.cons b g
        left_inv := fun f => by
          funext i
          cases i using Fin.cases with
          | zero => simp
          | succ i' => simp
        right_inv := fun ⟨b, g⟩ => by
          ext <;> simp }
    have hsplit_sum :
        ∑ f : Fin (m + 1) → Bool, (onesWeight f - ((m + 1 : ℕ) : ℝ) / 2) ^ 2 =
          ∑ p : Bool × (Fin m → Bool),
            (onesWeight (splitEquiv.symm p) - ((m + 1 : ℕ) : ℝ) / 2) ^ 2 :=
      Fintype.sum_equiv splitEquiv _ _ (fun f => by simp)
    rw [hsplit_sum, Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue : ∀ g : Fin m → Bool,
        onesWeight (splitEquiv.symm (true, g)) = onesWeight g + 1 := by
      intro g
      unfold onesWeight
      have hc :
          (Finset.univ.filter (fun i : Fin (m + 1) => splitEquiv.symm (true, g) i = true)).card =
            (Finset.univ.filter (fun i : Fin m => g i = true)).card + 1 := by
        have h1 :
            ∑ i : Fin (m + 1),
              (if splitEquiv.symm (true, g) i = true then 1 else 0) =
              1 + ∑ i : Fin m, (if g i = true then 1 else 0) := by
          rw [Fin.sum_univ_succ]
          simp [splitEquiv]
        rw [Finset.card_filter, Finset.card_filter, h1]
        omega
      push_cast [hc]
      ring
    have hfalse : ∀ g : Fin m → Bool,
        onesWeight (splitEquiv.symm (false, g)) = onesWeight g := by
      intro g
      unfold onesWeight
      have hc :
          (Finset.univ.filter (fun i : Fin (m + 1) => splitEquiv.symm (false, g) i = true)).card =
            (Finset.univ.filter (fun i : Fin m => g i = true)).card := by
        have h1 :
            ∑ i : Fin (m + 1),
              (if splitEquiv.symm (false, g) i = true then 1 else 0) =
              ∑ i : Fin m, (if g i = true then 1 else 0) := by
          rw [Fin.sum_univ_succ]
          simp [splitEquiv]
        rw [Finset.card_filter, Finset.card_filter, h1]
      rw [hc]
    have hpair :
        (∑ g : Fin m → Bool,
          (onesWeight (splitEquiv.symm (true, g)) - ((m + 1 : ℕ) : ℝ) / 2) ^ 2) +
          (∑ g : Fin m → Bool,
            (onesWeight (splitEquiv.symm (false, g)) - ((m + 1 : ℕ) : ℝ) / 2) ^ 2) =
          ∑ g : Fin m → Bool, (2 * (onesWeight g - (m : ℝ) / 2) ^ 2 + 1 / 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [htrue g, hfalse g]
      push_cast
      ring
    rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ih, nsmul_eq_mul]
    push_cast
    ring

/-- **Korec (1994) Lemma 2:**
For every real `d > 1 / 2`, `lim_{m → ∞} U(m, d) / 2 ^ m = 1`. -/
theorem korec_lemma2 (d : ℝ) (hd : 1 / 2 < d) :
    Tendsto (fun m : ℕ => (korecU m d : ℝ) / (2 : ℝ) ^ m) atTop (nhds 1) := by
  have hδ : 0 < d - 1 / 2 := sub_pos.mpr hd
  have hcheb : ∀ m : ℕ, 1 ≤ m →
      1 - 1 / (4 * (d - 1 / 2) ^ 2 * (m : ℝ)) ≤ (korecU m d : ℝ) / (2 : ℝ) ^ m ∧
        (korecU m d : ℝ) / (2 : ℝ) ^ m ≤ 1 := by
    intro m hm
    let badBool := Finset.univ.filter (fun f : Fin m → Bool => (m : ℝ) * d ≤ onesWeight f)
    have hgood_bad : korecU m d + badBool.card = 2 ^ m := by
      let goodBool := Finset.univ.filter (fun f : Fin m → Bool => onesWeight f < (m : ℝ) * d)
      have hgood_eq : korecU m d = goodBool.card := by
        unfold korecU
        rw [← Nat.Ico_zero_eq_range, ← Nat.zero_add (2 ^ m)]
        refine Finset.card_bij
          (fun y hy => korec_lemma1_bijection 0 m ⟨y, (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
        · intro y hy
          simp only [goodBool, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rw [korec_lemma1_bijection_apply, onesWeight, ← korecS_eq_card_korecE]
          exact hy.2
        · intro _ _ _ _ hinj
          exact congrArg Subtype.val ((korec_lemma1_bijection 0 m).injective hinj)
        · intro f hf
          simp only [goodBool, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          set y := (korec_lemma1_bijection 0 m).symm f
          refine ⟨y.1, Finset.mem_filter.mpr ⟨y.2, ?_⟩, ?_⟩
          · have hbi : korecE m y.1 = f := by
              rw [← korec_lemma1_bijection_apply 0 m y]
              exact (korec_lemma1_bijection 0 m).apply_symm_apply f
            rw [korecS_eq_card_korecE, hbi]
            exact hf
          · exact (korec_lemma1_bijection 0 m).apply_symm_apply f
      rw [hgood_eq]
      have hsum := Finset.card_filter_add_card_filter_not
        (fun f : Fin m → Bool => onesWeight f < (m : ℝ) * d) (s := Finset.univ)
      have hnot : Finset.univ.filter (fun f : Fin m → Bool => ¬ onesWeight f < (m : ℝ) * d) =
          badBool := by
        ext f
        simp [badBool]
      rw [hnot, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hsum
      exact hsum
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hbad_bound : (badBool.card : ℝ) * ((m : ℝ) ^ 2 * (d - 1 / 2) ^ 2) ≤
        (m : ℝ) * (2 : ℝ) ^ m / 4 := by
      have hstep1 :
          (badBool.card : ℝ) * ((m : ℝ) ^ 2 * (d - 1 / 2) ^ 2) ≤
            ∑ f ∈ badBool, (onesWeight f - (m : ℝ) / 2) ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun f hf => ?_
        simp only [badBool, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        have hlin : (m : ℝ) * (d - 1 / 2) ≤ onesWeight f - (m : ℝ) / 2 := by linarith
        have hsq := mul_self_le_mul_self (mul_nonneg hm_pos.le hδ.le) hlin
        nlinarith
      have hstep2 :
          ∑ f ∈ badBool, (onesWeight f - (m : ℝ) / 2) ^ 2 ≤
            ∑ f : Fin m → Bool, (onesWeight f - (m : ℝ) / 2) ^ 2 := by
        refine Finset.sum_le_univ_sum_of_nonneg fun f => sq_nonneg _
      rw [onesWeight_variance m] at hstep2
      exact hstep1.trans hstep2
    have hcompl : (2 : ℝ) ^ m - (korecU m d : ℝ) = (badBool.card : ℝ) := by
      have hcast : (korecU m d : ℝ) + (badBool.card : ℝ) = (2 : ℝ) ^ m := by
        exact_mod_cast hgood_bad
      linarith
    have hbad_div :
        (badBool.card : ℝ) / (2 : ℝ) ^ m ≤ 1 / (4 * (d - 1 / 2) ^ 2 * (m : ℝ)) := by
      have hden_pos : 0 < 4 * (d - 1 / 2) ^ 2 * (m : ℝ) := by positivity
      have h1 :
          (badBool.card : ℝ) * (4 * (d - 1 / 2) ^ 2 * (m : ℝ)) ≤ (2 : ℝ) ^ m := by
        have hmul4 :
            4 * ((badBool.card : ℝ) * ((m : ℝ) ^ 2 * (d - 1 / 2) ^ 2)) ≤ (m : ℝ) * (2 : ℝ) ^ m := by
          linarith
        nlinarith [hm_pos]
      rw [div_le_div_iff₀ h2m_pos hden_pos]
      linarith
    refine ⟨?_, ?_⟩
    · have hleft : 1 - (korecU m d : ℝ) / (2 : ℝ) ^ m = (badBool.card : ℝ) / (2 : ℝ) ^ m := by
        rw [← hcompl]; field_simp [h2m_pos.ne']
      linarith
    · have hu_le : (korecU m d : ℝ) ≤ (2 : ℝ) ^ m := by
        have hnat : korecU m d ≤ 2 ^ m := by omega
        exact_mod_cast hnat
      rw [div_le_one h2m_pos]
      exact hu_le
  have hlower_lim :
      Tendsto (fun m : ℕ => 1 - 1 / (4 * (d - 1 / 2) ^ 2 * (m : ℝ))) atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ => (1 / (4 * (d - 1 / 2) ^ 2)) * ((m : ℝ))⁻¹) atTop (nhds 0) := by
      have hm := (tendsto_const_nhds (x := (1 : ℝ) / (4 * (d - 1 / 2) ^ 2))).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa only [Function.comp_apply, mul_zero] using hm
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr fun m => ?_
    have hne : 4 * (d - 1 / 2) ^ 2 ≠ 0 := by positivity
    field_simp [hne]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, fun m hm => (hcheb m hm).1⟩)
    (eventually_atTop.mpr ⟨1, fun m hm => (hcheb m hm).2⟩)

/-! ## 4. Theorem 1: Full Asymptotic Density `1` for All Real `c > log₄ 3` -/

private lemma iterShortcut_ge_div_two_pow (p y : ℕ) :
    (y : ℝ) / (2 : ℝ) ^ p ≤ (iterShortcut p y : ℝ) := by
  induction p generalizing y with
  | zero => simp [iterShortcut]
  | succ p ih =>
    have hstep : (y : ℝ) / 2 ≤ (shortcutStep y : ℝ) := by
      unfold shortcutStep
      rcases Nat.mod_two_eq_zero_or_one y with hpar | hpar
      · have h2 : 2 * (y / 2) = y := by omega
        simp only [hpar, ↓reduceIte]
        have : (2 : ℝ) * ((y / 2 : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast h2
        linarith
      · have hne : y % 2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        have hge : y ≤ (3 * y + 1) / 2 * 2 := by omega
        have : (y : ℝ) ≤ ((3 * y + 1) / 2 : ℕ) * (2 : ℝ) := by exact_mod_cast hge
        linarith
    have hdiv := ih (shortcutStep y)
    have hpow : (2 : ℝ) ^ (p + 1) = 2 * (2 : ℝ) ^ p := by rw [pow_succ, mul_comm]
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    calc
      (y : ℝ) / (2 : ℝ) ^ (p + 1) = ((y : ℝ) / 2) / (2 : ℝ) ^ p := by
        rw [hpow, div_div]
      _ ≤ (shortcutStep y : ℝ) / (2 : ℝ) ^ p := div_le_div_of_nonneg_right hstep h2p.le
      _ ≤ (iterShortcut p (shortcutStep y) : ℝ) := hdiv
      _ = (iterShortcut (p + 1) y : ℝ) := rfl

private lemma shortcutStep_le_mul_factor {z m : ℕ} (hm : 1 ≤ m) (hzm : (m : ℝ) ≤ (z : ℝ)) :
    (shortcutStep z : ℝ) ≤
      (z : ℝ) * (if z % 2 = 1 then (3 / 2) * (1 + 1 / (3 * (m : ℝ))) else 1 / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hz_pos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le hm_pos hzm
  unfold shortcutStep
  rcases Nat.mod_two_eq_zero_or_one z with hpar | hpar
  · simp only [hpar, ↓reduceIte]
    have h01 : (0 : ℕ) ≠ 1 := by decide
    simp only [h01, ↓reduceIte]
    have h2 : 2 * (z / 2) = z := by omega
    have hcast : (2 : ℝ) * ((z / 2 : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast h2
    linarith
  · simp only [hpar, ↓reduceIte]
    have hdiv : ((3 * z + 1) / 2 : ℕ) * 2 ≤ 3 * z + 1 := by omega
    have hcast : (((3 * z + 1) / 2 : ℕ) : ℝ) ≤ (3 * (z : ℝ) + 1) / 2 := by
      have : (((3 * z + 1) / 2 : ℕ) : ℝ) * 2 ≤ 3 * (z : ℝ) + 1 := by exact_mod_cast hdiv
      linarith
    have h1zm : (1 : ℝ) ≤ (z : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr hzm
    calc
      (((3 * z + 1) / 2 : ℕ) : ℝ) ≤ (3 * (z : ℝ) + 1) / 2 := hcast
      _ ≤ (3 * (z : ℝ) + (z : ℝ) / (m : ℝ)) / 2 := by linarith
      _ = (z : ℝ) * ((3 / 2) * (1 + 1 / (3 * (m : ℝ)))) := by
            field_simp [hm_pos.ne']

private lemma korec_claim_orbit_bound {m y : ℕ} (hm : 1 ≤ m)
    (hy_lo : (m : ℝ) * (2 : ℝ) ^ m ≤ (y : ℝ)) :
    (iterShortcut m y : ℝ) ≤
      (y : ℝ) * (1 + 1 / (3 * (m : ℝ))) ^ m * (3 : ℝ) ^ (korecS m y) / (2 : ℝ) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1m_pos : (0 : ℝ) < 1 + 1 / (3 * (m : ℝ)) := by positivity
  have step_aux : ∀ p : ℕ, p ≤ m →
      (iterShortcut p y : ℝ) ≤
        (y : ℝ) * (1 + 1 / (3 * (m : ℝ))) ^ (korecS p y) *
          (3 : ℝ) ^ (korecS p y) / (2 : ℝ) ^ p := by
    intro p hp
    induction p with
    | zero => simp [iterShortcut, korecS, oddShortcutCount]
    | succ p ih =>
      have ih' := ih (Nat.le_of_succ_le hp)
      have hp_lt : p < m := hp
      have hpow_le : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp_lt.le
      have hy_ge : (m : ℝ) ≤ (iterShortcut p y : ℝ) := by
        have hge := iterShortcut_ge_div_two_pow p y
        have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
        have hmul : (m : ℝ) * (2 : ℝ) ^ p ≤ (y : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hpow_le hm_pos.le) hy_lo
        have hm2 := (le_div_iff₀ h2p_pos).mpr hmul
        exact hm2.trans hge
      have hs := shortcutStep_le_mul_factor hm hy_ge
      have hiter : iterShortcut (p + 1) y = shortcutStep (iterShortcut p y) := by
        rw [iterShortcut_add p 1 y]; rfl
      have hS : korecS (p + 1) y =
          korecS p y + (if iterShortcut p y % 2 = 1 then 1 else 0) := rfl
      rw [hiter]
      by_cases hpar : iterShortcut p y % 2 = 1
      · simp only [hpar, ↓reduceIte] at hs hS
        have hfac : (0 : ℝ) ≤ (3 / 2) * (1 + 1 / (3 * (m : ℝ))) := by positivity
        have hmul := mul_le_mul_of_nonneg_right ih' hfac
        refine hs.trans (hmul.trans_eq ?_)
        rw [hS, pow_add, pow_one, pow_add, pow_one, pow_succ (2 : ℝ) p]
        ring
      · simp only [hpar, ↓reduceIte, add_zero] at hs hS
        have hmul := mul_le_mul_of_nonneg_right ih' (by norm_num : (0 : ℝ) ≤ 1 / 2)
        refine hs.trans (hmul.trans_eq ?_)
        rw [hS, pow_succ (2 : ℝ) p]
        ring
  have hfull := step_aux m le_rfl
  have hk_le : korecS m y ≤ m := oddShortcutCount_le m y
  have h1_le : (1 : ℝ) ≤ 1 + 1 / (3 * (m : ℝ)) := by
    have : 0 ≤ 1 / (3 * (m : ℝ)) := by positivity
    linarith
  have hpow_le : (1 + 1 / (3 * (m : ℝ))) ^ (korecS m y) ≤ (1 + 1 / (3 * (m : ℝ))) ^ m :=
    pow_le_pow_right₀ h1_le hk_le
  have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ korecS m y := by positivity
  have hypos : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  refine hfull.trans ?_
  gcongr

private lemma korec_claim_contraction {c : ℝ} (hc_lo : Real.log 3 / Real.log 4 < c) (hc_hi : c < 1) :
    ∃ d : ℝ, 1 / 2 < d ∧ d < c * Real.log 2 / Real.log 3 ∧
      ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ m a y : ℕ, n₁ ≤ m →
        (a : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1) →
        (m : ℝ) * (2 : ℝ) ^ m ≤ (y : ℝ) → (y : ℝ) < (a : ℝ) →
        (korecS m y : ℝ) < (m : ℝ) * d →
        (iterShortcut m y : ℝ) < (y : ℝ) ^ c := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hratio_gt : 1 / 2 < c * Real.log 2 / Real.log 3 := by
    rw [hlog4_eq] at hc_lo
    rw [lt_div_iff₀ hlog3_pos]
    have hmul : Real.log 3 < c * (2 * Real.log 2) := by
      have := mul_lt_mul_of_pos_right hc_lo (by positivity : 0 < 2 * Real.log 2)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  let d := (1 / 2 + c * Real.log 2 / Real.log 3) / 2
  have hd_lo : 1 / 2 < d := by dsimp [d]; linarith
  have hd_hi : d < c * Real.log 2 / Real.log 3 := by dsimp [d]; linarith
  let ε := c * Real.log 2 - d * Real.log 3
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have := (lt_div_iff₀ hlog3_pos).mp hd_hi
    linarith
  have htend : Tendsto (fun m : ℕ =>
      (1 + Real.log 8 + 2 * (1 - c) * Real.log (m : ℝ)) / (m : ℝ)) atTop (nhds 0) := by
    have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlog_nat : Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ)) atTop (nhds 0) :=
      hlog_div.comp tendsto_natCast_atTop_atTop
    have hinv_nat : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hcomb := ((tendsto_const_nhds (x := 1 + Real.log 8)).mul hinv_nat).add
      ((tendsto_const_nhds (x := 2 * (1 - c))).mul hlog_nat)
    rw [mul_zero, mul_zero, add_zero] at hcomb
    refine hcomb.congr' (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp [hm_ne]
  have hev := (tendsto_order.mp htend).2 ε hε_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let n₁ := max N₀ 2
  refine ⟨d, hd_lo, hd_hi, n₁, by omega, fun m a y hm_ge hay hy_lo hy_a hS => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hy_pos : (0 : ℝ) < (y : ℝ) := lt_of_lt_of_le (by positivity) hy_lo
  have h1c_pos : 0 < 1 - c := by linarith
  have hay_8 : (a : ℝ) < 8 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m := by
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hsq_le : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have h2m_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    calc
      (a : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1) := hay
      _ ≤ (4 * (m : ℝ) ^ 2) * (2 * (2 : ℝ) ^ m) := by
          rw [pow_succ (2 : ℝ) m, mul_comm ((2 : ℝ) ^ m) 2]
          exact mul_le_mul_of_nonneg_right hsq_le (by positivity)
      _ = 8 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m := by ring
  have hy_1c : (y : ℝ) ^ (1 - c) ≤ (8 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m) ^ (1 - c) :=
    Real.rpow_le_rpow hy_pos.le (le_of_lt (hy_a.trans hay_8)) h1c_pos.le
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1m_exp : (1 + 1 / (3 * (m : ℝ))) ^ m ≤ Real.exp 1 := by
    have hle : 1 + 1 / (3 * (m : ℝ)) ≤ Real.exp (1 / (3 * (m : ℝ))) := by
      have := Real.add_one_le_exp (1 / (3 * (m : ℝ)))
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hle m
    have hexp_mul :
        (Real.exp (1 / (3 * (m : ℝ)))) ^ m = Real.exp ((m : ℝ) * (1 / (3 * (m : ℝ)))) := by
      rw [← Real.exp_nat_mul]
    have hexp_le : Real.exp ((m : ℝ) * (1 / (3 * (m : ℝ)))) ≤ Real.exp 1 := by
      rw [Real.exp_le_exp]
      have : (m : ℝ) * (1 / (3 * (m : ℝ))) = 1 / 3 := by field_simp [hm_pos.ne']
      linarith
    exact hpow.trans (hexp_mul ▸ hexp_le)
  let R : ℝ :=
    (y : ℝ) ^ (1 - c) * (1 + 1 / (3 * (m : ℝ))) ^ m * (3 : ℝ) ^ korecS m y / (2 : ℝ) ^ m
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_le :
      R ≤ (8 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m) ^ (1 - c) * Real.exp 1 *
          (3 : ℝ) ^ korecS m y / (2 : ℝ) ^ m := by
    dsimp [R]
    gcongr
  have hlog_R : Real.log R < 0 := by
    have h1 := Real.log_le_log hR_pos hR_le
    have h8_pos : (0 : ℝ) < 8 * (m : ℝ) ^ 2 := by positivity
    have hlog_top :
        Real.log ((8 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m) ^ (1 - c) * Real.exp 1 *
            (3 : ℝ) ^ korecS m y / (2 : ℝ) ^ m) =
          (1 - c) * (Real.log 8 + 2 * Real.log (m : ℝ) + (m : ℝ) * Real.log 2) + 1 +
            (korecS m y : ℝ) * Real.log 3 - (m : ℝ) * Real.log 2 := by
      have ha1 : (8 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m) ≠ 0 := by positivity
      have ha2 : (8 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m) ^ (1 - c) ≠ 0 := by positivity
      have ha3 : (3 : ℝ) ^ korecS m y ≠ 0 := by positivity
      rw [Real.log_div (by positivity) h2m_pos.ne',
        Real.log_mul (by positivity) ha3,
        Real.log_mul ha2 (Real.exp_pos 1).ne',
        Real.log_rpow (by positivity),
        Real.log_mul h8_pos.ne' h2m_pos.ne',
        Real.log_mul (by norm_num) hm2_pos.ne',
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
      ring
    have hm_n0 := hN₀ m (le_trans (le_max_left N₀ 2) hm_ge)
    have hmul_lt : 1 + Real.log 8 + 2 * (1 - c) * Real.log (m : ℝ) < ε * (m : ℝ) :=
      (div_lt_iff₀ hm_pos).mp hm_n0
    have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
    have hc_pos : 0 < c := lt_trans (div_pos hlog3_pos (Real.log_pos (by norm_num))) hc_lo
    have h8c : (1 - c) * Real.log 8 ≤ Real.log 8 := by nlinarith
    have hk_lt : (korecS m y : ℝ) * Real.log 3 < (m : ℝ) * d * Real.log 3 :=
      mul_lt_mul_of_pos_right hS hlog3_pos
    have hlin :
        (1 - c) * (Real.log 8 + 2 * Real.log (m : ℝ) + (m : ℝ) * Real.log 2) + 1 +
          (korecS m y : ℝ) * Real.log 3 - (m : ℝ) * Real.log 2 < 0 := by
      dsimp [ε] at hmul_lt
      nlinarith
    linarith
  have hR_lt_one : R < 1 := by
    rw [← Real.exp_log hR_pos]
    exact Real.exp_lt_one_iff.mpr hlog_R
  have horb := korec_claim_orbit_bound hm1 hy_lo
  have hyc_pos : 0 < (y : ℝ) ^ c := Real.rpow_pos_of_pos hy_pos c
  have hy_split : (y : ℝ) = (y : ℝ) ^ c * (y : ℝ) ^ (1 - c) := by
    rw [← Real.rpow_add hy_pos]
    simp
  have hR_mul : (iterShortcut m y : ℝ) ≤ (y : ℝ) ^ c * R := by
    refine horb.trans_eq ?_
    dsimp [R]
    conv_lhs => rw [hy_split]
    ring
  calc
    (iterShortcut m y : ℝ) ≤ (y : ℝ) ^ c * R := hR_mul
    _ < (y : ℝ) ^ c * 1 := mul_lt_mul_of_pos_left hR_lt_one hyc_pos
    _ = (y : ℝ) ^ c := mul_one _

/-- Korec's contraction set `M_c = {y ∈ ℕ | ∃ n, T^n(y) < y^c}`. -/
def korecMc (c : ℝ) : Set ℕ :=
  {y : ℕ | ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c}

private lemma eventually_exists_korec_m (N₀ : ℕ) :
    ∀ᶠ a : ℕ in atTop,
      ∃ m : ℕ, N₀ ≤ m ∧ (m : ℝ) ^ 2 * (2 : ℝ) ^ m ≤ (a : ℝ) ∧
        (a : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1) := by
  let f : ℕ → ℕ := fun m => m ^ 2 * 2 ^ m
  have hf_strict : StrictMono f := by
    intro a b hab
    have hsq : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hab (by decide)
    have hpow : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide : 1 < 2) hab
    have hpow_pos : 0 < 2 ^ a := Nat.pow_pos (by decide)
    have hb2_pos : 0 < b ^ 2 := lt_of_le_of_lt (Nat.zero_le _) hsq
    calc
      f a = a ^ 2 * 2 ^ a := rfl
      _ < b ^ 2 * 2 ^ a := Nat.mul_lt_mul_of_pos_right hsq hpow_pos
      _ < b ^ 2 * 2 ^ b := Nat.mul_lt_mul_of_pos_left hpow hb2_pos
      _ = f b := rfl
  have hf_unbd : ∀ C : ℕ, ∃ m, C < f m := fun C =>
    ⟨C + 2, by
      dsimp [f]
      have h2 : 1 ≤ 2 ^ (C + 2) := Nat.pow_pos (by decide)
      nlinarith⟩
  refine eventually_atTop.mpr ⟨f (max N₀ 2), fun a ha => ?_⟩
  have hm_exists : ∃ m : ℕ, a < f m := hf_unbd a
  let M := Nat.find hm_exists
  have hM_gt : a < f M := Nat.find_spec hm_exists
  have hM_pos : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0] at hM_gt
      simp [f] at hM_gt
    · exact hpos
  let m := M - 1
  have hm_eq : M = m + 1 := (Nat.sub_add_cancel hM_pos).symm
  have hmin : f m ≤ a := by
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hm_exists (by omega : m < M) hlt
  have hm_ge : N₀ ≤ m := by
    have hle_M : max N₀ 2 < M := hf_strict.lt_iff_lt.mp (lt_of_le_of_lt ha hM_gt)
    dsimp [m]
    omega
  refine ⟨m, hm_ge, by exact_mod_cast hmin, ?_⟩
  rw [← hm_eq]
  exact_mod_cast hM_gt

private lemma korec_theorem1_lt_one {c : ℝ} (hc_lo : Real.log 3 / Real.log 4 < c) (hc_hi : c < 1) :
    open Classical in
    Tendsto (fun a : ℕ =>
      (((Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
        (a : ℝ)) atTop (nhds 1) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  obtain ⟨d, hd_lo, _, n₁, hn₁, hclaim⟩ := korec_claim_contraction hc_lo hc_hi
  have hlem2 := Metric.tendsto_atTop.mp (korec_lemma2 d hd_lo) (ε' / 3) (by positivity)
  obtain ⟨n₃, hn₃⟩ := hlem2
  have htend_m : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / (m : ℝ) ^ 2) atTop (nhds 0) := by
    have hlin : Tendsto (fun x : ℝ => (x + 1) / x ^ 2) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => 1 / x + 1 / x ^ 2) atTop (nhds (0 + 0)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0)))
      rw [add_zero] at h1
      refine h1.congr' (eventually_atTop.mpr ⟨1, fun x hx => ?_⟩)
      have hx0 : x ≠ 0 := by linarith
      field_simp [hx0]
    exact hlin.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp ((tendsto_order.mp htend_m).2 (ε' / 3) (by positivity))
  let N₀ := max n₁ (max n₂ (max n₃ 4))
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp (eventually_exists_korec_m N₀)
  refine ⟨max A₀ 1, fun a ha => ?_⟩
  obtain ⟨m, hm_ge, hma_sq, hma_hi⟩ := hA₀ a (le_trans (le_max_left _ _) ha)
  have hm_ge1 : n₁ ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm_ge2 : n₂ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge
  have hm_ge3 : n₃ ≤ m :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hm_ge
  have hm4 : 4 ≤ m :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hm_ge
  have ha_pos : 1 ≤ a := le_trans (le_max_right _ _) ha
  have ha_posR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgood_le_a :
      ((Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c)).card ≤ a :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range a)
  let b₀ := m * 2 ^ m
  have hma_lo : (m : ℝ) * (2 : ℝ) ^ m ≤ (a : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hsq : (m : ℝ) * (2 : ℝ) ^ m ≤ (m : ℝ) ^ 2 * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hm_le_sq h2m_nn
    exact hsq.trans hma_sq
  have hb₀_le_a : b₀ ≤ a := by
    dsimp [b₀]
    exact_mod_cast (by simpa using hma_lo : ((m * 2 ^ m : ℕ) : ℝ) ≤ (a : ℝ))
  let L := (a - b₀) / 2 ^ m
  have h2m_pos : 0 < 2 ^ m := pow_pos (by decide) m
  have hL_blocks :
      L * korecU m d ≤
        ((Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c)).card := by
    let blocks := (Finset.range L).biUnion (fun i =>
      (Finset.Ico (b₀ + i * 2 ^ m) (b₀ + i * 2 ^ m + 2 ^ m)).filter
        (fun y => (korecS m y : ℝ) < (m : ℝ) * d))
    have hdisj : (Finset.range L : Set ℕ).PairwiseDisjoint (fun i =>
        (Finset.Ico (b₀ + i * 2 ^ m) (b₀ + i * 2 ^ m + 2 ^ m)).filter
          (fun y => (korecS m y : ℝ) < (m : ℝ) * d)) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy1).1)
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy2).1)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : b₀ + i * 2 ^ m + 2 ^ m ≤ b₀ + j * 2 ^ m := by
          have : (i + 1) * 2 ^ m ≤ j * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) (by omega)
          nlinarith
        omega
      · have : b₀ + j * 2 ^ m + 2 ^ m ≤ b₀ + i * 2 ^ m := by
          have : (j + 1) * 2 ^ m ≤ i * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) (by omega)
          nlinarith
        omega
    have hblocks_card : blocks.card = L * korecU m d := by
      rw [Finset.card_biUnion hdisj]
      trans ∑ _i ∈ Finset.range L, korecU m d
      · refine Finset.sum_congr rfl fun i _ => korec_lemma1_shift_card (b₀ + i * 2 ^ m) m d
      · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hsub : blocks ⊆ (Finset.range a).filter
        (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c) := by
      intro y hy
      simp only [blocks, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        Finset.mem_Ico] at hy
      obtain ⟨i, hiL, ⟨hylo, hyhi⟩, hSy⟩ := hy
      have hy_lt_a : y < a := by
        have hstep1 : i * 2 ^ m + 2 ^ m ≤ L * 2 ^ m := by
          have : (i + 1) * 2 ^ m ≤ L * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) (by omega)
          nlinarith
        have hstep2 : L * 2 ^ m ≤ a - b₀ := Nat.div_mul_le_self (a - b₀) (2 ^ m)
        omega
      have hy_ge_b₀ : (m : ℝ) * (2 : ℝ) ^ m ≤ (y : ℝ) := by
        have : m * 2 ^ m ≤ y := by dsimp [b₀] at hylo; omega
        exact_mod_cast this
      have hy_lt_aR : (y : ℝ) < (a : ℝ) := by exact_mod_cast hy_lt_a
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt_a,
        ⟨m, hclaim m a y hm_ge1 hma_hi hy_ge_b₀ hy_lt_aR hSy⟩⟩
    rw [← hblocks_card]
    exact Finset.card_le_card hsub
  have hL_lower : (1 - ε' / 3) * (a : ℝ) ≤ (L : ℝ) * (2 : ℝ) ^ m := by
    have hrem_lt : a - b₀ < L * 2 ^ m + 2 ^ m := by
      have : a - b₀ = L * 2 ^ m + (a - b₀) % 2 ^ m := by
        dsimp [L]; rw [Nat.mul_comm, Nat.div_add_mod]
      have hmod := Nat.mod_lt (a - b₀) h2m_pos
      omega
    have hcast_rem : (a : ℝ) - ((m : ℝ) + 1) * (2 : ℝ) ^ m < (L : ℝ) * (2 : ℝ) ^ m := by
      have h1 : ((a - b₀ : ℕ) : ℝ) < (L : ℝ) * (2 : ℝ) ^ m + (2 : ℝ) ^ m := by exact_mod_cast hrem_lt
      have h2 : ((a - b₀ : ℕ) : ℝ) = (a : ℝ) - (m : ℝ) * (2 : ℝ) ^ m := by
        rw [Nat.cast_sub hb₀_le_a]
        push_cast [b₀]
        ring
      linarith
    have hm_ratio : ((m : ℝ) + 1) * (2 : ℝ) ^ m ≤ (ε' / 3) * (a : ℝ) := by
      have hm_lt := hn₂ m hm_ge2
      have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      have hmul1 : ((m : ℝ) + 1) < (ε' / 3) * (m : ℝ) ^ 2 := (div_lt_iff₀ hm2_pos).mp hm_lt
      have hmul2 : ((m : ℝ) + 1) * (2 : ℝ) ^ m ≤ (ε' / 3) * ((m : ℝ) ^ 2 * (2 : ℝ) ^ m) := by
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hmul1.le h2nn]
      exact hmul2.trans (mul_le_mul_of_nonneg_left hma_sq (by positivity))
    linarith
  have hU_lower : 1 - ε' / 3 < (korecU m d : ℝ) / (2 : ℝ) ^ m := by
    have hdist := hn₃ m hm_ge3
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hprod :
      (1 - ε' / 3) * (1 - ε' / 3) ≤
        (((Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
          (a : ℝ) := by
    have h2m_posR : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hL_nonneg : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    have hU_mul : (1 - ε' / 3) * (2 : ℝ) ^ m ≤ (korecU m d : ℝ) :=
      (le_div_iff₀ h2m_posR).mp hU_lower.le
    have h1eps_nn : 0 ≤ 1 - ε' / 3 := by
      have : ε' ≤ 1 / 2 := min_le_right _ _
      linarith
    have hcnt_mul : (1 - ε' / 3) * (1 - ε' / 3) * (a : ℝ) ≤
        ((L * korecU m d : ℕ) : ℝ) := by
      have hstep1 :
          (1 - ε' / 3) * (1 - ε' / 3) * (a : ℝ) ≤
            (1 - ε' / 3) * ((L : ℝ) * (2 : ℝ) ^ m) := by
        calc
          (1 - ε' / 3) * (1 - ε' / 3) * (a : ℝ)
              = (1 - ε' / 3) * ((1 - ε' / 3) * (a : ℝ)) := by ring
          _ ≤ (1 - ε' / 3) * ((L : ℝ) * (2 : ℝ) ^ m) :=
                mul_le_mul_of_nonneg_left hL_lower h1eps_nn
      have hstep2 :
          (1 - ε' / 3) * ((L : ℝ) * (2 : ℝ) ^ m) ≤ (L : ℝ) * (korecU m d : ℝ) := by
        calc
          (1 - ε' / 3) * ((L : ℝ) * (2 : ℝ) ^ m)
              = (L : ℝ) * ((1 - ε' / 3) * (2 : ℝ) ^ m) := by ring
          _ ≤ (L : ℝ) * (korecU m d : ℝ) := mul_le_mul_of_nonneg_left hU_mul hL_nonneg
      push_cast
      exact hstep1.trans hstep2
    have hcnt_leR : ((L * korecU m d : ℕ) : ℝ) ≤
        (((Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c)).card : ℝ) := by
      exact_mod_cast hL_blocks
    rw [le_div_iff₀ ha_posR]
    exact hcnt_mul.trans hcnt_leR
  have hle_one :
      (((Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
        (a : ℝ) ≤ 1 := by
    rw [div_le_one ha_posR]
    exact_mod_cast hgood_le_a
  have h1_sub : 1 - ε' < (1 - ε' / 3) * (1 - ε' / 3) := by
    have : 0 < ε' / 3 * (1 - ε' / 3) := by
      have : ε' ≤ 1 / 2 := min_le_right _ _
      nlinarith
    nlinarith [sq_pos_of_pos hε'_pos]
  rw [Real.dist_eq, abs_lt]
  have hε'_le : ε' ≤ ε := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

/-- **Korec (1994) Theorem 1 (Shortcut Map):**
For every real `c > log₄ 3 = Real.log 3 / Real.log 4`, the set
`M_c = {y ∈ ℕ | ∃ n, T^n(y) < y^c}` has full asymptotic natural density `1`. -/
theorem korec_theorem1 (c : ℝ) (hc : Real.log 3 / Real.log 4 < c) :
    open Classical in
    Tendsto (fun a : ℕ =>
      (((Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
        (a : ℝ)) atTop (nhds 1) := by
  classical
  by_cases hc1 : c < 1
  · exact korec_theorem1_lt_one hc hc1
  · let c₀ := (Real.log 3 / Real.log 4 + 1) / 2
    have hlog3_lt4 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hratio_lt1 : Real.log 3 / Real.log 4 < 1 := (div_lt_one hlog4_pos).mpr hlog3_lt4
    have hc₀_lo : Real.log 3 / Real.log 4 < c₀ := by dsimp [c₀]; linarith
    have hc₀_hi : c₀ < 1 := by dsimp [c₀]; linarith
    have hc₀_le_c : c₀ ≤ c := by linarith
    have hbase := korec_theorem1_lt_one hc₀_lo hc₀_hi
    have hmono : ∀ a : ℕ, 1 ≤ a →
        (((Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c₀)).card : ℝ) /
            (a : ℝ) - 1 / (a : ℝ) ≤
          (((Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
            (a : ℝ) ∧
        (((Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
            (a : ℝ) ≤ 1 := by
      intro a ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      let Fc₀ := (Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c₀)
      let Fc := (Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c)
      have hsub : Fc₀.erase 0 ⊆ Fc := by
        intro y hy
        obtain ⟨hy_ne0, hy_mem⟩ := Finset.mem_erase.mp hy
        obtain ⟨hy_lt, n, hn⟩ := Finset.mem_filter.mp hy_mem
        have hy_ltN : y < a := Finset.mem_range.mp hy_lt
        have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
        have hrpow : (y : ℝ) ^ c₀ ≤ (y : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le hy1 hc₀_le_c
        exact Finset.mem_filter.mpr ⟨hy_lt, ⟨n, lt_of_lt_of_le hn hrpow⟩⟩
      have hcard_le : Fc₀.card ≤ Fc.card + 1 := by
        have h1 : Fc₀.card - 1 ≤ (Fc₀.erase 0).card := Finset.pred_card_le_card_erase
        have h2 : (Fc₀.erase 0).card ≤ Fc.card := Finset.card_le_card hsub
        omega
      have hcard_a : Fc.card ≤ a := (Finset.card_filter_le _ _).trans_eq (Finset.card_range a)
      refine ⟨?_, ?_⟩
      · have hcast : (Fc₀.card : ℝ) ≤ (Fc.card : ℝ) + 1 := by exact_mod_cast hcard_le
        have hd1 : (Fc₀.card : ℝ) / (a : ℝ) - 1 / (a : ℝ) = ((Fc₀.card : ℝ) - 1) / (a : ℝ) := by
          rw [sub_div]
        rw [hd1, div_le_div_iff₀ ha_pos ha_pos]
        nlinarith [ha_pos]
      · rw [div_le_one ha_pos]
        exact_mod_cast hcard_a
    have hinv : Tendsto (fun a : ℕ => ((a : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlow : Tendsto (fun a : ℕ =>
        (((Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c₀)).card : ℝ) /
            (a : ℝ) - 1 / (a : ℝ)) atTop (nhds (1 - 0)) := by
      refine hbase.sub ?_
      simpa [one_div] using hinv
    rw [sub_zero] at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (eventually_atTop.mpr ⟨1, fun a ha => (hmono a ha).1⟩)
      (eventually_atTop.mpr ⟨1, fun a ha => (hmono a ha).2⟩)

/-- **Korec (1994) Theorem 1 (Collatz Map `iterCollatz` Corollary):**
Via `iterShortcut_embeds`, the same full-density-`1` sublinear contraction holds for `iterCollatz`. -/
theorem korec_theorem1_collatz (c : ℝ) (hc : Real.log 3 / Real.log 4 < c) :
    open Classical in
    Tendsto (fun a : ℕ =>
      (((Finset.range a).filter (fun y => ∃ s : ℕ, (iterCollatz s y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
        (a : ℝ)) atTop (nhds 1) := by
  classical
  have hbase := korec_theorem1 c hc
  have hbounds : ∀ a : ℕ, 1 ≤ a →
      (((Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
          (a : ℝ) ≤
        (((Finset.range a).filter (fun y => ∃ s : ℕ, (iterCollatz s y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
          (a : ℝ) ∧
      (((Finset.range a).filter (fun y => ∃ s : ℕ, (iterCollatz s y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
          (a : ℝ) ≤ 1 := by
    intro a ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    let Fs := (Finset.range a).filter (fun y => ∃ n : ℕ, (iterShortcut n y : ℝ) < (y : ℝ) ^ c)
    let Fc := (Finset.range a).filter (fun y => ∃ s : ℕ, (iterCollatz s y : ℝ) < (y : ℝ) ^ c)
    have hsub : Fs ⊆ Fc := by
      intro y hy
      obtain ⟨hy_lt, n, hn⟩ := Finset.mem_filter.mp hy
      obtain ⟨s, hs⟩ := iterShortcut_embeds n y
      exact Finset.mem_filter.mpr ⟨hy_lt, ⟨s, hs ▸ hn⟩⟩
    have hle_c : Fs.card ≤ Fc.card := Finset.card_le_card hsub
    have hle_a : Fc.card ≤ a := (Finset.card_filter_le _ _).trans_eq (Finset.card_range a)
    refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hle_c) ha_pos.le, ?_⟩
    rw [div_le_one ha_pos]
    exact_mod_cast hle_a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hbase tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, fun a ha => (hbounds a ha).1⟩)
    (eventually_atTop.mpr ⟨1, fun a ha => (hbounds a ha).2⟩)

/-! ## 5. Korec Examples 1 & 2 (Density-1 Blindness Counterexamples, Barrier `B-06`) -/

/-- Korec (1994) Example 1 map: fixes every square `y` and maps non-squares `y ↦ y - 1`. -/
noncomputable def korecEx1Step (y : ℕ) : ℕ :=
  open Classical in if IsSquare y then y else y - 1

private lemma korecEx1Step_sq {r : ℕ} : korecEx1Step (r * r) = r * r := by
  unfold korecEx1Step
  simp [IsSquare, show ∃ k, r * r = k * k from ⟨r, rfl⟩]

private lemma korecEx1Step_iter_ge_sq {r y : ℕ} (hlo : r * r ≤ y) (n : ℕ) :
    r * r ≤ korecEx1Step^[n] y := by
  induction n generalizing y with
  | zero => simpa using hlo
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine ih ?_
    unfold korecEx1Step
    split_ifs with hsq
    · exact hlo
    · have hne : y ≠ r * r := fun heq => hsq ⟨r, heq⟩
      omega

/-- **Korec (1994) Example 1:**
`korecEx1Step` drops in `1` step (`k = 1`) on density `1` of all integers (every non-square
satisfies `t(y) < y`), yet for every real `c < 1` the set `{y ≥ 1 | ∃ n, t^n(y) < y^c}` is finite
(and thus has asymptotic density `0`), showing `lim D(k) = 1` does not yield `y^c` contraction. -/
theorem korec_example1 :
    open Classical in
    (∀ k : ℕ, 1 ≤ k →
      Tendsto (fun a : ℕ =>
        (((Finset.range a).filter (fun y => ∃ n ≤ k, korecEx1Step^[n] y < y)).card : ℝ) /
          (a : ℝ)) atTop (nhds 1)) ∧
    (∀ c : ℝ, c < 1 →
      {y : ℕ | 1 ≤ y ∧ ∃ n : ℕ, (korecEx1Step^[n] y : ℝ) < (y : ℝ) ^ c}.Finite ∧
      Tendsto (fun a : ℕ =>
        (((Finset.range a).filter
          (fun y => 1 ≤ y ∧ ∃ n : ℕ, (korecEx1Step^[n] y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
          (a : ℝ)) atTop (nhds 0)) := by
  classical
  constructor
  · intro k hk
    have hnon_sq : ∀ a : ℕ, 1 ≤ a →
        1 - ((Nat.sqrt a + 1 : ℕ) : ℝ) / (a : ℝ) ≤
          (((Finset.range a).filter (fun y => ∃ n ≤ k, korecEx1Step^[n] y < y)).card : ℝ) /
            (a : ℝ) ∧
        (((Finset.range a).filter (fun y => ∃ n ≤ k, korecEx1Step^[n] y < y)).card : ℝ) /
            (a : ℝ) ≤ 1 := by
      intro a ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      let Sqs := (Finset.range a).filter IsSquare
      let Good := (Finset.range a).filter (fun y => ∃ n ≤ k, korecEx1Step^[n] y < y)
      have hSqs_sub : Sqs ⊆ (Finset.range (Nat.sqrt a + 1)).image (fun r => r * r) := by
        intro y hy
        obtain ⟨hy_lt, r, rfl⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr ?_, rfl⟩
        rw [Nat.lt_succ_iff, Nat.le_sqrt]
        exact (Finset.mem_range.mp hy_lt).le
      have hSqs_card : Sqs.card ≤ Nat.sqrt a + 1 :=
        (Finset.card_le_card hSqs_sub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
      have hcompl_sub : (Finset.range a \ Sqs) ⊆ Good := by
        intro y hy
        obtain ⟨hy_lt, hy_nsq⟩ := Finset.mem_sdiff.mp hy
        have hy_nsq' : ¬ IsSquare y := fun hs => hy_nsq (Finset.mem_filter.mpr ⟨hy_lt, hs⟩)
        have hy_pos : 1 ≤ y := by
          rcases Nat.eq_zero_or_pos y with rfl | hpos
          · exact absurd ⟨0, rfl⟩ hy_nsq'
          · exact hpos
        have hstep1 : korecEx1Step^[1] y < y := by
          rw [Function.iterate_one]
          unfold korecEx1Step
          simp only [hy_nsq', ↓reduceIte]
          omega
        exact Finset.mem_filter.mpr ⟨hy_lt, ⟨1, hk, hstep1⟩⟩
      have hGood_lb : a - (Nat.sqrt a + 1) ≤ Good.card := by
        have hdis : a ≤ Sqs.card + Good.card := by
          have hsdiff : a - Sqs.card ≤ (Finset.range a \ Sqs).card := by
            have hss : Sqs ⊆ Finset.range a := Finset.filter_subset _ _
            rw [Finset.card_sdiff_of_subset hss, Finset.card_range]
          have hc := Finset.card_le_card hcompl_sub
          omega
        omega
      have hGood_ub : Good.card ≤ a := (Finset.card_filter_le _ _).trans_eq (Finset.card_range a)
      refine ⟨?_, ?_⟩
      · have hcast : (a : ℝ) - ((Nat.sqrt a + 1 : ℕ) : ℝ) ≤ (Good.card : ℝ) := by
          have : (a : ℝ) ≤ (Good.card : ℝ) + ((Nat.sqrt a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ Good.card + (Nat.sqrt a + 1))
          linarith
        have hdiv := div_le_div_of_nonneg_right hcast ha_pos.le
        rw [sub_div, div_self ha_pos.ne'] at hdiv
        exact hdiv
      · rw [div_le_one ha_pos]
        exact_mod_cast hGood_ub
    have hsqrt_tend : Tendsto (fun a : ℕ => ((Nat.sqrt a + 1 : ℕ) : ℝ) / (a : ℝ)) atTop (nhds 0) := by
      have h0 : Tendsto (fun a : ℕ => 2 * ((a : ℝ) ^ (-(1 / 2 : ℝ)))) atTop (nhds 0) := by
        have hr := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
        simpa [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hr
      have hbd : ∀ a : ℕ, 1 ≤ a → 0 ≤ ((Nat.sqrt a + 1 : ℕ) : ℝ) / (a : ℝ) ∧
          ((Nat.sqrt a + 1 : ℕ) : ℝ) / (a : ℝ) ≤ 2 * ((a : ℝ) ^ (-(1 / 2 : ℝ))) := by
        intro a ha
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
        refine ⟨by positivity, ?_⟩
        have hsq : (Nat.sqrt a : ℝ) ^ 2 ≤ (a : ℝ) := by
          simpa [sq] using (by exact_mod_cast Nat.sqrt_le a : (Nat.sqrt a : ℝ) * (Nat.sqrt a : ℝ) ≤ (a : ℝ))
        have hrt : (Nat.sqrt a : ℝ) ≤ Real.sqrt (a : ℝ) := Real.le_sqrt_of_sq_le hsq
        have hsqrt1 : ((Nat.sqrt a + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (a : ℝ) := by
          have h1 : (1 : ℝ) ≤ Real.sqrt (a : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast ha)
          push_cast; linarith
        have hrpow_eq : Real.sqrt (a : ℝ) / (a : ℝ) = (a : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one (a : ℝ), ← Real.rpow_add ha_pos]
          norm_num
        calc
          ((Nat.sqrt a + 1 : ℕ) : ℝ) / (a : ℝ)
              ≤ (2 * Real.sqrt (a : ℝ)) / (a : ℝ) := div_le_div_of_nonneg_right hsqrt1 ha_pos.le
          _ = 2 * (Real.sqrt (a : ℝ) / (a : ℝ)) := by ring
          _ = 2 * (a : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hrpow_eq]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (eventually_atTop.mpr ⟨1, fun a ha => (hbd a ha).1⟩)
        (eventually_atTop.mpr ⟨1, fun a ha => (hbd a ha).2⟩)
    have hlow : Tendsto (fun a : ℕ => 1 - ((Nat.sqrt a + 1 : ℕ) : ℝ) / (a : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hsqrt_tend
    rw [sub_zero] at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (eventually_atTop.mpr ⟨1, fun a ha => (hnon_sq a ha).1⟩)
      (eventually_atTop.mpr ⟨1, fun a ha => (hnon_sq a ha).2⟩)
  · intro c hc
    have hfin : {y : ℕ | 1 ≤ y ∧ ∃ n : ℕ, (korecEx1Step^[n] y : ℝ) < (y : ℝ) ^ c}.Finite := by
      have htend_c : Tendsto (fun x : ℝ => x ^ (1 - c)) atTop atTop :=
        tendsto_rpow_atTop (sub_pos.mpr hc)
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend_c.eventually_gt_atTop 4)
      let B := Nat.ceil M₀ + 4
      refine Set.Finite.subset (Set.finite_lt_nat B) ?_
      intro y ⟨hy1, n, hn⟩
      by_contra hlt
      have hB_le_y : B ≤ y := not_lt.mp hlt
      let r := Nat.sqrt y
      have hr2_le : r * r ≤ y := Nat.sqrt_le y
      have hy_lt_succ : y < (r + 1) * (r + 1) := Nat.lt_succ_sqrt y
      have hr_pos : 1 ≤ r := Nat.sqrt_pos.mpr (by omega)
      have hmin : r * r ≤ korecEx1Step^[n] y := korecEx1Step_iter_ge_sq hr2_le n
      have hy_4r2 : (y : ℝ) < 4 * ((r * r : ℕ) : ℝ) := by
        have hnat : y < 4 * (r * r) := by nlinarith
        exact_mod_cast hnat
      have hy_r : M₀ ≤ (y : ℝ) := by
        have : Nat.ceil M₀ ≤ y := by dsimp [B] at hB_le_y; omega
        exact (Nat.le_ceil M₀).trans (by exact_mod_cast this)
      have hy1c : 4 < (y : ℝ) ^ (1 - c) := hM₀ (y : ℝ) hy_r
      have hy_posR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
      have hyc_pos : 0 < (y : ℝ) ^ c := Real.rpow_pos_of_pos hy_posR c
      have h4yc : 4 * (y : ℝ) ^ c < (y : ℝ) := by
        calc
          4 * (y : ℝ) ^ c < (y : ℝ) ^ (1 - c) * (y : ℝ) ^ c :=
            mul_lt_mul_of_pos_right hy1c hyc_pos
          _ = (y : ℝ) ^ ((1 - c) + c) := (Real.rpow_add hy_posR _ _).symm
          _ = (y : ℝ) := by simp
      have hminR : ((r * r : ℕ) : ℝ) ≤ (korecEx1Step^[n] y : ℝ) := by exact_mod_cast hmin
      linarith
    refine ⟨hfin, ?_⟩
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have hbd : ∀ a : ℕ, 1 ≤ a → 0 ≤
        (((Finset.range a).filter
          (fun y => 1 ≤ y ∧ ∃ n : ℕ, (korecEx1Step^[n] y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
          (a : ℝ) ∧
        (((Finset.range a).filter
          (fun y => 1 ≤ y ∧ ∃ n : ℕ, (korecEx1Step^[n] y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
          (a : ℝ) ≤ ((B + 1 : ℕ) : ℝ) / (a : ℝ) := by
      intro a ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      refine ⟨by positivity, div_le_div_of_nonneg_right ?_ ha_pos.le⟩
      have hsub : (Finset.range a).filter
          (fun y => 1 ≤ y ∧ ∃ n : ℕ, (korecEx1Step^[n] y : ℝ) < (y : ℝ) ^ c) ⊆
          Finset.range (B + 1) := by
        intro y hy
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB (Finset.mem_filter.mp hy).2))
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range (B + 1))
    have hzero : Tendsto (fun a : ℕ => ((B + 1 : ℕ) : ℝ) * ((a : ℝ))⁻¹) atTop (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_const_nhds (x := ((B + 1 : ℕ) : ℝ))).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hzero.congr fun a => by rw [← div_eq_mul_inv])
      (eventually_atTop.mpr ⟨1, fun a ha => (hbd a ha).1⟩)
      (eventually_atTop.mpr ⟨1, fun a ha => (hbd a ha).2⟩)

/-- Predicate for powers of `2`. -/
def IsPowTwo (y : ℕ) : Prop := ∃ k : ℕ, y = 2 ^ k

/-- Korec (1994) Example 2 map for `0 < d < 1`:
fixes `0` and powers of `2`, and sends every other `y` to `2 ^ ⌊d * log₂ y⌋`. -/
noncomputable def korecEx2Step (d : ℝ) (y : ℕ) : ℕ :=
  open Classical in if y = 0 ∨ IsPowTwo y then y else 2 ^ Nat.floor (d * Real.log (y : ℝ) / Real.log 2)

private lemma korecEx2Step_idemp (d : ℝ) (y : ℕ) :
    korecEx2Step d (korecEx2Step d y) = korecEx2Step d y := by
  classical
  unfold korecEx2Step
  split_ifs with h h'
  · rfl
  · rfl
  · exact absurd (Or.inr ⟨_, rfl⟩) h'

private lemma korecEx2Step_iter (d : ℝ) (y : ℕ) :
    ∀ n : ℕ, 1 ≤ n → (korecEx2Step d)^[n] y = korecEx2Step d y := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k => rw [Function.iterate_succ_apply', ih (by omega), korecEx2Step_idemp]

/-- **Korec (1994) Example 2:**
For `0 < d < 1`, `{y | ∃ n, t^n(y) < y^c}` has asymptotic density `1` whenever `d < c`,
and is finite (hence has asymptotic density `0`) whenever `c < d`. -/
theorem korec_example2 {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    open Classical in
    (∀ c : ℝ, d < c →
      Tendsto (fun a : ℕ =>
        (((Finset.range a).filter
          (fun y => ∃ n : ℕ, ((korecEx2Step d)^[n] y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
          (a : ℝ)) atTop (nhds 1)) ∧
    (∀ c : ℝ, c < d →
      {y : ℕ | 1 ≤ y ∧ ∃ n : ℕ, ((korecEx2Step d)^[n] y : ℝ) < (y : ℝ) ^ c}.Finite ∧
      Tendsto (fun a : ℕ =>
        (((Finset.range a).filter
          (fun y => 1 ≤ y ∧ ∃ n : ℕ, ((korecEx2Step d)^[n] y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
          (a : ℝ)) atTop (nhds 0)) := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro c hdc
    have hbd : ∀ a : ℕ, 2 ≤ a →
        1 - ((Nat.log 2 a + 2 : ℕ) : ℝ) / (a : ℝ) ≤
          (((Finset.range a).filter
            (fun y => ∃ n : ℕ, ((korecEx2Step d)^[n] y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
            (a : ℝ) ∧
          (((Finset.range a).filter
            (fun y => ∃ n : ℕ, ((korecEx2Step d)^[n] y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
            (a : ℝ) ≤ 1 := by
      intro a ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      let Exc := insert 1 ((Finset.range a).filter (fun y => y = 0 ∨ IsPowTwo y))
      let Good := (Finset.range a).filter
        (fun y => ∃ n : ℕ, ((korecEx2Step d)^[n] y : ℝ) < (y : ℝ) ^ c)
      have hExc_sub : Exc ⊆ insert 0 ((Finset.range (Nat.log 2 a + 1)).image (2 ^ ·)) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyf
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
        · obtain ⟨hy_lt, rfl | ⟨k, rfl⟩⟩ := Finset.mem_filter.mp hyf
          · exact Finset.mem_insert_self 0 _
          · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩)
            rw [Nat.lt_succ_iff]
            exact Nat.le_log_of_pow_le (by decide) (Finset.mem_range.mp hy_lt).le
      have hExc_card : Exc.card ≤ Nat.log 2 a + 2 := by
        refine (Finset.card_le_card hExc_sub).trans ?_
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          (Finset.card_image_le.trans_eq (Finset.card_range _)) 1)
      have hsub : (Finset.range a \ Exc) ⊆ Good := by
        intro y hy
        obtain ⟨hy_lt, hy_nexc⟩ := Finset.mem_sdiff.mp hy
        have hy_ne1 : y ≠ 1 := fun h1 => hy_nexc (h1 ▸ Finset.mem_insert_self 1 _)
        have hnot : ¬ (y = 0 ∨ IsPowTwo y) := fun h0 =>
          hy_nexc (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy_lt, h0⟩))
        have hy2 : 2 ≤ y := by
          rcases Nat.lt_trichotomy y 1 with h0 | rfl | hgt
          · exact absurd (Or.inl (by omega)) hnot
          · exact absurd rfl hy_ne1
          · exact hgt
        have hy_posR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
        have hy1R : (1 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 1 < y)
        have hkval : korecEx2Step d y = 2 ^ Nat.floor (d * Real.log (y : ℝ) / Real.log 2) := by
          simp [korecEx2Step, hnot]
        have hpow_le : (korecEx2Step d y : ℝ) ≤ (y : ℝ) ^ d := by
          rw [hkval]
          have hfl_nn : 0 ≤ d * Real.log (y : ℝ) / Real.log 2 := by
            have := Real.log_pos hy1R
            positivity
          have hfl : (Nat.floor (d * Real.log (y : ℝ) / Real.log 2) : ℝ) ≤
              d * Real.log (y : ℝ) / Real.log 2 := Nat.floor_le hfl_nn
          have h2_eq : ((2 ^ Nat.floor (d * Real.log (y : ℝ) / Real.log 2) : ℕ) : ℝ) =
              (2 : ℝ) ^ ((Nat.floor (d * Real.log (y : ℝ) / Real.log 2) : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; norm_cast
          rw [h2_eq]
          have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hfl
          refine hpow.trans_eq ?_
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            mul_comm, div_mul_cancel₀ _ hlog2_pos.ne', Real.rpow_def_of_pos hy_posR, mul_comm]
        have hyd_lt : (y : ℝ) ^ d < (y : ℝ) ^ c := Real.rpow_lt_rpow_of_exponent_lt hy1R hdc
        exact Finset.mem_filter.mpr ⟨hy_lt, ⟨1, lt_of_le_of_lt hpow_le hyd_lt⟩⟩
      have hGood_lb : a - (Nat.log 2 a + 2) ≤ Good.card := by
        have hdiff : (Finset.range a \ Exc).card ≤ Good.card := Finset.card_le_card hsub
        have hsdiff := Finset.card_sdiff_add_card_inter (Finset.range a) Exc
        have hinter : (Finset.range a ∩ Exc).card ≤ Exc.card :=
          Finset.card_le_card Finset.inter_subset_right
        rw [Finset.card_range] at hsdiff
        omega
      have hGood_ub : Good.card ≤ a := (Finset.card_filter_le _ _).trans_eq (Finset.card_range a)
      refine ⟨?_, ?_⟩
      · have hcast : (a : ℝ) - ((Nat.log 2 a + 2 : ℕ) : ℝ) ≤ (Good.card : ℝ) := by
          have : (a : ℝ) ≤ (Good.card : ℝ) + ((Nat.log 2 a + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : a ≤ Good.card + (Nat.log 2 a + 2))
          linarith
        have hdiv := div_le_div_of_nonneg_right hcast ha_pos.le
        rw [sub_div, div_self ha_pos.ne'] at hdiv
        exact hdiv
      · rw [div_le_one ha_pos]
        exact_mod_cast hGood_ub
    have hlog_tend : Tendsto (fun a : ℕ => ((Nat.log 2 a + 2 : ℕ) : ℝ) / (a : ℝ)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hlog_nat : Tendsto (fun a : ℕ => (Real.log 2)⁻¹ * (Real.log (a : ℝ) / (a : ℝ)) +
          2 * ((a : ℝ))⁻¹) atTop (nhds ((Real.log 2)⁻¹ * 0 + 2 * 0)) :=
        ((tendsto_const_nhds (x := (Real.log 2)⁻¹)).mul (h0.comp tendsto_natCast_atTop_atTop)).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
      rw [mul_zero, mul_zero, add_zero] at hlog_nat
      have hbounds : ∀ a : ℕ, 2 ≤ a →
          0 ≤ ((Nat.log 2 a + 2 : ℕ) : ℝ) / (a : ℝ) ∧
          ((Nat.log 2 a + 2 : ℕ) : ℝ) / (a : ℝ) ≤
            (Real.log 2)⁻¹ * (Real.log (a : ℝ) / (a : ℝ)) + 2 * ((a : ℝ))⁻¹ := by
        intro a ha
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
        refine ⟨by positivity, ?_⟩
        have h2pow : ((2 ^ Nat.log 2 a : ℕ) : ℝ) ≤ (a : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog_le : (Nat.log 2 a : ℝ) * Real.log 2 ≤ Real.log (a : ℝ) := by
          have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ Nat.log 2 a : ℕ)) h2pow
          push_cast at h
          rwa [Real.log_pow] at h
        have hnat_log : (Nat.log 2 a : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (a : ℝ) := by
          have := (le_div_iff₀ hlog2_pos).mpr hlog_le
          rwa [div_eq_inv_mul] at this
        calc
          ((Nat.log 2 a + 2 : ℕ) : ℝ) / (a : ℝ)
              = ((Nat.log 2 a : ℝ) + 2) / (a : ℝ) := by push_cast; rfl
          _ ≤ ((Real.log 2)⁻¹ * Real.log (a : ℝ) + 2) / (a : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) ha_pos.le
          _ = (Real.log 2)⁻¹ * (Real.log (a : ℝ) / (a : ℝ)) + 2 * ((a : ℝ))⁻¹ := by
              field_simp [ha_pos.ne', hlog2_pos.ne']
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_nat
        (eventually_atTop.mpr ⟨2, fun a ha => (hbounds a ha).1⟩)
        (eventually_atTop.mpr ⟨2, fun a ha => (hbounds a ha).2⟩)
    have hlow : Tendsto (fun a : ℕ => 1 - ((Nat.log 2 a + 2 : ℕ) : ℝ) / (a : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hlog_tend
    rw [sub_zero] at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (eventually_atTop.mpr ⟨2, fun a ha => (hbd a ha).1⟩)
      (eventually_atTop.mpr ⟨2, fun a ha => (hbd a ha).2⟩)
  · intro c hc
    have hfin : {y : ℕ | 1 ≤ y ∧ ∃ n : ℕ, ((korecEx2Step d)^[n] y : ℝ) < (y : ℝ) ^ c}.Finite := by
      have htend_dc : Tendsto (fun x : ℝ => x ^ (d - c)) atTop atTop :=
        tendsto_rpow_atTop (sub_pos.mpr hc)
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend_dc.eventually_gt_atTop 2)
      let B := Nat.ceil M₀ + 4
      refine Set.Finite.subset (Set.finite_lt_nat B) ?_
      intro y ⟨hy1, n, hn⟩
      by_contra hlt
      have hB_le_y : B ≤ y := not_lt.mp hlt
      have hy2 : 2 ≤ y := by dsimp [B] at hB_le_y; omega
      have hy_posR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hy1R : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp only [Function.iterate_zero, id_eq] at hn
        have hc1 : c < 1 := hc.trans hd1
        have hyc_le : (y : ℝ) ^ c ≤ (y : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hy1R hc1.le
        linarith
      · rw [korecEx2Step_iter d y n hn_pos] at hn
        unfold korecEx2Step at hn
        split_ifs at hn with hspec
        · have hc1 : c < 1 := hc.trans hd1
          have hyc_le : (y : ℝ) ^ c ≤ (y : ℝ) := by
            simpa using Real.rpow_le_rpow_of_exponent_le hy1R hc1.le
          linarith
        · have hyM : M₀ ≤ (y : ℝ) :=
            (Nat.le_ceil M₀).trans (by exact_mod_cast (by dsimp [B] at hB_le_y; omega : Nat.ceil M₀ ≤ y))
          have h2dc : 2 < (y : ℝ) ^ (d - c) := hM₀ (y : ℝ) hyM
          have hyc_pos : 0 < (y : ℝ) ^ c := Real.rpow_pos_of_pos hy_posR c
          have h2yc_lt : 2 * (y : ℝ) ^ c < (y : ℝ) ^ d := by
            calc
              2 * (y : ℝ) ^ c < (y : ℝ) ^ (d - c) * (y : ℝ) ^ c :=
                mul_lt_mul_of_pos_right h2dc hyc_pos
              _ = (y : ℝ) ^ ((d - c) + c) := (Real.rpow_add hy_posR _ _).symm
              _ = (y : ℝ) ^ d := by ring_nf
          have hfl_gt : d * Real.log (y : ℝ) / Real.log 2 - 1 <
              (Nat.floor (d * Real.log (y : ℝ) / Real.log 2) : ℝ) := by
            linarith [Nat.lt_floor_add_one (d * Real.log (y : ℝ) / Real.log 2)]
          have h2_eq : ((2 ^ Nat.floor (d * Real.log (y : ℝ) / Real.log 2) : ℕ) : ℝ) =
              (2 : ℝ) ^ ((Nat.floor (d * Real.log (y : ℝ) / Real.log 2) : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; norm_cast
          have hlow_pow : (y : ℝ) ^ d / 2 <
              ((2 ^ Nat.floor (d * Real.log (y : ℝ) / Real.log 2) : ℕ) : ℝ) := by
            rw [h2_eq]
            have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hfl_gt
            refine hpow.trans_eq' ?_
            rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
              mul_comm, div_mul_cancel₀ _ hlog2_pos.ne', Real.rpow_def_of_pos hy_posR, mul_comm]
          linarith
    refine ⟨hfin, ?_⟩
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have hbd : ∀ a : ℕ, 1 ≤ a → 0 ≤
        (((Finset.range a).filter
          (fun y => 1 ≤ y ∧ ∃ n : ℕ, ((korecEx2Step d)^[n] y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
          (a : ℝ) ∧
        (((Finset.range a).filter
          (fun y => 1 ≤ y ∧ ∃ n : ℕ, ((korecEx2Step d)^[n] y : ℝ) < (y : ℝ) ^ c)).card : ℝ) /
          (a : ℝ) ≤ ((B + 1 : ℕ) : ℝ) / (a : ℝ) := by
      intro a ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      refine ⟨by positivity, div_le_div_of_nonneg_right ?_ ha_pos.le⟩
      have hsub : (Finset.range a).filter
          (fun y => 1 ≤ y ∧ ∃ n : ℕ, ((korecEx2Step d)^[n] y : ℝ) < (y : ℝ) ^ c) ⊆
          Finset.range (B + 1) := fun y hy =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hB (Finset.mem_filter.mp hy).2))
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range (B + 1))
    have hzero : Tendsto (fun a : ℕ => ((B + 1 : ℕ) : ℝ) * ((a : ℝ))⁻¹) atTop (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_const_nhds (x := ((B + 1 : ℕ) : ℝ))).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hzero.congr fun a => by rw [← div_eq_mul_inv])
      (eventually_atTop.mpr ⟨1, fun a ha => (hbd a ha).1⟩)
      (eventually_atTop.mpr ⟨1, fun a ha => (hbd a ha).2⟩)

/-! ## 6. Non-Vacuity Witness Above `2 ^ 27` -/

/-- Non-vacuity witness strictly above `2 ^ 27`: `y = 2 ^ 28` enters `korecMc (4 / 5)` at step `28`
(`T^28(2^28) = 1 < (2^28)^(4/5)`). -/
theorem korec_above_sieve_witness :
    2 ^ 27 < 2 ^ 28 ∧ (2 ^ 28 : ℕ) ∈ korecMc (4 / 5 : ℝ) := by
  refine ⟨by decide, ⟨28, ?_⟩⟩
  have h1 : iterShortcut 28 (2 ^ 28) = 1 := by
    have aux : ∀ k : ℕ, iterShortcut k (2 ^ k) = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hstep : shortcutStep (2 ^ (k + 1)) = 2 ^ k := by
          unfold shortcutStep
          have hev : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
          simp only [hev, ↓reduceIte]
          rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
        change iterShortcut k (shortcutStep (2 ^ (k + 1))) = 1
        rw [hstep, ih]
    exact aux 28
  rw [h1]
  have hpow : (1 : ℝ) < ((2 ^ 28 : ℕ) : ℝ) ^ (4 / 5 : ℝ) := by
    have hgt1 : (1 : ℝ) < ((2 ^ 28 : ℕ) : ℝ) := by norm_num
    exact Real.one_lt_rpow hgt1 (by norm_num)
  exact_mod_cast hpow

end CollatzAnalytic.Korec1994

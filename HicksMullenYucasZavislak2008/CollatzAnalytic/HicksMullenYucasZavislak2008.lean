/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.FunctionField
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Hicks, Mullen, Yucas, & Zavislak (2008): *"A Polynomial Analogue of the 3N + 1 Problem?"*

Machine-checked formalization of Kenneth Hicks, Gary L. Mullen, Joseph L. Yucas, and
Ryan Zavislak, *"A Polynomial Analogue of the 3N + 1 Problem?"*, *Amer. Math. Monthly* **115**(7)
(2008), 615–622 (`references.md` key `hmyz2008`; `BARRIER_LEDGER.md` entry `B-42`), bridging
directly to the Mathlib-free bitmask formalization `CollatzLean.polyCollatzStep`:

* **`hmyzC1` & `polyOfMask`:** Exact isomorphism between `polyCollatzStep` on canonical `Nat`
  encodings and the `𝔽₂[X]` map `C₁(f) = f / X` (when `X ∣ f`) else `(X + 1) f + 1`.
* **Theorem 5.2 (`hmyz_theorem_5_2` & `hmyz_main_theorem_f2`):** Over an arbitrary field `F`,
  every monic polynomial `f ∈ F[X]` of degree `n` converges to `1` in at most `n ^ 2 + 2 * n`
  steps under `C_F`. Specializing to `𝔽₂` yields `hmyzC1^[k] f = 1` with `k ≤ n ^ 2 + 2 * n`.
* **Lemma 3.4 & Proposition 4.3 (`hmyz_lemma_3_4`, `hmyz_proposition_4_3`):** For every `n ≥ 1`,
  `X ^ n + 1 ∈ 𝔽₂[X]` reaches `(X + 1) ^ n + 1` in `2 * n` steps and therefore takes **at least**
  `3 * n` steps to reach a constant (and exactly `3 * 2 ^ m` steps when `n = 2 ^ m`).
* **`hmyz_above_sieve_witness`:** Explicit non-vacuity witness `P = 2 ^ 28 + 1 > 2 ^ 27`
  (`X ^ 28 + 1`) bounded above by `840` steps and below by `84` steps.
-/

namespace CollatzAnalytic

open Polynomial CollatzLean

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-! ## 1. `𝔽₂[X]` Collatz Map `hmyzC1` and `FunctionField.lean` Bitmask Bridge -/

/-- The HMYZ (2008) polynomial Collatz map `C₁` on `(ZMod 2)[X]`. -/
noncomputable def hmyzC1 (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if f.coeff 0 = 0 then f.divX else (X + 1) * f + 1

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

/-- Canonical binary-bitmask isomorphism from `ℕ` to `(ZMod 2)[X]`. -/
noncomputable def polyOfMask (m : ℕ) : (ZMod 2)[X] :=
  if hm : m = 0 then 0
  else C (((m % 2 : ℕ) : ZMod 2)) + X * polyOfMask (m / 2)
termination_by m
decreasing_by omega

lemma polyOfMask_zero : polyOfMask 0 = 0 := by
  rw [polyOfMask]
  simp

lemma polyOfMask_pos {m : ℕ} (hm : m ≠ 0) :
    polyOfMask m = C (((m % 2 : ℕ) : ZMod 2)) + X * polyOfMask (m / 2) := by
  rw [polyOfMask]
  simp [hm]

lemma polyOfMask_two_mul (m : ℕ) : polyOfMask (2 * m) = X * polyOfMask m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [polyOfMask_zero]
  · rw [polyOfMask_pos (by omega)]
    simp [Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]

lemma polyOfMask_coeff_zero (m : ℕ) :
    (polyOfMask m).coeff 0 = (((m % 2 : ℕ) : ZMod 2)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [polyOfMask_zero]
  · rw [polyOfMask_pos hm]
    simp

lemma polyOfMask_divX (m : ℕ) :
    (polyOfMask m).divX = polyOfMask (m / 2) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [polyOfMask_zero]
  · rw [polyOfMask_pos hm]
    ext n
    simp [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

lemma polyOfMask_one : polyOfMask 1 = 1 := by
  rw [polyOfMask_pos (by omega)]
  simp [polyOfMask_zero]

lemma polyOfMask_f2Add (a b : ℕ) :
    polyOfMask (f2Add a b) = polyOfMask a + polyOfMask b := by
  refine Nat.strongRecOn (motive := fun s => ∀ x y, x + y = s → polyOfMask (f2Add x y) = polyOfMask x + polyOfMask y)
    (a + b) ?_ a b rfl
  intro s ih x y hxy
  rcases eq_or_ne x 0 with rfl | hx
  · simp [f2Add_zero_left, polyOfMask_zero]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [f2Add_zero_right, polyOfMask_zero]
  have hlt : x / 2 + y / 2 < s := by omega
  have hrec := ih (x / 2 + y / 2) hlt (x / 2) (y / 2) rfl
  ext n
  rcases n with _ | n
  · rw [polyOfMask_coeff_zero, f2Add_mod_two, coeff_add, polyOfMask_coeff_zero, polyOfMask_coeff_zero]
    simp [Nat.cast_add]
  · have hdiv : ((f2Add x y) / 2) = f2Add (x / 2) (y / 2) := f2Add_div_two x y
    have hc1 : ∀ m, (polyOfMask m).coeff (n + 1) = (polyOfMask (m / 2)).coeff n := fun m => by
      rw [← polyOfMask_divX, Polynomial.coeff_divX]
    rw [hc1, hdiv, hrec, coeff_add, coeff_add, hc1, hc1]

/-- **Bridge Lemma (`FunctionField.lean` ↔ HMYZ 2008):**
Canonical bitmask encoding intertwines `CollatzLean.polyCollatzStep` with `hmyzC1`. -/
theorem polyOfMask_polyCollatzStep (P : ℕ) :
    polyOfMask (polyCollatzStep P) = hmyzC1 (polyOfMask P) := by
  unfold polyCollatzStep hmyzC1
  rcases Nat.mod_two_eq_zero_or_one P with hpar | hpar
  · have hc0 : (polyOfMask P).coeff 0 = 0 := by rw [polyOfMask_coeff_zero, hpar]; rfl
    simp [hpar, hc0, polyOfMask_divX]
  · have hc0 : (polyOfMask P).coeff 0 ≠ 0 := by
      rw [polyOfMask_coeff_zero, hpar]; decide
    have hne : P % 2 ≠ 0 := by omega
    simp only [hne, ite_false, hc0]
    rw [polyOfMask_f2Add, polyOfMask_f2Add, polyOfMask_two_mul, polyOfMask_one]
    ring

/-! ## 2. General Field Map `C_F` and Theorem 5.2 (`≤ n^2 + 2n` Steps) -/

open Classical in
/-- General HMYZ (2008) Collatz map `C_F` over an arbitrary field `F`:
if `X ∣ f` (`f.coeff 0 = 0`), divides by `X`; otherwise uses the lowest nonzero degree `1 ≤ j ≤ deg f`
and returns `(X - a₀ / a_j) f + a₀^2 / a_j`; fixed on constants. -/
noncomputable def hmyzCF {F : Type*} [Field F] (f : F[X]) : F[X] :=
  if f.coeff 0 = 0 then f.divX
  else if h : ∃ j : ℕ, 1 ≤ j ∧ f.coeff j ≠ 0 then
    let j := Nat.find h
    (X - C (f.coeff 0 / f.coeff j)) * f + C (f.coeff 0 ^ 2 / f.coeff j)
  else f

open Classical in
private noncomputable def minPosIdx {F : Type*} [Field F] (f : F[X]) : ℕ :=
  if h : ∃ j : ℕ, 1 ≤ j ∧ f.coeff j ≠ 0 then Nat.find h else 0

open Classical in
lemma hmyzCF_one {F : Type*} [Field F] : hmyzCF (1 : F[X]) = 1 := by
  unfold hmyzCF
  have h10 : (1 : F[X]).coeff 0 ≠ 0 := by simp
  have hno : ¬ ∃ j : ℕ, 1 ≤ j ∧ (1 : F[X]).coeff j ≠ 0 := by
    rintro ⟨j, hj1, hne⟩
    have hj0 : j ≠ 0 := by omega
    simp [Polynomial.coeff_one, hj0] at hne
  rw [ite_eq_right h10, dite_eq_right hno]

open Classical in
/-- Over `ZMod 2`, `hmyzCF` agrees with `hmyzC1` on every polynomial of positive degree. -/
theorem hmyzCF_eq_hmyzC1 (f : (ZMod 2)[X]) (hf : 1 ≤ f.natDegree) :
    hmyzCF f = hmyzC1 f := by
  unfold hmyzCF hmyzC1
  by_cases hc0 : f.coeff 0 = 0
  · simp [hc0]
  · have hex : ∃ j : ℕ, 1 ≤ j ∧ f.coeff j ≠ 0 :=
      ⟨f.natDegree, hf, Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (n := 0) hf)⟩
    have hc0_1 : f.coeff 0 = 1 :=
      (zmod2_eq_zero_or_one (f.coeff 0)).resolve_left hc0
    have hcj_any : ∀ d : DecidablePred (fun j : ℕ => 1 ≤ j ∧ f.coeff j ≠ 0),
        f.coeff (@Nat.find (fun j : ℕ => 1 ≤ j ∧ f.coeff j ≠ 0) d hex) = 1 := fun d =>
      (zmod2_eq_zero_or_one _).resolve_left (@Nat.find_spec (fun j : ℕ => 1 ≤ j ∧ f.coeff j ≠ 0) d hex).2
    rw [ite_eq_right hc0, dite_eq_left hex, ite_eq_right hc0]
    dsimp only
    simp_rw [hc0_1, hcj_any]
    simp only [one_pow, div_one, C_1]
    have hsub : (X - (1 : (ZMod 2)[X])) = X + 1 := by
      ext n
      simp [zmod2_sub_eq_add]
    rw [hsub]

private lemma monic_divX_of_coeff_zero {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (hc0 : f.coeff 0 = 0) :
    f.divX.Monic ∧ f.divX.natDegree = f.natDegree - 1 := by
  have hmul : X * f.divX = f := by
    have h := Polynomial.X_mul_divX_add f
    rwa [hc0, C_0, add_zero] at h
  have hmon : f.divX.Monic := by
    have hm : (X * f.divX).Monic := by rwa [hmul]
    exact Polynomial.Monic.of_mul_monic_left Polynomial.monic_X hm
  exact ⟨hmon, Polynomial.natDegree_divX_eq_natDegree_tsub_one⟩

open Classical in
private lemma hmyzCF_coeff0_zero_step {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (hc0 : f.coeff 0 = 0) :
    (hmyzCF f).Monic ∧ (hmyzCF f).natDegree = f.natDegree - 1 := by
  unfold hmyzCF
  simp only [hc0, ↓reduceIte]
  exact monic_divX_of_coeff_zero hf hc0

private lemma exists_pos_coeff_of_monic_deg_pos {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (hdeg : 1 ≤ f.natDegree) :
    ∃ j : ℕ, 1 ≤ j ∧ f.coeff j ≠ 0 :=
  ⟨f.natDegree, hdeg, by rw [Polynomial.coeff_natDegree, hf.leadingCoeff]; exact one_ne_zero⟩

open Classical in
private lemma minPosIdx_spec {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (hdeg : 1 ≤ f.natDegree) :
    1 ≤ minPosIdx f ∧ minPosIdx f ≤ f.natDegree ∧
      f.coeff (minPosIdx f) ≠ 0 ∧
      ∀ i : ℕ, 1 ≤ i → i < minPosIdx f → f.coeff i = 0 := by
  have hex := exists_pos_coeff_of_monic_deg_pos hf hdeg
  unfold minPosIdx
  rw [dite_eq_left hex]
  have hsp := Nat.find_spec hex
  refine ⟨hsp.1, Nat.find_min' hex ⟨hdeg, by simp [hf.coeff_natDegree]⟩, hsp.2, fun i hi1 hilt => ?_⟩
  by_contra hne
  exact Nat.find_min hex hilt ⟨hi1, hne⟩

open Classical in
private lemma step_poly_props {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (hdeg : 1 ≤ f.natDegree) (hc0 : f.coeff 0 ≠ 0) :
    let g := hmyzCF f
    let j := minPosIdx f
    g.Monic ∧ g.natDegree = f.natDegree + 1 ∧ g.coeff 0 = 0 ∧
      (∀ k : ℕ, g.coeff (k + 1) = f.coeff k - (f.coeff 0 / f.coeff j) * f.coeff (k + 1)) := by
  have hex := exists_pos_coeff_of_monic_deg_pos hf hdeg
  have hmin_eq : minPosIdx f = Nat.find hex := by
    unfold minPosIdx
    rw [dite_eq_left hex]
  have hg_eq : hmyzCF f =
      (X - C (f.coeff 0 / f.coeff (minPosIdx f))) * f +
        C (f.coeff 0 ^ 2 / f.coeff (minPosIdx f)) := by
    unfold hmyzCF
    rw [ite_eq_right hc0, dite_eq_left hex, ← hmin_eq]
  set j := minPosIdx f
  set c := f.coeff 0 / f.coeff j
  set d := f.coeff 0 ^ 2 / f.coeff j
  have hfj : f.coeff j ≠ 0 := (minPosIdx_spec hf hdeg).2.2.1
  have hmul_mon : ((X - C c) * f).Monic := (Polynomial.monic_X_sub_C c).mul hf
  have hmul_deg : ((X - C c) * f).natDegree = f.natDegree + 1 := by
    rw [(Polynomial.monic_X_sub_C c).natDegree_mul' hf.ne_zero, Polynomial.natDegree_X_sub_C, add_comm]
  have hcd_lt : (C d).natDegree < ((X - C c) * f).natDegree := by
    rw [hmul_deg, Polynomial.natDegree_C]; omega
  have hg_mon : ((X - C c) * f + C d).Monic :=
    hmul_mon.add_of_left (Polynomial.degree_lt_degree hcd_lt)
  have hg_deg : ((X - C c) * f + C d).natDegree = f.natDegree + 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hcd_lt, hmul_deg]
  have hcoeff0 : ((X - C c) * f + C d).coeff 0 = 0 := by
    rw [coeff_add, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, coeff_C_zero, zero_sub]
    dsimp [c, d]
    field_simp [hfj]
    ring
  have hcoeff_succ : ∀ k : ℕ, ((X - C c) * f + C d).coeff (k + 1) =
      f.coeff k - c * f.coeff (k + 1) := by
    intro k
    rw [coeff_add, sub_mul, coeff_sub, Polynomial.coeff_X_mul, coeff_C_mul,
      Polynomial.coeff_C_succ, add_zero]
  dsimp only
  rw [hg_eq]
  exact ⟨hg_mon, hg_deg, hcoeff0, hcoeff_succ⟩

open Classical in
private lemma deg_drop_aux (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    ∀ m (f : F[X]), f.Monic → f.natDegree = n → f.coeff 0 ≠ 0 → minPosIdx f ≤ m →
      ∃ k ≤ 2 * m + 1, (hmyzCF^[k] f).Monic ∧ (hmyzCF^[k] f).natDegree = n - 1 := by
  intro m
  induction m with
  | zero =>
    intro f hf hdeg _ hjm
    have h1 := (minPosIdx_spec hf (hdeg ▸ hn)).1
    omega
  | succ m ih =>
    intro f hf hdeg hc0 hjm
    have hdeg_pos : 1 ≤ f.natDegree := hdeg ▸ hn
    obtain ⟨hj1, _, hfj_ne, hj_min⟩ := minPosIdx_spec hf hdeg_pos
    rcases Nat.lt_or_eq_of_le hjm with hj_le | hj_eq
    · obtain ⟨k, hk_le, hk_mon, hk_deg⟩ := ih f hf hdeg hc0 (by omega)
      exact ⟨k, by omega, hk_mon, hk_deg⟩
    · obtain ⟨hg_mon, hg_deg, hg0, hcoeff⟩ := step_poly_props hf hdeg_pos hc0
      set g := hmyzCF f
      have hg_step : hmyzCF g = g.divX := by
        unfold hmyzCF; simp [hg0]
      obtain ⟨hh_mon, hh_deg⟩ := monic_divX_of_coeff_zero hg_mon hg0
      set h := g.divX
      have hh_deg_n : h.natDegree = n := by rw [hh_deg, hg_deg, hdeg]; simp
      by_cases hm0 : m = 0
      · have hj1_eq : minPosIdx f = 1 := by omega
        have hh0 : h.coeff 0 = 0 := by
          dsimp [h]
          rw [Polynomial.coeff_divX, hcoeff 0, ← hj1_eq, zero_add, div_mul_cancel₀ _ hfj_ne, sub_self]
        obtain ⟨hf3_mon, hf3_deg⟩ := hmyzCF_coeff0_zero_step hh_mon hh0
        have hf3_eq : hmyzCF^[3] f = hmyzCF h := by
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
          change hmyzCF (hmyzCF g) = hmyzCF h
          rw [hg_step]
        refine ⟨3, by omega, ?_, ?_⟩
        · rw [hf3_eq]; exact hf3_mon
        · rw [hf3_eq, hf3_deg, hh_deg_n]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hj_eq2 : minPosIdx f = m + 1 := hj_eq
        have hh_deg_pos : 1 ≤ h.natDegree := hh_deg_n ▸ hn
        have hh0_ne : h.coeff 0 ≠ 0 := by
          dsimp [h]
          rw [Polynomial.coeff_divX, hcoeff 0]
          have hf1_eq0 : f.coeff 1 = 0 := hj_min 1 le_rfl (by omega)
          rw [hf1_eq0, mul_zero, sub_zero]
          exact hc0
        have hh_m_ne : h.coeff m ≠ 0 := by
          dsimp [h]
          rw [Polynomial.coeff_divX, hcoeff m]
          have hfm_eq0 : f.coeff m = 0 := hj_min m hm1 (by omega)
          rw [hfm_eq0, zero_sub]
          have hf0_ne : (f.coeff 0 / f.coeff (minPosIdx f)) * f.coeff (m + 1) ≠ 0 := by
            rw [← hj_eq2]
            field_simp [hfj_ne]
            exact hc0
          exact neg_ne_zero.mpr hf0_ne
        have hidx_le : minPosIdx h ≤ m := by
          have hex_h := exists_pos_coeff_of_monic_deg_pos hh_mon hh_deg_pos
          unfold minPosIdx
          rw [dite_eq_left hex_h]
          exact Nat.find_min' hex_h ⟨hm1, hh_m_ne⟩
        obtain ⟨k', hk'_le, hk'_mon, hk'_deg⟩ := ih h hh_mon hh_deg_n hh0_ne hidx_le
        have h2step : hmyzCF^[2] f = h := by
          change hmyzCF (hmyzCF f) = h
          change hmyzCF g = h
          exact hg_step
        refine ⟨k' + 2, by omega, ?_, ?_⟩
        · rw [Function.iterate_add_apply, h2step]; exact hk'_mon
        · rw [Function.iterate_add_apply, h2step]; exact hk'_deg

open Classical in
private lemma exists_deg_drop_of_monic {F : Type*} [Field F]
    {f : F[X]} (hf : f.Monic) (hdeg : 1 ≤ f.natDegree) :
    ∃ k ≤ 2 * f.natDegree + 1, (hmyzCF^[k] f).Monic ∧ (hmyzCF^[k] f).natDegree = f.natDegree - 1 := by
  by_cases hc0 : f.coeff 0 = 0
  · obtain ⟨hmon, hnat⟩ := hmyzCF_coeff0_zero_step hf hc0
    exact ⟨1, by omega, hmon, hnat⟩
  · have hspec := (minPosIdx_spec hf hdeg).2.1
    exact deg_drop_aux F f.natDegree hdeg f.natDegree f hf rfl hc0 hspec

open Classical in
/-- **HMYZ (2008) Theorem 5.2 (p. 621):**
For every field `F` and every monic polynomial `f ∈ F[X]` of degree `n = f.natDegree`,
iterating `C_F` reaches `1` in at most `n ^ 2 + 2 * n` steps (and stays at `1` afterward). -/
theorem hmyz_theorem_5_2 {F : Type*} [Field F] (f : F[X]) (hf : f.Monic) :
    ∃ k ≤ f.natDegree ^ 2 + 2 * f.natDegree,
      hmyzCF^[k] f = 1 ∧ hmyzCF^[f.natDegree ^ 2 + 2 * f.natDegree] f = 1 := by
  have aux : ∀ n : ℕ, ∀ g : F[X], g.Monic → g.natDegree = n →
      ∃ k ≤ n ^ 2 + 2 * n, hmyzCF^[k] g = 1 := by
    intro n
    induction n with
    | zero =>
      intro g hg hdeg
      refine ⟨0, by omega, ?_⟩
      exact Polynomial.eq_one_of_monic_natDegree_zero hg hdeg
    | succ n ih =>
      intro g hg hdeg
      obtain ⟨k₁, hk1_le, hk1_mon, hk1_deg⟩ := exists_deg_drop_of_monic hg (hdeg ▸ Nat.succ_pos n)
      rw [hdeg, Nat.add_sub_cancel] at hk1_deg
      obtain ⟨k₂, hk2_le, hk2_eq⟩ := ih (hmyzCF^[k₁] g) hk1_mon hk1_deg
      refine ⟨k₂ + k₁, ?_, ?_⟩
      · nlinarith only [hk1_le, hk2_le, hdeg]
      · rw [Function.iterate_add_apply, hk2_eq]
  obtain ⟨k, hk_le, hk_eq⟩ := aux f.natDegree f hf rfl
  refine ⟨k, hk_le, hk_eq, ?_⟩
  have hdiff : f.natDegree ^ 2 + 2 * f.natDegree = (f.natDegree ^ 2 + 2 * f.natDegree - k) + k := by
    omega
  rw [hdiff, Function.iterate_add_apply, hk_eq]
  exact Function.iterate_fixed hmyzCF_one _

open Classical in
/-- **HMYZ (2008) Main Theorem on `𝔽₂[X]` (Theorem 5.2 specialized to `F = ZMod 2`):**
Every nonzero polynomial `f ∈ (ZMod 2)[X]` reaches `1` under `hmyzC1` in at most
`f.natDegree ^ 2 + 2 * f.natDegree` steps. -/
theorem hmyz_main_theorem_f2 (f : (ZMod 2)[X]) (hf_ne : f ≠ 0) :
    ∃ k ≤ f.natDegree ^ 2 + 2 * f.natDegree, hmyzC1^[k] f = 1 := by
  have hmon : f.Monic := by
    rw [Polynomial.Monic]
    rcases zmod2_eq_zero_or_one f.leadingCoeff with h | h
    · exact absurd h (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
    · exact h
  have hstep_agree : ∀ (g : (ZMod 2)[X]) (t : ℕ), hmyzCF^[t] g = 1 →
      ∃ s ≤ t, hmyzC1^[s] g = 1 := by
    intro g t
    induction t generalizing g with
    | zero => intro hg; exact ⟨0, le_rfl, hg⟩
    | succ t ih =>
      intro ht
      by_cases hg1 : g = 1
      · exact ⟨0, Nat.zero_le _, hg1⟩
      · have hg_ne : g ≠ 0 := by
          intro h0
          rw [h0] at ht
          have hz : hmyzCF (0 : (ZMod 2)[X]) = 0 := by
            unfold hmyzCF; simp
          rw [Function.iterate_fixed hz] at ht
          exact zero_ne_one ht
        have hg_deg : 1 ≤ g.natDegree := by
          by_contra hlt
          have h0 : g.natDegree = 0 := by omega
          have hg_c := Polynomial.eq_C_of_natDegree_eq_zero h0
          have hc0 : g.coeff 0 = 1 := by
            rcases zmod2_eq_zero_or_one (g.coeff 0) with h | h
            · exfalso; apply hg_ne; rw [hg_c, h, map_zero]
            · exact h
          rw [hg_c, hc0, map_one] at hg1
          exact hg1 rfl
        have heq_step : hmyzC1 g = hmyzCF g := (hmyzCF_eq_hmyzC1 g hg_deg).symm
        obtain ⟨s, hs_le, hs_eq⟩ := ih (hmyzCF g) ht
        refine ⟨s + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply, heq_step]
        exact hs_eq
  obtain ⟨k, hk_le, hk_eq, _⟩ := hmyz_theorem_5_2 f hmon
  obtain ⟨s, hs_le, hs_eq⟩ := hstep_agree f k hk_eq
  exact ⟨s, hs_le.trans hk_le, hs_eq⟩

/-! ## 3. Lemma 3.4 & Proposition 4.3: Sharp `3n` Lower Bound on `X^n + 1` -/

/-- Auxiliary polynomial family `g(n, j) = X ^ (n - j) * (X + 1) ^ j + 1` in `(ZMod 2)[X]`. -/
noncomputable def hmyzChainPoly (n j : ℕ) : (ZMod 2)[X] :=
  X ^ (n - j) * (X + 1) ^ j + 1

private lemma monic_hmyzChainPoly {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    (hmyzChainPoly n j).Monic ∧ (hmyzChainPoly n j).natDegree = n := by
  have hx1 : (X + 1 : (ZMod 2)[X]) = X + C 1 := by simp
  have hmon_x1 : (X + 1 : (ZMod 2)[X]).Monic := by
    rw [hx1]; exact Polynomial.monic_X_add_C 1
  have h1 : (X ^ (n - j) * (X + 1) ^ j : (ZMod 2)[X]).Monic :=
    (Polynomial.monic_X_pow (n - j)).mul (hmon_x1.pow j)
  have hdeg : (X ^ (n - j) * (X + 1) ^ j : (ZMod 2)[X]).natDegree = n := by
    rw [(Polynomial.monic_X_pow (n - j)).natDegree_mul' (hmon_x1.pow j).ne_zero,
      Polynomial.natDegree_X_pow, (hmon_x1).natDegree_pow, hx1,
      Polynomial.natDegree_X_add_C, mul_one]
    omega
  have h1_lt : (1 : (ZMod 2)[X]).natDegree < (X ^ (n - j) * (X + 1) ^ j : (ZMod 2)[X]).natDegree := by
    rw [Polynomial.natDegree_one, hdeg]; exact hn
  exact ⟨h1.add_of_left (Polynomial.degree_lt_degree h1_lt),
    by rw [hmyzChainPoly, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1_lt, hdeg]⟩

/-- **HMYZ (2008) Lemma 3.4 (p. 618):**
For all `j < n`, two `C₁` steps advance `X^(n-j)(X+1)^j + 1` to `X^(n-j-1)(X+1)^(j+1) + 1`,
passing through `X * g(n, j + 1)` of degree `n + 1`. Consequently `C₁^[2 * n](X^n + 1) = (X + 1)^n + 1`
and every intermediate step up to `2 * n` has degree `≥ 1`. -/
theorem hmyz_lemma_3_4 {n : ℕ} (hn : 1 ≤ n) :
    (∀ j < n,
      hmyzC1 (hmyzChainPoly n j) = X * hmyzChainPoly n (j + 1) ∧
      hmyzC1^[2] (hmyzChainPoly n j) = hmyzChainPoly n (j + 1)) ∧
    (∀ j ≤ n, hmyzC1^[2 * j] (X ^ n + 1) = hmyzChainPoly n j) ∧
    hmyzC1^[2 * n] (X ^ n + 1) = (X + 1) ^ n + 1 ∧
    (∀ t ≤ 2 * n, 1 ≤ (hmyzC1^[t] (X ^ n + 1)).natDegree) := by
  have hstep : ∀ j < n,
      hmyzC1 (hmyzChainPoly n j) = X * hmyzChainPoly n (j + 1) ∧
      hmyzC1^[2] (hmyzChainPoly n j) = hmyzChainPoly n (j + 1) := by
    intro j hj
    have hc0 : (hmyzChainPoly n j).coeff 0 = 1 := by
      have hexp : n - j = (n - (j + 1)) + 1 := by omega
      unfold hmyzChainPoly
      rw [hexp, pow_succ', mul_assoc, coeff_add, Polynomial.coeff_X_mul_zero, zero_add]
      simp
    have hc0_ne : (hmyzChainPoly n j).coeff 0 ≠ 0 := by rw [hc0]; exact one_ne_zero
    have hfirst : hmyzC1 (hmyzChainPoly n j) = X * hmyzChainPoly n (j + 1) := by
      unfold hmyzC1
      rw [ite_eq_right hc0_ne]
      unfold hmyzChainPoly
      have hexp : n - j = (n - (j + 1)) + 1 := by omega
      rw [hexp, pow_succ']
      calc
        (X + 1) * (X * X ^ (n - (j + 1)) * (X + 1) ^ j + 1) + 1
            = X * (X ^ (n - (j + 1)) * ((X + 1) ^ j * (X + 1)) + 1) + ((1 : (ZMod 2)[X]) + 1) := by ring
        _ = X * (X ^ (n - (j + 1)) * (X + 1) ^ (j + 1) + 1) := by
            rw [← pow_succ, show (1 : (ZMod 2)[X]) + 1 = 0 by
              ext k; simp [zmod2_add_self], add_zero]
    have hsecond : hmyzC1 (X * hmyzChainPoly n (j + 1)) = hmyzChainPoly n (j + 1) := by
      unfold hmyzC1
      have hc0' : (X * hmyzChainPoly n (j + 1)).coeff 0 = 0 := Polynomial.coeff_X_mul_zero _
      simp only [hc0', ↓reduceIte]
      ext k
      simp [Polynomial.coeff_divX, Polynomial.coeff_X_mul]
    refine ⟨hfirst, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hfirst, hsecond]
  have heven : ∀ j ≤ n, hmyzC1^[2 * j] (X ^ n + 1) = hmyzChainPoly n j := by
    intro j hj
    induction j with
    | zero => simp [hmyzChainPoly]
    | succ j ih =>
      have hj' : j < n := by omega
      have h2 : 2 * (j + 1) = 2 + 2 * j := by omega
      rw [h2, Function.iterate_add_apply, ih hj'.le, (hstep j hj').2]
  have h2n : hmyzC1^[2 * n] (X ^ n + 1) = (X + 1) ^ n + 1 := by
    rw [heven n le_rfl]
    simp [hmyzChainPoly]
  refine ⟨hstep, heven, h2n, fun t ht => ?_⟩
  rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
  · have hj_le : j ≤ n := by omega
    rw [heven j hj_le, (monic_hmyzChainPoly hn hj_le).2]
    exact hn
  · have hj_lt : j < n := by omega
    rw [show 2 * j + 1 = 1 + 2 * j by omega, Function.iterate_add_apply, heven j hj_lt.le,
      Function.iterate_one, (hstep j hj_lt).1]
    have hmon := (monic_hmyzChainPoly hn (by omega : j + 1 ≤ n))
    rw [Polynomial.natDegree_X_mul hmon.1.ne_zero, hmon.2]
    omega

private lemma hmyzC1_natDegree_speed (f : (ZMod 2)[X]) :
    f.natDegree ≤ (hmyzC1 f).natDegree + 1 := by
  unfold hmyzC1
  by_cases hc0 : f.coeff 0 = 0
  · simp only [hc0, ↓reduceIte, Polynomial.natDegree_divX_eq_natDegree_tsub_one]
    omega
  · simp only [hc0, ↓reduceIte]
    have hf_ne : f ≠ 0 := fun h => by subst h; simp at hc0
    have hx1 : (X + 1 : (ZMod 2)[X]) = X + C 1 := by simp
    have hmon1 : (X + 1 : (ZMod 2)[X]).Monic := by
      rw [hx1]; exact Polynomial.monic_X_add_C 1
    have hmul_deg : ((X + 1) * f).natDegree = 1 + f.natDegree := by
      rw [hmon1.natDegree_mul' hf_ne, hx1, Polynomial.natDegree_X_add_C]
    have h1_lt : (1 : (ZMod 2)[X]).natDegree < ((X + 1) * f).natDegree := by
      rw [Polynomial.natDegree_one, hmul_deg]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1_lt, hmul_deg]
    omega

private lemma hmyzC1_iter_natDegree_speed (s : ℕ) (f : (ZMod 2)[X]) :
    f.natDegree ≤ (hmyzC1^[s] f).natDegree + s := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply]
    have h1 := hmyzC1_natDegree_speed f
    have h2 := ih (hmyzC1 f)
    omega

/-- **HMYZ (2008) Proposition 4.3 (pp. 619–620):**
For every `n ≥ 1`, `X ^ n + 1 ∈ 𝔽₂[X]` has degree `n` and requires at least `3 * n` iterations
of `hmyzC1` to reach a constant polynomial (and never equals `1` before step `3 * n`);
furthermore, when `n = 2 ^ m`, it reaches `1` in **exactly** `3 * 2 ^ m` steps. -/
theorem hmyz_proposition_4_3 {n : ℕ} (hn : 1 ≤ n) :
    (∀ t < 3 * n, 1 ≤ (hmyzC1^[t] (X ^ n + 1)).natDegree ∧ hmyzC1^[t] (X ^ n + 1) ≠ 1) ∧
    (∀ m : ℕ, n = 2 ^ m → hmyzC1^[3 * n] (X ^ n + 1) = 1) := by
  have hl34 := hmyz_lemma_3_4 hn
  refine ⟨fun t ht => ?_, fun m hm => ?_⟩
  · have hdeg : 1 ≤ (hmyzC1^[t] (X ^ n + 1)).natDegree := by
      by_cases ht2n : t ≤ 2 * n
      · exact hl34.2.2.2 t ht2n
      · have hs : t = (t - 2 * n) + 2 * n := by omega
        rw [hs, Function.iterate_add_apply, hl34.2.2.1]
        have hspeed := hmyzC1_iter_natDegree_speed (t - 2 * n) ((X + 1 : (ZMod 2)[X]) ^ n + 1)
        have hdeg2n : ((X + 1 : (ZMod 2)[X]) ^ n + 1).natDegree = n := by
          have h := (monic_hmyzChainPoly hn le_rfl).2
          rwa [hmyzChainPoly, Nat.sub_self, pow_zero, one_mul] at h
        rw [hdeg2n] at hspeed
        omega
    refine ⟨hdeg, fun h1 => ?_⟩
    rw [h1, Polynomial.natDegree_one] at hdeg
    omega
  · subst hm
    have : CharP (ZMod 2) 2 := inferInstance
    have hbin : ((X + 1 : (ZMod 2)[X]) ^ (2 ^ m) + 1) = X ^ (2 ^ m) := by
      rw [add_pow_char_pow, one_pow, add_assoc, show (1 : (ZMod 2)[X]) + 1 = 0 by
        ext k; simp [zmod2_add_self], add_zero]
    have hdivx_pow : ∀ r : ℕ, hmyzC1^[r] (X ^ r : (ZMod 2)[X]) = 1 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Function.iterate_succ_apply]
        have hstep : hmyzC1 (X ^ (r + 1) : (ZMod 2)[X]) = X ^ r := by
          unfold hmyzC1
          have hc0 : (X ^ (r + 1) : (ZMod 2)[X]).coeff 0 = 0 := by simp
          simp only [hc0, ↓reduceIte]
          ext k
          simp [Polynomial.coeff_divX, pow_succ', Polynomial.coeff_X_mul]
        rw [hstep]
        exact ih
    rw [show 3 * 2 ^ m = 2 ^ m + 2 * 2 ^ m by omega, Function.iterate_add_apply, hl34.2.2.1, hbin]
    exact hdivx_pow (2 ^ m)

/-- Non-vacuity witness strictly above `2 ^ 27`: `P = 2 ^ 28 + 1` (`polyOfMask P = X ^ 28 + 1`)
reaches `1` in `≤ 840` steps and requires at least `84` steps under `hmyzC1`. -/
theorem hmyz_above_sieve_witness :
    2 ^ 27 < 2 ^ 28 + 1 ∧
    (∃ k ≤ 28 ^ 2 + 2 * 28, hmyzC1^[k] (X ^ 28 + 1 : (ZMod 2)[X]) = 1) ∧
    (∀ t < 3 * 28, hmyzC1^[t] (X ^ 28 + 1 : (ZMod 2)[X]) ≠ 1) := by
  have hmc := monic_hmyzChainPoly (by omega : 1 ≤ 28) (by omega : 0 ≤ 28)
  have hchain0 : hmyzChainPoly 28 0 = (X ^ 28 + 1 : (ZMod 2)[X]) := by
    unfold hmyzChainPoly
    simp
  have hne : (X ^ 28 + 1 : (ZMod 2)[X]) ≠ 0 := by
    rw [← hchain0]; exact hmc.1.ne_zero
  have hdeg : (X ^ 28 + 1 : (ZMod 2)[X]).natDegree = 28 := by
    rw [← hchain0]; exact hmc.2
  have h1 := hmyz_main_theorem_f2 (X ^ 28 + 1 : (ZMod 2)[X]) hne
  rw [hdeg] at h1
  exact ⟨by norm_num, h1, fun t ht => ((hmyz_proposition_4_3 (by omega : 1 ≤ 28)).1 t ht).2⟩

end CollatzAnalytic

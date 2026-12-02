/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.Steiner
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Monks (2006): Sufficiency of Arithmetic Progressions for the `3x + 1` Conjecture

Complete, axiom-clean (`zero sorry`, `zero native_decide`) Lean 4 formalisation of Kenneth M. Monks,
*"The sufficiency of arithmetic progressions for the 3x+1 conjecture"*, *Proceedings of the American
Mathematical Society* **134**(10) (2006), 2861–2872 (`references.md` key `monks2006`).

## Contents
1. **Collatz & Shortcut Maps (`shortcutT`, `collatzStep`, `BacktrackReach`, `MergesWith`):**
   Connects Monks's compressed shortcut map `T = shortcutStep` (`x / 2` if even, `(3x + 1) / 2` if
   odd) with `CollatzLean.collatzStep`, formalising both reverse reachability (`BacktrackReach`)
   and orbit merging (`MergesWith`), plus a counterexample (`monks_ap_no_ancestor_when_three_dvd_B`)
   explaining why `A + B·ℕ` satisfies universal merging (`MergesWith`) and universal ancestor
   reachability on `3 ∤ n`, whereas `3 ∣ B` and `3 ∤ A` blocks pure ancestors of `n = 3`.
2. **Feasible Vectors & Wirsching Back-Tracing (`monks_lemma_2_1` – `monks_lemma_2_7`):**
   Formalises `FeasibleVec` (`𝓕`), `backTrace` (`v_s`), `IsAdmissible` (`ℰ(x)`), Lemma 2.1
   (`T^‖s‖(v_s(x)) = x`), Lemma 2.2 (`v_s(x) = c(s) x - r(s)`), Lemma 2.3 (`v_{s·t} = v_s ∘ v_t`),
   Lemma 2.4 (terminal part admissibility), Lemma 2.5 (`x % 3 ≠ 0 ↔ ∃ s ∈ ℰ(x), 1 ≤ l(s)`),
   Lemma 2.6 (Misiurewicz–Rodrigues affine group `G` on `ℝ`), and Lemma 2.7 (Bernstein 2-adic sum).
3. **Congruence Lifting & Main Theorems (`monks_lemma_3_1` – `monks_lemma_3_8`, `monks_theorem_1_1`):**
   Formalises `G_b` on `ZMod b` (Lemma 3.1), `3`-indivisibility along forward iterates (Lemma 3.2),
   `mod 3^l(s)` admissibility characterisation (Lemma 3.3), primitive-root `2^k` extension
   (Lemma 3.4, proved from scratch via LTE mod `3^m`), exponent-sequence realisation in `ZMod b`
   (Lemma 3.5), `2^n b` divisibility lift (Lemma 3.6), `mod 3^(l(s)+m)` target congruence (Lemma 3.7,
   noting that `3 ∤ p₀` requires `1 ≤ l(s)`), full CRT congruence + merging (Lemma 3.8),
   Main Theorem 1.1 (`monks_theorem_1_1`, `monks_ap_sufficiency_iff`), Corollaries 1.2–1.3
   (`monks_corollary_1_2`, `monks_corollary_1_3`), the minimal progression `9 + 14·ℕ`, and an
   explicit ancestor witness for `2^28 + 1 > 2^27`.
-/

namespace CollatzAnalytic.MonksAPSufficiency

open CollatzLean
open scoped BigOperators

/-! ## 1. Collatz Map, Shortcut Map, Backtracking, and Merging -/

/-- Monks's compressed Collatz map `T(n) = n / 2` (even) or `(3n + 1) / 2` (odd). -/
abbrev shortcutT : ℕ → ℕ := shortcutStep

theorem shortcutT_even {n : ℕ} (h : n % 2 = 0) : shortcutT n = n / 2 := by
  simp [shortcutT, shortcutStep, h]

theorem shortcutT_odd {n : ℕ} (h : n % 2 = 1) : shortcutT n = (3 * n + 1) / 2 := by
  have hne : n % 2 ≠ 0 := by omega
  simp [shortcutT, shortcutStep, hne]

theorem shortcutT_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ shortcutT n := by
  unfold shortcutT shortcutStep
  split <;> omega

theorem shortcutT_iter_eq (t x : ℕ) : shortcutT^[t] x = iterShortcut t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]
    rfl

theorem collatzStep_iter_eq (t x : ℕ) : collatzStep^[t] x = iterCollatz t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]
    rfl

theorem iterShortcut_pos (t : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ iterShortcut t n := by
  induction t generalizing n with
  | zero => exact hn
  | succ t ih => exact ih (shortcutT_pos hn)

theorem shortcutT_iter_pos (t : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ shortcutT^[t] n := by
  rw [shortcutT_iter_eq]
  exact iterShortcut_pos t hn

/-- One step of `shortcutT` corresponds to `1` step of `collatzStep` when even and `2` steps when
odd. -/
theorem shortcutT_embeds_collatz (n : ℕ) :
    (n % 2 = 0 → collatzStep n = shortcutT n) ∧
    (n % 2 = 1 → collatzStep^[2] n = shortcutT n) := by
  constructor
  · intro hev
    simp [collatzStep, shortcutT, shortcutStep, hev]
  · intro hodd
    have h1 : collatzStep n = 3 * n + 1 := by
      unfold collatzStep; split <;> omega
    have h2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by
      unfold collatzStep; split <;> omega
    rw [Function.iterate_succ_apply, Function.iterate_one, h1, h2]
    exact (shortcutT_odd hodd).symm

/-- Reverse reachability under `collatzStep`: `b` is an ancestor of `a`. -/
def BacktrackReach (a b : ℕ) : Prop :=
  ∃ t, collatzStep^[t] b = a

/-- Reverse reachability under `shortcutT`: `b` is an ancestor of `a`. -/
def ShortcutBacktrackReach (a b : ℕ) : Prop :=
  ∃ t, shortcutT^[t] b = a

/-- Monks's merging relation on `shortcutT`: the `T`-orbits of `x` and `y` intersect. -/
def MergesWith (x y : ℕ) : Prop :=
  ∃ k j, shortcutT^[k] x = shortcutT^[j] y

/-- Merging relation on `collatzStep`. -/
def CollatzMergesWith (x y : ℕ) : Prop :=
  ∃ k j, collatzStep^[k] x = collatzStep^[j] y

theorem shortcutBacktrackReach_implies_backtrackReach {a b : ℕ}
    (h : ShortcutBacktrackReach a b) : BacktrackReach a b := by
  obtain ⟨t, ht⟩ := h
  rw [shortcutT_iter_eq] at ht
  obtain ⟨k, hk⟩ := iterShortcut_embeds t b
  exact ⟨k, by rw [collatzStep_iter_eq, hk, ht]⟩

theorem shortcutBacktrackReach_implies_mergesWith {a b : ℕ}
    (h : ShortcutBacktrackReach a b) : MergesWith a b := by
  obtain ⟨t, ht⟩ := h
  exact ⟨0, t, by simpa using ht.symm⟩

theorem mergesWith_refl (x : ℕ) : MergesWith x x :=
  ⟨0, 0, rfl⟩

theorem mergesWith_symm {x y : ℕ} (h : MergesWith x y) : MergesWith y x := by
  obtain ⟨k, j, hkj⟩ := h
  exact ⟨j, k, hkj.symm⟩

theorem mergesWith_trans {x y z : ℕ} (hxy : MergesWith x y) (hyz : MergesWith y z) :
    MergesWith x z := by
  obtain ⟨k₁, j₁, h1⟩ := hxy
  obtain ⟨k₂, j₂, h2⟩ := hyz
  by_cases hle : j₁ ≤ k₂
  · refine ⟨k₁ + (k₂ - j₁), j₂, ?_⟩
    rw [add_comm k₁ (k₂ - j₁), Function.iterate_add_apply, h1, ← Function.iterate_add_apply]
    have hsum : k₂ - j₁ + j₁ = k₂ := Nat.sub_add_cancel hle
    rw [hsum, h2]
  · have hle' : k₂ ≤ j₁ := by omega
    refine ⟨k₁, j₂ + (j₁ - k₂), ?_⟩
    rw [add_comm j₂ (j₁ - k₂), Function.iterate_add_apply, ← h2, ← Function.iterate_add_apply]
    have hsum : j₁ - k₂ + k₂ = j₁ := Nat.sub_add_cancel hle'
    rw [hsum, h1]

theorem mergesWith_implies_collatzMergesWith {x y : ℕ} (h : MergesWith x y) :
    CollatzMergesWith x y := by
  obtain ⟨k, j, hkj⟩ := h
  rw [shortcutT_iter_eq, shortcutT_iter_eq] at hkj
  obtain ⟨kx, hkx⟩ := iterShortcut_embeds k x
  obtain ⟨jy, hjy⟩ := iterShortcut_embeds j y
  refine ⟨kx, jy, ?_⟩
  rw [collatzStep_iter_eq, collatzStep_iter_eq, hkx, hjy, hkj]

/-- Even `2^k` ancestor lift under `shortcutT` and `collatzStep`. -/
theorem even_pow_ancestor_lift (k y : ℕ) :
    shortcutT^[k] (2 ^ k * y) = y ∧ collatzStep^[k] (2 ^ k * y) = y := by
  constructor
  · induction k with
    | zero => simp
    | succ k ih =>
      have hmul : 2 ^ (k + 1) * y = 2 * (2 ^ k * y) := by ring
      have hev : (2 ^ (k + 1) * y) % 2 = 0 := by omega
      have hstep : shortcutT (2 ^ (k + 1) * y) = 2 ^ k * y := by
        rw [shortcutT_even hev, hmul, Nat.mul_div_right _ (by decide)]
      rw [Function.iterate_succ_apply, hstep, ih]
  · induction k with
    | zero => simp
    | succ k ih =>
      have hmul : 2 ^ (k + 1) * y = 2 * (2 ^ k * y) := by ring
      have hev : (2 ^ (k + 1) * y) % 2 = 0 := by omega
      have hstep : collatzStep (2 ^ (k + 1) * y) = 2 ^ k * y := by
        unfold collatzStep
        simp [hmul]
      rw [Function.iterate_succ_apply, hstep, ih]

/-- Backward `3x + 1` branch lift: if `x = (2^(k+1) * y - 1) / 3` is an odd integer, then
`shortcutT^[k + 1] x = y`. -/
theorem odd_branch_ancestor_lift (k y : ℕ) (hy : 1 ≤ y) (h3 : 3 ∣ 2 ^ (k + 1) * y - 1)
    (hodd : ((2 ^ (k + 1) * y - 1) / 3) % 2 = 1) :
    shortcutT^[k + 1] ((2 ^ (k + 1) * y - 1) / 3) = y := by
  set x := (2 ^ (k + 1) * y - 1) / 3
  have hpow : 1 ≤ 2 ^ (k + 1) * y := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hy
  have h3x : 3 * x + 1 = 2 ^ (k + 1) * y := by
    have hmul := Nat.mul_div_cancel' h3
    omega
  have hstep : shortcutT x = 2 ^ k * y := by
    rw [shortcutT_odd hodd, h3x]
    have hmul : 2 ^ (k + 1) * y = 2 * (2 ^ k * y) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  rw [Function.iterate_succ_apply, hstep]
  exact (even_pow_ancestor_lift k y).1

/-! ## 2. Feasible Vectors, Back-Tracing Functions, and Wirsching's Lemmas (2.1–2.5) -/

/-- A feasible vector `s = (s₀, s₁, ..., s_k) ∈ ℕ^{k+1}` in Monks (2006) / Wirsching (1998). -/
@[ext]
structure FeasibleVec where
  head : ℕ
  tail : List ℕ
  deriving DecidableEq, Repr

namespace FeasibleVec

/-- Length `l(s) = k` (one less than the number of entries). -/
def length (s : FeasibleVec) : ℕ :=
  s.tail.length

/-- Norm `‖s‖ = l(s) + ∑_{i=0}^{l(s)} s_i`. -/
def norm (s : FeasibleVec) : ℕ :=
  s.head + s.tail.length + s.tail.sum

private def concatAux (h : ℕ) : List ℕ → FeasibleVec → FeasibleVec
  | [], t => ⟨h + t.head, t.tail⟩
  | u :: us, t =>
    let r := concatAux u us t
    ⟨h, r.head :: r.tail⟩

/-- Concatenation `s · t = (s₀, ..., s_{k-1}, s_k + t₀, t₁, ..., t_m)`. -/
def concat (s t : FeasibleVec) : FeasibleVec :=
  concatAux s.head s.tail t

private theorem concatAux_assoc (h : ℕ) (tail : List ℕ) (t u : FeasibleVec) :
    (concatAux h tail t).concat u = concatAux h tail (t.concat u) := by
  induction tail generalizing h with
  | nil =>
    rcases t with ⟨th, ttail⟩
    cases ttail <;> simp [concat, concatAux, add_assoc]
  | cons v vs ih =>
    have ih' := ih v
    simp only [concat, concatAux] at ih' ⊢
    ext
    · rfl
    · simp [ih']

theorem concat_assoc (s t u : FeasibleVec) :
    (s.concat t).concat u = s.concat (t.concat u) :=
  concatAux_assoc s.head s.tail t u

theorem zero_concat (t : FeasibleVec) : (⟨0, []⟩ : FeasibleVec).concat t = t := by
  rcases t with ⟨th, ttail⟩
  simp [concat, concatAux]

theorem concat_zero (s : FeasibleVec) : s.concat ⟨0, []⟩ = s := by
  rcases s with ⟨sh, stail⟩
  induction stail generalizing sh with
  | nil => simp [concat, concatAux]
  | cons u us ih =>
    have ih' := ih u
    simp only [concat, concatAux] at ih' ⊢
    ext
    · rfl
    · simp [ih']

private theorem length_concatAux (h : ℕ) (tail : List ℕ) (t : FeasibleVec) :
    (concatAux h tail t).length = tail.length + t.length := by
  induction tail generalizing h with
  | nil => simp [concatAux, length]
  | cons u us ih =>
    simp only [concatAux, length, List.length_cons] at ih ⊢
    have := ih u
    omega

theorem length_concat (s t : FeasibleVec) : (s.concat t).length = s.length + t.length :=
  length_concatAux s.head s.tail t

private theorem norm_concatAux (h : ℕ) (tail : List ℕ) (t : FeasibleVec) :
    (concatAux h tail t).norm = h + tail.length + tail.sum + t.norm := by
  induction tail generalizing h with
  | nil =>
    simp [concatAux, norm]
    ring
  | cons u us ih =>
    simp only [concatAux, norm, List.length_cons, List.sum_cons] at ih ⊢
    have := ih u
    omega

theorem norm_concat (s t : FeasibleVec) : (s.concat t).norm = s.norm + t.norm :=
  norm_concatAux s.head s.tail t

end FeasibleVec

/-- Back-tracing function `v_s : ℚ → ℚ`, defined recursively by
`v_{(s₀)} = T₀^{-s₀}` and `v_{(s₀, s₁, ...)} = T₀^{-s₀} ∘ T₁^{-1} ∘ v_{(s₁, ...)}`. -/
def backTrace : FeasibleVec → ℚ → ℚ
  | ⟨h, []⟩, x => (2 : ℚ) ^ h * x
  | ⟨h, t :: ts⟩, x => (2 : ℚ) ^ h * ((2 * backTrace ⟨t, ts⟩ x - 1) / 3)

/-- Integer numerator `w(s) = 3^{l(s)} · r(s) ∈ ℕ` from Monks (3.2). -/
def remW : FeasibleVec → ℕ
  | ⟨_, []⟩ => 0
  | ⟨h, t :: ts⟩ => 2 ^ h * 3 ^ ts.length + 2 ^ (h + 1) * remW ⟨t, ts⟩

/-- Explicit rational offset `r(s) = w(s) / 3^{l(s)}`. -/
def remR (s : FeasibleVec) : ℚ :=
  (remW s : ℚ) / (3 : ℚ) ^ s.length

/-- Explicit coefficient `c(s) = 2^{‖s‖} / 3^{l(s)}`. -/
def coeffC (s : FeasibleVec) : ℚ :=
  (2 : ℚ) ^ s.norm / (3 : ℚ) ^ s.length

/-- Admissibility predicate `s ∈ ℰ(x)` (`v_s(x) ∈ ℤ^+`). -/
def IsAdmissible (s : FeasibleVec) (x : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ backTrace s (x : ℚ) = (a : ℚ)

theorem remW_not_dvd_three (s : FeasibleVec) (hs : 1 ≤ s.length) :
    remW s % 3 ≠ 0 := by
  rcases s with ⟨h, tail⟩
  induction tail generalizing h with
  | nil => simp [FeasibleVec.length] at hs
  | cons t ts ih =>
    cases ts with
    | nil =>
      simp only [remW, List.length_nil, pow_zero, mul_one, mul_zero, add_zero]
      have hcop : Nat.Coprime (2 ^ h) 3 := Nat.Coprime.pow_left h (by decide)
      intro hdvd
      have hd3 : 3 ∣ 2 ^ h := Nat.dvd_of_mod_eq_zero hdvd
      have hgcd : 3 ∣ Nat.gcd (2 ^ h) 3 := Nat.dvd_gcd hd3 (dvd_refl 3)
      rw [hcop] at hgcd
      omega
    | cons u us =>
      have ih' := ih t (by simp [FeasibleVec.length])
      set tailRest := u :: us
      simp only [remW]
      have hd : 3 ∣ 2 ^ h * 3 ^ tailRest.length := by
        have hl : tailRest.length = us.length + 1 := rfl
        rw [hl, pow_succ']
        exact dvd_mul_of_dvd_right (dvd_mul_right 3 _) _
      have hcop : Nat.Coprime (2 ^ (h + 1)) 3 := Nat.Coprime.pow_left (h + 1) (by decide)
      intro hdvd
      have hsum : 3 ∣ 2 ^ h * 3 ^ tailRest.length + 2 ^ (h + 1) * remW ⟨t, tailRest⟩ :=
        Nat.dvd_of_mod_eq_zero hdvd
      have hmul : 3 ∣ 2 ^ (h + 1) * remW ⟨t, tailRest⟩ := (Nat.dvd_add_right hd).mp hsum
      have hrem : 3 ∣ remW ⟨t, tailRest⟩ := hcop.symm.dvd_of_dvd_mul_left hmul
      exact ih' (Nat.mod_eq_zero_of_dvd hrem)

/-- Monks equation (3.2) / key identity `3^{l(s)} · v_s(x) = 2^{‖s‖} · x - w(s)`. -/
theorem three_pow_mul_backTrace (s : FeasibleVec) (x : ℚ) :
    (3 : ℚ) ^ s.length * backTrace s x = (2 : ℚ) ^ s.norm * x - (remW s : ℚ) := by
  rcases s with ⟨h, tail⟩
  induction tail generalizing h with
  | nil =>
    simp [FeasibleVec.length, FeasibleVec.norm, backTrace, remW]
  | cons t ts ih =>
    have ih' := ih t
    simp only [FeasibleVec.length, List.length_cons, FeasibleVec.norm, List.sum_cons,
      backTrace, remW] at ih' ⊢
    push_cast
    have hpow : (3 : ℚ) ^ (ts.length + 1) * ((2 : ℚ) ^ h * ((2 * backTrace ⟨t, ts⟩ x - 1) / 3)) =
        (2 : ℚ) ^ h * (2 * ((3 : ℚ) ^ ts.length * backTrace ⟨t, ts⟩ x) - (3 : ℚ) ^ ts.length) := by
      rw [pow_succ']
      ring
    rw [hpow, ih']
    have hexp : h + (ts.length + 1) + (t + ts.sum) = (h + 1) + (t + ts.length + ts.sum) := by
      omega
    rw [hexp, pow_add, pow_succ]
    ring

/-- **Monks Lemma 2.2** (`monks2006`, Wirsching Lemma 2.13): `v_s(x) = c(s) x - r(s)`. -/
theorem monks_lemma_2_2 (s : FeasibleVec) (x : ℚ) :
    backTrace s x = coeffC s * x - remR s := by
  have h3ne : (3 : ℚ) ^ s.length ≠ 0 := by positivity
  have hid := three_pow_mul_backTrace s x
  unfold coeffC remR
  field_simp [h3ne]
  linarith

private theorem backTrace_concatAux (h : ℕ) (tail : List ℕ) (t : FeasibleVec) (x : ℚ) :
    backTrace (FeasibleVec.concatAux h tail t) x = backTrace ⟨h, tail⟩ (backTrace t x) := by
  induction tail generalizing h with
  | nil =>
    rcases t with ⟨th, ttail⟩
    cases ttail <;> simp [FeasibleVec.concatAux, backTrace, pow_add, mul_assoc]
  | cons u us ih =>
    have hih := ih u
    simp only [FeasibleVec.concatAux, backTrace] at hih ⊢
    rw [hih]

/-- **Monks Lemma 2.3** (`monks2006`, Wirsching Corollary 2.10): `v_{s·t} = v_s ∘ v_t`. -/
theorem monks_lemma_2_3 (s t : FeasibleVec) (x : ℚ) :
    backTrace (s.concat t) x = backTrace s (backTrace t x) :=
  backTrace_concatAux s.head s.tail t x

/-- Key integrality-positivity lemma: for `q ≥ 1`, if `v_s(q) ∈ ℤ` then `v_s(q) ∈ ℤ^+`. -/
private theorem backTrace_int_pos_of_pos {s : FeasibleVec} {q : ℕ} (hq : 1 ≤ q) :
    ∀ aZ : ℤ, backTrace s (q : ℚ) = (aZ : ℚ) → 1 ≤ aZ := by
  rcases s with ⟨h, tail⟩
  induction tail generalizing h with
  | nil =>
    intro aZ haZ
    simp only [backTrace] at haZ
    have hZ : (aZ : ℤ) = (2 : ℤ) ^ h * (q : ℤ) := by
      have : (aZ : ℚ) = (((2 : ℤ) ^ h * (q : ℤ) : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have h2pos : (1 : ℤ) ≤ (2 : ℤ) ^ h := one_le_pow₀ (by decide)
    have hqpos : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    nlinarith
  | cons t ts ih =>
    intro aZ haZ
    have hid := three_pow_mul_backTrace ⟨h, t :: ts⟩ (q : ℚ)
    rw [haZ] at hid
    simp only [FeasibleVec.length, List.length_cons, FeasibleVec.norm, List.sum_cons, remW] at hid
    have hZ : (3 : ℤ) ^ (ts.length + 1) * aZ =
        (2 : ℤ) ^ h * (2 * ((2 : ℤ) ^ (t + ts.length + ts.sum) * (q : ℤ) -
          (remW ⟨t, ts⟩ : ℤ)) - (3 : ℤ) ^ ts.length) := by
      have hexp : h + (ts.length + 1) + (t + ts.sum) = (h + 1) + (t + ts.length + ts.sum) := by
        omega
      have hq' : (3 : ℚ) ^ (ts.length + 1) * (aZ : ℚ) =
          (2 : ℚ) ^ h * (2 * ((2 : ℚ) ^ (t + ts.length + ts.sum) * (q : ℚ) -
            (remW ⟨t, ts⟩ : ℚ)) - (3 : ℚ) ^ ts.length) := by
        rw [hid, hexp, pow_add, pow_succ]
        push_cast
        ring
      exact_mod_cast hq'
    set D : ℤ := (2 : ℤ) ^ (t + ts.length + ts.sum) * (q : ℤ) - (remW ⟨t, ts⟩ : ℤ)
    have hdvd : (3 : ℤ) ^ ts.length ∣ (2 : ℤ) ^ (h + 1) * D := by
      have hmul : (2 : ℤ) ^ (h + 1) * D =
          (3 : ℤ) ^ ts.length * ((3 : ℤ) * aZ + (2 : ℤ) ^ h) := by
        rw [pow_succ'] at hZ ⊢
        linarith
      exact ⟨(3 : ℤ) * aZ + (2 : ℤ) ^ h, hmul⟩
    have hcop : IsCoprime ((3 : ℤ) ^ ts.length) ((2 : ℤ) ^ (h + 1)) := by
      have hc : Nat.Coprime (3 ^ ts.length) (2 ^ (h + 1)) :=
        Nat.Coprime.pow ts.length (h + 1) (by decide)
      exact (Nat.isCoprime_iff_coprime).2 hc
    obtain ⟨bZ, hbZ⟩ := hcop.dvd_of_dvd_mul_left hdvd
    have hbt := three_pow_mul_backTrace ⟨t, ts⟩ (q : ℚ)
    simp only [FeasibleVec.length, FeasibleVec.norm] at hbt
    have hD_eq : (2 : ℚ) ^ (t + ts.length + ts.sum) * (q : ℚ) - (remW ⟨t, ts⟩ : ℚ) =
        (3 : ℚ) ^ ts.length * (bZ : ℚ) := by
      have hcast : (D : ℚ) = ((3 : ℤ) ^ ts.length * bZ : ℚ) := by exact_mod_cast hbZ
      dsimp [D] at hcast
      push_cast at hcast
      exact hcast
    rw [hD_eq] at hbt
    have h3ne : (3 : ℚ) ^ ts.length ≠ 0 := by positivity
    have hbt_eq : backTrace ⟨t, ts⟩ (q : ℚ) = (bZ : ℚ) := mul_left_cancel₀ h3ne hbt
    have hb1 : 1 ≤ bZ := ih t bZ hbt_eq
    have hrel : (2 : ℚ) ^ h * ((2 * (bZ : ℚ) - 1) / 3) = (aZ : ℚ) := by
      simpa [backTrace, hbt_eq] using haZ
    have hrelZ : (2 : ℤ) ^ h * (2 * bZ - 1) = 3 * aZ := by
      have : ((2 : ℤ) ^ h * (2 * bZ - 1) : ℚ) = (3 * aZ : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have h2pos : (1 : ℤ) ≤ (2 : ℤ) ^ h := one_le_pow₀ (by decide)
    have hpos : 1 ≤ 3 * aZ := by nlinarith
    omega

/-- **Monks Lemma 2.4** (`monks2006`, Wirsching Lemma 2.16): one-step terminal peel
preserves admissibility. -/
theorem monks_lemma_2_4_step {h t : ℕ} {ts : List ℕ} {x : ℕ}
    (hadm : IsAdmissible ⟨h, t :: ts⟩ x) :
    IsAdmissible ⟨t, ts⟩ x := by
  obtain ⟨a, ha1, haeq⟩ := hadm
  have hid := three_pow_mul_backTrace ⟨h, t :: ts⟩ (x : ℚ)
  rw [haeq] at hid
  simp only [FeasibleVec.length, List.length_cons, FeasibleVec.norm, List.sum_cons, remW] at hid
  have hZ : (3 : ℤ) ^ (ts.length + 1) * (a : ℤ) =
      (2 : ℤ) ^ h * (2 * ((2 : ℤ) ^ (t + ts.length + ts.sum) * (x : ℤ) - (remW ⟨t, ts⟩ : ℤ)) -
        (3 : ℤ) ^ ts.length) := by
    have hexp : h + (ts.length + 1) + (t + ts.sum) = (h + 1) + (t + ts.length + ts.sum) := by
      omega
    have hq : (3 : ℚ) ^ (ts.length + 1) * (a : ℚ) =
        (2 : ℚ) ^ h * (2 * ((2 : ℚ) ^ (t + ts.length + ts.sum) * (x : ℚ) -
          (remW ⟨t, ts⟩ : ℚ)) - (3 : ℚ) ^ ts.length) := by
      rw [hid, hexp, pow_add, pow_succ]
      push_cast
      ring
    exact_mod_cast hq
  set D : ℤ := (2 : ℤ) ^ (t + ts.length + ts.sum) * (x : ℤ) - (remW ⟨t, ts⟩ : ℤ)
  have hdvd : (3 : ℤ) ^ ts.length ∣ (2 : ℤ) ^ (h + 1) * D := by
    have hmul : (2 : ℤ) ^ (h + 1) * D =
        (3 : ℤ) ^ ts.length * ((3 : ℤ) * (a : ℤ) + (2 : ℤ) ^ h) := by
      rw [pow_succ'] at hZ ⊢
      linarith
    exact ⟨(3 : ℤ) * (a : ℤ) + (2 : ℤ) ^ h, hmul⟩
  have hcop : IsCoprime ((3 : ℤ) ^ ts.length) ((2 : ℤ) ^ (h + 1)) := by
    have hc : Nat.Coprime (3 ^ ts.length) (2 ^ (h + 1)) :=
      Nat.Coprime.pow ts.length (h + 1) (by decide)
    exact (Nat.isCoprime_iff_coprime).2 hc
  obtain ⟨bZ, hbZ⟩ := hcop.dvd_of_dvd_mul_left hdvd
  have hb_pos : 0 < bZ := by
    have h3pos : (0 : ℤ) < (3 : ℤ) ^ ts.length := by positivity
    have h2hpos : (0 : ℤ) < (2 : ℤ) ^ h := by positivity
    have hDpos : 0 < 2 * D - (3 : ℤ) ^ ts.length := by
      have ha_pos : (0 : ℤ) < (3 : ℤ) ^ (ts.length + 1) * (a : ℤ) := by positivity
      nlinarith
    have hDgt : 0 < D := by linarith
    rw [hbZ] at hDgt
    nlinarith
  lift bZ to ℕ using le_of_lt hb_pos with b
  have hb1 : 1 ≤ b := by exact_mod_cast hb_pos
  refine ⟨b, hb1, ?_⟩
  have hbt := three_pow_mul_backTrace ⟨t, ts⟩ (x : ℚ)
  simp only [FeasibleVec.length, FeasibleVec.norm] at hbt
  have hD_eq : (2 : ℚ) ^ (t + ts.length + ts.sum) * (x : ℚ) - (remW ⟨t, ts⟩ : ℚ) =
      (3 : ℚ) ^ ts.length * (b : ℚ) := by
    have hcast : (D : ℚ) = ((3 : ℤ) ^ ts.length * (b : ℤ) : ℚ) := by exact_mod_cast hbZ
    dsimp [D] at hcast
    push_cast at hcast
    exact hcast
  rw [hD_eq] at hbt
  have h3ne : (3 : ℚ) ^ ts.length ≠ 0 := by positivity
  exact mul_left_cancel₀ h3ne hbt

/-- General terminal part relation for feasible vectors. -/
def IsTerminalPart (t s : FeasibleVec) : Prop :=
  ∃ prefixLen : ℕ, s.tail.drop prefixLen = t.tail ∧
    (prefixLen = 0 ∧ t.head = s.head ∨
      ∃ k, prefixLen = k + 1 ∧ s.tail[k]? = some t.head)

/-- **Monks Lemma 2.4** (`monks2006`): every terminal suffix of `s ∈ ℰ(x)` belongs to `ℰ(x)`. -/
theorem monks_lemma_2_4 :
    ∀ (s : FeasibleVec) (x : ℕ), IsAdmissible s x →
      ∀ (t : FeasibleVec), IsTerminalPart t s → IsAdmissible t x := by
  intro s x hs t ht
  rcases ht with ⟨j, hdrop, hhead⟩
  induction j generalizing s with
  | zero =>
    rcases hhead with ⟨_, hth⟩ | ⟨k, h0, _⟩
    · simp only [List.drop_zero] at hdrop
      have hseq : t = s := by
        cases t; cases s; simp_all
      simpa [hseq] using hs
    · omega
  | succ j ih =>
    rcases s with ⟨sh, stail⟩
    cases stail with
    | nil =>
      rcases hhead with ⟨h0, _⟩ | ⟨k, hk, hget⟩
      · omega
      · simp at hget
    | cons u us =>
      have hs' : IsAdmissible ⟨u, us⟩ x := monks_lemma_2_4_step hs
      apply ih ⟨u, us⟩ hs'
      · simpa using hdrop
      · rcases hhead with ⟨h0, _⟩ | ⟨k, hk, hget⟩
        · omega
        · cases k with
          | zero =>
            simp only [Nat.reduceAdd, Nat.succ.injEq] at hk
            subst hk
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            exact Or.inl ⟨rfl, hget.symm⟩
          | succ k =>
            exact Or.inr ⟨k, by omega, by simpa using hget⟩

/-- Stronger concatenation admissibility: if `u · v ∈ ℰ(x)` and `1 ≤ x`, then `v ∈ ℰ(x)`. -/
theorem isAdmissible_right_of_concat {u v : FeasibleVec} {x : ℕ} (hx : 1 ≤ x)
    (hadm : IsAdmissible (u.concat v) x) : IsAdmissible v x := by
  rcases u with ⟨uh, utail⟩
  induction utail generalizing uh with
  | nil =>
    obtain ⟨a, ha1, haeq⟩ := hadm
    rw [FeasibleVec.concat, FeasibleVec.concatAux] at haeq
    have hshift : backTrace ⟨uh + v.head, v.tail⟩ (x : ℚ) =
        (2 : ℚ) ^ uh * backTrace v (x : ℚ) := by
      rcases v with ⟨vh, vtail⟩
      cases vtail <;> simp [backTrace, pow_add, mul_assoc]
    rw [hshift] at haeq
    have hid := three_pow_mul_backTrace v (x : ℚ)
    have hZ : (3 : ℤ) ^ v.length * (a : ℤ) =
        (2 : ℤ) ^ uh * ((2 : ℤ) ^ v.norm * (x : ℤ) - (remW v : ℤ)) := by
      have hq : ((3 : ℤ) ^ v.length * (a : ℤ) : ℚ) =
          ((2 : ℤ) ^ uh * ((2 : ℤ) ^ v.norm * (x : ℤ) - (remW v : ℤ)) : ℚ) := by
        push_cast
        rw [← hid, ← haeq]
        ring
      exact_mod_cast hq
    have hcop : IsCoprime ((3 : ℤ) ^ v.length) ((2 : ℤ) ^ uh) := by
      have hc : Nat.Coprime (3 ^ v.length) (2 ^ uh) := Nat.Coprime.pow v.length uh (by decide)
      exact (Nat.isCoprime_iff_coprime).2 hc
    have hdvd : (3 : ℤ) ^ v.length ∣ (2 : ℤ) ^ uh * ((2 : ℤ) ^ v.norm * (x : ℤ) - (remW v : ℤ)) :=
      ⟨(a : ℤ), hZ.symm⟩
    obtain ⟨bZ, hbZ⟩ := hcop.dvd_of_dvd_mul_left hdvd
    have hbt_eq : backTrace v (x : ℚ) = (bZ : ℚ) := by
      have hq : (3 : ℚ) ^ v.length * backTrace v (x : ℚ) = (3 : ℚ) ^ v.length * (bZ : ℚ) := by
        rw [hid]
        have : ((2 : ℤ) ^ v.norm * (x : ℤ) - (remW v : ℤ) : ℚ) =
            ((3 : ℤ) ^ v.length * bZ : ℚ) := by exact_mod_cast hbZ
        push_cast at this ⊢
        exact this
      have h3ne : (3 : ℚ) ^ v.length ≠ 0 := by positivity
      exact mul_left_cancel₀ h3ne hq
    have hb_pos : 1 ≤ bZ := backTrace_int_pos_of_pos hx bZ hbt_eq
    lift bZ to ℕ using (by omega) with b
    exact ⟨b, by exact_mod_cast hb_pos, hbt_eq⟩
  | cons w ws ih =>
    have hpeel : IsAdmissible (FeasibleVec.concatAux w ws v) x := by
      change IsAdmissible ((⟨uh, w :: ws⟩ : FeasibleVec).concat v) x at hadm
      simp only [FeasibleVec.concat, FeasibleVec.concatAux] at hadm
      exact monks_lemma_2_4_step hadm
    exact ih w hpeel

private theorem monks_lemma_2_1_aux (tail : List ℕ) :
    ∀ (h a x : ℕ), 1 ≤ a → backTrace ⟨h, tail⟩ (x : ℚ) = (a : ℚ) →
      shortcutT^[({ head := h, tail := tail } : FeasibleVec).norm] a = x := by
  induction tail with
  | nil =>
    intro h a x _ hbt
    simp only [backTrace, FeasibleVec.norm, List.length_nil, List.sum_nil, add_zero] at hbt ⊢
    have ha_eq : a = 2 ^ h * x := by
      have hq : ((a : ℕ) : ℚ) = ((2 ^ h * x : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast hq
    rw [ha_eq]
    exact (even_pow_ancestor_lift h x).1
  | cons t ts ih =>
    intro h a x ha hbt
    have hadm : IsAdmissible ⟨h, t :: ts⟩ x := ⟨a, ha, hbt⟩
    obtain ⟨b, hb1, hbt_b⟩ := monks_lemma_2_4_step hadm
    have ih_b := ih t b x hb1 hbt_b
    have hrel : (2 : ℚ) ^ h * ((2 * (b : ℚ) - 1) / 3) = (a : ℚ) := by
      simpa [backTrace, hbt_b] using hbt
    have hnat : 2 ^ h * (2 * b - 1) = 3 * a := by
      have hq : ((2 ^ h * (2 * b - 1) : ℕ) : ℚ) = ((3 * a : ℕ) : ℚ) := by
        have hb_pos : 1 ≤ 2 * b := by omega
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hb_pos]
        push_cast
        linarith
      exact_mod_cast hq
    have hcop : Nat.Coprime (2 ^ h) 3 := Nat.Coprime.pow_left h (by decide)
    have h2hdvd : 2 ^ h ∣ a := hcop.dvd_of_dvd_mul_left ⟨2 * b - 1, hnat.symm⟩
    obtain ⟨m, hm⟩ := h2hdvd
    have h3m : 3 * m = 2 * b - 1 := by
      have hpow_pos : 0 < 2 ^ h := by positivity
      have h1 : 2 ^ h * (3 * m) = 2 ^ h * (2 * b - 1) := by
        calc 2 ^ h * (3 * m) = 3 * (2 ^ h * m) := by ring
          _ = 3 * a := by rw [← hm]
          _ = 2 ^ h * (2 * b - 1) := hnat.symm
      exact Nat.eq_of_mul_eq_mul_left hpow_pos h1
    have hm_odd : m % 2 = 1 := by omega
    have hstep_m : shortcutT m = b := by
      rw [shortcutT_odd hm_odd]
      omega
    have hnorm : (FeasibleVec.mk h (t :: ts)).norm = (FeasibleVec.mk t ts).norm + (h + 1) := by
      simp [FeasibleVec.norm]
      omega
    rw [hnorm, Function.iterate_add_apply, hm, Function.iterate_succ_apply',
      (even_pow_ancestor_lift h m).1, hstep_m]
    exact ih_b

/-- **Monks Lemma 2.1** (`monks2006`, Wirsching Lemma 2.17):
If `s ∈ ℰ(x)` with `v_s(x) = a`, then `T^{‖s‖}(a) = x` (for both `shortcutT` and `collatzStep`). -/
theorem monks_lemma_2_1 {s : FeasibleVec} {x a : ℕ} (_hx : 1 ≤ x) (ha : 1 ≤ a)
    (hbt : backTrace s (x : ℚ) = (a : ℚ)) :
    shortcutT^[s.norm] a = x ∧ ShortcutBacktrackReach x a ∧ BacktrackReach x a := by
  have hmain : shortcutT^[s.norm] a = x := monks_lemma_2_1_aux s.tail s.head a x ha hbt
  refine ⟨hmain, ⟨s.norm, hmain⟩, shortcutBacktrackReach_implies_backtrackReach ⟨s.norm, hmain⟩⟩

/-- **Monks Lemma 2.5** (`monks2006`, Wirsching Lemma 3.4):
For `x ≥ 1`, `x % 3 ≠ 0 ↔ ∃ s : FeasibleVec, 1 ≤ s.length ∧ IsAdmissible s x`. -/
theorem monks_lemma_2_5 {x : ℕ} (hx : 1 ≤ x) :
    x % 3 ≠ 0 ↔ ∃ s : FeasibleVec, 1 ≤ s.length ∧ IsAdmissible s x := by
  constructor
  · intro hne
    rcases (by omega : x % 3 = 1 ∨ x % 3 = 2) with h1 | h2
    · refine ⟨⟨0, [1]⟩, by simp [FeasibleVec.length], (4 * x - 1) / 3, by omega, ?_⟩
      simp only [backTrace, pow_zero, one_mul]
      have h3 : 3 ∣ 4 * x - 1 := by omega
      have hnat : 3 * ((4 * x - 1) / 3) = 4 * x - 1 := Nat.mul_div_cancel' h3
      have hq : (3 : ℚ) * (((4 * x - 1) / 3 : ℕ) : ℚ) = 4 * (x : ℚ) - 1 := by
        have hx1 : 1 ≤ 4 * x := by omega
        have h1' : ((3 * ((4 * x - 1) / 3) : ℕ) : ℚ) = ((4 * x - 1 : ℕ) : ℚ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub hx1] at h1'
        push_cast at h1' ⊢
        linarith
      linarith
    · refine ⟨⟨0, [0]⟩, by simp [FeasibleVec.length], (2 * x - 1) / 3, by omega, ?_⟩
      simp only [backTrace, pow_zero, one_mul]
      have h3 : 3 ∣ 2 * x - 1 := by omega
      have hnat : 3 * ((2 * x - 1) / 3) = 2 * x - 1 := Nat.mul_div_cancel' h3
      have hq : (3 : ℚ) * (((2 * x - 1) / 3 : ℕ) : ℚ) = 2 * (x : ℚ) - 1 := by
        have hx1 : 1 ≤ 2 * x := by omega
        have h1' : ((3 * ((2 * x - 1) / 3) : ℕ) : ℚ) = ((2 * x - 1 : ℕ) : ℚ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub hx1] at h1'
        push_cast at h1' ⊢
        linarith
      linarith
  · rintro ⟨s, hs, a, _, haeq⟩
    have hid := three_pow_mul_backTrace s (x : ℚ)
    rw [haeq] at hid
    have hZ : (3 : ℤ) ^ s.length * (a : ℤ) = (2 : ℤ) ^ s.norm * (x : ℤ) - (remW s : ℤ) := by
      exact_mod_cast hid
    have hrem := remW_not_dvd_three s hs
    intro h3x
    have h3l : (3 : ℤ) ∣ (3 : ℤ) ^ s.length * (a : ℤ) := by
      have : s.length = (s.length - 1) + 1 := by omega
      rw [this, pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right 3 _) _
    have h3nx : (3 : ℤ) ∣ (2 : ℤ) ^ s.norm * (x : ℤ) := by
      exact dvd_mul_of_dvd_right (by exact_mod_cast Nat.dvd_of_mod_eq_zero h3x) _
    have h3w : (3 : ℤ) ∣ (remW s : ℤ) := by
      have hsub : (remW s : ℤ) = (2 : ℤ) ^ s.norm * (x : ℤ) - (3 : ℤ) ^ s.length * (a : ℤ) := by
        linarith
      rw [hsub]
      exact dvd_sub h3nx h3l
    have h3wnat : 3 ∣ remW s := by exact_mod_cast h3w
    exact hrem (Nat.mod_eq_zero_of_dvd h3wnat)

/-! ## 3. Group `G` on `ℝ` (Lemma 2.6) and Bernstein's 2-Adic Lemma (Lemma 2.7) -/

/-- Real bijection `T₀(x) = x / 2`. -/
noncomputable def T0Equiv : Equiv.Perm ℝ where
  toFun x := x / 2
  invFun x := 2 * x
  left_inv x := by ring
  right_inv x := by ring

/-- Real bijection `T₁(x) = (3x + 1) / 2`. -/
noncomputable def T1Equiv : Equiv.Perm ℝ where
  toFun x := (3 * x + 1) / 2
  invFun x := (2 * x - 1) / 3
  left_inv x := by ring
  right_inv x := by ring

/-- The subgroup `G ≤ Equiv.Perm ℝ` generated by `{T₀, T₁}`. -/
noncomputable def monksGroupG : Subgroup (Equiv.Perm ℝ) :=
  Subgroup.closure ({T0Equiv, T1Equiv} : Set (Equiv.Perm ℝ))

/-- **Monks Lemma 2.6** (`monks2006`, Misiurewicz–Rodrigues Theorem 5.1):
`G = { h | h(x) = 2^n 3^m x + k / (2^i 3^j) for n, m, k ∈ ℤ and i, j ∈ ℕ }`. -/
theorem monks_lemma_2_6 (h : Equiv.Perm ℝ) :
    h ∈ monksGroupG ↔
      ∃ (n m k : ℤ) (i j : ℕ), ∀ x : ℝ,
        h x = (2 : ℝ) ^ n * (3 : ℝ) ^ m * x + (k : ℝ) / ((2 : ℝ) ^ i * (3 : ℝ) ^ j) := by
  constructor
  · intro hh
    refine Subgroup.closure_induction
      (p := fun g _ => ∃ (n m k : ℤ) (i j : ℕ), ∀ x : ℝ,
        g x = (2 : ℝ) ^ n * (3 : ℝ) ^ m * x + (k : ℝ) / ((2 : ℝ) ^ i * (3 : ℝ) ^ j))
      ?_ ?_ ?_ ?_ hh
    · rintro g (rfl | rfl)
      · refine ⟨-1, 0, 0, 0, 0, fun x => ?_⟩
        simp [T0Equiv]; ring
      · refine ⟨-1, 1, 1, 1, 0, fun x => ?_⟩
        simp [T1Equiv]; ring
    · refine ⟨0, 0, 0, 0, 0, fun x => ?_⟩
      simp
    · rintro g₁ g₂ _ _ ⟨n₁, m₁, k₁, i₁, j₁, hg₁⟩ ⟨n₂, m₂, k₂, i₂, j₂, hg₂⟩
      set a₁ : ℕ := Int.natAbs n₁
      set b₁ : ℕ := Int.natAbs m₁
      have hn₁_pos : 0 ≤ n₁ + (a₁ : ℤ) := by omega
      have hm₁_pos : 0 ≤ m₁ + (b₁ : ℤ) := by omega
      refine ⟨n₁ + n₂, m₁ + m₂,
        k₂ * 2 ^ (n₁ + a₁).toNat * 3 ^ (m₁ + b₁).toNat * 2 ^ i₁ * 3 ^ j₁ +
          k₁ * 2 ^ (i₂ + a₁) * 3 ^ (j₂ + b₁), i₁ + i₂ + a₁, j₁ + j₂ + b₁, fun x => ?_⟩
      change g₁ (g₂ x) = _
      rw [hg₂ x, hg₁, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
      have hz2 : (2 : ℝ) ^ n₁ = (2 : ℝ) ^ (n₁ + a₁).toNat / (2 : ℝ) ^ a₁ := by
        have : (n₁ + a₁ : ℤ) = ((n₁ + a₁).toNat : ℤ) := (Int.toNat_of_nonneg hn₁_pos).symm
        rw [← zpow_natCast (2 : ℝ), ← zpow_natCast (2 : ℝ), ← this, ← zpow_sub₀ (by norm_num)]
        congr 1; omega
      have hz3 : (3 : ℝ) ^ m₁ = (3 : ℝ) ^ (m₁ + b₁).toNat / (3 : ℝ) ^ b₁ := by
        have : (m₁ + b₁ : ℤ) = ((m₁ + b₁).toNat : ℤ) := (Int.toNat_of_nonneg hm₁_pos).symm
        rw [← zpow_natCast (3 : ℝ), ← zpow_natCast (3 : ℝ), ← this, ← zpow_sub₀ (by norm_num)]
        congr 1; omega
      have hcomp_add : (2 : ℝ) ^ n₁ * (3 : ℝ) ^ m₁ * ((k₂ : ℝ) / ((2 : ℝ) ^ i₂ * (3 : ℝ) ^ j₂)) +
          (k₁ : ℝ) / ((2 : ℝ) ^ i₁ * (3 : ℝ) ^ j₁) =
          ((k₂ * 2 ^ (n₁ + a₁).toNat * 3 ^ (m₁ + b₁).toNat * 2 ^ i₁ * 3 ^ j₁ +
            k₁ * 2 ^ (i₂ + a₁) * 3 ^ (j₂ + b₁) : ℤ) : ℝ) /
            ((2 : ℝ) ^ (i₁ + i₂ + a₁) * (3 : ℝ) ^ (j₁ + j₂ + b₁)) := by
        rw [hz2, hz3]
        push_cast
        rw [pow_add (2 : ℝ), pow_add (2 : ℝ), pow_add (2 : ℝ), pow_add (3 : ℝ), pow_add (3 : ℝ),
          pow_add (3 : ℝ)]
        field_simp
      linear_combination hcomp_add
    · rintro g _ ⟨n, m, k, i, j, hg⟩
      set a : ℕ := Int.natAbs n
      set b : ℕ := Int.natAbs m
      have hna : 0 ≤ (a : ℤ) - n := by omega
      have hmb : 0 ≤ (b : ℤ) - m := by omega
      refine ⟨-n, -m, -k * 2 ^ (a - n).toNat * 3 ^ (b - m).toNat, i + a, j + b, fun x => ?_⟩
      have hinv : g (g⁻¹ x) = x := by simp
      rw [hg (g⁻¹ x)] at hinv
      have h2ne : (2 : ℝ) ^ n ≠ 0 := zpow_ne_zero _ (by norm_num)
      have h3ne : (3 : ℝ) ^ m ≠ 0 := zpow_ne_zero _ (by norm_num)
      have hgx : g⁻¹ x = (2 : ℝ) ^ (-n) * (3 : ℝ) ^ (-m) * x -
          (2 : ℝ) ^ (-n) * (3 : ℝ) ^ (-m) * ((k : ℝ) / ((2 : ℝ) ^ i * (3 : ℝ) ^ j)) := by
        have hmul : (2 : ℝ) ^ n * (3 : ℝ) ^ m * g⁻¹ x = x - (k : ℝ) / ((2 : ℝ) ^ i * (3 : ℝ) ^ j) := by
          linarith
        calc g⁻¹ x = (2 : ℝ) ^ (-n) * (3 : ℝ) ^ (-m) * ((2 : ℝ) ^ n * (3 : ℝ) ^ m * g⁻¹ x) := by
              rw [zpow_neg, zpow_neg]
              field_simp [h2ne, h3ne]
          _ = (2 : ℝ) ^ (-n) * (3 : ℝ) ^ (-m) * (x - (k : ℝ) / ((2 : ℝ) ^ i * (3 : ℝ) ^ j)) := by
              rw [hmul]
          _ = _ := by ring
      rw [hgx]
      have hz2 : (2 : ℝ) ^ (-n) = (2 : ℝ) ^ ((a - n).toNat) / (2 : ℝ) ^ a := by
        have : ((a : ℤ) - n) = ((a - n).toNat : ℤ) := (Int.toNat_of_nonneg hna).symm
        rw [← zpow_natCast (2 : ℝ), ← zpow_natCast (2 : ℝ), ← this, ← zpow_sub₀ (by norm_num)]
        congr 1; omega
      have hz3 : (3 : ℝ) ^ (-m) = (3 : ℝ) ^ ((b - m).toNat) / (3 : ℝ) ^ b := by
        have : ((b : ℤ) - m) = ((b - m).toNat : ℤ) := (Int.toNat_of_nonneg hmb).symm
        rw [← zpow_natCast (3 : ℝ), ← zpow_natCast (3 : ℝ), ← this, ← zpow_sub₀ (by norm_num)]
        congr 1; omega
      rw [hz2, hz3]
      push_cast
      rw [pow_add (2 : ℝ), pow_add (3 : ℝ)]
      field_simp
      ring
  · rintro ⟨n, m, k, i, j, hh⟩
    have hT0 : T0Equiv ∈ monksGroupG := Subgroup.subset_closure (by simp)
    have hT1 : T1Equiv ∈ monksGroupG := Subgroup.subset_closure (by simp)
    let τ : Equiv.Perm ℝ := (T1Equiv * T0Equiv⁻¹)⁻¹ * (T0Equiv⁻¹ * T1Equiv)
    have hτ_mem : τ ∈ monksGroupG :=
      mul_mem (inv_mem (mul_mem hT1 (inv_mem hT0))) (mul_mem (inv_mem hT0) hT1)
    have hτ_app : ∀ x : ℝ, τ x = x + 1 / 6 := by
      intro x
      change (T1Equiv * T0Equiv⁻¹)⁻¹ ((T0Equiv⁻¹ * T1Equiv) x) = x + 1 / 6
      apply (T1Equiv * T0Equiv⁻¹).symm_apply_eq.mpr
      change (T0Equiv⁻¹ * T1Equiv) x = T1Equiv (T0Equiv⁻¹ (x + 1 / 6))
      simp [T0Equiv, T1Equiv]
      ring
    let addOne : Equiv.Perm ℝ :=
      { toFun := fun x => x + 1
        invFun := fun x => x - 1
        left_inv := fun x => by ring
        right_inv := fun x => by ring }
    have haddOne_eq : addOne = τ ^ (6 : ℕ) := by
      ext x
      have hp : ∀ r : ℕ, (τ ^ r) x = x + r * (1 / 6) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, hτ_app]
          push_cast; ring
      change x + 1 = (τ ^ 6) x
      rw [hp 6]; norm_num
    have haddOne_mem : addOne ∈ monksGroupG := haddOne_eq ▸ pow_mem hτ_mem 6
    have haddOne_app : ∀ x : ℝ, addOne x = x + 1 := fun _ => rfl
    let M2 : Equiv.Perm ℝ := T0Equiv⁻¹
    have hM2_mem : M2 ∈ monksGroupG := inv_mem hT0
    have hM2_app : ∀ x : ℝ, M2 x = 2 * x := fun _ => rfl
    let M3 : Equiv.Perm ℝ := addOne⁻¹ * (T0Equiv⁻¹ * T1Equiv)
    have hM3_mem : M3 ∈ monksGroupG := mul_mem (inv_mem haddOne_mem) (mul_mem (inv_mem hT0) hT1)
    have hM3_app : ∀ x : ℝ, M3 x = 3 * x := by
      intro x
      change ((T0Equiv⁻¹ * T1Equiv) x) - 1 = 3 * x
      simp [T0Equiv, T1Equiv]; ring
    have hM2_zpow : ∀ (e : ℤ) (x : ℝ), (M2 ^ e) x = (2 : ℝ) ^ e * x := by
      intro e
      induction e using Int.induction_on with
      | zero => intro x; simp
      | succ e ih =>
        intro x
        rw [zpow_add_one, Equiv.Perm.mul_apply, hM2_app, ih, zpow_add_one₀ (by norm_num)]
        ring
      | pred e ih =>
        intro x
        rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        have hsym : M2.symm x = x / 2 := rfl
        rw [hsym, ih, zpow_sub_one₀ (by norm_num)]
        ring
    have hM3_zpow : ∀ (e : ℤ) (x : ℝ), (M3 ^ e) x = (3 : ℝ) ^ e * x := by
      intro e
      induction e using Int.induction_on with
      | zero => intro x; simp
      | succ e ih =>
        intro x
        rw [zpow_add_one, Equiv.Perm.mul_apply, hM3_app, ih, zpow_add_one₀ (by norm_num)]
        ring
      | pred e ih =>
        intro x
        rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        have hsym : M3.symm x = x / 3 := by
          apply M3.symm_apply_eq.mpr
          rw [hM3_app]; ring
        rw [hsym, ih, zpow_sub_one₀ (by norm_num)]
        ring
    let unitShift : Equiv.Perm ℝ := (M2 ^ (-(i : ℤ)) * M3 ^ (-(j : ℤ))) * addOne *
        (M2 ^ (-(i : ℤ)) * M3 ^ (-(j : ℤ)))⁻¹
    have hunit_mem : unitShift ∈ monksGroupG := by
      have hc : M2 ^ (-(i : ℤ)) * M3 ^ (-(j : ℤ)) ∈ monksGroupG :=
        mul_mem (zpow_mem hM2_mem _) (zpow_mem hM3_mem _)
      exact mul_mem (mul_mem hc haddOne_mem) (inv_mem hc)
    have hunit_app : ∀ x : ℝ, unitShift x = x + 1 / ((2 : ℝ) ^ i * (3 : ℝ) ^ j) := by
      intro x
      simp only [unitShift, Equiv.Perm.mul_apply]
      have hinv : ((M2 ^ (-(i : ℤ)) * M3 ^ (-(j : ℤ)))⁻¹) x =
          (2 : ℝ) ^ i * (3 : ℝ) ^ j * x := by
        rw [Equiv.Perm.inv_eq_iff_eq]
        change x = (M2 ^ (-(i : ℤ))) ((M3 ^ (-(j : ℤ))) ((2 : ℝ) ^ i * (3 : ℝ) ^ j * x))
        rw [hM3_zpow, hM2_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        field_simp
      rw [hinv, haddOne_app, hM3_zpow, hM2_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp
    have hshift_zpow : ∀ (e : ℤ) (x : ℝ),
        (unitShift ^ e) x = x + (e : ℝ) / ((2 : ℝ) ^ i * (3 : ℝ) ^ j) := by
      intro e
      induction e using Int.induction_on with
      | zero => intro x; simp
      | succ e ih =>
        intro x
        rw [zpow_add_one, Equiv.Perm.mul_apply, hunit_app, ih]
        push_cast; ring
      | pred e ih =>
        intro x
        rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        have hsym : unitShift.symm x = x - 1 / ((2 : ℝ) ^ i * (3 : ℝ) ^ j) := by
          apply unitShift.symm_apply_eq.mpr
          rw [hunit_app]; ring
        rw [hsym, ih]
        push_cast; ring
    have heq : h = (unitShift ^ k) * (M2 ^ n * M3 ^ m) := by
      ext x
      rw [hh x, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hM3_zpow, hM2_zpow, hshift_zpow]
      ring
    rw [heq]
    exact mul_mem (zpow_mem hunit_mem k) (mul_mem (zpow_mem hM2_mem n) (zpow_mem hM3_mem m))

/-- Helper sum `∑_{i=1}^{t.length} 2^{t_i} τ^i` for Bernstein's 2-adic Lemma 2.7. -/
def bernsteinSum (τ : ℕ) (t : List ℕ) : ℤ :=
  (t.zipIdx.map fun (e, i) => (2 : ℤ) ^ e * (τ : ℤ) ^ (i + 1)).sum

private theorem bernsteinSum_cons (τ e : ℕ) (t : List ℕ) :
    bernsteinSum τ (e :: t) =
      (2 : ℤ) ^ e * (τ : ℤ) + (τ : ℤ) * bernsteinSum τ t := by
  unfold bernsteinSum
  rw [List.zipIdx_cons, List.map_cons, List.sum_cons]
  simp only [Nat.zero_add, pow_one]
  congr 1
  have hmap : ∀ (k : ℕ) (xs : List ℕ),
      ((xs.zipIdx k).map fun (u, i) => (2 : ℤ) ^ u * (τ : ℤ) ^ (i + 1)).sum =
        (τ : ℤ) ^ k * ((xs.zipIdx.map fun (u, i) => (2 : ℤ) ^ u * (τ : ℤ) ^ (i + 1)).sum) := by
    intro k xs
    induction xs generalizing k with
    | nil => simp
    | cons x xs ih =>
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (k + 1)]
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih 1]
      simp only [Nat.zero_add, pow_one]
      rw [pow_succ']
      ring
  simpa using hmap 1 t

private theorem bernsteinSum_map_succ (τ : ℕ) (s : List ℕ) :
    bernsteinSum τ (s.map (· + 1)) = 2 * bernsteinSum τ s := by
  induction s with
  | nil => simp [bernsteinSum]
  | cons x xs ih =>
    rw [List.map_cons, bernsteinSum_cons, bernsteinSum_cons, ih, pow_succ']
    ring

/-- **Monks Lemma 2.7** (`monks2006`, Bernstein 1994):
For every `n ∈ ℕ`, odd `τ ∈ ℕ`, and `a ∈ ℤ`, there exists a strictly increasing sequence
`t₁ < t₂ < ... < t_h < n` such that `∑_{i=1}^h 2^{t_i} τ^i ≡ a [ZMOD 2^n]`. -/
theorem monks_lemma_2_7 (n τ : ℕ) (hτ : τ % 2 = 1) (a : ℤ) :
    ∃ t : List ℕ, t.Pairwise (· < ·) ∧ (∀ x ∈ t, x < n) ∧
      bernsteinSum τ t ≡ a [ZMOD (2 ^ n : ℤ)] := by
  induction n generalizing a with
  | zero =>
    refine ⟨[], List.Pairwise.nil, by simp, ?_⟩
    simp [bernsteinSum, Int.ModEq]
  | succ n ih =>
    by_cases ha : a % 2 = 0
    · obtain ⟨a', ha'⟩ := Int.dvd_of_emod_eq_zero ha
      obtain ⟨s, hs_sort, hs_lt, hs_eq⟩ := ih a'
      refine ⟨s.map (· + 1), ?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        exact hs_sort.imp (fun h => by omega)
      · intro x hx
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
        exact Nat.succ_lt_succ (hs_lt u hu)
      · rw [bernsteinSum_map_succ, ha', Int.ModEq, pow_succ',
          Int.mul_emod_mul_of_pos _ _ (by decide),
          Int.mul_emod_mul_of_pos _ _ (by decide)]
        congr 1
    · have hsub_even : (a - (τ : ℤ)) % 2 = 0 := by omega
      obtain ⟨a', ha'⟩ := Int.dvd_of_emod_eq_zero hsub_even
      have hcop : IsCoprime (τ : ℤ) ((2 : ℤ) ^ n) := by
        have hτ2 : Nat.Coprime τ 2 :=
          Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
        exact (Nat.isCoprime_iff_coprime).2 (Nat.Coprime.pow_right n hτ2)
      obtain ⟨u, v, hu_eq⟩ := hcop
      have htau_inv : (τ : ℤ) * (u * a') ≡ a' [ZMOD (2 ^ n : ℤ)] := by
        rw [Int.ModEq]
        have : (τ : ℤ) * (u * a') = a' + (u * (τ : ℤ) - 1) * a' := by ring
        have hdvd : (2 : ℤ) ^ n ∣ u * (τ : ℤ) - 1 := by
          have h1 : u * (τ : ℤ) - 1 = -(v * (2 : ℤ) ^ n) := by linarith
          rw [h1]
          exact dvd_neg.mpr (dvd_mul_left _ _)
        obtain ⟨q, hq⟩ := hdvd
        have heq : (τ : ℤ) * (u * a') = a' + (q * a') * (2 : ℤ) ^ n := by
          rw [this, hq]; ring
        rw [heq, Int.add_mul_emod_self_right]
      obtain ⟨s, hs_sort, hs_lt, hs_eq⟩ := ih (u * a')
      refine ⟨0 :: s.map (· + 1), ?_, ?_, ?_⟩
      · constructor
        · intro x hx
          rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
          omega
        · rw [List.pairwise_map]
          exact hs_sort.imp (fun h => by omega)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · rcases List.mem_map.mp hx' with ⟨y, hy, rfl⟩
          exact Nat.succ_lt_succ (hs_lt y hy)
      · rw [bernsteinSum_cons, pow_zero, one_mul, bernsteinSum_map_succ]
        have htb : (τ : ℤ) * bernsteinSum τ s ≡ a' [ZMOD (2 ^ n : ℤ)] :=
          (hs_eq.mul_left (τ : ℤ)).trans htau_inv
        have h1 : 2 * ((τ : ℤ) * bernsteinSum τ s) ≡ 2 * a' [ZMOD (2 ^ (n + 1) : ℤ)] := by
          rw [Int.ModEq, pow_succ', Int.mul_emod_mul_of_pos _ _ (by decide),
            Int.mul_emod_mul_of_pos _ _ (by decide)]
          congr 1
        have h2 : (τ : ℤ) + (τ : ℤ) * (2 * bernsteinSum τ s) ≡ (τ : ℤ) + 2 * a' [ZMOD (2 ^ (n + 1) : ℤ)] := by
          have hadd := Int.ModEq.add_left (τ : ℤ) h1
          simpa [mul_assoc, mul_left_comm, mul_comm] using hadd
        have ha_eq : (τ : ℤ) + 2 * a' = a := by linarith
        simpa [ha_eq] using h2

/-! ## 4. Monks Section 3: Permutation Groups `G_b` and Congruence Lemmas (3.1–3.8) -/

section ModB

variable (b : ℕ) [NeZero b]

/-- Multiplication by `2` as a unit in `ZMod b` when `Nat.Coprime b 6`. -/
private def unit2 (hb : Nat.Coprime b 6) : (ZMod b)ˣ :=
  ZMod.unitOfCoprime 2 (Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hb))

/-- Multiplication by `3` as a unit in `ZMod b` when `Nat.Coprime b 6`. -/
private def unit3 (hb : Nat.Coprime b 6) : (ZMod b)ˣ :=
  ZMod.unitOfCoprime 3 (Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hb))

omit [NeZero b] in
private theorem unit2_val (hb : Nat.Coprime b 6) : ((unit2 b hb : (ZMod b)ˣ) : ZMod b) = 2 :=
  rfl

omit [NeZero b] in
private theorem unit3_val (hb : Nat.Coprime b 6) : ((unit3 b hb : (ZMod b)ˣ) : ZMod b) = 3 :=
  rfl

/-- Permutation `T₀(x) = 2⁻¹ x` on `ZMod b`. -/
def T0Mod (hb : Nat.Coprime b 6) : Equiv.Perm (ZMod b) where
  toFun x := ((unit2 b hb)⁻¹ : (ZMod b)ˣ) * x
  invFun x := 2 * x
  left_inv x := by
    change 2 * (((unit2 b hb)⁻¹ : (ZMod b)ˣ) * x) = x
    rw [← unit2_val b hb, ← mul_assoc, ← Units.val_mul]
    simp
  right_inv x := by
    change ((unit2 b hb)⁻¹ : (ZMod b)ˣ) * (2 * x) = x
    rw [← unit2_val b hb, ← mul_assoc, ← Units.val_mul]
    simp

/-- Permutation `T₁(x) = 2⁻¹ (3x + 1)` on `ZMod b`. -/
def T1Mod (hb : Nat.Coprime b 6) : Equiv.Perm (ZMod b) where
  toFun x := ((unit2 b hb)⁻¹ : (ZMod b)ˣ) * (3 * x + 1)
  invFun x := ((unit3 b hb)⁻¹ : (ZMod b)ˣ) * (2 * x - 1)
  left_inv x := by
    change ((unit3 b hb)⁻¹ : (ZMod b)ˣ) * (2 * (((unit2 b hb)⁻¹ : (ZMod b)ˣ) * (3 * x + 1)) - 1) = x
    have h2 : (2 : ZMod b) * (((unit2 b hb)⁻¹ : (ZMod b)ˣ) * (3 * x + 1)) = 3 * x + 1 := by
      rw [← unit2_val b hb, ← mul_assoc, ← Units.val_mul]
      simp
    rw [h2]
    have hsub : 3 * x + 1 - 1 = 3 * x := by ring
    rw [hsub, ← unit3_val b hb, ← mul_assoc, ← Units.val_mul]
    simp
  right_inv x := by
    change ((unit2 b hb)⁻¹ : (ZMod b)ˣ) * (3 * (((unit3 b hb)⁻¹ : (ZMod b)ˣ) * (2 * x - 1)) + 1) = x
    have h3 : (3 : ZMod b) * (((unit3 b hb)⁻¹ : (ZMod b)ˣ) * (2 * x - 1)) = 2 * x - 1 := by
      rw [← unit3_val b hb, ← mul_assoc, ← Units.val_mul]
      simp
    rw [h3]
    have hadd : 2 * x - 1 + 1 = 2 * x := by ring
    rw [hadd, ← unit2_val b hb, ← mul_assoc, ← Units.val_mul]
    simp

/-- The finite permutation group `G_b ≤ Equiv.Perm (ZMod b)` generated by `T₀` and `T₁`. -/
def monksGroupGb (hb : Nat.Coprime b 6) : Subgroup (Equiv.Perm (ZMod b)) :=
  Subgroup.closure ({T0Mod b hb, T1Mod b hb} : Set (Equiv.Perm (ZMod b)))

/-- **Monks Lemma 3.1** (`monks2006`):
For `gcd(b, 6) = 1`, `G_b = { h | h(x) = 2^n 3^m x + k for n, m ∈ ℤ, k : ZMod b }`. -/
theorem monks_lemma_3_1 (hb : Nat.Coprime b 6) (h : Equiv.Perm (ZMod b)) :
    h ∈ monksGroupGb b hb ↔
      ∃ (n m : ℤ) (k : ZMod b), ∀ x : ZMod b,
        h x = ((unit2 b hb ^ n : (ZMod b)ˣ) : ZMod b) *
          ((unit3 b hb ^ m : (ZMod b)ˣ) : ZMod b) * x + k := by
  constructor
  · intro hh
    refine Subgroup.closure_induction
      (p := fun g _ => ∃ (n m : ℤ) (k : ZMod b), ∀ x : ZMod b,
        g x = ((unit2 b hb ^ n : (ZMod b)ˣ) : ZMod b) *
          ((unit3 b hb ^ m : (ZMod b)ˣ) : ZMod b) * x + k)
      ?_ ?_ ?_ ?_ hh
    · rintro g (rfl | rfl)
      · refine ⟨-1, 0, 0, fun x => ?_⟩
        simp [T0Mod]
      · refine ⟨-1, 1, ((unit2 b hb)⁻¹ : (ZMod b)ˣ), fun x => ?_⟩
        simp only [T1Mod, Equiv.coe_fn_mk, zpow_neg, zpow_one, unit3_val]
        ring
    · refine ⟨0, 0, 0, fun x => ?_⟩
      simp
    · rintro g₁ g₂ _ _ ⟨n₁, m₁, k₁, hg₁⟩ ⟨n₂, m₂, k₂, hg₂⟩
      refine ⟨n₁ + n₂, m₁ + m₂,
        ((unit2 b hb ^ n₁ : (ZMod b)ˣ) : ZMod b) *
          ((unit3 b hb ^ m₁ : (ZMod b)ˣ) : ZMod b) * k₂ + k₁, fun x => ?_⟩
      change g₁ (g₂ x) = _
      rw [hg₂ x, hg₁, zpow_add, zpow_add]
      push_cast
      ring
    · rintro g _ ⟨n, m, k, hg⟩
      refine ⟨-n, -m, -(((unit2 b hb ^ (-n) : (ZMod b)ˣ) : ZMod b) *
        ((unit3 b hb ^ (-m) : (ZMod b)ˣ) : ZMod b) * k), fun x => ?_⟩
      have hinv : g (g⁻¹ x) = x := by simp
      rw [hg (g⁻¹ x)] at hinv
      have hcalc : ((unit2 b hb ^ (-n) : (ZMod b)ˣ) : ZMod b) *
          ((unit3 b hb ^ (-m) : (ZMod b)ˣ) : ZMod b) *
          (((unit2 b hb ^ n : (ZMod b)ˣ) : ZMod b) *
            ((unit3 b hb ^ m : (ZMod b)ˣ) : ZMod b) * g⁻¹ x + k) = g⁻¹ x +
          ((unit2 b hb ^ (-n) : (ZMod b)ˣ) : ZMod b) *
            ((unit3 b hb ^ (-m) : (ZMod b)ˣ) : ZMod b) * k := by
        have h2 : ((unit2 b hb ^ (-n) : (ZMod b)ˣ) : ZMod b) *
            ((unit2 b hb ^ n : (ZMod b)ˣ) : ZMod b) = 1 := by
          rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
        have h3 : ((unit3 b hb ^ (-m) : (ZMod b)ˣ) : ZMod b) *
            ((unit3 b hb ^ m : (ZMod b)ˣ) : ZMod b) = 1 := by
          rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
        calc _ = (((unit2 b hb ^ (-n) : (ZMod b)ˣ) : ZMod b) *
              ((unit2 b hb ^ n : (ZMod b)ˣ) : ZMod b)) *
            (((unit3 b hb ^ (-m) : (ZMod b)ˣ) : ZMod b) *
              ((unit3 b hb ^ m : (ZMod b)ˣ) : ZMod b)) * g⁻¹ x +
            ((unit2 b hb ^ (-n) : (ZMod b)ˣ) : ZMod b) *
              ((unit3 b hb ^ (-m) : (ZMod b)ˣ) : ZMod b) * k := by ring
          _ = g⁻¹ x + _ := by rw [h2, h3]; ring
      rw [hinv] at hcalc
      linear_combination -hcalc
  · rintro ⟨n, m, k, hh⟩
    have hT0 : T0Mod b hb ∈ monksGroupGb b hb := Subgroup.subset_closure (by simp)
    have hT1 : T1Mod b hb ∈ monksGroupGb b hb := Subgroup.subset_closure (by simp)
    let τ : Equiv.Perm (ZMod b) := (T1Mod b hb * (T0Mod b hb)⁻¹)⁻¹ * ((T0Mod b hb)⁻¹ * T1Mod b hb)
    have hτ_mem : τ ∈ monksGroupGb b hb :=
      mul_mem (inv_mem (mul_mem hT1 (inv_mem hT0))) (mul_mem (inv_mem hT0) hT1)
    have h0inv : ∀ y : ZMod b, (T0Mod b hb)⁻¹ y = 2 * y := fun _ => rfl
    have h2_u2inv : (2 : ZMod b) * ((unit2 b hb)⁻¹ : (ZMod b)ˣ) = 1 := by
      rw [← unit2_val b hb, ← Units.val_mul]; simp
    have h3_u3inv : (3 : ZMod b) * ((unit3 b hb)⁻¹ : (ZMod b)ˣ) = 1 := by
      rw [← unit3_val b hb, ← Units.val_mul]; simp
    have hτ_app : ∀ x : ZMod b,
        τ x = x + ((unit2 b hb)⁻¹ : (ZMod b)ˣ) * ((unit3 b hb)⁻¹ : (ZMod b)ˣ) := by
      intro x
      change (T1Mod b hb * (T0Mod b hb)⁻¹)⁻¹ (((T0Mod b hb)⁻¹ * T1Mod b hb) x) = _
      apply (T1Mod b hb * (T0Mod b hb)⁻¹).symm_apply_eq.mpr
      change (T0Mod b hb)⁻¹ (T1Mod b hb x) =
        T1Mod b hb ((T0Mod b hb)⁻¹ (x + ((unit2 b hb)⁻¹ : (ZMod b)ˣ) * ((unit3 b hb)⁻¹ : (ZMod b)ˣ)))
      rw [h0inv, h0inv]
      simp only [T1Mod, Equiv.coe_fn_mk]
      have h2m : (2 : ZMod b) * (((unit2 b hb)⁻¹ : (ZMod b)ˣ) * (3 * x + 1)) = 3 * x + 1 := by
        rw [← mul_assoc, h2_u2inv, one_mul]
      rw [h2m]
      have hprod : 3 * (2 * (x + ((unit2 b hb)⁻¹ : (ZMod b)ˣ) * ((unit3 b hb)⁻¹ : (ZMod b)ˣ))) + 1 =
          2 * (3 * x + 1) := by
        have h3u : (3 : ZMod b) * (((unit2 b hb)⁻¹ : (ZMod b)ˣ) * ((unit3 b hb)⁻¹ : (ZMod b)ˣ)) =
            ((unit2 b hb)⁻¹ : (ZMod b)ˣ) := by
          calc (3 : ZMod b) * (((unit2 b hb)⁻¹ : (ZMod b)ˣ) * ((unit3 b hb)⁻¹ : (ZMod b)ˣ))
              = (3 * ((unit3 b hb)⁻¹ : (ZMod b)ˣ)) * ((unit2 b hb)⁻¹ : (ZMod b)ˣ) := by ring
            _ = ((unit2 b hb)⁻¹ : (ZMod b)ˣ) := by rw [h3_u3inv, one_mul]
        calc 3 * (2 * (x + ((unit2 b hb)⁻¹ : (ZMod b)ˣ) * ((unit3 b hb)⁻¹ : (ZMod b)ˣ))) + 1
            = 6 * x + 2 * ((3 : ZMod b) * (((unit2 b hb)⁻¹ : (ZMod b)ˣ) *
                ((unit3 b hb)⁻¹ : (ZMod b)ˣ))) + 1 := by ring
          _ = 6 * x + 2 * ((unit2 b hb)⁻¹ : (ZMod b)ˣ) + 1 := by rw [h3u]
          _ = 6 * x + 1 + 1 := by rw [h2_u2inv]
          _ = 2 * (3 * x + 1) := by ring
      rw [hprod, ← mul_assoc, ← unit2_val b hb, ← Units.val_mul]
      simp
    let addOne : Equiv.Perm (ZMod b) :=
      { toFun := fun x => x + 1
        invFun := fun x => x - 1
        left_inv := fun x => by ring
        right_inv := fun x => by ring }
    have haddOne_eq : addOne = τ ^ (6 : ℕ) := by
      ext x
      have hp : ∀ r : ℕ, (τ ^ r) x =
          x + (r : ZMod b) * (((unit2 b hb)⁻¹ : (ZMod b)ˣ) * ((unit3 b hb)⁻¹ : (ZMod b)ˣ)) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, hτ_app]
          push_cast; ring
      have h6 : (6 : ZMod b) * (((unit2 b hb)⁻¹ : (ZMod b)ˣ) * ((unit3 b hb)⁻¹ : (ZMod b)ˣ)) = 1 := by
        calc (6 : ZMod b) * (((unit2 b hb)⁻¹ : (ZMod b)ˣ) * ((unit3 b hb)⁻¹ : (ZMod b)ˣ))
            = (2 * ((unit2 b hb)⁻¹ : (ZMod b)ˣ)) * (3 * ((unit3 b hb)⁻¹ : (ZMod b)ˣ)) := by ring
          _ = 1 := by rw [h2_u2inv, h3_u3inv, one_mul]
      change x + 1 = (τ ^ 6) x
      simpa [h6] using (hp 6).symm
    have haddOne_mem : addOne ∈ monksGroupGb b hb := haddOne_eq ▸ pow_mem hτ_mem 6
    have haddOne_app : ∀ x : ZMod b, addOne x = x + 1 := fun _ => rfl
    let M2 : Equiv.Perm (ZMod b) := (T0Mod b hb)⁻¹
    have hM2_mem : M2 ∈ monksGroupGb b hb := inv_mem hT0
    have hM2_app : ∀ x : ZMod b, M2 x = ((unit2 b hb : (ZMod b)ˣ) : ZMod b) * x := fun x => by
      rw [unit2_val]; exact h0inv x
    let M3 : Equiv.Perm (ZMod b) := addOne⁻¹ * ((T0Mod b hb)⁻¹ * T1Mod b hb)
    have hM3_mem : M3 ∈ monksGroupGb b hb := mul_mem (inv_mem haddOne_mem) (mul_mem (inv_mem hT0) hT1)
    have hM3_app : ∀ x : ZMod b, M3 x = ((unit3 b hb : (ZMod b)ˣ) : ZMod b) * x := by
      intro x
      change (2 : ZMod b) * (((unit2 b hb)⁻¹ : (ZMod b)ˣ) * (3 * x + 1)) - 1 =
        ((unit3 b hb : (ZMod b)ˣ) : ZMod b) * x
      rw [← mul_assoc, h2_u2inv, one_mul, unit3_val]
      ring
    have hM2_zpow : ∀ (e : ℤ) (x : ZMod b),
        (M2 ^ e) x = ((unit2 b hb ^ e : (ZMod b)ˣ) : ZMod b) * x := by
      intro e
      induction e using Int.induction_on with
      | zero => intro x; simp
      | succ e ih =>
        intro x
        rw [zpow_add_one, Equiv.Perm.mul_apply, hM2_app, ih, zpow_add_one, Units.val_mul]
        ring
      | pred e ih =>
        intro x
        rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        have hsym : M2.symm x = ((unit2 b hb)⁻¹ : (ZMod b)ˣ) * x := by
          apply M2.symm_apply_eq.mpr
          rw [hM2_app, ← mul_assoc, ← Units.val_mul]
          simp
        rw [hsym, ih, zpow_sub_one, Units.val_mul]
        ring
    have hM3_zpow : ∀ (e : ℤ) (x : ZMod b),
        (M3 ^ e) x = ((unit3 b hb ^ e : (ZMod b)ˣ) : ZMod b) * x := by
      intro e
      induction e using Int.induction_on with
      | zero => intro x; simp
      | succ e ih =>
        intro x
        rw [zpow_add_one, Equiv.Perm.mul_apply, hM3_app, ih, zpow_add_one, Units.val_mul]
        ring
      | pred e ih =>
        intro x
        rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        have hsym : M3.symm x = ((unit3 b hb)⁻¹ : (ZMod b)ˣ) * x := by
          apply M3.symm_apply_eq.mpr
          rw [hM3_app, ← mul_assoc, ← Units.val_mul]
          simp
        rw [hsym, ih, zpow_sub_one, Units.val_mul]
        ring
    have hadd_nat : ∀ (r : ℕ) (x : ZMod b), (addOne ^ r) x = x + (r : ZMod b) := by
      intro r
      induction r with
      | zero => intro x; simp
      | succ r ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, ih, haddOne_app]
        push_cast; ring
    have heq : h = (addOne ^ k.val) * (M2 ^ n * M3 ^ m) := by
      ext x
      rw [hh x, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hM3_zpow, hM2_zpow, hadd_nat,
        ZMod.natCast_zmod_val]
      ring
    rw [heq]
    exact mul_mem (pow_mem haddOne_mem _) (mul_mem (zpow_mem hM2_mem _) (zpow_mem hM3_mem _))

end ModB

/-- **Monks Lemma 3.2** (`monks2006`):
For every `x ≥ 1`, there exists `k ∈ ℕ` such that `T^k(x) ≢ 0 [MOD 3]`. -/
theorem monks_lemma_3_2 : ∀ x : ℕ, 1 ≤ x → ∃ k : ℕ, (shortcutT^[k] x) % 3 ≠ 0 := by
  intro x
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → ∃ k : ℕ, (shortcutT^[k] m) % 3 ≠ 0) x ?_
  intro m ih hm
  by_cases hm3 : m % 3 ≠ 0
  · exact ⟨0, by simpa using hm3⟩
  · by_cases hpar : m % 2 = 0
    · have hlt : m / 2 < m := Nat.div_lt_self hm (by decide)
      have hm2 : 1 ≤ m / 2 := by omega
      obtain ⟨k, hk⟩ := ih (m / 2) hlt hm2
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, shortcutT_even hpar]
      exact hk
    · have hodd : m % 2 = 1 := by omega
      refine ⟨1, ?_⟩
      rw [Function.iterate_one, shortcutT_odd hodd]
      omega

/-- **Monks Lemma 3.3** (`monks2006`):
For any `s ∈ 𝓕`, there exists `q₀ ∈ ℕ` with `3 ∤ q₀` such that for all `q ≥ 1`,
`s ∈ ℰ(q) ↔ q ≡ q₀ [MOD 3^{l(s)}]`. -/
theorem monks_lemma_3_3 (s : FeasibleVec) :
    ∃ q₀ : ℕ, q₀ % 3 ≠ 0 ∧ ∀ q : ℕ, 1 ≤ q → (IsAdmissible s q ↔ q % 3 ^ s.length = q₀ % 3 ^ s.length) := by
  by_cases hl : s.length = 0
  · refine ⟨1, by decide, fun q hq => ?_⟩
    rw [hl, pow_zero, Nat.mod_one, Nat.mod_one]
    simp only [iff_true]
    rcases s with ⟨h, tail⟩
    cases tail with
    | nil => exact ⟨2 ^ h * q, Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hq, by simp [backTrace]⟩
    | cons _ _ => simp [FeasibleVec.length] at hl
  · have hl_pos : 1 ≤ s.length := by omega
    have hcop : Nat.Coprime 2 (3 ^ s.length) := Nat.Coprime.pow_right s.length (by decide)
    have hcop_int : IsCoprime (2 : ℤ) ((3 : ℤ) ^ s.length) := (Nat.isCoprime_iff_coprime).2 hcop
    obtain ⟨tZ, vZ, htZ⟩ := hcop_int
    set t : ℕ := Int.toNat (tZ % 3 ^ s.length)
    have ht_eq : (2 * t) % 3 ^ s.length = 1 % 3 ^ s.length := by
      have hmod : (2 : ℤ) * (t : ℤ) ≡ 1 [ZMOD (3 ^ s.length : ℤ)] := by
        have h0le : 0 ≤ tZ % (3 ^ s.length : ℤ) := Int.emod_nonneg tZ (by positivity)
        have htn : (t : ℤ) = tZ % (3 ^ s.length : ℤ) := Int.toNat_of_nonneg h0le
        rw [htn]
        have h1 : (2 : ℤ) * (tZ % (3 ^ s.length : ℤ)) ≡ 2 * tZ [ZMOD (3 ^ s.length : ℤ)] :=
          (Int.mod_modEq tZ _).mul_left 2
        have h2 : (2 : ℤ) * tZ ≡ 1 [ZMOD (3 ^ s.length : ℤ)] := by
          rw [Int.ModEq]
          have hsub : (2 : ℤ) * tZ = 1 + (-vZ) * (3 : ℤ) ^ s.length := by linarith
          rw [hsub, Int.add_mul_emod_self_right]
        exact h1.trans h2
      exact_mod_cast hmod
    have ht3 : t % 3 ≠ 0 := by
      intro h3t
      have h3dvd : 3 ∣ 3 ^ s.length := dvd_pow_self 3 (by omega)
      have hmod3 : (2 * t) % 3 = 1 % 3 := by
        have h1 : (2 * t) % 3 ^ s.length % 3 = 1 % 3 ^ s.length % 3 := congrArg (· % 3) ht_eq
        simpa [Nat.mod_mod_of_dvd _ h3dvd] using h1
      omega
    set w : ℕ := remW s
    have hw3 : w % 3 ≠ 0 := remW_not_dvd_three s hl_pos
    set q₀ : ℕ := t ^ s.norm * w
    have hq₀3 : q₀ % 3 ≠ 0 := by
      intro h3q
      have h3dvd : 3 ∣ t ^ s.norm * w := Nat.dvd_of_mod_eq_zero h3q
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3dvd with h3pow | h3w
      · exact ht3 (Nat.mod_eq_zero_of_dvd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3pow))
      · exact hw3 (Nat.mod_eq_zero_of_dvd h3w)
    refine ⟨q₀, hq₀3, fun q hq => ?_⟩
    have h2t_mul : (2 ^ s.norm * t ^ s.norm) % 3 ^ s.length = 1 % 3 ^ s.length := by
      have hmul : 2 ^ s.norm * t ^ s.norm = (2 * t) ^ s.norm := by ring
      rw [hmul, Nat.pow_mod, ht_eq, ← Nat.pow_mod, one_pow]
    constructor
    · rintro ⟨a, _, haeq⟩
      have hid := three_pow_mul_backTrace s (q : ℚ)
      rw [haeq] at hid
      have hZ : (3 : ℤ) ^ s.length * (a : ℤ) = (2 : ℤ) ^ s.norm * (q : ℤ) - (w : ℤ) := by
        exact_mod_cast hid
      have hcong : (2 ^ s.norm * q : ℤ) ≡ (w : ℤ) [ZMOD (3 ^ s.length : ℤ)] := by
        rw [Int.ModEq]
        have : (2 : ℤ) ^ s.norm * (q : ℤ) = (w : ℤ) + (a : ℤ) * (3 : ℤ) ^ s.length := by linarith
        rw [this, Int.add_mul_emod_self_right]
      have hcong2 : (t : ℤ) ^ s.norm * ((2 : ℤ) ^ s.norm * (q : ℤ)) ≡
          (t : ℤ) ^ s.norm * (w : ℤ) [ZMOD (3 ^ s.length : ℤ)] := hcong.mul_left _
      have h1 : ((t : ℤ) ^ s.norm * ((2 : ℤ) ^ s.norm * (q : ℤ))) ≡ (q : ℤ) [ZMOD (3 ^ s.length : ℤ)] := by
        have hmul : (t : ℤ) ^ s.norm * ((2 : ℤ) ^ s.norm * (q : ℤ)) =
            ((2 * t : ℕ) : ℤ) ^ s.norm * (q : ℤ) := by push_cast; ring
        rw [hmul]
        have ht1 : (((2 * t : ℕ) : ℤ) ^ s.norm) ≡ 1 [ZMOD (3 ^ s.length : ℤ)] := by
          have hnat : (2 * t : ℕ) ≡ 1 [MOD 3 ^ s.length] := ht_eq
          have hpow := (Int.natCast_modEq_iff.mpr hnat).pow s.norm
          simpa using hpow
        simpa using ht1.mul_right (q : ℤ)
      have hqmod : (q : ℤ) ≡ (q₀ : ℤ) [ZMOD (3 ^ s.length : ℤ)] := h1.symm.trans hcong2
      exact_mod_cast hqmod
    · intro hmod
      have hcong : (q : ℤ) ≡ (q₀ : ℤ) [ZMOD (3 ^ s.length : ℤ)] := by exact_mod_cast hmod
      have hcong2 : (2 : ℤ) ^ s.norm * (q : ℤ) - (w : ℤ) ≡
          (2 : ℤ) ^ s.norm * (q₀ : ℤ) - (w : ℤ) [ZMOD (3 ^ s.length : ℤ)] :=
        (hcong.mul_left _).sub_right _
      have hzero : (2 : ℤ) ^ s.norm * (q₀ : ℤ) - (w : ℤ) ≡ 0 [ZMOD (3 ^ s.length : ℤ)] := by
        have hmul : (2 : ℤ) ^ s.norm * (q₀ : ℤ) =
            ((2 ^ s.norm * t ^ s.norm : ℕ) : ℤ) * (w : ℤ) := by
          dsimp [q₀]; ring
        rw [hmul]
        have h2tZ : ((2 ^ s.norm * t ^ s.norm : ℕ) : ℤ) ≡ 1 [ZMOD (3 ^ s.length : ℤ)] :=
          Int.natCast_modEq_iff.mpr h2t_mul
        have := (h2tZ.mul_right (w : ℤ)).sub_right (w : ℤ)
        simpa using this
      have hdvd : (3 : ℤ) ^ s.length ∣ (2 : ℤ) ^ s.norm * (q : ℤ) - (w : ℤ) :=
        Int.modEq_zero_iff_dvd.mp (hcong2.trans hzero)
      obtain ⟨aZ, haZ⟩ := hdvd
      have hid := three_pow_mul_backTrace s (q : ℚ)
      have haQ : (2 : ℚ) ^ s.norm * (q : ℚ) - (w : ℚ) = (3 : ℚ) ^ s.length * (aZ : ℚ) := by
        have : ((2 : ℤ) ^ s.norm * (q : ℤ) - (w : ℤ) : ℚ) = ((3 : ℤ) ^ s.length * aZ : ℚ) := by
          exact_mod_cast haZ
        push_cast at this ⊢
        exact this
      rw [haQ] at hid
      have h3ne : (3 : ℚ) ^ s.length ≠ 0 := by positivity
      have hbt_aZ : backTrace s (q : ℚ) = (aZ : ℚ) := mul_left_cancel₀ h3ne hid
      have ha_pos : 1 ≤ aZ := backTrace_int_pos_of_pos hq aZ hbt_aZ
      lift aZ to ℕ using (by omega) with a
      exact ⟨a, by exact_mod_cast ha_pos, hbt_aZ⟩

/-- Lifting the Exponent (LTE) for `2` modulo `3^m`:
`2^(2 * 3^(m-1)) ≡ 1 + c * 3^m [MOD 3^(m+1)]` with `3 ∤ c`. -/
private theorem two_pow_lte_three (m : ℕ) (hm : 1 ≤ m) :
    ∃ c : ℕ, c % 3 ≠ 0 ∧ (2 : ℤ) ^ (2 * 3 ^ (m - 1)) ≡ 1 + (c : ℤ) * 3 ^ m [ZMOD 3 ^ (m + 1)] := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨1, by decide, ?_⟩
      decide
    | succ m =>
      obtain ⟨c, hc3, hcong⟩ := ih (by omega)
      have hdiff : (3 : ℤ) ^ (m + 2) ∣ (2 : ℤ) ^ (2 * 3 ^ m) - (1 + (c : ℤ) * 3 ^ (m + 1)) :=
        Int.modEq_iff_dvd.mp hcong.symm
      obtain ⟨q, hq⟩ := hdiff
      rw [pow_succ' (3 : ℤ) (m + 1)] at hq
      have hx : (2 : ℤ) ^ (2 * 3 ^ m) = 1 + ((c : ℤ) + 3 * q) * 3 ^ (m + 1) := by linarith
      set d : ℤ := (c : ℤ) + 3 * q
      have hx3 : (2 : ℤ) ^ (2 * 3 ^ (m + 1)) = (1 + d * 3 ^ (m + 1)) ^ 3 := by
        have hexp : 2 * 3 ^ (m + 1) = (2 * 3 ^ m) * 3 := by rw [pow_succ]; ring
        rw [hexp, pow_mul, hx]
      have hexpand : (1 + d * 3 ^ (m + 1)) ^ 3 =
          1 + d * 3 ^ (m + 2) + (d ^ 2 * 3 ^ m + d ^ 3 * 3 ^ (2 * m)) * 3 ^ (m + 3) := by
        have h3m2 : (3 : ℤ) ^ (m + 2) = 3 * 3 ^ (m + 1) := by rw [pow_succ']
        have h32m2 : (3 : ℤ) ^ (m + 3) * (3 : ℤ) ^ m = 3 * (3 ^ (m + 1)) ^ 2 := by
          rw [← pow_add, ← pow_mul]; ring_nf
        have h33m3 : (3 : ℤ) ^ (m + 3) * (3 : ℤ) ^ (2 * m) = (3 ^ (m + 1)) ^ 3 := by
          rw [← pow_add, ← pow_mul]; ring_nf
        calc (1 + d * 3 ^ (m + 1)) ^ 3
            = 1 + d * (3 * 3 ^ (m + 1)) + d ^ 2 * (3 * (3 ^ (m + 1)) ^ 2) +
                d ^ 3 * (3 ^ (m + 1)) ^ 3 := by ring
          _ = 1 + d * 3 ^ (m + 2) + (d ^ 2 * 3 ^ m + d ^ 3 * 3 ^ (2 * m)) * 3 ^ (m + 3) := by
              rw [h3m2, ← h32m2, ← h33m3]; ring
      set c' : ℕ := Int.toNat (d % 3)
      have hc'3 : c' % 3 ≠ 0 := by
        have h0le : 0 ≤ d % 3 := Int.emod_nonneg d (by decide)
        have hc'Z : (c' : ℤ) = d % 3 := Int.toNat_of_nonneg h0le
        have hd3 : d % 3 ≠ 0 := by dsimp [d]; omega
        omega
      refine ⟨c', hc'3, ?_⟩
      have hd_eq : d = (c' : ℤ) + 3 * (d / 3) := by
        have h0le : 0 ≤ d % 3 := Int.emod_nonneg d (by decide)
        have hc'Z : (c' : ℤ) = d % 3 := Int.toNat_of_nonneg h0le
        have hdm := Int.mul_ediv_add_emod d 3
        linarith
      simp only [Nat.add_sub_cancel]
      rw [hx3, hexpand, Int.ModEq]
      have hrewrite : 1 + d * 3 ^ (m + 2) + (d ^ 2 * 3 ^ m + d ^ 3 * 3 ^ (2 * m)) * 3 ^ (m + 3) =
          (1 + (c' : ℤ) * 3 ^ (m + 2)) +
            ((d / 3) + (d ^ 2 * 3 ^ m + d ^ 3 * 3 ^ (2 * m))) * 3 ^ (m + 3) := by
        have h3m3 : (3 : ℤ) ^ (m + 3) = 3 * 3 ^ (m + 2) := by rw [pow_succ']
        calc 1 + d * 3 ^ (m + 2) + (d ^ 2 * 3 ^ m + d ^ 3 * 3 ^ (2 * m)) * 3 ^ (m + 3)
            = 1 + ((c' : ℤ) + 3 * (d / 3)) * 3 ^ (m + 2) +
                (d ^ 2 * 3 ^ m + d ^ 3 * 3 ^ (2 * m)) * 3 ^ (m + 3) := by rw [← hd_eq]
          _ = 1 + (c' : ℤ) * 3 ^ (m + 2) + (d / 3) * (3 * 3 ^ (m + 2)) +
                (d ^ 2 * 3 ^ m + d ^ 3 * 3 ^ (2 * m)) * 3 ^ (m + 3) := by ring
          _ = _ := by rw [← h3m3]; ring
      rw [hrewrite, Int.add_mul_emod_self_right]

/-- Primitive-root property of `2` modulo `3^m`: `orderOf (2 : (ZMod (3^m))ˣ) = 2 * 3^(m-1)`,
hence `2^k y ≡ q₀ [MOD 3^m]` has a solution `k ≥ 1` whenever `3 ∤ y` and `3 ∤ q₀`. -/
theorem two_primitive_root_three_pow (m : ℕ) (hm : 1 ≤ m) (y q₀ : ℕ)
    (hy : y % 3 ≠ 0) (hq : q₀ % 3 ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ k * y) % 3 ^ m = q₀ % 3 ^ m := by
  have hne : NeZero (3 ^ m) := ⟨by positivity⟩
  have hcop2 : Nat.Coprime 2 (3 ^ m) := Nat.Coprime.pow_right m (by decide)
  let u2 : (ZMod (3 ^ m))ˣ := ZMod.unitOfCoprime 2 hcop2
  have hu2_val : (u2 : ZMod (3 ^ m)) = 2 := rfl
  have hord_dvd_tot : orderOf u2 ∣ 2 * 3 ^ (m - 1) := by
    have hcard : Fintype.card (ZMod (3 ^ m))ˣ = (3 ^ m).totient :=
      ZMod.card_units_eq_totient (3 ^ m)
    have htot : (3 ^ m).totient = 2 * 3 ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      rw [hm1, Nat.totient_prime_pow Nat.prime_three (by omega)]
      simp; ring
    rw [← htot, ← hcard]
    exact orderOf_dvd_card
  have hord_pos : 0 < orderOf u2 := orderOf_pos u2
  have heven_ord : 2 ∣ orderOf u2 := by
    by_contra hnot2
    have hdiv : orderOf u2 ∣ 3 ^ (m - 1) := by
      have hcop : Nat.Coprime (orderOf u2) 2 := by
        rw [Nat.coprime_comm]
        exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.2 hnot2
      exact hcop.dvd_of_dvd_mul_left hord_dvd_tot
    have hpow1 : u2 ^ (3 ^ (m - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv
    have hval1 : (2 : ZMod (3 ^ m)) ^ (3 ^ (m - 1)) = 1 := by
      rw [← hu2_val, ← Units.val_pow_eq_pow_val, hpow1, Units.val_one]
    have hmod1 : (2 ^ (3 ^ (m - 1))) % 3 ^ m = 1 % 3 ^ m := by
      have h1 : ((2 ^ (3 ^ (m - 1)) : ℕ) : ZMod (3 ^ m)) = ((1 : ℕ) : ZMod (3 ^ m)) := by
        simpa using hval1
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    have h3dvd : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    have hmod3 : (2 ^ (3 ^ (m - 1))) % 3 = 1 := by
      have := congrArg (· % 3) hmod1
      simpa [Nat.mod_mod_of_dvd _ h3dvd] using this
    have hodd_exp : (3 ^ (m - 1)) % 2 = 1 := by
      clear hmod3 hmod1 hval1 hpow1 hdiv hnot2 hord_pos hord_dvd_tot
      induction (m - 1) with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    have hpow3 : (2 ^ (3 ^ (m - 1))) % 3 = 2 := by
      rw [← Nat.div_add_mod (3 ^ (m - 1)) 2, hodd_exp, pow_add, pow_mul]
      have h4 : (2 ^ 2 : ℕ) % 3 = 1 := by decide
      rw [Nat.mul_mod, Nat.pow_mod, h4]
      norm_num
    omega
  have hord_eq : orderOf u2 = 2 * 3 ^ (m - 1) := by
    by_contra hne'
    have hlt : orderOf u2 < 2 * 3 ^ (m - 1) := lt_of_le_of_ne (Nat.le_of_dvd (by positivity) hord_dvd_tot) hne'
    rcases heven_ord with ⟨r, hr⟩
    have hr_dvd : r ∣ 3 ^ (m - 1) := by
      rw [hr] at hord_dvd_tot
      exact Nat.dvd_of_mul_dvd_mul_left (by decide) hord_dvd_tot
    have hr_lt : r < 3 ^ (m - 1) := by omega
    obtain ⟨k, hk_lt, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hr_dvd
    have hk_le : k ≤ m - 2 := by
      have : k ≤ m - 1 := hk_lt
      by_cases heqk : k = m - 1
      · subst heqk; omega
      · omega
    have hm2 : 2 ≤ m := by
      by_contra hm_lt
      have hm1 : m = 1 := by omega
      subst hm1
      rw [pow_zero] at hr_lt
      have : r = 0 := by omega
      rw [this] at hr
      omega
    have hr_dvd_prev : r ∣ 3 ^ (m - 2) := by
      rw [hr_eq]
      exact Nat.pow_dvd_pow 3 hk_le
    have hord_dvd_prev : orderOf u2 ∣ 2 * 3 ^ (m - 2) := by
      rw [hr]
      exact Nat.mul_dvd_mul_left 2 hr_dvd_prev
    have hpow1 : u2 ^ (2 * 3 ^ (m - 2)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_prev
    have hval1 : (2 : ZMod (3 ^ m)) ^ (2 * 3 ^ (m - 2)) = 1 := by
      rw [← hu2_val, ← Units.val_pow_eq_pow_val, hpow1, Units.val_one]
    have hmod1 : (2 : ℤ) ^ (2 * 3 ^ (m - 2)) ≡ 1 [ZMOD (3 ^ m : ℤ)] := by
      have h1 : ((2 ^ (2 * 3 ^ (m - 2)) : ℕ) : ZMod (3 ^ m)) = ((1 : ℕ) : ZMod (3 ^ m)) := by
        simpa using hval1
      exact Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp h1)
    obtain ⟨c, hc3, hc_cong⟩ := two_pow_lte_three (m - 1) (by omega)
    have hm_sub : (m - 1) - 1 = m - 2 := by omega
    have hm_add : (m - 1) + 1 = m := by omega
    rw [hm_sub, hm_add] at hc_cong
    have h0 : 1 + (c : ℤ) * 3 ^ (m - 1) ≡ 1 [ZMOD (3 ^ m : ℤ)] := hc_cong.symm.trans hmod1
    have hdvd : (3 : ℤ) ^ m ∣ (c : ℤ) * 3 ^ (m - 1) := by
      have := Int.modEq_iff_dvd.mp h0.symm
      simpa using this
    have h3m : (3 : ℤ) ^ m = (3 : ℤ) * 3 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [h3m] at hdvd
    have h3c : (3 : ℤ) ∣ (c : ℤ) := by
      have hpos : (0 : ℤ) < 3 ^ (m - 1) := by positivity
      exact (mul_dvd_mul_iff_right (ne_of_gt hpos)).mp hdvd
    have h3cnat : 3 ∣ c := by exact_mod_cast h3c
    exact hc3 (Nat.mod_eq_zero_of_dvd h3cnat)
  have hcopy : Nat.Coprime y (3 ^ m) :=
    Nat.Coprime.pow_right m (Nat.Coprime.symm (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.2 (by omega)))
  have hcopq : Nat.Coprime q₀ (3 ^ m) :=
    Nat.Coprime.pow_right m (Nat.Coprime.symm (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.2 (by omega)))
  let target : (ZMod (3 ^ m))ˣ := ZMod.unitOfCoprime q₀ hcopq * (ZMod.unitOfCoprime y hcopy)⁻¹
  have hpow_surj : Function.Injective (fun i : Fin (orderOf u2) => u2 ^ (i : ℕ)) := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hmod : (i : ℕ) ≡ (j : ℕ) [MOD orderOf u2] := pow_eq_pow_iff_modEq.mp hij
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
    exact Fin.ext hmod
  have hbij : Function.Bijective (fun i : Fin (orderOf u2) => u2 ^ (i : ℕ)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hpow_surj, ?_⟩
    rw [Fintype.card_fin, ZMod.card_units_eq_totient, hord_eq]
    have hm1 : m = (m - 1) + 1 := by omega
    rw [hm1, Nat.totient_prime_pow Nat.prime_three (by omega)]
    simp; ring
  obtain ⟨⟨k₀, hk₀⟩, hk₀_eq⟩ := hbij.2 target
  let k : ℕ := if k₀ = 0 then orderOf u2 else k₀
  have hk_pos : 1 ≤ k := by
    dsimp [k]
    split_ifs <;> omega
  have hk_eq : u2 ^ k = target := by
    dsimp [k]
    split_ifs with h0
    · rw [pow_orderOf_eq_one]; simpa [h0] using hk₀_eq
    · exact hk₀_eq
  refine ⟨k, hk_pos, ?_⟩
  have hunit : u2 ^ k * ZMod.unitOfCoprime y hcopy = ZMod.unitOfCoprime q₀ hcopq := by
    rw [hk_eq]
    dsimp [target]
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hz : (2 : ZMod (3 ^ m)) ^ k * (y : ZMod (3 ^ m)) = (q₀ : ZMod (3 ^ m)) := by
    have hv := congrArg (fun x : (ZMod (3 ^ m))ˣ => (x : ZMod (3 ^ m))) hunit
    simpa [Units.val_mul, Units.val_pow_eq_pow_val, hu2_val] using hv
  have hz' : ((2 ^ k * y : ℕ) : ZMod (3 ^ m)) = ((q₀ : ℕ) : ZMod (3 ^ m)) := by
    push_cast; exact hz
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz'

/-- **Monks Lemma 3.4** (`monks2006`):
For any `s ∈ 𝓕` and `y ≥ 1` with `3 ∤ y`, there exists `k ≥ 1` such that `s · (k) ∈ ℰ(y)`. -/
theorem monks_lemma_3_4 (s : FeasibleVec) {y : ℕ} (hy : 1 ≤ y) (hy3 : y % 3 ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ IsAdmissible (s.concat ⟨k, []⟩) y := by
  by_cases hl : s.length = 0
  · refine ⟨1, le_refl 1, ?_⟩
    rcases s with ⟨h, tail⟩
    cases tail with
    | nil =>
      refine ⟨2 ^ (h + 1) * y, Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hy, ?_⟩
      simp [FeasibleVec.concat, FeasibleVec.concatAux, backTrace]
    | cons _ _ => simp [FeasibleVec.length] at hl
  · obtain ⟨q₀, hq₀3, hiff⟩ := monks_lemma_3_3 s
    obtain ⟨k, hk1, hkmod⟩ := two_primitive_root_three_pow s.length (by omega) y q₀ hy3 hq₀3
    have hadm_pow : IsAdmissible s (2 ^ k * y) :=
      (hiff (2 ^ k * y) (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hy)).mpr hkmod
    obtain ⟨a, ha1, haeq⟩ := hadm_pow
    refine ⟨k, hk1, a, ha1, ?_⟩
    rw [monks_lemma_2_3, ← haeq]
    simp [backTrace]

/-- Strictly increasing exponent sequence `u_j = j + s₀ + ... + s_j` of `s`. -/
def FeasibleVec.exponents : FeasibleVec → List ℕ
  | ⟨_, []⟩ => []
  | ⟨h, t :: ts⟩ => h :: (FeasibleVec.exponents ⟨t, ts⟩).map (· + h + 1)

theorem FeasibleVec.exponents_length (s : FeasibleVec) : s.exponents.length = s.length := by
  rcases s with ⟨h, tail⟩
  induction tail generalizing h with
  | nil => simp [exponents, length]
  | cons t ts ih => simp [exponents, length, ih]

theorem FeasibleVec.exponents_pairwise (s : FeasibleVec) : s.exponents.Pairwise (· < ·) := by
  rcases s with ⟨h, tail⟩
  induction tail generalizing h with
  | nil => simp [exponents]
  | cons t ts ih =>
    simp only [exponents]
    constructor
    · intro x hx
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
      omega
    · rw [List.pairwise_map]
      exact (ih t).imp (fun hlt => by omega)

/-- Sum `∑_{i=1}^d 2^{t_i} 3^{-i}` in `ℚ`. -/
def powTwoDivThreeSum (t : List ℕ) : ℚ :=
  (t.zipIdx.map fun (e, i) => (2 : ℚ) ^ e / (3 : ℚ) ^ (i + 1)).sum

private theorem powTwoDivThreeSum_cons (e : ℕ) (t : List ℕ) :
    powTwoDivThreeSum (e :: t) = (2 : ℚ) ^ e / 3 + (1 / 3 : ℚ) * powTwoDivThreeSum t := by
  unfold powTwoDivThreeSum
  rw [List.zipIdx_cons, List.map_cons, List.sum_cons]
  simp only [Nat.zero_add, pow_one]
  congr 1
  have hmap : ∀ (k : ℕ) (xs : List ℕ),
      ((xs.zipIdx k).map fun (u, i) => (2 : ℚ) ^ u / (3 : ℚ) ^ (i + 1)).sum =
        (1 / (3 : ℚ) ^ k) * ((xs.zipIdx.map fun (u, i) => (2 : ℚ) ^ u / (3 : ℚ) ^ (i + 1)).sum) := by
    intro k xs
    induction xs generalizing k with
    | nil => simp
    | cons x xs ih =>
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (k + 1)]
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih 1]
      simp only [Nat.zero_add, pow_one]
      rw [pow_succ']
      ring
  simpa using hmap 1 t

/-- Construct `s ∈ 𝓕` from a strictly increasing sequence `t₁ < ... < t_d`. -/
def FeasibleVec.fromIncreasing : List ℕ → FeasibleVec
  | [] => ⟨0, []⟩
  | [t₁] => ⟨t₁, [0]⟩
  | t₁ :: t₂ :: ts =>
    let r := fromIncreasing (t₂ :: ts)
    ⟨t₁, (t₂ - t₁ - 1) :: r.tail⟩

theorem FeasibleVec.fromIncreasing_length (t : List ℕ) :
    (FeasibleVec.fromIncreasing t).length = t.length := by
  match t with
  | [] => rfl
  | [t₁] => rfl
  | t₁ :: t₂ :: ts =>
    have ih := fromIncreasing_length (t₂ :: ts)
    simp only [fromIncreasing, length, List.length_cons] at ih ⊢
    omega

theorem FeasibleVec.fromIncreasing_backTrace (t : List ℕ) (ht : t.Pairwise (· < ·)) (x : ℚ) :
    backTrace (FeasibleVec.fromIncreasing t) x =
      (2 : ℚ) ^ (FeasibleVec.fromIncreasing t).norm / (3 : ℚ) ^ t.length * x -
        powTwoDivThreeSum t := by
  match t with
  | [] => simp [fromIncreasing, backTrace, norm, powTwoDivThreeSum]
  | [t₁] =>
    simp only [fromIncreasing, backTrace, norm, List.length_singleton, List.sum_cons, List.sum_nil,
      add_zero, pow_one, powTwoDivThreeSum, List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  | t₁ :: t₂ :: ts =>
    have ht_tail : (t₂ :: ts).Pairwise (· < ·) := ht.tail
    have hlt : t₁ < t₂ := (List.pairwise_cons.mp ht).1 t₂ (by simp)
    have ih := fromIncreasing_backTrace (t₂ :: ts) ht_tail x
    set r := fromIncreasing (t₂ :: ts)
    have hr_head : r.head = t₂ := by
      cases ts <;> rfl
    have hr_eq : r = ⟨t₂, r.tail⟩ := by
      ext
      · exact hr_head
      · rfl
    have hnorm : (fromIncreasing (t₁ :: t₂ :: ts)).norm = r.norm := by
      have hrnorm : r.norm = t₂ + r.tail.length + r.tail.sum := by
        dsimp [norm]; rw [hr_head]
      rw [hrnorm]
      dsimp [r]
      simp only [fromIncreasing, norm, List.length_cons, List.sum_cons]
      omega
    have hbt_shift : ∀ (k h : ℕ) (vtail : List ℕ),
        backTrace ⟨k + h, vtail⟩ x = (2 : ℚ) ^ k * backTrace ⟨h, vtail⟩ x := by
      intro k h vtail
      cases vtail <;> simp [backTrace, pow_add, mul_assoc]
    have ht2_eq : t₂ = (t₁ + 1) + (t₂ - t₁ - 1) := by omega
    have hr_split : backTrace r x = (2 : ℚ) ^ (t₁ + 1) * backTrace ⟨t₂ - t₁ - 1, r.tail⟩ x := by
      conv_lhs => rw [hr_eq, ht2_eq]
      exact hbt_shift (t₁ + 1) (t₂ - t₁ - 1) r.tail
    have hbt_sub : backTrace ⟨t₂ - t₁ - 1, r.tail⟩ x = backTrace r x / (2 : ℚ) ^ (t₁ + 1) := by
      have h2ne : (2 : ℚ) ^ (t₁ + 1) ≠ 0 := by positivity
      field_simp [h2ne]; linarith [hr_split]
    have hbt_lhs : backTrace (fromIncreasing (t₁ :: t₂ :: ts)) x =
        (2 : ℚ) ^ t₁ * ((2 * backTrace ⟨t₂ - t₁ - 1, r.tail⟩ x - 1) / 3) := by
      simp only [fromIncreasing, backTrace]
      rfl
    have hsum1 := powTwoDivThreeSum_cons t₁ (t₂ :: ts)
    have hsum2 := powTwoDivThreeSum_cons t₂ ts
    rw [hbt_lhs, hbt_sub, ih, hnorm, hsum1, hsum2]
    have hpow1 : (2 : ℚ) ^ (t₁ + 1) = 2 * (2 : ℚ) ^ t₁ := by rw [pow_succ']
    have h2ne : (2 : ℚ) ^ t₁ ≠ 0 := by positivity
    rw [hpow1]
    simp only [List.length_cons]
    rw [pow_succ' (3 : ℚ) (ts.length + 1)]
    field_simp [h2ne]
    ring

/-- **Monks Lemma 3.5(i)** (`monks2006`):
Any strictly increasing sequence `t₁ < ... < t_d` can be realised as the exponents of `v_s`. -/
theorem monks_lemma_3_5_i (t : List ℕ) (ht : t.Pairwise (· < ·)) :
    ∃ s : FeasibleVec, s.length = t.length ∧ ∀ x : ℚ,
      backTrace s x = (2 : ℚ) ^ s.norm / (3 : ℚ) ^ t.length * x - powTwoDivThreeSum t := by
  refine ⟨FeasibleVec.fromIncreasing t, FeasibleVec.fromIncreasing_length t,
    fun x => FeasibleVec.fromIncreasing_backTrace t ht x⟩

section WordToVec

variable (b : ℕ) [NeZero b]

/-- Convert a list of backward steps (`false` = `T₀⁻¹`, `true` = `T₁⁻¹`) to a `FeasibleVec`. -/
private def vecOfWord : List Bool → FeasibleVec
  | [] => ⟨0, []⟩
  | false :: ws =>
    let s := vecOfWord ws
    ⟨s.head + 1, s.tail⟩
  | true :: ws =>
    let s := vecOfWord ws
    ⟨0, s.head :: s.tail⟩

private theorem vecOfWord_length (w : List Bool) :
    (vecOfWord w).length = w.count true := by
  induction w with
  | nil => rfl
  | cons bit ws ih =>
    cases bit
    · simp only [vecOfWord, FeasibleVec.length] at ih ⊢
      simp [ih]
    · simp only [vecOfWord, FeasibleVec.length, List.length_cons] at ih ⊢
      simp [ih]

private def evalWordMod (hb : Nat.Coprime b 6) : List Bool → Equiv.Perm (ZMod b)
  | [] => 1
  | bit :: ws => (if bit then (T1Mod b hb)⁻¹ else (T0Mod b hb)⁻¹) * evalWordMod hb ws

private def evalZMod (hb : Nat.Coprime b 6) : FeasibleVec → ZMod b → ZMod b
  | ⟨h, []⟩, x => (2 : ZMod b) ^ h * x
  | ⟨h, t :: ts⟩, x =>
    (2 : ZMod b) ^ h * (((unit3 b hb)⁻¹ : (ZMod b)ˣ) * (2 * evalZMod hb ⟨t, ts⟩ x - 1))

omit [NeZero b] in
private theorem evalZMod_vecOfWord (hb : Nat.Coprime b 6) (w : List Bool) (x : ZMod b) :
    evalZMod b hb (vecOfWord w) x = evalWordMod b hb w x := by
  induction w with
  | nil => simp [vecOfWord, evalZMod, evalWordMod]
  | cons bit ws ih =>
    cases bit
    · simp only [vecOfWord, evalWordMod, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.mul_apply]
      have h0inv : ∀ y : ZMod b, (T0Mod b hb)⁻¹ y = 2 * y := fun _ => rfl
      rw [h0inv, ← ih]
      rcases vecOfWord ws with ⟨h, tail⟩
      cases tail with
      | nil => simp [evalZMod, pow_succ', mul_assoc]
      | cons t ts => simp [evalZMod, pow_succ', mul_assoc]
    · simp only [vecOfWord, evalWordMod, ↓reduceIte, Equiv.Perm.mul_apply]
      have h1inv : ∀ y : ZMod b, (T1Mod b hb)⁻¹ y = ((unit3 b hb)⁻¹ : (ZMod b)ˣ) * (2 * y - 1) :=
        fun _ => rfl
      rw [h1inv, ← ih]
      simp [evalZMod]

omit [NeZero b] in
private theorem three_pow_mul_evalZMod (hb : Nat.Coprime b 6) (s : FeasibleVec) (x : ZMod b) :
    (3 : ZMod b) ^ s.length * evalZMod b hb s x = (2 : ZMod b) ^ s.norm * x - (remW s : ZMod b) := by
  rcases s with ⟨h, tail⟩
  induction tail generalizing h with
  | nil => simp [FeasibleVec.length, FeasibleVec.norm, evalZMod, remW]
  | cons t ts ih =>
    have ih' := ih t
    simp only [FeasibleVec.length, List.length_cons, FeasibleVec.norm, List.sum_cons,
      evalZMod, remW] at ih' ⊢
    have h3u : (3 : ZMod b) * ((unit3 b hb)⁻¹ : (ZMod b)ˣ) = 1 := by
      rw [← unit3_val b hb, ← Units.val_mul]; simp
    have hstep : (3 : ZMod b) ^ (ts.length + 1) *
        ((2 : ZMod b) ^ h * (((unit3 b hb)⁻¹ : (ZMod b)ˣ) * (2 * evalZMod b hb ⟨t, ts⟩ x - 1))) =
        (2 : ZMod b) ^ h * (2 * ((3 : ZMod b) ^ ts.length * evalZMod b hb ⟨t, ts⟩ x) -
          (3 : ZMod b) ^ ts.length) := by
      calc (3 : ZMod b) ^ (ts.length + 1) * _
          = (3 : ZMod b) ^ ts.length * ((2 : ZMod b) ^ h *
              ((3 * ((unit3 b hb)⁻¹ : (ZMod b)ˣ)) * (2 * evalZMod b hb ⟨t, ts⟩ x - 1))) := by
              rw [pow_succ']; ring
        _ = _ := by rw [h3u]; ring
    rw [hstep, ih']
    push_cast
    have hexp : h + (ts.length + 1) + (t + ts.sum) = (h + 1) + (t + ts.length + ts.sum) := by
      omega
    rw [hexp, pow_add, pow_succ]
    ring

omit [NeZero b] in
private theorem inv3_pow_mul_remW (hb : Nat.Coprime b 6) (s : FeasibleVec) :
    (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) ^ s.length * (remW s : ZMod b) =
      (s.exponents.zipIdx.map fun (u, i) =>
        (2 : ZMod b) ^ u * (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) ^ (i + 1)).sum := by
  rcases s with ⟨h, tail⟩
  induction tail generalizing h with
  | nil => simp [FeasibleVec.length, remW, FeasibleVec.exponents]
  | cons t ts ih =>
    have ih' := ih t
    simp only [FeasibleVec.length, List.length_cons, remW, FeasibleVec.exponents] at ih' ⊢
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons]
    simp only [Nat.zero_add, pow_one]
    have hmap : (((FeasibleVec.mk t ts).exponents.map (· + h + 1)).zipIdx 1).map
        (fun (u, i) => (2 : ZMod b) ^ u * (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) ^ (i + 1)) =
        (((FeasibleVec.mk t ts).exponents).zipIdx).map
        (fun (u, i) => (2 : ZMod b) ^ (h + 1) *
          (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) *
          ((2 : ZMod b) ^ u * (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) ^ (i + 1))) := by
      clear ih'
      have hgen : ∀ (k : ℕ) (xs : List ℕ),
          ((xs.map (· + h + 1)).zipIdx (k + 1)).map
            (fun (u, i) => (2 : ZMod b) ^ u * (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) ^ (i + 1)) =
          (xs.zipIdx k).map
            (fun (u, i) => (2 : ZMod b) ^ (h + 1) *
              (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) *
              ((2 : ZMod b) ^ u * (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) ^ (i + 1))) := by
        intro k xs
        induction xs generalizing k with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.zipIdx_cons, ihx (k + 1)]
          congr 1
          have hexp : x + h + 1 = (h + 1) + x := by omega
          rw [hexp, pow_add, pow_succ' (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) (k + 1)]
          ring
      exact hgen 0 _
    rw [hmap]
    have hsum_mul : ∀ (xs : List (ℕ × ℕ)) (c : ZMod b),
        (xs.map (fun p => c * ((2 : ZMod b) ^ p.1 * (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) ^ (p.2 + 1)))).sum =
          c * (xs.map (fun p => (2 : ZMod b) ^ p.1 * (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) ^ (p.2 + 1))).sum := by
      intro xs c
      induction xs with
      | nil => simp
      | cons p ps ihp => simp [ihp]; ring
    rw [hsum_mul, ← ih']
    have h3inv3 : (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) * (3 : ZMod b) = 1 := by
      rw [← unit3_val b hb, ← Units.val_mul]; simp
    have hpow_cancel : (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) ^ (ts.length + 1) *
        ((2 : ZMod b) ^ h * (3 : ZMod b) ^ ts.length) =
        (2 : ZMod b) ^ h * (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) := by
      rw [pow_succ']
      calc (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) *
            (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) ^ ts.length *
            ((2 : ZMod b) ^ h * (3 : ZMod b) ^ ts.length)
          = (2 : ZMod b) ^ h * (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) *
              ((((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) * (3 : ZMod b)) ^ ts.length := by
              rw [mul_pow]; ring
        _ = _ := by rw [h3inv3, one_pow, mul_one]
    push_cast
    rw [mul_add, hpow_cancel, pow_succ']
    ring

end WordToVec

/-- **Monks Lemma 3.5(ii)** (`monks2006`):
For `b ≥ 1` with `gcd(b, 6) = 1` and any `n, m, k ∈ ℤ`, there exists `s ∈ 𝓕` with `1 ≤ l(s)`
whose `ZMod b` action is `2^n 3^m x + k`, and a strictly increasing exponent list `s.exponents`
whose `3⁻¹`-weighted sum equals `-k` in `ZMod b`. -/
theorem monks_lemma_3_5_ii (b : ℕ) [NeZero b] (hb : Nat.Coprime b 6) (n m k : ℤ) :
    ∃ s : FeasibleVec, 1 ≤ s.length ∧
      (∀ x : ZMod b, evalZMod b hb s x =
        ((unit2 b hb ^ n : (ZMod b)ˣ) : ZMod b) *
          ((unit3 b hb ^ m : (ZMod b)ˣ) : ZMod b) * x + (k : ZMod b)) ∧
      (s.exponents.zipIdx.map fun (u, i) =>
        (2 : ZMod b) ^ u * (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) ^ (i + 1)).sum = -(k : ZMod b) := by
  let h : Equiv.Perm (ZMod b) :=
    { toFun := fun x =>
        ((unit2 b hb ^ n : (ZMod b)ˣ) : ZMod b) *
          ((unit3 b hb ^ m : (ZMod b)ˣ) : ZMod b) * x + (k : ZMod b)
      invFun := fun x =>
        ((unit2 b hb ^ (-n) : (ZMod b)ˣ) : ZMod b) *
          ((unit3 b hb ^ (-m) : (ZMod b)ˣ) : ZMod b) * (x - (k : ZMod b))
      left_inv := fun x => by
        have h2 : ((unit2 b hb ^ (-n) : (ZMod b)ˣ) : ZMod b) *
            ((unit2 b hb ^ n : (ZMod b)ˣ) : ZMod b) = 1 := by
          rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
        have h3 : ((unit3 b hb ^ (-m) : (ZMod b)ˣ) : ZMod b) *
            ((unit3 b hb ^ m : (ZMod b)ˣ) : ZMod b) = 1 := by
          rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
        calc _ = (((unit2 b hb ^ (-n) : (ZMod b)ˣ) : ZMod b) *
              ((unit2 b hb ^ n : (ZMod b)ˣ) : ZMod b)) *
            (((unit3 b hb ^ (-m) : (ZMod b)ˣ) : ZMod b) *
              ((unit3 b hb ^ m : (ZMod b)ˣ) : ZMod b)) * x := by ring
          _ = x := by rw [h2, h3]; ring
      right_inv := fun x => by
        have h2 : ((unit2 b hb ^ n : (ZMod b)ˣ) : ZMod b) *
            ((unit2 b hb ^ (-n) : (ZMod b)ˣ) : ZMod b) = 1 := by
          rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
        have h3 : ((unit3 b hb ^ m : (ZMod b)ˣ) : ZMod b) *
            ((unit3 b hb ^ (-m) : (ZMod b)ˣ) : ZMod b) = 1 := by
          rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
        calc _ = (((unit2 b hb ^ n : (ZMod b)ˣ) : ZMod b) *
              ((unit2 b hb ^ (-n) : (ZMod b)ˣ) : ZMod b)) *
            (((unit3 b hb ^ m : (ZMod b)ˣ) : ZMod b) *
              ((unit3 b hb ^ (-m) : (ZMod b)ˣ) : ZMod b)) * (x - (k : ZMod b)) +
              (k : ZMod b) := by ring
          _ = x := by rw [h2, h3]; ring }
  have hh_mem : h ∈ monksGroupGb b hb :=
    (monks_lemma_3_1 b hb h).mpr ⟨n, m, (k : ZMod b), fun _ => rfl⟩
  have hcat : ∀ (a c : List Bool), evalWordMod b hb (a ++ c) = evalWordMod b hb a * evalWordMod b hb c := by
    intro a c
    induction a with
    | nil => simp [evalWordMod]
    | cons bit ws ih => simp [evalWordMod, ih, mul_assoc]
  have hword_exists : ∀ g ∈ monksGroupGb b hb, ∃ w : List Bool, g = evalWordMod b hb w := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ => ∃ w : List Bool, g = evalWordMod b hb w)
      ?_ ?_ ?_ ?_ hg
    · rintro g (rfl | rfl)
      · have hord : 0 < orderOf (T0Mod b hb)⁻¹ := orderOf_pos _
        refine ⟨List.replicate (orderOf (T0Mod b hb)⁻¹ - 1) false, ?_⟩
        have hpow : ∀ r : ℕ, evalWordMod b hb (List.replicate r false) = ((T0Mod b hb)⁻¹) ^ r := by
          intro r
          induction r with
          | zero => rfl
          | succ r ih => simp [List.replicate_succ, evalWordMod, ih, pow_succ']
        rw [hpow]
        apply eq_of_inv_mul_eq_one
        have hp : ((T0Mod b hb)⁻¹) ^ orderOf (T0Mod b hb)⁻¹ = 1 := pow_orderOf_eq_one _
        have hs : orderOf (T0Mod b hb)⁻¹ = 1 + (orderOf (T0Mod b hb)⁻¹ - 1) := by omega
        rw [hs, pow_add, pow_one] at hp
        simpa using hp
      · have hord : 0 < orderOf (T1Mod b hb)⁻¹ := orderOf_pos _
        refine ⟨List.replicate (orderOf (T1Mod b hb)⁻¹ - 1) true, ?_⟩
        have hpow : ∀ r : ℕ, evalWordMod b hb (List.replicate r true) = ((T1Mod b hb)⁻¹) ^ r := by
          intro r
          induction r with
          | zero => rfl
          | succ r ih => simp [List.replicate_succ, evalWordMod, ih, pow_succ']
        rw [hpow]
        apply eq_of_inv_mul_eq_one
        have hp : ((T1Mod b hb)⁻¹) ^ orderOf (T1Mod b hb)⁻¹ = 1 := pow_orderOf_eq_one _
        have hs : orderOf (T1Mod b hb)⁻¹ = 1 + (orderOf (T1Mod b hb)⁻¹ - 1) := by omega
        rw [hs, pow_add, pow_one] at hp
        simpa using hp
    · exact ⟨[], rfl⟩
    · rintro g₁ g₂ _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
      exact ⟨w₁ ++ w₂, (hcat w₁ w₂).symm⟩
    · rintro g _ ⟨w, rfl⟩
      have hord : 0 < orderOf (evalWordMod b hb w) := orderOf_pos _
      have hrep : ∀ r : ℕ, ∃ wr : List Bool, evalWordMod b hb wr = (evalWordMod b hb w) ^ r := by
        intro r
        induction r with
        | zero => exact ⟨[], rfl⟩
        | succ r ih =>
          obtain ⟨wr, hwr⟩ := ih
          exact ⟨w ++ wr, by rw [hcat, hwr, pow_succ']⟩
      obtain ⟨wr, hwr⟩ := hrep (orderOf (evalWordMod b hb w) - 1)
      refine ⟨wr, ?_⟩
      rw [hwr]
      apply inv_eq_of_mul_eq_one_right
      have hp : (evalWordMod b hb w) ^ orderOf (evalWordMod b hb w) = 1 := pow_orderOf_eq_one _
      have hs : orderOf (evalWordMod b hb w) = 1 + (orderOf (evalWordMod b hb w) - 1) := by omega
      rw [hs, pow_add, pow_one] at hp
      exact hp
  obtain ⟨w₀, hw₀⟩ := hword_exists h hh_mem
  let o1 := orderOf (T1Mod b hb)⁻¹
  have ho1_pos : 0 < o1 := orderOf_pos _
  let w : List Bool := w₀ ++ List.replicate o1 true
  have hw_eq : evalWordMod b hb w = h := by
    have hrep : ∀ r : ℕ, evalWordMod b hb (List.replicate r true) = ((T1Mod b hb)⁻¹) ^ r := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => simp [List.replicate_succ, evalWordMod, ih, pow_succ']
    dsimp [w]
    rw [hcat, hrep, pow_orderOf_eq_one, mul_one, ← hw₀]
  let s := vecOfWord w
  have hs_len : 1 ≤ s.length := by
    dsimp [s]
    rw [vecOfWord_length, List.count_append, List.count_replicate]
    simp only [beq_self_eq_true, ↓reduceIte]
    omega
  refine ⟨s, hs_len, ?_, ?_⟩
  · intro x
    dsimp [s]
    rw [evalZMod_vecOfWord, hw_eq]
    rfl
  · have hev0 : evalZMod b hb s 0 = (k : ZMod b) := by
      dsimp [s]
      rw [evalZMod_vecOfWord, hw_eq]
      change _ * 0 + (k : ZMod b) = (k : ZMod b)
      ring
    have h3eq := three_pow_mul_evalZMod b hb s 0
    rw [hev0, mul_zero, zero_sub] at h3eq
    have hrem : (remW s : ZMod b) = -((3 : ZMod b) ^ s.length * (k : ZMod b)) := by
      calc (remW s : ZMod b) = -(-(remW s : ZMod b)) := (neg_neg _).symm
        _ = -((3 : ZMod b) ^ s.length * (k : ZMod b)) := by rw [← h3eq]
    have hinv := inv3_pow_mul_remW b hb s
    rw [← hinv, hrem]
    have h3inv3 : (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) * (3 : ZMod b) = 1 := by
      rw [← unit3_val b hb, ← Units.val_mul]; simp
    calc (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) ^ s.length * -((3 : ZMod b) ^ s.length * (k : ZMod b))
        = -(((((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) * (3 : ZMod b)) ^ s.length * (k : ZMod b)) := by
            rw [mul_pow]; ring
      _ = -(k : ZMod b) := by rw [h3inv3, one_pow, one_mul]

/-- Helper: `evalZMod b hb s (x : ZMod b)` matches `backTrace s (x : ℚ)` when `s ∈ ℰ(x)`. -/
private theorem evalZMod_eq_of_backTrace (b : ℕ) [NeZero b] (hb : Nat.Coprime b 6)
    (s : FeasibleVec) {x a : ℕ} (hbt : backTrace s (x : ℚ) = (a : ℚ)) :
    evalZMod b hb s (x : ZMod b) = (a : ZMod b) := by
  have hQ := three_pow_mul_backTrace s (x : ℚ)
  rw [hbt] at hQ
  have hZ : (3 : ℤ) ^ s.length * (a : ℤ) = (2 : ℤ) ^ s.norm * (x : ℤ) - (remW s : ℤ) := by
    exact_mod_cast hQ
  have hmod := congrArg (Int.cast (R := ZMod b)) hZ
  push_cast at hmod
  have hZMod := three_pow_mul_evalZMod b hb s (x : ZMod b)
  have heq : (3 : ZMod b) ^ s.length * evalZMod b hb s (x : ZMod b) =
      (3 : ZMod b) ^ s.length * (a : ZMod b) := by
    rw [hZMod, hmod]
  have h3u : IsUnit ((3 : ZMod b) ^ s.length) := by
    have h3 : IsUnit (3 : ZMod b) := by
      rw [← unit3_val b hb]
      exact (unit3 b hb).isUnit
    exact h3.pow s.length
  exact h3u.mul_left_cancel heq

/-- Iterated concatenation `s^m`. -/
private def iterConcat (s : FeasibleVec) : ℕ → FeasibleVec
  | 0 => ⟨0, []⟩
  | m + 1 => s.concat (iterConcat s m)

private theorem iterConcat_add (s : FeasibleVec) (p q : ℕ) :
    (iterConcat s p).concat (iterConcat s q) = iterConcat s (p + q) := by
  induction p with
  | zero =>
    rw [iterConcat, FeasibleVec.zero_concat, Nat.zero_add]
  | succ p ih =>
    rw [iterConcat, FeasibleVec.concat_assoc, ih, Nat.succ_add, iterConcat]

private theorem evalZMod_iterConcat (b : ℕ) [NeZero b] (hb : Nat.Coprime b 6)
    (s : FeasibleVec) (m : ℕ) (x : ZMod b) :
    evalZMod b hb (iterConcat s m) x = (fun y => evalZMod b hb s y)^[m] x := by
  induction m with
  | zero => simp [iterConcat, evalZMod]
  | succ m ih =>
    have hconcat : ∀ (u t : FeasibleVec) (z : ZMod b),
        evalZMod b hb (u.concat t) z = evalZMod b hb u (evalZMod b hb t z) := by
      intro u t z
      rcases u with ⟨uh, utail⟩
      change evalZMod b hb (FeasibleVec.concatAux uh utail t) z =
        evalZMod b hb ⟨uh, utail⟩ (evalZMod b hb t z)
      induction utail generalizing uh with
      | nil =>
        rcases t with ⟨th, ttail⟩
        cases ttail <;> simp [FeasibleVec.concatAux, evalZMod, pow_add, mul_assoc]
      | cons v vs ihv =>
        have ih' := ihv v
        simp only [FeasibleVec.concatAux, evalZMod] at ih' ⊢
        rw [ih']
    rw [iterConcat, hconcat, ih, Function.iterate_succ_apply']

/-- **Monks Lemma 3.6** (`monks2006`), direct-ancestor form when `3 ∤ y`:
For `b ≥ 1` with `gcd(b, 6) = 1`, `n ∈ ℕ`, and `y ≥ 1` with `y % 3 ≠ 0`, there exists `z ≥ 1`
such that `(2^n * b) ∣ z`, `z % 3 ≠ 0`, and `z` is a `shortcutT`-ancestor of `y`. -/
theorem monks_lemma_3_6_of_not_dvd_three (b : ℕ) (hb_pos : 1 ≤ b) (hb : Nat.Coprime b 6)
    (n y : ℕ) (hy : 1 ≤ y) (hy3 : y % 3 ≠ 0) :
    ∃ z : ℕ, 1 ≤ z ∧ (2 ^ n * b) ∣ z ∧ z % 3 ≠ 0 ∧ ShortcutBacktrackReach y z := by
  have hne : NeZero b := ⟨by omega⟩
  obtain ⟨s₁, _, hs₁_mod, _⟩ := monks_lemma_3_5_ii b hb 0 0 1
  have hs₁_step : ∀ u : ZMod b, evalZMod b hb s₁ u = u + 1 := by
    intro u
    rw [hs₁_mod u]
    simp
  have hs₁_iter : ∀ (m : ℕ) (u : ZMod b),
      (fun v => evalZMod b hb s₁ v)^[m] u = u + (m : ZMod b) := by
    intro m u
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, hs₁_step]; push_cast; ring
  let s₂ : FeasibleVec := (⟨0, [0]⟩ : FeasibleVec).concat (iterConcat s₁ b)
  obtain ⟨n₁, _, hn₁_adm⟩ := monks_lemma_3_4 s₂ hy hy3
  set y' : ℕ := 2 ^ n₁ * y
  set a : ℕ := y' % b
  have ha_lt : a < b := Nat.mod_lt y' (by omega)
  let s₃ : FeasibleVec := (iterConcat s₁ (b - a)).concat ⟨n₁, []⟩
  let s₄ : FeasibleVec := (⟨0, [0]⟩ : FeasibleVec).concat (iterConcat s₁ a)
  have hsplit : s₄.concat s₃ = s₂.concat ⟨n₁, []⟩ := by
    dsimp [s₄, s₃, s₂]
    rw [FeasibleVec.concat_assoc, ← FeasibleVec.concat_assoc (iterConcat s₁ a),
      iterConcat_add, show a + (b - a) = b by omega, FeasibleVec.concat_assoc]
  have hs₃_adm : IsAdmissible s₃ y := by
    rw [← hsplit] at hn₁_adm
    exact isAdmissible_right_of_concat hy hn₁_adm
  obtain ⟨z₀, hz₀1, hz₀_bt⟩ := hs₃_adm
  have hz₀_mod : (z₀ : ZMod b) = 0 := by
    have hev := evalZMod_eq_of_backTrace b hb s₃ hz₀_bt
    rw [← hev]
    dsimp [s₃]
    have hbt_y' : backTrace ⟨n₁, []⟩ (y : ℚ) = (y' : ℚ) := by simp [backTrace, y']
    have hconcat_ev : evalZMod b hb ((iterConcat s₁ (b - a)).concat ⟨n₁, []⟩) (y : ZMod b) =
        evalZMod b hb (iterConcat s₁ (b - a)) (y' : ZMod b) := by
      have hconcat : ∀ (u t : FeasibleVec) (z : ZMod b),
          evalZMod b hb (u.concat t) z = evalZMod b hb u (evalZMod b hb t z) := by
        intro u t z
        rcases u with ⟨uh, utail⟩
        change evalZMod b hb (FeasibleVec.concatAux uh utail t) z =
          evalZMod b hb ⟨uh, utail⟩ (evalZMod b hb t z)
        induction utail generalizing uh with
        | nil =>
          rcases t with ⟨th, ttail⟩
          cases ttail <;> simp [FeasibleVec.concatAux, evalZMod, pow_add, mul_assoc]
        | cons v vs ihv =>
          have ih' := ihv v
          simp only [FeasibleVec.concatAux, evalZMod] at ih' ⊢
          rw [ih']
      rw [hconcat]
      congr 1
      exact evalZMod_eq_of_backTrace b hb ⟨n₁, []⟩ hbt_y'
    rw [hconcat_ev, evalZMod_iterConcat, hs₁_iter]
    have hy'a : (y' : ZMod b) = (a : ZMod b) :=
      (ZMod.natCast_eq_natCast_iff y' a b).mpr (Nat.mod_modEq y' b).symm
    rw [hy'a, ← Nat.cast_add, show a + (b - a) = b by omega, ZMod.natCast_self]
  have hb_dvd_z₀ : b ∣ z₀ := (ZMod.natCast_eq_zero_iff z₀ b).mp hz₀_mod
  have hs₄_adm : IsAdmissible s₄ z₀ := by
    rw [← hsplit] at hn₁_adm
    obtain ⟨m, hm1, hmeq⟩ := hn₁_adm
    rw [monks_lemma_2_3, hz₀_bt] at hmeq
    exact ⟨m, hm1, hmeq⟩
  have hz₀_not3 : z₀ % 3 ≠ 0 := by
    have hs₄_len : 1 ≤ s₄.length := by
      dsimp [s₄]
      rw [FeasibleVec.length_concat]
      simp [FeasibleVec.length]
    exact (monks_lemma_2_5 hz₀1).mpr ⟨s₄, hs₄_len, hs₄_adm⟩
  let s : FeasibleVec := (⟨n, []⟩ : FeasibleVec).concat s₃
  have hs_bt : backTrace s (y : ℚ) = ((2 ^ n * z₀ : ℕ) : ℚ) := by
    dsimp [s]
    rw [monks_lemma_2_3, hz₀_bt]
    simp [backTrace]
  set z : ℕ := 2 ^ n * z₀
  refine ⟨z, Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hz₀1, ?_, ?_, ?_⟩
  · exact Nat.mul_dvd_mul_left (2 ^ n) hb_dvd_z₀
  · intro h3z
    have h3dvd : 3 ∣ 2 ^ n * z₀ := Nat.dvd_of_mod_eq_zero h3z
    have hcop : Nat.Coprime 3 (2 ^ n) := Nat.Coprime.pow_right n (by decide)
    exact hz₀_not3 (Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left h3dvd))
  · exact (monks_lemma_2_1 hy (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hz₀1) hs_bt).2.1

/-- **Monks Lemma 3.6** (`monks2006`):
For `b ≥ 1` with `gcd(b, 6) = 1`, `n ∈ ℕ`, and `x ≥ 1`, there exists `z ≥ 1` such that
`(2^n * b) ∣ z`, `z % 3 ≠ 0`, and `x` merges with `z`. -/
theorem monks_lemma_3_6 (b : ℕ) (hb_pos : 1 ≤ b) (hb : Nat.Coprime b 6) (n x : ℕ) (hx : 1 ≤ x) :
    ∃ z : ℕ, 1 ≤ z ∧ (2 ^ n * b) ∣ z ∧ z % 3 ≠ 0 ∧ MergesWith x z := by
  obtain ⟨k₀, hy3⟩ := monks_lemma_3_2 x hx
  set y : ℕ := shortcutT^[k₀] x
  have hy1 : 1 ≤ y := shortcutT_iter_pos k₀ hx
  obtain ⟨z, hz1, hdvd, hz3, t, ht⟩ := monks_lemma_3_6_of_not_dvd_three b hb_pos hb n y hy1 hy3
  exact ⟨z, hz1, hdvd, hz3, k₀, t, ht.symm⟩

/-- **Monks Lemma 3.7** (`monks2006`):
For any `s ∈ 𝓕` with `1 ≤ l(s)` and `m, q₀ ∈ ℕ`, there exists `p₀ ∈ ℕ` with `3 ∤ p₀` such that
for any `p ≥ 1`, if `p ≡ p₀ [MOD 3^{l(s) + m}]`, then `s ∈ ℰ(p)` and `v_s(p) ≡ q₀ [MOD 3^m]`. -/
theorem monks_lemma_3_7 (s : FeasibleVec) (hs : 1 ≤ s.length) (m q₀ : ℕ) :
    ∃ p₀ : ℕ, p₀ % 3 ≠ 0 ∧ ∀ p : ℕ, 1 ≤ p → p % 3 ^ (s.length + m) = p₀ % 3 ^ (s.length + m) →
      ∃ a : ℕ, 1 ≤ a ∧ backTrace s (p : ℚ) = (a : ℚ) ∧ a % 3 ^ m = q₀ % 3 ^ m := by
  set L : ℕ := s.length + m
  have hcop : Nat.Coprime 2 (3 ^ L) := Nat.Coprime.pow_right L (by decide)
  have hcop_int : IsCoprime (2 : ℤ) ((3 : ℤ) ^ L) := (Nat.isCoprime_iff_coprime).2 hcop
  obtain ⟨tZ, vZ, htZ⟩ := hcop_int
  set t : ℕ := Int.toNat (tZ % 3 ^ L)
  have ht_eq : (2 * t) % 3 ^ L = 1 % 3 ^ L := by
    have hmod : (2 : ℤ) * (t : ℤ) ≡ 1 [ZMOD (3 ^ L : ℤ)] := by
      have h0le : 0 ≤ tZ % (3 ^ L : ℤ) := Int.emod_nonneg tZ (by positivity)
      have htn : (t : ℤ) = tZ % (3 ^ L : ℤ) := Int.toNat_of_nonneg h0le
      rw [htn]
      have h1 : (2 : ℤ) * (tZ % (3 ^ L : ℤ)) ≡ 2 * tZ [ZMOD (3 ^ L : ℤ)] :=
        (Int.mod_modEq tZ _).mul_left 2
      have h2 : (2 : ℤ) * tZ ≡ 1 [ZMOD (3 ^ L : ℤ)] := by
        rw [Int.ModEq]
        have hsub : (2 : ℤ) * tZ = 1 + (-vZ) * (3 : ℤ) ^ L := by linarith
        rw [hsub, Int.add_mul_emod_self_right]
      exact h1.trans h2
    exact_mod_cast hmod
  have ht3 : t % 3 ≠ 0 := by
    intro h3t
    have h3dvd : 3 ∣ 3 ^ L := dvd_pow_self 3 (by omega)
    have hmod3 : (2 * t) % 3 = 1 % 3 := by
      have h1 : (2 * t) % 3 ^ L % 3 = 1 % 3 ^ L % 3 := congrArg (· % 3) ht_eq
      simpa [Nat.mod_mod_of_dvd _ h3dvd] using h1
    omega
  set w : ℕ := remW s
  have hw3 : w % 3 ≠ 0 := remW_not_dvd_three s hs
  set p₀ : ℕ := t ^ s.norm * (3 ^ s.length * q₀ + w)
  have hp₀3 : p₀ % 3 ≠ 0 := by
    intro h3p
    have h3dvd : 3 ∣ t ^ s.norm * (3 ^ s.length * q₀ + w) := Nat.dvd_of_mod_eq_zero h3p
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3dvd with h3pow | h3sum
    · exact ht3 (Nat.mod_eq_zero_of_dvd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3pow))
    · have h3l : 3 ∣ 3 ^ s.length * q₀ := by
        have : s.length = (s.length - 1) + 1 := by omega
        rw [this, pow_succ']
        exact dvd_mul_of_dvd_left (dvd_mul_right 3 _) _
      have h3w : 3 ∣ w := (Nat.dvd_add_right h3l).mp h3sum
      exact hw3 (Nat.mod_eq_zero_of_dvd h3w)
  refine ⟨p₀, hp₀3, fun p hp hmod => ?_⟩
  have hcong : (p : ℤ) ≡ (p₀ : ℤ) [ZMOD (3 ^ L : ℤ)] := by exact_mod_cast hmod
  have h2t_mul : ((2 * t : ℕ) : ℤ) ^ s.norm ≡ 1 [ZMOD (3 ^ L : ℤ)] := by
    have hnat : (2 * t : ℕ) ≡ 1 [MOD 3 ^ L] := ht_eq
    simpa using (Int.natCast_modEq_iff.mpr hnat).pow s.norm
  have hcong2 : (2 : ℤ) ^ s.norm * (p : ℤ) - (w : ℤ) ≡
      (3 : ℤ) ^ s.length * (q₀ : ℤ) [ZMOD (3 ^ L : ℤ)] := by
    have hmul := hcong.mul_left ((2 : ℤ) ^ s.norm)
    have hp₀_eq : (2 : ℤ) ^ s.norm * (p₀ : ℤ) =
        ((2 * t : ℕ) : ℤ) ^ s.norm * ((3 : ℤ) ^ s.length * (q₀ : ℤ) + (w : ℤ)) := by
      dsimp [p₀]; ring
    have hstep1 := (hmul.sub_right (w : ℤ))
    rw [hp₀_eq] at hstep1
    have hstep2 : ((2 * t : ℕ) : ℤ) ^ s.norm * ((3 : ℤ) ^ s.length * (q₀ : ℤ) + (w : ℤ)) - (w : ℤ) ≡
        1 * ((3 : ℤ) ^ s.length * (q₀ : ℤ) + (w : ℤ)) - (w : ℤ) [ZMOD (3 ^ L : ℤ)] :=
      (h2t_mul.mul_right _).sub_right (w : ℤ)
    have hstep3 : 1 * ((3 : ℤ) ^ s.length * (q₀ : ℤ) + (w : ℤ)) - (w : ℤ) =
        (3 : ℤ) ^ s.length * (q₀ : ℤ) := by ring
    rw [hstep3] at hstep2
    exact hstep1.trans hstep2
  have h3l_dvd_L : (3 : ℤ) ^ s.length ∣ (3 : ℤ) ^ L := by
    dsimp [L]
    rw [pow_add]
    exact dvd_mul_right _ _
  have hcong_l : (2 : ℤ) ^ s.norm * (p : ℤ) - (w : ℤ) ≡
      (3 : ℤ) ^ s.length * (q₀ : ℤ) [ZMOD (3 ^ s.length : ℤ)] :=
    hcong2.of_dvd h3l_dvd_L
  have hdiv_l : (3 : ℤ) ^ s.length ∣ (2 : ℤ) ^ s.norm * (p : ℤ) - (w : ℤ) := by
    have hz : (3 : ℤ) ^ s.length * (q₀ : ℤ) ≡ 0 [ZMOD (3 ^ s.length : ℤ)] := by
      rw [Int.ModEq, Int.mul_emod_right, Int.zero_emod]
    exact Int.modEq_zero_iff_dvd.mp (hcong_l.trans hz)
  obtain ⟨aZ, haZ⟩ := hdiv_l
  have hid := three_pow_mul_backTrace s (p : ℚ)
  have haQ : (2 : ℚ) ^ s.norm * (p : ℚ) - (w : ℚ) = (3 : ℚ) ^ s.length * (aZ : ℚ) := by
    have : ((2 : ℤ) ^ s.norm * (p : ℤ) - (w : ℤ) : ℚ) = ((3 : ℤ) ^ s.length * aZ : ℚ) := by
      exact_mod_cast haZ
    push_cast at this ⊢
    exact this
  rw [haQ] at hid
  have h3ne : (3 : ℚ) ^ s.length ≠ 0 := by positivity
  have hbt_aZ : backTrace s (p : ℚ) = (aZ : ℚ) := mul_left_cancel₀ h3ne hid
  have ha_pos : 1 ≤ aZ := backTrace_int_pos_of_pos hp aZ hbt_aZ
  lift aZ to ℕ using (by omega) with a
  refine ⟨a, by exact_mod_cast ha_pos, hbt_aZ, ?_⟩
  have haZ_eq : (2 : ℤ) ^ s.norm * (p : ℤ) - (w : ℤ) = (3 : ℤ) ^ s.length * (a : ℤ) := haZ
  rw [haZ_eq] at hcong2
  have hdvd_L : (3 : ℤ) ^ L ∣ (3 : ℤ) ^ s.length * ((a : ℤ) - (q₀ : ℤ)) := by
    have := Int.modEq_iff_dvd.mp hcong2.symm
    simpa [mul_sub] using this
  have hdvd_m : (3 : ℤ) ^ m ∣ (a : ℤ) - (q₀ : ℤ) := by
    dsimp [L] at hdvd_L
    rw [pow_add] at hdvd_L
    have hpos : (0 : ℤ) < (3 : ℤ) ^ s.length := by positivity
    exact (mul_dvd_mul_iff_left (ne_of_gt hpos)).mp hdvd_L
  have hmod_m : (a : ℤ) ≡ (q₀ : ℤ) [ZMOD (3 ^ m : ℤ)] := (Int.modEq_iff_dvd.mpr hdvd_m).symm
  exact_mod_cast hmod_m

/-- **Monks Lemma 3.8** (`monks2006`), direct-ancestor form when `3 ∤ y`:
For `b ≥ 1` with `gcd(b, 6) = 1`, `n, m ∈ ℕ`, `y ≥ 1` with `3 ∤ y`, and `a₀, q₀ ∈ ℕ`, there exists
`a ≥ 1` such that `a ≡ a₀ [MOD 2^n * b]`, `a ≡ q₀ [MOD 3^m]`, and `a` is a `shortcutT`-ancestor
of `y`. -/
theorem monks_lemma_3_8_of_not_dvd_three (b : ℕ) (hb_pos : 1 ≤ b) (hb : Nat.Coprime b 6)
    (n m y a₀ q₀ : ℕ) (hy : 1 ≤ y) (hy3 : y % 3 ≠ 0) :
    ∃ a : ℕ, 1 ≤ a ∧ a % (2 ^ n * b) = a₀ % (2 ^ n * b) ∧ a % 3 ^ m = q₀ % 3 ^ m ∧
      ShortcutBacktrackReach y a := by
  obtain ⟨z, hz1, hz_dvd, hz3, hz_reach⟩ :=
    monks_lemma_3_6_of_not_dvd_three b hb_pos hb n y hy hy3
  set M : ℕ := 2 ^ n * b
  have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hb_pos
  have hb_odd : b % 2 = 1 := by
    have h2b : ¬ 2 ∣ b := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp
      (Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hb))
    omega
  have hcop3M : Nat.Coprime 3 M := by
    have h3b : Nat.Coprime 3 b := Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hb)
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right n (by decide)) h3b
  have hcop3M_int : IsCoprime (3 : ℤ) (M : ℤ) := (Nat.isCoprime_iff_coprime).2 hcop3M
  obtain ⟨tZ, vZ, htZ⟩ := hcop3M_int
  set t₀ : ℕ := Int.toNat (tZ % M)
  have ht₀_eq : (3 * t₀) % M = 1 % M := by
    have hmod : (3 : ℤ) * (t₀ : ℤ) ≡ 1 [ZMOD (M : ℤ)] := by
      have h0le : 0 ≤ tZ % (M : ℤ) := Int.emod_nonneg tZ (by positivity)
      have htn : (t₀ : ℤ) = tZ % (M : ℤ) := Int.toNat_of_nonneg h0le
      rw [htn]
      have h1 : (3 : ℤ) * (tZ % (M : ℤ)) ≡ 3 * tZ [ZMOD (M : ℤ)] := (Int.mod_modEq tZ _).mul_left 3
      have h2 : (3 : ℤ) * tZ ≡ 1 [ZMOD (M : ℤ)] := by
        rw [Int.ModEq]
        have hsub : (3 : ℤ) * tZ = 1 + (-vZ) * (M : ℤ) := by linarith
        rw [hsub, Int.add_mul_emod_self_right]
      exact h1.trans h2
    exact_mod_cast hmod
  let τ : ℕ := if t₀ % 2 = 1 then t₀ else t₀ + b
  have hτ_odd : τ % 2 = 1 := by
    dsimp [τ]
    split_ifs with ht0
    · exact ht0
    · omega
  have h3τ_modM : (3 * τ) % M = 1 % M := by
    dsimp [τ]
    split_ifs with ht0
    · exact ht₀_eq
    · by_cases hn0 : n = 0
      · have hMb : M = b := by simp [M, hn0]
        rw [hMb]
        show (3 * (t₀ + b)) % b = 1 % b
        rw [show 3 * (t₀ + b) = 3 * t₀ + b * 3 by ring, Nat.add_mul_mod_self_left, ← hMb]
        exact ht₀_eq
      · have h2M : 2 ∣ M := by
          have : n = (n - 1) + 1 := by omega
          dsimp [M]
          rw [this, pow_succ']
          exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
        have ht0_ge : 1 ≤ 3 * t₀ := by
          by_contra h0
          have h0eq : 3 * t₀ = 0 := by omega
          rw [h0eq, Nat.zero_mod] at ht₀_eq
          have hM1 : M ∣ 1 := Nat.dvd_of_mod_eq_zero ht₀_eq.symm
          have : M = 1 := Nat.eq_one_of_dvd_one hM1
          have : 2 ∣ 1 := by rw [← this]; exact h2M
          omega
        have hdvdM : M ∣ 3 * t₀ - 1 := by
          by_cases hM1 : M = 1
          · simp [hM1]
          · have hlt : 1 < M := by omega
            have h1' : (3 * t₀) % M = 1 := by rw [ht₀_eq, Nat.mod_eq_of_lt hlt]
            have hdiv := (Nat.div_add_mod (3 * t₀) M).symm
            rw [h1'] at hdiv
            exact ⟨3 * t₀ / M, by omega⟩
        obtain ⟨q2, hq2⟩ := dvd_trans h2M hdvdM
        have h1t : 1 ≤ t₀ := by omega
        omega
  have h3τ_modb : (3 * τ) % b = 1 % b := by
    have hbM : b ∣ M := dvd_mul_left b (2 ^ n)
    have h1 := congrArg (· % b) h3τ_modM
    simpa [Nat.mod_mod_of_dvd _ hbM] using h1
  set a₁ : ℕ := a₀ % 2 ^ n
  set a₂ : ℕ := (a₀ / 2 ^ n) % b
  have ha₀_mod : (a₀ : ℤ) ≡ (a₁ : ℤ) + (2 : ℤ) ^ n * (a₂ : ℤ) [ZMOD (M : ℤ)] := by
    have hdiv : a₀ = 2 ^ n * (a₀ / 2 ^ n) + a₁ := (Nat.div_add_mod a₀ (2 ^ n)).symm
    have hdivb : a₀ / 2 ^ n = b * (a₀ / 2 ^ n / b) + a₂ := (Nat.div_add_mod (a₀ / 2 ^ n) b).symm
    rw [Int.ModEq]
    have hnat : a₀ = a₁ + 2 ^ n * a₂ + (a₀ / 2 ^ n / b) * M := by
      dsimp [M]
      calc a₀ = 2 ^ n * (b * (a₀ / 2 ^ n / b) + a₂) + a₁ := by rw [← hdivb, ← hdiv]
        _ = a₁ + 2 ^ n * a₂ + (a₀ / 2 ^ n / b) * (2 ^ n * b) := by ring
    have heq : (a₀ : ℤ) = ((a₁ : ℤ) + (2 : ℤ) ^ n * (a₂ : ℤ)) +
        ((a₀ / 2 ^ n / b : ℕ) : ℤ) * (M : ℤ) := by exact_mod_cast hnat
    rw [heq, Int.add_mul_emod_self_right]
  obtain ⟨ts, hts_sort, hts_lt, hts_eq⟩ := monks_lemma_2_7 n τ hτ_odd (-(a₁ : ℤ))
  have hts_diff : (2 : ℤ) ^ n ∣ bernsteinSum τ ts - (-(a₁ : ℤ)) :=
    Int.modEq_iff_dvd.mp hts_eq.symm
  obtain ⟨i₁, hi₁⟩ := hts_diff
  have hts_repr : bernsteinSum τ ts = -(a₁ : ℤ) + (2 : ℤ) ^ n * i₁ := by linarith
  have hne_b : NeZero b := ⟨by omega⟩
  set targetK : ℤ := -((3 : ℤ) ^ ts.length * (-(a₂ : ℤ) - i₁))
  obtain ⟨s₂, hs₂_len, _, hs₂_sum⟩ := monks_lemma_3_5_ii b hb 0 0 targetK
  set us := s₂.exponents
  have hus_len : 1 ≤ us.length := by
    rw [FeasibleVec.exponents_length]; exact hs₂_len
  have hus_sort : us.Pairwise (· < ·) := s₂.exponents_pairwise
  have hτ_inv_b : (τ : ZMod b) = (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) := by
    have h3τZ : (3 : ZMod b) * (τ : ZMod b) = 1 := by
      have : ((3 * τ : ℕ) : ZMod b) = ((1 : ℕ) : ZMod b) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr h3τ_modb
      push_cast at this; exact this
    have h3u : (3 : ZMod b) = ((unit3 b hb : (ZMod b)ˣ) : ZMod b) := rfl
    apply (unit3 b hb).isUnit.mul_left_cancel
    rw [← h3u, h3τZ, h3u, ← Units.val_mul]
    simp
  have hus_zmod : (bernsteinSum τ us : ZMod b) = -(targetK : ZMod b) := by
    rw [← hs₂_sum]
    unfold bernsteinSum
    push_cast
    clear hs₂_sum hs₂_len hts_repr hts_eq hts_lt hts_sort
    induction us.zipIdx with
    | nil => simp
    | cons p ps ihp =>
      simp only [List.map_cons, List.sum_cons, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, Int.cast_natCast, hτ_inv_b, ihp]
  have hus_cong_b : (τ : ℤ) ^ ts.length * bernsteinSum τ us ≡ -(a₂ : ℤ) - i₁ [ZMOD (b : ℤ)] := by
    have hZ : (((τ : ℤ) ^ ts.length * bernsteinSum τ us : ℤ) : ZMod b) =
        ((-(a₂ : ℤ) - i₁ : ℤ) : ZMod b) := by
      push_cast
      rw [hus_zmod, hτ_inv_b]
      dsimp [targetK]
      push_cast
      have h3inv3 : (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) * (3 : ZMod b) = 1 := by
        rw [← unit3_val b hb, ← Units.val_mul]; simp
      calc (((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) ^ ts.length *
            (- -((3 : ZMod b) ^ ts.length * (-(a₂ : ZMod b) - (i₁ : ZMod b))))
          = ((((unit3 b hb)⁻¹ : (ZMod b)ˣ) : ZMod b) * (3 : ZMod b)) ^ ts.length *
              (-(a₂ : ZMod b) - (i₁ : ZMod b)) := by rw [mul_pow]; ring
        _ = -(a₂ : ZMod b) - (i₁ : ZMod b) := by rw [h3inv3, one_pow, one_mul]
    exact (ZMod.intCast_eq_intCast_iff _ _ b).mp hZ
  obtain ⟨i₂, hi₂⟩ := Int.modEq_iff_dvd.mp hus_cong_b.symm
  have hus_repr : (τ : ℤ) ^ ts.length * bernsteinSum τ us = -(a₂ : ℤ) - i₁ + (b : ℤ) * i₂ := by
    linarith
  let w : List ℕ := ts ++ us.map (· + n)
  have hw_sort : w.Pairwise (· < ·) := by
    dsimp [w]
    rw [List.pairwise_append]
    refine ⟨hts_sort, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact hus_sort.imp (fun h => by omega)
    · intro x hx y hy
      rcases List.mem_map.mp hy with ⟨u, _, rfl⟩
      have := hts_lt x hx
      omega
  have hw_sum : bernsteinSum τ w =
      bernsteinSum τ ts + (2 : ℤ) ^ n * ((τ : ℤ) ^ ts.length * bernsteinSum τ us) := by
    dsimp [w, bernsteinSum]
    have hzip : (ts ++ us.map (· + n)).zipIdx =
        ts.zipIdx ++ ((us.map (· + n)).zipIdx ts.length) := by
      simp [List.zipIdx_append]
    rw [hzip, List.map_append, List.sum_append]
    congr 1
    have hmap : ∀ (k : ℕ) (xs : List ℕ),
        (((xs.map (· + n)).zipIdx k).map fun (e, i) => (2 : ℤ) ^ e * (τ : ℤ) ^ (i + 1)).sum =
          (2 : ℤ) ^ n * ((τ : ℤ) ^ k *
            ((xs.zipIdx.map fun (e, i) => (2 : ℤ) ^ e * (τ : ℤ) ^ (i + 1)).sum)) := by
      intro k xs
      induction xs generalizing k with
      | nil => simp
      | cons x xs ihx =>
        rw [List.map_cons, List.zipIdx_cons, List.map_cons, List.sum_cons, ihx (k + 1)]
        rw [List.zipIdx_cons, List.map_cons, List.sum_cons]
        simp only [Nat.zero_add, pow_one]
        have hexp : x + n = n + x := by omega
        rw [hexp, pow_add, pow_succ' (τ : ℤ) k]
        have hpull : ∀ (c : ℕ) (ys : List ℕ),
            ((ys.zipIdx c).map fun (e, i) => (2 : ℤ) ^ e * (τ : ℤ) ^ (i + 1)).sum =
              (τ : ℤ) ^ c * ((ys.zipIdx.map fun (e, i) => (2 : ℤ) ^ e * (τ : ℤ) ^ (i + 1)).sum) := by
          intro c ys
          induction ys generalizing c with
          | nil => simp
          | cons y ys ihy =>
            rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ihy (c + 1)]
            rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ihy 1]
            simp only [Nat.zero_add, pow_one]
            rw [pow_succ']
            ring
        rw [hpull 1 xs]
        ring
    exact hmap ts.length us
  have hw_cong_M : bernsteinSum τ w ≡ -(a₀ : ℤ) [ZMOD (M : ℤ)] := by
    rw [hw_sum, hts_repr, hus_repr]
    have hcalc : -(a₁ : ℤ) + (2 : ℤ) ^ n * i₁ + (2 : ℤ) ^ n * (-(a₂ : ℤ) - i₁ + (b : ℤ) * i₂) =
        -((a₁ : ℤ) + (2 : ℤ) ^ n * (a₂ : ℤ)) + i₂ * (M : ℤ) := by
      dsimp [M]; ring
    rw [hcalc]
    have hm1 : -((a₁ : ℤ) + (2 : ℤ) ^ n * (a₂ : ℤ)) + i₂ * (M : ℤ) ≡
        -((a₁ : ℤ) + (2 : ℤ) ^ n * (a₂ : ℤ)) [ZMOD (M : ℤ)] := by
      rw [Int.ModEq, Int.add_mul_emod_self_right]
    exact hm1.trans ha₀_mod.symm.neg
  obtain ⟨s₁, hs₁_len_eq, hs₁_bt⟩ := monks_lemma_3_5_i w hw_sort
  have hs₁_len : 1 ≤ s₁.length := by
    rw [hs₁_len_eq]
    dsimp [w]
    rw [List.length_append, List.length_map]
    omega
  obtain ⟨p₀, hp₀3, hp₀_prop⟩ := monks_lemma_3_7 s₁ hs₁_len m q₀
  obtain ⟨n₂, _, hn₂_mod⟩ :=
    two_primitive_root_three_pow (s₁.length + m) (by omega) z p₀ hz3 hp₀3
  set p : ℕ := 2 ^ n₂ * z
  have hp1 : 1 ≤ p := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hz1
  obtain ⟨a, ha1, ha_bt, ha_mod_3⟩ := hp₀_prop p hp1 hn₂_mod
  have ha_mod_M : a % M = a₀ % M := by
    have hp_dvd : M ∣ p := dvd_mul_of_dvd_right hz_dvd (2 ^ n₂)
    have hQ := hs₁_bt (p : ℚ)
    rw [ha_bt] at hQ
    have hne_M : NeZero M := ⟨by omega⟩
    let u3M : (ZMod M)ˣ := ZMod.unitOfCoprime 3 hcop3M
    have h3τM : (3 : ZMod M) * (τ : ZMod M) = 1 := by
      have : ((3 * τ : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr h3τ_modM
      push_cast at this; exact this
    have h3_eq_sum : (3 : ℚ) ^ w.length * (a : ℚ) =
        (2 : ℚ) ^ s₁.norm * (p : ℚ) - (3 : ℚ) ^ w.length * powTwoDivThreeSum w := by
      have h3ne : (3 : ℚ) ^ w.length ≠ 0 := by positivity
      calc (3 : ℚ) ^ w.length * (a : ℚ)
          = (3 : ℚ) ^ w.length * ((2 : ℚ) ^ s₁.norm / (3 : ℚ) ^ w.length * (p : ℚ) -
              powTwoDivThreeSum w) := by rw [hQ]
        _ = _ := by field_simp [h3ne]
    have hsum_int : ∀ (k : ℕ) (xs : List ℕ),
        ∃ W : ℤ, (3 : ℚ) ^ (k + xs.length) *
          ((xs.zipIdx k).map fun (e, i) => (2 : ℚ) ^ e / (3 : ℚ) ^ (i + 1)).sum = (W : ℚ) ∧
          (W : ZMod M) = (3 : ZMod M) ^ (k + xs.length) *
            ((xs.zipIdx k).map fun (e, i) =>
              (2 : ZMod M) ^ e * (τ : ZMod M) ^ (i + 1)).sum := by
      intro k xs
      induction xs generalizing k with
      | nil => exact ⟨0, by simp, by simp⟩
      | cons x xs ihx =>
        obtain ⟨W', hWQ, hWM⟩ := ihx (k + 1)
        have hexp : k + (x :: xs).length = (k + 1) + xs.length := by simp; omega
        refine ⟨(2 : ℤ) ^ x * (3 : ℤ) ^ xs.length + W', ?_, ?_⟩
        · rw [List.zipIdx_cons, List.map_cons, List.sum_cons, mul_add, hexp]
          have hterm : (3 : ℚ) ^ ((k + 1) + xs.length) * ((2 : ℚ) ^ x / (3 : ℚ) ^ (k + 1)) =
              ((2 : ℤ) ^ x * (3 : ℤ) ^ xs.length : ℚ) := by
            rw [pow_add (3 : ℚ) (k + 1) xs.length]
            have h3ne : (3 : ℚ) ^ (k + 1) ≠ 0 := by positivity
            field_simp [h3ne]
            push_cast; ring
          rw [hterm, hWQ]
          push_cast; ring
        · rw [List.zipIdx_cons, List.map_cons, List.sum_cons, mul_add, hexp]
          have htermM : (3 : ZMod M) ^ ((k + 1) + xs.length) * ((2 : ZMod M) ^ x * (τ : ZMod M) ^ (k + 1)) =
              (2 : ZMod M) ^ x * (3 : ZMod M) ^ xs.length := by
            rw [pow_add (3 : ZMod M) (k + 1) xs.length]
            calc (3 : ZMod M) ^ (k + 1) * (3 : ZMod M) ^ xs.length *
                  ((2 : ZMod M) ^ x * (τ : ZMod M) ^ (k + 1))
                = ((3 : ZMod M) * (τ : ZMod M)) ^ (k + 1) *
                    ((2 : ZMod M) ^ x * (3 : ZMod M) ^ xs.length) := by rw [mul_pow]; ring
              _ = _ := by rw [h3τM, one_pow, one_mul]
          push_cast
          rw [htermM, hWM]
    obtain ⟨W, hWQ, hWM⟩ := hsum_int 0 w
    simp only [Nat.zero_add] at hWQ hWM
    have hZ_eq : (3 : ℤ) ^ w.length * (a : ℤ) = (2 : ℤ) ^ s₁.norm * (p : ℤ) - W := by
      have hq : ((3 : ℤ) ^ w.length * (a : ℤ) : ℚ) = ((2 : ℤ) ^ s₁.norm * (p : ℤ) - W : ℚ) := by
        push_cast
        rw [← hWQ]
        exact h3_eq_sum
      exact_mod_cast hq
    have hpZ_zero : (p : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff p M).mpr hp_dvd
    have hw_zmod : (bernsteinSum τ w : ZMod M) = -(a₀ : ZMod M) := by
      have hcast := (ZMod.intCast_eq_intCast_iff (bernsteinSum τ w) (-(a₀ : ℤ)) M).mpr hw_cong_M
      simpa using hcast
    have hW_zmod : (W : ZMod M) = (3 : ZMod M) ^ w.length * -(a₀ : ZMod M) := by
      rw [hWM, ← hw_zmod]
      congr 1
      unfold bernsteinSum
      clear hZ_eq hw_zmod hpZ_zero hWM hWQ W
      induction w.zipIdx with
      | nil => simp
      | cons p ps ihp =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_pow,
          Int.cast_ofNat, Int.cast_natCast, ihp]
    have hmod_a : (3 : ZMod M) ^ w.length * (a : ZMod M) = (3 : ZMod M) ^ w.length * (a₀ : ZMod M) := by
      have hz := congrArg (Int.cast (R := ZMod M)) hZ_eq
      push_cast at hz
      rw [hpZ_zero, mul_zero, zero_sub, hW_zmod] at hz
      simpa using hz
    have h3uM : IsUnit ((3 : ZMod M) ^ w.length) := by
      have : IsUnit (3 : ZMod M) := by
        have h : (3 : ZMod M) = (u3M : ZMod M) := rfl
        rw [h]; exact u3M.isUnit
      exact this.pow w.length
    exact (ZMod.natCast_eq_natCast_iff a a₀ M).mp (h3uM.mul_left_cancel hmod_a)
  let s : FeasibleVec := s₁.concat ⟨n₂, []⟩
  have hs_bt : backTrace s (z : ℚ) = (a : ℚ) := by
    dsimp [s]
    rw [monks_lemma_2_3]
    simpa [backTrace, p] using ha_bt
  have ha_reach_z : ShortcutBacktrackReach z a := (monks_lemma_2_1 hz1 ha1 hs_bt).2.1
  obtain ⟨t₁, ht₁⟩ := ha_reach_z
  obtain ⟨t₂, ht₂⟩ := hz_reach
  refine ⟨a, ha1, ha_mod_M, ha_mod_3, t₁ + t₂, ?_⟩
  rw [add_comm t₁ t₂, Function.iterate_add_apply, ht₁, ht₂]

/-- **Monks Lemma 3.8** (`monks2006`):
For `b ≥ 1` with `gcd(b, 6) = 1`, `n, m ∈ ℕ`, `x ≥ 1`, and `a₀, q₀ ∈ ℕ`, there exists `a ≥ 1`
such that `a ≡ a₀ [MOD 2^n * b]`, `a ≡ q₀ [MOD 3^m]`, and `x` merges with `a`. -/
theorem monks_lemma_3_8 (b : ℕ) (hb_pos : 1 ≤ b) (hb : Nat.Coprime b 6)
    (n m x a₀ q₀ : ℕ) (hx : 1 ≤ x) :
    ∃ a : ℕ, 1 ≤ a ∧ a % (2 ^ n * b) = a₀ % (2 ^ n * b) ∧ a % 3 ^ m = q₀ % 3 ^ m ∧
      MergesWith x a := by
  obtain ⟨k₀, hy3⟩ := monks_lemma_3_2 x hx
  set y : ℕ := shortcutT^[k₀] x
  have hy1 : 1 ≤ y := shortcutT_iter_pos k₀ hx
  obtain ⟨a, ha1, hmodM, hmod3, t, ht⟩ :=
    monks_lemma_3_8_of_not_dvd_three b hb_pos hb n m y a₀ q₀ hy1 hy3
  exact ⟨a, ha1, hmodM, hmod3, k₀, t, ht.symm⟩

/-! ## 5. Main Theorem 1.1, Corollaries 1.2–1.3, Minimal AP `9 + 14·ℕ`, and `> 2^27` Witness -/

/-- Factor any positive integer `B ≥ 1` into `2^n * 3^m * b` with `gcd(b, 6) = 1`. -/
private theorem factor_two_three_coprime6 :
    ∀ B : ℕ, 1 ≤ B → ∃ n m b : ℕ, 1 ≤ b ∧ Nat.Coprime b 6 ∧ B = 2 ^ n * 3 ^ m * b := by
  intro B
  refine Nat.strongRecOn (motive := fun k => 1 ≤ k →
    ∃ n m b : ℕ, 1 ≤ b ∧ Nat.Coprime b 6 ∧ k = 2 ^ n * 3 ^ m * b) B ?_
  intro k ih hk
  by_cases h2 : k % 2 = 0
  · obtain ⟨n, m, b, hb1, hbcop, hkeq⟩ := ih (k / 2) (Nat.div_lt_self hk (by decide)) (by omega)
    refine ⟨n + 1, m, b, hb1, hbcop, ?_⟩
    have hk2 : k = 2 * (k / 2) := by omega
    calc k = 2 * (2 ^ n * 3 ^ m * b) := by rw [← hkeq, ← hk2]
      _ = 2 ^ (n + 1) * 3 ^ m * b := by rw [pow_succ']; ring
  · by_cases h3 : k % 3 = 0
    · obtain ⟨n, m, b, hb1, hbcop, hkeq⟩ := ih (k / 3) (Nat.div_lt_self hk (by decide)) (by omega)
      refine ⟨n, m + 1, b, hb1, hbcop, ?_⟩
      have hk3 : k = 3 * (k / 3) := by omega
      calc k = 3 * (2 ^ n * 3 ^ m * b) := by rw [← hkeq, ← hk3]
        _ = 2 ^ n * 3 ^ (m + 1) * b := by rw [pow_succ']; ring
    · refine ⟨0, 0, k, hk, ?_, by simp⟩
      have hc2 : Nat.Coprime k 2 := Nat.Coprime.symm (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.2 (by omega))
      have hc3 : Nat.Coprime k 3 := Nat.Coprime.symm (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.2 (by omega))
      simpa using hc2.mul_right hc3

private theorem crt_ap_member (A B : ℕ) (hB : 1 ≤ B) (r n m b : ℕ)
    (hrB_gt : A + B < r * B) (hbcop : Nat.Coprime b 6) (hrBeq : r * B = 2 ^ n * 3 ^ m * b)
    {a : ℕ} (ha1 : 1 ≤ a) (hmod2b : a % (2 ^ n * b) = (A + B) % (2 ^ n * b))
    (hmod3 : a % 3 ^ m = (A + B) % 3 ^ m) :
    ∃ k : ℕ, 1 ≤ k ∧ a = A + B * k := by
  have hcop_pow : Nat.Coprime (2 ^ n * b) (3 ^ m) := by
    have h2 : Nat.Coprime (2 ^ n) (3 ^ m) := Nat.Coprime.pow n m (by decide)
    have hb3 : Nat.Coprime b (3 ^ m) :=
      Nat.Coprime.pow_right m (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hbcop)
    exact h2.mul_left hb3
  have hdvd_2b : (2 ^ n * b : ℤ) ∣ (a : ℤ) - ((A + B : ℕ) : ℤ) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod2b).symm
  have hdvd_3 : (3 ^ m : ℤ) ∣ (a : ℤ) - ((A + B : ℕ) : ℤ) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod3).symm
  have hdvd_prod : (2 ^ n * b * 3 ^ m : ℤ) ∣ (a : ℤ) - ((A + B : ℕ) : ℤ) :=
    ((Nat.isCoprime_iff_coprime).2 hcop_pow).mul_dvd hdvd_2b hdvd_3
  have hrBZ : (r * B : ℤ) = (2 ^ n * b * 3 ^ m : ℤ) := by
    have : r * B = 2 ^ n * b * 3 ^ m := by rw [hrBeq]; ring
    exact_mod_cast this
  rw [← hrBZ] at hdvd_prod
  obtain ⟨k₁, hk₁⟩ := hdvd_prod
  have hk₁_nonneg : 0 ≤ k₁ := by
    by_contra hlt
    have hk_neg : k₁ ≤ -1 := by omega
    have h1 : (r * B : ℤ) * k₁ ≤ -(r * B : ℤ) := by
      have hrBpos : (0 : ℤ) ≤ (r * B : ℤ) := by positivity
      nlinarith
    have ha_le0 : (a : ℤ) ≤ ((A + B : ℕ) : ℤ) - (r * B : ℤ) := by linarith
    have hgt : ((A + B : ℕ) : ℤ) < (r * B : ℤ) := by exact_mod_cast hrB_gt
    have ha_pos : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha1
    omega
  lift k₁ to ℕ using hk₁_nonneg with k₁N
  refine ⟨1 + r * k₁N, by omega, ?_⟩
  have hZ : (a : ℤ) = ((A + B * (1 + r * k₁N) : ℕ) : ℤ) := by
    push_cast at hk₁ ⊢
    linarith
  exact_mod_cast hZ

/-- **Monks Theorem 1.1** (`monks2006`):
For every arithmetic progression `A + B·ℕ` (`B ≥ 1`) and every `x ≥ 1`, there exists `k ≥ 1`
such that `x` merges with `A + B * k`. -/
theorem monks_theorem_1_1 (A B : ℕ) (hB : 1 ≤ B) (x : ℕ) (hx : 1 ≤ x) :
    ∃ k : ℕ, 1 ≤ k ∧ MergesWith x (A + B * k) := by
  set r : ℕ := A / B + 2
  have hr1 : 1 ≤ r := Nat.le_add_left 1 _
  have hrB_gt : A + B < r * B := by
    have hlt : A < B * (A / B + 1) := Nat.lt_mul_div_succ A (by omega : 0 < B)
    have hlt2 : A + B < B * (A / B + 1) + B := Nat.add_lt_add_right hlt B
    calc A + B < B * (A / B + 1) + B := hlt2
      _ = r * B := by dsimp [r]; ring
  obtain ⟨n, m, b, hb1, hbcop, hrBeq⟩ := factor_two_three_coprime6 (r * B) (Nat.mul_pos hr1 hB)
  obtain ⟨a, ha1, hmod2b, hmod3, hmerge⟩ := monks_lemma_3_8 b hb1 hbcop n m x (A + B) (A + B) hx
  obtain ⟨k, hk1, rfl⟩ := crt_ap_member A B hB r n m b hrB_gt hbcop hrBeq ha1 hmod2b hmod3
  exact ⟨k, hk1, hmerge⟩

/-- **Monks Direct Ancestor Reachability on `3 ∤ x`:**
Whenever `x ≥ 1` and `x % 3 ≠ 0`, `x` has an explicit ancestor `A + B * k` (`k ≥ 1`) under both
`shortcutT` and `collatzStep`. -/
theorem monks_theorem_1_1_coprime3_ancestor (A B : ℕ) (hB : 1 ≤ B) (x : ℕ) (hx : 1 ≤ x)
    (hx3 : x % 3 ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ ShortcutBacktrackReach x (A + B * k) ∧ BacktrackReach x (A + B * k) := by
  set r : ℕ := A / B + 2
  have hr1 : 1 ≤ r := Nat.le_add_left 1 _
  have hrB_gt : A + B < r * B := by
    have hlt : A < B * (A / B + 1) := Nat.lt_mul_div_succ A (by omega : 0 < B)
    have hlt2 : A + B < B * (A / B + 1) + B := Nat.add_lt_add_right hlt B
    calc A + B < B * (A / B + 1) + B := hlt2
      _ = r * B := by dsimp [r]; ring
  obtain ⟨n, m, b, hb1, hbcop, hrBeq⟩ := factor_two_three_coprime6 (r * B) (Nat.mul_pos hr1 hB)
  obtain ⟨a, ha1, hmod2b, hmod3, hreach⟩ :=
    monks_lemma_3_8_of_not_dvd_three b hb1 hbcop n m x (A + B) (A + B) hx hx3
  obtain ⟨k, hk1, rfl⟩ := crt_ap_member A B hB r n m b hrB_gt hbcop hrBeq ha1 hmod2b hmod3
  exact ⟨k, hk1, hreach, shortcutBacktrackReach_implies_backtrackReach hreach⟩

/-- **Why Monks Theorem 1.1 uses merging rather than pure backward reachability:**
When `3 ∣ B` and `3 ∤ A` (e.g., `1 + 3·ℕ`), `n = 3` has NO ancestor in `A + B·ℕ` under either
`shortcutT` or `collatzStep`, because `3 ∣ T(m) → 3 ∣ m`. -/
theorem monks_ap_no_ancestor_when_three_dvd_B :
    ∀ k t : ℕ, shortcutT^[t] (1 + 3 * k) ≠ 3 ∧ collatzStep^[t] (1 + 3 * k) ≠ 3 := by
  have hinv_short : ∀ t m : ℕ, (shortcutT^[t] m) % 3 = 0 → m % 3 = 0 := by
    intro t
    induction t with
    | zero => intro m hm; simpa using hm
    | succ t ih =>
      intro m hm
      rw [Function.iterate_succ_apply] at hm
      have hs := ih (shortcutT m) hm
      unfold shortcutT shortcutStep at hs
      split at hs <;> omega
  have hinv_col : ∀ t m : ℕ, (collatzStep^[t] m) % 3 = 0 → m % 3 = 0 := by
    intro t
    induction t with
    | zero => intro m hm; simpa using hm
    | succ t ih =>
      intro m hm
      rw [Function.iterate_succ_apply] at hm
      have hs := ih (collatzStep m) hm
      unfold collatzStep at hs
      split at hs <;> omega
  intro k t
  constructor
  · intro heq
    have h3 : (shortcutT^[t] (1 + 3 * k)) % 3 = 0 := by rw [heq]
    have h0 := hinv_short t (1 + 3 * k) h3
    omega
  · intro heq
    have h3 : (collatzStep^[t] (1 + 3 * k)) % 3 = 0 := by rw [heq]
    have h0 := hinv_col t (1 + 3 * k) h3
    omega

/-- Helper: if `CollatzMergesWith x y` and `CollatzReachesOne y`, then `CollatzReachesOne x`. -/
theorem collatzReachesOne_of_collatzMergesWith {x y : ℕ}
    (hm : CollatzMergesWith x y) (hy : CollatzReachesOne y) : CollatzReachesOne x := by
  obtain ⟨k, j, hkj⟩ := hm
  obtain ⟨s, hs⟩ := hy
  rw [← collatzStep_iter_eq] at hs
  by_cases hle : j ≤ s
  · refine ⟨k + (s - j), ?_⟩
    rw [← collatzStep_iter_eq, add_comm k (s - j), Function.iterate_add_apply, hkj,
      ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hs]
  · have hlt : s ≤ j := by omega
    have hcyc : ∀ r : ℕ, ∃ d ≤ 2, collatzStep^[d] (collatzStep^[r] 1) = 1 := by
      intro r
      have h124 : collatzStep^[r] 1 = 1 ∨ collatzStep^[r] 1 = 2 ∨ collatzStep^[r] 1 = 4 := by
        induction r with
        | zero => exact Or.inl rfl
        | succ r ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with h | h | h <;> rw [h] <;> decide
      rcases h124 with h | h | h
      · exact ⟨0, by decide, by simp [h]⟩
      · exact ⟨1, by decide, by rw [h]; decide⟩
      · exact ⟨2, by decide, by rw [h]; decide⟩
    have hj_eq : collatzStep^[j] y = collatzStep^[j - s] 1 := by
      rw [← hs, ← Function.iterate_add_apply, Nat.sub_add_cancel hlt]
    obtain ⟨d, _, hd⟩ := hcyc (j - s)
    refine ⟨k + d, ?_⟩
    rw [← collatzStep_iter_eq, add_comm k d, Function.iterate_add_apply, hkj, hj_eq, hd]

/-- **Monks Main Sufficiency Equivalence (`monks_ap_sufficiency_iff`, `monks2006` Theorem 1.1):**
For EVERY arithmetic progression `A + B·ℕ` (`B ≥ 1`), the `3x + 1` conjecture holds on all
positive integers if and only if it holds on every positive element of `A + B·ℕ`. -/
theorem monks_ap_sufficiency_iff (A B : ℕ) (hB : 1 ≤ B) :
    (∀ m : ℕ, 1 ≤ m → CollatzReachesOne m) ↔
      (∀ k : ℕ, 1 ≤ A + B * k → CollatzReachesOne (A + B * k)) := by
  constructor
  · intro h k hk
    exact h (A + B * k) hk
  · intro hap m hm
    obtain ⟨k, hk1, hmerge⟩ := monks_theorem_1_1 A B hB m hm
    have hpos : 1 ≤ A + B * k := by nlinarith
    exact collatzReachesOne_of_collatzMergesWith (mergesWith_implies_collatzMergesWith hmerge)
      (hap k hpos)

/-- Clean `A ≥ 1` corollary: `(∀ m ≥ 1, CollatzReachesOne m) ↔ (∀ k, CollatzReachesOne (A + B * k))`. -/
theorem monks_ap_sufficiency_pos_iff (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    (∀ m : ℕ, 1 ≤ m → CollatzReachesOne m) ↔
      (∀ k : ℕ, CollatzReachesOne (A + B * k)) := by
  rw [monks_ap_sufficiency_iff A B hB]
  constructor
  · intro h k; exact h k (by omega)
  · intro h k _; exact h k

/-- **Monks Corollary 1.2** (`monks2006`, Divergent Orbits Conjecture sufficiency):
Every `A + B·ℕ` (`B ≥ 1`) is sufficient for the Divergent Orbits Conjecture: all `m ≥ 1` have
bounded `collatzStep`-orbits iff all positive elements of `A + B·ℕ` have bounded orbits. -/
theorem monks_corollary_1_2 (A B : ℕ) (hB : 1 ≤ B) :
    (∀ x : ℕ, 1 ≤ x → ∃ M : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ M) ↔
      (∀ k : ℕ, 1 ≤ A + B * k → ∃ M : ℕ, ∀ j : ℕ, collatzStep^[j] (A + B * k) ≤ M) := by
  constructor
  · intro h k hk
    exact h (A + B * k) hk
  · intro hap x hx
    obtain ⟨k, hk1, hmerge⟩ := monks_theorem_1_1 A B hB x hx
    have hpos : 1 ≤ A + B * k := by nlinarith
    obtain ⟨kx, jy, hkj⟩ := mergesWith_implies_collatzMergesWith hmerge
    obtain ⟨M, hM⟩ := hap k hpos
    -- Bound the first `kx` steps of `x` plus `M`
    have hpref : ∃ M₀ : ℕ, ∀ j < kx, collatzStep^[j] x ≤ M₀ := by
      clear hM hkj
      induction kx with
      | zero => exact ⟨0, fun j hj => by omega⟩
      | succ kx ih =>
        obtain ⟨M₀, hM₀⟩ := ih
        refine ⟨max M₀ (collatzStep^[kx] x), fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact le_trans (hM₀ j hlt) (le_max_left _ _)
        · exact le_max_right _ _
    obtain ⟨M₀, hM₀⟩ := hpref
    refine ⟨max M₀ M, fun j => ?_⟩
    by_cases hlt : j < kx
    · exact le_trans (hM₀ j hlt) (le_max_left _ _)
    · have hge : kx ≤ j := by omega
      have hval : collatzStep^[j] x = collatzStep^[jy + (j - kx)] (A + B * k) := by
        calc collatzStep^[j] x = collatzStep^[(j - kx) + kx] x := by rw [Nat.sub_add_cancel hge]
          _ = collatzStep^[j - kx] (collatzStep^[kx] x) := Function.iterate_add_apply collatzStep (j - kx) kx x
          _ = collatzStep^[j - kx] (collatzStep^[jy] (A + B * k)) := by rw [hkj]
          _ = collatzStep^[(j - kx) + jy] (A + B * k) := (Function.iterate_add_apply collatzStep (j - kx) jy (A + B * k)).symm
          _ = collatzStep^[jy + (j - kx)] (A + B * k) := by rw [add_comm]
      rw [hval]
      exact le_trans (hM (jy + (j - kx))) (le_max_right _ _)

/-- Predicate: `y` lies on a nontrivial `collatzStep`-cycle (`y ≥ 1`, `collatzStep^[p] y = y` for
some `p ≥ 1`, and `y ∉ {1, 2, 4}`). -/
def IsNontrivialCollatzCycle (y : ℕ) : Prop :=
  1 ≤ y ∧ (∃ p : ℕ, 1 ≤ p ∧ collatzStep^[p] y = y) ∧ y ≠ 1 ∧ y ≠ 2 ∧ y ≠ 4

/-- **Monks Corollary 1.3** (`monks2006`, Nontrivial Cycles Conjecture sufficiency):
No positive integer lies on a nontrivial cycle iff no positive element of `A + B·ℕ` enters a
nontrivial cycle. -/
theorem monks_corollary_1_3 (A B : ℕ) (hB : 1 ≤ B) :
    (¬ ∃ x : ℕ, IsNontrivialCollatzCycle x) ↔
      (¬ ∃ k y : ℕ, 1 ≤ A + B * k ∧ IsNontrivialCollatzCycle y ∧ ∃ t : ℕ, collatzStep^[t] (A + B * k) = y) := by
  constructor
  · rintro hno ⟨k, y, _, hy, _⟩
    exact hno ⟨y, hy⟩
  · rintro hap ⟨x, hx1, ⟨p, hp1, hper⟩, hxne1, hxne2, hxne4⟩
    obtain ⟨k, hk1, hmerge⟩ := monks_theorem_1_1 A B hB x hx1
    have hpos : 1 ≤ A + B * k := by nlinarith
    obtain ⟨kx, jy, hkj⟩ := mergesWith_implies_collatzMergesWith hmerge
    set y := collatzStep^[kx] x
    have hy1 : 1 ≤ y := by
      dsimp [y]
      rw [collatzStep_iter_eq]
      exact iterCollatz_pos kx x hx1
    have hy_per : collatzStep^[p] y = y := by
      dsimp [y]
      rw [← Function.iterate_add_apply, add_comm p kx, Function.iterate_add_apply, hper]
    have hy_not_triv : y ≠ 1 ∧ y ≠ 2 ∧ y ≠ 4 := by
      have hmul : ∀ m : ℕ, collatzStep^[p * m] x = x := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
      have hle : kx ≤ p * (kx + 1) := by nlinarith
      have hback : collatzStep^[p * (kx + 1) - kx] y = x := by
        dsimp [y]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
        exact hmul (kx + 1)
      have htriv_step : ∀ n : ℕ, n = 1 ∨ n = 2 ∨ n = 4 →
          ∀ r : ℕ, collatzStep^[r] n = 1 ∨ collatzStep^[r] n = 2 ∨ collatzStep^[r] n = 4 := by
        intro n hn r
        induction r with
        | zero => exact hn
        | succ r ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with h | h | h <;> rw [h] <;> decide
      refine ⟨?_, ?_, ?_⟩ <;> intro heq <;>
      · have := htriv_step y (by simp [heq]) (p * (kx + 1) - kx)
        rw [hback] at this
        rcases this with h | h | h <;> contradiction
    exact hap ⟨k, y, hpos, ⟨hy1, ⟨p, hp1, hy_per⟩, hy_not_triv⟩, jy, hkj.symm⟩

/-! ## 6. Minimal Non-Trivial Progression `9 + 14·ℕ` and Concrete `> 2^27` Witness -/

/-- Minimal non-trivial progression `9 + 14·ℕ` (`A = 9, B = 14`) is unconditionally sufficient for
the Collatz conjecture. -/
theorem monks_minimal_ap_9_14_sufficient :
    (∀ m : ℕ, 1 ≤ m → CollatzReachesOne m) ↔
      (∀ k : ℕ, CollatzReachesOne (9 + 14 * k)) :=
  monks_ap_sufficiency_pos_iff 9 14 (by decide) (by decide)

/-- Explicit concrete witness strictly above `2^27`:
`n = 2^28 + 1 = 268,435,457` is directly reached in `3` `shortcutT` steps (`6` `collatzStep`s)
from `9 + 14 * 5681173 = 79,536,431 ∈ 9 + 14·ℕ`. -/
theorem monks_above_sieve_witness :
    2 ^ 27 < 2 ^ 28 + 1 ∧
    shortcutT^[3] (9 + 14 * 5681173) = 2 ^ 28 + 1 ∧
    collatzStep^[6] (9 + 14 * 5681173) = 2 ^ 28 + 1 ∧
    BacktrackReach (2 ^ 28 + 1) (9 + 14 * 5681173) := by
  have hlt : 2 ^ 27 < 2 ^ 28 + 1 := by norm_num
  have hshort : shortcutT^[3] (9 + 14 * 5681173) = 2 ^ 28 + 1 := by
    have h0 : 9 + 14 * 5681173 = 79536431 := by norm_num
    rw [h0]
    have hs1 : shortcutT 79536431 = 119304647 := by
      unfold shortcutT shortcutStep; norm_num
    have hs2 : shortcutT 119304647 = 178956971 := by
      unfold shortcutT shortcutStep; norm_num
    have hs3 : shortcutT 178956971 = 2 ^ 28 + 1 := by
      unfold shortcutT shortcutStep; norm_num
    rw [Function.iterate_succ_apply, hs1, Function.iterate_succ_apply, hs2,
      Function.iterate_one, hs3]
  have hcol : collatzStep^[6] (9 + 14 * 5681173) = 2 ^ 28 + 1 := by
    have h0 : 9 + 14 * 5681173 = 79536431 := by norm_num
    rw [h0]
    have hc1 : collatzStep 79536431 = 238609294 := by unfold collatzStep; norm_num
    have hc2 : collatzStep 238609294 = 119304647 := by unfold collatzStep; norm_num
    have hc3 : collatzStep 119304647 = 357913942 := by unfold collatzStep; norm_num
    have hc4 : collatzStep 357913942 = 178956971 := by unfold collatzStep; norm_num
    have hc5 : collatzStep 178956971 = 536870914 := by unfold collatzStep; norm_num
    have hc6 : collatzStep 536870914 = 2 ^ 28 + 1 := by unfold collatzStep; norm_num
    rw [Function.iterate_succ_apply, hc1, Function.iterate_succ_apply, hc2,
      Function.iterate_succ_apply, hc3, Function.iterate_succ_apply, hc4,
      Function.iterate_succ_apply, hc5, Function.iterate_one, hc6]
  exact ⟨hlt, hshort, hcol, ⟨6, hcol⟩⟩

end CollatzAnalytic.MonksAPSufficiency

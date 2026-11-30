/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseDefs

/-!
# Clean-Room Formalization of Andaloro (2000): Total Stopping Times Under `3x + 1` Iteration

Formalizes all 7 Lemmas and 4 Theorems of Paul Andaloro, *"On Total Stopping Times Under
3x + 1 Iteration"*, *The Fibonacci Quarterly* **38**(1), 2000, pp. 73–78 (`references.md` key
`andaloro2000`) directly on `CollatzLean.syracuseStep` (`T(x) = oddPart (3 * x + 1)`) in pure
Mathlib-free Lean 4 (`Init`/`Std` only):

- **Section 1 (Stopping Time & Lemmas 1–2):** Unconditional `HasTotalStoppingTime x k` and
  `andaloroSigma : Nat → Option Nat` (`none` = `∞`), `andaloro_lemma1`, `andaloro_lemma2`
  (`σ(x) = σ(4x + 1)` for odd `x ≠ 1`).
- **Section 2 (Partition `{S₁, S₂, S₃, S₄}`, Lemmas 3–4, Theorem 1):** Partition theorem
  `andaloro_S_partition_odd`, `andaloro_lemma3`, published boundary erratum
  `andaloro_lemma4_erratum_at_five` (`5 ∈ S₃ \ {3}`), sharp `andaloro_lemma4` on
  `(S₃ ∪ S₄) \ {3, 5}`, and `andaloro_theorem1` (`k ≥ 3`).
- **Section 3 (Sufficient Sets, Lemma 5, Theorem 2 & Global Equivalence):**
  `andaloro_lemma5` (`1 mod 8`), `andaloro_theorem2` (`1 mod 16`), and
  `collatzConjecture_iff_mod16_one`.
- **Section 4 (Exceptional Numbers `x_j`, Lemmas 6–7, Theorems 3–4):** Unconditional
  non-emptiness `levelSet_nonempty`, total strictly increasing `exceptionalSeq k hk`,
  `andaloro_lemma6`, `andaloro_lemma7`, `andaloro_theorem3`, and `andaloro_theorem4` (`64 x_{j-1} + 49`).
- **Section 5 (Non-Vacuity Above `2^27` & Mandatory Five-Foil Audit):** Concrete witness
  `2^28 + 1` and explicit breakdowns on `3n - 1`, `5n + 1`, `3n + 13`, `ℤ_2 ∩ ℚ`, and `x = 5`.
-/

namespace CollatzLean

/-! ## 1. `val2`/`oddPart` Primitives, Stopping Time `σ`, Coalescence, Lemmas 1 & 2 -/

private theorem two_pow_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem two_pow_pred_mul (v : Nat) (hv : 1 ≤ v) :
    2 ^ v = 2 * 2 ^ (v - 1) := by
  have hv_eq : v = (v - 1) + 1 := by omega
  calc
    2 ^ v = 2 ^ ((v - 1) + 1) := congrArg (2 ^ ·) hv_eq
    _ = 2 ^ (v - 1) * 2 := by rw [Nat.pow_add, Nat.pow_one]
    _ = 2 * 2 ^ (v - 1) := Nat.mul_comm _ 2

private theorem val2_pos_of_even {m : Nat} (hm0 : 0 < m) (hmev : m % 2 = 0) :
    1 ≤ val2 m := by
  by_cases h0 : val2 m = 0
  · have hfac := two_pow_val2_mul_oddPart m hm0
    have hodd := oddPart_odd m hm0
    rw [h0, Nat.pow_zero, Nat.one_mul] at hfac
    omega
  · omega

theorem val2_two_pow_mul_odd (v u : Nat) (hu : u % 2 = 1) :
    val2 (2 ^ v * u) = v := by
  induction v with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, val2]
    split
    · omega
    · rfl
  | succ v ih =>
    have hpos : 0 < 2 ^ (v + 1) * u := Nat.mul_pos (two_pow_pos (v + 1)) (by omega)
    have hev : (2 ^ (v + 1) * u) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_right_comm]
      omega
    have hdiv : (2 ^ (v + 1) * u) / 2 = 2 ^ v * u := by
      rw [Nat.pow_succ, Nat.mul_right_comm]
      exact Nat.mul_div_cancel _ (by decide)
    rw [val2]
    have hcond : 0 < 2 ^ (v + 1) * u ∧ (2 ^ (v + 1) * u) % 2 = 0 := ⟨hpos, hev⟩
    simp only [hcond, and_self, ↓reduceDIte, hdiv, ih]

theorem oddPart_two_mul (m : Nat) (hm : 1 ≤ m) :
    oddPart (2 * m) = oddPart m := by
  rw [oddPart]
  have hcond : 0 < 2 * m ∧ (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp only [hcond, and_self, ↓reduceDIte, hdiv]

theorem oddPart_four_mul (m : Nat) (hm : 1 ≤ m) :
    oddPart (4 * m) = oddPart m := by
  have h4 : 4 * m = 2 * (2 * m) := by omega
  rw [h4, oddPart_two_mul (2 * m) (by omega), oddPart_two_mul m hm]

theorem syracuseStep_one : syracuseStep 1 = 1 := by
  unfold syracuseStep
  have h4 : 3 * 1 + 1 = 2 ^ 2 * 1 := rfl
  rw [h4, oddPart_two_pow_mul_odd 2 1 rfl]

theorem iterSyracuse_one (k : Nat) : iterSyracuse k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterSyracuse, syracuseStep_one, ih]

theorem iterSyracuse_succ_right (k x : Nat) :
    iterSyracuse (k + 1) x = syracuseStep (iterSyracuse k x) := by
  rw [iterSyracuse_add k 1 x]
  rfl

/-- `HasTotalStoppingTime x k` holds iff `k` is the least natural number with `T^k(x) = 1`. -/
def HasTotalStoppingTime (x k : Nat) : Prop :=
  iterSyracuse k x = 1 ∧ ∀ j, j < k → iterSyracuse j x ≠ 1

theorem hasTotalStoppingTime_unique {x k₁ k₂ : Nat}
    (h1 : HasTotalStoppingTime x k₁) (h2 : HasTotalStoppingTime x k₂) : k₁ = k₂ := by
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact absurd h1.1 (h2.2 k₁ hlt)
  · exact heq
  · exact absurd h2.1 (h1.2 k₂ hgt)

private def findFirstOneAux : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, step, cur =>
    if cur = 1 then some step else findFirstOneAux fuel (step + 1) (syracuseStep cur)

private theorem findFirstOneAux_spec :
    ∀ fuel step x k,
      findFirstOneAux fuel step (iterSyracuse step x) = some k →
      step ≤ k ∧ iterSyracuse k x = 1 ∧ ∀ j, step ≤ j → j < k → iterSyracuse j x ≠ 1
  | 0, _, _, _, h => by simp [findFirstOneAux] at h
  | fuel + 1, step, x, k, h => by
    unfold findFirstOneAux at h
    split at h
    · rename_i h1
      have hsk : step = k := by
        cases h
        rfl
      subst hsk
      refine ⟨Nat.le_refl step, h1, fun j hle hlt => by omega⟩
    · rename_i hne
      have hit : syracuseStep (iterSyracuse step x) = iterSyracuse (step + 1) x :=
        (iterSyracuse_succ_right step x).symm
      rw [hit] at h
      obtain ⟨hle, heq1, hmin⟩ := findFirstOneAux_spec fuel (step + 1) x k h
      refine ⟨by omega, heq1, fun j hj1 hj2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
      · exact hne
      · exact hmin j (by omega) hj2

private theorem findFirstOneAux_complete :
    ∀ fuel step cur, iterSyracuse fuel cur = 1 →
      ∃ k, findFirstOneAux (fuel + 1) step cur = some k
  | 0, step, cur, h => by
    have hc : cur = 1 := h
    exact ⟨step, by simp [findFirstOneAux, hc]⟩
  | fuel + 1, step, cur, h => by
    by_cases hc : cur = 1
    · exact ⟨step, by simp [findFirstOneAux, hc]⟩
    · simp only [iterSyracuse] at h
      obtain ⟨k, hk⟩ := findFirstOneAux_complete fuel (step + 1) (syracuseStep cur) h
      exact ⟨k, by unfold findFirstOneAux; simp [hc, hk]⟩

theorem exists_hasTotalStoppingTime_of_reaches {x : Nat} (h : ∃ m, iterSyracuse m x = 1) :
    ∃ k, HasTotalStoppingTime x k := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨k, hk⟩ := findFirstOneAux_complete m 0 x hm
  have hs := findFirstOneAux_spec (m + 1) 0 x k (by simpa [iterSyracuse] using hk)
  exact ⟨k, hs.2.1, fun j hj => hs.2.2 j (Nat.zero_le j) hj⟩

/-- Total stopping time `σ(x) : Option Nat` (`some k` iff least `k` with `T^k(x) = 1`; `none` = `∞`). -/
noncomputable def andaloroSigma (x : Nat) : Option Nat :=
  open Classical in
  if h : ∃ k, HasTotalStoppingTime x k then some (Classical.choose h) else none

theorem andaloroSigma_eq_some_iff {x k : Nat} :
    andaloroSigma x = some k ↔ HasTotalStoppingTime x k := by
  open Classical in
  unfold andaloroSigma
  split
  · rename_i h
    constructor
    · intro hopt
      have hck : Classical.choose h = k := by
        injection hopt
      rw [← hck]
      exact Classical.choose_spec h
    · intro hk
      have hck : Classical.choose h = k :=
        hasTotalStoppingTime_unique (Classical.choose_spec h) hk
      rw [hck]
  · rename_i hno
    constructor
    · intro hopt
      cases hopt
    · intro hk
      exact absurd ⟨k, hk⟩ hno

theorem andaloroSigma_eq_none_iff {x : Nat} :
    andaloroSigma x = none ↔ ∀ k, iterSyracuse k x ≠ 1 := by
  open Classical in
  unfold andaloroSigma
  split
  · rename_i h
    constructor
    · intro hopt
      cases hopt
    · intro hne
      obtain ⟨k, hk⟩ := h
      exact absurd hk.1 (hne k)
  · rename_i hno
    constructor
    · intro _ k hk
      obtain ⟨k', hk'⟩ := exists_hasTotalStoppingTime_of_reaches ⟨k, hk⟩
      exact hno ⟨k', hk'⟩
    · intro _
      rfl

theorem andaloroSigma_one : andaloroSigma 1 = some 0 :=
  andaloroSigma_eq_some_iff.mpr ⟨rfl, fun _ hj => by omega⟩

theorem syracuseStep_three : syracuseStep 3 = 5 := by
  unfold syracuseStep
  have h10 : 3 * 3 + 1 = 2 ^ 1 * 5 := rfl
  rw [h10, oddPart_two_pow_mul_odd 1 5 rfl]

theorem syracuseStep_five : syracuseStep 5 = 1 := by
  unfold syracuseStep
  have h16 : 3 * 5 + 1 = 2 ^ 4 * 1 := rfl
  rw [h16, oddPart_two_pow_mul_odd 4 1 rfl]

theorem andaloroSigma_three : andaloroSigma 3 = some 2 := by
  apply andaloroSigma_eq_some_iff.mpr
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [iterSyracuse, syracuseStep_three, syracuseStep_five]
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · decide
    · have hj1 : j = 1 := by omega
      subst hj1
      simp only [iterSyracuse, syracuseStep_three]
      decide

theorem andaloroSigma_five : andaloroSigma 5 = some 1 := by
  apply andaloroSigma_eq_some_iff.mpr
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [iterSyracuse, syracuseStep_five]
  · have hj0 : j = 0 := by omega
    subst hj0
    decide

theorem hasTotalStoppingTime_step_iff {x s : Nat} (hx1 : x ≠ 1) :
    HasTotalStoppingTime x (s + 1) ↔ HasTotalStoppingTime (syracuseStep x) s := by
  constructor
  · intro h
    refine ⟨h.1, fun j hj => ?_⟩
    exact h.2 (j + 1) (by omega)
  · intro h
    refine ⟨h.1, fun j hj => ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hx1
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact h.2 j' (by omega)

theorem hasTotalStoppingTime_shift_iff {m x s : Nat}
    (hne : ∀ j, j < m → iterSyracuse j x ≠ 1) :
    HasTotalStoppingTime x s ↔ m ≤ s ∧ HasTotalStoppingTime (iterSyracuse m x) (s - m) := by
  induction m generalizing x s with
  | zero =>
    simp [iterSyracuse]
  | succ m ih =>
    have hx1 : x ≠ 1 := hne 0 (by omega)
    have hne' : ∀ j, j < m → iterSyracuse j (syracuseStep x) ≠ 1 :=
      fun j hj => hne (j + 1) (by omega)
    have ih' := @ih (syracuseStep x) (s - 1) hne'
    constructor
    · intro h
      have hs1 : 1 ≤ s := by
        by_cases hs0 : s = 0
        · subst hs0
          exact absurd h.1 hx1
        · omega
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hstep := (hasTotalStoppingTime_step_iff hx1).mp h
      have hres := ih'.mp (by simpa using hstep)
      refine ⟨by omega, ?_⟩
      simpa [iterSyracuse, Nat.sub_sub, Nat.add_comm] using hres.2
    · rintro ⟨hms, hsub⟩
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hstep : HasTotalStoppingTime (syracuseStep x) s' := by
        apply ih'.mpr
        refine ⟨by omega, ?_⟩
        simpa [iterSyracuse, Nat.sub_sub, Nat.add_comm] using hsub
      exact (hasTotalStoppingTime_step_iff hx1).mpr hstep

theorem andaloroSigma_eq_of_coalesce {m x y : Nat}
    (hx : ∀ j, j < m → iterSyracuse j x ≠ 1)
    (hy : ∀ j, j < m → iterSyracuse j y ≠ 1)
    (heq : iterSyracuse m x = iterSyracuse m y) :
    andaloroSigma x = andaloroSigma y := by
  have hiff : ∀ s, HasTotalStoppingTime x s ↔ HasTotalStoppingTime y s := by
    intro s
    rw [hasTotalStoppingTime_shift_iff hx, hasTotalStoppingTime_shift_iff hy, heq]
  cases hxopt : andaloroSigma x with
  | none =>
    cases hyopt : andaloroSigma y with
    | none => rfl
    | some k =>
      have hk := (hiff k).mpr (andaloroSigma_eq_some_iff.mp hyopt)
      have hsome := andaloroSigma_eq_some_iff.mpr hk
      rw [hxopt] at hsome
      cases hsome
  | some k =>
    have hk := (hiff k).mp (andaloroSigma_eq_some_iff.mp hxopt)
    exact (andaloroSigma_eq_some_iff.mpr hk).symm

/-- **Andaloro (2000) Lemma 1:** For odd `x` and `k ≤ σ(x)`, `σ(T^k(x)) = σ(x) - k`. -/
theorem andaloro_lemma1 {x s k : Nat} (_hodd : x % 2 = 1)
    (hs : HasTotalStoppingTime x s) (hk : k ≤ s) :
    HasTotalStoppingTime (iterSyracuse k x) (s - k) := by
  refine ⟨?_, fun j hj => ?_⟩
  · have hadd := iterSyracuse_add k (s - k) x
    have hks : k + (s - k) = s := by omega
    rw [← hadd, hks]
    exact hs.1
  · have hadd := iterSyracuse_add k j x
    rw [← hadd]
    exact hs.2 (k + j) (by omega)

theorem andaloro_lemma1_sigma {x s k : Nat} (hodd : x % 2 = 1)
    (hs : andaloroSigma x = some s) (hk : k ≤ s) :
    andaloroSigma (iterSyracuse k x) = some (s - k) :=
  andaloroSigma_eq_some_iff.mpr (andaloro_lemma1 hodd (andaloroSigma_eq_some_iff.mp hs) hk)

theorem syracuseStep_four_mul_add_one (x : Nat) :
    syracuseStep (4 * x + 1) = syracuseStep x := by
  unfold syracuseStep
  have hmul : 3 * (4 * x + 1) + 1 = 4 * (3 * x + 1) := by omega
  rw [hmul, oddPart_four_mul (3 * x + 1) (by omega)]

/-- **Andaloro (2000) Lemma 2:** For every odd `x ≠ 1`, `σ(x) = σ(4x + 1)`. -/
theorem andaloro_lemma2 (x : Nat) (_hodd : x % 2 = 1) (hx1 : x ≠ 1) :
    andaloroSigma x = andaloroSigma (4 * x + 1) := by
  have h4x1 : 4 * x + 1 ≠ 1 := by omega
  refine andaloroSigma_eq_of_coalesce (m := 1) ?_ ?_ ?_
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact hx1
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact h4x1
  · simp only [iterSyracuse]
    exact (syracuseStep_four_mul_add_one x).symm

/-! ## 2. Partition `{S₁, S₂, S₃, S₄}`, Rising Chains, Lemmas 3–4 & Theorem 1 -/

/-- `S₁ = ⋃_{n ≥ 1} (2^(2n+1) m + 2^(2n-1) - 1)`. -/
def InS1 (x : Nat) : Prop :=
  ∃ n m : Nat, 1 ≤ n ∧ x = 2 ^ (2 * n + 1) * m + 2 ^ (2 * n - 1) - 1

/-- `S₂ = ⋃_{n ≥ 1} (2^(2n+2) m + 2^(2n+1) + 2^(2n) - 1)`. -/
def InS2 (x : Nat) : Prop :=
  ∃ n m : Nat, 1 ≤ n ∧ x = 2 ^ (2 * n + 2) * m + 2 ^ (2 * n + 1) + 2 ^ (2 * n) - 1

/-- `S₃ = ⋃_{n ≥ 1} (2^(2n+1) m + 2^(2n) + 2^(2n-1) - 1)`. -/
def InS3 (x : Nat) : Prop :=
  ∃ n m : Nat, 1 ≤ n ∧ x = 2 ^ (2 * n + 1) * m + 2 ^ (2 * n) + 2 ^ (2 * n - 1) - 1

/-- `S₄ = ⋃_{n ≥ 1} (2^(2n+2) m + 2^(2n) - 1)`. -/
def InS4 (x : Nat) : Prop :=
  ∃ n m : Nat, 1 ≤ n ∧ x = 2 ^ (2 * n + 2) * m + 2 ^ (2 * n) - 1

private theorem mul_odd_add_decomp (k u : Nat) :
    2 ^ (k + 2) * (u / 4) + 2 ^ k * (u % 4) = 2 ^ k * u := by
  have h4 : 2 ^ (k + 2) = 2 ^ k * 4 := by rw [Nat.pow_add]
  rw [h4, Nat.mul_assoc, ← Nat.mul_add, Nat.div_add_mod u 4]

private theorem odd_mod_four {u : Nat} (hu : u % 2 = 1) : u % 4 = 1 ∨ u % 4 = 3 := by
  omega

theorem inS1_iff {x : Nat} (hodd : x % 2 = 1) :
    InS1 x ↔ val2 (x + 1) % 2 = 1 ∧ oddPart (x + 1) % 4 = 1 := by
  constructor
  · rintro ⟨n, m, hn, rfl⟩
    have hpow := two_pow_pos (2 * n - 1)
    have hex1 : 2 * n + 1 = (2 * n - 1) + 2 := by omega
    have hpow2 : 2 ^ (2 * n + 1) = 2 ^ (2 * n - 1) * 4 := by rw [hex1, Nat.pow_add]
    have hx1 : (2 ^ (2 * n + 1) * m + 2 ^ (2 * n - 1) - 1) + 1 =
        2 ^ (2 * n - 1) * (4 * m + 1) := by
      calc
        2 ^ (2 * n + 1) * m + 2 ^ (2 * n - 1) - 1 + 1
            = 2 ^ (2 * n + 1) * m + 2 ^ (2 * n - 1) := by omega
        _ = (2 ^ (2 * n - 1) * 4) * m + 2 ^ (2 * n - 1) * 1 := by
            rw [hpow2, Nat.mul_one]
        _ = 2 ^ (2 * n - 1) * (4 * m + 1) := by
            rw [Nat.mul_assoc, ← Nat.mul_add]
    rw [hx1, val2_two_pow_mul_odd _ _ (by omega), oddPart_two_pow_mul_odd _ _ (by omega)]
    exact ⟨by omega, by omega⟩
  · rintro ⟨hv, hu⟩
    have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
    have hvev : 1 ≤ val2 (x + 1) := by
      rw [val2]
      have hcond : 0 < x + 1 ∧ (x + 1) % 2 = 0 := by omega
      simp only [hcond, and_self, ↓reduceDIte]
      omega
    let v := val2 (x + 1)
    let u := oddPart (x + 1)
    let n := (v + 1) / 2
    have hn : 1 ≤ n := by omega
    have hv_eq : 2 * n - 1 = v := by omega
    have hfac' : 2 ^ (2 * n - 1) * u = x + 1 := by
      rw [hv_eq]
      exact hfac
    have hxp : x + 1 = 2 ^ (2 * n + 1) * (u / 4) + 2 ^ (2 * n - 1) := by
      have hm := mul_odd_add_decomp (2 * n - 1) u
      have hex : (2 * n - 1) + 2 = 2 * n + 1 := by omega
      rw [hex, show u % 4 = 1 from hu, Nat.mul_one] at hm
      omega
    have hpow := two_pow_pos (2 * n - 1)
    exact ⟨n, u / 4, hn, by omega⟩

theorem inS2_iff {x : Nat} (hodd : x % 2 = 1) :
    InS2 x ↔ val2 (x + 1) % 2 = 0 ∧ oddPart (x + 1) % 4 = 3 := by
  constructor
  · rintro ⟨n, m, hn, rfl⟩
    have hpow := two_pow_pos (2 * n)
    have hp1 : 2 ^ (2 * n + 1) = 2 ^ (2 * n) * 2 := by rw [Nat.pow_succ]
    have hp2 : 2 ^ (2 * n + 2) = 2 ^ (2 * n) * 4 := by rw [Nat.pow_add]
    have hx1 : (2 ^ (2 * n + 2) * m + 2 ^ (2 * n + 1) + 2 ^ (2 * n) - 1) + 1 =
        2 ^ (2 * n) * (4 * m + 3) := by
      calc
        2 ^ (2 * n + 2) * m + 2 ^ (2 * n + 1) + 2 ^ (2 * n) - 1 + 1
            = 2 ^ (2 * n + 2) * m + 2 ^ (2 * n + 1) + 2 ^ (2 * n) := by omega
        _ = 2 ^ (2 * n) * (4 * m) + 2 ^ (2 * n) * 2 + 2 ^ (2 * n) * 1 := by
            rw [hp2, hp1, Nat.mul_assoc, Nat.mul_one]
        _ = 2 ^ (2 * n) * (4 * m + 3) := by
            rw [← Nat.mul_add, ← Nat.mul_add, Nat.add_assoc]
    rw [hx1, val2_two_pow_mul_odd _ _ (by omega), oddPart_two_pow_mul_odd _ _ (by omega)]
    exact ⟨by omega, by omega⟩
  · rintro ⟨hv, hu⟩
    have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
    have hvev : 1 ≤ val2 (x + 1) := by
      rw [val2]
      have hcond : 0 < x + 1 ∧ (x + 1) % 2 = 0 := by omega
      simp only [hcond, and_self, ↓reduceDIte]
      omega
    let v := val2 (x + 1)
    let u := oddPart (x + 1)
    let n := v / 2
    have hn : 1 ≤ n := by omega
    have hv_eq : 2 * n = v := by omega
    have hfac' : 2 ^ (2 * n) * u = x + 1 := by
      rw [hv_eq]
      exact hfac
    have hp1 : 2 ^ (2 * n + 1) = 2 ^ (2 * n) * 2 := by rw [Nat.pow_succ]
    have hxp : x + 1 = 2 ^ (2 * n + 2) * (u / 4) + 2 ^ (2 * n + 1) + 2 ^ (2 * n) := by
      have hm := mul_odd_add_decomp (2 * n) u
      rw [show u % 4 = 3 from hu] at hm
      have h3 : 2 ^ (2 * n) * 3 = 2 ^ (2 * n + 1) + 2 ^ (2 * n) := by
        rw [hp1]
        omega
      omega
    have hpow := two_pow_pos (2 * n)
    exact ⟨n, u / 4, hn, by omega⟩

theorem inS3_iff {x : Nat} (hodd : x % 2 = 1) :
    InS3 x ↔ val2 (x + 1) % 2 = 1 ∧ oddPart (x + 1) % 4 = 3 := by
  constructor
  · rintro ⟨n, m, hn, rfl⟩
    have hpow := two_pow_pos (2 * n - 1)
    have hex2 : 2 * n + 1 = (2 * n - 1) + 2 := by omega
    have hp1 : 2 ^ (2 * n) = 2 ^ (2 * n - 1) * 2 := by
      have hp := two_pow_pred_mul (2 * n) (by omega)
      rw [hp, Nat.mul_comm]
    have hp2 : 2 ^ (2 * n + 1) = 2 ^ (2 * n - 1) * 4 := by
      calc
        2 ^ (2 * n + 1) = 2 ^ ((2 * n - 1) + 2) := congrArg (2 ^ ·) hex2
        _ = 2 ^ (2 * n - 1) * 2 ^ 2 := Nat.pow_add 2 (2 * n - 1) 2
        _ = 2 ^ (2 * n - 1) * 4 := rfl
    have hx1 : (2 ^ (2 * n + 1) * m + 2 ^ (2 * n) + 2 ^ (2 * n - 1) - 1) + 1 =
        2 ^ (2 * n - 1) * (4 * m + 3) := by
      calc
        2 ^ (2 * n + 1) * m + 2 ^ (2 * n) + 2 ^ (2 * n - 1) - 1 + 1
            = 2 ^ (2 * n + 1) * m + 2 ^ (2 * n) + 2 ^ (2 * n - 1) := by omega
        _ = 2 ^ (2 * n - 1) * (4 * m) + 2 ^ (2 * n - 1) * 2 + 2 ^ (2 * n - 1) * 1 := by
            rw [hp2, hp1, Nat.mul_assoc, Nat.mul_one]
        _ = 2 ^ (2 * n - 1) * (4 * m + 3) := by
            rw [← Nat.mul_add, ← Nat.mul_add, Nat.add_assoc]
    rw [hx1, val2_two_pow_mul_odd _ _ (by omega), oddPart_two_pow_mul_odd _ _ (by omega)]
    exact ⟨by omega, by omega⟩
  · rintro ⟨hv, hu⟩
    have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
    have hvev : 1 ≤ val2 (x + 1) := val2_pos_of_even (by omega) (by omega)
    let v := val2 (x + 1)
    let u := oddPart (x + 1)
    let n := (v + 1) / 2
    have hn : 1 ≤ n := by omega
    have hv_eq : 2 * n - 1 = v := by omega
    have hfac' : 2 ^ (2 * n - 1) * u = x + 1 := by
      rw [hv_eq]
      exact hfac
    have hex2 : (2 * n - 1) + 2 = 2 * n + 1 := by omega
    have hp1 : 2 ^ (2 * n) = 2 ^ (2 * n - 1) * 2 := by
      have hp := two_pow_pred_mul (2 * n) (by omega)
      rw [hp, Nat.mul_comm]
    have hxp : x + 1 = 2 ^ (2 * n + 1) * (u / 4) + 2 ^ (2 * n) + 2 ^ (2 * n - 1) := by
      have hm := mul_odd_add_decomp (2 * n - 1) u
      rw [hex2, show u % 4 = 3 from hu] at hm
      have h3 : 2 ^ (2 * n - 1) * 3 = 2 ^ (2 * n) + 2 ^ (2 * n - 1) := by
        rw [hp1]
        omega
      omega
    have hpow := two_pow_pos (2 * n - 1)
    exact ⟨n, u / 4, hn, by omega⟩

theorem inS4_iff {x : Nat} (hodd : x % 2 = 1) :
    InS4 x ↔ val2 (x + 1) % 2 = 0 ∧ oddPart (x + 1) % 4 = 1 := by
  constructor
  · rintro ⟨n, m, hn, rfl⟩
    have hpow := two_pow_pos (2 * n)
    have hp2 : 2 ^ (2 * n + 2) = 2 ^ (2 * n) * 4 := by rw [Nat.pow_add]
    have hx1 : (2 ^ (2 * n + 2) * m + 2 ^ (2 * n) - 1) + 1 =
        2 ^ (2 * n) * (4 * m + 1) := by
      calc
        2 ^ (2 * n + 2) * m + 2 ^ (2 * n) - 1 + 1
            = 2 ^ (2 * n + 2) * m + 2 ^ (2 * n) := by omega
        _ = 2 ^ (2 * n) * (4 * m) + 2 ^ (2 * n) * 1 := by
            rw [hp2, Nat.mul_assoc, Nat.mul_one]
        _ = 2 ^ (2 * n) * (4 * m + 1) := by
            rw [← Nat.mul_add]
    rw [hx1, val2_two_pow_mul_odd _ _ (by omega), oddPart_two_pow_mul_odd _ _ (by omega)]
    exact ⟨by omega, by omega⟩
  · rintro ⟨hv, hu⟩
    have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
    have hvev : 1 ≤ val2 (x + 1) := by
      rw [val2]
      have hcond : 0 < x + 1 ∧ (x + 1) % 2 = 0 := by omega
      simp only [hcond, and_self, ↓reduceDIte]
      omega
    let v := val2 (x + 1)
    let u := oddPart (x + 1)
    let n := v / 2
    have hn : 1 ≤ n := by omega
    have hv_eq : 2 * n = v := by omega
    have hfac' : 2 ^ (2 * n) * u = x + 1 := by
      rw [hv_eq]
      exact hfac
    have hxp : x + 1 = 2 ^ (2 * n + 2) * (u / 4) + 2 ^ (2 * n) := by
      have hm := mul_odd_add_decomp (2 * n) u
      rw [show u % 4 = 1 from hu, Nat.mul_one] at hm
      omega
    have hpow := two_pow_pos (2 * n)
    exact ⟨n, u / 4, hn, by omega⟩

/-- `{S₁, S₂, S₃, S₄}` is an exhaustive pairwise-disjoint partition of the positive odd integers. -/
theorem andaloro_S_partition_odd {x : Nat} (hodd : x % 2 = 1) :
    (InS1 x ∨ InS2 x ∨ InS3 x ∨ InS4 x) ∧
    ¬ (InS1 x ∧ InS2 x) ∧ ¬ (InS1 x ∧ InS3 x) ∧ ¬ (InS1 x ∧ InS4 x) ∧
    ¬ (InS2 x ∧ InS3 x) ∧ ¬ (InS2 x ∧ InS4 x) ∧ ¬ (InS3 x ∧ InS4 x) := by
  have hu_odd : oddPart (x + 1) % 2 = 1 := oddPart_odd (x + 1) (by omega)
  have h1 := inS1_iff hodd
  have h2 := inS2_iff hodd
  have h3 := inS3_iff hodd
  have h4 := inS4_iff hodd
  have hcov : InS1 x ∨ InS2 x ∨ InS3 x ∨ InS4 x := by
    rcases Nat.mod_two_eq_zero_or_one (val2 (x + 1)) with hv0 | hv1 <;>
      rcases odd_mod_four hu_odd with hu1 | hu3
    · exact Or.inr (Or.inr (Or.inr (h4.mpr ⟨hv0, hu1⟩)))
    · exact Or.inr (Or.inl (h2.mpr ⟨hv0, hu3⟩))
    · exact Or.inl (h1.mpr ⟨hv1, hu1⟩)
    · exact Or.inr (Or.inr (Or.inl (h3.mpr ⟨hv1, hu3⟩)))
  refine ⟨hcov, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rintro ⟨ha, hb⟩
      rw [h1] at *; try rw [h2] at *
      try rw [h3] at *
      try rw [h4] at *
      omega

private theorem three_pow_pos (k : Nat) : 1 ≤ 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem three_pow_odd (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem three_pow_even_mod4 (n : Nat) : 3 ^ (2 * n) % 4 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hmul : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [hmul, Nat.pow_add]
    have h9 : 3 ^ 2 = 9 := rfl
    rw [h9]
    omega

private theorem three_pow_odd_mod4 (n : Nat) : 3 ^ (2 * n + 1) % 4 = 3 := by
  rw [Nat.pow_succ]
  have h := three_pow_even_mod4 n
  omega

private theorem three_pow_even_mod8 (n : Nat) : 3 ^ (2 * n) % 8 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hmul : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [hmul, Nat.pow_add]
    have h9 : 3 ^ 2 = 9 := rfl
    rw [h9]
    omega

private theorem syracuseStep_of_four_mul_sub_one {z q : Nat} (hq : 1 ≤ q) (hz : z + 1 = 4 * q) :
    syracuseStep z + 1 = 2 * (3 * q) ∧ z < syracuseStep z := by
  have h3z : 3 * z + 1 = 2 ^ 1 * (6 * q - 1) := by
    rw [Nat.pow_one]
    omega
  have hqodd : (6 * q - 1) % 2 = 1 := by omega
  have hs : syracuseStep z = 6 * q - 1 := by
    unfold syracuseStep
    rw [h3z, oddPart_two_pow_mul_odd 1 (6 * q - 1) hqodd]
  omega

private theorem syracuseStep_of_two_mul_mod4_one {z w : Nat}
    (hz : z + 1 = 2 * w) (hw : w % 4 = 1) :
    2 * syracuseStep z + 1 = 3 * w := by
  have hw_pos : 1 ≤ w := by omega
  let q := w / 4
  have hwt : w = 4 * q + 1 := by omega
  have h3z : 3 * z + 1 = 2 ^ 2 * (6 * q + 1) := by
    have h2 : (2 : Nat) ^ 2 = 4 := rfl
    rw [h2]
    omega
  have hqodd : (6 * q + 1) % 2 = 1 := by omega
  have hs : syracuseStep z = 6 * q + 1 := by
    unfold syracuseStep
    rw [h3z, oddPart_two_pow_mul_odd 2 (6 * q + 1) hqodd]
  omega

private theorem iterSyracuse_rising_add_one :
    ∀ (r b u x : Nat), 1 ≤ u → x + 1 = 2 ^ (r + 1 + b) * u →
      iterSyracuse r x + 1 = 2 ^ (1 + b) * (3 ^ r * u) ∧ ∀ j, j ≤ r → x ≤ iterSyracuse j x
  | 0, b, u, x, _hu, hx => by
    refine ⟨by simpa [iterSyracuse] using hx, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    exact Nat.le_refl x
  | r + 1, b, u, x, hu, hx => by
    have hexp : r + 1 + 1 + b = 2 + (r + b) := by omega
    have hx4 : x + 1 = 4 * (2 ^ (r + b) * u) := by
      have hp : 2 ^ (r + 1 + 1 + b) = 4 * 2 ^ (r + b) := by rw [hexp, Nat.pow_add]
      rw [hx, hp, Nat.mul_assoc]
    have hpos_q : 1 ≤ 2 ^ (r + b) * u := by
      have hp := two_pow_pos (r + b)
      calc
        1 = 1 * 1 := rfl
        _ ≤ 2 ^ (r + b) * u := Nat.mul_le_mul hp hu
    obtain ⟨hstep_eq, hstep_lt⟩ := syracuseStep_of_four_mul_sub_one hpos_q hx4
    have hx' : syracuseStep x + 1 = 2 ^ (r + 1 + b) * (3 * u) := by
      have hexp2 : r + 1 + b = 1 + (r + b) := by omega
      rw [hexp2, Nat.pow_add, Nat.pow_one, Nat.mul_assoc, Nat.mul_left_comm (2 ^ (r + b)) 3 u]
      omega
    obtain ⟨ih_eq, ih_le⟩ := iterSyracuse_rising_add_one r b (3 * u) (syracuseStep x) (by omega) hx'
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [iterSyracuse]
      rw [ih_eq, ← Nat.mul_assoc (3 ^ r) 3 u, ← Nat.pow_succ]
    · rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact Nat.le_refl x
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simp only [iterSyracuse]
        exact Nat.le_trans (Nat.le_of_lt hstep_lt) (ih_le j' (by omega))

/-- Core coalescence lemma for `S₁ ∪ S₂` (`x ≠ 1`): returns step count `M ≥ 1` with
`iterSyracuse M (2 * x + 1) = 4 * iterSyracuse M x + 1` and neither path hitting `1` before `M`. -/
theorem andaloro_s1_s2_coalesce {x : Nat} (hodd : x % 2 = 1) (hx1 : x ≠ 1)
    (h12 : InS1 x ∨ InS2 x) :
    ∃ M : Nat, 1 ≤ M ∧
      iterSyracuse M (2 * x + 1) = 4 * iterSyracuse M x + 1 ∧
      iterSyracuse M x ≠ 1 ∧
      (∀ j, j < M → iterSyracuse j x ≠ 1 ∧ iterSyracuse j (2 * x + 1) ≠ 1) := by
  have h1x : 1 < x := by omega
  rcases h12 with hs1 | hs2
  · obtain ⟨nv, hu⟩ := (inS1_iff hodd).mp hs1
    let v := val2 (x + 1)
    let u := oddPart (x + 1)
    have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
    have hv1 : 1 ≤ v := val2_pos_of_even (by omega) (by omega)
    have hu_pos : 1 ≤ u := oddPart_pos (x + 1) (by omega)
    let n := (v + 1) / 2
    have hv_eq : v = 2 * n - 1 := by omega
    have hn1 : 1 ≤ n := by omega
    let M := 2 * n - 1
    have hM : 1 ≤ M := by omega
    have hr_exp : M - 1 + 1 + 0 = v := by omega
    have hx_ris : x + 1 = 2 ^ (M - 1 + 1 + 0) * u := by
      rw [hr_exp]
      exact hfac.symm
    obtain ⟨h_xm1, h_xmono⟩ := iterSyracuse_rising_add_one (M - 1) 0 u x hu_pos hx_ris
    have h3even : 3 ^ (M - 1) % 4 = 1 := by
      have hm2 : M - 1 = 2 * (n - 1) := by omega
      rw [hm2]
      exact three_pow_even_mod4 (n - 1)
    have hw_mod4 : (3 ^ (M - 1) * u) % 4 = 1 := by
      have hmul : (3 ^ (M - 1) * u) % 4 = ((3 ^ (M - 1) % 4) * (u % 4)) % 4 := Nat.mul_mod _ _ 4
      rw [hmul, h3even, hu]
    have h_xm1' : iterSyracuse (M - 1) x + 1 = 2 * (3 ^ (M - 1) * u) := by
      simpa using h_xm1
    have h_stepx := syracuseStep_of_two_mul_mod4_one h_xm1' hw_mod4
    have hxM : 2 * iterSyracuse M x + 1 = 3 ^ M * u := by
      have hms : M = (M - 1) + 1 := by omega
      have h3M : 3 ^ M = 3 ^ (M - 1) * 3 := by
        calc
          3 ^ M = 3 ^ ((M - 1) + 1) := congrArg (3 ^ ·) hms
          _ = 3 ^ (M - 1) * 3 := Nat.pow_succ 3 (M - 1)
      have hMx : iterSyracuse M x = syracuseStep (iterSyracuse (M - 1) x) := by
        calc
          iterSyracuse M x = iterSyracuse ((M - 1) + 1) x := congrArg (iterSyracuse · x) hms
          _ = syracuseStep (iterSyracuse (M - 1) x) := iterSyracuse_succ_right (M - 1) x
      rw [h3M, hMx, h_stepx, Nat.mul_comm 3 (3 ^ (M - 1) * u), Nat.mul_right_comm (3 ^ (M - 1)) u 3]
    have hy_ris : (2 * x + 1) + 1 = 2 ^ (M + 1 + 0) * u := by
      have h2x : (2 * x + 1) + 1 = 2 * (x + 1) := by omega
      have hexp : M + 1 + 0 = v + 1 := by omega
      rw [h2x, ← hfac, hexp, Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    obtain ⟨h_ym, h_ymono⟩ := iterSyracuse_rising_add_one M 0 u (2 * x + 1) hu_pos hy_ris
    have h_coal : iterSyracuse M (2 * x + 1) = 4 * iterSyracuse M x + 1 := by
      have h10 : 2 ^ (1 + 0) = 2 := rfl
      rw [h10] at h_ym
      omega
    have h_xM_gt1 : 1 < iterSyracuse M x := by
      by_cases hn_ge : 2 ≤ n
      · have h3M : 9 ≤ 3 ^ M := by
          have hp := three_pow_pos (M - 2)
          have hms : M = (M - 2) + 2 := by omega
          have hpow : 3 ^ M = 3 ^ (M - 2) * 9 := by
            calc
              3 ^ M = 3 ^ ((M - 2) + 2) := congrArg (3 ^ ·) hms
              _ = 3 ^ (M - 2) * 3 ^ 2 := Nat.pow_add 3 (M - 2) 2
              _ = 3 ^ (M - 2) * 9 := rfl
          omega
        have hu1 : 9 ≤ 3 ^ M * u := by
          calc
            9 = 9 * 1 := rfl
            _ ≤ 3 ^ M * u := Nat.mul_le_mul h3M hu_pos
        omega
      · have hn_eq : n = 1 := by omega
        have hM_eq : M = 1 := by omega
        have hv_eq1 : v = 1 := by omega
        have hu_gt1 : 5 ≤ u := by
          have hu_ne1 : u ≠ 1 := by
            intro hu1
            have hfac_u : 2 ^ v * u = x + 1 := hfac
            rw [hv_eq1, hu1, Nat.pow_one, Nat.mul_one] at hfac_u
            omega
          have hu_mod := hu
          omega
        have h3M1 : 3 ^ M = 3 := by rw [hM_eq]
        rw [h3M1] at hxM
        omega
    refine ⟨M, hM, h_coal, by omega, fun j hj => ?_⟩
    have hj1 : x ≤ iterSyracuse j x := h_xmono j (by omega)
    have hj2 : 2 * x + 1 ≤ iterSyracuse j (2 * x + 1) := h_ymono j (by omega)
    exact ⟨by omega, by omega⟩
  · obtain ⟨nv, hu⟩ := (inS2_iff hodd).mp hs2
    let v := val2 (x + 1)
    let u := oddPart (x + 1)
    have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
    have hv2 : 2 ≤ v := by
      have hv1 : 1 ≤ v := val2_pos_of_even (by omega) (by omega)
      omega
    have hu_pos : 1 ≤ u := oddPart_pos (x + 1) (by omega)
    let n := v / 2
    have hv_eq : v = 2 * n := by omega
    have hn1 : 1 ≤ n := by omega
    let M := 2 * n
    have hM : 1 ≤ M := by omega
    have hr_exp : M - 1 + 1 + 0 = v := by omega
    have hx_ris : x + 1 = 2 ^ (M - 1 + 1 + 0) * u := by
      rw [hr_exp]
      exact hfac.symm
    obtain ⟨h_xm1, h_xmono⟩ := iterSyracuse_rising_add_one (M - 1) 0 u x hu_pos hx_ris
    have h3odd : 3 ^ (M - 1) % 4 = 3 := by
      have hm2 : M - 1 = 2 * (n - 1) + 1 := by omega
      rw [hm2]
      exact three_pow_odd_mod4 (n - 1)
    have hw_mod4 : (3 ^ (M - 1) * u) % 4 = 1 := by
      have hmul : (3 ^ (M - 1) * u) % 4 = ((3 ^ (M - 1) % 4) * (u % 4)) % 4 := Nat.mul_mod _ _ 4
      rw [hmul, h3odd, hu]
    have h_xm1' : iterSyracuse (M - 1) x + 1 = 2 * (3 ^ (M - 1) * u) := by
      simpa using h_xm1
    have h_stepx := syracuseStep_of_two_mul_mod4_one h_xm1' hw_mod4
    have hxM : 2 * iterSyracuse M x + 1 = 3 ^ M * u := by
      have hms : M = (M - 1) + 1 := by omega
      have h3M : 3 ^ M = 3 ^ (M - 1) * 3 := by
        calc
          3 ^ M = 3 ^ ((M - 1) + 1) := congrArg (3 ^ ·) hms
          _ = 3 ^ (M - 1) * 3 := Nat.pow_succ 3 (M - 1)
      have hMx : iterSyracuse M x = syracuseStep (iterSyracuse (M - 1) x) := by
        calc
          iterSyracuse M x = iterSyracuse ((M - 1) + 1) x := congrArg (iterSyracuse · x) hms
          _ = syracuseStep (iterSyracuse (M - 1) x) := iterSyracuse_succ_right (M - 1) x
      rw [h3M, hMx, h_stepx, Nat.mul_comm 3 (3 ^ (M - 1) * u), Nat.mul_right_comm (3 ^ (M - 1)) u 3]
    have hy_ris : (2 * x + 1) + 1 = 2 ^ (M + 1 + 0) * u := by
      have h2x : (2 * x + 1) + 1 = 2 * (x + 1) := by omega
      have hexp : M + 1 + 0 = v + 1 := by omega
      rw [h2x, ← hfac, hexp, Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    obtain ⟨h_ym, h_ymono⟩ := iterSyracuse_rising_add_one M 0 u (2 * x + 1) hu_pos hy_ris
    have h_coal : iterSyracuse M (2 * x + 1) = 4 * iterSyracuse M x + 1 := by
      have h10 : 2 ^ (1 + 0) = 2 := rfl
      rw [h10] at h_ym
      omega
    have h_xM_gt1 : 1 < iterSyracuse M x := by
      have h3M : 9 ≤ 3 ^ M := by
        have hM2 : M = (M - 2) + 2 := by omega
        have hp := three_pow_pos (M - 2)
        rw [hM2, Nat.pow_add]
        have h9 : 3 ^ 2 = 9 := rfl
        rw [h9]
        omega
      have hu1 : 9 ≤ 3 ^ M * u := by
        calc
          9 = 9 * 1 := rfl
          _ ≤ 3 ^ M * u := Nat.mul_le_mul h3M hu_pos
      omega
    refine ⟨M, hM, h_coal, by omega, fun j hj => ?_⟩
    have hj1 : x ≤ iterSyracuse j x := h_xmono j (by omega)
    have hj2 : 2 * x + 1 ≤ iterSyracuse j (2 * x + 1) := h_ymono j (by omega)
    exact ⟨by omega, by omega⟩

/-- **Andaloro (2000) Lemma 3:** If `x ∈ (S₁ ∪ S₂) \ {1}`, then `σ(x) = σ(2x + 1)`. -/
theorem andaloro_lemma3 {x : Nat} (hodd : x % 2 = 1) (hx1 : x ≠ 1)
    (h12 : InS1 x ∨ InS2 x) :
    andaloroSigma x = andaloroSigma (2 * x + 1) := by
  obtain ⟨M, _hM, hcoal, hxM_ne1, hprev⟩ := andaloro_s1_s2_coalesce hodd hx1 h12
  refine andaloroSigma_eq_of_coalesce (m := M + 1) ?_ ?_ ?_
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · exact (hprev j hlt).1
    · rw [heq]
      exact hxM_ne1
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · exact (hprev j hlt).2
    · rw [heq, hcoal]
      have hxM_pos : 1 ≤ iterSyracuse M x := by
        have hoddM := iterSyracuse_odd M x hodd
        omega
      omega
  · rw [iterSyracuse_succ_right, iterSyracuse_succ_right, hcoal, syracuseStep_four_mul_add_one]

/-- **Published Erratum in Andaloro (2000) Lemma 4:** `5 ∈ (S₃ ∪ S₄) \ {3}`, yet
`σ(5) = 1`, while the only smaller positive odd integers are `1` (`σ = 0`) and `3` (`σ = 2`). -/
theorem andaloro_lemma4_erratum_at_five :
    InS3 5 ∧ 5 ≠ 3 ∧ ¬ ∃ y, y < 5 ∧ y % 2 = 1 ∧ andaloroSigma y = andaloroSigma 5 := by
  refine ⟨⟨1, 0, by decide, by decide⟩, by decide, ?_⟩
  rintro ⟨y, hylt, hyodd, hsig⟩
  rw [andaloroSigma_five] at hsig
  have hy13 : y = 1 ∨ y = 3 := by omega
  rcases hy13 with rfl | rfl
  · rw [andaloroSigma_one] at hsig
    cases hsig
  · rw [andaloroSigma_three] at hsig
    cases hsig

/-- **Andaloro (2000) Lemma 4 (sharp form on `(S₃ ∪ S₄) \ {3, 5}`):** every `x ∈ (S₃ ∪ S₄) \ {3, 5}`
admits a smaller odd integer `y < x` with `σ(y) = σ(x)`. -/
theorem andaloro_lemma4 {x : Nat} (hodd : x % 2 = 1) (hx3 : x ≠ 3) (hx5 : x ≠ 5)
    (h34 : InS3 x ∨ InS4 x) :
    ∃ y, y < x ∧ y % 2 = 1 ∧ andaloroSigma y = andaloroSigma x := by
  rcases h34 with hs3 | hs4
  · obtain ⟨nv, hu⟩ := (inS3_iff hodd).mp hs3
    let v := val2 (x + 1)
    let u := oddPart (x + 1)
    have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
    have hv1 : 1 ≤ v := val2_pos_of_even (by omega) (by omega)
    by_cases hv_eq1 : v = 1
    · have hfac1 : 2 ^ v * u = x + 1 := hfac
      rw [hv_eq1, Nat.pow_one] at hfac1
      let q := u / 4
      have huq : u = 4 * q + 3 := by omega
      let y := 2 * q + 1
      have hxy : x = 4 * y + 1 := by omega
      have hy1 : y ≠ 1 := by omega
      refine ⟨y, by omega, by omega, ?_⟩
      rw [hxy]
      exact andaloro_lemma2 y (by omega) hy1
    · have hv3 : 3 ≤ v := by omega
      let y := (x - 1) / 2
      have hxy : x = 2 * y + 1 := by
        have hp2 : 2 ^ 3 ∣ 2 ^ v := Nat.pow_dvd_pow 2 hv3
        obtain ⟨t, ht⟩ := hp2
        have hx8 : x + 1 = 8 * (t * u) := by
          calc
            x + 1 = 2 ^ v * u := hfac.symm
            _ = 2 ^ 3 * t * u := by rw [ht]
            _ = 8 * (t * u) := by rw [show 2 ^ 3 = 8 by decide, Nat.mul_assoc]
        omega
      have hy1 : y + 1 = 2 ^ (v - 1) * u := by
        have hpow_split : 2 ^ v = 2 * 2 ^ (v - 1) := two_pow_pred_mul v hv1
        have h2fac : 2 * (y + 1) = 2 * (2 ^ (v - 1) * u) := by
          calc
            2 * (y + 1) = x + 1 := by omega
            _ = 2 ^ v * u := hfac.symm
            _ = 2 * (2 ^ (v - 1) * u) := by rw [hpow_split, Nat.mul_assoc]
        exact Nat.mul_left_cancel (by omega : 0 < 2) h2fac
      have hy_odd : y % 2 = 1 := by
        have h21 : 2 ≤ v - 1 := by omega
        have hp2 : 2 ^ 2 ∣ 2 ^ (v - 1) := Nat.pow_dvd_pow 2 h21
        obtain ⟨t, ht⟩ := hp2
        have hy4 : y + 1 = 4 * (t * u) := by
          calc
            y + 1 = 2 ^ (v - 1) * u := hy1
            _ = 2 ^ 2 * t * u := by rw [ht]
            _ = 4 * (t * u) := by rw [show 2 ^ 2 = 4 by decide, Nat.mul_assoc]
        omega
      have hy_ne1 : y ≠ 1 := by omega
      have hyS2 : InS2 y := by
        apply (inS2_iff hy_odd).mpr
        rw [hy1, val2_two_pow_mul_odd _ _ (oddPart_odd (x + 1) (by omega)),
          oddPart_two_pow_mul_odd _ _ (oddPart_odd (x + 1) (by omega))]
        exact ⟨by omega, hu⟩
      refine ⟨y, by omega, hy_odd, ?_⟩
      rw [hxy]
      exact andaloro_lemma3 hy_odd hy_ne1 (Or.inr hyS2)
  · obtain ⟨nv, hu⟩ := (inS4_iff hodd).mp hs4
    let v := val2 (x + 1)
    let u := oddPart (x + 1)
    have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
    have hv2 : 2 ≤ v := by
      have hv1 : 1 ≤ v := val2_pos_of_even (by omega) (by omega)
      omega
    let y := (x - 1) / 2
    have hpow_split : 2 ^ v = 2 * 2 ^ (v - 1) := two_pow_pred_mul v (by omega)
    have hxy : x = 2 * y + 1 := by
      have hp2 : 2 ^ 2 ∣ 2 ^ v := Nat.pow_dvd_pow 2 hv2
      obtain ⟨t, ht⟩ := hp2
      have hx4 : x + 1 = 4 * (t * u) := by
        calc
          x + 1 = 2 ^ v * u := hfac.symm
          _ = 2 ^ 2 * t * u := by rw [ht]
          _ = 4 * (t * u) := by rw [show 2 ^ 2 = 4 by decide, Nat.mul_assoc]
      omega
    have hy1 : y + 1 = 2 ^ (v - 1) * u := by
      have h2fac : 2 * (y + 1) = 2 * (2 ^ (v - 1) * u) := by
        calc
          2 * (y + 1) = x + 1 := by omega
          _ = 2 ^ v * u := hfac.symm
          _ = 2 * (2 ^ (v - 1) * u) := by rw [hpow_split, Nat.mul_assoc]
      exact Nat.mul_left_cancel (by omega : 0 < 2) h2fac
    have hy_odd : y % 2 = 1 := by
      have hp2 : 2 ^ 1 ∣ 2 ^ (v - 1) := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨t, ht⟩ := hp2
      have hy2 : y + 1 = 2 * (t * u) := by
        calc
          y + 1 = 2 ^ (v - 1) * u := hy1
          _ = 2 ^ 1 * t * u := by rw [ht]
          _ = 2 * (t * u) := by rw [Nat.pow_one, Nat.mul_assoc]
      omega
    have hy_ne1 : y ≠ 1 := by omega
    have hyS1 : InS1 y := by
      apply (inS1_iff hy_odd).mpr
      rw [hy1, val2_two_pow_mul_odd _ _ (oddPart_odd (x + 1) (by omega)),
        oddPart_two_pow_mul_odd _ _ (oddPart_odd (x + 1) (by omega))]
      exact ⟨by omega, hu⟩
    refine ⟨y, by omega, hy_odd, ?_⟩
    rw [hxy]
    exact andaloro_lemma3 hy_odd hy_ne1 (Or.inl hyS1)

/-- Positive odd `x` is minimal of level `k` iff `σ(x) = k` and no smaller odd `y < x` has `σ(y) = k`. -/
def IsMinimalOfLevel (k x : Nat) : Prop :=
  x % 2 = 1 ∧ HasTotalStoppingTime x k ∧ ∀ y, y < x → y % 2 = 1 → ¬ HasTotalStoppingTime y k

/-- **Andaloro (2000) Theorem 1:** If `x` is minimal of level `k ≥ 3`, then `σ(x) = σ(2x + 1)`. -/
theorem andaloro_theorem1 {k x : Nat} (hk : 3 ≤ k) (hmin : IsMinimalOfLevel k x) :
    andaloroSigma x = andaloroSigma (2 * x + 1) := by
  have hx1 : x ≠ 1 := by
    rintro rfl
    have hk0 : k = 0 := hasTotalStoppingTime_unique hmin.2.1 (andaloroSigma_eq_some_iff.mp andaloroSigma_one)
    omega
  have hx3 : x ≠ 3 := by
    rintro rfl
    have hk2 : k = 2 := hasTotalStoppingTime_unique hmin.2.1 (andaloroSigma_eq_some_iff.mp andaloroSigma_three)
    omega
  have hx5 : x ≠ 5 := by
    rintro rfl
    have hk1 : k = 1 := hasTotalStoppingTime_unique hmin.2.1 (andaloroSigma_eq_some_iff.mp andaloroSigma_five)
    omega
  have h12 : InS1 x ∨ InS2 x := by
    rcases (andaloro_S_partition_odd hmin.1).1 with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso
      obtain ⟨y, hylt, hyodd, hsig⟩ := andaloro_lemma4 hmin.1 hx3 hx5 (Or.inl h3)
      have hx_sig : andaloroSigma x = some k := andaloroSigma_eq_some_iff.mpr hmin.2.1
      have hy_sig : andaloroSigma y = some k := by rw [hsig, hx_sig]
      exact hmin.2.2 y hylt hyodd (andaloroSigma_eq_some_iff.mp hy_sig)
    · exfalso
      obtain ⟨y, hylt, hyodd, hsig⟩ := andaloro_lemma4 hmin.1 hx3 hx5 (Or.inr h4)
      have hx_sig : andaloroSigma x = some k := andaloroSigma_eq_some_iff.mpr hmin.2.1
      have hy_sig : andaloroSigma y = some k := by rw [hsig, hx_sig]
      exact hmin.2.2 y hylt hyodd (andaloroSigma_eq_some_iff.mp hy_sig)
  exact andaloro_lemma3 hmin.1 hx1 h12

/-! ## 3. Sufficient Congruence Progressions (`1 mod 8`, `1 mod 16`, Lemma 5, Theorem 2) -/

private theorem syracuseStep_16m_add_3 (m : Nat) :
    iterSyracuse 2 (16 * m + 3) = iterSyracuse 2 (8 * m + 1) := by
  have h1a : 3 * (16 * m + 3) + 1 = 2 ^ 1 * (24 * m + 5) := by omega
  have hs1a : syracuseStep (16 * m + 3) = 24 * m + 5 := by
    unfold syracuseStep
    rw [h1a, oddPart_two_pow_mul_odd 1 (24 * m + 5) (by omega)]
  have h2a : 3 * (24 * m + 5) + 1 = 8 * (9 * m + 2) := by omega
  have hs2a : iterSyracuse 2 (16 * m + 3) = oddPart (9 * m + 2) := by
    simp only [iterSyracuse, hs1a]
    unfold syracuseStep
    rw [h2a, show 8 * (9 * m + 2) = 4 * (2 * (9 * m + 2)) by omega,
      oddPart_four_mul _ (by omega), oddPart_two_mul _ (by omega)]
  have h1b : 3 * (8 * m + 1) + 1 = 2 ^ 2 * (6 * m + 1) := by omega
  have hs1b : syracuseStep (8 * m + 1) = 6 * m + 1 := by
    unfold syracuseStep
    rw [h1b, oddPart_two_pow_mul_odd 2 (6 * m + 1) (by omega)]
  have h2b : 3 * (6 * m + 1) + 1 = 2 * (9 * m + 2) := by omega
  have hs2b : iterSyracuse 2 (8 * m + 1) = oddPart (9 * m + 2) := by
    simp only [iterSyracuse, hs1b]
    unfold syracuseStep
    rw [h2b, oddPart_two_mul _ (by omega)]
  rw [hs2a, hs2b]

private theorem syracuseStep_16m_add_11 (m : Nat) :
    syracuseStep (16 * m + 11) = 24 * m + 17 := by
  unfold syracuseStep
  have h1 : 3 * (16 * m + 11) + 1 = 2 ^ 1 * (24 * m + 17) := by omega
  rw [h1, oddPart_two_pow_mul_odd 1 (24 * m + 17) (by omega)]

/-- **Andaloro (2000) Lemma 5:** Convergence on all `x ≡ 1 (mod 8)` implies convergence on all
positive odd integers. -/
theorem andaloro_lemma5
    (h8 : ∀ x : Nat, x % 8 = 1 → ∃ k, iterSyracuse k x = 1) :
    ∀ x : Nat, x % 2 = 1 → ∃ k, iterSyracuse k x = 1 := by
  intro x hxodd
  refine Nat.strongRecOn (motive := fun z => z % 2 = 1 → ∃ k, iterSyracuse k z = 1) x ?_ hxodd
  intro z ih hzodd
  by_cases hz1 : z = 1
  · subst hz1
    exact ⟨0, rfl⟩
  by_cases hz3 : z = 3
  · subst hz3
    exact ⟨2, by simp only [iterSyracuse, syracuseStep_three, syracuseStep_five]⟩
  by_cases hz5 : z = 5
  · subst hz5
    exact ⟨1, by simp only [iterSyracuse, syracuseStep_five]⟩
  by_cases hm8_1 : z % 8 = 1
  · exact h8 z hm8_1
  · by_cases hm8_5 : z % 8 = 5
    · let y := (z - 1) / 4
      have hzy : z = 4 * y + 1 := by omega
      have hyodd : y % 2 = 1 := by omega
      obtain ⟨k, hk⟩ := ih y (by omega) hyodd
      refine ⟨k + 1, ?_⟩
      rw [hzy]
      change iterSyracuse k (syracuseStep (4 * y + 1)) = 1
      rw [syracuseStep_four_mul_add_one]
      change iterSyracuse (k + 1) y = 1
      rw [iterSyracuse_succ_right, hk, syracuseStep_one]
    · by_cases hm16_3 : z % 16 = 3
      · let m := z / 16
        have hzm : z = 16 * m + 3 := by omega
        obtain ⟨k, hk⟩ := h8 (8 * m + 1) (by omega)
        refine ⟨k + 2, ?_⟩
        rw [Nat.add_comm k 2, iterSyracuse_add, hzm, syracuseStep_16m_add_3,
          ← iterSyracuse_add, Nat.add_comm 2 k, iterSyracuse_add, hk, iterSyracuse_one]
      · by_cases hm16_11 : z % 16 = 11
        · let m := z / 16
          have hzm : z = 16 * m + 11 := by omega
          obtain ⟨k, hk⟩ := h8 (24 * m + 17) (by omega)
          refine ⟨k + 1, ?_⟩
          rw [hzm, iterSyracuse, syracuseStep_16m_add_11]
          exact hk
        · have hm8_7 : z % 8 = 7 := by omega
          have hv3 : 3 ≤ val2 (z + 1) := by
            have hfac := two_pow_val2_mul_oddPart (z + 1) (by omega)
            have hu_odd := oddPart_odd (z + 1) (by omega)
            by_cases hv0 : val2 (z + 1) = 0
            · have hf := hfac
              rw [hv0, Nat.pow_zero, Nat.one_mul] at hf; omega
            by_cases hv1 : val2 (z + 1) = 1
            · have hf := hfac
              rw [hv1, Nat.pow_one] at hf; omega
            by_cases hv2 : val2 (z + 1) = 2
            · have hf := hfac
              have h4 : 2 ^ 2 = 4 := rfl
              rw [hv2, h4] at hf; omega
            omega
          rcases (andaloro_S_partition_odd hzodd).1 with hs1 | hs2 | hs3 | hs4
          · obtain ⟨hv_odd, hu1⟩ := (inS1_iff hzodd).mp hs1
            let v := val2 (z + 1)
            let u := oddPart (z + 1)
            let n := (v + 1) / 2
            have hn2 : 2 ≤ n := by omega
            have hv_eq : v = 2 * n - 1 := by omega
            let r := 2 * n - 2
            have hfac := two_pow_val2_mul_oddPart (z + 1) (by omega)
            have hx_ris : z + 1 = 2 ^ (r + 1 + 0) * u := by
              have hre : r + 1 + 0 = v := by omega
              rw [hre]
              exact hfac.symm
            obtain ⟨hzr, _⟩ := iterSyracuse_rising_add_one r 0 u z (oddPart_pos _ (by omega)) hx_ris
            have h10 : 2 ^ (1 + 0) = 2 := rfl
            rw [h10] at hzr
            have hr2 : r = 2 * (n - 1) := by omega
            have h3m8 : 3 ^ r % 8 = 1 := by rw [hr2]; exact three_pow_even_mod8 (n - 1)
            have hu_split : u = 4 * (u / 4) + 1 := by omega
            have hm1 : iterSyracuse r z % 8 = 1 := by
              have h2eq : iterSyracuse r z + 1 = 2 * (3 ^ r * (4 * (u / 4) + 1)) := by
                have h2e : iterSyracuse r z + 1 = 2 * (3 ^ r * u) := hzr
                rw [hu_split] at h2e
                exact h2e
              have hprod : 2 * (3 ^ r * (4 * (u / 4) + 1)) = 8 * (3 ^ r * (u / 4)) + 2 * 3 ^ r := by
                rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (3 ^ r) 4 (u / 4),
                  Nat.mul_add 2 _ (3 ^ r), ← Nat.mul_assoc 2 4 _]
              omega
            obtain ⟨k, hk⟩ := h8 (iterSyracuse r z) hm1
            refine ⟨r + k, ?_⟩
            rw [iterSyracuse_add, hk]
          · obtain ⟨hv_ev, hu3⟩ := (inS2_iff hzodd).mp hs2
            let v := val2 (z + 1)
            let u := oddPart (z + 1)
            let n := v / 2
            have hn2 : 2 ≤ n := by omega
            have hv_eq : v = 2 * n := by omega
            let r := 2 * n - 1
            have hfac := two_pow_val2_mul_oddPart (z + 1) (by omega)
            have hx_ris : z + 1 = 2 ^ (r + 1 + 0) * u := by
              have hre : r + 1 + 0 = v := by omega
              rw [hre]
              exact hfac.symm
            obtain ⟨hzr, _⟩ := iterSyracuse_rising_add_one r 0 u z (oddPart_pos _ (by omega)) hx_ris
            have h10 : 2 ^ (1 + 0) = 2 := rfl
            rw [h10] at hzr
            have h_mod8 : iterSyracuse r z % 8 = 1 := by
              let q := u / 4
              have hu_eq : u = 4 * q + 3 := by omega
              have h2pow : 2 * 3 ^ r * u = 8 * (3 ^ r * q) + 2 * 3 ^ (r + 1) := by
                calc
                  2 * 3 ^ r * u = 2 * (3 ^ r * (4 * q + 3)) := by rw [hu_eq, Nat.mul_assoc]
                  _ = 2 * (3 ^ r * (4 * q) + 3 ^ r * 3) := by rw [Nat.mul_add]
                  _ = 2 * (3 ^ r * (4 * q)) + 2 * (3 ^ r * 3) := Nat.mul_add 2 _ _
                  _ = 8 * (3 ^ r * q) + 2 * 3 ^ (r + 1) := by
                      rw [Nat.mul_left_comm (3 ^ r) 4 q, ← Nat.mul_assoc 2 4 _, ← Nat.pow_succ]
              have h3succ : 3 ^ (r + 1) % 8 = 1 := by
                have hsuc : r + 1 = 2 * n := by omega
                rw [hsuc]
                exact three_pow_even_mod8 n
              have h2r : 2 * 3 ^ r * u = iterSyracuse r z + 1 := by
                rw [Nat.mul_assoc]
                exact hzr.symm
              omega
            obtain ⟨k, hk⟩ := h8 (iterSyracuse r z) h_mod8
            refine ⟨r + k, ?_⟩
            rw [iterSyracuse_add, hk]
          · have hcoal_y : ∃ M, 1 ≤ M ∧ iterSyracuse M z = 4 * iterSyracuse M ((z - 1) / 2) + 1 := by
              let y := (z - 1) / 2
              have hzy : z = 2 * y + 1 := by omega
              have hyodd : y % 2 = 1 := by omega
              have hy_ne1 : y ≠ 1 := by omega
              have hyS2 : InS2 y := by
                apply (inS2_iff hyodd).mpr
                have hfac := two_pow_val2_mul_oddPart (z + 1) (by omega)
                have hpow_split : 2 ^ val2 (z + 1) = 2 * 2 ^ (val2 (z + 1) - 1) :=
                  two_pow_pred_mul _ (by omega)
                have hy1 : y + 1 = 2 ^ (val2 (z + 1) - 1) * oddPart (z + 1) := by
                  have h2fac : 2 * (y + 1) = 2 * (2 ^ (val2 (z + 1) - 1) * oddPart (z + 1)) := by
                    calc
                      2 * (y + 1) = z + 1 := by omega
                      _ = 2 ^ val2 (z + 1) * oddPart (z + 1) := hfac.symm
                      _ = 2 * (2 ^ (val2 (z + 1) - 1) * oddPart (z + 1)) := by
                          rw [hpow_split, Nat.mul_assoc]
                  exact Nat.mul_left_cancel (by omega : 0 < 2) h2fac
                have h1 := (inS3_iff hzodd).mp hs3
                rw [hy1, val2_two_pow_mul_odd _ _ (oddPart_odd (z + 1) (by omega)),
                  oddPart_two_pow_mul_odd _ _ (oddPart_odd (z + 1) (by omega))]
                exact ⟨by omega, h1.2⟩
              obtain ⟨M, hM, hc, _⟩ := andaloro_s1_s2_coalesce hyodd hy_ne1 (Or.inr hyS2)
              exact ⟨M, hM, by simpa [hzy] using hc⟩
            obtain ⟨M, _hM, hc⟩ := hcoal_y
            let y := (z - 1) / 2
            have hyodd : y % 2 = 1 := by omega
            obtain ⟨k, hk⟩ := ih y (by omega) hyodd
            refine ⟨k + (M + 1), ?_⟩
            rw [Nat.add_comm k (M + 1), iterSyracuse_add, iterSyracuse_succ_right, hc,
              syracuseStep_four_mul_add_one, ← iterSyracuse_succ_right, ← iterSyracuse_add,
              Nat.add_comm (M + 1) k, iterSyracuse_add, hk, iterSyracuse_one]
          · have hcoal_y : ∃ M, 1 ≤ M ∧ iterSyracuse M z = 4 * iterSyracuse M ((z - 1) / 2) + 1 := by
              let y := (z - 1) / 2
              have hzy : z = 2 * y + 1 := by omega
              have hyodd : y % 2 = 1 := by omega
              have hy_ne1 : y ≠ 1 := by omega
              have hyS1 : InS1 y := by
                apply (inS1_iff hyodd).mpr
                have hfac := two_pow_val2_mul_oddPart (z + 1) (by omega)
                have hpow_split : 2 ^ val2 (z + 1) = 2 * 2 ^ (val2 (z + 1) - 1) :=
                  two_pow_pred_mul _ (by omega)
                have hy1 : y + 1 = 2 ^ (val2 (z + 1) - 1) * oddPart (z + 1) := by
                  have h2fac : 2 * (y + 1) = 2 * (2 ^ (val2 (z + 1) - 1) * oddPart (z + 1)) := by
                    calc
                      2 * (y + 1) = z + 1 := by omega
                      _ = 2 ^ val2 (z + 1) * oddPart (z + 1) := hfac.symm
                      _ = 2 * (2 ^ (val2 (z + 1) - 1) * oddPart (z + 1)) := by
                          rw [hpow_split, Nat.mul_assoc]
                  exact Nat.mul_left_cancel (by omega : 0 < 2) h2fac
                have h1 := (inS4_iff hzodd).mp hs4
                rw [hy1, val2_two_pow_mul_odd _ _ (oddPart_odd (z + 1) (by omega)),
                  oddPart_two_pow_mul_odd _ _ (oddPart_odd (z + 1) (by omega))]
                exact ⟨by omega, h1.2⟩
              obtain ⟨M, hM, hc, _⟩ := andaloro_s1_s2_coalesce hyodd hy_ne1 (Or.inl hyS1)
              exact ⟨M, hM, by simpa [hzy] using hc⟩
            obtain ⟨M, _hM, hc⟩ := hcoal_y
            let y := (z - 1) / 2
            have hyodd : y % 2 = 1 := by omega
            obtain ⟨k, hk⟩ := ih y (by omega) hyodd
            refine ⟨k + (M + 1), ?_⟩
            rw [Nat.add_comm k (M + 1), iterSyracuse_add, iterSyracuse_succ_right, hc,
              syracuseStep_four_mul_add_one, ← iterSyracuse_succ_right, ← iterSyracuse_add,
              Nat.add_comm (M + 1) k, iterSyracuse_add, hk, iterSyracuse_one]

/-- Universal 2-step identity for `w = 64x + 49`: `T²(64x + 49) = T²(2x + 1)` for all odd `x`. -/
theorem iterSyracuse_two_64x_add_49 (x : Nat) (hodd : x % 2 = 1) :
    iterSyracuse 2 (64 * x + 49) = iterSyracuse 2 (2 * x + 1) := by
  have h1a : 3 * (64 * x + 49) + 1 = 2 ^ 2 * (48 * x + 37) := by omega
  have hs1a : syracuseStep (64 * x + 49) = 48 * x + 37 := by
    unfold syracuseStep
    rw [h1a, oddPart_two_pow_mul_odd 2 (48 * x + 37) (by omega)]
  have h2a : 3 * (48 * x + 37) + 1 = 16 * (9 * x + 7) := by omega
  have hs2a : iterSyracuse 2 (64 * x + 49) = oddPart (9 * x + 7) := by
    simp only [iterSyracuse, hs1a]
    unfold syracuseStep
    rw [h2a, show 16 * (9 * x + 7) = 4 * (4 * (9 * x + 7)) by omega,
      oddPart_four_mul _ (by omega), oddPart_four_mul _ (by omega)]
  have h1b : 3 * (2 * x + 1) + 1 = 2 ^ 1 * (3 * x + 2) := by omega
  have hs1b : syracuseStep (2 * x + 1) = 3 * x + 2 := by
    unfold syracuseStep
    rw [h1b, oddPart_two_pow_mul_odd 1 (3 * x + 2) (by omega)]
  have h2b : 3 * (3 * x + 2) + 1 = 9 * x + 7 := by omega
  have hs2b : iterSyracuse 2 (2 * x + 1) = oddPart (9 * x + 7) := by
    simp only [iterSyracuse, hs1b]
    unfold syracuseStep
    rw [h2b]
  rw [hs2a, hs2b]

theorem andaloroSigma_64x_add_49 (x : Nat) (hodd : x % 2 = 1) :
    andaloroSigma (64 * x + 49) = andaloroSigma (2 * x + 1) := by
  have hx1 : 1 ≤ x := by omega
  refine andaloroSigma_eq_of_coalesce (m := 2) ?_ ?_ (iterSyracuse_two_64x_add_49 x hodd)
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp only [iterSyracuse]; omega
    · have hj1 : j = 1 := by omega
      subst hj1
      have hs1a : syracuseStep (64 * x + 49) = 48 * x + 37 := by
        unfold syracuseStep
        have h1a : 3 * (64 * x + 49) + 1 = 2 ^ 2 * (48 * x + 37) := by omega
        rw [h1a, oddPart_two_pow_mul_odd 2 (48 * x + 37) (by omega)]
      simp only [iterSyracuse, hs1a]
      omega
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp only [iterSyracuse]; omega
    · have hj1 : j = 1 := by omega
      subst hj1
      have hs1b : syracuseStep (2 * x + 1) = 3 * x + 2 := by
        unfold syracuseStep
        have h1b : 3 * (2 * x + 1) + 1 = 2 ^ 1 * (3 * x + 2) := by omega
        rw [h1b, oddPart_two_pow_mul_odd 1 (3 * x + 2) (by omega)]
      simp only [iterSyracuse, hs1b]
      omega

/-- Coalescence for Theorem 2: if `x ≡ 1 (mod 8)`, then `T²(64x + 49) = T²(x)`. -/
theorem iterSyracuse_two_64x_add_49_mod8 (x : Nat) (h8 : x % 8 = 1) :
    iterSyracuse 2 (64 * x + 49) = iterSyracuse 2 x := by
  let m := x / 8
  have hx : x = 8 * m + 1 := by omega
  have hxodd : x % 2 = 1 := by omega
  have hL : iterSyracuse 2 (64 * x + 49) = oddPart (9 * m + 2) := by
    have h1a : 3 * (64 * x + 49) + 1 = 2 ^ 2 * (48 * x + 37) := by omega
    have hs1a : syracuseStep (64 * x + 49) = 48 * x + 37 := by
      unfold syracuseStep
      rw [h1a, oddPart_two_pow_mul_odd 2 (48 * x + 37) (by omega)]
    have h2a : 3 * (48 * x + 37) + 1 = 128 * (9 * m + 2) := by omega
    simp only [iterSyracuse, hs1a]
    unfold syracuseStep
    rw [h2a, show 128 * (9 * m + 2) = 4 * (4 * (4 * (2 * (9 * m + 2)))) by omega,
      oddPart_four_mul _ (by omega), oddPart_four_mul _ (by omega),
      oddPart_four_mul _ (by omega), oddPart_two_mul _ (by omega)]
  have hR : iterSyracuse 2 x = oddPart (9 * m + 2) := by
    have h1b : 3 * x + 1 = 2 ^ 2 * (6 * m + 1) := by omega
    have hs1b : syracuseStep x = 6 * m + 1 := by
      unfold syracuseStep
      rw [h1b, oddPart_two_pow_mul_odd 2 (6 * m + 1) (by omega)]
    have h2b : 3 * (6 * m + 1) + 1 = 2 * (9 * m + 2) := by omega
    simp only [iterSyracuse, hs1b]
    unfold syracuseStep
    rw [h2b, oddPart_two_mul _ (by omega)]
  rw [hL, hR]

/-- **Andaloro (2000) Theorem 2:** Convergence on all `x ≡ 1 (mod 16)` implies convergence on all
positive odd integers under `syracuseStep`. -/
theorem andaloro_theorem2
    (h16 : ∀ x : Nat, x % 16 = 1 → ∃ k, iterSyracuse k x = 1) :
    ∀ x : Nat, x % 2 = 1 → ∃ k, iterSyracuse k x = 1 := by
  refine andaloro_lemma5 ?_
  intro x hx8
  obtain ⟨k, hk⟩ := h16 (64 * x + 49) (by omega)
  refine ⟨k + 2, ?_⟩
  rw [Nat.add_comm k 2, iterSyracuse_add, ← iterSyracuse_two_64x_add_49_mod8 x hx8,
    ← iterSyracuse_add, Nat.add_comm 2 k, iterSyracuse_add, hk, iterSyracuse_one]

theorem iterSyracuse_embeds (k x : Nat) (hodd : x % 2 = 1) :
    ∃ m, iterCollatz m x = iterSyracuse k x := by
  induction k generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨a, _, ha⟩ := syracuseStep_embeds x hodd
    obtain ⟨b, hb⟩ := ih (syracuseStep x) (syracuseStep_odd x)
    refine ⟨a + b, ?_⟩
    rw [iterCollatz_add, ha, hb]
    rfl

private theorem oddPart_collatzStep (n : Nat) (hn : 1 ≤ n) :
    oddPart (collatzStep n) = if n % 2 = 0 then oddPart n else syracuseStep n := by
  unfold collatzStep
  split
  · rename_i hev
    exact (oddPart_two_mul (n / 2) (by omega)).symm.trans (congrArg oddPart (by omega))
  · rfl

private theorem oddPart_iterCollatz_embeds :
    ∀ m n : Nat, 1 ≤ n → ∃ j, iterSyracuse j (oddPart n) = oddPart (iterCollatz m n)
  | 0, _n, _ => ⟨0, rfl⟩
  | m + 1, n, hn => by
    obtain ⟨j, hj⟩ := oddPart_iterCollatz_embeds m (collatzStep n) (collatzStep_pos n hn)
    simp only [iterCollatz]
    rw [oddPart_collatzStep n hn] at hj
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte] at hj
      exact ⟨j, hj⟩
    · simp only [hev, ↓reduceIte] at hj
      have hne1 : n % 2 = 1 := by omega
      have hop_n : oddPart n = n := by
        rw [oddPart]
        split
        · omega
        · rfl
      rw [hop_n]
      exact ⟨j + 1, hj⟩

/-- **Global Andaloro (2000) Theorem 2 Equivalence:** the full Collatz Conjecture on all
positive integers is equivalent to Syracuse convergence on the progression `x ≡ 1 (mod 16)`. -/
theorem collatzConjecture_iff_mod16_one :
    CollatzConjecture ↔ ∀ x : Nat, x % 16 = 1 → ∃ k, iterSyracuse k x = 1 := by
  constructor
  · intro hcoll x hx16
    have hop_x : oddPart x = x := by
      rw [oddPart]
      split
      · omega
      · rfl
    obtain ⟨m, hm⟩ := hcoll x (by omega)
    obtain ⟨j, hj⟩ := oddPart_iterCollatz_embeds m x (by omega)
    rw [hop_x, hm] at hj
    have hop1 : oddPart 1 = 1 := by
      rw [oddPart]
      split
      · omega
      · rfl
    rw [hop1] at hj
    exact ⟨j, hj⟩
  · intro h16 n hn1
    have hodd := andaloro_theorem2 h16 (oddPart n) (oddPart_odd n hn1)
    obtain ⟨a, ha⟩ := oddPart_embeds_collatz n hn1
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨b, hb⟩ := iterSyracuse_embeds k (oddPart n) (oddPart_odd n hn1)
    refine ⟨a + b, ?_⟩
    rw [iterCollatz_add, ha, hb, hk]

/-! ## 4. Exceptional Numbers `x_j` of Level `k > 2` (Lemmas 6–7, Theorems 3–4) -/

/-- Iteration of Andaloro's `f(w) = 4w + 1`. -/
def iterFourAddOne : Nat → Nat → Nat
  | 0, u => u
  | p + 1, u => 4 * iterFourAddOne p u + 1

/-- Generated family `G_x = {f^p(x) | p ∈ ℕ} ∪ {f^p(2x + 1) | p ∈ ℕ}`. -/
def InGenSet (x w : Nat) : Prop :=
  (∃ p, w = iterFourAddOne p x) ∨ (∃ p, w = iterFourAddOne p (2 * x + 1))

/-- Stopping-level set `L_k = {x ∈ 2ℕ + 1 | σ(x) = k}`. -/
def InLevelSet (k x : Nat) : Prop :=
  x % 2 = 1 ∧ HasTotalStoppingTime x k

private theorem iterFourAddOne_succ_mod8 :
    ∀ p u : Nat, u % 2 = 1 → iterFourAddOne (p + 1) u % 8 = 5
  | 0, u, hu => by
    simp only [iterFourAddOne]
    omega
  | p + 1, u, hu => by
    have ih := iterFourAddOne_succ_mod8 p u hu
    change (4 * iterFourAddOne (p + 1) u + 1) % 8 = 5
    omega

private theorem inGenSet_four_mul_add_one {x w : Nat} (h : InGenSet x w) :
    InGenSet x (4 * w + 1) := by
  rcases h with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact Or.inl ⟨p + 1, rfl⟩
  · exact Or.inr ⟨p + 1, rfl⟩

private theorem inLevelSet_gt_five {k x : Nat} (hk : 3 ≤ k) (hx : InLevelSet k x) :
    5 < x := by
  have hx1 : x ≠ 1 := by
    rintro rfl
    have := hasTotalStoppingTime_unique hx.2 (andaloroSigma_eq_some_iff.mp andaloroSigma_one)
    omega
  have hx3 : x ≠ 3 := by
    rintro rfl
    have := hasTotalStoppingTime_unique hx.2 (andaloroSigma_eq_some_iff.mp andaloroSigma_three)
    omega
  have hx5 : x ≠ 5 := by
    rintro rfl
    have := hasTotalStoppingTime_unique hx.2 (andaloroSigma_eq_some_iff.mp andaloroSigma_five)
    omega
  have hx_odd := hx.1
  omega

/-- Constructive Syracuse inverse-step lift keeping `y > 1` odd and coprime to `3`. -/
def liftStoppingLevel (y : Nat) : Nat :=
  if y % 9 = 7 then (16 * y - 1) / 3
  else if y % 3 = 1 then (4 * y - 1) / 3
  else if y % 9 = 5 then (8 * y - 1) / 3
  else (2 * y - 1) / 3

private theorem liftStoppingLevel_spec (y : Nat) (hy_odd : y % 2 = 1) (hy1 : 1 < y)
    (hy3 : y % 3 ≠ 0) :
    liftStoppingLevel y % 2 = 1 ∧ 1 < liftStoppingLevel y ∧
      liftStoppingLevel y % 3 ≠ 0 ∧ syracuseStep (liftStoppingLevel y) = y := by
  unfold liftStoppingLevel
  split
  · rename_i h9_7
    let z := (16 * y - 1) / 3
    have hz : 3 * z + 1 = 2 ^ 4 * y := by
      have hdiv : 3 ∣ 16 * y - 1 := by omega
      omega
    refine ⟨by omega, by omega, by omega, ?_⟩
    unfold syracuseStep
    rw [hz, oddPart_two_pow_mul_odd 4 y hy_odd]
  · split
    · rename_i _h9_7 h3_1
      let z := (4 * y - 1) / 3
      have hz : 3 * z + 1 = 2 ^ 2 * y := by omega
      refine ⟨by omega, by omega, by omega, ?_⟩
      unfold syracuseStep
      rw [hz, oddPart_two_pow_mul_odd 2 y hy_odd]
    · split
      · rename_i _h9_7 _h3_1 h9_5
        let z := (8 * y - 1) / 3
        have hz : 3 * z + 1 = 2 ^ 3 * y := by omega
        refine ⟨by omega, by omega, by omega, ?_⟩
        unfold syracuseStep
        rw [hz, oddPart_two_pow_mul_odd 3 y hy_odd]
      · rename_i _h9_7 _h3_1 h9_not5
        have h3_2 : y % 3 = 2 := by omega
        let z := (2 * y - 1) / 3
        have hz : 3 * z + 1 = 2 ^ 1 * y := by omega
        refine ⟨by omega, by omega, by omega, ?_⟩
        unfold syracuseStep
        rw [hz, oddPart_two_pow_mul_odd 1 y hy_odd]

private theorem lift_chain_exists (m : Nat) :
    ∃ x, x % 2 = 1 ∧ 1 < x ∧ x % 3 ≠ 0 ∧ HasTotalStoppingTime x (m + 1) := by
  induction m with
  | zero =>
    exact ⟨5, by decide, by decide, by decide, andaloroSigma_eq_some_iff.mp andaloroSigma_five⟩
  | succ m ih =>
    obtain ⟨y, hy_odd, hy1, hy3, hsy⟩ := ih
    obtain ⟨hz_odd, hz1, hz3, hstep⟩ := liftStoppingLevel_spec y hy_odd hy1 hy3
    refine ⟨liftStoppingLevel y, hz_odd, hz1, hz3, ?_⟩
    exact (hasTotalStoppingTime_step_iff (by omega)).mpr (by rwa [hstep])

/-- Unconditional non-emptiness of every stopping-time level `L_k`. -/
theorem levelSet_nonempty (k : Nat) : ∃ x, InLevelSet k x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, by decide, andaloroSigma_eq_some_iff.mp andaloroSigma_one⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨x, hx_odd, _, _, hsx⟩ := lift_chain_exists m
    exact ⟨x, hx_odd, hsx⟩

private noncomputable def natFindLeastBelow (P : Nat → Prop) :
    ∀ n : Nat, P n → { k : Nat // k ≤ n ∧ P k ∧ ∀ y, y < k → ¬ P y } :=
  fun n => Nat.strongRecOn (motive := fun z => P z → { k : Nat // k ≤ z ∧ P k ∧ ∀ y, y < k → ¬ P y }) n
    fun z ih hz => by
      open Classical in
      by_cases hsm : ∃ y, y < z ∧ P y
      · obtain ⟨y, hylt, hy⟩ := Classical.indefiniteDescription (fun y => y < z ∧ P y) hsm
        obtain ⟨k, hk1, hk2, hk3⟩ := ih y hylt hy
        exact ⟨k, by omega, hk2, hk3⟩
      · exact ⟨z, Nat.le_refl z, hz, fun y hy hpy => hsm ⟨y, hy, hpy⟩⟩

private noncomputable def natFindLeast {P : Nat → Prop} (h : ∃ n, P n) :
    { k : Nat // P k ∧ ∀ y, y < k → ¬ P y } := by
  open Classical in
  have hn := natFindLeastBelow P (Classical.choose h) (Classical.choose_spec h)
  exact ⟨hn.1, hn.2.2.1, hn.2.2.2⟩

/-- Prefix specification for Andaloro's exceptional numbers `xs 0 .. xs (m - 1)` at level `k`. -/
def IsExceptionalPrefix (k m : Nat) (xs : Nat → Nat) : Prop :=
  ∀ j, j < m →
    InLevelSet k (xs j) ∧
    (∀ i, i < j → ¬ InGenSet (xs i) (xs j)) ∧
    (∀ y, y < xs j → InLevelSet k y → ∃ i, i < j ∧ InGenSet (xs i) y)

theorem isExceptionalPrefix_strictMono {k m : Nat} {xs : Nat → Nat}
    (hpref : IsExceptionalPrefix k m xs) {i j : Nat} (hij : i < j) (hj : j < m) :
    xs i < xs j := by
  refine Classical.byContradiction fun hle => ?_
  have hle' : xs j ≤ xs i := by omega
  rcases Nat.eq_or_lt_of_le hle' with heq | hlt
  · have hno := (hpref j hj).2.1 i hij
    exact hno (Or.inl ⟨0, heq⟩)
  · obtain ⟨r, hri, hgen⟩ := (hpref i (by omega)).2.2 (xs j) hlt (hpref j hj).1
    exact (hpref j hj).2.1 r (by omega) hgen

/-- Prefix version of **Andaloro (2000) Lemma 6** for `k > 2`. -/
theorem andaloro_lemma6_prefix {k m : Nat} (hk : 2 < k) {xs : Nat → Nat}
    (hpref : IsExceptionalPrefix k m xs) :
    ∀ j, j < m → 3 < xs j ∧ xs j % 16 ≠ 3 ∧ xs j % 8 ≠ 5 := by
  intro j
  refine Nat.strongRecOn (motive := fun j => j < m → 3 < xs j ∧ xs j % 16 ≠ 3 ∧ xs j % 8 ≠ 5) j ?_
  intro j ih hj
  have hmem := (hpref j hj).1
  have hgt5 := inLevelSet_gt_five hk hmem
  have hm8_5 : xs j % 8 ≠ 5 := by
    intro hm5
    let y := (xs j - 1) / 4
    have hxy : xs j = 4 * y + 1 := by omega
    have hyodd : y % 2 = 1 := by omega
    have hy1 : y ≠ 1 := by omega
    have hsig : andaloroSigma y = andaloroSigma (xs j) := by
      rw [hxy]
      exact andaloro_lemma2 y hyodd hy1
    have hy_mem : InLevelSet k y := by
      refine ⟨hyodd, andaloroSigma_eq_some_iff.mp ?_⟩
      rw [hsig]
      exact andaloroSigma_eq_some_iff.mpr hmem.2
    obtain ⟨i, hij, hgen⟩ := (hpref j hj).2.2 y (by omega) hy_mem
    have hbad : InGenSet (xs i) (xs j) := by
      rw [hxy]
      exact inGenSet_four_mul_add_one hgen
    exact (hpref j hj).2.1 i hij hbad
  have hm16_3 : xs j % 16 ≠ 3 := by
    intro hm3
    let y := (xs j - 1) / 2
    have hxy : xs j = 2 * y + 1 := by omega
    have hy_mod8 : y % 8 = 1 := by omega
    have hy_odd : y % 2 = 1 := by omega
    have hy1 : y ≠ 1 := by omega
    have hyS1 : InS1 y := ⟨1, y / 8, by decide, by omega⟩
    have hsig : andaloroSigma y = andaloroSigma (xs j) := by
      rw [hxy]
      exact andaloro_lemma3 hy_odd hy1 (Or.inl hyS1)
    have hy_mem : InLevelSet k y := by
      refine ⟨hy_odd, andaloroSigma_eq_some_iff.mp ?_⟩
      rw [hsig]
      exact andaloroSigma_eq_some_iff.mpr hmem.2
    obtain ⟨i, hij, hgen⟩ := (hpref j hj).2.2 y (by omega) hy_mem
    have hxi_odd := (hpref i (by omega)).1.1
    rcases hgen with ⟨p, hp⟩ | ⟨p, hp⟩
    · rcases Nat.eq_zero_or_pos p with rfl | hp_pos
      · have hy_eq : y = xs i := hp
        rw [hy_eq] at hxy
        exact (hpref j hj).2.1 i hij (Or.inr ⟨0, hxy⟩)
      · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        have hmod8 := iterFourAddOne_succ_mod8 p' (xs i) hxi_odd
        omega
    · rcases Nat.eq_zero_or_pos p with rfl | hp_pos
      · have hy_eq : y = 2 * xs i + 1 := hp
        omega
      · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        have hmod8 := iterFourAddOne_succ_mod8 p' (2 * xs i + 1) (by omega)
        omega
  exact ⟨by omega, hm16_3, hm8_5⟩

/-- Prefix version of **Andaloro (2000) Lemma 7** for `k > 2`. -/
theorem andaloro_lemma7_prefix {k m : Nat} (hk : 2 < k) {xs : Nat → Nat}
    (hpref : IsExceptionalPrefix k m xs) :
    ∀ j, j < m → ¬ InS3 (xs j) ∧ ¬ InS4 (xs j) := by
  intro j
  refine Nat.strongRecOn (motive := fun j => j < m → ¬ InS3 (xs j) ∧ ¬ InS4 (xs j)) j ?_
  intro j ih hj
  have hmem := (hpref j hj).1
  have hl6 := andaloro_lemma6_prefix hk hpref j hj
  have hgt5 := inLevelSet_gt_five hk hmem
  have hnot34 : ¬ (InS3 (xs j) ∨ InS4 (xs j)) := by
    intro h34
    have hm8_7 : xs j % 8 = 7 := by
      have hfac := two_pow_val2_mul_oddPart (xs j + 1) (by omega)
      have hxodd_j : xs j % 2 = 1 := hmem.1
      have hv_pos : 1 ≤ val2 (xs j + 1) := val2_pos_of_even (by omega) (by omega)
      rcases h34 with hs3 | hs4
      · obtain ⟨hv_odd, hu3⟩ := (inS3_iff hmem.1).mp hs3
        by_cases hv1 : val2 (xs j + 1) = 1
        · have hf := hfac
          rw [hv1, Nat.pow_one] at hf
          omega
        · have hv3 : 3 ≤ val2 (xs j + 1) := by omega
          have hp2 : 2 ^ 3 ∣ 2 ^ val2 (xs j + 1) := Nat.pow_dvd_pow 2 hv3
          obtain ⟨t, ht⟩ := hp2
          have hx8 : xs j + 1 = 8 * (t * oddPart (xs j + 1)) := by
            calc
              xs j + 1 = 2 ^ val2 (xs j + 1) * oddPart (xs j + 1) := hfac.symm
              _ = 2 ^ 3 * t * oddPart (xs j + 1) := by rw [ht]
              _ = 8 * (t * oddPart (xs j + 1)) := by rw [show 2 ^ 3 = 8 by decide, Nat.mul_assoc]
          omega
      · obtain ⟨hv_ev, hu1⟩ := (inS4_iff hmem.1).mp hs4
        by_cases hv2 : val2 (xs j + 1) = 2
        · have hf := hfac
          have h4 : 2 ^ 2 = 4 := rfl
          rw [hv2, h4] at hf
          omega
        · have hv4 : 4 ≤ val2 (xs j + 1) := by omega
          have hp2 : 2 ^ 3 ∣ 2 ^ val2 (xs j + 1) := Nat.pow_dvd_pow 2 (by omega)
          obtain ⟨t, ht⟩ := hp2
          have hx8 : xs j + 1 = 8 * (t * oddPart (xs j + 1)) := by
            calc
              xs j + 1 = 2 ^ val2 (xs j + 1) * oddPart (xs j + 1) := hfac.symm
              _ = 2 ^ 3 * t * oddPart (xs j + 1) := by rw [ht]
              _ = 8 * (t * oddPart (xs j + 1)) := by rw [show 2 ^ 3 = 8 by decide, Nat.mul_assoc]
          omega
    let y := (xs j - 1) / 2
    have hxy : xs j = 2 * y + 1 := by omega
    have hy_odd : y % 2 = 1 := by omega
    have hy1 : y ≠ 1 := by omega
    have hyS12 : InS1 y ∨ InS2 y := by
      have hfac := two_pow_val2_mul_oddPart (xs j + 1) (by omega)
      have hu_odd := oddPart_odd (xs j + 1) (by omega)
      have hv_pos : 2 ≤ val2 (xs j + 1) := by
        by_cases hv0 : val2 (xs j + 1) = 0
        · have hf := hfac
          rw [hv0, Nat.pow_zero, Nat.one_mul] at hf; omega
        by_cases hv1 : val2 (xs j + 1) = 1
        · have hf := hfac
          rw [hv1, Nat.pow_one] at hf; omega
        omega
      have hpow_split : 2 ^ val2 (xs j + 1) = 2 * 2 ^ (val2 (xs j + 1) - 1) :=
        two_pow_pred_mul _ (by omega)
      have hy1_eq : y + 1 = 2 ^ (val2 (xs j + 1) - 1) * oddPart (xs j + 1) := by
        have h2fac : 2 * (y + 1) = 2 * (2 ^ (val2 (xs j + 1) - 1) * oddPart (xs j + 1)) := by
          calc
            2 * (y + 1) = xs j + 1 := by omega
            _ = 2 ^ val2 (xs j + 1) * oddPart (xs j + 1) := hfac.symm
            _ = 2 * (2 ^ (val2 (xs j + 1) - 1) * oddPart (xs j + 1)) := by
                rw [hpow_split, Nat.mul_assoc]
        exact Nat.mul_left_cancel (by omega : 0 < 2) h2fac
      have hvu_y : val2 (y + 1) = val2 (xs j + 1) - 1 ∧ oddPart (y + 1) = oddPart (xs j + 1) := by
        rw [hy1_eq]
        exact ⟨val2_two_pow_mul_odd _ _ hu_odd, oddPart_two_pow_mul_odd _ _ hu_odd⟩
      rcases h34 with hs3 | hs4
      · obtain ⟨hv_odd, hu3⟩ := (inS3_iff hmem.1).mp hs3
        exact Or.inr ((inS2_iff hy_odd).mpr ⟨by omega, by rw [hvu_y.2]; exact hu3⟩)
      · obtain ⟨hv_ev, hu1⟩ := (inS4_iff hmem.1).mp hs4
        exact Or.inl ((inS1_iff hy_odd).mpr ⟨by omega, by rw [hvu_y.2]; exact hu1⟩)
    have hsig : andaloroSigma y = andaloroSigma (xs j) := by
      rw [hxy]
      exact andaloro_lemma3 hy_odd hy1 hyS12
    have hy_mem : InLevelSet k y := by
      refine ⟨hy_odd, andaloroSigma_eq_some_iff.mp ?_⟩
      rw [hsig]
      exact andaloroSigma_eq_some_iff.mpr hmem.2
    obtain ⟨i, hij, hgen⟩ := (hpref j hj).2.2 y (by omega) hy_mem
    have hxi_mem := (hpref i (by omega)).1
    have hxi34 : InS3 (xs i) ∨ InS4 (xs i) := by
      rcases hgen with ⟨p, hp⟩ | ⟨p, hp⟩
      · rcases Nat.eq_zero_or_pos p with rfl | hp_pos
        · have hy_eq : y = xs i := hp
          rw [hy_eq] at hxy
          exact absurd (Or.inr ⟨0, hxy⟩) ((hpref j hj).2.1 i hij)
        · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
          have hmod8 := iterFourAddOne_succ_mod8 p' (xs i) hxi_mem.1
          omega
      · rcases Nat.eq_zero_or_pos p with rfl | hp_pos
        · have hy_eq : y = 2 * xs i + 1 := hp
          have hx4 : xs j + 1 = 4 * (xs i + 1) := by omega
          have hfac := two_pow_val2_mul_oddPart (xs i + 1) (by omega)
          have h4fac : xs j + 1 = 2 ^ (val2 (xs i + 1) + 2) * oddPart (xs i + 1) := by
            calc
              xs j + 1 = 4 * (xs i + 1) := hx4
              _ = 4 * (2 ^ val2 (xs i + 1) * oddPart (xs i + 1)) := by rw [hfac]
              _ = 2 ^ (val2 (xs i + 1) + 2) * oddPart (xs i + 1) := by
                  rw [Nat.pow_add, show 2 ^ 2 = 4 by decide, Nat.mul_left_comm, Nat.mul_assoc]
          have hvu_eq : val2 (xs j + 1) = val2 (xs i + 1) + 2 ∧
              oddPart (xs j + 1) = oddPart (xs i + 1) := by
            rw [h4fac]
            exact ⟨val2_two_pow_mul_odd _ _ (oddPart_odd (xs i + 1) (by omega)),
              oddPart_two_pow_mul_odd _ _ (oddPart_odd (xs i + 1) (by omega))⟩
          rcases h34 with hs3 | hs4
          · obtain ⟨hv_odd, hu3⟩ := (inS3_iff hmem.1).mp hs3
            exact Or.inl ((inS3_iff hxi_mem.1).mpr ⟨by omega, by rw [← hvu_eq.2]; exact hu3⟩)
          · obtain ⟨hv_ev, hu1⟩ := (inS4_iff hmem.1).mp hs4
            exact Or.inr ((inS4_iff hxi_mem.1).mpr ⟨by omega, by rw [← hvu_eq.2]; exact hu1⟩)
        · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
          have hmod8 := iterFourAddOne_succ_mod8 p' (2 * xs i + 1) (by omega)
          omega
    have hihi := ih i hij (by omega)
    rcases hxi34 with hs3 | hs4
    · exact hihi.1 hs3
    · exact hihi.2 hs4
  exact ⟨fun h => hnot34 (Or.inl h), fun h => hnot34 (Or.inr h)⟩

/-- Prefix version of **Andaloro (2000) Theorem 3** for `k > 2`. -/
theorem andaloro_theorem3_prefix {k m : Nat} (hk : 2 < k) {xs : Nat → Nat}
    (hpref : IsExceptionalPrefix k m xs) :
    ∀ j, j < m → andaloroSigma (xs j) = andaloroSigma (2 * xs j + 1) := by
  intro j hj
  have hmem := (hpref j hj).1
  have hgt5 := inLevelSet_gt_five hk hmem
  have hnot34 := andaloro_lemma7_prefix hk hpref j hj
  have h12 : InS1 (xs j) ∨ InS2 (xs j) := by
    rcases (andaloro_S_partition_odd hmem.1).1 with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd h3 hnot34.1
    · exact absurd h4 hnot34.2
  exact andaloro_lemma3 hmem.1 (by omega) h12

private theorem exceptional_extension_exists {k m : Nat} (hk : 2 < k) {xs : Nat → Nat}
    (hpref : IsExceptionalPrefix k m xs) :
    ∃ w, InLevelSet k w ∧ ∀ i, i < m → ¬ InGenSet (xs i) w := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · obtain ⟨w, hw⟩ := levelSet_nonempty k
    exact ⟨w, hw, fun _ hi => by omega⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    let prev := xs m'
    have hprev_mem := (hpref m' (by omega)).1
    let w := 64 * prev + 49
    have hsig_prev := andaloro_theorem3_prefix hk hpref m' (by omega)
    have hsig_w := andaloroSigma_64x_add_49 prev hprev_mem.1
    have hw_mem : InLevelSet k w := by
      refine ⟨by omega, andaloroSigma_eq_some_iff.mp ?_⟩
      rw [hsig_w, ← hsig_prev]
      exact andaloroSigma_eq_some_iff.mpr hprev_mem.2
    refine ⟨w, hw_mem, fun i hi hgen => ?_⟩
    have hi_le : i ≤ m' := by omega
    have hle_prev : xs i ≤ prev := by
      rcases Nat.eq_or_lt_of_le hi_le with rfl | hlt
      · exact Nat.le_refl prev
      · exact Nat.le_of_lt (isExceptionalPrefix_strictMono hpref hlt (by omega))
    have hxi_odd := (hpref i hi).1.1
    rcases hgen with ⟨p, hp⟩ | ⟨p, hp⟩
    · rcases Nat.eq_zero_or_pos p with rfl | hp_pos
      · have hweq : w = xs i := hp
        have hw_gt : prev < w := by omega
        omega
      · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        have hmod8 := iterFourAddOne_succ_mod8 p' (xs i) hxi_odd
        omega
    · rcases Nat.eq_zero_or_pos p with rfl | hp_pos
      · have hweq : w = 2 * xs i + 1 := hp
        omega
      · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        have hmod8 := iterFourAddOne_succ_mod8 p' (2 * xs i + 1) (by omega)
        omega

private theorem isExceptionalPrefix_extend {k m : Nat} {xs : Nat → Nat}
    (hxs : IsExceptionalPrefix k m xs)
    (xm : Nat) (hxm : InLevelSet k xm ∧ ∀ i, i < m → ¬ InGenSet (xs i) xm)
    (hmin : ∀ y, y < xm → ¬ (InLevelSet k y ∧ ∀ i, i < m → ¬ InGenSet (xs i) y)) :
    IsExceptionalPrefix k (m + 1) (fun i => if i < m then xs i else xm) := by
  intro j hj
  by_cases hjm : j < m
  · have hxs_j : (fun i => if i < m then xs i else xm) j = xs j := by dsimp; simp [hjm]
    have hold := hxs j hjm
    refine ⟨?_, fun i hij => ?_, fun y hy_lt hy_mem => ?_⟩
    · rw [hxs_j]; exact hold.1
    · have him : i < m := by omega
      have hxs_i : (fun r => if r < m then xs r else xm) i = xs i := by dsimp; simp [him]
      rw [hxs_i, hxs_j]
      exact hold.2.1 i hij
    · rw [hxs_j] at hy_lt
      obtain ⟨i, hij, hgen⟩ := hold.2.2 y hy_lt hy_mem
      have him : i < m := by omega
      have hxs_i : (fun r => if r < m then xs r else xm) i = xs i := by dsimp; simp [him]
      exact ⟨i, hij, by rw [hxs_i]; exact hgen⟩
  · have hj_eq : j = m := by omega
    have hxs_j : (fun i => if i < m then xs i else xm) j = xm := by dsimp; simp [hjm]
    refine ⟨?_, fun i hij => ?_, fun y hy_lt hy_mem => ?_⟩
    · rw [hxs_j]; exact hxm.1
    · have him : i < m := by omega
      have hxs_i : (fun r => if r < m then xs r else xm) i = xs i := by dsimp; simp [him]
      rw [hxs_i, hxs_j]
      exact hxm.2 i him
    · rw [hxs_j] at hy_lt
      have hnot := hmin y hy_lt
      refine Classical.byContradiction fun hnone => ?_
      apply hnot
      refine ⟨hy_mem, fun i him hgen => ?_⟩
      apply hnone
      have hxs_i : (fun r => if r < m then xs r else xm) i = xs i := by dsimp; simp [him]
      exact ⟨i, by omega, by rw [hxs_i]; exact hgen⟩

private noncomputable def exceptionalStep (k : Nat) (hk : 2 < k) :
    (m : Nat) → { xs : Nat → Nat // IsExceptionalPrefix k m xs }
  | 0 => ⟨fun _ => 0, fun _ hj => by omega⟩
  | m + 1 =>
    let cur := exceptionalStep k hk m
    let xm := natFindLeast (exceptional_extension_exists hk cur.2)
    ⟨fun i => if i < m then cur.1 i else xm.1,
      isExceptionalPrefix_extend cur.2 xm.1 xm.2.1 xm.2.2⟩

private theorem exceptionalStep_agree (k : Nat) (hk : 2 < k) :
    ∀ n i : Nat, i ≤ n → (exceptionalStep k hk (n + 1)).1 i = (exceptionalStep k hk (i + 1)).1 i
  | 0, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | n + 1, i, hi => by
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have hlt' : i < n + 1 := hlt
      have hstep : (exceptionalStep k hk (n + 2)).1 i = (exceptionalStep k hk (n + 1)).1 i := by
        show (if i < n + 1 then (exceptionalStep k hk (n + 1)).1 i else _) = _
        simp [hlt']
      rw [hstep]
      exact exceptionalStep_agree k hk n i (by omega)

/-- The infinite strictly increasing sequence `x_0, x_1, x_2, ...` of exceptional numbers
of stopping level `k > 2`. -/
noncomputable def exceptionalSeq (k : Nat) (hk : 2 < k) (j : Nat) : Nat :=
  (exceptionalStep k hk (j + 1)).1 j

theorem exceptionalSeq_isPrefix (k : Nat) (hk : 2 < k) (m : Nat) :
    IsExceptionalPrefix k m (exceptionalSeq k hk) := by
  intro j hj
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hmem := (exceptionalStep k hk (m' + 1)).2 j hj
  have hag : ∀ r, r ≤ j → (exceptionalStep k hk (m' + 1)).1 r = exceptionalSeq k hk r := by
    intro r hrj
    exact exceptionalStep_agree k hk m' r (by omega)
  refine ⟨?_, fun i hij => ?_, fun y hy_lt hy_mem => ?_⟩
  · rw [← hag j (Nat.le_refl j)]
    exact hmem.1
  · rw [← hag i (Nat.le_of_lt hij), ← hag j (Nat.le_refl j)]
    exact hmem.2.1 i hij
  · rw [← hag j (Nat.le_refl j)] at hy_lt
    obtain ⟨i, hij, hgen⟩ := hmem.2.2 y hy_lt hy_mem
    exact ⟨i, hij, by rw [← hag i (Nat.le_of_lt hij)]; exact hgen⟩

theorem exceptionalSeq_strictMono (k : Nat) (hk : 2 < k) {i j : Nat} (hij : i < j) :
    exceptionalSeq k hk i < exceptionalSeq k hk j :=
  isExceptionalPrefix_strictMono (exceptionalSeq_isPrefix k hk (j + 1)) hij (by omega)

/-- **Andaloro (2000) Lemma 6:** Every exceptional number `x_j` of level `k > 2` satisfies
`x_j > 3`, `x_j ≢ 3 (mod 16)`, and `x_j ≢ 5 (mod 8)`. -/
theorem andaloro_lemma6 (k : Nat) (hk : 2 < k) (j : Nat) :
    3 < exceptionalSeq k hk j ∧ exceptionalSeq k hk j % 16 ≠ 3 ∧ exceptionalSeq k hk j % 8 ≠ 5 :=
  andaloro_lemma6_prefix hk (exceptionalSeq_isPrefix k hk (j + 1)) j (by omega)

/-- **Andaloro (2000) Lemma 7:** Every exceptional number `x_j` of level `k > 2` avoids `S₃ ∪ S₄`. -/
theorem andaloro_lemma7 (k : Nat) (hk : 2 < k) (j : Nat) :
    ¬ InS3 (exceptionalSeq k hk j) ∧ ¬ InS4 (exceptionalSeq k hk j) :=
  andaloro_lemma7_prefix hk (exceptionalSeq_isPrefix k hk (j + 1)) j (by omega)

/-- **Andaloro (2000) Theorem 3:** Every exceptional number `x_j` of level `k > 2` satisfies
`σ(x_j) = σ(2 x_j + 1)`. -/
theorem andaloro_theorem3 (k : Nat) (hk : 2 < k) (j : Nat) :
    andaloroSigma (exceptionalSeq k hk j) = andaloroSigma (2 * exceptionalSeq k hk j + 1) :=
  andaloro_theorem3_prefix hk (exceptionalSeq_isPrefix k hk (j + 1)) j (by omega)

/-- **Andaloro (2000) Theorem 4:** For all `k > 2` and `j ≥ 0`, `L_k \ ⋃_{i < j} G_{x_i} ≠ ∅`. -/
theorem andaloro_theorem4 (k : Nat) (hk : 2 < k) (j : Nat) :
    ∃ w, InLevelSet k w ∧ ∀ i, i < j → ¬ InGenSet (exceptionalSeq k hk i) w :=
  ⟨exceptionalSeq k hk j, (exceptionalSeq_isPrefix k hk (j + 1) j (by omega)).1,
    fun i hij => (exceptionalSeq_isPrefix k hk (j + 1) j (by omega)).2.1 i hij⟩

/-! ## 5. Non-Vacuity Above `2^27` & Mandatory Five-Foil Discrimination -/

/-- Non-vacuity (`> 2^27`): exercises `InS1`, `andaloro_lemma3`, `iterSyracuse_two_64x_add_49_mod8`
at `x = 2^28 + 1 = 268435457`, plus `exceptionalSeq` at level `k = 3`. -/
theorem andaloro_above_sieve_witness :
    2 ^ 27 < 2 ^ 28 + 1 ∧
      InS1 (2 ^ 28 + 1) ∧
      andaloroSigma (2 ^ 28 + 1) = andaloroSigma (2 * (2 ^ 28 + 1) + 1) ∧
      iterSyracuse 2 (64 * (2 ^ 28 + 1) + 49) = iterSyracuse 2 (2 ^ 28 + 1) ∧
      3 < exceptionalSeq 3 (by decide) 2 := by
  have hxS1 : InS1 (2 ^ 28 + 1) := ⟨1, 2 ^ 25, by decide, by decide⟩
  exact ⟨by decide, hxS1, andaloro_lemma3 (by decide) (by decide) (Or.inl hxS1),
    iterSyracuse_two_64x_add_49_mod8 (2 ^ 28 + 1) (by decide),
    (andaloro_lemma6 3 (by decide) 2).1⟩

/-- Mandatory Five-Foil Discrimination:
1. `3n - 1` (`B-01`): `4x + 1` coalescence fails at `x = 3` (`T_-(13) = 19 ≠ 1 = T_-(3)`).
2. `5n + 1` (`B-02`): `4x + 1` coalescence fails at `x = 3` (`T₅(13) = 33 ≠ 1 = T₅(3)`).
3. `3n + 13` (fifth audit): `4x + 1` coalescence fails at `x = 3` (`T_{3,13}(13) = 13 ≠ 11 = T_{3,13}(3)`).
4. `ℕ` vs `ℤ[1/6]` (`B-03`): `4u + 1 = u` has a `2`-adic/rational fixed point `-1/3 ∉ ℕ`.
5. Published erratum in Lemma 4 at `x = 5 ∈ S₃ \ {3}` (requires excluding `{3, 5}`). -/
theorem andaloro_five_foil_breaks :
    genSyrStepD 3 1 true (4 * 3 + 1) ≠ genSyrStepD 3 1 true 3 ∧
      genSyrStepD 5 1 false (4 * 3 + 1) ≠ genSyrStepD 5 1 false 3 ∧
      genSyrStepD 3 13 false (4 * 3 + 1) ≠ genSyrStepD 3 13 false 3 ∧
      ((-1 : Int) = 4 * (-1) + 3 * 1 ∧ ¬ ∃ u : Nat, 4 * u + 1 = u) ∧
      (InS3 5 ∧ 5 ≠ 3 ∧ ¬ ∃ y, y < 5 ∧ y % 2 = 1 ∧ andaloroSigma y = andaloroSigma 5) := by
  have h1a : genSyrStepD 3 1 true 13 = 19 :=
    (genSyrD_of_factor 3 1 true 13 1 19 (by decide) (by decide)).1
  have h1b : genSyrStepD 3 1 true 3 = 1 :=
    (genSyrD_of_factor 3 1 true 3 3 1 (by decide) (by decide)).1
  have h2a : genSyrStepD 5 1 false 13 = 33 :=
    (genSyrD_of_factor 5 1 false 13 1 33 (by decide) (by decide)).1
  have h2b : genSyrStepD 5 1 false 3 = 1 :=
    (genSyrD_of_factor 5 1 false 3 4 1 (by decide) (by decide)).1
  have h3a : genSyrStepD 3 13 false 13 = 13 :=
    (genSyrD_of_factor 3 13 false 13 2 13 (by decide) (by decide)).1
  have h3b : genSyrStepD 3 13 false 3 = 11 :=
    (genSyrD_of_factor 3 13 false 3 1 11 (by decide) (by decide)).1
  refine ⟨by rw [show 4 * 3 + 1 = 13 by rfl, h1a, h1b]; decide,
    by rw [show 4 * 3 + 1 = 13 by rfl, h2a, h2b]; decide,
    by rw [show 4 * 3 + 1 = 13 by rfl, h3a, h3b]; decide,
    ⟨by decide, fun ⟨u, hu⟩ => by omega⟩,
    andaloro_lemma4_erratum_at_five⟩

end CollatzLean

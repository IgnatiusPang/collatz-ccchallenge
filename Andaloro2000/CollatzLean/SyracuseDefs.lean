/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/

namespace CollatzLean

/-!
# Mathlib-Free Collatz & Syracuse Primitives for Andaloro (2000)

Minimal pure `Init`/`Std` definitions (`collatzStep`, `iterCollatz`, `CollatzReachesOne`,
`CollatzConjecture`, `oddPart`, `val2`, `syracuseStep`, `iterSyracuse`, `genNumD`, `genSyrStepD`)
and elementary structural lemmas used by `CollatzLean.Andaloro2000`.
-/

/-- One step of the Collatz map. -/
def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Iterate the Collatz map `k` times starting from `n`. -/
def iterCollatz : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterCollatz k (collatzStep n)

/-- Orbit starting at `n` reaches `1` in finitely many steps. -/
def CollatzReachesOne (n : Nat) : Prop :=
  ∃ k, iterCollatz k n = 1

/-- Global Collatz Conjecture. -/
def CollatzConjecture : Prop :=
  ∀ n : Nat, 1 ≤ n → CollatzReachesOne n

theorem collatzStep_pos (n : Nat) (hn : 1 ≤ n) : 1 ≤ collatzStep n := by
  unfold collatzStep
  split <;> omega

theorem iterCollatz_pos (k n : Nat) (hn : 1 ≤ n) : 1 ≤ iterCollatz k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    simp only [iterCollatz]
    exact ih (collatzStep n) (collatzStep_pos n hn)

theorem iterCollatz_add (a b n : Nat) :
    iterCollatz (a + b) n = iterCollatz b (iterCollatz a n) := by
  induction a generalizing n with
  | zero => simp [iterCollatz]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterCollatz]
    exact ih (collatzStep n)

/-- Strip all factors of `2` from `n`, leaving its odd part. -/
def oddPart (n : Nat) : Nat :=
  if _h : 0 < n ∧ n % 2 = 0 then oddPart (n / 2) else n
termination_by n
decreasing_by omega

/-- Exact 2-adic valuation `v₂(m)` (largest `v` with `2^v ∣ m` for `m ≥ 1`). -/
def val2 (m : Nat) : Nat :=
  if _h : 0 < m ∧ m % 2 = 0 then val2 (m / 2) + 1 else 0
termination_by m
decreasing_by omega

/-- Odd-to-odd Syracuse map: `T(n) = oddPart(3 * n + 1)`. -/
def syracuseStep (n : Nat) : Nat :=
  oddPart (3 * n + 1)

/-- Iterate `syracuseStep` `k` times from `x`. -/
def iterSyracuse : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iterSyracuse k (syracuseStep x)

theorem iterSyracuse_add (a b x : Nat) :
    iterSyracuse (a + b) x = iterSyracuse b (iterSyracuse a x) := by
  induction a generalizing x with
  | zero => simp [iterSyracuse]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterSyracuse]
    exact ih (syracuseStep x)

theorem oddPart_pos (n : Nat) (hn : 1 ≤ n) : 1 ≤ oddPart n := by
  refine Nat.strongRecOn (motive := fun x => 1 ≤ x → 1 ≤ oddPart x) n ?_ hn
  intro x ih hx
  rw [oddPart]
  split
  · exact ih (x / 2) (by omega) (by omega)
  · exact hx

theorem oddPart_odd (n : Nat) (hn : 1 ≤ n) : (oddPart n) % 2 = 1 := by
  refine Nat.strongRecOn (motive := fun x => 1 ≤ x → (oddPart x) % 2 = 1) n ?_ hn
  intro x ih hx
  rw [oddPart]
  split
  · exact ih (x / 2) (by omega) (by omega)
  · rename_i h
    omega

theorem two_pow_val2_mul_oddPart (m : Nat) (hm : 1 ≤ m) :
    2 ^ val2 m * oddPart m = m := by
  refine Nat.strongRecOn (motive := fun z => 1 ≤ z → 2 ^ val2 z * oddPart z = z) m ?_ hm
  intro z ih hz
  rw [val2, oddPart]
  split
  · have hsub := ih (z / 2) (by omega) (by omega)
    calc
      2 ^ (val2 (z / 2) + 1) * oddPart (z / 2)
          = (2 ^ val2 (z / 2) * 2) * oddPart (z / 2) := by rw [Nat.pow_succ]
      _ = (2 ^ val2 (z / 2) * oddPart (z / 2)) * 2 := Nat.mul_right_comm _ _ _
      _ = (z / 2) * 2 := by rw [hsub]
      _ = z := by omega
  · simp [Nat.pow_zero, Nat.one_mul]

theorem oddPart_embeds_collatz (m : Nat) (hm : 1 ≤ m) :
    ∃ a, iterCollatz a m = oddPart m := by
  refine Nat.strongRecOn (motive := fun x => 1 ≤ x → ∃ a, iterCollatz a x = oddPart x) m ?_ hm
  intro x ih hx
  rw [oddPart]
  split
  · rename_i h
    obtain ⟨a, ha⟩ := ih (x / 2) (by omega) (by omega)
    refine ⟨a + 1, ?_⟩
    have hstep : collatzStep x = x / 2 := by
      unfold collatzStep
      simp [h.2]
    simp only [iterCollatz, hstep]
    exact ha
  · exact ⟨0, rfl⟩

theorem syracuseStep_odd (n : Nat) : (syracuseStep n) % 2 = 1 :=
  oddPart_odd (3 * n + 1) (by omega)

theorem iterSyracuse_odd (k x : Nat) (hx : x % 2 = 1) :
    (iterSyracuse k x) % 2 = 1 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    simp only [iterSyracuse]
    exact ih (syracuseStep x) (syracuseStep_odd x)

theorem syracuseStep_embeds (n : Nat) (hodd : n % 2 = 1) :
    ∃ k, 2 ≤ k ∧ iterCollatz k n = syracuseStep n := by
  have h1 : collatzStep n = 3 * n + 1 := by
    unfold collatzStep; split <;> omega
  have h2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by
    unfold collatzStep; split <;> omega
  have heven : (3 * n + 1) % 2 = 0 := by omega
  have hfold : syracuseStep n = oddPart ((3 * n + 1) / 2) := by
    unfold syracuseStep
    rw [oddPart]
    have hcond : 0 < 3 * n + 1 ∧ (3 * n + 1) % 2 = 0 := ⟨by omega, heven⟩
    simp [hcond]
  have hm_pos : 1 ≤ (3 * n + 1) / 2 := by omega
  obtain ⟨a, ha⟩ := oddPart_embeds_collatz ((3 * n + 1) / 2) hm_pos
  refine ⟨2 + a, by omega, ?_⟩
  rw [iterCollatz_add 2 a n]
  have htwo : iterCollatz 2 n = (3 * n + 1) / 2 := by
    simp only [iterCollatz, h1, h2]
  rw [htwo, hfold]
  exact ha

/-! ## Parameterized `q * n ± d` helpers (for the five-foil audit) -/

def genNumD (q dAbs : Nat) (minus : Bool) (n : Nat) : Nat :=
  if minus then q * n - dAbs else q * n + dAbs

def genSyrStepD (q dAbs : Nat) (minus : Bool) (n : Nat) : Nat :=
  oddPart (genNumD q dAbs minus n)

def genSyrValD (q dAbs : Nat) (minus : Bool) (n : Nat) : Nat :=
  val2 (genNumD q dAbs minus n)

theorem oddPart_two_pow_mul_odd (v t : Nat) (ht : t % 2 = 1) :
    oddPart (2 ^ v * t) = t := by
  induction v with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, oddPart]
    have ht0 : ¬ (0 < t ∧ t % 2 = 0) := by omega
    simp [ht0]
  | succ v ih =>
    have hpos : 0 < 2 ^ (v + 1) * t :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have hmul : 2 ^ (v + 1) * t = (2 ^ v * t) * 2 := by
      rw [Nat.pow_succ, Nat.mul_right_comm]
    have heven : (2 ^ (v + 1) * t) % 2 = 0 := by rw [hmul]; omega
    have hdiv : (2 ^ (v + 1) * t) / 2 = 2 ^ v * t := by
      rw [hmul, Nat.mul_div_cancel _ (by decide)]
    rw [oddPart, dite_eq_left ⟨hpos, heven⟩, hdiv]
    exact ih

private theorem val2_two_pow_mul_odd_local (v t : Nat) (ht : t % 2 = 1) :
    val2 (2 ^ v * t) = v := by
  have hpos : 1 ≤ 2 ^ v * t :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have h := two_pow_val2_mul_oddPart (2 ^ v * t) hpos
  rw [oddPart_two_pow_mul_odd v t ht] at h
  have h2 : 2 ^ val2 (2 ^ v * t) = 2 ^ v := Nat.eq_of_mul_eq_mul_right (by omega) h
  exact (Nat.pow_right_inj (by decide)).mp h2

theorem genSyrD_of_factor (q dAbs : Nat) (minus : Bool) (n v t : Nat)
    (hnum : genNumD q dAbs minus n = 2 ^ v * t) (ht : t % 2 = 1) :
    genSyrStepD q dAbs minus n = t ∧ genSyrValD q dAbs minus n = v := by
  unfold genSyrStepD genSyrValD
  rw [hnum]
  exact ⟨oddPart_two_pow_mul_odd v t ht, val2_two_pow_mul_odd_local v t ht⟩

end CollatzLean

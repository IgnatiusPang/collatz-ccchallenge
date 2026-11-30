import CollatzLean.Basic

namespace CollatzLean

theorem collatzStep_two_pow (m : Nat) : collatzStep (2 ^ (m + 1)) = 2 ^ m := by
  rw [collatzStep, Nat.pow_succ]
  split <;> omega

theorem iterCollatz_two_pow (m : Nat) : iterCollatz m (2 ^ m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iterCollatz, collatzStep_two_pow]
    exact ih

/-- Infinite family: every power of two reaches `1`. -/
theorem collatz_two_pow (m : Nat) : CollatzReachesOne (2 ^ m) :=
  ⟨m, iterCollatz_two_pow m⟩

theorem odd_step_even (n : Nat) (hodd : n % 2 = 1) : (collatzStep n) % 2 = 0 := by
  unfold collatzStep
  split <;> omega

/-- Shortcut step for odd inputs: two Collatz steps map `n` to `(3n + 1) / 2`. -/
theorem odd_two_steps (n : Nat) (hodd : n % 2 = 1) :
    iterCollatz 2 n = (3 * n + 1) / 2 := by
  have h1 : collatzStep n = 3 * n + 1 := by
    unfold collatzStep; split <;> omega
  have h2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by
    unfold collatzStep; split <;> omega
  simp only [iterCollatz, h1, h2]

/-- All even `n ≥ 2` drop strictly in 1 step. -/
theorem even_drops_in_one (n : Nat) (h2 : 2 ≤ n) (heven : n % 2 = 0) :
    iterCollatz 1 n < n := by
  simp only [iterCollatz, collatzStep]
  split <;> omega

/-- All `n ≥ 5` with `n ≡ 1 (mod 4)` drop strictly in 3 steps, leaving `n ≡ 3 (mod 4)` as the sole growing residue class. -/
theorem mod4_eq_one_drops_in_three (n : Nat) (h5 : 5 ≤ n) (hmod : n % 4 = 1) :
    iterCollatz 3 n < n := by
  have h1 : collatzStep n = 3 * n + 1 := by
    unfold collatzStep
    split <;> omega
  have h2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by
    unfold collatzStep
    split <;> omega
  have h3 : collatzStep ((3 * n + 1) / 2) = ((3 * n + 1) / 2) / 2 := by
    unfold collatzStep
    split <;> omega
  simp only [iterCollatz, h1, h2, h3]
  omega

end CollatzLean

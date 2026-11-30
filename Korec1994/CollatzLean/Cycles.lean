import CollatzLean.Basic

namespace CollatzLean

private theorem step_cases (n : Nat) :
    (n % 2 = 0 ∧ collatzStep n = n / 2) ∨
    (n % 2 = 1 ∧ collatzStep n = 3 * n + 1) := by
  unfold collatzStep
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact Or.inl ⟨h, by split <;> omega⟩
  · exact Or.inr ⟨h, by split <;> omega⟩

/-- The trivial cycle `1 → 4 → 2 → 1` has period 3. -/
theorem trivial_cycle_one : iterCollatz 3 1 = 1 := by
  decide

theorem in_trivial_cycle_step (n : Nat) (h : n = 1 ∨ n = 2 ∨ n = 4) :
    collatzStep n = 1 ∨ collatzStep n = 2 ∨ collatzStep n = 4 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem in_trivial_cycle_iter (k n : Nat) (h : n = 1 ∨ n = 2 ∨ n = 4) :
    iterCollatz k n = 1 ∨ iterCollatz k n = 2 ∨ iterCollatz k n = 4 := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    simp only [iterCollatz]
    exact ih (collatzStep n) (in_trivial_cycle_step n h)

/-- No positive integer is a fixed point (1-cycle) of the Collatz map. -/
theorem no_positive_one_cycle (n : Nat) (hn : 1 ≤ n) : collatzStep n ≠ n := by
  unfold collatzStep
  split <;> omega

/-- No positive integer forms a 2-cycle of the Collatz map. -/
theorem no_positive_two_cycle (n : Nat) (hn : 1 ≤ n) : iterCollatz 2 n ≠ n := by
  intro hcyc
  simp only [iterCollatz] at hcyc
  rcases step_cases n with ⟨h1, hs1⟩ | ⟨h1, hs1⟩ <;> rw [hs1] at hcyc
  · rcases step_cases (n / 2) with ⟨h2, hs2⟩ | ⟨h2, hs2⟩ <;> rw [hs2] at hcyc <;> omega
  · rcases step_cases (3 * n + 1) with ⟨h2, hs2⟩ | ⟨h2, hs2⟩ <;> rw [hs2] at hcyc <;> omega

/-- `{1, 2, 4}` is the unique positive 3-cycle of the Collatz map. -/
theorem unique_positive_three_cycle (n : Nat) (hn : 1 ≤ n)
    (hcyc : iterCollatz 3 n = n) : n = 1 ∨ n = 2 ∨ n = 4 := by
  simp only [iterCollatz] at hcyc
  rcases step_cases n with ⟨h1, hs1⟩ | ⟨h1, hs1⟩ <;> rw [hs1] at hcyc
  · rcases step_cases (n / 2) with ⟨h2, hs2⟩ | ⟨h2, hs2⟩ <;> rw [hs2] at hcyc
    · rcases step_cases ((n / 2) / 2) with ⟨h3, hs3⟩ | ⟨h3, hs3⟩ <;> rw [hs3] at hcyc <;> omega
    · rcases step_cases (3 * (n / 2) + 1) with ⟨h3, hs3⟩ | ⟨h3, hs3⟩ <;> rw [hs3] at hcyc <;> omega
  · rcases step_cases (3 * n + 1) with ⟨h2, hs2⟩ | ⟨h2, hs2⟩ <;> rw [hs2] at hcyc
    · rcases step_cases ((3 * n + 1) / 2) with ⟨h3, hs3⟩ | ⟨h3, hs3⟩ <;> rw [hs3] at hcyc <;> omega
    · omega

theorem iterCollatz_period_mul (p m n : Nat) (hcyc : iterCollatz p n = n) :
    iterCollatz (p * m) n = n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, iterCollatz_add, ih, hcyc]

/-- Any periodic orbit that reaches `1` must lie inside the trivial `{1, 2, 4}` cycle. -/
theorem periodic_reaches_one_in_trivial_cycle (n p : Nat) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hreach : CollatzReachesOne n) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨k, hk⟩ := hreach
  have hle : k ≤ p * (k + 1) := by
    have : 1 * (k + 1) ≤ p * (k + 1) := Nat.mul_le_mul_right (k + 1) hp
    omega
  have hsplit : p * (k + 1) = k + (p * (k + 1) - k) := by omega
  have hper : iterCollatz (p * (k + 1)) n = n := iterCollatz_period_mul p (k + 1) n hcyc
  rw [hsplit, iterCollatz_add, hk] at hper
  rw [← hper]
  exact in_trivial_cycle_iter (p * (k + 1) - k) 1 (Or.inl rfl)

end CollatzLean

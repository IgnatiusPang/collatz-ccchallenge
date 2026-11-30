import CollatzLean.Basic

namespace CollatzLean

/-- Compressed Collatz shortcut map: halves even inputs and applies `(3n + 1) / 2` to odd inputs. -/
def shortcutStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterate the compressed shortcut map `m` times. -/
def iterShortcut : Nat → Nat → Nat
  | 0, n => n
  | m + 1, n => iterShortcut m (shortcutStep n)

/-- Predicate stating that the next `a` shortcut steps starting from `n` are all odd. -/
def AllOddSteps : Nat → Nat → Prop
  | 0, _ => True
  | a + 1, n => n % 2 = 1 ∧ AllOddSteps a (shortcutStep n)

/-- Predicate stating that the next `b` shortcut steps starting from `m` are all even. -/
def AllEvenSteps : Nat → Nat → Prop
  | 0, _ => True
  | b + 1, m => m % 2 = 0 ∧ AllEvenSteps b (shortcutStep m)

theorem iterShortcut_add (a b n : Nat) :
    iterShortcut (a + b) n = iterShortcut b (iterShortcut a n) := by
  induction a generalizing n with
  | zero =>
    simp [iterShortcut]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterShortcut]
    exact ih (shortcutStep n)

/-- Every `m`-step shortcut trajectory embeds into an exact `k`-step standard Collatz trajectory. -/
theorem iterShortcut_embeds (m n : Nat) : ∃ k, iterCollatz k n = iterShortcut m n := by
  induction m generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih (shortcutStep n)
    have hstep : ∃ j, iterCollatz j n = shortcutStep n := by
      rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
      · refine ⟨1, ?_⟩
        simp [iterCollatz, collatzStep, shortcutStep, hpar]
      · refine ⟨2, ?_⟩
        have hne : n % 2 ≠ 0 := by omega
        have h1 : collatzStep n = 3 * n + 1 := by
          unfold collatzStep; split <;> omega
        have h2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by
          unfold collatzStep; split <;> omega
        simp only [iterCollatz, h1, h2]
        unfold shortcutStep
        simp [hne]
    obtain ⟨j, hj⟩ := hstep
    refine ⟨j + k, ?_⟩
    rw [iterCollatz_add, hj, hk]
    rfl

theorem odd_shortcut_step_identity (n : Nat) (hodd : n % 2 = 1) :
    2 * (shortcutStep n + 1) = 3 * (n + 1) := by
  unfold shortcutStep
  split <;> omega

/-- Steiner's rising-chain identity: `a` consecutive odd shortcut steps satisfy
    `2 ^ a * (iterShortcut a n + 1) = 3 ^ a * (n + 1)`. -/
theorem steiner_rising_chain (a n : Nat) (h : AllOddSteps a n) :
    2 ^ a * (iterShortcut a n + 1) = 3 ^ a * (n + 1) := by
  induction a generalizing n with
  | zero =>
    simp [iterShortcut]
  | succ a ih =>
    obtain ⟨hodd, hrest⟩ := h
    have ih' := ih (shortcutStep n) hrest
    have hstep := odd_shortcut_step_identity n hodd
    simp only [iterShortcut]
    calc
      2 ^ (a + 1) * (iterShortcut a (shortcutStep n) + 1)
          = (2 ^ a * 2) * (iterShortcut a (shortcutStep n) + 1) := by rw [Nat.pow_succ]
      _ = 2 * (2 ^ a * (iterShortcut a (shortcutStep n) + 1)) := by
            rw [Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
      _ = 2 * (3 ^ a * (shortcutStep n + 1)) := by rw [ih']
      _ = 3 ^ a * (2 * (shortcutStep n + 1)) := by rw [Nat.mul_left_comm]
      _ = 3 ^ a * (3 * (n + 1)) := by rw [hstep]
      _ = 3 ^ (a + 1) * (n + 1) := by rw [← Nat.mul_assoc, ← Nat.pow_succ]

/-- Falling-chain identity: `b` consecutive even steps satisfy `2 ^ b * iterShortcut b m = m`. -/
theorem steiner_falling_chain (b m : Nat) (h : AllEvenSteps b m) :
    2 ^ b * iterShortcut b m = m := by
  induction b generalizing m with
  | zero =>
    simp [iterShortcut]
  | succ b ih =>
    obtain ⟨heven, hrest⟩ := h
    have ih' := ih (shortcutStep m) hrest
    have hstep : 2 * shortcutStep m = m := by
      unfold shortcutStep
      split <;> omega
    simp only [iterShortcut]
    calc
      2 ^ (b + 1) * iterShortcut b (shortcutStep m)
          = 2 * (2 ^ b * iterShortcut b (shortcutStep m)) := by
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc]
      _ = 2 * shortcutStep m := by rw [ih']
      _ = m := hstep

/-- Steiner's 1-circuit cycle equation: `a` odd shortcut steps followed by `b` even steps
    returning to `n` satisfies `2 ^ (a + b) * n + 2 ^ a = 3 ^ a * n + 3 ^ a`. -/
theorem steiner_one_circuit_eq (a b n : Nat)
    (hodd : AllOddSteps a n)
    (heven : AllEvenSteps b (iterShortcut a n))
    (hcyc : iterShortcut (a + b) n = n) :
    2 ^ (a + b) * n + 2 ^ a = 3 ^ a * n + 3 ^ a := by
  have hrise := steiner_rising_chain a n hodd
  have hfall := steiner_falling_chain b (iterShortcut a n) heven
  rw [← iterShortcut_add, hcyc] at hfall
  rw [← hfall] at hrise
  calc
    2 ^ (a + b) * n + 2 ^ a
        = (2 ^ a * 2 ^ b) * n + 2 ^ a * 1 := by rw [Nat.pow_add, Nat.mul_one]
    _ = 2 ^ a * (2 ^ b * n + 1) := by rw [Nat.mul_add, Nat.mul_assoc]
    _ = 3 ^ a * (n + 1) := hrise
    _ = 3 ^ a * n + 3 ^ a := by rw [Nat.mul_add, Nat.mul_one]

private theorem two_pow_pos (m : Nat) : 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem two_pow_succ_lt_three_pow (a : Nat) (ha : 2 ≤ a) : 2 ^ (a + 1) < 3 ^ a := by
  induction a with
  | zero => omega
  | succ a ih =>
    match a with
    | 0 => omega
    | 1 => decide
    | a' + 2 =>
      have hsub := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      omega

private theorem two_pow_lt_three_pow (a : Nat) (ha : 1 ≤ a) : 2 ^ a < 3 ^ a := by
  induction a with
  | zero => omega
  | succ a ih =>
    match a with
    | 0 => decide
    | a' + 1 =>
      have hsub := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      omega

/-- Infinite family exclusion (`b = 1`, all `a ≥ 1`): the only 1-circuit solution with `b = 1`
    is the trivial `{1, 2}` shortcut cycle (`a = 1, n = 1`). -/
theorem steiner_no_nontrivial_b_eq_1 (a n : Nat) (ha : 1 ≤ a) (hn : 1 ≤ n)
    (heq : 2 ^ (a + 1) * n + 2 ^ a = 3 ^ a * n + 3 ^ a) :
    a = 1 ∧ n = 1 := by
  match a with
  | 0 => omega
  | 1 =>
    simp at heq
    exact ⟨rfl, by omega⟩
  | a' + 2 =>
    have h1 : 2 ^ (a' + 2 + 1) < 3 ^ (a' + 2) := two_pow_succ_lt_three_pow (a' + 2) (by omega)
    have h2 : 2 ^ (a' + 2) < 3 ^ (a' + 2) := two_pow_lt_three_pow (a' + 2) (by omega)
    have hmul : 2 ^ (a' + 2 + 1) * n < 3 ^ (a' + 2) * n := Nat.mul_lt_mul_of_pos_right h1 hn
    omega

/-- Infinite family exclusion (`a = 1`, all `b ≥ 1`): the only 1-circuit solution with `a = 1`
    is the trivial `{1, 2}` shortcut cycle (`b = 1, n = 1`). -/
theorem steiner_no_nontrivial_a_eq_1 (b n : Nat) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (heq : 2 ^ (1 + b) * n + 2 = 3 * n + 3) :
    b = 1 ∧ n = 1 := by
  match b with
  | 0 => omega
  | 1 =>
    simp at heq
    exact ⟨rfl, by omega⟩
  | b' + 2 =>
    have hpow1 : 1 ≤ 2 ^ b' := two_pow_pos b'
    have hpow8 : 8 ≤ 2 ^ (1 + (b' + 2)) := by
      have hsplit : 1 + (b' + 2) = b' + 3 := by omega
      rw [hsplit, Nat.pow_add]
      have h23 : 2 ^ 3 = 8 := by decide
      rw [h23]
      omega
    have hmul : 8 * n ≤ 2 ^ (1 + (b' + 2)) * n := Nat.mul_le_mul_right n hpow8
    omega

end CollatzLean

import CollatzLean.Basic

namespace CollatzLean

theorem iterCollatz_succ_right (k n : Nat) :
    iterCollatz (k + 1) n = collatzStep (iterCollatz k n) := by
  rw [iterCollatz_add k 1 n]
  rfl

/-- Number of even (`n / 2`) steps taken in the first `k` iterations from `n`. -/
def evenSteps : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if (iterCollatz k n) % 2 = 0 then evenSteps k n + 1 else evenSteps k n

/-- Number of odd (`3n + 1`) steps taken in the first `k` iterations from `n`. -/
def oddSteps : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if (iterCollatz k n) % 2 = 0 then oddSteps k n else oddSteps k n + 1

/-- Accumulated additive drift `C_k(n)` in the Bohm–Sontacchi Diophantine equation. -/
def collatzDrift : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    if (iterCollatz k n) % 2 = 0 then collatzDrift k n
    else 3 * collatzDrift k n + 2 ^ (evenSteps k n)

theorem evenSteps_add_oddSteps (k n : Nat) : evenSteps k n + oddSteps k n = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [evenSteps, oddSteps]
    split <;> omega

theorem drift_eq_zero_of_oddSteps_eq_zero (k n : Nat) (h : oddSteps k n = 0) :
    collatzDrift k n = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [oddSteps] at h
    simp only [collatzDrift]
    split
    · apply ih
      split at h <;> omega
    · split at h <;> omega

theorem one_le_pow_pos (b m : Nat) (hb : 1 ≤ b) : 1 ≤ b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    have hmul : 1 * 1 ≤ b ^ m * b := Nat.mul_le_mul ih hb
    omega

theorem drift_pos_of_oddSteps_pos (k n : Nat) (h : 1 ≤ oddSteps k n) :
    1 ≤ collatzDrift k n := by
  induction k with
  | zero =>
    simp [oddSteps] at h
  | succ k ih =>
    simp only [oddSteps] at h
    simp only [collatzDrift]
    split
    · apply ih
      split at h <;> omega
    · have hpow : 1 ≤ 2 ^ evenSteps k n := one_le_pow_pos 2 (evenSteps k n) (by omega)
      omega

/-- Bohm–Sontacchi Diophantine identity for arbitrary Collatz trajectories:
    `2 ^ (evenSteps k n) * iterCollatz k n = 3 ^ (oddSteps k n) * n + collatzDrift k n`. -/
theorem bohm_sontacchi_identity (k n : Nat) :
    2 ^ (evenSteps k n) * iterCollatz k n = 3 ^ (oddSteps k n) * n + collatzDrift k n := by
  induction k with
  | zero =>
    simp [evenSteps, oddSteps, collatzDrift, iterCollatz]
  | succ k ih =>
    rw [iterCollatz_succ_right]
    simp only [evenSteps, oddSteps, collatzDrift]
    unfold collatzStep
    rcases Nat.mod_two_eq_zero_or_one (iterCollatz k n) with hpar | hpar
    · simp only [hpar, ↓reduceIte]
      have hx : 2 * (iterCollatz k n / 2) = iterCollatz k n := by omega
      calc
        2 ^ (evenSteps k n + 1) * (iterCollatz k n / 2)
            = (2 ^ evenSteps k n * 2) * (iterCollatz k n / 2) := by rw [Nat.pow_succ]
        _ = 2 ^ evenSteps k n * (2 * (iterCollatz k n / 2)) := by rw [Nat.mul_assoc]
        _ = 2 ^ evenSteps k n * iterCollatz k n := by rw [hx]
        _ = 3 ^ oddSteps k n * n + collatzDrift k n := ih
    · have hne : iterCollatz k n % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      calc
        2 ^ evenSteps k n * (3 * iterCollatz k n + 1)
            = 2 ^ evenSteps k n * (3 * iterCollatz k n) + 2 ^ evenSteps k n * 1 := by
                rw [Nat.mul_add]
        _ = 3 * (2 ^ evenSteps k n * iterCollatz k n) + 2 ^ evenSteps k n := by
                rw [Nat.mul_left_comm, Nat.mul_one]
        _ = 3 * (3 ^ oddSteps k n * n + collatzDrift k n) + 2 ^ evenSteps k n := by
                rw [ih]
        _ = (3 * (3 ^ oddSteps k n * n) + 3 * collatzDrift k n) + 2 ^ evenSteps k n := by
                rw [Nat.mul_add]
        _ = (3 ^ oddSteps k n * 3) * n + (3 * collatzDrift k n + 2 ^ evenSteps k n) := by
                rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ oddSteps k n), Nat.add_assoc]
        _ = 3 ^ (oddSteps k n + 1) * n + (3 * collatzDrift k n + 2 ^ evenSteps k n) := by
                rw [Nat.pow_succ]

/-- Every positive cycle of arbitrary period `p ≥ 1` must take at least one odd step. -/
theorem cycle_has_odd_step (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) : 1 ≤ oddSteps p n := by
  rcases Nat.eq_zero_or_pos (oddSteps p n) with hodd0 | hoddpos
  · have hdrift : collatzDrift p n = 0 := drift_eq_zero_of_oddSteps_eq_zero p n hodd0
    have heven : evenSteps p n = p := by
      have hsum := evenSteps_add_oddSteps p n
      omega
    have hid := bohm_sontacchi_identity p n
    rw [hcyc, hodd0, heven, hdrift] at hid
    simp at hid
    have hp_ge : 2 ≤ 2 ^ p := by
      cases p with
      | zero => omega
      | succ p' =>
        rw [Nat.pow_succ]
        have h1 : 1 ≤ 2 ^ p' := one_le_pow_pos 2 p' (by omega)
        omega
    have hmul : 2 * n ≤ 2 ^ p * n := Nat.mul_le_mul_right n hp_ge
    omega
  · exact hoddpos

/-- Universal Cycle Ratio Bound: any positive cycle of period `p ≥ 1` satisfies `3 ^ o_p < 2 ^ e_p`. -/
theorem cycle_ratio_bound (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) : 3 ^ (oddSteps p n) < 2 ^ (evenSteps p n) := by
  have hodd := cycle_has_odd_step n p hn hp hcyc
  have hdrift := drift_pos_of_oddSteps_pos p n hodd
  have hid := bohm_sontacchi_identity p n
  rw [hcyc] at hid
  have hlt_mul : 3 ^ oddSteps p n * n < 2 ^ evenSteps p n * n := by omega
  rcases Nat.lt_or_ge (3 ^ oddSteps p n) (2 ^ evenSteps p n) with hlt | hge
  · exact hlt
  · have hmul : 2 ^ evenSteps p n * n ≤ 3 ^ oddSteps p n * n := Nat.mul_le_mul_right n hge
    omega

/-- Exact Cycle Diophantine Equation for any positive cycle of period `p ≥ 1`. -/
theorem cycle_diophantine_equation (n p : Nat) (_hn : 1 ≤ n) (_hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) :
    (2 ^ (evenSteps p n) - 3 ^ (oddSteps p n)) * n = collatzDrift p n := by
  have hid := bohm_sontacchi_identity p n
  rw [hcyc] at hid
  rw [Nat.sub_mul]
  omega

/-- Algebraic proof that every positive cycle has period at least `3` (excluding 1- and 2-cycles). -/
theorem cycle_min_period_three (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) : 3 ≤ p := by
  have hodd := cycle_has_odd_step n p hn hp hcyc
  have h3 : 3 ≤ 3 ^ oddSteps p n := by
    have hsplit : oddSteps p n = (oddSteps p n - 1) + 1 := by omega
    rw [hsplit, Nat.pow_succ]
    have h1 := one_le_pow_pos 3 (oddSteps p n - 1) (by omega)
    omega
  have hratio := cycle_ratio_bound n p hn hp hcyc
  have heven2 : 2 ≤ evenSteps p n := by
    match he : evenSteps p n with
    | 0 =>
      have hpow : 2 ^ evenSteps p n = 1 := by simp [he]
      omega
    | 1 =>
      have hpow : 2 ^ evenSteps p n = 2 := by simp [he]
      omega
    | _ + 2 => omega
  have hsum := evenSteps_add_oddSteps p n
  omega

end CollatzLean

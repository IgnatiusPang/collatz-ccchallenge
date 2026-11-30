import CollatzLean.Diophantine

namespace CollatzLean

/-- The `3n - 1` map on natural numbers (conjugate to `3x + 1` on negative integers). -/
def collatzMinusStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

def iterCollatzMinus : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterCollatzMinus k (collatzMinusStep n)

/-- Full integer Collatz map `T : ℤ → ℤ`. -/
def intCollatzStep (x : Int) : Int :=
  if x % 2 = 0 then x / 2 else 3 * x + 1

def iterIntCollatz : Nat → Int → Int
  | 0, x => x
  | k + 1, x => iterIntCollatz k (intCollatzStep x)

theorem collatzMinusStep_pos (n : Nat) (hn : 1 ≤ n) : 1 ≤ collatzMinusStep n := by
  unfold collatzMinusStep
  split <;> omega

theorem iterCollatzMinus_pos (k n : Nat) (hn : 1 ≤ n) : 1 ≤ iterCollatzMinus k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    simp only [iterCollatzMinus]
    exact ih (collatzMinusStep n) (collatzMinusStep_pos n hn)

theorem iterCollatzMinus_add (a b n : Nat) :
    iterCollatzMinus (a + b) n = iterCollatzMinus b (iterCollatzMinus a n) := by
  induction a generalizing n with
  | zero => simp [iterCollatzMinus]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterCollatzMinus]
    exact ih (collatzMinusStep n)

theorem iterCollatzMinus_succ_right (k n : Nat) :
    iterCollatzMinus (k + 1) n = collatzMinusStep (iterCollatzMinus k n) := by
  rw [iterCollatzMinus_add k 1 n]
  rfl

/-- Exact step-level conjugacy between `3x + 1` on `ℤ_{<0}` and `3n - 1` on `ℕ_{≥1}`. -/
theorem intCollatzStep_neg (n : Nat) (hn : 1 ≤ n) :
    intCollatzStep (-(n : Int)) = -((collatzMinusStep n : Nat) : Int) := by
  unfold intCollatzStep collatzMinusStep
  split <;> split <;> omega

/-- Exact trajectory conjugacy: `iterIntCollatz k (-n) = -(iterCollatzMinus k n)` for all `n ≥ 1`. -/
theorem iterIntCollatz_neg (k n : Nat) (hn : 1 ≤ n) :
    iterIntCollatz k (-(n : Int)) = -((iterCollatzMinus k n : Nat) : Int) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [iterIntCollatz, iterCollatzMinus]
    rw [intCollatzStep_neg n hn]
    exact ih (collatzMinusStep n) (collatzMinusStep_pos n hn)

def minusEvenSteps : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if (iterCollatzMinus k n) % 2 = 0 then minusEvenSteps k n + 1 else minusEvenSteps k n

def minusOddSteps : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if (iterCollatzMinus k n) % 2 = 0 then minusOddSteps k n else minusOddSteps k n + 1

def minusDrift : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    if (iterCollatzMinus k n) % 2 = 0 then minusDrift k n
    else 3 * minusDrift k n + 2 ^ (minusEvenSteps k n)

theorem minusEvenSteps_add_minusOddSteps (k n : Nat) :
    minusEvenSteps k n + minusOddSteps k n = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [minusEvenSteps, minusOddSteps]
    split <;> omega

theorem minusDrift_eq_zero_of_odd_zero (k n : Nat) (h : minusOddSteps k n = 0) :
    minusDrift k n = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [minusOddSteps] at h
    simp only [minusDrift]
    split
    · apply ih
      split at h <;> omega
    · split at h <;> omega

theorem minusDrift_pos_of_odd_pos (k n : Nat) (h : 1 ≤ minusOddSteps k n) :
    1 ≤ minusDrift k n := by
  induction k with
  | zero => simp [minusOddSteps] at h
  | succ k ih =>
    simp only [minusOddSteps] at h
    simp only [minusDrift]
    split
    · apply ih
      split at h <;> omega
    · have hpow : 1 ≤ 2 ^ minusEvenSteps k n := one_le_pow_pos 2 (minusEvenSteps k n) (by omega)
      omega

/-- Sign-flipped Bohm–Sontacchi identity for `3n - 1`:
    `2^{e_k} T_-^k(n) + D_k(n) = 3^{o_k} n`. -/
theorem minus_bohm_sontacchi_identity (k n : Nat) (hn : 1 ≤ n) :
    2 ^ (minusEvenSteps k n) * iterCollatzMinus k n + minusDrift k n =
      3 ^ (minusOddSteps k n) * n := by
  induction k with
  | zero =>
    simp [minusEvenSteps, minusOddSteps, minusDrift, iterCollatzMinus]
  | succ k ih =>
    rw [iterCollatzMinus_succ_right]
    simp only [minusEvenSteps, minusOddSteps, minusDrift]
    unfold collatzMinusStep
    have hx_pos : 1 ≤ iterCollatzMinus k n := iterCollatzMinus_pos k n hn
    rcases Nat.mod_two_eq_zero_or_one (iterCollatzMinus k n) with hpar | hpar
    · simp only [hpar, ↓reduceIte]
      have hx : 2 * (iterCollatzMinus k n / 2) = iterCollatzMinus k n := by omega
      calc
        2 ^ (minusEvenSteps k n + 1) * (iterCollatzMinus k n / 2) + minusDrift k n
            = (2 ^ minusEvenSteps k n * 2) * (iterCollatzMinus k n / 2) + minusDrift k n := by
                rw [Nat.pow_succ]
        _ = 2 ^ minusEvenSteps k n * (2 * (iterCollatzMinus k n / 2)) + minusDrift k n := by
                rw [Nat.mul_assoc]
        _ = 2 ^ minusEvenSteps k n * iterCollatzMinus k n + minusDrift k n := by rw [hx]
        _ = 3 ^ minusOddSteps k n * n := ih
    · have hne : iterCollatzMinus k n % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have h3x : (3 * iterCollatzMinus k n - 1) + 1 = 3 * iterCollatzMinus k n := by omega
      calc
        2 ^ minusEvenSteps k n * (3 * iterCollatzMinus k n - 1) +
            (3 * minusDrift k n + 2 ^ minusEvenSteps k n)
            = (2 ^ minusEvenSteps k n * (3 * iterCollatzMinus k n - 1) + 2 ^ minusEvenSteps k n) +
                3 * minusDrift k n := by omega
        _ = 2 ^ minusEvenSteps k n * ((3 * iterCollatzMinus k n - 1) + 1) + 3 * minusDrift k n := by
                rw [Nat.mul_add, Nat.mul_one]
        _ = 2 ^ minusEvenSteps k n * (3 * iterCollatzMinus k n) + 3 * minusDrift k n := by
                rw [h3x]
        _ = 3 * (2 ^ minusEvenSteps k n * iterCollatzMinus k n + minusDrift k n) := by
                rw [Nat.mul_left_comm, ← Nat.mul_add]
        _ = 3 * (3 ^ minusOddSteps k n * n) := by rw [ih]
        _ = 3 ^ (minusOddSteps k n + 1) * n := by
                rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ minusOddSteps k n), ← Nat.pow_succ]

/-- Reversed Cycle Ratio Bound: flipping `+1` to `-1` reverses the global cycle inequality
    from `3^o < 2^e` to `2^e < 3^o`, enabling nontrivial cycles whenever `2^e` sits just below `3^o`. -/
theorem minus_cycle_reversed_ratio_bound (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatzMinus p n = n) :
    2 ^ (minusEvenSteps p n) < 3 ^ (minusOddSteps p n) := by
  have hodd : 1 ≤ minusOddSteps p n := by
    rcases Nat.eq_zero_or_pos (minusOddSteps p n) with h0 | hpos
    · have hd0 : minusDrift p n = 0 := minusDrift_eq_zero_of_odd_zero p n h0
      have he : minusEvenSteps p n = p := by
        have hsum := minusEvenSteps_add_minusOddSteps p n
        omega
      have hid := minus_bohm_sontacchi_identity p n hn
      rw [hcyc, h0, he, hd0] at hid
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
    · exact hpos
  have hdrift := minusDrift_pos_of_odd_pos p n hodd
  have hid := minus_bohm_sontacchi_identity p n hn
  rw [hcyc] at hid
  have hlt_mul : 2 ^ minusEvenSteps p n * n < 3 ^ minusOddSteps p n * n := by omega
  rcases Nat.lt_or_ge (2 ^ minusEvenSteps p n) (3 ^ minusOddSteps p n) with hlt | hge
  · exact hlt
  · have hmul : 3 ^ minusOddSteps p n * n ≤ 2 ^ minusEvenSteps p n * n :=
      Nat.mul_le_mul_right n hge
    omega

private def checkAllBelow (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => P n && checkAllBelow P n

private theorem checkAllBelow_sound (P : Nat → Bool) (N : Nat)
    (h : checkAllBelow P N = true) : ∀ r, r < N → P r = true := by
  induction N with
  | zero => intro r hr; omega
  | succ n ih =>
    intro r hr
    simp only [checkAllBelow, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with h_eq | h_lt
    · rw [h_eq]; exact h.1
    · exact ih h.2 r h_lt

theorem minus_cycle_at_1 : iterCollatzMinus 2 1 = 1 := by
  decide

private theorem check_five_minimal :
    checkAllBelow (fun p => decide (p = 0 ∨ iterCollatzMinus p 5 ≠ 5)) 5 = true := by
  decide

private theorem check_five_avoids_one :
    checkAllBelow (fun r => decide (iterCollatzMinus r 5 ≠ 1)) 5 = true := by
  decide

private theorem check_seventeen_minimal :
    checkAllBelow (fun p => decide (p = 0 ∨ iterCollatzMinus p 17 ≠ 17)) 18 = true := by
  decide

private theorem check_seventeen_avoids_one :
    checkAllBelow (fun r => decide (iterCollatzMinus r 17 ≠ 1)) 18 = true := by
  decide

/-- Nontrivial `3n - 1` cycle at `n = 5` (`5 → 14 → 7 → 20 → 10 → 5`) of minimal period `5`. -/
theorem minus_cycle_at_5 :
    iterCollatzMinus 5 5 = 5 ∧
    (∀ p, 1 ≤ p → p < 5 → iterCollatzMinus p 5 ≠ 5) := by
  refine ⟨by decide, ?_⟩
  intro p hp1 hp5
  have h := checkAllBelow_sound _ 5 check_five_minimal p hp5
  simp only [decide_eq_true_eq] at h
  rcases h with h0 | hne
  · omega
  · exact hne

/-- Nontrivial `3n - 1` cycle at `n = 17` (`17 → 50 → ... → 17`) of minimal period `18`. -/
theorem minus_cycle_at_17 :
    iterCollatzMinus 18 17 = 17 ∧
    (∀ p, 1 ≤ p → p < 18 → iterCollatzMinus p 17 ≠ 17) := by
  refine ⟨by decide, ?_⟩
  intro p hp1 hp18
  have h := checkAllBelow_sound _ 18 check_seventeen_minimal p hp18
  simp only [decide_eq_true_eq] at h
  rcases h with h0 | hne
  · omega
  · exact hne

private theorem iterCollatzMinus_period_mul (p q c : Nat) (hcyc : iterCollatzMinus p c = c) :
    iterCollatzMinus (p * q) c = c := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ, iterCollatzMinus_add, ih, hcyc]

private theorem iterCollatzMinus_mod_period (k p c : Nat) (_hp : 1 ≤ p)
    (hcyc : iterCollatzMinus p c = c) :
    iterCollatzMinus k c = iterCollatzMinus (k % p) c := by
  have hdm : p * (k / p) + k % p = k := Nat.div_add_mod k p
  calc
    iterCollatzMinus k c = iterCollatzMinus (p * (k / p) + k % p) c := by rw [hdm]
    _ = iterCollatzMinus (k % p) (iterCollatzMinus (p * (k / p)) c) := iterCollatzMinus_add _ _ _
    _ = iterCollatzMinus (k % p) c := by rw [iterCollatzMinus_period_mul p (k / p) c hcyc]

/-- `5` never reaches `1` under `3n - 1` (hence `-5` never reaches `-1` under `3x + 1` in `ℤ`). -/
theorem five_never_reaches_one : ∀ k : Nat, iterCollatzMinus k 5 ≠ 1 := by
  intro k
  rw [iterCollatzMinus_mod_period k 5 5 (by omega) minus_cycle_at_5.1]
  have hmod : k % 5 < 5 := Nat.mod_lt k (by omega)
  have h := checkAllBelow_sound _ 5 check_five_avoids_one (k % 5) hmod
  simp only [decide_eq_true_eq] at h
  exact h

/-- `17` never reaches `1` under `3n - 1` (hence `-17` never reaches `-1` under `3x + 1` in `ℤ`). -/
theorem seventeen_never_reaches_one : ∀ k : Nat, iterCollatzMinus k 17 ≠ 1 := by
  intro k
  rw [iterCollatzMinus_mod_period k 18 17 (by omega) minus_cycle_at_17.1]
  have hmod : k % 18 < 18 := Nat.mod_lt k (by omega)
  have h := checkAllBelow_sound _ 18 check_seventeen_avoids_one (k % 18) hmod
  simp only [decide_eq_true_eq] at h
  exact h

theorem neg_five_cycle_in_Z : iterIntCollatz 5 (-5) = -5 := by
  decide

theorem neg_seventeen_cycle_in_Z : iterIntCollatz 18 (-17) = -17 := by
  decide

end CollatzLean

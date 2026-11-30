import CollatzLean.Cycles
import CollatzLean.CarryDynamics

namespace CollatzLean

/-!
# Phase 9: Global Binary Popcount-3 Cycle Obstruction (`CarryObstruction`)

Builds directly on `CarryDynamics.popcount` and `Cycles.periodic_reaches_one_in_trivial_cycle`
to prove an unconditional global theorem across all of `ℕ`:

**No nontrivial Collatz cycle of any period `p ≥ 1` can stay within binary popcount `s₂(x) ≤ 3`
(even restricting the bound to the odd elements of the orbit).**

Equivalently, every hypothetical nontrivial Collatz cycle in `ℕ` must visit an integer containing
at least four `1`-bits in binary (`s₂(x) ≥ 4`). In contrast (`minus_nontrivial_cycle_stays_popcount_le_three`),
the `3n - 1` cycle `5 → 14 → 7 → 20 → 10 → 5` stays within `popcount ≤ 3` forever because
subtracting `1` triggers zero carry avalanches.
-/

theorem popcount_two_mul_add_one (n : Nat) :
    popcount (2 * n + 1) = 1 + popcount n := by
  rw [popcount_step (2 * n + 1) (by omega)]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv]
  omega

private theorem popcount_three : popcount 3 = 2 := by
  decide

private theorem popcount_four : popcount 4 = 1 := by
  decide

private theorem popcount_ten : popcount 10 = 2 := by
  decide

/-- Zero-carry block decomposition: if `r < 2 ^ k`, then `s₂(2^k * q + r) = s₂(q) + s₂(r)`. -/
theorem popcount_add_mul_two_pow (k q r : Nat) (hr : r < 2 ^ k) :
    popcount (2 ^ k * q + r) = popcount q + popcount r := by
  induction k generalizing q r with
  | zero =>
    simp at hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp [popcount_zero]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hr_div : r / 2 < 2 ^ k := by rw [hpow] at hr; omega
    rcases Nat.mod_two_eq_zero_or_one r with hpar | hpar
    · have h1 : 2 ^ (k + 1) * q + r = 2 * (2 ^ k * q + r / 2) := by
        rw [hpow, Nat.mul_assoc]; omega
      have h2 : popcount r = popcount (r / 2) := by
        have hr_eq : r = 2 * (r / 2) := by omega
        calc
          popcount r = popcount (2 * (r / 2)) := congrArg popcount hr_eq
          _ = popcount (r / 2) := popcount_mul_two (r / 2)
      rw [h1, popcount_mul_two, ih q (r / 2) hr_div, h2]
    · have h1 : 2 ^ (k + 1) * q + r = 2 * (2 ^ k * q + r / 2) + 1 := by
        rw [hpow, Nat.mul_assoc]; omega
      have h2 : popcount r = 1 + popcount (r / 2) := by
        have hr_eq : r = 2 * (r / 2) + 1 := by omega
        calc
          popcount r = popcount (2 * (r / 2) + 1) := congrArg popcount hr_eq
          _ = 1 + popcount (r / 2) := popcount_two_mul_add_one (r / 2)
      rw [h1, popcount_two_mul_add_one, ih q (r / 2) hr_div, h2]
      omega

theorem popcount_eq_zero_iff (n : Nat) : popcount n = 0 ↔ n = 0 := by
  constructor
  · intro h
    cases n with
    | zero => rfl
    | succ n' =>
      exfalso
      have hnz : ∀ m, 1 ≤ m → 1 ≤ popcount m := by
        intro m
        refine Nat.strongRecOn (motive := fun x => 1 ≤ x → 1 ≤ popcount x) m ?_
        intro x ih hx
        rw [popcount_step x (by omega)]
        rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1
        · have := ih (x / 2) (by omega) (by omega)
          omega
        · omega
      have := hnz (n' + 1) (by omega)
      omega
  · intro h
    subst h
    exact popcount_zero

theorem popcount_eq_one_iff (n : Nat) : popcount n = 1 ↔ ∃ a, n = 2 ^ a := by
  constructor
  · refine Nat.strongRecOn (motive := fun x => popcount x = 1 → ∃ a, x = 2 ^ a) n ?_
    intro x ih hx
    cases x with
    | zero =>
      rw [popcount_zero] at hx
      omega
    | succ x' =>
      rcases Nat.mod_two_eq_zero_or_one (x' + 1) with _ | _
      · have hdiv : x' + 1 = 2 * ((x' + 1) / 2) := by omega
        have hx' : popcount ((x' + 1) / 2) = 1 := by
          rw [hdiv, popcount_mul_two] at hx
          exact hx
        obtain ⟨a, ha⟩ := ih ((x' + 1) / 2) (by omega) hx'
        exact ⟨a + 1, by rw [hdiv, ha, Nat.pow_succ, Nat.mul_comm]⟩
      · have hdiv : x' + 1 = 2 * ((x' + 1) / 2) + 1 := by omega
        have hx' : popcount ((x' + 1) / 2) = 0 := by
          rw [hdiv, popcount_two_mul_add_one] at hx
          omega
        have h0 : (x' + 1) / 2 = 0 := (popcount_eq_zero_iff _).mp hx'
        exact ⟨0, by omega⟩
  · intro ⟨a, ha⟩
    subst ha
    have hpow := popcount_mul_two_pow a 1
    simp only [Nat.mul_one] at hpow
    rw [hpow, popcount_one]

theorem popcount_eq_two_iff (n : Nat) (h : popcount n = 2) :
    ∃ a b, b < a ∧ n = 2 ^ a + 2 ^ b := by
  refine Nat.strongRecOn
    (motive := fun x => popcount x = 2 → ∃ a b, b < a ∧ x = 2 ^ a + 2 ^ b) n ?_ h
  intro x ih hx
  cases x with
  | zero =>
    rw [popcount_zero] at hx
    omega
  | succ x' =>
    rcases Nat.mod_two_eq_zero_or_one (x' + 1) with _ | _
    · have hdiv : x' + 1 = 2 * ((x' + 1) / 2) := by omega
      have hx' : popcount ((x' + 1) / 2) = 2 := by
        rw [hdiv, popcount_mul_two] at hx
        exact hx
      obtain ⟨a, b, hba, hab⟩ := ih ((x' + 1) / 2) (by omega) hx'
      refine ⟨a + 1, b + 1, by omega, ?_⟩
      rw [hdiv, hab, Nat.mul_add, Nat.pow_succ, Nat.pow_succ,
          Nat.mul_comm (2 ^ a) 2, Nat.mul_comm (2 ^ b) 2]
    · have hdiv : x' + 1 = 2 * ((x' + 1) / 2) + 1 := by omega
      have hx' : popcount ((x' + 1) / 2) = 1 := by
        rw [hdiv, popcount_two_mul_add_one] at hx
        omega
      obtain ⟨a, ha⟩ := (popcount_eq_one_iff _).mp hx'
      refine ⟨a + 1, 0, by omega, ?_⟩
      rw [hdiv, ha, Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.pow_zero]

theorem popcount_eq_two_odd (n : Nat) (hodd : n % 2 = 1) (hp : popcount n = 2) :
    ∃ a, 1 ≤ a ∧ n = 2 ^ a + 1 := by
  have hdiv : n = 2 * (n / 2) + 1 := by omega
  have hp' : popcount (n / 2) = 1 := by
    rw [hdiv, popcount_two_mul_add_one] at hp
    omega
  obtain ⟨k, hk⟩ := (popcount_eq_one_iff _).mp hp'
  exact ⟨k + 1, by omega, by rw [hdiv, hk, Nat.pow_succ, Nat.mul_comm]⟩

theorem popcount_eq_three_odd (n : Nat) (hodd : n % 2 = 1) (hp : popcount n = 3) :
    ∃ a b, 1 ≤ b ∧ b < a ∧ n = 2 ^ a + 2 ^ b + 1 := by
  have hdiv : n = 2 * (n / 2) + 1 := by omega
  have hp' : popcount (n / 2) = 2 := by
    rw [hdiv, popcount_two_mul_add_one] at hp
    omega
  obtain ⟨a, b, hba, hab⟩ := popcount_eq_two_iff (n / 2) hp'
  refine ⟨a + 1, b + 1, by omega, by omega, ?_⟩
  rw [hdiv, hab, Nat.mul_add, Nat.pow_succ, Nat.pow_succ,
      Nat.mul_comm (2 ^ a) 2, Nat.mul_comm (2 ^ b) 2]

theorem two_pow_mono_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hsplit : b = a + (b - a) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ 2 ^ (b - a) := one_le_pow_pos 2 (b - a) (by omega)
  have hmul : 2 ^ a * 1 ≤ 2 ^ a * 2 ^ (b - a) := Nat.mul_le_mul_left _ hpos
  omega

/-- Well-separated odd numbers `2^a + 2^b + 1` (`3 ≤ b`, `b + 2 ≤ a`)
    experience zero carries across bit blocks under `3n + 1`, jumping to `popcount = 5` in 1 step. -/
theorem well_separated_jumps_to_five (a b : Nat) (hb : 3 ≤ b) (hab : b + 2 ≤ a) :
    popcount (iterCollatz 1 (2 ^ a + 2 ^ b + 1)) = 5 := by
  have h2b : 2 ^ b = 2 ^ (b - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have hodd : (2 ^ a + 2 ^ b + 1) % 2 = 1 := by rw [h2a, h2b]; omega
  have hstep : iterCollatz 1 (2 ^ a + 2 ^ b + 1) = 2 ^ a * 3 + (2 ^ b * 3 + 4) := by
    simp only [iterCollatz, collatzStep]
    have hne : (2 ^ a + 2 ^ b + 1) % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    omega
  rw [hstep]
  have hr1 : 4 < 2 ^ b := by
    have : 2 ^ 3 ≤ 2 ^ b := two_pow_mono_le hb
    have h8 : 2 ^ 3 = 8 := rfl
    omega
  have hr2 : 2 ^ b * 3 + 4 < 2 ^ a := by
    have hle : 2 ^ (b + 2) ≤ 2 ^ a := two_pow_mono_le hab
    have h4 : 2 ^ (b + 2) = 2 ^ b * 4 := by rw [Nat.pow_add]
    omega
  rw [popcount_add_mul_two_pow a 3 (2 ^ b * 3 + 4) hr2,
      popcount_add_mul_two_pow b 3 4 hr1,
      popcount_three, popcount_four]

/-- Adjacent top bits `2^(b+1) + 2^b + 1` (`5 ≤ b`) separate in 3 steps to `2^(b+1) + 2^(b-2) + 1`,
    then jump to `popcount = 5` on step 4. -/
theorem adjacent_top_jumps_to_five (b : Nat) (hb : 5 ≤ b) :
    popcount (iterCollatz 4 (2 ^ (b + 1) + 2 ^ b + 1)) = 5 := by
  have hstep3 : iterCollatz 3 (2 ^ (b + 1) + 2 ^ b + 1) = 2 ^ (b + 1) + 2 ^ (b - 2) + 1 := by
    have h2b : 2 ^ b = 2 ^ (b - 2) * 4 := by
      have hb_eq : b = (b - 2) + 2 := by omega
      calc
        2 ^ b = 2 ^ ((b - 2) + 2) := by rw [← hb_eq]
        _ = 2 ^ (b - 2) * 2 ^ 2 := Nat.pow_add 2 (b - 2) 2
        _ = 2 ^ (b - 2) * 4 := rfl
    have h2b1 : 2 ^ (b + 1) = 2 ^ (b - 2) * 8 := by
      rw [Nat.pow_succ, h2b]; omega
    have h1 : collatzStep (2 ^ (b + 1) + 2 ^ b + 1) = 2 ^ (b - 2) * 36 + 4 := by
      unfold collatzStep; rw [h2b1, h2b]; split <;> omega
    have h2 : collatzStep (2 ^ (b - 2) * 36 + 4) = 2 ^ (b - 2) * 18 + 2 := by
      unfold collatzStep; split <;> omega
    have h3 : collatzStep (2 ^ (b - 2) * 18 + 2) = 2 ^ (b - 2) * 9 + 1 := by
      unfold collatzStep; split <;> omega
    simp only [iterCollatz, h1, h2, h3]
    rw [h2b1]; omega
  rw [show (4 : Nat) = 3 + 1 from rfl, iterCollatz_add, hstep3]
  exact well_separated_jumps_to_five (b + 1) (b - 2) (by omega) (by omega)

/-- Main Carry-Obstruction Escape Theorem:
    Every odd integer `x` with binary popcount `s₂(x) ≤ 3` either reaches `1`
    or escapes to `s₂(iterCollatz k x) ≥ 4` within at most 9 steps. -/
theorem odd_popcount_le_three_escapes_or_reaches_one (x : Nat) (hodd : x % 2 = 1)
    (hp : popcount x ≤ 3) :
    (∃ k, iterCollatz k x = 1) ∨ (∃ k, 4 ≤ popcount (iterCollatz k x)) := by
  match hpx : popcount x with
  | 0 =>
    have := (popcount_eq_zero_iff x).mp hpx
    omega
  | 1 =>
    obtain ⟨a, ha⟩ := (popcount_eq_one_iff x).mp hpx
    cases a with
    | zero => exact Or.inl ⟨0, by rw [ha]; rfl⟩
    | succ a' => rw [ha, Nat.pow_succ] at hodd; omega
  | 2 =>
    obtain ⟨a, _ha1, hxa⟩ := popcount_eq_two_odd x hodd hpx
    match a with
    | 0 => omega
    | 1 => exact Or.inl ⟨7, by rw [hxa]; decide⟩
    | 2 => exact Or.inl ⟨5, by rw [hxa]; decide⟩
    | 3 => exact Or.inl ⟨19, by rw [hxa]; decide⟩
    | 4 => exact Or.inl ⟨12, by rw [hxa]; decide⟩
    | 5 => exact Or.inl ⟨26, by rw [hxa]; decide⟩
    | 6 => exact Or.inl ⟨27, by rw [hxa]; decide⟩
    | a' + 7 =>
      right
      refine ⟨7, ?_⟩
      have hstep3 : iterCollatz 3 (2 ^ (a' + 7) + 1) = 2 ^ ((a' + 5) + 1) + 2 ^ (a' + 5) + 1 := by
        have h2a : 2 ^ (a' + 7) = 2 ^ (a' + 5) * 4 := by
          rw [show a' + 7 = (a' + 5) + 2 from by omega, Nat.pow_add]
        have h2a6 : 2 ^ ((a' + 5) + 1) = 2 ^ (a' + 5) * 2 := by rw [Nat.pow_succ]
        have h1 : collatzStep (2 ^ (a' + 7) + 1) = 2 ^ (a' + 5) * 12 + 4 := by
          unfold collatzStep; rw [h2a]; split <;> omega
        have h2 : collatzStep (2 ^ (a' + 5) * 12 + 4) = 2 ^ (a' + 5) * 6 + 2 := by
          unfold collatzStep; split <;> omega
        have h3 : collatzStep (2 ^ (a' + 5) * 6 + 2) = 2 ^ (a' + 5) * 3 + 1 := by
          unfold collatzStep; split <;> omega
        simp only [iterCollatz, h1, h2, h3]
        rw [h2a6]; omega
      rw [hxa, show (7 : Nat) = 3 + 4 from rfl, iterCollatz_add, hstep3]
      have h5 := adjacent_top_jumps_to_five (a' + 5) (by omega)
      omega
  | 3 =>
    obtain ⟨a, b, _hb1, _hba, hxab⟩ := popcount_eq_three_odd x hodd hpx
    match b with
    | 0 => omega
    | 1 =>
      match a with
      | 0 | 1 => omega
      | 2 => exact Or.inl ⟨16, by rw [hxab]; decide⟩
      | 3 => exact Or.inl ⟨14, by rw [hxab]; decide⟩
      | a' + 4 =>
        right
        refine ⟨1, ?_⟩
        rw [hxab]
        have h2a : 2 ^ (a' + 4) = 2 ^ (a' + 3) * 2 := by rw [Nat.pow_succ]
        have hstep1 : iterCollatz 1 (2 ^ (a' + 4) + 2 ^ 1 + 1) = 2 ^ (a' + 4) * 3 + 10 := by
          simp only [iterCollatz, collatzStep]
          have hne : (2 ^ (a' + 4) + 2 ^ 1 + 1) % 2 ≠ 0 := by rw [h2a]; omega
          simp only [hne, ↓reduceIte]
          omega
        rw [hstep1]
        have hr : 10 < 2 ^ (a' + 4) := by
          have : 2 ^ 4 ≤ 2 ^ (a' + 4) := two_pow_mono_le (by omega)
          have h16 : 2 ^ 4 = 16 := rfl
          omega
        rw [popcount_add_mul_two_pow (a' + 4) 3 10 hr, popcount_three, popcount_ten]
        omega
    | 2 =>
      match a with
      | 0 | 1 | 2 => omega
      | 3 => exact Or.inl ⟨9, by rw [hxab]; decide⟩
      | 4 => exact Or.inl ⟨7, by rw [hxab]; decide⟩
      | 5 => exact Or.inl ⟨21, by rw [hxab]; decide⟩
      | 6 => exact Or.inl ⟨14, by rw [hxab]; decide⟩
      | 7 => exact Or.inl ⟨28, by rw [hxab]; decide⟩
      | 8 => exact Or.inl ⟨29, by rw [hxab]; decide⟩
      | a' + 9 =>
        right
        refine ⟨9, ?_⟩
        have hstep5 :
            iterCollatz 5 (2 ^ (a' + 9) + 2 ^ 2 + 1) = 2 ^ ((a' + 5) + 1) + 2 ^ (a' + 5) + 1 := by
          have h2a : 2 ^ (a' + 9) = 2 ^ (a' + 5) * 16 := by
            rw [show a' + 9 = (a' + 5) + 4 from by omega, Nat.pow_add]
          have h2a6 : 2 ^ ((a' + 5) + 1) = 2 ^ (a' + 5) * 2 := by rw [Nat.pow_succ]
          have h1 : collatzStep (2 ^ (a' + 9) + 2 ^ 2 + 1) = 2 ^ (a' + 5) * 48 + 16 := by
            unfold collatzStep; rw [h2a]; split <;> omega
          have h2 : collatzStep (2 ^ (a' + 5) * 48 + 16) = 2 ^ (a' + 5) * 24 + 8 := by
            unfold collatzStep; split <;> omega
          have h3 : collatzStep (2 ^ (a' + 5) * 24 + 8) = 2 ^ (a' + 5) * 12 + 4 := by
            unfold collatzStep; split <;> omega
          have h4 : collatzStep (2 ^ (a' + 5) * 12 + 4) = 2 ^ (a' + 5) * 6 + 2 := by
            unfold collatzStep; split <;> omega
          have h5 : collatzStep (2 ^ (a' + 5) * 6 + 2) = 2 ^ (a' + 5) * 3 + 1 := by
            unfold collatzStep; split <;> omega
          simp only [iterCollatz, h1, h2, h3, h4, h5]
          rw [h2a6]; omega
        rw [hxab, show (9 : Nat) = 5 + 4 from rfl, iterCollatz_add, hstep5]
        have h5 := adjacent_top_jumps_to_five (a' + 5) (by omega)
        omega
    | b' + 3 =>
      rcases Nat.eq_or_lt_of_le (show b' + 3 + 1 ≤ a by omega) with ha_eq | _ha_gt
      · subst ha_eq
        match b' with
        | 0 => exact Or.inl ⟨23, by rw [hxab]; decide⟩
        | 1 => exact Or.inl ⟨24, by rw [hxab]; decide⟩
        | b'' + 2 =>
          right
          refine ⟨4, ?_⟩
          rw [hxab]
          have h5 := adjacent_top_jumps_to_five (b'' + 2 + 3) (by omega)
          omega
      · right
        refine ⟨1, ?_⟩
        rw [hxab]
        have h5 := well_separated_jumps_to_five a (b' + 3) (by omega) (by omega)
        omega
  | _ + 4 => omega

/-- Every positive integer `n` reaches an odd integer in finitely many halvings without altering `popcount`. -/
theorem reaches_odd_same_popcount (n : Nat) (hn : 1 ≤ n) :
    ∃ k, (iterCollatz k n) % 2 = 1 ∧ popcount (iterCollatz k n) = popcount n := by
  refine Nat.strongRecOn (motive := fun x =>
    1 ≤ x → ∃ k, (iterCollatz k x) % 2 = 1 ∧ popcount (iterCollatz k x) = popcount x) n ?_ hn
  intro x ih _hx
  rcases Nat.mod_two_eq_zero_or_one x with hpar | hpar
  · obtain ⟨k, hodd, hpop⟩ := ih (x / 2) (by omega) (by omega)
    refine ⟨k + 1, ?_, ?_⟩
    · have hstep : collatzStep x = x / 2 := by unfold collatzStep; simp [hpar]
      simp only [iterCollatz, hstep]
      exact hodd
    · have hstep : collatzStep x = x / 2 := by unfold collatzStep; simp [hpar]
      have hx_eq : x = 2 * (x / 2) := by omega
      simp only [iterCollatz, hstep]
      calc
        popcount (iterCollatz k (x / 2)) = popcount (x / 2) := hpop
        _ = popcount (2 * (x / 2)) := (popcount_mul_two (x / 2)).symm
        _ = popcount x := by rw [← hx_eq]
  · exact ⟨0, hpar, rfl⟩

/-- Global Popcount-3 Cycle Obstruction Theorem:
    NO nontrivial Collatz cycle of ANY period `p ≥ 1` can stay within binary popcount `s₂(x) ≤ 3`.
    Equivalently, every hypothetical nontrivial Collatz cycle in `ℕ` must visit an integer
    with at least four `1`-bits in binary (`s₂(x) ≥ 4`). -/
theorem no_nontrivial_cycle_popcount_le_three (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hpop : ∀ k, popcount (iterCollatz k n) ≤ 3) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨j, hj_odd, _⟩ := reaches_odd_same_popcount n hn
  have hj_pop : popcount (iterCollatz j n) ≤ 3 := hpop j
  rcases odd_popcount_le_three_escapes_or_reaches_one (iterCollatz j n) hj_odd hj_pop with
    ⟨m, hm⟩ | ⟨m, hm⟩
  · have hreach : CollatzReachesOne n := ⟨j + m, by rw [iterCollatz_add]; exact hm⟩
    exact periodic_reaches_one_in_trivial_cycle n p hp hcyc hreach
  · exfalso
    have hle := hpop (j + m)
    rw [iterCollatz_add] at hle
    omega

/-- Strengthened Odd-Element Form:
    even if we only know that every ODD integer visited by a periodic orbit satisfies `popcount ≤ 3`,
    that orbit cannot be a nontrivial cycle (halvings preserve `popcount`). -/
theorem no_nontrivial_cycle_odd_popcount_le_three (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hodd_pop : ∀ k, (iterCollatz k n) % 2 = 1 → popcount (iterCollatz k n) ≤ 3) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  refine no_nontrivial_cycle_popcount_le_three n p hn hp hcyc ?_
  intro k
  have hk_pos : 1 ≤ iterCollatz k n := iterCollatz_pos k n hn
  obtain ⟨m, hm_odd, hm_pop⟩ := reaches_odd_same_popcount (iterCollatz k n) hk_pos
  have hm_odd' : (iterCollatz (k + m) n) % 2 = 1 := by
    rw [iterCollatz_add]
    exact hm_odd
  have hle := hodd_pop (k + m) hm_odd'
  rw [iterCollatz_add] at hle
  omega

/-- Corollary: no nontrivial Collatz cycle of any period can stay within `s₂(x) ≤ 2`. -/
theorem no_nontrivial_cycle_popcount_le_two (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hpop : ∀ k, popcount (iterCollatz k n) ≤ 2) :
    n = 1 ∨ n = 2 ∨ n = 4 :=
  no_nontrivial_cycle_popcount_le_three n p hn hp hcyc (fun k => Nat.le_trans (hpop k) (by omega))

private theorem iterCollatzMinus_period_mul_five (q : Nat) :
    iterCollatzMinus (5 * q) 5 = 5 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, iterCollatzMinus_add, ih, minus_cycle_at_5.1]

private theorem iterCollatzMinus_mod_five (k : Nat) :
    iterCollatzMinus k 5 = iterCollatzMinus (k % 5) 5 := by
  have hdm : 5 * (k / 5) + k % 5 = k := Nat.div_add_mod k 5
  calc
    iterCollatzMinus k 5 = iterCollatzMinus (5 * (k / 5) + k % 5) 5 := by rw [hdm]
    _ = iterCollatzMinus (k % 5) (iterCollatzMinus (5 * (k / 5)) 5) := iterCollatzMinus_add _ _ _
    _ = iterCollatzMinus (k % 5) 5 := by rw [iterCollatzMinus_period_mul_five]

/-- Sharpness Contrast with `3n - 1` (`NegativeCycles.lean`):
    unlike `3n + 1`, the nontrivial `3n - 1` cycle `5 → 14 → 7 → 20 → 10 → 5`
    stays forever within `popcount ≤ 3` because `-1` never triggers trailing-ones avalanches. -/
theorem minus_nontrivial_cycle_stays_popcount_le_three :
    iterCollatzMinus 5 5 = 5 ∧
    (∀ k, popcount (iterCollatzMinus k 5) ≤ 3) := by
  refine ⟨minus_cycle_at_5.1, ?_⟩
  intro k
  rw [iterCollatzMinus_mod_five k]
  have hlt : k % 5 < 5 := Nat.mod_lt k (by omega)
  rcases (show k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 by omega) with
    h | h | h | h | h <;> rw [h] <;> decide

end CollatzLean

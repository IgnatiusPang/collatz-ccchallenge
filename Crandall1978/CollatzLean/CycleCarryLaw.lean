import CollatzLean.CarryDynamics
import CollatzLean.CarryObstruction
import CollatzLean.SternBrocotEliahou
import CollatzLean.MGF

namespace CollatzLean

/-!
# Phase 12A: Cycle-Averaged Kummer Carry-Deficit Law & Isolated-Bit Expansion

Unifies `CarryDynamics.lean` (`kummer_popcount_add_carries`, `syracuse_popcount_balance`) with
`Diophantine.lean` and `SternBrocotEliahou.lean`:

1. `addCarries_plus_one_eq_val2`: the `+1` carry count `addCarries n 1` equals `val2 (n + 1)`.
2. `syracuse_cycle_carry_conservation` & `syracuse_cycle_mul3_expansion_eq`: summing
   `syracuse_popcount_balance` around any closed Syracuse cycle cancels `s₂(x_i)` and yields:
   `∑ s₂(3 x_i) + o = ∑ s₂(x_i) + e`.
3. `popcount_mul3_ones_block` & `popcount_mul3_le_add_onesRuns`: a contiguous `1`-block `2^L - 1`
   (`L ≥ 2`) gains **zero** Hamming weight under `×3`, and universally
   `s₂(3x) ≤ s₂(x) + onesRuns(x)`.
4. `nontrivial_cycle_carry_and_runs_bound`: for any nontrivial Collatz cycle (`o` odd steps,
   `e` even steps), `389 * o + 1 ≤ 665 * ∑ onesRuns(x_i)` — forcing high isolated-bit density
   at every cycle average (`> 0.58496` isolated `1`-runs per odd step).
-/

/-- Exact 2-adic valuation `v₂(m)` (for `m ≥ 1`, largest `v` with `2^v ∣ m`). -/
def val2 (m : Nat) : Nat :=
  if h : 0 < m ∧ m % 2 = 0 then val2 (m / 2) + 1 else 0
termination_by m
decreasing_by omega

/-- Exact 2-adic halving exponent at an odd Syracuse step: `v₂(3x + 1)`. -/
def syracuseVal (x : Nat) : Nat :=
  val2 (3 * x + 1)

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

theorem iterSyracuse_odd (k x : Nat) (hx : x % 2 = 1) :
    (iterSyracuse k x) % 2 = 1 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    simp only [iterSyracuse]
    exact ih (syracuseStep x) (syracuseStep_odd x)

/-- Fundamental factorization `2 ^ val2 m * oddPart m = m` for every `1 ≤ m`. -/
theorem two_pow_val2_mul_oddPart (m : Nat) (hm : 1 ≤ m) :
    2 ^ val2 m * oddPart m = m := by
  refine Nat.strongRecOn (motive := fun z => 1 ≤ z → 2 ^ val2 z * oddPart z = z) m ?_ hm
  intro z ih hz
  rw [val2, oddPart]
  split
  · rename_i h
    have hsub := ih (z / 2) (by omega) (by omega)
    calc
      2 ^ (val2 (z / 2) + 1) * oddPart (z / 2)
          = (2 ^ val2 (z / 2) * 2) * oddPart (z / 2) := by rw [Nat.pow_succ]
      _ = (2 ^ val2 (z / 2) * oddPart (z / 2)) * 2 := Nat.mul_right_comm _ _ _
      _ = (z / 2) * 2 := by rw [hsub]
      _ = z := by omega
  · simp [Nat.pow_zero, Nat.one_mul]

/-- Exact carry-to-valuation identity: `addCarries n 1 = val2 (n + 1)` for all `n`. -/
theorem addCarries_plus_one_eq_val2 (n : Nat) :
    addCarries n 1 = val2 (n + 1) := by
  refine Nat.strongRecOn (motive := fun z => addCarries z 1 = val2 (z + 1)) n ?_
  intro z ih
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · rw [addCarries_zero_left, val2]
    split
    · omega
    · rfl
  · rcases Nat.mod_two_eq_zero_or_one z with hz0 | hz1
    · have hc := addCarries_even_one z hz0
      have hv : val2 (z + 1) = 0 := by
        rw [val2]
        split
        · omega
        · rfl
      omega
    · have hstep := addCarries_step z 1 hz (by omega)
      have hbit : (z % 2 + 1 % 2) / 2 = 1 := by omega
      have h12 : 1 / 2 = 0 := rfl
      have hadd0 : z / 2 + 0 = z / 2 := rfl
      rw [hbit, h12, hadd0, addCarries_zero_right] at hstep
      have hz_eq : z + 1 = 2 * (z / 2 + 1) := by omega
      have hv : val2 (z + 1) = val2 (z / 2 + 1) + 1 := by
        rw [val2]
        split
        · have hdiv : (z + 1) / 2 = z / 2 + 1 := by omega
          rw [hdiv]
        · omega
      have ih' := ih (z / 2) (by omega)
      omega

theorem addCarries_mul3_plus_one_eq_syracuseVal (x : Nat) :
    addCarries (3 * x) 1 = syracuseVal x :=
  addCarries_plus_one_eq_val2 (3 * x)

/-- Total `2`-adic halving exponent along `o` odd Syracuse steps. -/
def sumSyracuseVal (o x : Nat) : Nat :=
  sumBelow (fun i => syracuseVal (iterSyracuse i x)) o

/-- Total `×3` internal binary carries along `o` odd Syracuse steps. -/
def sumMul3Carries (o x : Nat) : Nat :=
  sumBelow (fun i => addCarries (2 * iterSyracuse i x) (iterSyracuse i x)) o

/-- Cumulative Hamming weight `∑ s₂(x_i)` along `o` odd Syracuse steps. -/
def sumPopcountSyracuse (o x : Nat) : Nat :=
  sumBelow (fun i => popcount (iterSyracuse i x)) o

/-- Cumulative multiplied Hamming weight `∑ s₂(3 x_i)` along `o` odd Syracuse steps. -/
def sumPopcountMul3 (o x : Nat) : Nat :=
  sumBelow (fun i => popcount (3 * iterSyracuse i x)) o

/-- Telescoping Kummer carry balance along `o` Syracuse steps. -/
theorem syracuse_telescope_balance (o x : Nat) :
    popcount (iterSyracuse o x) + sumMul3Carries o x + sumSyracuseVal o x =
      popcount x + sumPopcountSyracuse o x + o := by
  induction o with
  | zero =>
    simp [iterSyracuse, sumMul3Carries, sumSyracuseVal, sumPopcountSyracuse, sumBelow]
  | succ o ih =>
    have hbal := syracuse_popcount_balance (iterSyracuse o x)
    have hv : addCarries (3 * iterSyracuse o x) 1 = syracuseVal (iterSyracuse o x) :=
      addCarries_mul3_plus_one_eq_syracuseVal (iterSyracuse o x)
    have hnext : iterSyracuse (o + 1) x = syracuseStep (iterSyracuse o x) := by
      have hsplit : o + 1 = o + 1 := rfl
      rw [hsplit, iterSyracuse_add]
      rfl
    unfold syracuseCarries at hbal
    rw [hv] at hbal
    simp only [sumMul3Carries, sumSyracuseVal, sumPopcountSyracuse, sumBelow] at ih ⊢
    rw [hnext]
    omega

/-- Cycle-Averaged Kummer Carry-Deficit Identity on any closed Syracuse cycle. -/
theorem syracuse_cycle_carry_conservation (o x : Nat) (hcyc : iterSyracuse o x = x) :
    sumMul3Carries o x + sumSyracuseVal o x = sumPopcountSyracuse o x + o := by
  have ht := syracuse_telescope_balance o x
  rw [hcyc] at ht
  omega

private theorem sum_syracuse_mul3_balance (o x : Nat) :
    sumPopcountMul3 o x + sumMul3Carries o x = 2 * sumPopcountSyracuse o x := by
  induction o with
  | zero => simp [sumPopcountMul3, sumMul3Carries, sumPopcountSyracuse, sumBelow]
  | succ o ih =>
    have hk := kummer_popcount_add_carries (2 * iterSyracuse o x) (iterSyracuse o x)
    have h3 : 2 * iterSyracuse o x + iterSyracuse o x = 3 * iterSyracuse o x := by omega
    rw [h3, popcount_mul_two] at hk
    simp only [sumPopcountMul3, sumMul3Carries, sumPopcountSyracuse, sumBelow] at ih ⊢
    omega

/-- Cycle-Averaged `×3` Expansion Law:
    around any closed Syracuse cycle of `o` odd steps with total `2`-adic halving sum `e`,
    `∑ s₂(3 x_i) + o = ∑ s₂(x_i) + e`. -/
theorem syracuse_cycle_mul3_expansion_eq (o x : Nat) (hcyc : iterSyracuse o x = x) :
    sumPopcountMul3 o x + o = sumPopcountSyracuse o x + sumSyracuseVal o x := by
  have hc := syracuse_cycle_carry_conservation o x hcyc
  have hm := sum_syracuse_mul3_balance o x
  omega

private def onesRunsFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x =>
    if x = 0 then 0
    else onesRunsFuel fuel (x / 2) + (if x % 2 = 1 ∧ (x / 2) % 2 = 0 then 1 else 0)

/-- Number of contiguous runs of `1`-bits in the binary expansion of `x`. -/
def onesRuns (x : Nat) : Nat :=
  onesRunsFuel x x

private theorem onesRunsFuel_stable :
    ∀ (f1 f2 x : Nat), x ≤ f1 → x ≤ f2 → onesRunsFuel f1 x = onesRunsFuel f2 x := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 x h1 _
    have hx : x = 0 := by omega
    subst hx
    cases f2 <;> rfl
  | succ f1 ih =>
    intro f2 x h1 h2
    cases f2 with
    | zero =>
      have hx : x = 0 := by omega
      subst hx
      rfl
    | succ f2 =>
      simp only [onesRunsFuel]
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp
      · have hne : x ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        rw [ih f2 (x / 2) (by omega) (by omega)]

theorem onesRuns_zero : onesRuns 0 = 0 := rfl

theorem onesRuns_step (x : Nat) (hx : 0 < x) :
    onesRuns x = onesRuns (x / 2) + (if x % 2 = 1 ∧ (x / 2) % 2 = 0 then 1 else 0) := by
  unfold onesRuns
  cases h : x with
  | zero => omega
  | succ f =>
    simp only [onesRunsFuel, Nat.succ_ne_zero, ↓reduceIte]
    rw [onesRunsFuel_stable f ((f + 1) / 2) ((f + 1) / 2) (by omega) (by omega)]

/-- Sum of `onesRuns (iterSyracuse i x)` over `i < o`. -/
def sumOnesRuns (o x : Nat) : Nat :=
  sumBelow (fun i => onesRuns (iterSyracuse i x)) o

private theorem popcount_two_pow_sub_one (L : Nat) : popcount (2 ^ L - 1) = L := by
  induction L with
  | zero => simp [popcount_zero]
  | succ L ih =>
    have hpow : 1 ≤ 2 ^ L := one_le_pow_pos 2 L (by omega)
    have hpos : 0 < 2 ^ (L + 1) - 1 := by rw [Nat.pow_succ]; omega
    rw [popcount_step (2 ^ (L + 1) - 1) hpos]
    have hd : (2 ^ (L + 1) - 1) / 2 = 2 ^ L - 1 := by rw [Nat.pow_succ]; omega
    have hm : (2 ^ (L + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
    rw [hd, hm, ih]

private theorem popcount_two_pow_add_lt (k u : Nat) (hu : u < 2 ^ k) :
    popcount (2 ^ k + u) = 1 + popcount u := by
  induction k generalizing u with
  | zero =>
    have hu0 : u = 0 := by simp at hu; omega
    subst hu0
    simp [popcount_zero, popcount_one]
  | succ k ih =>
    have hpow_pos : 1 ≤ 2 ^ k := one_le_pow_pos 2 k (by omega)
    have hpos : 0 < 2 ^ (k + 1) + u := by rw [Nat.pow_succ]; omega
    rw [popcount_step (2 ^ (k + 1) + u) hpos]
    have hd : (2 ^ (k + 1) + u) / 2 = 2 ^ k + u / 2 := by rw [Nat.pow_succ]; omega
    have hm : (2 ^ (k + 1) + u) % 2 = u % 2 := by rw [Nat.pow_succ]; omega
    have hu_div : u / 2 < 2 ^ k := by rw [Nat.pow_succ] at hu; omega
    rw [hd, hm, ih (u / 2) hu_div]
    rcases Nat.eq_zero_or_pos u with rfl | hu_pos
    · simp [popcount_zero]
    · rw [popcount_step u hu_pos]
      omega

/-- Run-Block `×3` Zero-Gain Theorem: multiplying any contiguous `1`-block `2^L - 1` (`L ≥ 2`)
    by `3` preserves its Hamming weight (`s₂(3(2^L - 1)) = L = s₂(2^L - 1)`). -/
theorem popcount_mul3_ones_block (L : Nat) (hL : 2 ≤ L) :
    popcount (3 * (2 ^ L - 1)) = L ∧ popcount (2 ^ L - 1) = L := by
  refine ⟨?_, popcount_two_pow_sub_one L⟩
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  have hpowm : 1 ≤ 2 ^ m := one_le_pow_pos 2 m (by omega)
  have heq : 3 * (2 ^ (m + 2) - 1) = 2 ^ (m + 3) + (4 * (2 ^ m - 1) + 1) := by
    have h2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    have h3 : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [Nat.pow_succ, h2]; omega
    omega
  have hlt : 4 * (2 ^ m - 1) + 1 < 2 ^ (m + 3) := by
    have h2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    have h3 : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [Nat.pow_succ, h2]; omega
    omega
  rw [heq, popcount_two_pow_add_lt (m + 3) (4 * (2 ^ m - 1) + 1) hlt]
  have hrem_pos : 0 < 4 * (2 ^ m - 1) + 1 := by omega
  rw [popcount_step (4 * (2 ^ m - 1) + 1) hrem_pos]
  have hd : (4 * (2 ^ m - 1) + 1) / 2 = 2 * (2 ^ m - 1) := by omega
  have hm : (4 * (2 ^ m - 1) + 1) % 2 = 1 := by omega
  rw [hd, hm, popcount_mul_two, popcount_two_pow_sub_one m]
  omega

private theorem popcount_add_eq_f2Add_plus_two_f2And_aux :
    ∀ (S a b : Nat), a + b ≤ S →
      popcount a + popcount b = popcount (f2Add a b) + 2 * popcount (f2And a b) := by
  intro S
  induction S with
  | zero =>
    intro a b hle
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp [f2Add_zero_left, f2And_zero_left, popcount_zero]
  | succ S ih =>
    intro a b hle
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [f2Add_zero_left, f2And_zero_left, popcount_zero]
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [f2Add_zero_right, f2And_zero_right, popcount_zero]
      · have hpa := popcount_step a ha
        have hpb := popcount_step b hb
        have hih := ih (a / 2) (b / 2) (by omega)
        have hfadd_div : f2Add a b / 2 = f2Add (a / 2) (b / 2) := f2Add_div_two a b
        have hfadd_mod : f2Add a b % 2 = (a + b) % 2 := f2Add_mod_two a b
        have hfand := f2And_step a b ha hb
        have hpfadd : popcount (f2Add a b) = popcount (f2Add (a / 2) (b / 2)) + (a + b) % 2 := by
          rcases Nat.eq_zero_or_pos (f2Add a b) with h0 | hpos
          · rw [h0, popcount_zero]
            have hf0 : f2Add (a / 2) (b / 2) = 0 := by rw [← hfadd_div, h0]
            have hm0 : (a + b) % 2 = 0 := by rw [← hfadd_mod, h0]
            rw [hf0, popcount_zero, hm0]
          · rw [popcount_step (f2Add a b) hpos, hfadd_div, hfadd_mod]
        have hpfand : popcount (f2And a b) = popcount (f2And (a / 2) (b / 2)) + (a % 2) * (b % 2) := by
          rw [hfand]
          rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
          · have hbit : a % 2 * (b % 2) = 0 := by rw [ha0, Nat.zero_mul]
            rw [hbit, Nat.add_zero, popcount_mul_two]; omega
          · have hbit : a % 2 * (b % 2) = 0 := by rw [ha0, Nat.zero_mul]
            rw [hbit, Nat.add_zero, popcount_mul_two]; omega
          · have hbit : a % 2 * (b % 2) = 0 := by rw [hb0, Nat.mul_zero]
            rw [hbit, Nat.add_zero, popcount_mul_two]; omega
          · have hbit : a % 2 * (b % 2) = 1 := by rw [ha1, hb1]
            have hpos : 0 < 2 * f2And (a / 2) (b / 2) + 1 := by omega
            rw [hbit, popcount_step _ hpos]
            have hd : (2 * f2And (a / 2) (b / 2) + 1) / 2 = f2And (a / 2) (b / 2) := by omega
            have hm : (2 * f2And (a / 2) (b / 2) + 1) % 2 = 1 := by omega
            rw [hd, hm]
        have hbit : a % 2 + b % 2 = (a + b) % 2 + 2 * ((a % 2) * (b % 2)) := by
          rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
          · rw [ha0, hb0, Nat.zero_mul]; omega
          · rw [ha0, hb1, Nat.zero_mul]; omega
          · rw [ha1, hb0, Nat.mul_zero]; omega
          · rw [ha1, hb1]; omega
        calc
          popcount a + popcount b
              = (popcount (a / 2) + popcount (b / 2)) + (a % 2 + b % 2) := by
                  rw [hpa, hpb]; omega
          _ = (popcount (f2Add (a / 2) (b / 2)) + 2 * popcount (f2And (a / 2) (b / 2))) +
                ((a + b) % 2 + 2 * ((a % 2) * (b % 2))) := by
                  rw [hih, hbit]
          _ = (popcount (f2Add (a / 2) (b / 2)) + (a + b) % 2) +
                2 * (popcount (f2And (a / 2) (b / 2)) + (a % 2) * (b % 2)) := by
                  rw [Nat.mul_add]; omega
          _ = popcount (f2Add a b) + 2 * popcount (f2And a b) := by
                  rw [← hpfadd, ← hpfand]

/-- Carry decomposition identity: every binary carry count decomposes into direct bit overlaps
    `s₂(a & b)` plus cascade carries from `(a ⊕ b) + 2(a & b)`. -/
theorem addCarries_eq_f2And_plus_carry (a b : Nat) :
    addCarries a b = popcount (f2And a b) + addCarries (f2Add a b) (2 * f2And a b) := by
  have hk1 := kummer_popcount_add_carries a b
  have hk2 := kummer_popcount_add_carries (f2Add a b) (2 * f2And a b)
  have hsum := add_eq_f2Add_add_two_mul_f2And a b
  have hp := popcount_add_eq_f2Add_plus_two_f2And_aux (a + b) a b (Nat.le_refl _)
  rw [← hsum, popcount_mul_two] at hk2
  omega

private theorem popcount_shift_and_add_onesRuns (x : Nat) :
    popcount x = popcount (f2And x (x / 2)) + onesRuns x := by
  refine Nat.strongRecOn
    (motive := fun z => popcount z = popcount (f2And z (z / 2)) + onesRuns z) x ?_
  intro z ih
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · rfl
  · rcases Nat.eq_zero_or_pos (z / 2) with hz2 | hz2_pos
    · have hz1 : z = 1 := by omega
      subst hz1
      decide
    · have hpz := popcount_step z hz
      have hrz := onesRuns_step z hz
      have hfa := f2And_step z (z / 2) hz hz2_pos
      have ih' := ih (z / 2) (by omega)
      rcases Nat.mod_two_eq_zero_or_one z with hzmod | hzmod
      · have hbit : (z % 2) * ((z / 2) % 2) = 0 := by rw [hzmod, Nat.zero_mul]
        have hr_if : (if z % 2 = 1 ∧ (z / 2) % 2 = 0 then 1 else 0) = 0 := by
          split <;> omega
        have hpa : popcount (f2And z (z / 2)) = popcount (f2And (z / 2) ((z / 2) / 2)) := by
          rw [hfa, hbit, Nat.add_zero, popcount_mul_two]
        omega
      · rcases Nat.mod_two_eq_zero_or_one (z / 2) with hz2mod | hz2mod
        · have hbit : (z % 2) * ((z / 2) % 2) = 0 := by rw [hz2mod, Nat.mul_zero]
          have hr_if : (if z % 2 = 1 ∧ (z / 2) % 2 = 0 then 1 else 0) = 1 := by
            split <;> omega
          have hpa : popcount (f2And z (z / 2)) = popcount (f2And (z / 2) ((z / 2) / 2)) := by
            rw [hfa, hbit, Nat.add_zero, popcount_mul_two]
          omega
        · have hbit : (z % 2) * ((z / 2) % 2) = 1 := by rw [hzmod, hz2mod]
          have hr_if : (if z % 2 = 1 ∧ (z / 2) % 2 = 0 then 1 else 0) = 0 := by
            split <;> omega
          have hpos : 0 < 2 * f2And (z / 2) ((z / 2) / 2) + 1 := by omega
          have hp_and : popcount (f2And z (z / 2)) =
              popcount (f2And (z / 2) ((z / 2) / 2)) + 1 := by
            rw [hfa, hbit, popcount_step _ hpos]
            have hd : (2 * f2And (z / 2) ((z / 2) / 2) + 1) / 2 = f2And (z / 2) ((z / 2) / 2) := by omega
            have hm : (2 * f2And (z / 2) ((z / 2) / 2) + 1) % 2 = 1 := by omega
            rw [hd, hm]
          omega

/-- Exact identity relating bit adjacency `(2x & x)` to Hamming weight minus run count. -/
theorem popcount_eq_f2And_shift_add_onesRuns (x : Nat) :
    popcount x = popcount (f2And (2 * x) x) + onesRuns x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rfl
  · have hfa := f2And_step (2 * x) x (by omega) hx
    have hdiv : (2 * x) / 2 = x := by omega
    have hbit : ((2 * x) % 2) * (x % 2) = 0 := by
      have hm : (2 * x) % 2 = 0 := by omega
      rw [hm, Nat.zero_mul]
    rw [hdiv, hbit, Nat.add_zero] at hfa
    rw [hfa, popcount_mul_two]
    exact popcount_shift_and_add_onesRuns x

/-- Universal `×3` Hamming-weight bound: every integer `x` satisfies
    `s₂(3x) ≤ s₂(x) + onesRuns(x)`. -/
theorem popcount_mul3_le_add_onesRuns (x : Nat) :
    popcount (3 * x) ≤ popcount x + onesRuns x := by
  have hk := kummer_popcount_add_carries (2 * x) x
  have h3 : 2 * x + x = 3 * x := by omega
  rw [h3, popcount_mul_two] at hk
  have hcar := addCarries_eq_f2And_plus_carry (2 * x) x
  have hpop := popcount_eq_f2And_shift_add_onesRuns x
  omega

private theorem oddSteps_add (a b n : Nat) :
    oddSteps (a + b) n = oddSteps a n + oddSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [oddSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [oddSteps]
    rw [iterCollatz_add]
    split <;> omega

private theorem evenSteps_add (a b n : Nat) :
    evenSteps (a + b) n = evenSteps a n + evenSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [evenSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [evenSteps]
    rw [iterCollatz_add]
    split <;> omega

private theorem sumBelow_shift (f : Nat → Nat) (o : Nat) :
    sumBelow f (o + 1) = f 0 + sumBelow (fun i => f (i + 1)) o := by
  induction o with
  | zero => simp [sumBelow]
  | succ o ih =>
    calc
      sumBelow f (o + 1 + 1) = sumBelow f (o + 1) + f (o + 1) := rfl
      _ = (f 0 + sumBelow (fun i => f (i + 1)) o) + f (o + 1) := by rw [ih]
      _ = f 0 + (sumBelow (fun i => f (i + 1)) o + f (o + 1)) := Nat.add_assoc _ _ _
      _ = f 0 + sumBelow (fun i => f (i + 1)) (o + 1) := rfl

private theorem sumSyracuseVal_succ (o x : Nat) :
    sumSyracuseVal (o + 1) x = syracuseVal x + sumSyracuseVal o (syracuseStep x) := by
  unfold sumSyracuseVal
  rw [sumBelow_shift]
  rfl

private theorem iterCollatz_prefix_halving (x v i : Nat) (hx : x % 2 = 1)
    (hv : 2 ^ v * syracuseStep x = 3 * x + 1) (hi : i ≤ v) :
    iterCollatz (1 + i) x = 2 ^ (v - i) * syracuseStep x ∧
    oddSteps (1 + i) x = 1 ∧
    evenSteps (1 + i) x = i := by
  induction i with
  | zero =>
    have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
    have hxne : x % 2 ≠ 0 := by omega
    refine ⟨?_, ?_, ?_⟩
    · calc
        iterCollatz 1 x = collatzStep x := rfl
        _ = 3 * x + 1 := h1
        _ = 2 ^ v * syracuseStep x := hv.symm
        _ = 2 ^ (v - 0) * syracuseStep x := rfl
    · change (if (iterCollatz 0 x) % 2 = 0 then 0 else 1) = 1
      have h0 : iterCollatz 0 x = x := rfl
      rw [h0]; split <;> omega
    · change (if (iterCollatz 0 x) % 2 = 0 then 1 else 0) = 0
      have h0 : iterCollatz 0 x = x := rfl
      rw [h0]; split <;> omega
  | succ i ih =>
    obtain ⟨hiter_i, hodd_i, heven_i⟩ := ih (by omega)
    have hsplit : 1 + (i + 1) = (1 + i) + 1 := by omega
    have hsub : v - i = (v - (i + 1)) + 1 := by omega
    have hev_cur : (iterCollatz (1 + i) x) % 2 = 0 := by
      rw [hiter_i, hsub, Nat.pow_succ, Nat.mul_right_comm _ 2 _]
      omega
    have hc_cur : collatzStep (iterCollatz (1 + i) x) = iterCollatz (1 + i) x / 2 := by
      unfold collatzStep; split <;> omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hsplit, iterCollatz_add]
      change collatzStep (iterCollatz (1 + i) x) = _
      rw [hc_cur, hiter_i, hsub, Nat.pow_succ, Nat.mul_right_comm _ 2 _]
      omega
    · rw [hsplit, oddSteps_add, hodd_i]
      have h1_odd : oddSteps 1 (iterCollatz (1 + i) x) = 0 := by
        change (if (iterCollatz 0 (iterCollatz (1 + i) x)) % 2 = 0 then 0 else 1) = 0
        have h0 : iterCollatz 0 (iterCollatz (1 + i) x) = iterCollatz (1 + i) x := rfl
        rw [h0]; split <;> omega
      rw [h1_odd]
    · rw [hsplit, evenSteps_add, heven_i]
      have h1_ev : evenSteps 1 (iterCollatz (1 + i) x) = 1 := by
        change (if (iterCollatz 0 (iterCollatz (1 + i) x)) % 2 = 0 then 1 else 0) = 1
        have h0 : iterCollatz 0 (iterCollatz (1 + i) x) = iterCollatz (1 + i) x := rfl
        rw [h0]; split <;> omega
      rw [h1_ev]

private theorem iterCollatz_odd_eq_iterSyracuse :
    ∀ (k x : Nat), x % 2 = 1 → (iterCollatz k x) % 2 = 1 →
      iterSyracuse (oddSteps k x) x = iterCollatz k x ∧
      sumSyracuseVal (oddSteps k x) x = evenSteps k x := by
  intro k
  refine Nat.strongRecOn (motive := fun k => ∀ x, x % 2 = 1 → (iterCollatz k x) % 2 = 1 →
      iterSyracuse (oddSteps k x) x = iterCollatz k x ∧
      sumSyracuseVal (oddSteps k x) x = evenSteps k x) k ?_
  intro k ih x hxodd hkodd
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [oddSteps, evenSteps, iterSyracuse, iterCollatz, sumSyracuseVal, sumBelow]
  · let v := syracuseVal x
    have hv_mul : 2 ^ v * syracuseStep x = 3 * x + 1 :=
      two_pow_val2_mul_oddPart (3 * x + 1) (by omega)
    have hv_pos : 1 ≤ v := by
      by_cases hv0 : v = 0
      · have h20 : 2 ^ 0 = 1 := rfl
        have hsy_odd := syracuseStep_odd x
        rw [hv0, h20, Nat.one_mul] at hv_mul
        omega
      · omega
    have hnot_short : ¬ k < 1 + v := by
      intro hlt
      let i := k - 1
      have hi : 1 + i = k := by omega
      obtain ⟨hiter_i, _, _⟩ := iterCollatz_prefix_halving x v i hxodd hv_mul (by omega)
      rw [← hi, hiter_i] at hkodd
      have hsub_pos : 1 ≤ v - i := by omega
      have hsub_split : v - i = (v - i - 1) + 1 := by omega
      rw [hsub_split, Nat.pow_succ, Nat.mul_right_comm _ 2 _] at hkodd
      omega
    have hk_ge : 1 + v ≤ k := by omega
    let k' := k - (1 + v)
    have hsplit : k = (1 + v) + k' := by omega
    obtain ⟨hiter_v, hodd_v, heven_v⟩ :=
      iterCollatz_prefix_halving x v v hxodd hv_mul (Nat.le_refl v)
    have hsub0 : v - v = 0 := by omega
    rw [hsub0, Nat.pow_zero, Nat.one_mul] at hiter_v
    have hk'_lt : k' < k := by omega
    have hk'_odd : (iterCollatz k' (syracuseStep x)) % 2 = 1 := by
      rw [← hiter_v, ← iterCollatz_add, ← hsplit]
      exact hkodd
    obtain ⟨ih1, ih2⟩ := ih k' hk'_lt (syracuseStep x) (syracuseStep_odd x) hk'_odd
    rw [hsplit, oddSteps_add, evenSteps_add, hiter_v, hodd_v, heven_v]
    refine ⟨?_, ?_⟩
    · rw [iterSyracuse_add 1 (oddSteps k' (syracuseStep x)) x]
      change iterSyracuse (oddSteps k' (syracuseStep x)) (syracuseStep x) = _
      rw [ih1, ← hiter_v, ← iterCollatz_add]
    · rw [Nat.add_comm 1, sumSyracuseVal_succ, ih2]

private theorem exists_odd_iterate_in_cycle (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) :
    ∃ a, a < p ∧ (iterCollatz a n) % 2 = 1 := by
  have hodd := cycle_has_odd_step n p hn hp hcyc
  have aux : ∀ k, 1 ≤ oddSteps k n → ∃ a, a < k ∧ (iterCollatz a n) % 2 = 1 := by
    intro k
    induction k with
    | zero => intro hm; simp [oddSteps] at hm
    | succ k ih =>
      intro hm
      simp only [oddSteps] at hm
      rcases Nat.mod_two_eq_zero_or_one (iterCollatz k n) with hpar | hpar
      · have hk : 1 ≤ oddSteps k n := by
          split at hm <;> omega
        obtain ⟨a, ha_lt, ha_odd⟩ := ih hk
        exact ⟨a, by omega, ha_odd⟩
      · exact ⟨k, by omega, hpar⟩
  exact aux p hodd

private theorem sumPopcountMul3_le_sum_add_sumOnesRuns (o x : Nat) :
    sumPopcountMul3 o x ≤ sumPopcountSyracuse o x + sumOnesRuns o x := by
  induction o with
  | zero => simp [sumPopcountMul3, sumPopcountSyracuse, sumOnesRuns, sumBelow]
  | succ o ih =>
    have hstep := popcount_mul3_le_add_onesRuns (iterSyracuse o x)
    simp only [sumPopcountMul3, sumPopcountSyracuse, sumOnesRuns, sumBelow] at ih ⊢
    omega

set_option exponentiation.threshold 4096 in
private theorem conv_665_1054_lt : 2 ^ 1054 < 3 ^ 665 := by
  decide

/-- Global Cycle Carry-Deficit & Isolated-Bit Expansion Bound:
    every nontrivial Collatz cycle `(n, p)` rotates to an odd cycle vertex `x` closing an
    exact `o`-step Syracuse cycle (`o = oddSteps p n`, `e = evenSteps p n`) that obeys
    `∑ s₂(3 x_i) + o = ∑ s₂(x_i) + e` and forces `389 * o + 1 ≤ 665 * ∑ onesRuns(x_i)`. -/
theorem nontrivial_cycle_carry_and_runs_bound (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (_hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 1 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      sumPopcountMul3 (oddSteps p n) x + oddSteps p n =
        sumPopcountSyracuse (oddSteps p n) x + evenSteps p n ∧
      evenSteps p n ≤ oddSteps p n + sumOnesRuns (oddSteps p n) x ∧
      389 * oddSteps p n + 1 ≤ 665 * sumOnesRuns (oddSteps p n) x := by
  obtain ⟨a, _, hxodd⟩ := exists_odd_iterate_in_cycle n p hn hp hcyc
  let x := iterCollatz a n
  have hxpos : 1 ≤ x := iterCollatz_pos a n hn
  have hcyc_x : iterCollatz p x = x := by
    calc
      iterCollatz p (iterCollatz a n) = iterCollatz (a + p) n := (iterCollatz_add a p n).symm
      _ = iterCollatz (p + a) n := by rw [Nat.add_comm]
      _ = iterCollatz a (iterCollatz p n) := iterCollatz_add p a n
      _ = iterCollatz a n := by rw [hcyc]
  have hodd_x : oddSteps p x = oddSteps p n := by
    have h1 : oddSteps (a + p) n = oddSteps a n + oddSteps p x := oddSteps_add a p n
    have h2 : oddSteps (p + a) n = oddSteps p n + oddSteps a (iterCollatz p n) := oddSteps_add p a n
    rw [Nat.add_comm a p] at h1
    rw [hcyc] at h2
    omega
  have heven_x : evenSteps p x = evenSteps p n := by
    have h1 : evenSteps (a + p) n = evenSteps a n + evenSteps p x := evenSteps_add a p n
    have h2 : evenSteps (p + a) n = evenSteps p n + evenSteps a (iterCollatz p n) := evenSteps_add p a n
    rw [Nat.add_comm a p] at h1
    rw [hcyc] at h2
    omega
  have hpx_odd : (iterCollatz p x) % 2 = 1 := by rw [hcyc_x]; exact hxodd
  obtain ⟨hsy_eq, hval_eq⟩ := iterCollatz_odd_eq_iterSyracuse p x hxodd hpx_odd
  rw [hcyc_x, hodd_x] at hsy_eq
  rw [hodd_x, heven_x] at hval_eq
  have hexp := syracuse_cycle_mul3_expansion_eq (oddSteps p n) x hsy_eq
  rw [hval_eq] at hexp
  have hruns := sumPopcountMul3_le_sum_add_sumOnesRuns (oddSteps p n) x
  have he_le : evenSteps p n ≤ oddSteps p n + sumOnesRuns (oddSteps p n) x := by omega
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hratio : 3 ^ oddSteps p n < 2 ^ evenSteps p n :=
    cycle_ratio_bound n p hn hp hcyc
  have hgap : 1054 * oddSteps p n + 1 ≤ 665 * evenSteps p n :=
    stern_brocot_lower_conv_step 665 1054 (oddSteps p n) (evenSteps p n)
      hodd_pos conv_665_1054_lt hratio
  refine ⟨x, hxodd, hxpos, hsy_eq, hval_eq, hexp, he_le, ?_⟩
  omega

end CollatzLean

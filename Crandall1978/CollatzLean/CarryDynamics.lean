import CollatzLean.FunctionField
import CollatzLean.NegativeCycles
import CollatzLean.ModThreeMarkov

namespace CollatzLean

/-!
# Phase 8: Binary Carry Dynamics, Kummer Conservation, and the `𝔽₂[t]`-to-`ℤ` Frontier

Every natural-number addition splits canonically into **carry-free `𝔽₂[t]` polynomial addition**
(`f2Add`) plus a **shifted bitwise carry word** (`2 * f2And`):
`a + b = f2Add a b + 2 * f2And a b`.

Consequently, an odd Collatz step on `ℤ` is literally the already-solved `𝔽₂[t]` step
(`polyCollatzStep` from `FunctionField.lean`) perturbed by binary carries (`collatzOddCarry`),
while total bit-weight dynamics obey **Kummer's Binary Carry Conservation Law**:
`popcount (a + b) + addCarries a b = popcount a + popcount b`.

This exact identity explains why `+1` triggers trailing-ones carry avalanches that collapse
Hamming weight, whereas flipping `+1` to `-1` leaves `addCarries (3n - 1) 1 = 0` and permits
trapped integer cycles (`5` and `17` in `NegativeCycles.lean`).
-/

private def f2AndFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    if a = 0 || b = 0 then 0
    else 2 * f2AndFuel fuel (a / 2) (b / 2) + (a % 2) * (b % 2)

/-- Bitwise AND on canonical binary encodings in `Nat` (fuel-reducible in the kernel). -/
def f2And (a b : Nat) : Nat :=
  f2AndFuel (a + b) a b

private theorem f2AndFuel_stable :
    ∀ (f1 f2 a b : Nat), a + b ≤ f1 → a + b ≤ f2 →
      f2AndFuel f1 a b = f2AndFuel f2 a b := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 a b h1 _
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    cases f2 <;> rfl
  | succ f1 ih =>
    intro f2 a b h1 h2
    cases f2 with
    | zero =>
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      rfl
    | succ f2 =>
      simp only [f2AndFuel]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp
        · have hcond : (a = 0 || b = 0) = false := by
            cases a with | zero => omega | succ _ => cases b with | zero => omega | succ _ => rfl
          rw [hcond]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih f2 (a / 2) (b / 2) (by omega) (by omega)]

theorem f2And_zero_left (b : Nat) : f2And 0 b = 0 := by
  unfold f2And
  cases b <;> rfl

theorem f2And_zero_right (a : Nat) : f2And a 0 = 0 := by
  unfold f2And
  cases a with
  | zero => rfl
  | succ _ => simp [f2AndFuel]

theorem f2And_step (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    f2And a b = 2 * f2And (a / 2) (b / 2) + (a % 2) * (b % 2) := by
  unfold f2And
  cases hsum : a + b with
  | zero => omega
  | succ f =>
    simp only [f2AndFuel]
    have hcond : (a = 0 || b = 0) = false := by
      cases a with | zero => omega | succ _ => cases b with | zero => omega | succ _ => rfl
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [f2AndFuel_stable f (a / 2 + b / 2) (a / 2) (b / 2) (by omega) (by omega)]

private theorem bit_add_eq_xor_add_carry (x y : Nat) (hx : x < 2) (hy : y < 2) :
    x + y = (x + y) % 2 + 2 * (x * y) := by
  match x, y with
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 1, 0 => rfl
  | 1, 1 => rfl
  | _ + 2, _ => omega
  | _, _ + 2 => omega

private theorem add_eq_f2Add_aux :
    ∀ (S a b : Nat), a + b ≤ S → a + b = f2Add a b + 2 * f2And a b := by
  intro S
  induction S with
  | zero =>
    intro a b hle
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp [f2Add_zero_left, f2And_zero_left]
  | succ S ih =>
    intro a b hle
    cases a with
    | zero => simp [f2Add_zero_left, f2And_zero_left]
    | succ a' =>
      cases b with
      | zero => simp [f2Add_zero_right, f2And_zero_right]
      | succ b' =>
        have h1 : f2Add (a' + 1) (b' + 1) =
            2 * f2Add ((a' + 1) / 2) ((b' + 1) / 2) + ((a' + 1) + (b' + 1)) % 2 := by
          rw [f2Add]
          simp
        have h2 := f2And_step (a' + 1) (b' + 1) (by omega) (by omega)
        have hih := ih ((a' + 1) / 2) ((b' + 1) / 2) (by omega)
        have hbit := bit_add_eq_xor_add_carry ((a' + 1) % 2) ((b' + 1) % 2) (by omega) (by omega)
        have hmod : (((a' + 1) % 2) + ((b' + 1) % 2)) % 2 = ((a' + 1) + (b' + 1)) % 2 := by omega
        rw [hmod] at hbit
        rw [h1, h2]
        omega

/-- Fundamental `𝔽₂[t]`-to-`ℤ` Addition Identity:
    every integer sum splits into carry-free `𝔽₂[t]` addition (`f2Add`) plus twice the bitwise AND (`f2And`). -/
theorem add_eq_f2Add_add_two_mul_f2And (a b : Nat) :
    a + b = f2Add a b + 2 * f2And a b :=
  add_eq_f2Add_aux (a + b) a b (Nat.le_refl _)

/-- Total binary carry perturbation separating the integer odd step `3n + 1`
    from the carry-free `𝔽₂[t]` polynomial step `(t + 1)P + 1`. -/
def collatzOddCarry (n : Nat) : Nat :=
  2 * f2And (2 * n) n + 2 * f2And (f2Add (2 * n) n) 1

/-- Exact perturbation decomposition of `3n + 1` over `𝔽₂[t]`. -/
theorem three_mul_add_one_eq_poly_add_carry (n : Nat) :
    3 * n + 1 = f2Add (f2Add (2 * n) n) 1 + collatzOddCarry n := by
  have h1 := add_eq_f2Add_add_two_mul_f2And (2 * n) n
  have h2 := add_eq_f2Add_add_two_mul_f2And (f2Add (2 * n) n) 1
  unfold collatzOddCarry
  omega

/-- For every odd `n`, the integer Collatz map equals the `𝔽₂[t]` Collatz map plus `collatzOddCarry n`. -/
theorem collatzStep_eq_poly_plus_carry (n : Nat) (hodd : n % 2 = 1) :
    collatzStep n = polyCollatzStep n + collatzOddCarry n := by
  have hne : n % 2 ≠ 0 := by omega
  have hc : collatzStep n = 3 * n + 1 := by
    unfold collatzStep; simp [hne]
  have hp : polyCollatzStep n = f2Add (f2Add (2 * n) n) 1 := by
    unfold polyCollatzStep; simp [hne]
  rw [hc, hp]
  exact three_mul_add_one_eq_poly_add_carry n

/-- On every odd integer, the carry perturbation between `3n + 1` and `polyCollatzStep n` is strictly positive (`≥ 2`). -/
theorem collatzOddCarry_pos_of_odd (n : Nat) (hodd : n % 2 = 1) :
    2 ≤ collatzOddCarry n := by
  have hmod : (f2Add (2 * n) n) % 2 = 1 := by
    rw [f2Add_mod_two]
    omega
  have hpos : 0 < f2Add (2 * n) n := by omega
  have hand : f2And (f2Add (2 * n) n) 1 = 1 := by
    rw [f2And_step (f2Add (2 * n) n) 1 hpos (by omega)]
    have h12 : 1 / 2 = 0 := rfl
    have h1m : 1 % 2 = 1 := rfl
    rw [h12, f2And_zero_right, hmod, h1m]
  unfold collatzOddCarry
  rw [hand]
  omega

private def popcountFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else popcountFuel fuel (n / 2) + n % 2

/-- Binary Hamming weight `s₂(n)` (number of `1`-bits in the binary expansion of `n`). -/
def popcount (n : Nat) : Nat :=
  popcountFuel n n

private theorem popcountFuel_stable :
    ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 → popcountFuel f1 n = popcountFuel f2 n := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n h1 _
    have hn : n = 0 := by omega
    subst hn
    cases f2 <;> rfl
  | succ f1 ih =>
    intro f2 n h1 h2
    cases f2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      rfl
    | succ f2 =>
      simp only [popcountFuel]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hne : n ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        rw [ih f2 (n / 2) (by omega) (by omega)]

theorem popcount_zero : popcount 0 = 0 := rfl

theorem popcount_one : popcount 1 = 1 := by
  decide

theorem popcount_step (n : Nat) (hn : 0 < n) :
    popcount n = popcount (n / 2) + n % 2 := by
  unfold popcount
  cases h : n with
  | zero => omega
  | succ f =>
    simp only [popcountFuel, Nat.succ_ne_zero, ↓reduceIte]
    rw [popcountFuel_stable f ((f + 1) / 2) ((f + 1) / 2) (by omega) (by omega)]

theorem popcount_mul_two (n : Nat) : popcount (2 * n) = popcount n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [popcount_zero]
  · rw [popcount_step (2 * n) (by omega)]
    have hd : (2 * n) / 2 = n := by omega
    have hm : (2 * n) % 2 = 0 := by omega
    rw [hd, hm]
    omega

theorem popcount_mul_two_pow (k n : Nat) : popcount (2 ^ k * n) = popcount n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, popcount_mul_two, ih]

/-- Halving Invariance of Hamming Weight: stripping all trailing zeros leaves `popcount` invariant. -/
theorem popcount_oddPart (n : Nat) : popcount (oddPart n) = popcount n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz : oddPart 0 = 0 := by rw [oddPart]; simp
    rw [hz]
  · obtain ⟨a, ha⟩ := oddPart_pow_two_mul n hn
    calc
      popcount (oddPart n) = popcount (2 ^ a * oddPart n) := (popcount_mul_two_pow a (oddPart n)).symm
      _ = popcount n := by rw [ha]

private def addCarriesFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    if a = 0 || b = 0 then 0
    else
      let c := (a % 2 + b % 2) / 2
      c + addCarriesFuel fuel (a / 2) (b / 2) + addCarriesFuel fuel (a / 2 + b / 2) c

/-- Total number of binary carry propagations generated when adding `a + b` in base `2`. -/
def addCarries (a b : Nat) : Nat :=
  addCarriesFuel (a + b) a b

private theorem addCarriesFuel_stable :
    ∀ (f1 f2 a b : Nat), a + b ≤ f1 → a + b ≤ f2 →
      addCarriesFuel f1 a b = addCarriesFuel f2 a b := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 a b h1 _
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    cases f2 <;> rfl
  | succ f1 ih =>
    intro f2 a b h1 h2
    cases f2 with
    | zero =>
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      rfl
    | succ f2 =>
      simp only [addCarriesFuel]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp
        · have hcond : (a = 0 || b = 0) = false := by
            cases a with | zero => omega | succ _ => cases b with | zero => omega | succ _ => rfl
          rw [hcond]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih f2 (a / 2) (b / 2) (by omega) (by omega),
              ih f2 (a / 2 + b / 2) ((a % 2 + b % 2) / 2) (by omega) (by omega)]

theorem addCarries_zero_left (b : Nat) : addCarries 0 b = 0 := by
  unfold addCarries
  cases b <;> rfl

theorem addCarries_zero_right (a : Nat) : addCarries a 0 = 0 := by
  unfold addCarries
  cases a with
  | zero => rfl
  | succ _ => simp [addCarriesFuel]

theorem addCarries_step (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    addCarries a b =
      (a % 2 + b % 2) / 2 +
      addCarries (a / 2) (b / 2) +
      addCarries (a / 2 + b / 2) ((a % 2 + b % 2) / 2) := by
  unfold addCarries
  cases hsum : a + b with
  | zero => omega
  | succ f =>
    simp only [addCarriesFuel]
    have hcond : (a = 0 || b = 0) = false := by
      cases a with | zero => omega | succ _ => cases b with | zero => omega | succ _ => rfl
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [addCarriesFuel_stable f (a / 2 + b / 2) (a / 2) (b / 2) (by omega) (by omega),
        addCarriesFuel_stable f ((a / 2 + b / 2) + (a % 2 + b % 2) / 2)
          (a / 2 + b / 2) ((a % 2 + b % 2) / 2) (by omega) (by omega)]

private theorem popcount_bit (c : Nat) (hc : c < 2) : popcount c = c := by
  match c with
  | 0 => exact popcount_zero
  | 1 => exact popcount_one
  | _ + 2 => omega

private theorem kummer_aux :
    ∀ (S a b : Nat), a + b ≤ S →
      popcount (a + b) + addCarries a b = popcount a + popcount b := by
  intro S
  induction S with
  | zero =>
    intro a b hle
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp [popcount_zero, addCarries_zero_left]
  | succ S ih =>
    intro a b hle
    cases a with
    | zero =>
      rw [Nat.zero_add, addCarries_zero_left, popcount_zero]
      omega
    | succ a' =>
      cases b with
      | zero =>
        rw [Nat.add_zero, addCarries_zero_right, popcount_zero]
      | succ b' =>
        have ha_pos : 0 < a' + 1 := by omega
        have hb_pos : 0 < b' + 1 := by omega
        have hab_pos : 0 < (a' + 1) + (b' + 1) := by omega
        have hc_lt : ((a' + 1) % 2 + (b' + 1) % 2) / 2 < 2 := by omega
        have hsum_div :
            ((a' + 1) + (b' + 1)) / 2 =
              (a' + 1) / 2 + (b' + 1) / 2 + ((a' + 1) % 2 + (b' + 1) % 2) / 2 := by
          omega
        have hpAB := popcount_step ((a' + 1) + (b' + 1)) hab_pos
        rw [hsum_div] at hpAB
        have hpA := popcount_step (a' + 1) ha_pos
        have hpB := popcount_step (b' + 1) hb_pos
        have hcar := addCarries_step (a' + 1) (b' + 1) ha_pos hb_pos
        have ih1 := ih ((a' + 1) / 2 + (b' + 1) / 2)
          (((a' + 1) % 2 + (b' + 1) % 2) / 2) (by omega)
        have ih2 := ih ((a' + 1) / 2) ((b' + 1) / 2) (by omega)
        rw [popcount_bit _ hc_lt] at ih1
        omega

/-- Kummer's Base-2 Binary Carry Theorem:
    the Hamming weight lost in addition equals the exact number of binary carry propagations. -/
theorem kummer_popcount_add_carries (a b : Nat) :
    popcount (a + b) + addCarries a b = popcount a + popcount b :=
  kummer_aux (a + b) a b (Nat.le_refl _)

theorem addCarries_comm (a b : Nat) : addCarries a b = addCarries b a := by
  have h1 := kummer_popcount_add_carries a b
  have h2 := kummer_popcount_add_carries b a
  have hsum : a + b = b + a := Nat.add_comm a b
  rw [hsum] at h1
  omega

/-- Total binary carries generated during an odd `3n + 1 = (2n + n) + 1` Syracuse step. -/
def syracuseCarries (n : Nat) : Nat :=
  addCarries (2 * n) n + addCarries (3 * n) 1

/-- Odd-to-odd Syracuse map for the `3n - 1` counterexample dynamics (`NegativeCycles.lean`). -/
def syracuseMinusStep (n : Nat) : Nat :=
  oddPart (3 * n - 1)

/-- Syracuse Hamming-Weight Conservation Law for `3n + 1`:
    `popcount (Syrac₊ n) + syracuseCarries n = 2 * popcount n + 1`. -/
theorem syracuse_popcount_balance (n : Nat) :
    popcount (syracuseStep n) + syracuseCarries n = 2 * popcount n + 1 := by
  unfold syracuseStep syracuseCarries
  rw [popcount_oddPart]
  have h1 := kummer_popcount_add_carries (3 * n) 1
  have h2 := kummer_popcount_add_carries (2 * n) n
  have h3 : 2 * n + n = 3 * n := by omega
  rw [h3] at h2
  rw [popcount_one] at h1
  rw [popcount_mul_two] at h2
  omega

/-- Adding `1` to an even integer triggers zero binary carries (`...0 + 1 = ...1`). -/
theorem addCarries_even_one (m : Nat) (heven : m % 2 = 0) :
    addCarries m 1 = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact addCarries_zero_left 1
  · rw [addCarries_step m 1 hm (by omega)]
    have hbit : (m % 2 + 1 % 2) / 2 = 0 := by omega
    have h12 : 1 / 2 = 0 := rfl
    rw [hbit, h12, addCarries_zero_right, addCarries_zero_right]

/-- Under `3n - 1` on any odd integer `n`, the `±1` perturbation carries ZERO carries
    (`(3n - 1) + 1 = 3n` never cascades because `3n - 1` is even). -/
theorem minus_one_zero_avalanche (n : Nat) (hodd : n % 2 = 1) :
    addCarries (3 * n - 1) 1 = 0 :=
  addCarries_even_one (3 * n - 1) (by omega)

/-- Syracuse Hamming-Weight Conservation Law for `3n - 1` on odd inputs:
    with zero `±1` avalanche, `(2n + n)` carries alone must balance Hamming-weight growth. -/
theorem syracuseMinus_popcount_balance (n : Nat) (hodd : n % 2 = 1) :
    popcount (syracuseMinusStep n) + addCarries (2 * n) n + 1 = 2 * popcount n := by
  unfold syracuseMinusStep
  rw [popcount_oddPart]
  have hm := kummer_popcount_add_carries (3 * n - 1) 1
  have h3 : (3 * n - 1) + 1 = 3 * n := by omega
  have hzc := minus_one_zero_avalanche n hodd
  rw [h3, hzc, popcount_one] at hm
  have h2 := kummer_popcount_add_carries (2 * n) n
  have h23 : 2 * n + n = 3 * n := by omega
  rw [h23, popcount_mul_two] at h2
  omega

/-- Canonical integers ending in a `0` bit followed by `r` trailing `1`-bits (`...011...1₂`). -/
def trailOnes (r q : Nat) : Nat :=
  2 ^ r * (2 * q) + (2 ^ r - 1)

private theorem trailOnes_succ (r q : Nat) :
    trailOnes (r + 1) q = 2 * trailOnes r q + 1 := by
  dsimp [trailOnes]
  have hpow_pos : 1 ≤ 2 ^ r := one_le_pow_pos 2 r (by omega)
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
  rw [hpow, Nat.mul_assoc]
  omega

/-- `+1` Trailing-Ones Carry Avalanche Theorem:
    adding `+1` to an integer with `r` trailing `1`-bits triggers an exact `r`-carry avalanche
    and yields `2^r` trailing zeros (`2^r` halving factors). -/
theorem plus_one_trailing_ones_avalanche (r q : Nat) :
    trailOnes r q + 1 = 2 ^ r * (2 * q + 1) ∧
    addCarries (trailOnes r q) 1 = r := by
  induction r generalizing q with
  | zero =>
    have ht : trailOnes 0 q = 2 * q := by dsimp [trailOnes]; omega
    have h20 : 2 ^ 0 = 1 := rfl
    refine ⟨?_, ?_⟩
    · rw [ht, h20]
      omega
    · rw [ht]
      exact addCarries_even_one (2 * q) (by omega)
  | succ r ih =>
    obtain ⟨hsum_ih, hcar_ih⟩ := ih q
    refine ⟨?_, ?_⟩
    · calc
        trailOnes (r + 1) q + 1
            = (2 * trailOnes r q + 1) + 1 := by rw [trailOnes_succ]
        _ = 2 * (trailOnes r q + 1) := by omega
        _ = 2 * (2 ^ r * (2 * q + 1)) := by rw [hsum_ih]
        _ = (2 ^ r * 2) * (2 * q + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ r)]
        _ = 2 ^ (r + 1) * (2 * q + 1) := by rw [← Nat.pow_succ]
    · rw [trailOnes_succ]
      rw [addCarries_step (2 * trailOnes r q + 1) 1 (by omega) (by omega)]
      have hbit : ((2 * trailOnes r q + 1) % 2 + 1 % 2) / 2 = 1 := by omega
      have hdiv1 : (2 * trailOnes r q + 1) / 2 = trailOnes r q := by omega
      have hdiv2 : 1 / 2 = 0 := rfl
      have hadd0 : trailOnes r q + 0 = trailOnes r q := rfl
      rw [hbit, hdiv1, hdiv2, addCarries_zero_right, hadd0, hcar_ih]
      omega

private theorem oddPart_of_odd (m : Nat) (hodd : m % 2 = 1) : oddPart m = m := by
  rw [oddPart]
  split
  · rename_i h; omega
  · rfl

private theorem oddPart_mul_two_of_pos (m : Nat) (hm : 0 < m) : oddPart (2 * m) = oddPart m := by
  rw [oddPart]
  split
  · have hd : (2 * m) / 2 = m := by omega
    rw [hd]
  · rename_i h; omega

theorem oddPart_two_pow_mul_odd (a m : Nat) (hodd : m % 2 = 1) :
    oddPart (2 ^ a * m) = m := by
  induction a with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact oddPart_of_odd m hodd
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    have hpos : 0 < 2 ^ a * m := by
      have h1 : 1 ≤ 2 ^ a := one_le_pow_pos 2 a (by omega)
      have h2 : 1 ≤ m := by omega
      calc
        0 < 1 * 1 := by decide
        _ ≤ 2 ^ a * m := Nat.mul_le_mul h1 h2
    rw [oddPart_mul_two_of_pos (2 ^ a * m) hpos, ih]

/-- Every `+1` carry avalanche across `r ≥ 2` trailing `1`-bits strictly reduces Hamming weight by `r - 1`. -/
theorem plus_one_avalanche_popcount_drop (r q : Nat) :
    popcount (oddPart (trailOnes r q + 1)) + r = popcount (trailOnes r q) + 1 := by
  rw [popcount_oddPart]
  have hk := kummer_popcount_add_carries (trailOnes r q) 1
  have ⟨_, hcar⟩ := plus_one_trailing_ones_avalanche r q
  rw [hcar, popcount_one] at hk
  exact hk

/-- Concrete `+1` vs. `-1` Bifurcation at `n = 5` (`3 * 5 = 15 = 1111₂`):
    under `3n + 1`, the `1111₂ + 1` avalanche (`4` carries) collapses `5` immediately to `1`;
    under `3n - 1`, `14` (`1110₂`) carries zero avalanche and traps `{5, 7}` in a 2-step odd cycle. -/
theorem five_avalanche_vs_minus_trap :
    syracuseStep 5 = 1 ∧
    addCarries (3 * 5) 1 = 4 ∧
    popcount (syracuseStep 5) = 1 ∧
    syracuseMinusStep 5 = 7 ∧
    addCarries (3 * 5 - 1) 1 = 0 ∧
    popcount (syracuseMinusStep 5) = 3 ∧
    syracuseMinusStep (syracuseMinusStep 5) = 5 := by
  have hs5 : syracuseStep 5 = 1 := oddPart_two_pow_mul_odd 4 1 (by decide)
  have hm5 : syracuseMinusStep 5 = 7 := oddPart_two_pow_mul_odd 1 7 (by decide)
  have hm7 : syracuseMinusStep 7 = 5 := oddPart_two_pow_mul_odd 2 5 (by decide)
  refine ⟨hs5, by decide, ?_, hm5, by decide, ?_, ?_⟩
  · rw [hs5]; decide
  · rw [hm5]; decide
  · rw [hm5, hm7]

end CollatzLean

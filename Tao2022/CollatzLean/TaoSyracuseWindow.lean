import CollatzLean.ModThreeMarkov
import CollatzLean.Diophantine
import CollatzLean.MGF

namespace CollatzLean

/-! Minimal `val2` / `iterSyracuse` / `sumSyracuseVal` & LSB-window lemmas extracted from
    `CycleCarryLaw.lean` and `WindowLocalizedDrop.lean` for standalone `Tao2022`. -/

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


/-- Total `2`-adic halving exponent along `o` odd Syracuse steps. -/
def sumSyracuseVal (o x : Nat) : Nat :=
  sumBelow (fun i => syracuseVal (iterSyracuse i x)) o


theorem oddPart_two_pow_mul_odd_62 (v t : Nat) (ht : t % 2 = 1) :
    oddPart (2 ^ v * t) = t := by
  induction v with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, oddPart]
    have hne : t % 2 ≠ 0 := by omega
    simp [hne]
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 2 v (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [oddPart]
    simp only [hpos, hev, and_self, ↓reduceDIte, hdiv]
    exact ih

private theorem val2_two_pow_mul_odd_62 (v t : Nat) (ht : t % 2 = 1) :
    val2 (2 ^ v * t) = v := by
  induction v with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, val2]
    have hne : t % 2 ≠ 0 := by omega
    simp [hne]
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 2 v (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [val2]
    simp only [hpos, hev, and_self, ↓reduceDIte, hdiv]
    rw [ih]

theorem syracuseStep_two_pow_add_of_val_lt (d u r : Nat)
    (hv : syracuseVal r < d) :
    syracuseVal (2 ^ d * u + r) = syracuseVal r ∧
    syracuseStep (2 ^ d * u + r) = 2 ^ (d - syracuseVal r) * (3 * u) + syracuseStep r := by
  let v := syracuseVal r
  have hfact : 2 ^ v * syracuseStep r = 3 * r + 1 := two_pow_val2_mul_oddPart (3 * r + 1) (by omega)
  have hsr_odd : syracuseStep r % 2 = 1 := oddPart_odd (3 * r + 1) (by omega)
  have hd_sub : d = v + (d - v) := by omega
  have hd_pow : 2 ^ d = 2 ^ v * 2 ^ (d - v) := by
    calc
      2 ^ d = 2 ^ (v + (d - v)) := by rw [← hd_sub]
      _ = 2 ^ v * 2 ^ (d - v) := Nat.pow_add 2 v (d - v)
  have hsplit : 3 * (2 ^ d * u + r) + 1 =
      2 ^ v * (2 ^ (d - v) * (3 * u) + syracuseStep r) := by
    calc
      3 * (2 ^ d * u + r) + 1
          = 2 ^ d * (3 * u) + (3 * r + 1) := by grind
      _ = (2 ^ v * 2 ^ (d - v)) * (3 * u) + 2 ^ v * syracuseStep r := by
            rw [hd_pow, hfact]
      _ = 2 ^ v * (2 ^ (d - v) * (3 * u) + syracuseStep r) := by grind
  have hdv_pos : 1 ≤ d - v := by omega
  have htwo_pow_even : (2 ^ (d - v) * (3 * u)) % 2 = 0 := by
    have hpow : 2 ^ (d - v) = 2 * 2 ^ (d - v - 1) := by
      calc
        2 ^ (d - v) = 2 ^ (1 + (d - v - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (d - v - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [hpow, Nat.mul_assoc]
    omega
  have hpar : (2 ^ (d - v) * (3 * u) + syracuseStep r) % 2 = 1 := by omega
  constructor
  · unfold syracuseVal
    rw [hsplit, val2_two_pow_mul_odd_62 v _ hpar]
    rfl
  · unfold syracuseStep
    rw [hsplit, oddPart_two_pow_mul_odd_62 v _ hpar]
    rfl

theorem sumSyracuseVal_succ (j x : Nat) :
    sumSyracuseVal (j + 1) x = sumSyracuseVal j x + syracuseVal (iterSyracuse j x) := by
  simp [sumSyracuseVal, sumBelow]

theorem sumSyracuseVal_mono {a b x : Nat} (hab : a ≤ b) :
    sumSyracuseVal a x ≤ sumSyracuseVal b x := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Nat.le_refl _
    · have := ih (by omega)
      rw [sumSyracuseVal_succ]
      omega

theorem iterSyracuse_two_pow_add_of_sumVal_lt (j W u r : Nat)
    (hsum : sumSyracuseVal j r < W) :
    iterSyracuse j (2 ^ W * u + r) =
      2 ^ (W - sumSyracuseVal j r) * (3 ^ j * u) + iterSyracuse j r := by
  induction j with
  | zero =>
    simp [iterSyracuse, sumSyracuseVal, sumBelow]
  | succ j ih =>
    have hlt : sumSyracuseVal j r < W := by
      have hsucc := sumSyracuseVal_succ j r
      omega
    have ih' := ih hlt
    have hv : syracuseVal (iterSyracuse j r) < W - sumSyracuseVal j r := by
      have hsucc := sumSyracuseVal_succ j r
      omega
    have hstep := (syracuseStep_two_pow_add_of_val_lt (W - sumSyracuseVal j r)
      (3 ^ j * u) (iterSyracuse j r) hv).2
    have hcomm : iterSyracuse (j + 1) (2 ^ W * u + r) =
        syracuseStep (iterSyracuse j (2 ^ W * u + r)) := by
      rw [iterSyracuse_add j 1 _]; rfl
    have hcomm_r : iterSyracuse (j + 1) r = syracuseStep (iterSyracuse j r) := by
      rw [iterSyracuse_add j 1 r]; rfl
    rw [hcomm, ih', hstep, ← hcomm_r, sumSyracuseVal_succ, Nat.pow_succ]
    have hsub : W - sumSyracuseVal j r - syracuseVal (iterSyracuse j r) =
        W - (sumSyracuseVal j r + syracuseVal (iterSyracuse j r)) := by omega
    rw [hsub]
    grind

end CollatzLean

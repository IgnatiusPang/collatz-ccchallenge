import CollatzLean.CycleCarryLaw
import CollatzLean.MGF
import CollatzLean.Steiner

namespace CollatzLean

/-- Inverse Syracuse preimage operator `m ↦ (2^k * m - 1) / 3`. -/
def invSyracuse (k m : Nat) : Nat :=
  (2 ^ k * m - 1) / 3

private theorem oddPart_two_mul (z : Nat) (hz : 1 ≤ z) : oddPart (2 * z) = oddPart z := by
  rw [oddPart]
  have hev : 0 < 2 * z ∧ (2 * z) % 2 = 0 := by omega
  split
  · have hdiv : (2 * z) / 2 = z := by omega
    rw [hdiv]
  · contradiction

private theorem oddPart_of_odd (m : Nat) (hm : m % 2 = 1) : oddPart m = m := by
  rw [oddPart]
  split
  · omega
  · rfl

private theorem oddPart_two_pow_mul (k m : Nat) (hm : 1 ≤ m) (hodd : m % 2 = 1) :
    oddPart (2 ^ k * m) = m := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    exact oddPart_of_odd m hodd
  | succ k ih =>
    have hpow : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    have hpos : 1 ≤ 2 ^ k * m := Nat.mul_pos (one_le_pow_pos 2 k (by omega)) hm
    rw [hpow, oddPart_two_mul _ hpos, ih]

/-- Soundness of Inverse Syracuse Preimages:
    whenever `k ≥ 1`, `m ≥ 1` is odd, and `3 ∣ (2^k * m - 1)`, `x := (2^k * m - 1) / 3`
    is a valid positive odd integer satisfying `3 * x + 1 = 2^k * m` and `syracuseStep x = m`. -/
theorem invSyracuse_sound (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hodd : m % 2 = 1)
    (hdiv3 : (2 ^ k * m - 1) % 3 = 0) :
    1 ≤ invSyracuse k m ∧
    (invSyracuse k m) % 2 = 1 ∧
    3 * invSyracuse k m + 1 = 2 ^ k * m ∧
    syracuseStep (invSyracuse k m) = m := by
  have h2k : 2 ≤ 2 ^ k := by
    have hsplit : k = 1 + (k - 1) := by omega
    rw [hsplit, Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (k - 1) := one_le_pow_pos 2 _ (by omega)
    omega
  have h2km_ge : 2 ≤ 2 ^ k * m := by
    calc
      2 = 2 * 1 := (Nat.mul_one 2).symm
      _ ≤ 2 ^ k * m := Nat.mul_le_mul h2k hm
  have hev : (2 ^ k * m) % 2 = 0 := by
    have hsplit : k = 1 + (k - 1) := by omega
    rw [hsplit, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
    omega
  let x := invSyracuse k m
  have hx_eq : 3 * x + 1 = 2 ^ k * m := by
    dsimp [x, invSyracuse]
    omega
  have hx_odd : x % 2 = 1 := by omega
  have hx_pos : 1 ≤ x := by omega
  have hsy : syracuseStep x = m := by
    dsimp [syracuseStep]
    rw [hx_eq, oddPart_two_pow_mul k m hm hodd]
  exact ⟨hx_pos, hx_odd, hx_eq, hsy⟩

private theorem odd_mul_two_pow_inj (k1 m1 k2 m2 : Nat)
    (hm1 : 1 ≤ m1) (ho1 : m1 % 2 = 1) (hm2 : 1 ≤ m2) (ho2 : m2 % 2 = 1)
    (heq : 2 ^ k1 * m1 = 2 ^ k2 * m2) : k1 = k2 ∧ m1 = m2 := by
  have h1 := oddPart_two_pow_mul k1 m1 hm1 ho1
  have h2 := oddPart_two_pow_mul k2 m2 hm2 ho2
  rw [heq, h2] at h1
  subst h1
  rcases Nat.lt_or_ge k1 k2 with hlt | hge
  · exfalso
    have hsplit : k2 = k1 + (k2 - k1) := by omega
    rw [hsplit, Nat.pow_add, Nat.mul_assoc] at heq
    have hpos : 0 < 2 ^ k1 := one_le_pow_pos 2 k1 (by omega)
    have hm_eq := Nat.eq_of_mul_eq_mul_left hpos heq
    have hsplit2 : k2 - k1 = 1 + (k2 - k1 - 1) := by omega
    rw [hsplit2, Nat.pow_add, Nat.pow_one, Nat.mul_assoc] at hm_eq
    omega
  · rcases Nat.lt_or_ge k2 k1 with hlt2 | hle
    · exfalso
      have hsplit : k1 = k2 + (k1 - k2) := by omega
      rw [hsplit, Nat.pow_add, Nat.mul_assoc] at heq
      have hpos : 0 < 2 ^ k2 := one_le_pow_pos 2 k2 (by omega)
      have hm_eq := Nat.eq_of_mul_eq_mul_left hpos heq.symm
      have hsplit2 : k1 - k2 = 1 + (k1 - k2 - 1) := by omega
      rw [hsplit2, Nat.pow_add, Nat.pow_one, Nat.mul_assoc] at hm_eq
      omega
    · exact ⟨by omega, rfl⟩

/-- Disjointness & Injectivity of Inverse Syracuse Preimages:
    distinct `(k, m)` pairs produce strictly distinct odd preimages `(2^k * m - 1) / 3`. -/
theorem invSyracuse_injective (k1 m1 k2 m2 : Nat)
    (hk1 : 1 ≤ k1) (hm1 : 1 ≤ m1) (ho1 : m1 % 2 = 1) (hd1 : (2 ^ k1 * m1 - 1) % 3 = 0)
    (hk2 : 1 ≤ k2) (hm2 : 1 ≤ m2) (ho2 : m2 % 2 = 1) (hd2 : (2 ^ k2 * m2 - 1) % 3 = 0)
    (heq : invSyracuse k1 m1 = invSyracuse k2 m2) :
    k1 = k2 ∧ m1 = m2 := by
  have hs1 := invSyracuse_sound k1 m1 hk1 hm1 ho1 hd1
  have hs2 := invSyracuse_sound k2 m2 hk2 hm2 ho2 hd2
  have h2pow : 2 ^ k1 * m1 = 2 ^ k2 * m2 := by omega
  exact odd_mul_two_pow_inj k1 m1 k2 m2 hm1 ho1 hm2 ho2 h2pow

/-- Preimage Reachability Preservation: if `m` reaches `1`, every valid `invSyracuse k m` reaches `1`. -/
theorem invSyracuse_reaches_one (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hodd : m % 2 = 1)
    (hdiv3 : (2 ^ k * m - 1) % 3 = 0) (hreach : CollatzReachesOne m) :
    CollatzReachesOne (invSyracuse k m) := by
  have hs := invSyracuse_sound k m hk hm hodd hdiv3
  obtain ⟨w, _, hw⟩ := syracuseStep_embeds (invSyracuse k m) hs.2.1
  rw [hs.2.2.2] at hw
  obtain ⟨r, hr⟩ := hreach
  exact ⟨w + r, by rw [iterCollatz_add, hw]; exact hr⟩


/-- Checked inverse Syracuse step from `m` at exponent `e`: returns `(2^e * m - 1) / 3`
    when `1 ≤ e`, divisible by `3`, and resulting in a positive odd integer. -/
def invSyracuseStepChecked (e m : Nat) : Option Nat :=
  if 1 ≤ e ∧ (2 ^ e * m - 1) % 3 = 0 ∧ ((2 ^ e * m - 1) / 3) % 2 = 1 ∧
      1 ≤ (2 ^ e * m - 1) / 3 then
    some ((2 ^ e * m - 1) / 3)
  else
    none

/-- Reverse inverse Syracuse walk starting from target `m` along `2`-adic exponent list `es`. -/
def invSyracuseFrom : List Nat → Nat → Option Nat
  | [], m => some m
  | e :: es, m =>
    match invSyracuseFrom es m with
    | none => none
    | some prev => invSyracuseStepChecked e prev

/-- Inverse Syracuse walk rooted at `1` along `2`-adic exponent path `es`. -/
def invSyracusePath (es : List Nat) : Option Nat :=
  invSyracuseFrom es 1

/-- Canonical `2`-adic valuation word `[v₂(3 x₀ + 1), ..., v₂(3 x_{k-1} + 1)]` along `k` Syracuse steps. -/

private theorem invSyracuseFrom_sound_25d (es : List Nat) (r n : Nat)
    (hr : 1 ≤ r) (hrodd : r % 2 = 1) (h : invSyracuseFrom es r = some n) :
    1 ≤ n ∧ n % 2 = 1 ∧ iterSyracuse es.length n = r := by
  induction es generalizing n with
  | nil =>
    simp only [invSyracuseFrom, Option.some.injEq] at h
    subst h
    exact ⟨hr, hrodd, rfl⟩
  | cons e es ih =>
    simp only [invSyracuseFrom] at h
    cases hrec : invSyracuseFrom es r with
    | none =>
      rw [hrec] at h
      cases h
    | some prev =>
      rw [hrec] at h
      obtain ⟨hprev_pos, hprev_odd, hprev_it⟩ := ih prev hrec
      simp only [invSyracuseStepChecked] at h
      split at h
      · rename_i hcond
        simp only [Option.some.injEq] at h
        have hn_eq : (2 ^ e * prev - 1) / 3 = n := h
        have hdiv3 : (2 ^ e * prev - 1) % 3 = 0 := hcond.2.1
        have hn_odd : n % 2 = 1 := by rw [← hn_eq]; exact hcond.2.2.1
        have hn_pos : 1 ≤ n := by rw [← hn_eq]; exact hcond.2.2.2
        have h2e_pos : 1 ≤ 2 ^ e * prev :=
          Nat.mul_pos (one_le_pow_pos 2 e (by decide)) hprev_pos
        have h3n1 : 3 * n + 1 = 2 ^ e * prev := by omega
        have hsyr : syracuseStep n = prev := by
          unfold syracuseStep
          rw [h3n1]
          have hodd_odd : oddPart prev = prev := by
            rw [oddPart]
            split <;> omega
          have aux : ∀ k u, 1 ≤ u → u % 2 = 1 → oddPart (2 ^ k * u) = u := by
            intro k
            induction k with
            | zero =>
              intro u _ hu
              rw [Nat.pow_zero, Nat.one_mul, oddPart]
              split <;> omega
            | succ k ihk =>
              intro u hu1 huodd
              have hpos : 0 < 2 ^ (k + 1) * u :=
                Nat.mul_pos (one_le_pow_pos 2 _ (by decide)) hu1
              have hev : (2 ^ (k + 1) * u) % 2 = 0 := by
                rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ k) 2 u]
                omega
              have hdiv : (2 ^ (k + 1) * u) / 2 = 2 ^ k * u := by
                rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ k) 2 u]
                exact Nat.mul_div_cancel (2 ^ k * u) (by decide)
              rw [oddPart]
              simp only [hpos, hev, and_self, ↓reduceDIte, hdiv]
              exact ihk u hu1 huodd
          exact aux e prev hprev_pos hprev_odd
        refine ⟨hn_pos, hn_odd, ?_⟩
        simp only [List.length_cons, iterSyracuse, hsyr]
        exact hprev_it
      · cases h

/-- Global Fixed-Depth Injectivity of `invSyracuseFrom`:
    if two exponent words of the same length reach the same `n` from odd `r ≥ 1`, they are equal. -/
theorem invSyracuseFrom_injective_of_same_length (es1 es2 : List Nat) (r n : Nat)
    (hr : 1 ≤ r) (hrodd : r % 2 = 1) (hlen : es1.length = es2.length)
    (h1 : invSyracuseFrom es1 r = some n) (h2 : invSyracuseFrom es2 r = some n) :
    es1 = es2 := by
  induction es1 generalizing es2 n with
  | nil =>
    cases es2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons e1 es1' ih =>
    cases es2 with
    | nil => simp at hlen
    | cons e2 es2' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [invSyracuseFrom] at h1 h2
      cases hr1 : invSyracuseFrom es1' r with
      | none =>
        rw [hr1] at h1
        cases h1
      | some p1 =>
        cases hr2 : invSyracuseFrom es2' r with
        | none =>
          rw [hr2] at h2
          cases h2
        | some p2 =>
          rw [hr1] at h1
          rw [hr2] at h2
          simp only [invSyracuseStepChecked] at h1 h2
          split at h1
          · rename_i hc1
            split at h2
            · rename_i hc2
              simp only [Option.some.injEq] at h1 h2
              obtain ⟨hp1_pos, hp1_odd, _⟩ := invSyracuseFrom_sound_25d es1' r p1 hr hrodd hr1
              obtain ⟨hp2_pos, hp2_odd, _⟩ := invSyracuseFrom_sound_25d es2' r p2 hr hrodd hr2
              have heq_inv : invSyracuse e1 p1 = invSyracuse e2 p2 := by
                change (2 ^ e1 * p1 - 1) / 3 = (2 ^ e2 * p2 - 1) / 3
                exact h1.trans h2.symm
              obtain ⟨he_eq, hp_eq⟩ := invSyracuse_injective e1 p1 e2 p2
                hc1.1 hp1_pos hp1_odd hc1.2.1 hc2.1 hp2_pos hp2_odd hc2.2.1 heq_inv
              subst he_eq
              subst hp_eq
              rw [ih es2' p1 hlen hr1 hr2]
            · cases h2
          · cases h1

/-- Rooted Depth Injectivity of the Inverse Syracuse Tree (`r = 1`). -/
theorem invSyracusePath_injective_of_same_length (es1 es2 : List Nat) (n : Nat)
    (hlen : es1.length = es2.length)
    (h1 : invSyracusePath es1 = some n) (h2 : invSyracusePath es2 = some n) :
    es1 = es2 :=
  invSyracuseFrom_injective_of_same_length es1 es2 1 n (by decide) rfl hlen h1 h2


end CollatzLean

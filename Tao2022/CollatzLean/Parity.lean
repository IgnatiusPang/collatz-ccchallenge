import CollatzLean.Steiner

namespace CollatzLean

/-- Length-`k` binary parity vector (`true` for odd, `false` for even) along the shortcut orbit. -/
def parityVec : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: parityVec k (shortcutStep n)

theorem parityVec_length (k n : Nat) : (parityVec k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [parityVec, ih]

private theorem shortcutStep_mod_from_rem_aux (k x r q : Nat)
    (hdivmod : 2 ^ (k + 1) * q + r = x) :
    x % 2 = r % 2 ∧
    (shortcutStep x) % 2 ^ k = (shortcutStep r) % 2 ^ k := by
  let A := 2 ^ k * q
  have hx : x = A * 2 + r := by
    calc
      x = 2 ^ (k + 1) * q + r := hdivmod.symm
      _ = (2 ^ k * 2) * q + r := by rw [Nat.pow_succ]
      _ = (2 ^ k * q) * 2 + r := by rw [Nat.mul_right_comm]
      _ = A * 2 + r := rfl
  have hparity : x % 2 = r % 2 := by omega
  refine ⟨hparity, ?_⟩
  unfold shortcutStep
  rcases Nat.mod_two_eq_zero_or_one r with hpar | hpar
  · have hxpar : x % 2 = 0 := by omega
    simp only [hpar, hxpar, ↓reduceIte]
    have hA : A = q * 2 ^ k := Nat.mul_comm (2 ^ k) q
    have hdiv : x / 2 = r / 2 + q * 2 ^ k := by omega
    rw [hdiv, Nat.add_mul_mod_self_right]
  · have hrne : r % 2 ≠ 0 := by omega
    have hxne : x % 2 ≠ 0 := by omega
    simp only [hrne, hxne, ↓reduceIte]
    have hA : 3 * A = (3 * q) * 2 ^ k := by
      dsimp [A]
      rw [Nat.mul_comm (2 ^ k) q, ← Nat.mul_assoc]
    have hdiv : (3 * x + 1) / 2 = (3 * r + 1) / 2 + (3 * q) * 2 ^ k := by omega
    rw [hdiv, Nat.add_mul_mod_self_right]

private theorem shortcutStep_mod_from_rem (k x : Nat) :
    x % 2 = (x % 2 ^ (k + 1)) % 2 ∧
    (shortcutStep x) % 2 ^ k = (shortcutStep (x % 2 ^ (k + 1))) % 2 ^ k :=
  shortcutStep_mod_from_rem_aux k x (x % 2 ^ (k + 1)) (x / 2 ^ (k + 1))
    (Nat.div_add_mod x (2 ^ (k + 1)))

theorem shortcutStep_congr_mod_pow (k m n : Nat)
    (h : m % 2 ^ (k + 1) = n % 2 ^ (k + 1)) :
    m % 2 = n % 2 ∧ (shortcutStep m) % 2 ^ k = (shortcutStep n) % 2 ^ k := by
  obtain ⟨hm1, hm2⟩ := shortcutStep_mod_from_rem k m
  obtain ⟨hn1, hn2⟩ := shortcutStep_mod_from_rem k n
  rw [h] at hm1 hm2
  exact ⟨hm1.trans hn1.symm, hm2.trans hn2.symm⟩

/-- Terras $2$-Adic Periodicity Theorem: the first `k` shortcut parity bits depend solely on `n % 2 ^ k`. -/
theorem terras_parity_periodicity (k m n : Nat) (h : m % 2 ^ k = n % 2 ^ k) :
    parityVec k m = parityVec k n := by
  induction k generalizing m n with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hmod, hstep⟩ := shortcutStep_congr_mod_pow k m n h
    simp only [parityVec, hmod]
    congr 1
    exact ih (shortcutStep m) (shortcutStep n) hstep

theorem parityVec_periodic (k n q : Nat) :
    parityVec k (n + q * 2 ^ k) = parityVec k n :=
  terras_parity_periodicity k (n + q * 2 ^ k) n (Nat.add_mul_mod_self_right n q (2 ^ k))

end CollatzLean

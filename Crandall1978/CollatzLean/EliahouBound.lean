import CollatzLean.Diophantine
import CollatzLean.Sieve
import CollatzLean.CarryObstruction

namespace CollatzLean

/-!
# Phase 10C: Eliahou's Cycle Ratio Sandwich & Global Period Lower Bound (`p ≥ 2,510`)

Combines the Bohm–Sontacchi cycle ratio `3^o < 2^e` with an explicit pure-integer upper bound
when every odd cycle element satisfies `M ≤ x`:
`2^e * M^o ≤ (3 * M + 1)^o`.

Using `M = 100,001` from `Sieve.nontrivial_cycle_all_ge_100001` and pure kernel `decide`
verification across `1 ≤ o ≤ 970`, we prove unconditionally that any nontrivial Collatz cycle
must take at least `971` odd steps, `1,539` even steps, and total period `p ≥ 2,510`.
-/

private theorem eliahou_odd_mul_le (M x : Nat) (hMx : M ≤ x) :
    M * (3 * x + 1) ≤ (3 * M + 1) * x := by
  calc
    M * (3 * x + 1) = M * (3 * x) + M := by rw [Nat.mul_add, Nat.mul_one]
    _ = (3 * M) * x + M := by rw [← Nat.mul_assoc, Nat.mul_comm M 3]
    _ ≤ (3 * M) * x + x := Nat.add_le_add_left hMx ((3 * M) * x)
    _ = (3 * M) * x + 1 * x := by rw [Nat.one_mul]
    _ = (3 * M + 1) * x := (Nat.add_mul (3 * M) 1 x).symm

/-- Along any segment where every odd iterate satisfies `M ≤ iterCollatz j n`:
    `2^(e_k) * M^(o_k) * iterCollatz k n ≤ (3 * M + 1)^(o_k) * n`. -/
theorem eliahou_trajectory_upper_bound (M k n : Nat)
    (hodd_lb : ∀ j, j < k → (iterCollatz j n) % 2 = 1 → M ≤ iterCollatz j n) :
    2 ^ (evenSteps k n) * M ^ (oddSteps k n) * iterCollatz k n ≤
      (3 * M + 1) ^ (oddSteps k n) * n := by
  induction k with
  | zero =>
    simp [evenSteps, oddSteps, iterCollatz]
  | succ k ih =>
    have ih' := ih (fun j hj => hodd_lb j (by omega))
    rw [iterCollatz_succ_right]
    simp only [evenSteps, oddSteps]
    unfold collatzStep
    rcases Nat.mod_two_eq_zero_or_one (iterCollatz k n) with hpar | hpar
    · simp only [hpar, ↓reduceIte]
      have hx : 2 * (iterCollatz k n / 2) = iterCollatz k n := by omega
      calc
        2 ^ (evenSteps k n + 1) * M ^ (oddSteps k n) * (iterCollatz k n / 2)
            = (2 ^ (evenSteps k n) * 2) * M ^ (oddSteps k n) * (iterCollatz k n / 2) := by
                rw [Nat.pow_succ]
        _ = 2 ^ (evenSteps k n) * M ^ (oddSteps k n) * (2 * (iterCollatz k n / 2)) := by
                rw [Nat.mul_assoc (2 ^ evenSteps k n) 2 (M ^ oddSteps k n),
                    Nat.mul_comm 2 (M ^ oddSteps k n),
                    ← Nat.mul_assoc (2 ^ evenSteps k n) (M ^ oddSteps k n) 2,
                    Nat.mul_assoc _ 2 (iterCollatz k n / 2)]
        _ = 2 ^ (evenSteps k n) * M ^ (oddSteps k n) * iterCollatz k n := by rw [hx]
        _ ≤ (3 * M + 1) ^ (oddSteps k n) * n := ih'
    · have hne : (iterCollatz k n) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have hMx : M ≤ iterCollatz k n := hodd_lb k (by omega) hpar
      have hmul_step := eliahou_odd_mul_le M (iterCollatz k n) hMx
      have h1 :
          2 ^ (evenSteps k n) * M ^ (oddSteps k n + 1) * (3 * iterCollatz k n + 1) =
            2 ^ (evenSteps k n) * M ^ (oddSteps k n) * (M * (3 * iterCollatz k n + 1)) := by
        rw [Nat.pow_succ]
        calc
          2 ^ evenSteps k n * (M ^ oddSteps k n * M) * (3 * iterCollatz k n + 1)
              = 2 ^ evenSteps k n * M ^ oddSteps k n * M * (3 * iterCollatz k n + 1) := by
                  rw [← Nat.mul_assoc (2 ^ evenSteps k n)]
          _ = 2 ^ evenSteps k n * M ^ oddSteps k n * (M * (3 * iterCollatz k n + 1)) := by
                  rw [Nat.mul_assoc (2 ^ evenSteps k n * M ^ oddSteps k n)]
      have h2 :
          2 ^ (evenSteps k n) * M ^ (oddSteps k n) * (M * (3 * iterCollatz k n + 1)) ≤
            2 ^ (evenSteps k n) * M ^ (oddSteps k n) * ((3 * M + 1) * iterCollatz k n) :=
        Nat.mul_le_mul_left _ hmul_step
      have h3 :
          2 ^ (evenSteps k n) * M ^ (oddSteps k n) * ((3 * M + 1) * iterCollatz k n) =
            (3 * M + 1) * (2 ^ (evenSteps k n) * M ^ (oddSteps k n) * iterCollatz k n) := by
        rw [Nat.mul_left_comm (2 ^ evenSteps k n * M ^ oddSteps k n) (3 * M + 1) (iterCollatz k n)]
      have h4 :
          (3 * M + 1) * (2 ^ (evenSteps k n) * M ^ (oddSteps k n) * iterCollatz k n) ≤
            (3 * M + 1) * ((3 * M + 1) ^ (oddSteps k n) * n) :=
        Nat.mul_le_mul_left (3 * M + 1) ih'
      have h5 :
          (3 * M + 1) * ((3 * M + 1) ^ (oddSteps k n) * n) =
            (3 * M + 1) ^ (oddSteps k n + 1) * n := by
        rw [← Nat.mul_assoc, Nat.mul_comm (3 * M + 1) ((3 * M + 1) ^ oddSteps k n), ← Nat.pow_succ]
      calc
        2 ^ (evenSteps k n) * M ^ (oddSteps k n + 1) * (3 * iterCollatz k n + 1)
            = 2 ^ (evenSteps k n) * M ^ (oddSteps k n) * (M * (3 * iterCollatz k n + 1)) := h1
        _ ≤ 2 ^ (evenSteps k n) * M ^ (oddSteps k n) * ((3 * M + 1) * iterCollatz k n) := h2
        _ = (3 * M + 1) * (2 ^ (evenSteps k n) * M ^ (oddSteps k n) * iterCollatz k n) := h3
        _ ≤ (3 * M + 1) * ((3 * M + 1) ^ (oddSteps k n) * n) := h4
        _ = (3 * M + 1) ^ (oddSteps k n + 1) * n := h5

/-- Eliahou Cycle Ratio Sandwich:
    on any positive cycle whose elements all satisfy `M ≤ iterCollatz j n`:
    `3 ^ o_p < 2 ^ e_p` AND `2 ^ e_p * M ^ o_p ≤ (3 * M + 1) ^ o_p`. -/
theorem eliahou_cycle_sandwich (M n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hodd_lb : ∀ j, j < p → (iterCollatz j n) % 2 = 1 → M ≤ iterCollatz j n) :
    3 ^ (oddSteps p n) < 2 ^ (evenSteps p n) ∧
    2 ^ (evenSteps p n) * M ^ (oddSteps p n) ≤ (3 * M + 1) ^ (oddSteps p n) := by
  refine ⟨cycle_ratio_bound n p hn hp hcyc, ?_⟩
  have hup := eliahou_trajectory_upper_bound M p n hodd_lb
  rw [hcyc] at hup
  rcases Nat.lt_or_ge ((3 * M + 1) ^ oddSteps p n) (2 ^ evenSteps p n * M ^ oddSteps p n) with
    hgt | hle
  · have hmul : ((3 * M + 1) ^ oddSteps p n + 1) * n ≤
        (2 ^ evenSteps p n * M ^ oddSteps p n) * n :=
      Nat.mul_le_mul_right n hgt
    have hsucc : ((3 * M + 1) ^ oddSteps p n + 1) * n =
        (3 * M + 1) ^ oddSteps p n * n + n := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · exact hle

private def minExp2GtFuel : Nat → Nat → Nat → Nat
  | 0, _, e => e
  | fuel + 1, target, e => if target < 2 ^ e then e else minExp2GtFuel fuel target (e + 1)

private def checkEliahouFast (M o : Nat) : Bool :=
  let startE := (o * 1584) / 1000
  let e := minExp2GtFuel 6 (3 ^ o) startE
  (1 ≤ e) && (2 ^ (e - 1) ≤ 3 ^ o) && ((3 * M + 1) ^ o < 2 ^ e * (M ^ o))

private def checkEliahouRange (M lo : Nat) : Nat → Bool
  | 0 => true
  | count + 1 => checkEliahouFast M (lo + count) && checkEliahouRange M lo count

private theorem checkEliahouFast_sound (M o e' : Nat)
    (hcheck : checkEliahouFast M o = true)
    (hpow : 3 ^ o < 2 ^ e') :
    (3 * M + 1) ^ o < 2 ^ e' * M ^ o := by
  dsimp [checkEliahouFast] at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨he1, hle3⟩, hlt_mul⟩ := hcheck
  let e := minExp2GtFuel 6 (3 ^ o) ((o * 1584) / 1000)
  have he_lt_e' : e - 1 < e' := by
    rcases Nat.lt_or_ge (e - 1) e' with hlt | hge
    · exact hlt
    · exfalso
      have hmono : 2 ^ e' ≤ 2 ^ (e - 1) := two_pow_mono_le hge
      change 2 ^ (e - 1) ≤ 3 ^ o at hle3
      omega
  have he_le : e ≤ e' := by omega
  have h2_le : 2 ^ e ≤ 2 ^ e' := two_pow_mono_le he_le
  have hmul_le : 2 ^ e * M ^ o ≤ 2 ^ e' * M ^ o := Nat.mul_le_mul_right (M ^ o) h2_le
  change (3 * M + 1) ^ o < 2 ^ e * M ^ o at hlt_mul
  omega

private theorem checkEliahouRange_sound (M lo count o e' : Nat)
    (hcheck : checkEliahouRange M lo count = true)
    (hlo : lo ≤ o) (hlt : o < lo + count)
    (hpow : 3 ^ o < 2 ^ e') :
    (3 * M + 1) ^ o < 2 ^ e' * M ^ o := by
  induction count with
  | zero => omega
  | succ count ih =>
    simp only [checkEliahouRange, Bool.and_eq_true] at hcheck
    obtain ⟨hfast, hrest⟩ := hcheck
    rcases Nat.lt_or_ge o (lo + count) with hlt' | hge'
    · exact ih hrest hlt'
    · have ho : o = lo + count := by omega
      rw [ho] at hpow ⊢
      exact checkEliahouFast_sound M (lo + count) e' hfast hpow

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
private theorem eliahou_cert_1_485 : checkEliahouRange 100001 1 485 = true := by
  decide

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
private theorem eliahou_cert_486_970 : checkEliahouRange 100001 486 485 = true := by
  decide

private theorem eliahou_excludes_o_le_970 (o e : Nat)
    (ho1 : 1 ≤ o) (ho970 : o ≤ 970) (hpow : 3 ^ o < 2 ^ e) :
    ¬ (2 ^ e * 100001 ^ o ≤ 300004 ^ o) := by
  have hstrict : (3 * 100001 + 1) ^ o < 2 ^ e * 100001 ^ o := by
    by_cases h1 : o < 486
    · exact checkEliahouRange_sound 100001 1 485 o e eliahou_cert_1_485 ho1 h1 hpow
    · exact checkEliahouRange_sound 100001 486 485 o e eliahou_cert_486_970
        (by omega) (by omega) hpow
  have h300 : 3 * 100001 + 1 = 300004 := rfl
  rw [h300] at hstrict
  omega

private theorem pow_three_mono {a b : Nat} (h : a ≤ b) : 3 ^ a ≤ 3 ^ b := by
  have hsplit : b = a + (b - a) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ 3 ^ (b - a) := one_le_pow_pos 3 (b - a) (by omega)
  have hmul : 3 ^ a * 1 ≤ 3 ^ a * 3 ^ (b - a) := Nat.mul_le_mul_left _ hpos
  omega

set_option exponentiation.threshold 4096 in
private theorem two_pow_1538_lt_three_pow_971 : 2 ^ 1538 < 3 ^ 971 := by
  decide

set_option exponentiation.threshold 4096 in
private theorem eliahou_pow_contra {e o : Nat} (hle : e ≤ 1538) (hge : 971 ≤ o)
    (hratio : 3 ^ o < 2 ^ e) : False := by
  have hlt23 : 2 ^ e < 3 ^ o := by
    calc
      2 ^ e ≤ 2 ^ 1538 := two_pow_mono_le hle
      _ < 3 ^ 971 := two_pow_1538_lt_three_pow_971
      _ ≤ 3 ^ o := pow_three_mono hge
  omega

/-- Global Minimum Period Theorem (`p ≥ 2,510`):
    combining `nontrivial_cycle_all_ge_100001` (`Sieve.lean`) with `eliahou_cycle_sandwich`,
    any nontrivial Collatz cycle in `ℕ` must satisfy `971 ≤ oddSteps p n`,
    `1,539 ≤ evenSteps p n`, and total period `2,510 ≤ p`. -/
theorem nontrivial_cycle_min_period_2510 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    971 ≤ oddSteps p n ∧ 1539 ≤ evenSteps p n ∧ 2510 ≤ p := by
  have hge := nontrivial_cycle_all_ge_100001 n p hn hp hcyc hnontriv
  have ⟨hratio, hsand⟩ := eliahou_cycle_sandwich 100001 n p hn hp hcyc
    (fun j _ _ => hge j)
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hodd_ge : 971 ≤ oddSteps p n := by
    rcases Nat.lt_or_ge (oddSteps p n) 971 with hlt | hge
    · exfalso
      exact eliahou_excludes_o_le_970 (oddSteps p n) (evenSteps p n)
        hodd_pos (by omega) hratio hsand
    · exact hge
  have heven_ge : 1539 ≤ evenSteps p n := by
    rcases Nat.lt_or_ge (evenSteps p n) 1539 with hlt | hge
    · exact False.elim (eliahou_pow_contra (by omega) hodd_ge hratio)
    · exact hge
  have hsum := evenSteps_add_oddSteps p n
  exact ⟨hodd_ge, heven_ge, by omega⟩

end CollatzLean

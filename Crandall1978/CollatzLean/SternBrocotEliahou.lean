import CollatzLean.EliahouBound
import CollatzLean.Sieve500kA
import CollatzLean.Sieve500kB

namespace CollatzLean

/-!
# Phase 11C: `500,000` Verification, Stern–Brocot Eliahou Engine (`p ≥ 4,229`), and Steiner 1-Circuit Bound (`a ≥ 13,101`)

Combines:
1. `collatz_verified_up_to_500000` via `Sieve` (`≤ 100,000`), `ResidueTree` (`93.75%` symbolic density),
   and `Sieve500kA`/`Sieve500kB` (`97 ≤ m / 1024 < 489`).
2. Pure-integer Bernoulli & Stern–Brocot convergent inequalities (`stern_brocot_lower_conv_step`,
   `stern_brocot_eliahou_ineq`), pushing the global minimum Collatz cycle period unconditionally from
   `p ≥ 2,510` (`EliahouBound.lean`) up to **`p ≥ 4,229`** (`o ≥ 1,636`, `e ≥ 2,593`).
3. **`steiner_one_circuit_astronomical_bound`:** Combining `steiner_one_circuit_eq` with the
   `2^30 ≤ 2^a ∣ (n + 1)` threshold and `conv_665_1054` proves that any nontrivial 1-circuit cycle
   requires **`a ≥ 13,101`**, **`a + b ≥ 20,765`**, total Collatz period **`2a + b ≥ 33,866`**,
   and **`n ≥ 2 ^ 13101 - 1`**.
-/

/-- Machine-checked bounded convergence up to `500,000` using the reflected Mod-1024 sieve. -/
theorem collatz_verified_up_to_500000 :
    ∀ n, 1 ≤ n → n ≤ 500000 → CollatzReachesOne n := by
  refine stopping_time_implies_bounded 500000 ?_
  intro m hm2 hm500000
  rcases Nat.lt_or_ge m 100001 with hm_low | hm_high
  · obtain ⟨k, hk⟩ := collatz_verified_up_to_100000 m (by omega) (by omega)
    exact ⟨k, by rw [hk]; omega, by rw [hk]; omega⟩
  · rcases hsurv : surv1024.contains (m % 1024) with _ | _
    · exact (stopping_time_density_mod_1024).2 m hm2 hsurv
    · have hdm : 1024 * (m / 1024) + m % 1024 = m := by omega
      have hq1 : 97 ≤ m / 1024 := by omega
      have hq2 : m / 1024 < 489 := by omega
      rcases Nat.lt_or_ge (m / 1024) 293 with hq_low | hq_high
      · have hd := sieve500k_low_quots (m / 1024) (m % 1024) hq1 hq_low hsurv
        rw [hdm] at hd
        exact hd
      · have hd := sieve500k_high_quots (m / 1024) (m % 1024) hq_high hq2 hsurv
        rw [hdm] at hd
        exact hd

/-- No integer `n ∈ [1, 500,000]` can belong to a nontrivial Collatz cycle. -/
theorem no_nontrivial_cycle_up_to_500000 :
    ∀ n p, 1 ≤ n → n ≤ 500000 → 1 ≤ p → iterCollatz p n = n →
      n = 1 ∨ n = 2 ∨ n = 4 := by
  intro n p hn1 hn500000 hp hcyc
  exact periodic_reaches_one_in_trivial_cycle n p hp hcyc
    (collatz_verified_up_to_500000 n hn1 hn500000)

/-- Every element visited along any nontrivial Collatz cycle satisfies `500,001 ≤ iterCollatz j n`. -/
theorem nontrivial_cycle_all_ge_500001 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∀ j, 500001 ≤ iterCollatz j n := by
  intro j
  rcases Nat.lt_or_ge (iterCollatz j n) 500001 with hj_lt | hj_ge
  · exfalso
    have hj_pos : 1 ≤ iterCollatz j n := iterCollatz_pos j n hn
    obtain ⟨k, hk⟩ := collatz_verified_up_to_500000 (iterCollatz j n) hj_pos (by omega)
    have hreach_n : CollatzReachesOne n := ⟨j + k, by rw [iterCollatz_add]; exact hk⟩
    exact hnontriv (periodic_reaches_one_in_trivial_cycle n p hp hcyc hreach_n)
  · exact hj_ge

private theorem pow_le_pow_left_nat {a b m : Nat} (h : a ≤ b) : a ^ m ≤ b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_lt_pow_left_nat {a b m : Nat} (hm : 1 ≤ m) (h : a < b) : a ^ m < b ^ m := by
  cases m with
  | zero => omega
  | succ m' =>
    induction m' with
    | zero => rw [Nat.pow_one, Nat.pow_one]; exact h
    | succ m'' ih =>
      have h1 : a ^ (m'' + 1) < b ^ (m'' + 1) := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have hpos : 0 < b := by omega
      have ha_le : a ^ (m'' + 1) * a ≤ a ^ (m'' + 1) * b :=
        Nat.mul_le_mul_left _ (by omega)
      have hb_lt : a ^ (m'' + 1) * b < b ^ (m'' + 1) * b :=
        Nat.mul_lt_mul_of_pos_right h1 hpos
      exact Nat.lt_of_le_of_lt ha_le hb_lt

private theorem bernoulli_step_mul (Q k : Nat) (hk : k + 1 ≤ Q) :
    Q * (Q - (k + 1)) ≤ (Q - k) * (Q - 1) := by
  have hQ : Q = (Q - (k + 1)) + k + 1 := by omega
  have hQk : Q - k = (Q - (k + 1)) + 1 := by omega
  have hQ1 : Q - 1 = (Q - (k + 1)) + k := by omega
  rw [hQk, hQ1]
  have hL : Q * (Q - (k + 1)) = ((Q - (k + 1)) + k) * (Q - (k + 1)) + (Q - (k + 1)) := by
    calc
      Q * (Q - (k + 1)) = (((Q - (k + 1)) + k) + 1) * (Q - (k + 1)) := by
          rw [← hQ]
      _ = ((Q - (k + 1)) + k) * (Q - (k + 1)) + 1 * (Q - (k + 1)) := Nat.add_mul _ 1 _
      _ = ((Q - (k + 1)) + k) * (Q - (k + 1)) + (Q - (k + 1)) := by rw [Nat.one_mul]
  have hR : ((Q - (k + 1)) + 1) * ((Q - (k + 1)) + k) =
      ((Q - (k + 1)) + k) * (Q - (k + 1)) + (Q - (k + 1)) + k := by
    calc
      ((Q - (k + 1)) + 1) * ((Q - (k + 1)) + k)
          = (Q - (k + 1)) * ((Q - (k + 1)) + k) + 1 * ((Q - (k + 1)) + k) := Nat.add_mul _ 1 _
      _ = ((Q - (k + 1)) + k) * (Q - (k + 1)) + ((Q - (k + 1)) + k) := by
          rw [Nat.mul_comm (Q - (k + 1)) _, Nat.one_mul]
      _ = ((Q - (k + 1)) + k) * (Q - (k + 1)) + (Q - (k + 1)) + k := by omega
  rw [hL, hR]
  omega

/-- Pure-integer Bernoulli inequality: `Q^k * (Q - k) ≤ Q * (Q - 1)^k` for `k ≤ Q`. -/
theorem bernoulli_nat_pow (Q k : Nat) (hk : k ≤ Q) :
    Q ^ k * (Q - k) ≤ Q * (Q - 1) ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have ih' := ih (by omega)
    calc
      Q ^ (k + 1) * (Q - (k + 1))
          = (Q ^ k * Q) * (Q - (k + 1)) := by rw [Nat.pow_succ]
      _ = Q ^ k * (Q * (Q - (k + 1))) := Nat.mul_assoc _ _ _
      _ ≤ Q ^ k * ((Q - k) * (Q - 1)) :=
          Nat.mul_le_mul_left _ (bernoulli_step_mul Q k hk)
      _ = (Q ^ k * (Q - k)) * (Q - 1) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (Q * (Q - 1) ^ k) * (Q - 1) := Nat.mul_le_mul_right _ ih'
      _ = Q * (Q - 1) ^ (k + 1) := by rw [Nat.mul_assoc, ← Nat.pow_succ]

/-- Squared Bernoulli inequality extending valid exponent range to `k ≤ 2 * Q`. -/
theorem bernoulli_nat_pow_sq (Q k : Nat) (hk : k ≤ 2 * Q) :
    Q ^ k * ((Q - k / 2) * (Q - (k - k / 2))) ≤ (Q * Q) * (Q - 1) ^ k := by
  have hk1 : k / 2 ≤ Q := by omega
  have hk2 : k - k / 2 ≤ Q := by omega
  have hb1 := bernoulli_nat_pow Q (k / 2) hk1
  have hb2 := bernoulli_nat_pow Q (k - k / 2) hk2
  have hmul := Nat.mul_le_mul hb1 hb2
  have hsum : k / 2 + (k - k / 2) = k := by omega
  have hL : (Q ^ (k / 2) * (Q - k / 2)) * (Q ^ (k - k / 2) * (Q - (k - k / 2))) =
      Q ^ k * ((Q - k / 2) * (Q - (k - k / 2))) := by
    calc
      (Q ^ (k / 2) * (Q - k / 2)) * (Q ^ (k - k / 2) * (Q - (k - k / 2)))
          = (Q ^ (k / 2) * Q ^ (k - k / 2)) * ((Q - k / 2) * (Q - (k - k / 2))) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (Q - k / 2), ← Nat.mul_assoc]
      _ = Q ^ (k / 2 + (k - k / 2)) * ((Q - k / 2) * (Q - (k - k / 2))) := by
              rw [← Nat.pow_add]
      _ = Q ^ k * ((Q - k / 2) * (Q - (k - k / 2))) := by rw [hsum]
  have hR : (Q * (Q - 1) ^ (k / 2)) * (Q * (Q - 1) ^ (k - k / 2)) =
      (Q * Q) * (Q - 1) ^ k := by
    calc
      (Q * (Q - 1) ^ (k / 2)) * (Q * (Q - 1) ^ (k - k / 2))
          = (Q * Q) * ((Q - 1) ^ (k / 2) * (Q - 1) ^ (k - k / 2)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm ((Q - 1) ^ (k / 2)), ← Nat.mul_assoc]
      _ = (Q * Q) * (Q - 1) ^ (k / 2 + (k - k / 2)) := by rw [← Nat.pow_add]
      _ = (Q * Q) * (Q - 1) ^ k := by rw [hsum]
  rw [hL, hR] at hmul
  exact hmul

/-- Stern–Brocot lower-convergent gap inequality:
    if `2 ^ r < 3 ^ q` and `3 ^ o < 2 ^ e` (`1 ≤ o`), then `r * o + 1 ≤ q * e`. -/
theorem stern_brocot_lower_conv_step (q r o e : Nat) (ho : 1 ≤ o)
    (hcr : 2 ^ r < 3 ^ q) (hratio : 3 ^ o < 2 ^ e) :
    r * o + 1 ≤ q * e := by
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have h1 : 1 ≤ 2 ^ r := one_le_pow_pos 2 r (by omega)
      simp at hcr
    · exact hq
  have h1 : 2 ^ (r * o) < 3 ^ (q * o) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact pow_lt_pow_left_nat ho hcr
  have h2 : 3 ^ (q * o) < 2 ^ (q * e) := by
    rw [Nat.mul_comm q o, Nat.pow_mul 3 o q, Nat.mul_comm q e, Nat.pow_mul 2 e q]
    exact pow_lt_pow_left_nat hq hratio
  have hlt : 2 ^ (r * o) < 2 ^ (q * e) := Nat.lt_trans h1 h2
  rcases Nat.lt_or_ge (r * o) (q * e) with hlt' | hge'
  · omega
  · have hle := two_pow_mono_le hge'
    omega

/-- Stern–Brocot–Eliahou amplification inequality in pure integer arithmetic. -/
theorem stern_brocot_eliahou_ineq (M Q q r o e : Nat) (ho : 1 ≤ o) (_hq : 1 ≤ q)
    (_hQ : 1 ≤ Q) (hM : 1 ≤ M)
    (hcr : 2 ^ r < 3 ^ q) (hratio : 3 ^ o < 2 ^ e)
    (hsand : 2 ^ e * M ^ o ≤ (3 * M + 1) ^ o)
    (happrox : (3 * M + 1) ^ q * (Q - 1) ≤ 2 ^ r * M ^ q * Q) :
    2 ^ (q * e - r * o) * (Q - 1) ^ o ≤ Q ^ o := by
  have hstep := stern_brocot_lower_conv_step q r o e ho hcr hratio
  have h1 : (2 ^ e * M ^ o) ^ q ≤ ((3 * M + 1) ^ o) ^ q := pow_le_pow_left_nat hsand
  have h2 : ((3 * M + 1) ^ q * (Q - 1)) ^ o ≤ (2 ^ r * M ^ q * Q) ^ o :=
    pow_le_pow_left_nat happrox
  rw [Nat.mul_pow, ← Nat.pow_mul 2 e q, Nat.mul_comm e q,
      ← Nat.pow_mul (3 * M + 1) o q, Nat.mul_comm o q] at h1
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h2
  have hmid : (2 ^ (q * e) * (M ^ o) ^ q) * (Q - 1) ^ o ≤
      (3 * M + 1) ^ (q * o) * (Q - 1) ^ o :=
    Nat.mul_le_mul_right ((Q - 1) ^ o) h1
  have hM_swap : M ^ (q * o) = (M ^ o) ^ q := by
    rw [← Nat.pow_mul, Nat.mul_comm q o]
  rw [hM_swap] at h2
  have hchain : 2 ^ (q * e) * (M ^ o) ^ q * (Q - 1) ^ o ≤
      (2 ^ (r * o) * (M ^ o) ^ q) * Q ^ o := by
    calc
      2 ^ (q * e) * (M ^ o) ^ q * (Q - 1) ^ o ≤ (3 * M + 1) ^ (q * o) * (Q - 1) ^ o := hmid
      _ ≤ (2 ^ (r * o) * (M ^ o) ^ q) * Q ^ o := h2
  have hsplit : q * e = r * o + (q * e - r * o) := by omega
  rw [hsplit, Nat.pow_add] at hchain
  have hreassoc : (2 ^ (r * o) * 2 ^ (q * e - r * o)) * (M ^ o) ^ q * (Q - 1) ^ o =
      (2 ^ (r * o) * (M ^ o) ^ q) * (2 ^ (q * e - r * o) * (Q - 1) ^ o) := by
    calc
      (2 ^ (r * o) * 2 ^ (q * e - r * o)) * (M ^ o) ^ q * (Q - 1) ^ o
          = (2 ^ (r * o) * (M ^ o) ^ q) * 2 ^ (q * e - r * o) * (Q - 1) ^ o := by
              rw [Nat.mul_assoc (2 ^ (r * o)), Nat.mul_comm (2 ^ (q * e - r * o)),
                  ← Nat.mul_assoc (2 ^ (r * o))]
      _ = (2 ^ (r * o) * (M ^ o) ^ q) * (2 ^ (q * e - r * o) * (Q - 1) ^ o) := by
              rw [Nat.mul_assoc]
  rw [hreassoc] at hchain
  have hpos1 : 1 ≤ 2 ^ (r * o) := one_le_pow_pos 2 (r * o) (by omega)
  have hpos2 : 1 ≤ (M ^ o) ^ q := one_le_pow_pos (M ^ o) q (one_le_pow_pos M o hM)
  have hpos : 0 < 2 ^ (r * o) * (M ^ o) ^ q := by
    calc 0 < 1 * 1 := by decide
      _ ≤ 2 ^ (r * o) * (M ^ o) ^ q := Nat.mul_le_mul hpos1 hpos2
  exact Nat.le_of_mul_le_mul_left hchain hpos

set_option exponentiation.threshold 4096 in
private theorem conv_665_1054 :
    2 ^ 1054 < 3 ^ 665 ∧ 3 ^ 665 * 22906 < 2 ^ 1054 * 22907 := by
  decide

set_option exponentiation.threshold 4096 in
private theorem sb_500001_Q :
    (3 * 500001 + 1) ^ 665 * 2052 ≤ 2 ^ 1054 * 500001 ^ 665 * 2053 := by
  decide

set_option exponentiation.threshold 4096 in
private theorem sb_500001_t01 :
    (3 * 500001 + 1) ^ 306 < 2 ^ 485 * 500001 ^ 306 ∧
    (3 * 500001 + 1) ^ 971 < 2 ^ 1539 * 500001 ^ 971 := by
  decide

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
private theorem eliahou_500001_excl (o e : Nat) (ho1 : 1 ≤ o) (ho_lt : o < 1636)
    (hratio : 3 ^ o < 2 ^ e) (hsand : 2 ^ e * 500001 ^ o ≤ (3 * 500001 + 1) ^ o) :
    False := by
  have hgap : 1054 * o + 1 ≤ 665 * e :=
    stern_brocot_lower_conv_step 665 1054 o e ho1 conv_665_1054.1 hratio
  have hsb := stern_brocot_eliahou_ineq 500001 2053 665 1054 o e ho1 (by omega) (by omega) (by omega)
    conv_665_1054.1 hratio hsand sb_500001_Q
  have hD_cases : 665 * e - 1054 * o = 1 ∨ 2 ≤ 665 * e - 1054 * o := by omega
  rcases hD_cases with hD1 | hD2
  · have hsol : (o = 306 ∧ e = 485) ∨ (o = 971 ∧ e = 1539) := by omega
    rcases hsol with ⟨ho, he⟩ | ⟨ho, he⟩
    · rw [ho, he] at hsand
      have hlt0 := sb_500001_t01.1
      omega
    · rw [ho, he] at hsand
      have hlt1 := sb_500001_t01.2
      omega
  · have h4 : 4 ≤ 2 ^ (665 * e - 1054 * o) := by
      have : 2 ^ 2 ≤ 2 ^ (665 * e - 1054 * o) := two_pow_mono_le hD2
      have h22 : 2 ^ 2 = 4 := rfl
      omega
    have h4_mul : 4 * 2052 ^ o ≤ 2053 ^ o := by
      have hm := Nat.mul_le_mul_right (2052 ^ o) h4
      have h2052 : 2053 - 1 = 2052 := rfl
      rw [h2052] at hsb
      exact Nat.le_trans hm hsb
    have hbern := bernoulli_nat_pow_sq 2053 o (by omega)
    have h_low1 : 1236 ≤ 2053 - o / 2 := by omega
    have h_low2 : 1235 ≤ 2053 - (o - o / 2) := by omega
    have h_prod : 1236 * 1235 ≤ (2053 - o / 2) * (2053 - (o - o / 2)) :=
      Nat.mul_le_mul h_low1 h_low2
    have hbern' : 2053 ^ o * (1236 * 1235) ≤ 2053 * 2053 * 2052 ^ o := by
      have hl := Nat.mul_le_mul_left (2053 ^ o) h_prod
      exact Nat.le_trans hl (by rw [Nat.mul_assoc 2053 2053] at hbern ⊢; exact hbern)
    have hm1 : 4 * (2053 ^ o * (1236 * 1235)) ≤ 4 * (2053 * 2053 * 2052 ^ o) :=
      Nat.mul_le_mul_left 4 hbern'
    have hm2 : 4 * (2053 * 2053 * 2052 ^ o) = (2053 * 2053) * (4 * 2052 ^ o) := by
      rw [Nat.mul_left_comm 4 (2053 * 2053)]
    have hm3 : (2053 * 2053) * (4 * 2052 ^ o) ≤ (2053 * 2053) * 2053 ^ o :=
      Nat.mul_le_mul_left (2053 * 2053) h4_mul
    have hcomb := Nat.le_trans hm1 (by rw [hm2]; exact hm3)
    have hreord : 4 * (2053 ^ o * (1236 * 1235)) = (4 * (1236 * 1235)) * 2053 ^ o := by
      calc
        4 * (2053 ^ o * (1236 * 1235)) = 4 * ((1236 * 1235) * 2053 ^ o) := by
          rw [Nat.mul_comm (2053 ^ o) (1236 * 1235)]
        _ = (4 * (1236 * 1235)) * 2053 ^ o := (Nat.mul_assoc 4 (1236 * 1235) (2053 ^ o)).symm
    rw [hreord] at hcomb
    have hpos_2053 : 0 < 2053 ^ o := one_le_pow_pos 2053 o (by omega)
    have hfin : 4 * (1236 * 1235) ≤ 2053 * 2053 := Nat.le_of_mul_le_mul_right hcomb hpos_2053
    have hnum : 2053 * 2053 < 4 * (1236 * 1235) := by decide
    omega

/-- Global Minimum Cycle Period Theorem (`p ≥ 4,229`):
    combining `nontrivial_cycle_all_ge_500001` with `stern_brocot_eliahou_ineq` at `(665, 1054)`,
    any nontrivial Collatz cycle in `ℕ` must satisfy `1,636 ≤ oddSteps p n`,
    `2,593 ≤ evenSteps p n`, and total period `4,229 ≤ p`. -/
theorem nontrivial_cycle_min_period_4229 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    1636 ≤ oddSteps p n ∧ 2593 ≤ evenSteps p n ∧ 4229 ≤ p := by
  have hge := nontrivial_cycle_all_ge_500001 n p hn hp hcyc hnontriv
  have ⟨hratio, hsand⟩ := eliahou_cycle_sandwich 500001 n p hn hp hcyc
    (fun j _ _ => hge j)
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hgap : 1054 * oddSteps p n + 1 ≤ 665 * evenSteps p n :=
    stern_brocot_lower_conv_step 665 1054 (oddSteps p n) (evenSteps p n)
      hodd_pos conv_665_1054.1 hratio
  have hodd_ge : 1636 ≤ oddSteps p n := by
    rcases Nat.lt_or_ge (oddSteps p n) 1636 with hlt | hge_o
    · exact False.elim (eliahou_500001_excl (oddSteps p n) (evenSteps p n) hodd_pos hlt hratio hsand)
    · exact hge_o
  have heven_ge : 2593 ≤ evenSteps p n := by omega
  have hsum := evenSteps_add_oddSteps p n
  exact ⟨hodd_ge, heven_ge, by omega⟩

private theorem evenSteps_add (a b n : Nat) :
    evenSteps (a + b) n = evenSteps a n + evenSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [evenSteps]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := (Nat.add_assoc a b 1).symm
    rw [h1]
    simp only [evenSteps]
    rw [ih, iterCollatz_add]
    split <;> omega

private theorem oddSteps_add (a b n : Nat) :
    oddSteps (a + b) n = oddSteps a n + oddSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [oddSteps]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := (Nat.add_assoc a b 1).symm
    rw [h1]
    simp only [oddSteps]
    rw [ih, iterCollatz_add]
    split <;> omega

/-- Embeds a `1`-circuit shortcut cycle (`AllOddSteps a n`, `AllEvenSteps b`, `iterShortcut (a + b) n = n`)
    into an exact `2 * a + b` standard Collatz cycle preserving odd and even step counts. -/
theorem steiner_cycle_embeds_collatz (a b n : Nat)
    (hodd : AllOddSteps a n)
    (heven : AllEvenSteps b (iterShortcut a n))
    (hcyc : iterShortcut (a + b) n = n) :
    iterCollatz (2 * a + b) n = n ∧
    oddSteps (2 * a + b) n = a ∧
    evenSteps (2 * a + b) n = a + b := by
  have hrise : ∀ (k x : Nat), AllOddSteps k x →
      iterCollatz (2 * k) x = iterShortcut k x ∧
      oddSteps (2 * k) x = k ∧ evenSteps (2 * k) x = k := by
    intro k
    induction k with
    | zero => intro x _; simp [iterCollatz, iterShortcut, oddSteps, evenSteps]
    | succ k ih =>
      intro x hk
      obtain ⟨hxodd, hrest⟩ := hk
      have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
      have hev1 : (3 * x + 1) % 2 = 0 := by omega
      have hxne : x % 2 ≠ 0 := by omega
      have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by
        unfold collatzStep; split <;> omega
      have hsx : shortcutStep x = (3 * x + 1) / 2 := by
        unfold shortcutStep; split <;> omega
      have htwo_iter : iterCollatz 2 x = shortcutStep x := by
        simp only [iterCollatz, h1, h2, hsx]
      have htwo_odd : oddSteps 2 x = 1 := by
        simp [oddSteps, iterCollatz, h1, hxne, hev1]
      have htwo_ev : evenSteps 2 x = 1 := by
        simp [evenSteps, iterCollatz, h1, hxne, hev1]
      obtain ⟨hi, ho, he⟩ := ih (shortcutStep x) hrest
      have h2k : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [h2k, iterCollatz_add, oddSteps_add, evenSteps_add, htwo_iter, htwo_odd, htwo_ev,
          hi, ho, he]
      refine ⟨rfl, by omega, by omega⟩
  have hfall : ∀ (k x : Nat), AllEvenSteps k x →
      iterCollatz k x = iterShortcut k x ∧ oddSteps k x = 0 ∧ evenSteps k x = k := by
    intro k
    induction k with
    | zero => intro x _; simp [iterCollatz, iterShortcut, oddSteps, evenSteps]
    | succ k ih =>
      intro x hk
      obtain ⟨hxeven, hrest⟩ := hk
      have h1 : collatzStep x = x / 2 := by unfold collatzStep; split <;> omega
      have hsx : shortcutStep x = x / 2 := by unfold shortcutStep; split <;> omega
      have hone_iter : iterCollatz 1 x = shortcutStep x := by simp only [iterCollatz, h1, hsx]
      have hone_odd : oddSteps 1 x = 0 := by simp [oddSteps, iterCollatz, hxeven]
      have hone_ev : evenSteps 1 x = 1 := by simp [evenSteps, iterCollatz, hxeven]
      obtain ⟨hi, ho, he⟩ := ih (shortcutStep x) hrest
      have h1k : k + 1 = 1 + k := by omega
      rw [h1k, iterCollatz_add, oddSteps_add, evenSteps_add, hone_iter, hone_odd, hone_ev,
          hi, ho, he]
      have hsc : iterShortcut (1 + k) x = iterShortcut k (shortcutStep x) := by
        rw [iterShortcut_add 1 k x]
        rfl
      rw [hsc]
      refine ⟨rfl, by omega, by omega⟩
  obtain ⟨hr1, hr2, hr3⟩ := hrise a n hodd
  obtain ⟨hf1, hf2, hf3⟩ := hfall b (iterShortcut a n) heven
  rw [iterCollatz_add, oddSteps_add, evenSteps_add, hr1, hr2, hr3, hf1, hf2, hf3,
      ← iterShortcut_add, hcyc]
  exact ⟨rfl, by omega, by omega⟩

private theorem three_pow_mod_two (t : Nat) : (3 ^ t) % 2 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.pow_succ]; omega

private theorem two_pow_dvd_of_mul_three_pow_gen (a : Nat) :
    ∀ t m k, 2 ^ a * k = 3 ^ t * m → 2 ^ a ∣ m := by
  induction a with
  | zero =>
    intro _ m _ _
    simp
  | succ a ih =>
    intro t m k h
    have hpow2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow2, Nat.mul_assoc] at h
    have h3 : (3 ^ t) % 2 = 1 := three_pow_mod_two t
    have hm_even : m % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · exact hm0
      · have hodd_rhs : (3 ^ t * m) % 2 = 1 := by
          rw [Nat.mul_mod, h3, hm1]
        omega
    have hm_eq : m = 2 * (m / 2) := by omega
    have hdiv : 2 ^ a * k = 3 ^ t * (m / 2) := by
      have h' : 2 * (2 ^ a * k) = 2 * (3 ^ t * (m / 2)) := by
        calc
          2 * (2 ^ a * k) = 3 ^ t * (2 * (m / 2)) := by rw [← hm_eq]; exact h
          _ = 2 * (3 ^ t * (m / 2)) := Nat.mul_left_comm (3 ^ t) 2 (m / 2)
      omega
    obtain ⟨q, hq⟩ := ih t (m / 2) k hdiv
    refine ⟨q, ?_⟩
    calc
      m = 2 * (m / 2) := hm_eq
      _ = 2 * (2 ^ a * q) := by rw [hq]
      _ = 2 ^ (a + 1) * q := by rw [hpow2, Nat.mul_assoc]

private theorem two_pow_sub_le_of_le (x y k : Nat) (h1 : 2 ^ k ≤ 2 ^ x) (h2 : 2 ^ x ≤ y + 1) :
    2 ^ k - 1 ≤ y := by
  omega

set_option exponentiation.threshold 1024 in
private theorem bernoulli_2_30_665 :
    (2 ^ 30) ^ 665 * (2 ^ 30 - 665) ≤ 2 ^ 30 * (2 ^ 30 - 1) ^ 665 :=
  bernoulli_nat_pow (2 ^ 30) 665 (by decide)

private theorem steiner_13100_num_contra :
    2 ^ 30 * 22907 * 22907 < 2 * (16357 * 16357) * (2 ^ 30 - 665) := by
  decide

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
private theorem steiner_13100_excl (a b : Nat) (_ha : 1 ≤ a) (hlt_a : a < 13101)
    (h_ratio_30 : 2 ^ (a + b) * (2 ^ 30 - 1) ≤ 3 ^ a * 2 ^ 30)
    (hgap : 1054 * a + 1 ≤ 665 * (a + b)) : False := by
  have hp1 : (2 ^ (a + b) * (2 ^ 30 - 1)) ^ 665 ≤ (3 ^ a * 2 ^ 30) ^ 665 :=
    pow_le_pow_left_nat h_ratio_30
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm (a + b) 665, Nat.mul_comm a 665] at hp1
  have hconv_a : (3 ^ 665 * 22906) ^ a ≤ (2 ^ 1054 * 22907) ^ a :=
    pow_le_pow_left_nat (Nat.le_of_lt conv_665_1054.2)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hconv_a
  have hL_mul :
      2 ^ (665 * (a + b)) * (2 ^ 30 - 1) ^ 665 * 22906 ^ a ≤
        (3 ^ (665 * a) * (2 ^ 30) ^ 665) * 22906 ^ a :=
    Nat.mul_le_mul_right (22906 ^ a) hp1
  have hR_mul :
      (3 ^ (665 * a) * (2 ^ 30) ^ 665) * 22906 ^ a ≤
        (2 ^ (1054 * a) * 22907 ^ a) * (2 ^ 30) ^ 665 := by
    have hm := Nat.mul_le_mul_right ((2 ^ 30) ^ 665) hconv_a
    calc
      (3 ^ (665 * a) * (2 ^ 30) ^ 665) * 22906 ^ a
          = (3 ^ (665 * a) * 22906 ^ a) * (2 ^ 30) ^ 665 := by
              rw [Nat.mul_right_comm]
      _ ≤ (2 ^ (1054 * a) * 22907 ^ a) * (2 ^ 30) ^ 665 := hm
  have hcomb := Nat.le_trans hL_mul hR_mul
  have hsplitD : 665 * (a + b) = 1054 * a + (665 * (a + b) - 1054 * a) := by omega
  have hD_pos : 1 ≤ 665 * (a + b) - 1054 * a := by omega
  have h2D : 2 ≤ 2 ^ (665 * (a + b) - 1054 * a) := by
    have hm := two_pow_mono_le hD_pos
    have h21 : 2 ^ 1 = 2 := rfl
    omega
  rw [hsplitD, Nat.pow_add] at hcomb
  have hreL :
      (2 ^ (1054 * a) * 2 ^ (665 * (a + b) - 1054 * a)) * (2 ^ 30 - 1) ^ 665 * 22906 ^ a =
        2 ^ (1054 * a) * (2 ^ (665 * (a + b) - 1054 * a) * 22906 ^ a * (2 ^ 30 - 1) ^ 665) := by
    calc
      (2 ^ (1054 * a) * 2 ^ (665 * (a + b) - 1054 * a)) * (2 ^ 30 - 1) ^ 665 * 22906 ^ a
          = 2 ^ (1054 * a) * (2 ^ (665 * (a + b) - 1054 * a) * (2 ^ 30 - 1) ^ 665 * 22906 ^ a) := by
              rw [Nat.mul_assoc (2 ^ (1054 * a)), Nat.mul_assoc (2 ^ (1054 * a))]
      _ = 2 ^ (1054 * a) * (2 ^ (665 * (a + b) - 1054 * a) * 22906 ^ a * (2 ^ 30 - 1) ^ 665) := by
              rw [Nat.mul_right_comm (2 ^ (665 * (a + b) - 1054 * a))]
  have hreR :
      (2 ^ (1054 * a) * 22907 ^ a) * (2 ^ 30) ^ 665 =
        2 ^ (1054 * a) * (22907 ^ a * (2 ^ 30) ^ 665) := Nat.mul_assoc _ _ _
  rw [hreL, hreR] at hcomb
  have hpos2 : 0 < 2 ^ (1054 * a) := one_le_pow_pos 2 (1054 * a) (by omega)
  have hcancel := Nat.le_of_mul_le_mul_left hcomb hpos2
  have h2cancel :
      2 * 22906 ^ a * (2 ^ 30 - 1) ^ 665 ≤
        2 ^ (665 * (a + b) - 1054 * a) * 22906 ^ a * (2 ^ 30 - 1) ^ 665 :=
    Nat.mul_le_mul_right ((2 ^ 30 - 1) ^ 665) (Nat.mul_le_mul_right (22906 ^ a) h2D)
  have h_core : 2 * 22906 ^ a * (2 ^ 30 - 1) ^ 665 ≤ 22907 ^ a * (2 ^ 30) ^ 665 :=
    Nat.le_trans h2cancel hcancel
  have hbernA := bernoulli_nat_pow_sq 22907 a (by omega)
  have ha_low1 : 16357 ≤ 22907 - a / 2 := by omega
  have ha_low2 : 16357 ≤ 22907 - (a - a / 2) := by omega
  have ha_prod : 16357 * 16357 ≤ (22907 - a / 2) * (22907 - (a - a / 2)) :=
    Nat.mul_le_mul ha_low1 ha_low2
  have hbernA' : 22907 ^ a * (16357 * 16357) ≤ (22907 * 22907) * 22906 ^ a :=
    Nat.le_trans (Nat.mul_le_mul_left (22907 ^ a) ha_prod) hbernA
  have hbernB := bernoulli_2_30_665
  have hp_ab : (22907 ^ a * (16357 * 16357)) * ((2 ^ 30) ^ 665 * (2 ^ 30 - 665)) ≤
      ((22907 * 22907) * 22906 ^ a) * (2 ^ 30 * (2 ^ 30 - 1) ^ 665) :=
    Nat.mul_le_mul hbernA' hbernB
  have hp_2 := Nat.mul_le_mul_left 2 hp_ab
  have mul_four_swap : ∀ x y z w : Nat, (x * y) * (z * w) = (y * w) * (x * z) := by
    intro x y z w
    calc
      (x * y) * (z * w) = (x * y) * z * w := (Nat.mul_assoc (x * y) z w).symm
      _ = (x * y) * w * z := Nat.mul_right_comm (x * y) z w
      _ = (x * (y * w)) * z := by rw [Nat.mul_assoc x y w]
      _ = ((y * w) * x) * z := by rw [Nat.mul_comm x (y * w)]
      _ = (y * w) * (x * z) := Nat.mul_assoc (y * w) x z
  have h_scale_core :
      2 * (((22907 * 22907) * 22906 ^ a) * (2 ^ 30 * (2 ^ 30 - 1) ^ 665)) ≤
        (2 ^ 30 * 22907 * 22907) * (22907 ^ a * (2 ^ 30) ^ 665) := by
    have h_core' := Nat.mul_le_mul_left (2 ^ 30 * 22907 * 22907) h_core
    have hl_eq :
        2 * (((22907 * 22907) * 22906 ^ a) * (2 ^ 30 * (2 ^ 30 - 1) ^ 665)) =
          (2 ^ 30 * 22907 * 22907) * (2 * 22906 ^ a * (2 ^ 30 - 1) ^ 665) := by
      have pA : ((22907 * 22907) * 22906 ^ a) * (2 ^ 30 * (2 ^ 30 - 1) ^ 665) =
          (2 ^ 30 * (22907 * 22907)) * (22906 ^ a * (2 ^ 30 - 1) ^ 665) := by
        calc
          ((22907 * 22907) * 22906 ^ a) * (2 ^ 30 * (2 ^ 30 - 1) ^ 665)
              = (22907 * 22907) * (22906 ^ a * (2 ^ 30 * (2 ^ 30 - 1) ^ 665)) := Nat.mul_assoc _ _ _
          _ = (22907 * 22907) * (2 ^ 30 * (22906 ^ a * (2 ^ 30 - 1) ^ 665)) := by
                rw [Nat.mul_left_comm (22906 ^ a)]
          _ = (2 ^ 30 * (22907 * 22907)) * (22906 ^ a * (2 ^ 30 - 1) ^ 665) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (22907 * 22907) (2 ^ 30)]
      rw [pA, Nat.mul_left_comm 2 (2 ^ 30 * (22907 * 22907)),
          ← Nat.mul_assoc (2 ^ 30) 22907 22907,
          ← Nat.mul_assoc 2 (22906 ^ a) ((2 ^ 30 - 1) ^ 665)]
    rw [hl_eq]
    exact h_core'
  have hreL2 :
      2 * ((22907 ^ a * (16357 * 16357)) * ((2 ^ 30) ^ 665 * (2 ^ 30 - 665))) =
        (2 * (16357 * 16357) * (2 ^ 30 - 665)) * (22907 ^ a * (2 ^ 30) ^ 665) := by
    rw [mul_four_swap (22907 ^ a) (16357 * 16357) ((2 ^ 30) ^ 665) (2 ^ 30 - 665),
        ← Nat.mul_assoc 2, ← Nat.mul_assoc 2 (16357 * 16357) (2 ^ 30 - 665)]
  rw [hreL2] at hp_2
  have hcomb2 := Nat.le_trans hp_2 h_scale_core
  have hposA : 0 < 22907 ^ a := one_le_pow_pos 22907 a (by omega)
  have hposB : 0 < (2 ^ 30) ^ 665 := by
    have h230 : 1 ≤ 2 ^ 30 := one_le_pow_pos 2 30 (by omega)
    exact one_le_pow_pos (2 ^ 30) 665 (by omega)
  have hposR : 0 < 22907 ^ a * (2 ^ 30) ^ 665 := Nat.mul_pos hposA hposB
  have hfinal := Nat.le_of_mul_le_mul_right hcomb2 hposR
  exact Nat.not_le_of_lt steiner_13100_num_contra hfinal

set_option exponentiation.threshold 16384 in
/-- Steiner 1-Circuit Astronomical Lower Bound:
    combining `steiner_one_circuit_eq`, `2^a ∣ (n + 1)`, and `conv_665_1054` proves that any
    nontrivial 1-circuit Collatz cycle requires `13,101 ≤ a`, `20,765 ≤ a + b`,
    total Collatz period `33,866 ≤ 2 * a + b`, and `2 ^ 13101 - 1 ≤ n`. -/
theorem steiner_one_circuit_astronomical_bound (a b n : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hodd : AllOddSteps a n)
    (heven : AllEvenSteps b (iterShortcut a n))
    (hcyc : iterShortcut (a + b) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    13101 ≤ a ∧ 20765 ≤ a + b ∧ 33866 ≤ 2 * a + b ∧ 2 ^ 13101 - 1 ≤ n := by
  obtain ⟨hcol, hodd_cnt, heven_cnt⟩ := steiner_cycle_embeds_collatz a b n hodd heven hcyc
  have hp_pos : 1 ≤ 2 * a + b := by omega
  obtain ⟨ha1636, _, _⟩ := nontrivial_cycle_min_period_4229 n (2 * a + b) hn hp_pos hcol hnontriv
  rw [hodd_cnt] at ha1636
  have hrise := steiner_rising_chain a n hodd
  have hdvd : 2 ^ a ∣ n + 1 := two_pow_dvd_of_mul_three_pow_gen a a (n + 1) (iterShortcut a n + 1) hrise
  obtain ⟨q_div, hq_div⟩ := hdvd
  have hq_pos : 1 ≤ q_div := by
    cases q_div with
    | zero => simp at hq_div
    | succ q' => omega
  have h2a_le_n1 : 2 ^ a ≤ n + 1 := by
    have hmul : 2 ^ a * 1 ≤ 2 ^ a * q_div := Nat.mul_le_mul_left _ hq_pos
    omega
  have h2_30_le_2a : 2 ^ 30 ≤ 2 ^ a := two_pow_mono_le (by omega)
  have hn_ge_30 : 2 ^ 30 - 1 ≤ n := by omega
  have h1c := steiner_one_circuit_eq a b n hodd heven hcyc
  have h2a_pos : 1 ≤ 2 ^ a := one_le_pow_pos 2 a (by omega)
  have hlt_main : 2 ^ (a + b) * n ≤ 3 ^ a * (n + 1) := by
    have hrhs : 3 ^ a * n + 3 ^ a = 3 ^ a * (n + 1) := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have h_n1_step : (n + 1) * (2 ^ 30 - 1) ≤ n * 2 ^ 30 := by
    have h2_30_pos : 1 ≤ 2 ^ 30 := one_le_pow_pos 2 30 (by omega)
    calc
      (n + 1) * (2 ^ 30 - 1) = n * (2 ^ 30 - 1) + (2 ^ 30 - 1) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n * (2 ^ 30 - 1) + n := Nat.add_le_add_left hn_ge_30 _
      _ = n * (2 ^ 30 - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = n * 2 ^ 30 := by rw [Nat.sub_add_cancel h2_30_pos]
  have hmul_30 : n * (2 ^ (a + b) * (2 ^ 30 - 1)) ≤ n * (3 ^ a * 2 ^ 30) := by
    have hm := Nat.mul_le_mul_right (2 ^ 30 - 1) hlt_main
    have hr := Nat.mul_le_mul_left (3 ^ a) h_n1_step
    rw [Nat.mul_assoc (3 ^ a) (n + 1) (2 ^ 30 - 1)] at hm
    have hc := Nat.le_trans hm hr
    calc
      n * (2 ^ (a + b) * (2 ^ 30 - 1))
          = (2 ^ (a + b) * n) * (2 ^ 30 - 1) := by
              rw [Nat.mul_comm (2 ^ (a + b)) n, Nat.mul_assoc]
      _ ≤ 3 ^ a * (n * 2 ^ 30) := hc
      _ = n * (3 ^ a * 2 ^ 30) := Nat.mul_left_comm (3 ^ a) n (2 ^ 30)
  have h_ratio_30 : 2 ^ (a + b) * (2 ^ 30 - 1) ≤ 3 ^ a * 2 ^ 30 :=
    Nat.le_of_mul_le_mul_left hmul_30 hn
  have h3a_lt_2ab : 3 ^ a < 2 ^ (a + b) := by
    have hr := cycle_ratio_bound n (2 * a + b) hn hp_pos hcol
    rw [hodd_cnt, heven_cnt] at hr
    exact hr
  have hgap : 1054 * a + 1 ≤ 665 * (a + b) :=
    stern_brocot_lower_conv_step 665 1054 a (a + b) ha conv_665_1054.1 h3a_lt_2ab
  have ha_ge : 13101 ≤ a := by
    rcases Nat.lt_or_ge a 13101 with hlt_a | hge_a
    · exact False.elim (steiner_13100_excl a b ha hlt_a h_ratio_30 hgap)
    · exact hge_a
  have hab_ge : 20765 ≤ a + b := by omega
  have h2ab_ge : 33866 ≤ 2 * a + b := by omega
  have hn_bound : 2 ^ 13101 - 1 ≤ n :=
    two_pow_sub_le_of_le a n 13101 (two_pow_mono_le ha_ge) h2a_le_n1
  exact ⟨ha_ge, hab_ge, h2ab_ge, hn_bound⟩

end CollatzLean

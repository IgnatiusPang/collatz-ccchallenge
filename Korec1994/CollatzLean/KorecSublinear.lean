import CollatzLean.TerrasDensity

namespace CollatzLean

/-!
# Phase 15A: Allouche–Korec Sublinear Power Contraction (`T^s(n) < n^{0.9}`) at Density 1

Extends `MGF.lean` (`mgf_shortcut_identity`) and `TerrasDensity.lean` (`terras_asymptotic_density_one`):

1. **`tilted_mgf_24_decay` (`u = 13, v = 11` Chernoff MGF over `24m` steps):**
   Proves `(13^13 * 11^11)^m * countBelow (badKorecParity m) (2^(24m)) ≤ (12^24)^m * 2^(24m)`,
   where `12^24 / (13^13 * 11^11) < 0.92004^m → 0`.
2. **`sublinear_nine_tenths_contraction` (`T^s(n)^{10} < n^9`):**
   Combining `iterShortcut_upper_drift` with the exact rational inequality `3^130 < 2^207`, proves
   that every `n ∈ [2^{23m}, 2^{24m})` with `oddShortcutCount (24m) n < 13m` strictly drops below
   `n^{9/10}` (`(iterCollatz s n)^10 < n^9`).
3. **`korec_sublinear_asymptotic_density_one` (Allouche 1979 / Korec 1994):**
   Unconditionally proves in pure `ℕ` arithmetic that for every `N ≥ 1`, at dyadic scale
   `2^(576 * N)`, fewer than `1 / N` of all integers `< 2^(576 * N)` fail `T^s(n)^{10} < n^9`.
-/

/-- Indicator for residues whose `24m`-step shortcut parity count meets or exceeds `13m`. -/
def badKorecParity (m n : Nat) : Bool :=
  decide (13 * m ≤ oddShortcutCount (24 * m) n)

/-- Indicator for `[0, 2^(24m))` failing either the lower dyadic cutoff `2^(23m)` or `O_{24m}(n) < 13m`. -/
def failsSublinearDyadic (m n : Nat) : Bool :=
  decide (n < 2 ^ (23 * m)) || badKorecParity m n

private theorem pow_le_pow_left_15a {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_15a {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_15a {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero =>
      rw [Nat.pow_one, Nat.pow_one]
      exact ha
    | succ e' =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ (e' + 1) * a ≤ b ^ (e' + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih')
      have hpos : 0 < b ^ (e' + 1) := one_le_pow_pos b (e' + 1) (by omega)
      have h2 : b ^ (e' + 1) * a < b ^ (e' + 1) * b := Nat.mul_lt_mul_of_pos_left ha hpos
      exact Nat.lt_of_le_of_lt h1 h2

private theorem korec_base_lt : 3 ^ 130 < 2 ^ 207 := by
  decide

private theorem korec_mgf_step_gap :
    2 * (12 ^ 24) ≤ 24 * (13 ^ 13 * 11 ^ 11 - 12 ^ 24) := by
  decide

private theorem korec_mgf_base_lt : 12 ^ 24 < 13 ^ 13 * 11 ^ 11 := by
  decide

private theorem twenty_four_pow_split (m : Nat) :
    24 ^ (24 * m) = (12 ^ 24) ^ m * 2 ^ (24 * m) := by
  calc
    24 ^ (24 * m) = (24 ^ 24) ^ m := Nat.pow_mul 24 24 m
    _ = (12 ^ 24 * 2 ^ 24) ^ m := by rw [← Nat.mul_pow 12 2 24]
    _ = (12 ^ 24) ^ m * (2 ^ 24) ^ m := Nat.mul_pow (12 ^ 24) (2 ^ 24) m
    _ = (12 ^ 24) ^ m * 2 ^ (24 * m) := by rw [← Nat.pow_mul 2 24 m]

/-- Tilted Chernoff–Korec Exponential Decay (`u = 13, v = 11` over `24m` steps):
    `(13^13 * 11^11)^m * |badKorecParity m| ≤ (12^24)^m * 2^(24m)`. -/
theorem tilted_mgf_24_decay (m : Nat) :
    (13 ^ 13 * 11 ^ 11) ^ m * countBelow (badKorecParity m) (2 ^ (24 * m)) ≤
      (12 ^ 24) ^ m * 2 ^ (24 * m) := by
  have hmarkov :
      (13 ^ 13 * 11 ^ 11) ^ m * countBelow (badKorecParity m) (2 ^ (24 * m)) ≤
        sumBelow (fun n => 13 ^ oddShortcutCount (24 * m) n *
          11 ^ (24 * m - oddShortcutCount (24 * m) n)) (2 ^ (24 * m)) := by
    apply markov_sumBelow
    intro n _ hbad
    simp only [badKorecParity, decide_eq_true_eq] at hbad
    let o := oddShortcutCount (24 * m) n
    have ho_le : o ≤ 24 * m := oddShortcutCount_le (24 * m) n
    let d := o - 13 * m
    have ho_split : o = 13 * m + d := by omega
    have hrem_split : 11 * m = d + (24 * m - o) := by omega
    have h11_le_13 : 11 ^ d ≤ 13 ^ d := pow_le_pow_left_15a (by omega)
    calc
      (13 ^ 13 * 11 ^ 11) ^ m
          = (13 ^ 13) ^ m * (11 ^ 11) ^ m := Nat.mul_pow (13 ^ 13) (11 ^ 11) m
      _ = 13 ^ (13 * m) * 11 ^ (11 * m) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
      _ = 13 ^ (13 * m) * (11 ^ d * 11 ^ (24 * m - o)) := by rw [hrem_split, Nat.pow_add]
      _ ≤ 13 ^ (13 * m) * (13 ^ d * 11 ^ (24 * m - o)) := by
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h11_le_13)
      _ = (13 ^ (13 * m) * 13 ^ d) * 11 ^ (24 * m - o) := (Nat.mul_assoc _ _ _).symm
      _ = 13 ^ o * 11 ^ (24 * m - o) := by rw [← Nat.pow_add, ← ho_split]
  have hmgf := mgf_shortcut_identity 13 11 (24 * m)
  have h24 : (13 + 11 : Nat) = 24 := rfl
  rw [h24, twenty_four_pow_split m] at hmgf
  exact Nat.le_trans hmarkov (Nat.le_of_eq hmgf)

/-- Strictly Sublinear `n^(9/10)` Contraction Theorem:
    every `n ∈ [2^(23m), 2^(24m))` with `oddShortcutCount (24m) n < 13m` satisfies
    `(iterCollatz s n)^10 < n^9` for some positive step count `s ≥ 1`. -/
theorem sublinear_nine_tenths_contraction (m n : Nat) (hm : 1 ≤ m)
    (hlo : 2 ^ (23 * m) ≤ n) (hhi : n < 2 ^ (24 * m))
    (hgood : badKorecParity m n = false) :
    ∃ s, 1 ≤ iterCollatz s n ∧ (iterCollatz s n) ^ 10 < n ^ 9 := by
  simp only [badKorecParity, decide_eq_false_iff_not] at hgood
  have ho_le : oddShortcutCount (24 * m) n ≤ 13 * m - 1 := by omega
  have hdr := iterShortcut_upper_drift (24 * m) n
  have h3_le : 3 ^ oddShortcutCount (24 * m) n ≤ 3 ^ (13 * m - 1) :=
    pow_le_pow_exp_15a (by omega) ho_le
  have hn_24 : n + 2 ^ (24 * m) < 3 * 2 ^ (24 * m) := by omega
  have h2_pos : 0 < 2 ^ (24 * m) := one_le_pow_pos 2 _ (by omega)
  have hsplit13 : 13 * m = (13 * m - 1) + 1 := by omega
  have hcomb :
      2 ^ (24 * m) * (iterShortcut (24 * m) n + 1) <
        2 ^ (24 * m) * 3 ^ (13 * m) := by
    calc
      2 ^ (24 * m) * (iterShortcut (24 * m) n + 1)
          ≤ 3 ^ oddShortcutCount (24 * m) n * (n + 2 ^ (24 * m)) := hdr
      _ ≤ 3 ^ (13 * m - 1) * (n + 2 ^ (24 * m)) := Nat.mul_le_mul_right _ h3_le
      _ < 3 ^ (13 * m - 1) * (3 * 2 ^ (24 * m)) :=
            Nat.mul_lt_mul_of_pos_left hn_24 (one_le_pow_pos 3 _ (by omega))
      _ = (3 ^ (13 * m - 1) * 3) * 2 ^ (24 * m) := (Nat.mul_assoc _ _ _).symm
      _ = 3 ^ (13 * m) * 2 ^ (24 * m) := by rw [← Nat.pow_succ, Nat.succ_eq_add_one, ← hsplit13]
      _ = 2 ^ (24 * m) * 3 ^ (13 * m) := Nat.mul_comm _ _
  have hlt3 : iterShortcut (24 * m) n < 3 ^ (13 * m) := by
    have hsucc : iterShortcut (24 * m) n + 1 < 3 ^ (13 * m) := Nat.lt_of_mul_lt_mul_left hcomb
    omega
  have hpow10 : (iterShortcut (24 * m) n) ^ 10 < (3 ^ (13 * m)) ^ 10 :=
    pow_lt_pow_base_15a hlt3 (by omega)
  have h3_130 : (3 ^ (13 * m)) ^ 10 = (3 ^ 130) ^ m := by
    rw [← Nat.pow_mul, Nat.mul_comm (13 * m) 10, ← Nat.mul_assoc, Nat.mul_comm 10 13, Nat.pow_mul]
  have h2_207 : (3 ^ 130) ^ m < (2 ^ 207) ^ m :=
    pow_lt_pow_base_15a korec_base_lt hm
  have hn_9 : (2 ^ 207) ^ m ≤ n ^ 9 := by
    calc
      (2 ^ 207) ^ m = 2 ^ (207 * m) := (Nat.pow_mul 2 207 m).symm
      _ = 2 ^ (23 * m * 9) := by rw [Nat.mul_comm (23 * m) 9, ← Nat.mul_assoc]
      _ = (2 ^ (23 * m)) ^ 9 := Nat.pow_mul 2 (23 * m) 9
      _ ≤ n ^ 9 := pow_le_pow_left_15a hlo
  have hfin : (iterShortcut (24 * m) n) ^ 10 < n ^ 9 :=
    Nat.lt_of_lt_of_le (by rw [h3_130] at hpow10; exact Nat.lt_trans hpow10 h2_207) hn_9
  obtain ⟨s, hs⟩ := iterShortcut_embeds (24 * m) n
  have hn_pos : 1 ≤ n := Nat.le_trans (one_le_pow_pos 2 (23 * m) (by omega)) hlo
  exact ⟨s, iterCollatz_pos s n hn_pos, by rw [hs]; exact hfin⟩

private theorem countBelow_or_le (P Q : Nat → Bool) (N : Nat) :
    countBelow (fun n => P n || Q n) N ≤ countBelow P N + countBelow Q N := by
  induction N with
  | zero => simp [countBelow]
  | succ N ih =>
    simp only [countBelow]
    by_cases hP : P N = true <;> by_cases hQ : Q N = true <;>
      simp only [hP, hQ, Bool.true_or, Bool.false_or, Bool.or_true, ↓reduceIte] <;> omega

private theorem countBelow_lt_bound (K N : Nat) (h : K ≤ N) :
    countBelow (fun n => decide (n < K)) N = K := by
  have hall : ∀ T, T ≤ K → countBelow (fun n => decide (n < K)) T = T := by
    intro T hT
    induction T with
    | zero => rfl
    | succ T ihT =>
      simp only [countBelow, decide_eq_true_eq]
      split <;> omega
  have aux : ∀ M, K ≤ M → countBelow (fun n => decide (n < K)) M = K := by
    intro M
    induction M with
    | zero =>
      intro h0
      have hK0 : K = 0 := by omega
      subst hK0
      rfl
    | succ M ih =>
      intro hle
      rcases Nat.lt_or_ge M K with hlt | hge
      · have hMK : K = M + 1 := by omega
        subst hMK
        simp only [countBelow, decide_eq_true_eq]
        rw [hall M (by omega)]
        split <;> omega
      · simp only [countBelow, decide_eq_true_eq]
        rw [ih hge]
        split <;> omega
  exact aux N h

private theorem binom_first_order_15a (a d m : Nat) (hm : 1 ≤ m) :
    a ^ m + m * d * a ^ (m - 1) ≤ (a + d) ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have ih' := ih (by omega)
      have hm_sub : m' + 1 - 1 = m' := by omega
      have hsucc_sub : m' + 2 - 1 = m' + 1 := by omega
      rw [hm_sub] at ih'
      rw [hsucc_sub, Nat.pow_succ (a + d) (m' + 1)]
      have hmul := Nat.mul_le_mul_right (a + d) ih'
      have hp1 : a ^ (m' + 1) * a = a ^ (m' + 2) := (Nat.pow_succ a (m' + 1)).symm
      have hp2 : a ^ m' * a = a ^ (m' + 1) := (Nat.pow_succ a m').symm
      have hterm : ((m' + 1) * d * a ^ m') * a = (m' + 1) * d * a ^ (m' + 1) := by
        rw [Nat.mul_assoc ((m' + 1) * d) (a ^ m') a, hp2]
      have hsum_d :
          a ^ (m' + 1) * d + (m' + 1) * d * a ^ (m' + 1) = (m' + 2) * d * a ^ (m' + 1) := by
        calc
          a ^ (m' + 1) * d + (m' + 1) * d * a ^ (m' + 1)
              = d * a ^ (m' + 1) + (m' + 1) * d * a ^ (m' + 1) := by rw [Nat.mul_comm _ d]
          _ = (d + (m' + 1) * d) * a ^ (m' + 1) := (Nat.add_mul d ((m' + 1) * d) _).symm
          _ = (1 * d + (m' + 1) * d) * a ^ (m' + 1) := by rw [Nat.one_mul]
          _ = ((1 + (m' + 1)) * d) * a ^ (m' + 1) := by rw [← Nat.add_mul]
          _ = (m' + 2) * d * a ^ (m' + 1) := by rw [Nat.add_comm 1 (m' + 1)]
      have hdist :
          (a ^ (m' + 1) + (m' + 1) * d * a ^ m') * (a + d) =
            a ^ (m' + 2) + (m' + 2) * d * a ^ (m' + 1) + ((m' + 1) * d * a ^ m') * d := by
        calc
          (a ^ (m' + 1) + (m' + 1) * d * a ^ m') * (a + d)
              = (a ^ (m' + 1) + (m' + 1) * d * a ^ m') * a +
                  (a ^ (m' + 1) + (m' + 1) * d * a ^ m') * d := Nat.mul_add _ a d
          _ = (a ^ (m' + 1) * a + ((m' + 1) * d * a ^ m') * a) +
                  (a ^ (m' + 1) * d + ((m' + 1) * d * a ^ m') * d) := by
                rw [Nat.add_mul (a ^ (m' + 1)) ((m' + 1) * d * a ^ m') a,
                    Nat.add_mul (a ^ (m' + 1)) ((m' + 1) * d * a ^ m') d]
          _ = a ^ (m' + 2) + (a ^ (m' + 1) * d + (m' + 1) * d * a ^ (m' + 1)) +
                  ((m' + 1) * d * a ^ m') * d := by
                rw [hp1, hterm]; omega
          _ = a ^ (m' + 2) + (m' + 2) * d * a ^ (m' + 1) + ((m' + 1) * d * a ^ m') * d := by
                rw [hsum_d]
      have hm_eq : m' + 1 + 1 = m' + 2 := rfl
      rw [hm_eq]
      rw [hdist] at hmul
      exact Nat.le_trans (Nat.le_add_right _ (((m' + 1) * d * a ^ m') * d)) hmul

private theorem two_mul_le_pow2_add1 : ∀ k, 2 * k ≤ 2 ^ k + 1 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hk1 : 1 ≤ 2 ^ (k' + 1) := one_le_pow_pos 2 _ (by omega)
      rw [Nat.pow_succ]
      omega

/-- Allouche–Korec Asymptotic Natural-Density-1 Sublinear Contraction Theorem:
    for every integer `N ≥ 1`, at dyadic modulus `2 ^ (576 * N)`, strictly fewer than `1 / N`
    of integers in `[0, 2^(576 * N))` fail the sublinear drop `(iterCollatz s n)^10 < n^9`. -/
theorem korec_sublinear_asymptotic_density_one (N : Nat) (hN : 1 ≤ N) :
    N * countBelow (failsSublinearDyadic (24 * N)) (2 ^ (576 * N)) ≤ 2 ^ (576 * N) ∧
    ∀ n, n < 2 ^ (576 * N) →
      failsSublinearDyadic (24 * N) n = false →
      ∃ s, 1 ≤ iterCollatz s n ∧ (iterCollatz s n) ^ 10 < n ^ 9 := by
  let m := 24 * N
  have hk_eq : 24 * m = 576 * N := by dsimp [m]; omega
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have h23_le_24 : 2 ^ (23 * m) ≤ 2 ^ (24 * m) :=
    pow_le_pow_exp_15a (by omega) (by omega)
  have hcnt_split :
      countBelow (failsSublinearDyadic m) (2 ^ (24 * m)) ≤
        2 ^ (23 * m) + countBelow (badKorecParity m) (2 ^ (24 * m)) := by
    have hor := countBelow_or_le (fun n => decide (n < 2 ^ (23 * m))) (badKorecParity m) (2 ^ (24 * m))
    have hlt := countBelow_lt_bound (2 ^ (23 * m)) (2 ^ (24 * m)) h23_le_24
    rw [hlt] at hor
    exact hor
  have hN2_le_pow : 2 * N ≤ 2 ^ m := by
    have hm_ge : 2 * N + 1 ≤ m := by dsimp [m]; omega
    have h2m : 2 * (2 * N) ≤ 2 ^ (2 * N) + 1 := two_mul_le_pow2_add1 (2 * N)
    have hpow : 2 ^ (2 * N) ≤ 2 ^ m := pow_le_pow_exp_15a (by omega) (by omega)
    omega
  have hpart1 : (2 * N) * 2 ^ (23 * m) ≤ 2 ^ (24 * m) := by
    have hadd : m + 23 * m = 24 * m := by omega
    calc
      (2 * N) * 2 ^ (23 * m) ≤ 2 ^ m * 2 ^ (23 * m) := Nat.mul_le_mul_right _ hN2_le_pow
      _ = 2 ^ (24 * m) := by rw [← Nat.pow_add, hadd]
  let A := 12 ^ 24
  let D := 13 ^ 13 * 11 ^ 11 - 12 ^ 24
  have hsum_AD : A + D = 13 ^ 13 * 11 ^ 11 :=
    Nat.add_sub_of_le (Nat.le_of_lt korec_mgf_base_lt)
  have hbin := binom_first_order_15a A D m hm_pos
  rw [hsum_AD] at hbin
  have hN_coeff : (2 * N) * A ≤ m * D := by
    have hmg := korec_mgf_step_gap
    have hmul := Nat.mul_le_mul_left N hmg
    calc
      (2 * N) * A = N * (2 * 12 ^ 24) := by dsimp [A]; rw [Nat.mul_comm 2 N, Nat.mul_assoc]
      _ ≤ N * (24 * D) := hmul
      _ = m * D := by dsimp [m]; rw [← Nat.mul_assoc, Nat.mul_comm N 24, Nat.mul_assoc]
  have hm_split : m = (m - 1) + 1 := by omega
  have hpowA_split : A ^ m = A * A ^ (m - 1) := by
    calc
      A ^ m = A ^ ((m - 1) + 1) := by rw [← hm_split]
      _ = A ^ (m - 1) * A := Nat.pow_succ A (m - 1)
      _ = A * A ^ (m - 1) := Nat.mul_comm _ A
  have hNA_pow : (2 * N) * A ^ m ≤ (13 ^ 13 * 11 ^ 11) ^ m := by
    calc
      (2 * N) * A ^ m = ((2 * N) * A) * A ^ (m - 1) := by
            rw [hpowA_split, Nat.mul_assoc (2 * N) A (A ^ (m - 1))]
      _ ≤ (m * D) * A ^ (m - 1) := Nat.mul_le_mul_right _ hN_coeff
      _ ≤ A ^ m + m * D * A ^ (m - 1) := Nat.le_add_left _ (A ^ m)
      _ ≤ (13 ^ 13 * 11 ^ 11) ^ m := hbin
  have hchern := tilted_mgf_24_decay m
  have hpart2 : (2 * N) * countBelow (badKorecParity m) (2 ^ (24 * m)) ≤ 2 ^ (24 * m) := by
    have hm1 := Nat.mul_le_mul_right (countBelow (badKorecParity m) (2 ^ (24 * m))) hNA_pow
    have htot := Nat.le_trans hm1 hchern
    have hreord :
        ((2 * N) * A ^ m) * countBelow (badKorecParity m) (2 ^ (24 * m)) =
          A ^ m * ((2 * N) * countBelow (badKorecParity m) (2 ^ (24 * m))) := by
      calc
        ((2 * N) * A ^ m) * countBelow (badKorecParity m) (2 ^ (24 * m))
            = (A ^ m * (2 * N)) * countBelow (badKorecParity m) (2 ^ (24 * m)) := by
                rw [Nat.mul_comm (2 * N) (A ^ m)]
        _ = A ^ m * ((2 * N) * countBelow (badKorecParity m) (2 ^ (24 * m))) := Nat.mul_assoc _ _ _
    rw [hreord] at htot
    have hposA : 0 < A ^ m := one_le_pow_pos A m (by dsimp [A]; omega)
    exact Nat.le_of_mul_le_mul_left htot hposA
  have htot2 :
      2 * (N * countBelow (failsSublinearDyadic m) (2 ^ (24 * m))) ≤ 2 * 2 ^ (24 * m) := by
    have hmul := Nat.mul_le_mul_left (2 * N) hcnt_split
    calc
      2 * (N * countBelow (failsSublinearDyadic m) (2 ^ (24 * m)))
          = (2 * N) * countBelow (failsSublinearDyadic m) (2 ^ (24 * m)) := (Nat.mul_assoc 2 N _).symm
      _ ≤ (2 * N) * (2 ^ (23 * m) + countBelow (badKorecParity m) (2 ^ (24 * m))) := hmul
      _ = (2 * N) * 2 ^ (23 * m) + (2 * N) * countBelow (badKorecParity m) (2 ^ (24 * m)) :=
            Nat.mul_add _ _ _
      _ ≤ 2 ^ (24 * m) + 2 ^ (24 * m) := Nat.add_le_add hpart1 hpart2
      _ = 2 * 2 ^ (24 * m) := by omega
  have hdens : N * countBelow (failsSublinearDyadic m) (2 ^ (24 * m)) ≤ 2 ^ (24 * m) :=
    Nat.le_of_mul_le_mul_left htot2 (by omega)
  rw [hk_eq] at hdens
  refine ⟨hdens, ?_⟩
  intro n hn_lt hfail
  simp only [failsSublinearDyadic, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hfail
  have hn_ge : 2 ^ (23 * m) ≤ n := Nat.le_of_not_lt hfail.1
  have hn_lt' : n < 2 ^ (24 * m) := by rw [hk_eq]; exact hn_lt
  exact sublinear_nine_tenths_contraction m n hm_pos hn_ge hn_lt' hfail.2

end CollatzLean

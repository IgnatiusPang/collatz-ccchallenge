import CollatzLean.KorecSublinear

namespace CollatzLean

/-!
# Phase 16A: Korec's Universal `log₄(3)` Sublinear Contraction Theorem

Generalizes `KorecSublinear.lean` (`n^{9/10}`) to **every** rational exponent `p / q > log₄ 3`:

1. **`universal_mgf_tilt_gap`:**
   For every half-block `B ≥ 2`, `B^(2B) + B^(2B - 1) ≤ (B + 1)^(B + 1) * (B - 1)^(B - 1)`.
2. **`general_tilted_mgf_decay`:**
   `((B + 1)^(B + 1) * (B - 1)^(B - 1))^m * countBelow (badBlockParity B m) (2^(2Bm)) ≤ (B^(2B))^m * 2^(2Bm)`.
3. **`sublinear_pq_contraction` & `korec_arbitrary_exponent_density_one`:**
   For **every** `p, q ≥ 1` with `3^q < 4^p`, `(iterCollatz s n)^q < n^p` holds across asymptotic
   natural density `1` of all positive integers (`log₄ 3 ≈ 0.792481...` optimal Korec threshold).
4. Concrete instantiations: **`sublinear_four_fifths_density_one`** (`n^{0.80}`) and
   **`sublinear_793_1000_density_one`** (`n^{0.793}`).
-/

/-- Indicator for residues whose `2 B m`-step shortcut odd count meets or exceeds `(B + 1) m`. -/
def badBlockParity (B m n : Nat) : Bool :=
  decide ((B + 1) * m ≤ oddShortcutCount (2 * B * m) n)

/-- Indicator for `[0, 2^(2Bm))` failing either `2^((2B-1)m) ≤ n` or `O_{2Bm}(n) < (B+1)m`. -/
def failsSublinearBlock (B m n : Nat) : Bool :=
  decide (n < 2 ^ ((2 * B - 1) * m)) || badBlockParity B m n

/-- Effective half-block parameter `B(p, q) = (p + 2q + 2) * 3^q` satisfying `3^(q(B+1)) < 2^(p(2B-1))`. -/
def korecBlockHalf (p q : Nat) : Nat :=
  (p + 2 * q + 2) * 3 ^ q

private theorem pow_le_pow_left_16a {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_16a {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_16a {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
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

private theorem binom_first_order_16a (a d m : Nat) (hm : 1 ≤ m) :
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

private theorem succ_pow_upper_first_order (a r : Nat) (hr : 1 ≤ r) :
    (a + 1) ^ r ≤ a ^ r + r * (a + 1) ^ (r - 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simp
    | succ r' =>
      have ih' := ih (by omega)
      have hsub : r' + 1 - 1 = r' := by omega
      have hsub2 : r' + 2 - 1 = r' + 1 := by omega
      rw [hsub] at ih'
      rw [hsub2, Nat.pow_succ (a + 1) (r' + 1)]
      have hmul := Nat.mul_le_mul_right (a + 1) ih'
      have h1 : a ^ (r' + 1) * (a + 1) = a ^ (r' + 2) + a ^ (r' + 1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_succ]
      have h2 : (r' + 1) * (a + 1) ^ r' * (a + 1) = (r' + 1) * (a + 1) ^ (r' + 1) := by
        rw [Nat.mul_assoc, ← Nat.pow_succ]
      have ha_le : a ^ (r' + 1) ≤ (a + 1) ^ (r' + 1) := pow_le_pow_left_16a (by omega)
      have hlin : r' + 2 = 1 + (r' + 1) := by omega
      have hsum : (a + 1) ^ (r' + 1) + (r' + 1) * (a + 1) ^ (r' + 1) = (r' + 2) * (a + 1) ^ (r' + 1) := by
        calc
          (a + 1) ^ (r' + 1) + (r' + 1) * (a + 1) ^ (r' + 1)
              = 1 * (a + 1) ^ (r' + 1) + (r' + 1) * (a + 1) ^ (r' + 1) := by rw [Nat.one_mul]
          _ = (1 + (r' + 1)) * (a + 1) ^ (r' + 1) := (Nat.add_mul 1 (r' + 1) _).symm
          _ = (r' + 2) * (a + 1) ^ (r' + 1) := by rw [← hlin]
      calc
        (a + 1) ^ (r' + 1) * (a + 1)
            ≤ (a ^ (r' + 1) + (r' + 1) * (a + 1) ^ r') * (a + 1) := hmul
        _ = a ^ (r' + 2) + (a ^ (r' + 1) + (r' + 1) * (a + 1) ^ r' * (a + 1)) := by
              rw [Nat.add_mul, h1, Nat.add_assoc]
        _ = a ^ (r' + 2) + (a ^ (r' + 1) + (r' + 1) * (a + 1) ^ (r' + 1)) := by rw [h2]
        _ ≤ a ^ (r' + 2) + ((a + 1) ^ (r' + 1) + (r' + 1) * (a + 1) ^ (r' + 1)) :=
              Nat.add_le_add_left (Nat.add_le_add_right ha_le _) _
        _ = a ^ (r' + 2) + (r' + 2) * (a + 1) ^ (r' + 1) := by rw [hsum]

private theorem poly_deg4_step (B : Nat) (hB : 1 ≤ B) :
    B ^ 4 + B ^ 3 + (B - 1) * (B + 1) ^ 2 + (B + 1) = B ^ 2 * (B + 1) ^ 2 := by
  have hB1 : B = (B - 1) + 1 := (Nat.sub_add_cancel hB).symm
  let k := B - 1
  have hBk : B = k + 1 := hB1
  rw [hBk]
  have heq : (k + 1) - 1 = k := by omega
  rw [heq]
  have hp2a : (k + 1) ^ 2 = (k + 1) * (k + 1) := Nat.pow_two (k + 1)
  have hp3 : (k + 1) ^ 3 = (k + 1) * (k + 1) * (k + 1) := by rw [Nat.pow_succ, hp2a]
  have hp4 : (k + 1) ^ 4 = (k + 1) * (k + 1) * (k + 1) * (k + 1) := by rw [Nat.pow_succ, hp3]
  have hp2b : (k + 2) ^ 2 = (k + 2) * (k + 2) := Nat.pow_two (k + 2)
  have hjoin : k + 1 + 1 = k + 2 := rfl
  rw [hjoin, hp4, hp3, hp2a, hp2b]
  have hlhs1 :
      (k + 1) * (k + 1) * (k + 1) * (k + 1) + (k + 1) * (k + 1) * (k + 1) =
        (k + 1) * (k + 1) * (k + 1) * (k + 2) := by
    have hx : k + 1 + 1 = k + 2 := rfl
    calc
      (k + 1) * (k + 1) * (k + 1) * (k + 1) + (k + 1) * (k + 1) * (k + 1)
          = (k + 1) * (k + 1) * (k + 1) * (k + 1) + (k + 1) * (k + 1) * (k + 1) * 1 := by
              rw [Nat.mul_one]
      _ = (k + 1) * (k + 1) * (k + 1) * ((k + 1) + 1) := (Nat.mul_add _ _ _).symm
      _ = (k + 1) * (k + 1) * (k + 1) * (k + 2) := by rw [hx]
  have hmid :
      k * ((k + 2) * (k + 2)) + (k + 2) = (k + 1) * (k + 1) * (k + 2) := by
    calc
      k * ((k + 2) * (k + 2)) + (k + 2)
          = (k * (k + 2)) * (k + 2) + 1 * (k + 2) := by rw [Nat.mul_assoc, Nat.one_mul]
      _ = (k * (k + 2) + 1) * (k + 2) := (Nat.add_mul (k * (k + 2)) 1 (k + 2)).symm
      _ = ((k + 1) * (k + 1)) * (k + 2) := by
            congr 1
            rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
            omega
  rw [Nat.add_assoc, hmid]
  calc
    (k + 1) * (k + 1) * (k + 1) * (k + 1) + (k + 1) * (k + 1) * (k + 1) +
        (k + 1) * (k + 1) * (k + 2)
        = (k + 1) * (k + 1) * (k + 1) * (k + 2) + (k + 1) * (k + 1) * (k + 2) := by
            rw [hlhs1]
    _ = ((k + 1) * (k + 1)) * ((k + 1) * (k + 2)) + ((k + 1) * (k + 1)) * (k + 2) := by
            rw [Nat.mul_assoc ((k + 1) * (k + 1)) (k + 1) (k + 2)]
    _ = ((k + 1) * (k + 1)) * (((k + 1) * (k + 2)) + (k + 2)) := (Nat.mul_add _ _ _).symm
    _ = ((k + 1) * (k + 1)) * ((k + 2) * (k + 2)) := by
            congr 1
            calc
              (k + 1) * (k + 2) + (k + 2) = (k + 1) * (k + 2) + 1 * (k + 2) := by rw [Nat.one_mul]
              _ = ((k + 1) + 1) * (k + 2) := (Nat.add_mul (k + 1) 1 (k + 2)).symm
              _ = (k + 2) * (k + 2) := by rw [hjoin]

/-- Universal Pure-`ℕ` Chernoff Tilt Gap:
    for every half-block `B ≥ 2`, `B^(2B) + B^(2B - 1) ≤ (B + 1)^(B + 1) * (B - 1)^(B - 1)`,
    so every block length `2 B` yields strict exponential decay in `general_tilted_mgf_decay`. -/
theorem universal_mgf_tilt_gap (B : Nat) (hB : 2 ≤ B) :
    B ^ (2 * B) + B ^ (2 * B - 1) ≤ (B + 1) ^ (B + 1) * (B - 1) ^ (B - 1) := by
  rcases Nat.lt_or_ge B 3 with hB2 | hB3
  · have hBeq : B = 2 := by omega
    subst hBeq
    decide
  · have hB2pos : 1 ≤ B ^ 2 := one_le_pow_pos B 2 (by omega)
    have hsuc := succ_pow_upper_first_order (B ^ 2 - 1) (B - 1) (by omega)
    have hsplit_B2 : B ^ 2 - 1 + 1 = B ^ 2 := Nat.sub_add_cancel hB2pos
    have hsplit_B1 : (B - 1) - 1 = B - 2 := by omega
    rw [hsplit_B2, hsplit_B1] at hsuc
    have hmul := Nat.mul_le_mul_right ((B + 1) ^ 2) hsuc
    have hdiff_fac : (B + 1) * (B - 1) = B ^ 2 - 1 := by
      have hsp : B = (B - 1) + 1 := by omega
      have hsq : B ^ 2 = B * B := Nat.pow_two B
      rw [hsq]
      calc
        (B + 1) * (B - 1) = B * (B - 1) + 1 * (B - 1) := Nat.add_mul B 1 (B - 1)
        _ = (B * B - B * 1) + (B - 1) := by rw [Nat.mul_sub_left_distrib, Nat.one_mul]
        _ = B * B - 1 := by
              have hb1 : B * 1 = B := Nat.mul_one B
              have hbb : B ≤ B * B := Nat.le_mul_self B
              omega
    have hR : ((B ^ 2 - 1) ^ (B - 1)) * (B + 1) ^ 2 = (B + 1) ^ (B + 1) * (B - 1) ^ (B - 1) := by
      calc
        ((B ^ 2 - 1) ^ (B - 1)) * (B + 1) ^ 2
            = ((B + 1) * (B - 1)) ^ (B - 1) * (B + 1) ^ 2 := by rw [hdiff_fac]
        _ = ((B + 1) ^ (B - 1) * (B - 1) ^ (B - 1)) * (B + 1) ^ 2 := by rw [Nat.mul_pow]
        _ = ((B + 1) ^ (B - 1) * (B + 1) ^ 2) * (B - 1) ^ (B - 1) := Nat.mul_right_comm _ _ _
        _ = (B + 1) ^ ((B - 1) + 2) * (B - 1) ^ (B - 1) := by rw [← Nat.pow_add]
        _ = (B + 1) ^ (B + 1) * (B - 1) ^ (B - 1) := by
              have hex : (B - 1) + 2 = B + 1 := by omega
              rw [hex]
    let P := B ^ (2 * B - 4)
    have h2B4 : 2 * B - 4 + 4 = 2 * B := by omega
    have h2B3 : 2 * B - 4 + 3 = 2 * B - 1 := by omega
    have hL_pow : (B ^ 2) ^ (B - 1) * (B + 1) ^ 2 = P * (B ^ 2 * (B + 1) ^ 2) := by
      have hex1 : 2 * (B - 1) = (2 * B - 4) + 2 := by omega
      calc
        (B ^ 2) ^ (B - 1) * (B + 1) ^ 2
            = B ^ (2 * (B - 1)) * (B + 1) ^ 2 := by rw [← Nat.pow_mul]
        _ = B ^ ((2 * B - 4) + 2) * (B + 1) ^ 2 := by rw [hex1]
        _ = (P * B ^ 2) * (B + 1) ^ 2 := by rw [Nat.pow_add]
        _ = P * (B ^ 2 * (B + 1) ^ 2) := Nat.mul_assoc _ _ _
    have hT_pow : ((B - 1) * (B ^ 2) ^ (B - 2)) * (B + 1) ^ 2 = P * ((B - 1) * (B + 1) ^ 2) := by
      have hex2 : 2 * (B - 2) = 2 * B - 4 := by omega
      calc
        ((B - 1) * (B ^ 2) ^ (B - 2)) * (B + 1) ^ 2
            = ((B - 1) * B ^ (2 * (B - 2))) * (B + 1) ^ 2 := by rw [← Nat.pow_mul]
        _ = ((B - 1) * P) * (B + 1) ^ 2 := by rw [hex2]
        _ = P * ((B - 1) * (B + 1) ^ 2) := by rw [Nat.mul_comm (B - 1) P, Nat.mul_assoc]
    rw [Nat.add_mul, hR, hL_pow, hT_pow] at hmul
    have hdeg4 := poly_deg4_step B (by omega)
    have hP_deg4 :
        B ^ (2 * B) + B ^ (2 * B - 1) + P * ((B - 1) * (B + 1) ^ 2) ≤ P * (B ^ 2 * (B + 1) ^ 2) := by
      have hP_mul := congrArg (fun t => P * t) hdeg4
      have heq4 : P * B ^ 4 = B ^ (2 * B) := by rw [← Nat.pow_add, h2B4]
      have heq3 : P * B ^ 3 = B ^ (2 * B - 1) := by rw [← Nat.pow_add, h2B3]
      calc
        B ^ (2 * B) + B ^ (2 * B - 1) + P * ((B - 1) * (B + 1) ^ 2)
            ≤ B ^ (2 * B) + B ^ (2 * B - 1) + P * ((B - 1) * (B + 1) ^ 2) + P * (B + 1) :=
              Nat.le_add_right _ _
        _ = P * (B ^ 4 + B ^ 3 + (B - 1) * (B + 1) ^ 2 + (B + 1)) := by
              rw [← heq4, ← heq3]
              simp only [Nat.mul_add]
        _ = P * (B ^ 2 * (B + 1) ^ 2) := hP_mul
    have hcomb := Nat.le_trans hP_deg4 hmul
    exact Nat.le_of_add_le_add_right hcomb

/-- Tilted Chernoff MGF Decay for Arbitrary Half-Block `B ≥ 2`:
    `((B + 1)^(B + 1) * (B - 1)^(B - 1))^m * |badBlockParity B m| ≤ (B^(2B))^m * 2^(2Bm)`. -/
theorem general_tilted_mgf_decay (B m : Nat) (hB : 2 ≤ B) :
    ((B + 1) ^ (B + 1) * (B - 1) ^ (B - 1)) ^ m *
        countBelow (badBlockParity B m) (2 ^ (2 * B * m)) ≤
      (B ^ (2 * B)) ^ m * 2 ^ (2 * B * m) := by
  have hmarkov :
      ((B + 1) ^ (B + 1) * (B - 1) ^ (B - 1)) ^ m *
          countBelow (badBlockParity B m) (2 ^ (2 * B * m)) ≤
        sumBelow (fun n => (B + 1) ^ oddShortcutCount (2 * B * m) n *
          (B - 1) ^ (2 * B * m - oddShortcutCount (2 * B * m) n)) (2 ^ (2 * B * m)) := by
    apply markov_sumBelow
    intro n _ hbad
    simp only [badBlockParity, decide_eq_true_eq] at hbad
    let o := oddShortcutCount (2 * B * m) n
    have ho_le : o ≤ 2 * B * m := oddShortcutCount_le (2 * B * m) n
    let d := o - (B + 1) * m
    have ho_split : o = (B + 1) * m + d := by omega
    have hrem_split : (B - 1) * m = d + (2 * B * m - o) := by
      have hsum : (B + 1) * m + (B - 1) * m = 2 * B * m := by
        rw [← Nat.add_mul]
        have heqB : (B + 1) + (B - 1) = 2 * B := by omega
        rw [heqB]
      omega
    have hmono : (B - 1) ^ d ≤ (B + 1) ^ d := pow_le_pow_left_16a (by omega)
    calc
      ((B + 1) ^ (B + 1) * (B - 1) ^ (B - 1)) ^ m
          = ((B + 1) ^ (B + 1)) ^ m * ((B - 1) ^ (B - 1)) ^ m := Nat.mul_pow _ _ m
      _ = (B + 1) ^ ((B + 1) * m) * (B - 1) ^ ((B - 1) * m) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
      _ = (B + 1) ^ ((B + 1) * m) * ((B - 1) ^ d * (B - 1) ^ (2 * B * m - o)) := by
            rw [hrem_split, Nat.pow_add]
      _ ≤ (B + 1) ^ ((B + 1) * m) * ((B + 1) ^ d * (B - 1) ^ (2 * B * m - o)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmono)
      _ = ((B + 1) ^ ((B + 1) * m) * (B + 1) ^ d) * (B - 1) ^ (2 * B * m - o) :=
            (Nat.mul_assoc _ _ _).symm
      _ = (B + 1) ^ o * (B - 1) ^ (2 * B * m - o) := by rw [← Nat.pow_add, ← ho_split]
  have hmgf := mgf_shortcut_identity (B + 1) (B - 1) (2 * B * m)
  have h2B : (B + 1) + (B - 1) = 2 * B := by omega
  have hsplit_2B : (2 * B) ^ (2 * B * m) = (B ^ (2 * B)) ^ m * 2 ^ (2 * B * m) := by
    calc
      (2 * B) ^ (2 * B * m) = ((2 * B) ^ (2 * B)) ^ m := Nat.pow_mul (2 * B) (2 * B) m
      _ = (2 ^ (2 * B) * B ^ (2 * B)) ^ m := by rw [Nat.mul_pow]
      _ = (B ^ (2 * B) * 2 ^ (2 * B)) ^ m := by rw [Nat.mul_comm (2 ^ (2 * B)) (B ^ (2 * B))]
      _ = (B ^ (2 * B)) ^ m * (2 ^ (2 * B)) ^ m := Nat.mul_pow _ _ m
      _ = (B ^ (2 * B)) ^ m * 2 ^ (2 * B * m) := by rw [← Nat.pow_mul 2 (2 * B) m]
  rw [h2B, hsplit_2B] at hmgf
  exact Nat.le_trans hmarkov (Nat.le_of_eq hmgf)

private theorem korec_block_exp_ineq (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hratio : 3 ^ q < 4 ^ p) :
    3 ^ (q * (korecBlockHalf p q + 1)) < 2 ^ (p * (2 * korecBlockHalf p q - 1)) := by
  let A := 3 ^ q
  let E := p + 2 * q + 2
  let B := korecBlockHalf p q
  have hB_eq : B = E * A := rfl
  have hA3 : 3 ≤ A := by
    have h1 : 3 ^ 1 ≤ 3 ^ q := pow_le_pow_exp_16a (by omega) hq
    omega
  have hA1_le_4p : A + 1 ≤ 4 ^ p := by dsimp [A]; omega
  have hbinA := binom_first_order_16a A 1 A (by omega)
  have hA_self : A ^ A + A * 1 * A ^ (A - 1) = 2 * A ^ A := by
    have hsplit : A = (A - 1) + 1 := by omega
    have hpow : A * A ^ (A - 1) = A ^ A := by
      calc
        A * A ^ (A - 1) = A ^ (A - 1) * A := Nat.mul_comm _ _
        _ = A ^ ((A - 1) + 1) := (Nat.pow_succ A (A - 1)).symm
        _ = A ^ A := by rw [← hsplit]
    rw [Nat.mul_one, hpow]
    omega
  rw [hA_self] at hbinA
  have h2AA_le : 2 * A ^ A ≤ (4 ^ p) ^ A :=
    Nat.le_trans hbinA (pow_le_pow_left_16a hA1_le_4p)
  have hpowE : (2 * A ^ A) ^ E ≤ ((4 ^ p) ^ A) ^ E := pow_le_pow_left_16a h2AA_le
  have hL_E : (2 * A ^ A) ^ E = 2 ^ E * 3 ^ (q * B) := by
    rw [Nat.mul_pow]
    congr 1
    rw [← Nat.pow_mul]
    have hA_eq : A = 3 ^ q := rfl
    have hB_def : B = E * 3 ^ q := rfl
    rw [hA_eq, ← Nat.pow_mul, hB_def, Nat.mul_comm (3 ^ q) E]
  have hR_E : ((4 ^ p) ^ A) ^ E = 2 ^ (2 * p * B) := by
    have h4 : (4 : Nat) = 2 ^ 2 := rfl
    have hB_def : B = E * A := rfl
    rw [← Nat.pow_mul, ← Nat.pow_mul, h4, ← Nat.pow_mul]
    congr 1
    rw [hB_def, Nat.mul_comm E A, Nat.mul_assoc 2 p (A * E)]
  rw [hL_E, hR_E] at hpowE
  have h3q_lt : 3 ^ q < 2 ^ (2 * q + 2) := by
    have h34 : 3 ^ q < 4 ^ q := pow_lt_pow_base_16a (by omega) hq
    have h4 : (4 : Nat) = 2 ^ 2 := rfl
    have h4eq : 4 ^ q = 2 ^ (2 * q) := by rw [h4, ← Nat.pow_mul]
    have h22q : 2 ^ (2 * q) < 2 ^ (2 * q + 2) := by
      rw [Nat.pow_add]
      have hp_pos : 1 ≤ 2 ^ (2 * q) := one_le_pow_pos 2 _ (by omega)
      omega
    omega
  have hmul_p : 2 ^ p * 3 ^ q < 2 ^ E := by
    have hp_eq : p + (2 * q + 2) = E := by dsimp [E]; omega
    have heq : 2 ^ p * 2 ^ (2 * q + 2) = 2 ^ E := by
      rw [← Nat.pow_add, hp_eq]
    rw [← heq]
    exact Nat.mul_lt_mul_of_pos_left h3q_lt (one_le_pow_pos 2 p (by omega))
  have hB1 : 1 ≤ B := by
    dsimp [B, korecBlockHalf]
    have h3pos := one_le_pow_pos 3 q (by omega)
    calc
      1 ≤ 5 * 1 := by decide
      _ ≤ (p + 2 * q + 2) * 3 ^ q := Nat.mul_le_mul (by omega) h3pos
  have hcomb :
      2 ^ p * 3 ^ (q * (B + 1)) < 2 ^ p * 2 ^ (p * (2 * B - 1)) := by
    calc
      2 ^ p * 3 ^ (q * (B + 1))
          = (2 ^ p * 3 ^ q) * 3 ^ (q * B) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (3 ^ (q * B)) (3 ^ q)]
      _ < 2 ^ E * 3 ^ (q * B) := Nat.mul_lt_mul_of_pos_right hmul_p (one_le_pow_pos 3 _ (by omega))
      _ ≤ 2 ^ (2 * p * B) := hpowE
      _ = 2 ^ p * 2 ^ (p * (2 * B - 1)) := by
            rw [← Nat.pow_add]
            congr 1
            have hp_split : 2 * B - 1 + 1 = 2 * B := by omega
            calc
              2 * p * B = p * (2 * B) := by rw [Nat.mul_comm 2 p, Nat.mul_assoc]
              _ = p * (1 + (2 * B - 1)) := by rw [Nat.add_comm 1 (2 * B - 1), hp_split]
              _ = p * 1 + p * (2 * B - 1) := Nat.mul_add p 1 _
              _ = p + p * (2 * B - 1) := by rw [Nat.mul_one]
  exact Nat.lt_of_mul_lt_mul_left hcomb

/-- General Strictly Sublinear `n^{p/q}` Contraction Theorem (`3^q < 4^p`):
    every `n ∈ [2^((2B - 1)m), 2^(2Bm))` with `oddShortcutCount (2Bm) n < (B + 1)m` satisfies
    `(iterCollatz s n)^q < n^p` for some `s ≥ 1`. -/
theorem sublinear_pq_contraction (p q m n : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hratio : 3 ^ q < 4 ^ p)
    (hlo : 2 ^ ((2 * korecBlockHalf p q - 1) * m) ≤ n)
    (hhi : n < 2 ^ (2 * korecBlockHalf p q * m))
    (hgood : badBlockParity (korecBlockHalf p q) m n = false) :
    ∃ s, 1 ≤ iterCollatz s n ∧ (iterCollatz s n) ^ q < n ^ p := by
  let B := korecBlockHalf p q
  simp only [badBlockParity, decide_eq_false_iff_not] at hgood
  have hgood' : ¬ (B + 1) * m ≤ oddShortcutCount (2 * B * m) n := hgood
  have hhi' : n < 2 ^ (2 * B * m) := hhi
  have hB2 : 2 ≤ B := by
    dsimp [B, korecBlockHalf]
    have h3pos := one_le_pow_pos 3 q (by omega)
    calc
      2 ≤ 5 * 1 := by decide
      _ ≤ (p + 2 * q + 2) * 3 ^ q := Nat.mul_le_mul (by omega) h3pos
  have ho_le : oddShortcutCount (2 * B * m) n ≤ (B + 1) * m - 1 := by omega
  have hdr := iterShortcut_upper_drift (2 * B * m) n
  have h3_le : 3 ^ oddShortcutCount (2 * B * m) n ≤ 3 ^ ((B + 1) * m - 1) :=
    pow_le_pow_exp_16a (by omega) ho_le
  have hn_2B : n + 2 ^ (2 * B * m) < 3 * 2 ^ (2 * B * m) := by omega
  have hm_ge1 : 1 ≤ (B + 1) * m := Nat.mul_pos (by omega) hm
  have hsplit : (B + 1) * m = ((B + 1) * m - 1) + 1 := by omega
  have hcomb :
      2 ^ (2 * B * m) * (iterShortcut (2 * B * m) n + 1) <
        2 ^ (2 * B * m) * 3 ^ ((B + 1) * m) := by
    calc
      2 ^ (2 * B * m) * (iterShortcut (2 * B * m) n + 1)
          ≤ 3 ^ oddShortcutCount (2 * B * m) n * (n + 2 ^ (2 * B * m)) := hdr
      _ ≤ 3 ^ ((B + 1) * m - 1) * (n + 2 ^ (2 * B * m)) := Nat.mul_le_mul_right _ h3_le
      _ < 3 ^ ((B + 1) * m - 1) * (3 * 2 ^ (2 * B * m)) :=
            Nat.mul_lt_mul_of_pos_left hn_2B (one_le_pow_pos 3 _ (by omega))
      _ = (3 ^ ((B + 1) * m - 1) * 3) * 2 ^ (2 * B * m) := (Nat.mul_assoc _ _ _).symm
      _ = 3 ^ ((B + 1) * m) * 2 ^ (2 * B * m) := by
            rw [← Nat.pow_succ, Nat.succ_eq_add_one, ← hsplit]
      _ = 2 ^ (2 * B * m) * 3 ^ ((B + 1) * m) := Nat.mul_comm _ _
  have hlt3 : iterShortcut (2 * B * m) n < 3 ^ ((B + 1) * m) := by
    have hsucc := Nat.lt_of_mul_lt_mul_left hcomb
    omega
  have hpowq : (iterShortcut (2 * B * m) n) ^ q < (3 ^ ((B + 1) * m)) ^ q :=
    pow_lt_pow_base_16a hlt3 hq
  have hpow_3q : (3 ^ ((B + 1) * m)) ^ q = (3 ^ (q * (B + 1))) ^ m := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    congr 1
    rw [Nat.mul_comm ((B + 1) * m) q, ← Nat.mul_assoc]
  have hbase_lt := korec_block_exp_ineq p q hp hq hratio
  have hpow_m : (3 ^ (q * (B + 1))) ^ m < (2 ^ (p * (2 * B - 1))) ^ m :=
    pow_lt_pow_base_16a hbase_lt hm
  have hnp : (2 ^ (p * (2 * B - 1))) ^ m ≤ n ^ p := by
    calc
      (2 ^ (p * (2 * B - 1))) ^ m = 2 ^ (p * (2 * B - 1) * m) := (Nat.pow_mul 2 _ m).symm
      _ = 2 ^ (((2 * B - 1) * m) * p) := by
            congr 1
            calc
              p * (2 * B - 1) * m = p * ((2 * B - 1) * m) := Nat.mul_assoc _ _ _
              _ = (2 * B - 1) * m * p := Nat.mul_comm p _
      _ = (2 ^ ((2 * B - 1) * m)) ^ p := Nat.pow_mul 2 _ p
      _ ≤ n ^ p := pow_le_pow_left_16a hlo
  have hfin : (iterShortcut (2 * B * m) n) ^ q < n ^ p :=
    Nat.lt_of_lt_of_le (by rw [hpow_3q] at hpowq; exact Nat.lt_trans hpowq hpow_m) hnp
  obtain ⟨s, hs⟩ := iterShortcut_embeds (2 * B * m) n
  have hn_pos : 1 ≤ n := Nat.le_trans (one_le_pow_pos 2 _ (by omega)) hlo
  exact ⟨s, iterCollatz_pos s n hn_pos, by rw [hs]; exact hfin⟩

private theorem countBelow_or_le_16a (P Q : Nat → Bool) (N : Nat) :
    countBelow (fun n => P n || Q n) N ≤ countBelow P N + countBelow Q N := by
  induction N with
  | zero => simp [countBelow]
  | succ N ih =>
    simp only [countBelow]
    by_cases hP : P N = true <;> by_cases hQ : Q N = true <;>
      simp only [hP, hQ, Bool.true_or, Bool.false_or, Bool.or_true, ↓reduceIte] <;> omega

private theorem countBelow_lt_bound_16a (K N : Nat) (h : K ≤ N) :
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

private theorem two_mul_le_pow2_add1_16a : ∀ k, 2 * k ≤ 2 ^ k + 1 := by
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

/-- Korec's Universal `log₄(3)` Arbitrary-Exponent Density-1 Theorem (1994):
    for **every** `p, q ≥ 1` with `3^q < 4^p` and every accuracy `N ≥ 1`, taking `B = korecBlockHalf p q`
    and `m = 2 * B * N`, fewer than `1 / N` of all integers `< 2^(2Bm)` fail the sublinear
    contraction `(iterCollatz s n)^q < n^p`. -/
theorem korec_arbitrary_exponent_density_one (p q N : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hN : 1 ≤ N) (hratio : 3 ^ q < 4 ^ p) :
    let B := korecBlockHalf p q
    let m := 2 * B * N
    N * countBelow (failsSublinearBlock B m) (2 ^ (2 * B * m)) ≤ 2 ^ (2 * B * m) ∧
    ∀ n, n < 2 ^ (2 * B * m) → failsSublinearBlock B m n = false →
      ∃ s, 1 ≤ iterCollatz s n ∧ (iterCollatz s n) ^ q < n ^ p := by
  let B := korecBlockHalf p q
  let m := 2 * B * N
  have hB2 : 2 ≤ B := by
    dsimp [B, korecBlockHalf]
    have h3pos := one_le_pow_pos 3 q (by omega)
    calc
      2 ≤ 5 * 1 := by decide
      _ ≤ (p + 2 * q + 2) * 3 ^ q := Nat.mul_le_mul (by omega) h3pos
  have hm_pos : 1 ≤ m := by
    dsimp [m]
    have hBN : 0 < B * N := Nat.mul_pos (by omega) (by omega)
    calc
      1 ≤ 2 * 1 := by decide
      _ ≤ 2 * (B * N) := Nat.mul_le_mul_left 2 hBN
      _ = 2 * B * N := (Nat.mul_assoc 2 B N).symm
  have h2Bm_ge : (2 * B - 1) * m ≤ 2 * B * m := Nat.mul_le_mul_right m (by omega)
  have hpow_le : 2 ^ ((2 * B - 1) * m) ≤ 2 ^ (2 * B * m) := pow_le_pow_exp_16a (by omega) h2Bm_ge
  have hcnt_split :
      countBelow (failsSublinearBlock B m) (2 ^ (2 * B * m)) ≤
        2 ^ ((2 * B - 1) * m) + countBelow (badBlockParity B m) (2 ^ (2 * B * m)) := by
    have hor := countBelow_or_le_16a (fun n => decide (n < 2 ^ ((2 * B - 1) * m)))
      (badBlockParity B m) (2 ^ (2 * B * m))
    have hlt := countBelow_lt_bound_16a (2 ^ ((2 * B - 1) * m)) (2 ^ (2 * B * m)) hpow_le
    rw [hlt] at hor
    exact hor
  have hN2_le_pow : 2 * N ≤ 2 ^ m := by
    have hm_ge : 2 * N + 1 ≤ m := by
      dsimp [m]
      have hBN2 : 4 * N ≤ 2 * B * N := Nat.mul_le_mul_right N (by omega)
      omega
    have h2m := two_mul_le_pow2_add1_16a (2 * N)
    have hpow := pow_le_pow_exp_16a (by omega : 1 ≤ 2) (by omega : 2 * N ≤ m)
    omega
  have hpart1 : (2 * N) * 2 ^ ((2 * B - 1) * m) ≤ 2 ^ (2 * B * m) := by
    have hadd : m + (2 * B - 1) * m = 2 * B * m := by
      calc
        m + (2 * B - 1) * m = 1 * m + (2 * B - 1) * m := by rw [Nat.one_mul]
        _ = (1 + (2 * B - 1)) * m := (Nat.add_mul 1 (2 * B - 1) m).symm
        _ = (2 * B) * m := by congr 1; omega
    calc
      (2 * N) * 2 ^ ((2 * B - 1) * m) ≤ 2 ^ m * 2 ^ ((2 * B - 1) * m) :=
            Nat.mul_le_mul_right _ hN2_le_pow
      _ = 2 ^ (2 * B * m) := by rw [← Nat.pow_add, hadd]
  let A0 := B ^ (2 * B)
  let T0 := (B + 1) ^ (B + 1) * (B - 1) ^ (B - 1)
  let D0 := T0 - A0
  have hgap := universal_mgf_tilt_gap B hB2
  have hB_pos : 1 ≤ B ^ (2 * B - 1) := one_le_pow_pos B (2 * B - 1) (by omega)
  have hsum_AD : A0 + D0 = T0 := by
    dsimp [A0, D0, T0]
    omega
  have hD0_ge : B ^ (2 * B - 1) ≤ D0 := by
    dsimp [A0, D0, T0]
    omega
  have hA0_le_BD0 : A0 ≤ B * D0 := by
    have hm := Nat.mul_le_mul_left B hD0_ge
    have hB_eq : B * B ^ (2 * B - 1) = A0 := by
      have hsp : (2 * B - 1) + 1 = 2 * B := by omega
      calc
        B * B ^ (2 * B - 1) = B ^ (2 * B - 1) * B := Nat.mul_comm _ _
        _ = B ^ ((2 * B - 1) + 1) := (Nat.pow_succ B (2 * B - 1)).symm
        _ = A0 := by rw [hsp]
    rw [hB_eq] at hm
    exact hm
  have hbin := binom_first_order_16a A0 D0 m hm_pos
  rw [hsum_AD] at hbin
  have hN_coeff : (2 * N) * A0 ≤ m * D0 := by
    have hmul := Nat.mul_le_mul_left (2 * N) hA0_le_BD0
    calc
      (2 * N) * A0 ≤ (2 * N) * (B * D0) := hmul
      _ = m * D0 := by
            dsimp [m]
            rw [← Nat.mul_assoc (2 * N) B D0, Nat.mul_assoc 2 N B,
                Nat.mul_comm N B, ← Nat.mul_assoc 2 B N]
  have hm_split : m = (m - 1) + 1 := by omega
  have hpowA_split : A0 ^ m = A0 * A0 ^ (m - 1) := by
    calc
      A0 ^ m = A0 ^ ((m - 1) + 1) := by rw [← hm_split]
      _ = A0 ^ (m - 1) * A0 := Nat.pow_succ A0 (m - 1)
      _ = A0 * A0 ^ (m - 1) := Nat.mul_comm _ A0
  have hNA_pow : (2 * N) * A0 ^ m ≤ T0 ^ m := by
    calc
      (2 * N) * A0 ^ m = ((2 * N) * A0) * A0 ^ (m - 1) := by
            rw [hpowA_split, Nat.mul_assoc (2 * N) A0 (A0 ^ (m - 1))]
      _ ≤ (m * D0) * A0 ^ (m - 1) := Nat.mul_le_mul_right _ hN_coeff
      _ ≤ A0 ^ m + m * D0 * A0 ^ (m - 1) := Nat.le_add_left _ (A0 ^ m)
      _ ≤ T0 ^ m := hbin
  have hchern := general_tilted_mgf_decay B m hB2
  have hpart2 : (2 * N) * countBelow (badBlockParity B m) (2 ^ (2 * B * m)) ≤ 2 ^ (2 * B * m) := by
    have hm1 := Nat.mul_le_mul_right (countBelow (badBlockParity B m) (2 ^ (2 * B * m))) hNA_pow
    have htot := Nat.le_trans hm1 hchern
    have hreord :
        ((2 * N) * A0 ^ m) * countBelow (badBlockParity B m) (2 ^ (2 * B * m)) =
          A0 ^ m * ((2 * N) * countBelow (badBlockParity B m) (2 ^ (2 * B * m))) := by
      calc
        ((2 * N) * A0 ^ m) * countBelow (badBlockParity B m) (2 ^ (2 * B * m))
            = (A0 ^ m * (2 * N)) * countBelow (badBlockParity B m) (2 ^ (2 * B * m)) := by
                rw [Nat.mul_comm (2 * N) (A0 ^ m)]
        _ = A0 ^ m * ((2 * N) * countBelow (badBlockParity B m) (2 ^ (2 * B * m))) := Nat.mul_assoc _ _ _
    rw [hreord] at htot
    have hposA : 0 < A0 ^ m := one_le_pow_pos A0 m (one_le_pow_pos B (2 * B) (by omega))
    exact Nat.le_of_mul_le_mul_left htot hposA
  have htot2 :
      2 * (N * countBelow (failsSublinearBlock B m) (2 ^ (2 * B * m))) ≤ 2 * 2 ^ (2 * B * m) := by
    have hmul := Nat.mul_le_mul_left (2 * N) hcnt_split
    calc
      2 * (N * countBelow (failsSublinearBlock B m) (2 ^ (2 * B * m)))
          = (2 * N) * countBelow (failsSublinearBlock B m) (2 ^ (2 * B * m)) := (Nat.mul_assoc 2 N _).symm
      _ ≤ (2 * N) * (2 ^ ((2 * B - 1) * m) + countBelow (badBlockParity B m) (2 ^ (2 * B * m))) := hmul
      _ = (2 * N) * 2 ^ ((2 * B - 1) * m) + (2 * N) * countBelow (badBlockParity B m) (2 ^ (2 * B * m)) :=
            Nat.mul_add _ _ _
      _ ≤ 2 ^ (2 * B * m) + 2 ^ (2 * B * m) := Nat.add_le_add hpart1 hpart2
      _ = 2 * 2 ^ (2 * B * m) := by omega
  have hdens : N * countBelow (failsSublinearBlock B m) (2 ^ (2 * B * m)) ≤ 2 ^ (2 * B * m) :=
    Nat.le_of_mul_le_mul_left htot2 (by omega)
  have hgood_drop :
      ∀ n, n < 2 ^ (2 * B * m) → failsSublinearBlock B m n = false →
        ∃ s, 1 ≤ iterCollatz s n ∧ (iterCollatz s n) ^ q < n ^ p := by
    intro n hn_lt hfail
    simp only [failsSublinearBlock, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hfail
    exact sublinear_pq_contraction p q m n hp hq hm_pos hratio (Nat.le_of_not_lt hfail.1) hn_lt hfail.2
  exact ⟨hdens, hgood_drop⟩

/-- Concrete Corollary (`n^{0.80}`): `(iterCollatz s n)^5 < n^4` holds at natural density `1`. -/
theorem sublinear_four_fifths_density_one (N : Nat) (hN : 1 ≤ N) :
    let B := korecBlockHalf 4 5
    let m := 2 * B * N
    N * countBelow (failsSublinearBlock B m) (2 ^ (2 * B * m)) ≤ 2 ^ (2 * B * m) ∧
    ∀ n, n < 2 ^ (2 * B * m) → failsSublinearBlock B m n = false →
      ∃ s, 1 ≤ iterCollatz s n ∧ (iterCollatz s n) ^ 5 < n ^ 4 := by
  have hratio : 3 ^ 5 < 4 ^ 4 := by decide
  exact korec_arbitrary_exponent_density_one 4 5 N (by omega) (by omega) hN hratio

set_option exponentiation.threshold 4096 in
private theorem three_1000_lt_four_793 : 3 ^ 1000 < 4 ^ 793 := by
  decide

/-- Concrete Corollary (`n^{0.793}`, `log₄ 3 ≈ 0.792481...`):
    `(iterCollatz s n)^1000 < n^793` holds at asymptotic natural density `1`. -/
theorem sublinear_793_1000_density_one (N : Nat) (hN : 1 ≤ N) :
    let B := korecBlockHalf 793 1000
    let m := 2 * B * N
    N * countBelow (failsSublinearBlock B m) (2 ^ (2 * B * m)) ≤ 2 ^ (2 * B * m) ∧
    ∀ n, n < 2 ^ (2 * B * m) → failsSublinearBlock B m n = false →
      ∃ s, 1 ≤ iterCollatz s n ∧ (iterCollatz s n) ^ 1000 < n ^ 793 :=
  korec_arbitrary_exponent_density_one 793 1000 N (by omega) (by omega) hN
    three_1000_lt_four_793

end CollatzLean

import CollatzLean.Parity
import CollatzLean.Diophantine

namespace CollatzLean

private theorem nat_pow_le_pow {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) :
    b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpow : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b (e2 - e1) hb
  have hmul : b ^ e1 * 1 ≤ b ^ e1 * b ^ (e2 - e1) := Nat.mul_le_mul_left (b ^ e1) hpow
  omega

/-- Two starting values congruent modulo `2 ^ (k + 1)` have identical parity after `k` shortcut steps. -/
theorem iterShortcut_mod_two_periodic (k m n : Nat)
    (h : m % 2 ^ (k + 1) = n % 2 ^ (k + 1)) :
    (iterShortcut k m) % 2 = (iterShortcut k n) % 2 := by
  induction k generalizing m n with
  | zero =>
    have h2 : 2 ^ (0 + 1) = 2 := rfl
    rw [h2] at h
    simp only [iterShortcut]
    omega
  | succ k ih =>
    obtain ⟨_, hstep⟩ := shortcutStep_congr_mod_pow (k + 1) m n h
    simp only [iterShortcut]
    exact ih (shortcutStep m) (shortcutStep n) hstep

/-- Opposite-parity pairing: shifting `n` by `2 ^ k` flips the parity of the `(k + 1)`-th shortcut step. -/
theorem iterShortcut_shift_pow_mod_two (k n : Nat) :
    (iterShortcut k (n + 2 ^ k)) % 2 = 1 - (iterShortcut k n) % 2 := by
  induction k generalizing n with
  | zero =>
    simp only [iterShortcut, Nat.pow_zero]
    omega
  | succ k ih =>
    simp only [iterShortcut]
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · have hstep : shortcutStep (n + 2 ^ (k + 1)) = shortcutStep n + 2 ^ k := by
        unfold shortcutStep
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        have hpar2 : (n + 2 ^ (k + 1)) % 2 = 0 := by rw [hpow]; omega
        simp only [hpar, hpar2, ↓reduceIte]
        omega
      rw [hstep]
      exact ih (shortcutStep n)
    · have hstep : shortcutStep (n + 2 ^ (k + 1)) = (shortcutStep n + 2 ^ k) + 1 * 2 ^ (k + 1) := by
        unfold shortcutStep
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        have hne1 : n % 2 ≠ 0 := by omega
        have hne2 : (n + 2 ^ (k + 1)) % 2 ≠ 0 := by rw [hpow]; omega
        simp only [hne1, hne2, ↓reduceIte]
        omega
      rw [hstep]
      have hmod : ((shortcutStep n + 2 ^ k) + 1 * 2 ^ (k + 1)) % 2 ^ (k + 1) =
          (shortcutStep n + 2 ^ k) % 2 ^ (k + 1) :=
        Nat.add_mul_mod_self_right (shortcutStep n + 2 ^ k) 1 (2 ^ (k + 1))
      rw [iterShortcut_mod_two_periodic k _ (shortcutStep n + 2 ^ k) hmod]
      exact ih (shortcutStep n)

theorem parityVec_snoc (k n : Nat) :
    parityVec (k + 1) n = parityVec k n ++ [(iterShortcut k n) % 2 == 1] := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change (n % 2 == 1) :: parityVec (k + 1) (shortcutStep n) =
      (n % 2 == 1) :: (parityVec k (shortcutStep n) ++ [(iterShortcut k (shortcutStep n)) % 2 == 1])
    rw [ih (shortcutStep n)]

private theorem snoc_inj {α : Type} (xs ys : List α) (a b : α)
    (h : xs ++ [a] = ys ++ [b]) (hlen : xs.length = ys.length) :
    xs = ys ∧ a = b := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp only [List.nil_append] at h
      injection h with ha
      exact ⟨rfl, ha⟩
    | cons _ _ =>
      simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp at hlen
    | cons y ys =>
      simp only [List.cons_append] at h
      simp only [List.length_cons] at hlen
      injection h with hxy hrest
      obtain ⟨hxs, hab⟩ := ih ys hrest (by omega)
      exact ⟨by rw [hxy, hxs], hab⟩

private theorem list_unsnoc (v : List Bool) (hne : v ≠ []) : ∃ init b, v = init ++ [b] := by
  induction v with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨[], a, rfl⟩
    | cons x xs =>
      obtain ⟨init, b, hrest⟩ := ih (by intro h0; cases h0)
      exact ⟨a :: init, b, by rw [hrest]; rfl⟩

/-- Terras Parity Bijection (Injectivity): distinct residues in `[0, 2^k)` produce distinct `k`-bit parity vectors. -/
theorem terras_parity_injective (k m n : Nat) (hm : m < 2 ^ k) (hn : n < 2 ^ k)
    (h : parityVec k m = parityVec k n) : m = n := by
  induction k generalizing m n with
  | zero =>
    simp at hm hn
    omega
  | succ k ih =>
    rw [parityVec_snoc, parityVec_snoc] at h
    have hlen : (parityVec k m).length = (parityVec k n).length := by
      rw [parityVec_length, parityVec_length]
    obtain ⟨hpref, hlast⟩ := snoc_inj _ _ _ _ h hlen
    have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have hmod_pref : parityVec k (m % 2 ^ k) = parityVec k (n % 2 ^ k) := by
      rw [terras_parity_periodicity k (m % 2 ^ k) m (Nat.mod_mod m (2 ^ k)),
          terras_parity_periodicity k (n % 2 ^ k) n (Nat.mod_mod n (2 ^ k))]
      exact hpref
    have hmod_eq : m % 2 ^ k = n % 2 ^ k :=
      ih (m % 2 ^ k) (n % 2 ^ k) (Nat.mod_lt m hpow_pos) (Nat.mod_lt n hpow_pos) hmod_pref
    have hpow_succ : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hdm : 2 ^ k * (m / 2 ^ k) + m % 2 ^ k = m := Nat.div_add_mod m (2 ^ k)
    have hdn : 2 ^ k * (n / 2 ^ k) + n % 2 ^ k = n := Nat.div_add_mod n (2 ^ k)
    have hqm : m / 2 ^ k < 2 := by
      rcases Nat.lt_or_ge (m / 2 ^ k) 2 with hlt | hge
      · exact hlt
      · have : 2 ^ k * 2 ≤ 2 ^ k * (m / 2 ^ k) := Nat.mul_le_mul_left (2 ^ k) hge
        omega
    have hqn : n / 2 ^ k < 2 := by
      rcases Nat.lt_or_ge (n / 2 ^ k) 2 with hlt | hge
      · exact hlt
      · have : 2 ^ k * 2 ≤ 2 ^ k * (n / 2 ^ k) := Nat.mul_le_mul_left (2 ^ k) hge
        omega
    match hqm_val : m / 2 ^ k, hqn_val : n / 2 ^ k with
    | 0, 0 =>
      simp [hqm_val] at hdm
      simp [hqn_val] at hdn
      omega
    | 0, 1 =>
      simp [hqm_val] at hdm
      simp [hqn_val] at hdn
      have hshift : m + 2 ^ k = n := by omega
      rw [← hshift] at hlast
      have hopp := iterShortcut_shift_pow_mod_two k m
      rcases Nat.mod_two_eq_zero_or_one (iterShortcut k m) with hp | hp <;> simp [hp, hopp] at hlast
    | 1, 0 =>
      simp [hqm_val] at hdm
      simp [hqn_val] at hdn
      have hshift : n + 2 ^ k = m := by omega
      rw [← hshift] at hlast
      have hopp := iterShortcut_shift_pow_mod_two k n
      rcases Nat.mod_two_eq_zero_or_one (iterShortcut k n) with hp | hp <;> simp [hp, hopp] at hlast
    | 1, 1 =>
      simp [hqm_val] at hdm
      simp [hqn_val] at hdn
      omega
    | _ + 2, _ => omega
    | _, _ + 2 => omega

private theorem terras_parity_surjective_aux :
    ∀ (k : Nat) (v : List Bool), v.length = k → ∃ n, n < 2 ^ k ∧ parityVec k n = v := by
  intro k
  induction k with
  | zero =>
    intro v hv
    cases v with
    | nil => exact ⟨0, by decide, rfl⟩
    | cons _ _ => simp at hv
  | succ k ih =>
    intro v hv
    have hne : v ≠ [] := by intro h0; subst h0; simp at hv
    obtain ⟨init, b, hv_eq⟩ := list_unsnoc v hne
    have hlen_init : init.length = k := by
      have : (init ++ [b]).length = k + 1 := by rw [← hv_eq, hv]
      simp only [List.length_append, List.length_singleton] at this
      omega
    obtain ⟨n, hn_lt, hn_vec⟩ := ih init hlen_init
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hmod_shift : (n + 2 ^ k) % 2 ^ k = n % 2 ^ k := by
      have h := Nat.add_mul_mod_self_right n 1 (2 ^ k)
      rw [Nat.one_mul] at h
      exact h
    rcases Nat.mod_two_eq_zero_or_one (iterShortcut k n) with hp | hp <;> cases b
    · refine ⟨n, by rw [hpow]; omega, ?_⟩
      rw [hv_eq, parityVec_snoc, hn_vec, hp]
      rfl
    · refine ⟨n + 2 ^ k, by rw [hpow]; omega, ?_⟩
      have hpref := terras_parity_periodicity k (n + 2 ^ k) n hmod_shift
      have hopp := iterShortcut_shift_pow_mod_two k n
      rw [hv_eq, parityVec_snoc, hpref, hn_vec, hopp, hp]
      rfl
    · refine ⟨n + 2 ^ k, by rw [hpow]; omega, ?_⟩
      have hpref := terras_parity_periodicity k (n + 2 ^ k) n hmod_shift
      have hopp := iterShortcut_shift_pow_mod_two k n
      rw [hv_eq, parityVec_snoc, hpref, hn_vec, hopp, hp]
      rfl
    · refine ⟨n, by rw [hpow]; omega, ?_⟩
      rw [hv_eq, parityVec_snoc, hn_vec, hp]
      rfl

/-- Terras Parity Bijection (Surjectivity): every boolean parity vector of length `k` occurs for some `n < 2 ^ k`. -/
theorem terras_parity_surjective (v : List Bool) :
    ∃ n, n < 2 ^ v.length ∧ parityVec v.length n = v :=
  terras_parity_surjective_aux v.length v rfl

/-- Number of odd shortcut steps `(3n + 1) / 2` taken in the first `k` shortcut steps from `n`. -/
def oddShortcutCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddShortcutCount k n + (if (iterShortcut k n) % 2 = 1 then 1 else 0)

theorem oddShortcutCount_le (k n : Nat) : oddShortcutCount k n ≤ k := by
  induction k with
  | zero => simp [oddShortcutCount]
  | succ k ih =>
    simp only [oddShortcutCount]
    split <;> omega

theorem oddShortcutCount_congr (k m n : Nat) (h : m % 2 ^ k = n % 2 ^ k) :
    oddShortcutCount k m = oddShortcutCount k n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hdm := Nat.div_add_mod m (2 ^ (k + 1))
    have hdn := Nat.div_add_mod n (2 ^ (k + 1))
    have hsub : m % 2 ^ k = n % 2 ^ k := by
      have h1 : m = m % 2 ^ (k + 1) + (2 * (m / 2 ^ (k + 1))) * 2 ^ k := by
        calc
          m = 2 ^ (k + 1) * (m / 2 ^ (k + 1)) + m % 2 ^ (k + 1) := hdm.symm
          _ = (2 ^ k * 2) * (m / 2 ^ (k + 1)) + m % 2 ^ (k + 1) := by rw [hpow]
          _ = m % 2 ^ (k + 1) + (2 * (m / 2 ^ (k + 1))) * 2 ^ k := by
                rw [Nat.mul_assoc, Nat.mul_comm (2 ^ k), Nat.add_comm]
      have h2 : n = n % 2 ^ (k + 1) + (2 * (n / 2 ^ (k + 1))) * 2 ^ k := by
        calc
          n = 2 ^ (k + 1) * (n / 2 ^ (k + 1)) + n % 2 ^ (k + 1) := hdn.symm
          _ = (2 ^ k * 2) * (n / 2 ^ (k + 1)) + n % 2 ^ (k + 1) := by rw [hpow]
          _ = n % 2 ^ (k + 1) + (2 * (n / 2 ^ (k + 1))) * 2 ^ k := by
                rw [Nat.mul_assoc, Nat.mul_comm (2 ^ k), Nat.add_comm]
      have hm_mod : m % 2 ^ k = (m % 2 ^ (k + 1)) % 2 ^ k := by
        calc
          m % 2 ^ k = (m % 2 ^ (k + 1) + (2 * (m / 2 ^ (k + 1))) * 2 ^ k) % 2 ^ k := by rw [← h1]
          _ = (m % 2 ^ (k + 1)) % 2 ^ k := Nat.add_mul_mod_self_right _ _ _
      have hn_mod : n % 2 ^ k = (n % 2 ^ (k + 1)) % 2 ^ k := by
        calc
          n % 2 ^ k = (n % 2 ^ (k + 1) + (2 * (n / 2 ^ (k + 1))) * 2 ^ k) % 2 ^ k := by rw [← h2]
          _ = (n % 2 ^ (k + 1)) % 2 ^ k := Nat.add_mul_mod_self_right _ _ _
      rw [hm_mod, hn_mod, h]
    have hih := ih hsub
    have hlast := iterShortcut_mod_two_periodic k m n h
    simp only [oddShortcutCount, hih, hlast]

/-- Sum of `f i` for `i ∈ [0, N)`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sumBelow f N + f N

/-- Count of `i ∈ [0, N)` satisfying boolean predicate `P i = true`. -/
def countBelow (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | N + 1 => countBelow P N + (if P N then 1 else 0)

theorem sumBelow_add (f : Nat → Nat) (A B : Nat) :
    sumBelow f (A + B) = sumBelow f A + sumBelow (fun i => f (A + i)) B := by
  induction B with
  | zero => simp [sumBelow]
  | succ B ih =>
    rw [← Nat.add_assoc]
    simp only [sumBelow, ih]
    omega

theorem sumBelow_pair (f g : Nat → Nat) (N : Nat) :
    sumBelow (fun i => f i + g i) N = sumBelow f N + sumBelow g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumBelow, ih]
    omega

theorem sumBelow_const_mul (c : Nat) (f : Nat → Nat) (N : Nat) :
    sumBelow (fun i => c * f i) N = c * sumBelow f N := by
  induction N with
  | zero => simp [sumBelow]
  | succ N ih =>
    simp only [sumBelow, ih, Nat.mul_add]

private theorem mgf_pair_even (U V u v : Nat) :
    U * (V * v) + (U * u) * V = (u + v) * (U * V) := by
  calc
    U * (V * v) + (U * u) * V = (U * V) * v + u * (U * V) := by
      rw [← Nat.mul_assoc U V v, Nat.mul_comm U u, Nat.mul_assoc u U V]
    _ = v * (U * V) + u * (U * V) := by rw [Nat.mul_comm (U * V) v]
    _ = (u + v) * (U * V) := by rw [← Nat.add_mul, Nat.add_comm v u]

private theorem mgf_pair_odd (U V u v : Nat) :
    (U * u) * V + U * (V * v) = (u + v) * (U * V) := by
  rw [Nat.add_comm]
  exact mgf_pair_even U V u v

/-- Exact Two-Variable Integer Moment Generating Function identity over `[0, 2^k)`:
    `∑_{n < 2^k} u^{O_k(n)} v^{k - O_k(n)} = (u + v)^k`. -/
theorem mgf_shortcut_identity (u v k : Nat) :
    sumBelow (fun n => u ^ oddShortcutCount k n * v ^ (k - oddShortcutCount k n)) (2 ^ k) =
      (u + v) ^ k := by
  induction k with
  | zero =>
    simp [sumBelow, oddShortcutCount]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]
      omega
    rw [hpow, sumBelow_add]
    rw [← sumBelow_pair]
    have hterm :
        sumBelow (fun n =>
          u ^ oddShortcutCount (k + 1) n * v ^ (k + 1 - oddShortcutCount (k + 1) n) +
          u ^ oddShortcutCount (k + 1) (2 ^ k + n) * v ^ (k + 1 - oddShortcutCount (k + 1) (2 ^ k + n))) (2 ^ k) =
        sumBelow (fun n =>
          (u + v) * (u ^ oddShortcutCount k n * v ^ (k - oddShortcutCount k n))) (2 ^ k) := by
      congr 1
      funext n
      have hle : oddShortcutCount k n ≤ k := oddShortcutCount_le k n
      have hmod_k : (n + 2 ^ k) % 2 ^ k = n % 2 ^ k := by
        have h := Nat.add_mul_mod_self_right n 1 (2 ^ k)
        rw [Nat.one_mul] at h
        exact h
      have hcongr : oddShortcutCount k (2 ^ k + n) = oddShortcutCount k n := by
        rw [Nat.add_comm]
        exact oddShortcutCount_congr k (n + 2 ^ k) n hmod_k
      have hopp : (iterShortcut k (2 ^ k + n)) % 2 = 1 - (iterShortcut k n) % 2 := by
        rw [Nat.add_comm]
        exact iterShortcut_shift_pow_mod_two k n
      simp only [oddShortcutCount, hcongr]
      rcases Nat.mod_two_eq_zero_or_one (iterShortcut k n) with hp | hp
      · have hp1 : (iterShortcut k n) % 2 ≠ 1 := by omega
        have hq : (iterShortcut k (2 ^ k + n)) % 2 = 1 := by omega
        simp only [hp1, hq, ↓reduceIte, Nat.add_zero]
        have hsub1 : k + 1 - oddShortcutCount k n = (k - oddShortcutCount k n) + 1 := by omega
        have hsub2 : k + 1 - (oddShortcutCount k n + 1) = k - oddShortcutCount k n := by omega
        rw [hsub1, hsub2, Nat.pow_succ, Nat.pow_succ]
        exact mgf_pair_even (u ^ oddShortcutCount k n) (v ^ (k - oddShortcutCount k n)) u v
      · have hq : (iterShortcut k (2 ^ k + n)) % 2 = 0 := by omega
        have hq1 : (iterShortcut k (2 ^ k + n)) % 2 ≠ 1 := by omega
        simp only [hp, hq1, ↓reduceIte, Nat.add_zero]
        have hsub1 : k + 1 - (oddShortcutCount k n + 1) = k - oddShortcutCount k n := by omega
        have hsub2 : k + 1 - oddShortcutCount k n = (k - oddShortcutCount k n) + 1 := by omega
        rw [hsub1, hsub2, Nat.pow_succ, Nat.pow_succ]
        exact mgf_pair_odd (u ^ oddShortcutCount k n) (v ^ (k - oddShortcutCount k n)) u v
    rw [hterm, sumBelow_const_mul, ih, Nat.mul_comm, ← Nat.pow_succ]

/-- Why the naive first moment stalls: `∑_{n < 2^k} 3^{O_k(n)} = 4^k` (mean scaling = `1`). -/
theorem naive_first_moment_critical (k : Nat) :
    sumBelow (fun n => 3 ^ oddShortcutCount k n) (2 ^ k) = 4 ^ k := by
  have h := mgf_shortcut_identity 3 1 k
  simp at h
  exact h

/-- Tilted Chernoff MGF (`u = 5, v = 3`): `∑_{n < 2^k} 5^{O_k(n)} 3^{k - O_k(n)} = 8^k`. -/
theorem tilted_mgf_eight_pow (k : Nat) :
    sumBelow (fun n => 5 ^ oddShortcutCount k n * 3 ^ (k - oddShortcutCount k n)) (2 ^ k) =
      8 ^ k := by
  have h := mgf_shortcut_identity 5 3 k
  exact h

theorem markov_sumBelow (f : Nat → Nat) (P : Nat → Bool) (M N : Nat)
    (h : ∀ n, n < N → P n = true → M ≤ f n) :
    M * countBelow P N ≤ sumBelow f N := by
  induction N with
  | zero => simp [countBelow, sumBelow]
  | succ N ih =>
    have ih' := ih (fun n hn => h n (by omega))
    simp only [countBelow, sumBelow]
    cases hP : P N
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · simp only [↓reduceIte, Nat.mul_add, Nat.mul_one]
      have hN := h N (by omega) hP
      omega

/-- Indicator for residues `n < 2^(8m)` whose 8m-step shortcut factor fails to shrink (`2^(8m) ≤ 3^{O_{8m}(n)}`). -/
def nonShrinking8m (m n : Nat) : Bool :=
  decide (2 ^ (8 * m) ≤ 3 ^ oddShortcutCount (8 * m) n)

private theorem pow_lt_pow_base {a b m : Nat} (ha : a < b) (hm : 1 ≤ m) : a ^ m < b ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using ha
    | succ m' =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have hb_pos : 0 < b := by omega
      have h1 : a ^ (m' + 1) * a ≤ b ^ (m' + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih')
      have hpow_pos : 0 < b ^ (m' + 1) := Nat.pow_pos hb_pos
      have h2 : b ^ (m' + 1) * a < b ^ (m' + 1) * b := Nat.mul_lt_mul_of_pos_left ha hpow_pos
      exact Nat.lt_of_le_of_lt h1 h2

private theorem eight_pow_eight_m (m : Nat) : 8 ^ (8 * m) = 65536 ^ m * 2 ^ (8 * m) := by
  calc
    8 ^ (8 * m) = (8 ^ 8) ^ m := Nat.pow_mul 8 8 m
    _ = (65536 * 2 ^ 8) ^ m := by rfl
    _ = 65536 ^ m * (2 ^ 8) ^ m := Nat.mul_pow 65536 (2 ^ 8) m
    _ = 65536 ^ m * 2 ^ (8 * m) := by rw [← Nat.pow_mul]

/-- Chernoff–Terras Exponential Tail Decay: the density of non-shrinking `8m`-step trajectories
    is bounded by `(65536 / 84375)^m ≈ 0.7767^m → 0`. -/
theorem chernoff_terras_exponential_decay (m : Nat) :
    84375 ^ m * countBelow (nonShrinking8m m) (2 ^ (8 * m)) ≤
      65536 ^ m * 2 ^ (8 * m) := by
  have hmarkov :
      84375 ^ m * countBelow (nonShrinking8m m) (2 ^ (8 * m)) ≤
        sumBelow (fun n => 5 ^ oddShortcutCount (8 * m) n * 3 ^ (8 * m - oddShortcutCount (8 * m) n)) (2 ^ (8 * m)) := by
    apply markov_sumBelow
    intro n _ hbad
    simp only [nonShrinking8m, decide_eq_true_eq] at hbad
    cases m with
    | zero =>
      simp [oddShortcutCount]
    | succ m' =>
      let o := oddShortcutCount (8 * (m' + 1)) n
      have ho_le : o ≤ 8 * (m' + 1) := oddShortcutCount_le (8 * (m' + 1)) n
      have hm_pos : 1 ≤ m' + 1 := by omega
      have ho_ge : 5 * (m' + 1) ≤ o := by
        rcases Nat.lt_or_ge o (5 * (m' + 1)) with hlt | hge
        · exfalso
          have h3 : 3 ^ o ≤ 3 ^ (5 * (m' + 1)) := nat_pow_le_pow (by omega) (by omega)
          have h23 : 2 ^ (8 * (m' + 1)) ≤ 3 ^ (5 * (m' + 1)) := Nat.le_trans hbad h3
          have h256 : 2 ^ (8 * (m' + 1)) = 256 ^ (m' + 1) := by rw [Nat.pow_mul]
          have h243 : 3 ^ (5 * (m' + 1)) = 243 ^ (m' + 1) := by rw [Nat.pow_mul]
          rw [h256, h243] at h23
          have hstrict : 243 ^ (m' + 1) < 256 ^ (m' + 1) := pow_lt_pow_base (by omega) hm_pos
          omega
        · exact hge
      let d := o - 5 * (m' + 1)
      have ho_split : o = 5 * (m' + 1) + d := by omega
      have hrem_split : 3 * (m' + 1) = d + (8 * (m' + 1) - o) := by omega
      have h3le5 : 3 ^ d ≤ 5 ^ d := by
        induction d with
        | zero => simp
        | succ d' ihd =>
          rw [Nat.pow_succ, Nat.pow_succ]
          have hmul : 3 ^ d' * 3 ≤ 5 ^ d' * 3 := Nat.mul_le_mul_right 3 ihd
          omega
      calc
        84375 ^ (m' + 1) = (5 ^ 5 * 3 ^ 3) ^ (m' + 1) := by rfl
        _ = (5 ^ 5) ^ (m' + 1) * (3 ^ 3) ^ (m' + 1) := Nat.mul_pow (5 ^ 5) (3 ^ 3) (m' + 1)
        _ = 5 ^ (5 * (m' + 1)) * 3 ^ (3 * (m' + 1)) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
        _ = 5 ^ (5 * (m' + 1)) * (3 ^ d * 3 ^ (8 * (m' + 1) - o)) := by
              rw [hrem_split, Nat.pow_add]
        _ ≤ 5 ^ (5 * (m' + 1)) * (5 ^ d * 3 ^ (8 * (m' + 1) - o)) := by
              apply Nat.mul_le_mul_left
              exact Nat.mul_le_mul_right _ h3le5
        _ = (5 ^ (5 * (m' + 1)) * 5 ^ d) * 3 ^ (8 * (m' + 1) - o) := by
              rw [← Nat.mul_assoc]
        _ = 5 ^ o * 3 ^ (8 * (m' + 1) - o) := by
              rw [← Nat.pow_add, ← ho_split]
  calc
    84375 ^ m * countBelow (nonShrinking8m m) (2 ^ (8 * m))
        ≤ sumBelow (fun n => 5 ^ oddShortcutCount (8 * m) n * 3 ^ (8 * m - oddShortcutCount (8 * m) n)) (2 ^ (8 * m)) := hmarkov
    _ = 8 ^ (8 * m) := tilted_mgf_eight_pow (8 * m)
    _ = 65536 ^ m * 2 ^ (8 * m) := eight_pow_eight_m m

end CollatzLean

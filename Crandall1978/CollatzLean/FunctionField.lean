import CollatzLean.Diophantine

namespace CollatzLean

private theorem add_mod_two_left (x y : Nat) : (x + y) % 2 = (x % 2 + y) % 2 := by
  omega

private theorem add_mod_two_right (x y : Nat) : (x + y) % 2 = (x + y % 2) % 2 := by
  omega

private theorem two_pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hsplit : b = a + (b - a) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ 2 ^ (b - a) := one_le_pow_pos 2 (b - a) (by omega)
  have hmul : 2 ^ a * 1 ≤ 2 ^ a * 2 ^ (b - a) := Nat.mul_le_mul_left (2 ^ a) hpos
  omega

/-- Carry-free polynomial addition in `𝔽₂[t]` on canonical binary encodings `Nat`. -/
def f2Add (a b : Nat) : Nat :=
  if ha : a = 0 then b
  else if hb : b = 0 then a
  else 2 * f2Add (a / 2) (b / 2) + (a + b) % 2
termination_by a + b
decreasing_by omega

theorem f2Add_zero_left (b : Nat) : f2Add 0 b = b := by
  rw [f2Add]
  simp

theorem f2Add_zero_right (a : Nat) : f2Add a 0 = a := by
  rw [f2Add]
  split
  · subst a; rfl
  · simp

theorem f2Add_mod_two (a b : Nat) : (f2Add a b) % 2 = (a + b) % 2 := by
  rw [f2Add]
  split
  · subst a; simp
  · split
    · subst b; simp
    · omega

theorem f2Add_div_two (a b : Nat) : (f2Add a b) / 2 = f2Add (a / 2) (b / 2) := by
  rw [f2Add]
  split
  · subst a; simp [f2Add_zero_left]
  · split
    · subst b; simp [f2Add_zero_right]
    · omega

private theorem nat_eq_of_mod_div (a b : Nat) (hmod : a % 2 = b % 2) (hdiv : a / 2 = b / 2) :
    a = b := by
  omega

theorem f2Add_self (a : Nat) : f2Add a a = 0 := by
  refine Nat.strongRecOn a ?_
  intro x ih
  cases x with
  | zero => exact f2Add_zero_left 0
  | succ x' =>
    apply nat_eq_of_mod_div
    · rw [f2Add_mod_two]; omega
    · rw [f2Add_div_two, ih ((x' + 1) / 2) (by omega)]

private theorem f2Add_comm_aux : ∀ (S a b : Nat), a + b ≤ S → f2Add a b = f2Add b a := by
  intro S
  induction S with
  | zero =>
    intro a b hle
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | succ S ih =>
    intro a b hle
    cases a with
    | zero => rw [f2Add_zero_left, f2Add_zero_right]
    | succ a' =>
      cases b with
      | zero => rw [f2Add_zero_right, f2Add_zero_left]
      | succ b' =>
        apply nat_eq_of_mod_div
        · rw [f2Add_mod_two, f2Add_mod_two]; omega
        · rw [f2Add_div_two, f2Add_div_two]
          exact ih ((a' + 1) / 2) ((b' + 1) / 2) (by omega)

theorem f2Add_comm (a b : Nat) : f2Add a b = f2Add b a :=
  f2Add_comm_aux (a + b) a b (Nat.le_refl _)

private theorem f2Add_assoc_aux :
    ∀ (S a b c : Nat), a + b + c ≤ S → f2Add (f2Add a b) c = f2Add a (f2Add b c) := by
  intro S
  induction S with
  | zero =>
    intro a b c hle
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst ha; subst hb; subst hc; simp [f2Add_zero_left]
  | succ S ih =>
    intro a b c hle
    cases a with
    | zero => rw [f2Add_zero_left, f2Add_zero_left]
    | succ a' =>
      cases b with
      | zero => rw [f2Add_zero_right, f2Add_zero_left]
      | succ b' =>
        cases c with
        | zero => rw [f2Add_zero_right, f2Add_zero_right]
        | succ c' =>
          apply nat_eq_of_mod_div
          · rw [f2Add_mod_two, f2Add_mod_two,
                add_mod_two_left (f2Add (a' + 1) (b' + 1)) (c' + 1), f2Add_mod_two,
                add_mod_two_right (a' + 1) (f2Add (b' + 1) (c' + 1)), f2Add_mod_two]
            omega
          · rw [f2Add_div_two, f2Add_div_two, f2Add_div_two, f2Add_div_two]
            exact ih ((a' + 1) / 2) ((b' + 1) / 2) ((c' + 1) / 2) (by omega)

theorem f2Add_assoc (a b c : Nat) : f2Add (f2Add a b) c = f2Add a (f2Add b c) :=
  f2Add_assoc_aux (a + b + c) a b c (Nat.le_refl _)

theorem f2Add_cancel_left (a b : Nat) : f2Add a (f2Add a b) = b := by
  rw [← f2Add_assoc, f2Add_self, f2Add_zero_left]

theorem f2Add_eq_zero_iff (a b : Nat) : f2Add a b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : f2Add a (f2Add a b) = f2Add a 0 := by rw [h]
    rw [f2Add_cancel_left, f2Add_zero_right] at h1
    exact h1.symm
  · intro h
    rw [h, f2Add_self]

theorem f2Add_mul_two (a b : Nat) : f2Add (2 * a) (2 * b) = 2 * f2Add a b := by
  apply nat_eq_of_mod_div
  · rw [f2Add_mod_two]; omega
  · rw [f2Add_div_two]
    have ha : (2 * a) / 2 = a := by omega
    have hb : (2 * b) / 2 = b := by omega
    have hc : (2 * f2Add a b) / 2 = f2Add a b := by omega
    rw [ha, hb, hc]

theorem f2Add_mul_two_pow (k a b : Nat) :
    f2Add (2 ^ k * a) (2 ^ k * b) = 2 ^ k * f2Add a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
    rw [f2Add_mul_two, ih]

theorem f2Add_lt_two_pow (d a b : Nat) (ha : a < 2 ^ d) (hb : b < 2 ^ d) :
    f2Add a b < 2 ^ d := by
  induction d generalizing a b with
  | zero =>
    simp at ha hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    rw [f2Add_zero_left]
    omega
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
    have hmod_le : (f2Add a b) % 2 < 2 := by omega
    have hdiv_lt : (f2Add a b) / 2 < 2 ^ d := by
      rw [f2Add_div_two]
      exact ih (a / 2) (b / 2) (by rw [hpow] at ha; omega) (by rw [hpow] at hb; omega)
    have hdiv : 2 * ((f2Add a b) / 2) + (f2Add a b) % 2 = f2Add a b := by omega
    rw [hpow]
    omega

/-- `𝔽₂[t]` polynomial Collatz map: `P / t` when `t ∣ P`, else `(t + 1) P + 1`. -/
def polyCollatzStep (P : Nat) : Nat :=
  if P % 2 = 0 then P / 2 else f2Add (f2Add (2 * P) P) 1

def iterPolyCollatz : Nat → Nat → Nat
  | 0, P => P
  | k + 1, P => iterPolyCollatz k (polyCollatzStep P)

/-- `𝔽₂[t]` shortcut Collatz map: `P / t` if `t ∣ P`, else `((t + 1) P + 1) / t = P ⊕ (P / t)`. -/
def polyShortcut (P : Nat) : Nat :=
  if P % 2 = 0 then P / 2 else f2Add P (P / 2)

def iterPolyShortcut : Nat → Nat → Nat
  | 0, P => P
  | m + 1, P => iterPolyShortcut m (polyShortcut P)

theorem iterPolyCollatz_add (a b P : Nat) :
    iterPolyCollatz (a + b) P = iterPolyCollatz b (iterPolyCollatz a P) := by
  induction a generalizing P with
  | zero => simp [iterPolyCollatz]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterPolyCollatz]
    exact ih (polyCollatzStep P)

theorem iterPolyShortcut_add (a b P : Nat) :
    iterPolyShortcut (a + b) P = iterPolyShortcut b (iterPolyShortcut a P) := by
  induction a generalizing P with
  | zero => simp [iterPolyShortcut]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterPolyShortcut]
    exact ih (polyShortcut P)

private theorem polyCollatzStep_of_even {X : Nat} (hX : X % 2 = 0) :
    polyCollatzStep X = X / 2 := by
  unfold polyCollatzStep
  simp [hX]

theorem odd_polyCollatz_two_steps (P : Nat) (hodd : P % 2 = 1) :
    iterPolyCollatz 2 P = f2Add P (P / 2) := by
  have h1 : polyCollatzStep P = f2Add (f2Add (2 * P) P) 1 := by
    unfold polyCollatzStep
    have hne : P % 2 ≠ 0 := by omega
    simp [hne]
  have heven : (polyCollatzStep P) % 2 = 0 := by
    rw [h1, f2Add_mod_two, add_mod_two_left, f2Add_mod_two]
    omega
  have h2 : polyCollatzStep (polyCollatzStep P) = (polyCollatzStep P) / 2 :=
    polyCollatzStep_of_even heven
  have hiter : iterPolyCollatz 2 P = polyCollatzStep (polyCollatzStep P) := rfl
  rw [hiter, h2, h1, f2Add_div_two, f2Add_div_two]
  have hzero : 1 / 2 = 0 := rfl
  have h2p : (2 * P) / 2 = P := by omega
  rw [hzero, h2p, f2Add_zero_right]

theorem iterPolyShortcut_embeds (m P : Nat) :
    ∃ k, iterPolyCollatz k P = iterPolyShortcut m P := by
  induction m generalizing P with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih (polyShortcut P)
    have hstep : ∃ j, iterPolyCollatz j P = polyShortcut P := by
      rcases Nat.mod_two_eq_zero_or_one P with hpar | hpar
      · refine ⟨1, ?_⟩
        simp [iterPolyCollatz, polyCollatzStep, polyShortcut, hpar]
      · refine ⟨2, ?_⟩
        rw [odd_polyCollatz_two_steps P hpar]
        unfold polyShortcut
        have hne : P % 2 ≠ 0 := by omega
        simp [hne]
    obtain ⟨j, hj⟩ := hstep
    refine ⟨j + k, ?_⟩
    rw [iterPolyCollatz_add, hj, hk]
    rfl

theorem polyShortcut_pos (P : Nat) (hP : 1 ≤ P) : 1 ≤ polyShortcut P := by
  unfold polyShortcut
  rcases Nat.mod_two_eq_zero_or_one P with hpar | hpar
  · simp [hpar]; omega
  · have hne : P % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    rcases Nat.eq_zero_or_pos (f2Add P (P / 2)) with hz | hpos
    · have heq := (f2Add_eq_zero_iff P (P / 2)).mp hz
      omega
    · exact hpos

theorem polyShortcut_lt_two_pow (d P : Nat) (_hd : 1 ≤ d) (hP : P < 2 ^ d) :
    polyShortcut P < 2 ^ d := by
  unfold polyShortcut
  split
  · omega
  · exact f2Add_lt_two_pow d P (P / 2) hP (by omega)

/-- Predicate stating that the next `m` `𝔽₂[t]` shortcut steps from `P` all have nonzero constant term (`t ∤ P_i`). -/
def AllOddPolySteps : Nat → Nat → Prop
  | 0, _ => True
  | m + 1, P => P % 2 = 1 ∧ AllOddPolySteps m (polyShortcut P)

theorem AllOddPolySteps_split (a b P : Nat) :
    AllOddPolySteps (a + b) P ↔ AllOddPolySteps a P ∧ AllOddPolySteps b (iterPolyShortcut a P) := by
  induction a generalizing P with
  | zero =>
    simp [AllOddPolySteps, iterPolyShortcut]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [AllOddPolySteps, iterPolyShortcut]
    constructor
    · intro ⟨hodd, hrest⟩
      obtain ⟨ha, hb⟩ := (ih (polyShortcut P)).mp hrest
      exact ⟨⟨hodd, ha⟩, hb⟩
    · intro ⟨⟨hodd, ha⟩, hb⟩
      exact ⟨hodd, (ih (polyShortcut P)).mpr ⟨ha, hb⟩⟩

private theorem frobenius_step_zero (P : Nat) (hodd : P % 2 = 1) :
    2 * f2Add (polyShortcut P) 1 = f2Add (2 * f2Add P 1) (f2Add P 1) := by
  have hne : P % 2 ≠ 0 := by omega
  have hshort : polyShortcut P = f2Add P (P / 2) := by
    unfold polyShortcut; simp [hne]
  rw [hshort]
  apply nat_eq_of_mod_div
  · rw [f2Add_mod_two]
    have hmod_p1 : (f2Add P 1) % 2 = 0 := by rw [f2Add_mod_two]; omega
    omega
  · rw [f2Add_div_two]
    have hl : (2 * f2Add (f2Add P (P / 2)) 1) / 2 = f2Add (f2Add P (P / 2)) 1 := by omega
    have hr1 : (2 * f2Add P 1) / 2 = f2Add P 1 := by omega
    have hr2 : (f2Add P 1) / 2 = P / 2 := by
      rw [f2Add_div_two]
      have h12 : 1 / 2 = 0 := rfl
      rw [h12, f2Add_zero_right]
    rw [hl, hr1, hr2, f2Add_assoc, f2Add_comm (P / 2) 1, ← f2Add_assoc]

/-- Frobenius Doubling Identity over `𝔽₂[t]`:
    `t^{2^r} (S^{2^r}(P) ⊕ 1) = (t^{2^r} (P ⊕ 1)) ⊕ (P ⊕ 1)`. -/
theorem frobenius_rising_pow_two (r P : Nat) (h : AllOddPolySteps (2 ^ r) P) :
    2 ^ (2 ^ r) * f2Add (iterPolyShortcut (2 ^ r) P) 1 =
      f2Add (2 ^ (2 ^ r) * f2Add P 1) (f2Add P 1) := by
  induction r generalizing P with
  | zero =>
    simp only [Nat.pow_zero, Nat.pow_one, iterPolyShortcut] at h ⊢
    exact frobenius_step_zero P h.1
  | succ r ih =>
    have hpow_r : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
    have hpow_2r : 2 ^ (2 ^ (r + 1)) = 2 ^ (2 ^ r) * 2 ^ (2 ^ r) := by
      rw [hpow_r, Nat.pow_add]
    rw [hpow_r] at h ⊢
    obtain ⟨h1, h2⟩ := (AllOddPolySteps_split (2 ^ r) (2 ^ r) P).mp h
    rw [iterPolyShortcut_add]
    have ih1 := ih P h1
    have ih2 := ih (iterPolyShortcut (2 ^ r) P) h2
    calc
      2 ^ (2 ^ r + 2 ^ r) * f2Add (iterPolyShortcut (2 ^ r) (iterPolyShortcut (2 ^ r) P)) 1
          = (2 ^ (2 ^ r) * 2 ^ (2 ^ r)) * f2Add (iterPolyShortcut (2 ^ r) (iterPolyShortcut (2 ^ r) P)) 1 := by
              rw [Nat.pow_add]
      _ = 2 ^ (2 ^ r) * (2 ^ (2 ^ r) * f2Add (iterPolyShortcut (2 ^ r) (iterPolyShortcut (2 ^ r) P)) 1) := by
              rw [Nat.mul_assoc]
      _ = 2 ^ (2 ^ r) * f2Add (2 ^ (2 ^ r) * f2Add (iterPolyShortcut (2 ^ r) P) 1) (f2Add (iterPolyShortcut (2 ^ r) P) 1) := by
              rw [ih2]
      _ = f2Add (2 ^ (2 ^ r) * (2 ^ (2 ^ r) * f2Add (iterPolyShortcut (2 ^ r) P) 1))
                (2 ^ (2 ^ r) * f2Add (iterPolyShortcut (2 ^ r) P) 1) := by
              rw [f2Add_mul_two_pow]
      _ = f2Add (2 ^ (2 ^ r) * f2Add (2 ^ (2 ^ r) * f2Add P 1) (f2Add P 1))
                (f2Add (2 ^ (2 ^ r) * f2Add P 1) (f2Add P 1)) := by
              rw [ih1]
      _ = f2Add (f2Add (2 ^ (2 ^ r) * (2 ^ (2 ^ r) * f2Add P 1)) (2 ^ (2 ^ r) * f2Add P 1))
                (f2Add (2 ^ (2 ^ r) * f2Add P 1) (f2Add P 1)) := by
              rw [f2Add_mul_two_pow]
      _ = f2Add (2 ^ (2 ^ r) * (2 ^ (2 ^ r) * f2Add P 1))
                (f2Add (2 ^ (2 ^ r) * f2Add P 1) (f2Add (2 ^ (2 ^ r) * f2Add P 1) (f2Add P 1))) := by
              rw [f2Add_assoc]
      _ = f2Add (2 ^ (2 ^ r + 2 ^ r) * f2Add P 1) (f2Add P 1) := by
              rw [f2Add_cancel_left, ← Nat.mul_assoc, ← Nat.pow_add]

private theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n' =>
      rw [Nat.pow_succ]
      omega

private theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private theorem not_all_odd_poly_steps (d P : Nat) (hd : 1 ≤ d) (hge : 2 ^ d ≤ P)
    (hlt : P < 2 ^ (d + 1)) : ¬ AllOddPolySteps (2 ^ (d + 1)) P := by
  intro hodd
  have hfrob := frobenius_rising_pow_two (d + 1) P hodd
  have hxor :
      f2Add (2 ^ (2 ^ (d + 1)) * f2Add P 1) (2 ^ (2 ^ (d + 1)) * f2Add (iterPolyShortcut (2 ^ (d + 1)) P) 1) =
        f2Add P 1 := by
    rw [hfrob, f2Add_cancel_left]
  rw [f2Add_mul_two_pow] at hxor
  have h1_lt : 1 < 2 ^ (d + 1) := by
    have : 2 ≤ 2 ^ d := by
      have : d = (d - 1) + 1 := by omega
      rw [this, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ (d - 1) := one_le_pow_pos 2 (d - 1) (by omega)
      omega
    have h2 : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
    omega
  have hp1_lt : f2Add P 1 < 2 ^ (d + 1) := f2Add_lt_two_pow (d + 1) P 1 hlt h1_lt
  have hp1_pos : 1 ≤ f2Add P 1 := by
    rcases Nat.eq_zero_or_pos (f2Add P 1) with hz | hpos
    · have heq : P = 1 := (f2Add_eq_zero_iff P 1).mp hz
      have h2d : 2 ≤ 2 ^ d := by
        have : d = (d - 1) + 1 := by omega
        rw [this, Nat.pow_succ]
        have hpos : 1 ≤ 2 ^ (d - 1) := one_le_pow_pos 2 (d - 1) (by omega)
        omega
      omega
    · exact hpos
  have hexp_le : 2 ^ (d + 1) ≤ 2 ^ (2 ^ (d + 1)) :=
    two_pow_mono (nat_le_two_pow (d + 1))
  rcases Nat.eq_zero_or_pos
      (f2Add (f2Add P 1) (f2Add (iterPolyShortcut (2 ^ (d + 1)) P) 1)) with hz | hpos
  · rw [hz, Nat.mul_zero] at hxor
    omega
  · have hmul_le :
        2 ^ (2 ^ (d + 1)) * 1 ≤
          2 ^ (2 ^ (d + 1)) * f2Add (f2Add P 1) (f2Add (iterPolyShortcut (2 ^ (d + 1)) P) 1) :=
      Nat.mul_le_mul_left _ hpos
    rw [Nat.mul_one, hxor] at hmul_le
    omega

private theorem first_even_step_exists (m P : Nat) (hnot : ¬ AllOddPolySteps m P) :
    ∃ j, j < m ∧ AllOddPolySteps j P ∧ (iterPolyShortcut j P) % 2 = 0 := by
  induction m generalizing P with
  | zero =>
    exact absurd trivial hnot
  | succ m ih =>
    rcases Nat.mod_two_eq_zero_or_one P with hpar | hpar
    · exact ⟨0, by omega, trivial, hpar⟩
    · have hnot' : ¬ AllOddPolySteps m (polyShortcut P) := fun hm => hnot ⟨hpar, hm⟩
      obtain ⟨j, hj_lt, hj_odd, hj_even⟩ := ih (polyShortcut P) hnot'
      exact ⟨j + 1, by omega, ⟨hpar, hj_odd⟩, hj_even⟩

private theorem iterPolyShortcut_bounds (j P d : Nat) (hd : 1 ≤ d) (h1 : 1 ≤ P) (h2 : P < 2 ^ d) :
    1 ≤ iterPolyShortcut j P ∧ iterPolyShortcut j P < 2 ^ d := by
  induction j generalizing P with
  | zero => exact ⟨h1, h2⟩
  | succ j ih =>
    simp only [iterPolyShortcut]
    exact ih (polyShortcut P) (polyShortcut_pos P h1) (polyShortcut_lt_two_pow d P hd h2)

private theorem iterPolyShortcut_succ_right (j P : Nat) :
    iterPolyShortcut (j + 1) P = polyShortcut (iterPolyShortcut j P) := by
  rw [iterPolyShortcut_add j 1 P]
  rfl

private theorem poly_drops_degree (d P : Nat) (hd : 1 ≤ d) (hge : 2 ^ d ≤ P) (hlt : P < 2 ^ (d + 1)) :
    ∃ m, 1 ≤ iterPolyShortcut m P ∧ iterPolyShortcut m P < 2 ^ d := by
  have hnot := not_all_odd_poly_steps d P hd hge hlt
  obtain ⟨j, _, _, heven⟩ := first_even_step_exists (2 ^ (d + 1)) P hnot
  have hpos : 1 ≤ P := by
    have : 1 ≤ 2 ^ d := one_le_pow_pos 2 d (by omega)
    omega
  obtain ⟨hE1, hE2⟩ := iterPolyShortcut_bounds j P (d + 1) (by omega) hpos hlt
  let E := iterPolyShortcut j P
  have heven' : E % 2 = 0 := heven
  have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
  have hshort : polyShortcut E = E / 2 := by
    unfold polyShortcut; simp [heven']
  refine ⟨j + 1, ?_, ?_⟩
  · rw [iterPolyShortcut_succ_right]; change 1 ≤ polyShortcut E; rw [hshort]; omega
  · rw [iterPolyShortcut_succ_right]; change polyShortcut E < 2 ^ d; rw [hshort]; rw [hpow] at hE2; omega

private theorem poly_collatz_shortcut_bound :
    ∀ d P : Nat, 1 ≤ P → P < 2 ^ d → ∃ m, iterPolyShortcut m P = 1 := by
  intro d
  induction d with
  | zero =>
    intro P hP hlt
    simp at hlt
    omega
  | succ d ih =>
    intro P hP hlt
    cases d with
    | zero =>
      simp at hlt
      have h1 : P = 1 := by omega
      exact ⟨0, by rw [h1]; rfl⟩
    | succ d' =>
      rcases Nat.lt_or_ge P (2 ^ (d' + 1)) with hlt' | hge'
      · exact ih P hP hlt'
      · obtain ⟨m1, hm1_pos, hm1_lt⟩ := poly_drops_degree (d' + 1) P (by omega) hge' hlt
        obtain ⟨m2, hm2⟩ := ih (iterPolyShortcut m1 P) hm1_pos hm1_lt
        refine ⟨m1 + m2, ?_⟩
        rw [iterPolyShortcut_add]
        exact hm2

/-- Unconditional Algebraic-Geometry / Function-Field Theorem:
    Every nonzero polynomial `P ∈ 𝔽₂[t]` (`1 ≤ P`) reaches `1` under `polyCollatzStep`. -/
theorem poly_collatz_conjecture : ∀ P : Nat, 1 ≤ P → ∃ k, iterPolyCollatz k P = 1 := by
  intro P hP
  obtain ⟨m, hm⟩ := poly_collatz_shortcut_bound P P hP (nat_lt_two_pow P)
  obtain ⟨k, hk⟩ := iterPolyShortcut_embeds m P
  exact ⟨k, hk.trans hm⟩

end CollatzLean

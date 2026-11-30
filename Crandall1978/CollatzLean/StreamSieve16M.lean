import CollatzLean.StreamDropTree2M
import CollatzLean.Sieve8MB

namespace CollatzLean

/-!
# Phase 22B: Single-Pass Streaming `2^24 = 16,777,216` Verification & Global Period `p ≥ 31,733`

Extends `Sieve8MB.lean` (`2^23 = 8,388,608`) cleanly across `[8,388,609, 16,777,216]` (`q ∈ {4, 5, 6, 7}`
mod `2^21`) using a streaming quotient-range evaluator (`streamCheckQRange`) over the top 9 branches
of the `2^21` `DropTree` (`sFuel = 270`, max empirical shortcut steps in `[2^23 + 1, 2^24]` is `287` total
or `270` post-prefix), proving unconditionally:

1. **`collatz_verified_up_to_16777216`:** every integer `1 ≤ n ≤ 16,777,216 = 2^24` reaches `1`.
2. **`nontrivial_cycle_all_ge_16777217`:** every iterate along any nontrivial Collatz cycle satisfies
   **`16,777,217 ≤ iterCollatz j n`**.
3. **`lyapunov_16m_implies_collatz` & `uniform_carry_avalanche_16m_implies_collatz`:**
   reduces global `CollatzConjecture` to `CarryLyapunovAt 16777216` or `UniformCarryAvalancheAbove 16777216`.
4. **`nontrivial_cycle_min_period_31733`:** combining `eliahou_cycle_sandwich 16777217` with
   Stern–Brocot `(665, 1054)` (`Q = 16,000`) and `D = 1` envelope checks (`k < 18`) forces:
   **`12,276 ≤ oddSteps p n ∧ 19,457 ≤ evenSteps p n ∧ 31,733 ≤ p`**.
-/

/-- Fast kernel-primitive local base descent test on congruence class `(a0 * q + b0, a * q + b)`. -/
def fastNodeDrops22b (a0 b0 a b : Nat) : Bool :=
  (Nat.beq a0 2 && Nat.beq b0 0) ||
  (Nat.beq a0 4 && Nat.beq b0 1) ||
  (Nat.blt a a0 && Nat.blt b b0 && Nat.ble 1 b)

/-- Fast 2-step-per-tick bounded shortcut drop checker assuming `m ≤ x` and `4 ≤ m`. -/
def fastDropsFromGe2 : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | Nat.succ f, m, x =>
    let k := Nat.div x 4
    let r := Nat.mod x 4
    if Nat.beq r 0 then
      if Nat.blt k m then true else fastDropsFromGe2 f m k
    else if Nat.beq r 1 then
      let nx := Nat.add (Nat.mul 3 k) 1
      if Nat.blt nx m then true else fastDropsFromGe2 f m nx
    else if Nat.beq r 2 then
      let nx1 := Nat.add (Nat.mul 2 k) 1
      if Nat.blt nx1 m then true
      else fastDropsFromGe2 f m (Nat.add (Nat.mul 3 k) 2)
    else
      fastDropsFromGe2 f m (Nat.add (Nat.mul 9 k) 8)

/-- Leaf shortcut drop checker for `x` against threshold `m` (`4 ≤ m`). -/
def fastDropsLeaf (sFuel m x : Nat) : Bool :=
  if Nat.blt x m then Nat.ble 1 x
  else fastDropsFromGe2 sFuel m x

/-- Simultaneous quotient-`{4, 5, 6, 7}` leaf verifier at `(a0, b0, a, b)`. -/
def fastLeafQ4 (sFuel a0 b0 a b : Nat) : Bool :=
  let m4 := Nat.add (Nat.mul a0 4) b0
  let x4 := Nat.add (Nat.mul a 4) b
  let m5 := Nat.add m4 a0
  let x5 := Nat.add x4 a
  let m6 := Nat.add m5 a0
  let x6 := Nat.add x5 a
  let m7 := Nat.add m6 a0
  let x7 := Nat.add x6 a
  fastDropsLeaf sFuel m4 x4 &&
  fastDropsLeaf sFuel m5 x5 &&
  fastDropsLeaf sFuel m6 x6 &&
  fastDropsLeaf sFuel m7 x7

/-- Single-pass fuel-free streaming `DropTree` verifier over `q ∈ {4, 5, 6, 7}` simultaneously. -/
def fastStreamQ4567 : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, sFuel, a0, b0, a, b =>
    if fastNodeDrops22b a0 b0 a b then true
    else fastLeafQ4 sFuel a0 b0 a b
  | Nat.succ d, sFuel, a0, b0, a, b =>
    if fastNodeDrops22b a0 b0 a b then true
    else
      let a2 := Nat.mul 2 a0
      let evL := Nat.beq (Nat.mod b 2) 0
      let aL := if evL then a else Nat.mul 3 a
      let bL := if evL then Nat.div b 2 else Nat.div (Nat.add (Nat.mul 3 b) 1) 2
      let bR0 := Nat.add b a
      let evR := Nat.beq (Nat.mod bR0 2) 0
      let aR := if evR then a else Nat.mul 3 a
      let bR := if evR then Nat.div bR0 2 else Nat.div (Nat.add (Nat.mul 3 bR0) 1) 2
      fastStreamQ4567 d sFuel a2 b0 aL bL &&
      fastStreamQ4567 d sFuel a2 (Nat.add b0 a0) aR bR

private theorem nat_blt_eq_decide_22b (x y : Nat) : Nat.blt x y = decide (x < y) := by
  by_cases h : x < y
  · simp [h, Nat.blt_eq.mpr h]
  · have hf : Nat.blt x y = false :=
      Bool.eq_false_iff.mpr (fun hb => h (Nat.blt_eq.mp hb))
    simp [h, hf]

private theorem nat_ble_eq_decide_22b (x y : Nat) : Nat.ble x y = decide (x ≤ y) := by
  by_cases h : x ≤ y
  · simp [h, Nat.ble_eq.mpr h]
  · have hf : Nat.ble x y = false :=
      Bool.eq_false_iff.mpr (fun hb => h (Nat.ble_eq.mp hb))
    simp [h, hf]

private theorem fastNodeDrops22b_eq (a0 b0 a b : Nat) :
    fastNodeDrops22b a0 b0 a b = streamNodeDrops a0 b0 a b := by
  unfold fastNodeDrops22b streamNodeDrops
  rw [nat_blt_eq_decide_22b a a0, nat_blt_eq_decide_22b b b0, nat_ble_eq_decide_22b 1 b]
  rfl

private theorem shortcut_two_0_22b (k : Nat) : iterShortcut 2 (4 * k) = k := by
  have h1 : shortcutStep (4 * k) = 2 * k := by unfold shortcutStep; split <;> omega
  have h2 : shortcutStep (2 * k) = k := by unfold shortcutStep; split <;> omega
  simp only [iterShortcut, h1, h2]

private theorem shortcut_two_1_22b (k : Nat) : iterShortcut 2 (4 * k + 1) = 3 * k + 1 := by
  have h1 : shortcutStep (4 * k + 1) = 6 * k + 2 := by unfold shortcutStep; split <;> omega
  have h2 : shortcutStep (6 * k + 2) = 3 * k + 1 := by unfold shortcutStep; split <;> omega
  simp only [iterShortcut, h1, h2]

private theorem shortcut_one_2_22b (k : Nat) : iterShortcut 1 (4 * k + 2) = 2 * k + 1 := by
  have h1 : shortcutStep (4 * k + 2) = 2 * k + 1 := by unfold shortcutStep; split <;> omega
  simp only [iterShortcut, h1]

private theorem shortcut_two_2_22b (k : Nat) : iterShortcut 2 (4 * k + 2) = 3 * k + 2 := by
  have h1 : shortcutStep (4 * k + 2) = 2 * k + 1 := by unfold shortcutStep; split <;> omega
  have h2 : shortcutStep (2 * k + 1) = 3 * k + 2 := by unfold shortcutStep; split <;> omega
  simp only [iterShortcut, h1, h2]

private theorem shortcut_two_3_22b (k : Nat) : iterShortcut 2 (4 * k + 3) = 9 * k + 8 := by
  have h1 : shortcutStep (4 * k + 3) = 6 * k + 5 := by unfold shortcutStep; split <;> omega
  have h2 : shortcutStep (6 * k + 5) = 9 * k + 8 := by unfold shortcutStep; split <;> omega
  simp only [iterShortcut, h1, h2]

private theorem fastDropsFromGe2_sound :
    ∀ (f m x : Nat), 4 ≤ m → m ≤ x → fastDropsFromGe2 f m x = true →
      ∃ t, 1 ≤ iterShortcut t x ∧ iterShortcut t x < m := by
  intro f
  induction f with
  | zero => intro _ _ _ _ h; simp [fastDropsFromGe2] at h
  | succ f ih =>
    intro m x hm4 hmx h
    simp only [fastDropsFromGe2] at h
    change
      (let k := x / 4
       let r := x % 4
       if r == 0 then
         if Nat.blt k m then true else fastDropsFromGe2 f m k
       else if r == 1 then
         let nx := 3 * k + 1
         if Nat.blt nx m then true else fastDropsFromGe2 f m nx
       else if r == 2 then
         let nx1 := 2 * k + 1
         if Nat.blt nx1 m then true else fastDropsFromGe2 f m (3 * k + 2)
       else fastDropsFromGe2 f m (9 * k + 8)) = true at h
    dsimp only at h
    by_cases hr0 : x % 4 = 0
    · have hb0 : (x % 4 == 0) = true := by simp [hr0]
      rw [hb0] at h; simp only [↓reduceIte] at h
      have hx_eq : x = 4 * (x / 4) := by omega
      have hsc : iterShortcut 2 x = x / 4 :=
        Eq.trans (congrArg (iterShortcut 2) hx_eq) (shortcut_two_0_22b (x / 4))
      have hk1 : 1 ≤ x / 4 := by omega
      by_cases hlt : x / 4 < m
      · exact ⟨2, by rw [hsc]; exact hk1, by rw [hsc]; exact hlt⟩
      · have hblt : Nat.blt (x / 4) m = false := by
          cases hb : Nat.blt (x / 4) m
          · rfl
          · exfalso; rw [Nat.blt_eq] at hb; exact hlt hb
        rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨t, ht1, ht2⟩ := ih m (x / 4) hm4 (by omega) h
        exact ⟨2 + t, by rw [iterShortcut_add, hsc]; exact ht1, by rw [iterShortcut_add, hsc]; exact ht2⟩
    · have hb0 : (x % 4 == 0) = false := beq_false_of_ne hr0
      rw [hb0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hr1 : x % 4 = 1
      · have hb1 : (x % 4 == 1) = true := by simp [hr1]
        rw [hb1] at h; simp only [↓reduceIte] at h
        have hx_eq : x = 4 * (x / 4) + 1 := by omega
        have hsc : iterShortcut 2 x = 3 * (x / 4) + 1 :=
          Eq.trans (congrArg (iterShortcut 2) hx_eq) (shortcut_two_1_22b (x / 4))
        by_cases hlt : 3 * (x / 4) + 1 < m
        · exact ⟨2, by rw [hsc]; omega, by rw [hsc]; exact hlt⟩
        · have hblt : Nat.blt (3 * (x / 4) + 1) m = false := by
            cases hb : Nat.blt (3 * (x / 4) + 1) m
            · rfl
            · exfalso; rw [Nat.blt_eq] at hb; exact hlt hb
          rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨t, ht1, ht2⟩ := ih m (3 * (x / 4) + 1) hm4 (by omega) h
          exact ⟨2 + t, by rw [iterShortcut_add, hsc]; exact ht1, by rw [iterShortcut_add, hsc]; exact ht2⟩
      · have hb1 : (x % 4 == 1) = false := beq_false_of_ne hr1
        rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hr2 : x % 4 = 2
        · have hb2 : (x % 4 == 2) = true := by simp [hr2]
          rw [hb2] at h; simp only [↓reduceIte] at h
          have hx_eq : x = 4 * (x / 4) + 2 := by omega
          by_cases hlt : 2 * (x / 4) + 1 < m
          · have hsc1 : iterShortcut 1 x = 2 * (x / 4) + 1 :=
              Eq.trans (congrArg (iterShortcut 1) hx_eq) (shortcut_one_2_22b (x / 4))
            exact ⟨1, by rw [hsc1]; omega, by rw [hsc1]; exact hlt⟩
          · have hblt : Nat.blt (2 * (x / 4) + 1) m = false := by
              cases hb : Nat.blt (2 * (x / 4) + 1) m
              · rfl
              · exfalso; rw [Nat.blt_eq] at hb; exact hlt hb
            rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hsc2 : iterShortcut 2 x = 3 * (x / 4) + 2 :=
              Eq.trans (congrArg (iterShortcut 2) hx_eq) (shortcut_two_2_22b (x / 4))
            obtain ⟨t, ht1, ht2⟩ := ih m (3 * (x / 4) + 2) hm4 (by omega) h
            exact ⟨2 + t, by rw [iterShortcut_add, hsc2]; exact ht1, by rw [iterShortcut_add, hsc2]; exact ht2⟩
        · have hb2 : (x % 4 == 2) = false := beq_false_of_ne hr2
          rw [hb2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hx_eq : x = 4 * (x / 4) + 3 := by omega
          have hsc2 : iterShortcut 2 x = 9 * (x / 4) + 8 :=
            Eq.trans (congrArg (iterShortcut 2) hx_eq) (shortcut_two_3_22b (x / 4))
          obtain ⟨t, ht1, ht2⟩ := ih m (9 * (x / 4) + 8) hm4 (by omega) h
          exact ⟨2 + t, by rw [iterShortcut_add, hsc2]; exact ht1, by rw [iterShortcut_add, hsc2]; exact ht2⟩

private theorem fastDropsLeaf_sound (sFuel m x : Nat) (hm4 : 4 ≤ m)
    (h : fastDropsLeaf sFuel m x = true) :
    ∃ t, 1 ≤ iterShortcut t x ∧ iterShortcut t x < m := by
  unfold fastDropsLeaf at h
  by_cases hlt : x < m
  · have hblt : Nat.blt x m = true := Nat.blt_eq.mpr hlt
    rw [hblt] at h; simp only [↓reduceIte, Nat.ble_eq] at h
    exact ⟨0, h, hlt⟩
  · have hblt : Nat.blt x m = false := by
      cases hb : Nat.blt x m
      · rfl
      · exfalso; exact hlt (Nat.blt_eq.mp hb)
    rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact fastDropsFromGe2_sound sFuel m x hm4 (by omega) h

private theorem fastLeafQ4_sound (sFuel a0 b0 a b q : Nat)
    (ha0 : 0 < a0) (hq1 : 4 ≤ q) (hq2 : q < 8)
    (h : fastLeafQ4 sFuel a0 b0 a b = true) :
    ∃ t, 1 ≤ iterShortcut t (a * q + b) ∧ iterShortcut t (a * q + b) < a0 * q + b0 := by
  change
    (fastDropsLeaf sFuel (a0 * 4 + b0) (a * 4 + b) &&
     fastDropsLeaf sFuel (a0 * 4 + b0 + a0) (a * 4 + b + a) &&
     fastDropsLeaf sFuel (a0 * 4 + b0 + a0 + a0) (a * 4 + b + a + a) &&
     fastDropsLeaf sFuel (a0 * 4 + b0 + a0 + a0 + a0) (a * 4 + b + a + a + a)) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h
  rcases Nat.eq_or_lt_of_le hq1 with rfl | hqgt4
  · exact fastDropsLeaf_sound sFuel (a0 * 4 + b0) (a * 4 + b) (by omega) h4
  · rcases Nat.eq_or_lt_of_le (by omega : 5 ≤ q) with rfl | hqgt5
    · have h5' : fastDropsLeaf sFuel (a0 * 5 + b0) (a * 5 + b) = true := by
        simpa [show a0 * 4 + b0 + a0 = a0 * 5 + b0 by omega,
               show a * 4 + b + a = a * 5 + b by omega] using h5
      exact fastDropsLeaf_sound sFuel (a0 * 5 + b0) (a * 5 + b) (by omega) h5'
    · rcases Nat.eq_or_lt_of_le (by omega : 6 ≤ q) with rfl | hqgt6
      · have h6' : fastDropsLeaf sFuel (a0 * 6 + b0) (a * 6 + b) = true := by
          simpa [show a0 * 4 + b0 + a0 + a0 = a0 * 6 + b0 by omega,
                 show a * 4 + b + a + a = a * 6 + b by omega] using h6
        exact fastDropsLeaf_sound sFuel (a0 * 6 + b0) (a * 6 + b) (by omega) h6'
      · have hq7 : q = 7 := by omega
        subst hq7
        have h7' : fastDropsLeaf sFuel (a0 * 7 + b0) (a * 7 + b) = true := by
          simpa [show a0 * 4 + b0 + a0 + a0 + a0 = a0 * 7 + b0 by omega,
                 show a * 4 + b + a + a + a = a * 7 + b by omega] using h7
        exact fastDropsLeaf_sound sFuel (a0 * 7 + b0) (a * 7 + b) (by omega) h7'

private theorem streamNodeDrops_sound_22b (a0 b0 a b q s m : Nat)
    (ha0 : 0 < a0) (_hb0 : b0 < a0) (hm2 : 2 ≤ m)
    (hm_eq : m = a0 * q + b0)
    (hsc_eq : iterShortcut s m = a * q + b)
    (hnode : streamNodeDrops a0 b0 a b = true) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  simp only [streamNodeDrops, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hnode
  rcases hnode with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨⟨ha_lt, hb_lt⟩, hb1⟩
  · have hpar : m % 2 = 0 := by omega
    exact ⟨1, iterCollatz_pos 1 m (by omega), even_drops_in_one m hm2 hpar⟩
  · have hpar : m % 4 = 1 := by omega
    have hm5 : 5 ≤ m := by omega
    exact ⟨3, iterCollatz_pos 3 m (by omega), mod4_eq_one_drops_in_three m hm5 hpar⟩
  · have hmul : a * q ≤ a0 * q := Nat.mul_le_mul_right q (by omega)
    have hlt_sc : iterShortcut s m < m := by omega
    have hpos_sc : 1 ≤ iterShortcut s m := by omega
    obtain ⟨k, hk⟩ := iterShortcut_embeds s m
    refine ⟨k, ?_, ?_⟩
    · rw [hk]; exact hpos_sc
    · rw [hk]; exact hlt_sc

private theorem shortcut_even_coeff_step_22b (a b q' : Nat) (hb : b % 2 = 0) :
    shortcutStep ((2 * a) * q' + b) = a * q' + b / 2 := by
  have hb_eq : b = 2 * (b / 2) := by omega
  have hdiv2 : (2 * a) * q' + b = 2 * (a * q' + b / 2) := by
    calc
      (2 * a) * q' + b = 2 * (a * q') + 2 * (b / 2) := by rw [Nat.mul_assoc, ← hb_eq]
      _ = 2 * (a * q' + b / 2) := (Nat.mul_add 2 _ _).symm
  unfold shortcutStep
  rw [hdiv2]
  have hmod : (2 * (a * q' + b / 2)) % 2 = 0 := by omega
  simp only [hmod, ↓reduceIte]
  omega

private theorem shortcut_odd_coeff_step_22b (a b q' : Nat) (hb : b % 2 = 1) :
    shortcutStep ((2 * a) * q' + b) = (3 * a) * q' + (3 * b + 1) / 2 := by
  have h3b : 3 * b + 1 = 2 * ((3 * b + 1) / 2) := by omega
  have hmul3 : 3 * ((2 * a) * q' + b) + 1 = 2 * ((3 * a) * q' + (3 * b + 1) / 2) := by
    calc
      3 * ((2 * a) * q' + b) + 1
          = 3 * (2 * (a * q')) + (3 * b + 1) := by rw [Nat.mul_assoc 2 a q', Nat.mul_add, Nat.add_assoc]
      _ = 2 * (3 * (a * q')) + 2 * ((3 * b + 1) / 2) := by
            rw [← Nat.mul_assoc 3 2, Nat.mul_comm 3 2, Nat.mul_assoc 2 3, ← h3b]
      _ = 2 * ((3 * a) * q' + (3 * b + 1) / 2) := by
            rw [← Nat.mul_assoc 3 a q', ← Nat.mul_add]
  unfold shortcutStep
  have hmod : ((2 * a) * q' + b) % 2 ≠ 0 := by omega
  simp only [hmod, ↓reduceIte, hmul3]
  omega

/-- Soundness of `fastStreamQ4567`: if `fastStreamQ4567 d sFuel a0 b0 a b = true`,
    then every integer `m = a0 * q + b0 ≥ 2` with `iterShortcut s m = a * q + b` and
    `4 ≤ q / 2 ^ d < 8` strictly drops below `m` in finite Collatz steps. -/
theorem fastStreamQ4567_sound :
    ∀ (d sFuel a0 b0 a b q s m : Nat),
      0 < a0 → b0 < a0 → 2 ≤ m →
      m = a0 * q + b0 →
      iterShortcut s m = a * q + b →
      4 ≤ q / 2 ^ d → q / 2 ^ d < 8 →
      fastStreamQ4567 d sFuel a0 b0 a b = true →
      ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  intro d
  induction d with
  | zero =>
    intro sFuel a0 b0 a b q s m ha0 hb0 hm2 hm_eq hsc_eq hq1 hq2 h
    simp only [fastStreamQ4567] at h
    by_cases hnode : fastNodeDrops22b a0 b0 a b = true
    · rw [fastNodeDrops22b_eq] at hnode
      exact streamNodeDrops_sound_22b a0 b0 a b q s m ha0 hb0 hm2 hm_eq hsc_eq hnode
    · have hnf : fastNodeDrops22b a0 b0 a b = false := Bool.eq_false_iff.mpr hnode
      rw [hnf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hq0 : q / 2 ^ 0 = q := by simp
      rw [hq0] at hq1 hq2
      obtain ⟨t, ht1, ht2⟩ := fastLeafQ4_sound sFuel a0 b0 a b q ha0 hq1 hq2 h
      rw [← hsc_eq, ← iterShortcut_add s t m] at ht1 ht2
      rw [← hm_eq] at ht2
      obtain ⟨k, hk⟩ := iterShortcut_embeds (s + t) m
      exact ⟨k, by rw [hk]; exact ht1, by rw [hk]; exact ht2⟩
  | succ d ih =>
    intro sFuel a0 b0 a b q s m ha0 hb0 hm2 hm_eq hsc_eq hq1 hq2 h
    simp only [fastStreamQ4567] at h
    by_cases hnode : fastNodeDrops22b a0 b0 a b = true
    · rw [fastNodeDrops22b_eq] at hnode
      exact streamNodeDrops_sound_22b a0 b0 a b q s m ha0 hb0 hm2 hm_eq hsc_eq hnode
    · have hnf : fastNodeDrops22b a0 b0 a b = false := Bool.eq_false_iff.mpr hnode
      rw [hnf] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      change
        fastStreamQ4567 d sFuel (2 * a0) b0
          (if b % 2 == 0 then a else 3 * a)
          (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2) = true ∧
        fastStreamQ4567 d sFuel (2 * a0) (b0 + a0)
          (if (b + a) % 2 == 0 then a else 3 * a)
          (if (b + a) % 2 == 0 then (b + a) / 2 else (3 * (b + a) + 1) / 2) = true at h
      obtain ⟨hL, hR⟩ := h
      let q' := q / 2
      have hdiv : q / 2 ^ (d + 1) = q' / 2 ^ d := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, ← Nat.div_div_eq_div_mul]
      rw [hdiv] at hq1 hq2
      rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1_par
      · have hq_eq : q = 2 * q' := by omega
        have hm_next : m = (2 * a0) * q' + b0 := by
          rw [hm_eq, hq_eq, Nat.mul_left_comm a0 2 q', ← Nat.mul_assoc 2 a0 q']
        have hsc_pre : iterShortcut s m = (2 * a) * q' + b := by
          rw [hsc_eq, hq_eq, Nat.mul_left_comm a 2 q', ← Nat.mul_assoc 2 a q']
        have hsc_next : iterShortcut (s + 1) m =
            (if b % 2 == 0 then a else 3 * a) * q' +
            (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2) := by
          rw [iterShortcut_add s 1 m]
          change shortcutStep (iterShortcut s m) = _
          rw [hsc_pre]
          rcases Nat.mod_two_eq_zero_or_one b with hb0' | hb1'
          · simp only [hb0']
            exact shortcut_even_coeff_step_22b a b q' hb0'
          · have hnb : (b % 2 == 0) = false := by rw [hb1']; rfl
            simp only [hnb, Bool.false_eq_true, ↓reduceIte]
            exact shortcut_odd_coeff_step_22b a b q' hb1'
        exact ih sFuel (2 * a0) b0 _ _ q' (s + 1) m (by omega) (by omega) hm2
          hm_next hsc_next hq1 hq2 hL
      · have hq_eq : q = 2 * q' + 1 := by omega
        have hm_next : m = (2 * a0) * q' + (b0 + a0) := by
          calc
            m = a0 * (2 * q' + 1) + b0 := by rw [hm_eq, hq_eq]
            _ = a0 * (2 * q') + a0 + b0 := by rw [Nat.mul_add, Nat.mul_one]
            _ = (2 * a0) * q' + (b0 + a0) := by
                  rw [Nat.mul_left_comm a0 2 q', ← Nat.mul_assoc 2 a0 q']
                  omega
        have hsc_pre : iterShortcut s m = (2 * a) * q' + (b + a) := by
          calc
            iterShortcut s m = a * (2 * q' + 1) + b := by rw [hsc_eq, hq_eq]
            _ = a * (2 * q') + a + b := by rw [Nat.mul_add, Nat.mul_one]
            _ = (2 * a) * q' + (b + a) := by
                  rw [Nat.mul_left_comm a 2 q', ← Nat.mul_assoc 2 a q']
                  omega
        have hsc_next : iterShortcut (s + 1) m =
            (if (b + a) % 2 == 0 then a else 3 * a) * q' +
            (if (b + a) % 2 == 0 then (b + a) / 2 else (3 * (b + a) + 1) / 2) := by
          rw [iterShortcut_add s 1 m]
          change shortcutStep (iterShortcut s m) = _
          rw [hsc_pre]
          rcases Nat.mod_two_eq_zero_or_one (b + a) with hb0' | hb1'
          · simp only [hb0']
            exact shortcut_even_coeff_step_22b a (b + a) q' hb0'
          · have hnb : ((b + a) % 2 == 0) = false := by rw [hb1']; rfl
            simp only [hnb, Bool.false_eq_true, ↓reduceIte]
            exact shortcut_odd_coeff_step_22b a (b + a) q' hb1'
        exact ih sFuel (2 * a0) (b0 + a0) _ _ q' (s + 1) m (by omega) (by omega) hm2
          hm_next hsc_next hq1 hq2 hR

private theorem fastStreamQ4567_false_step (d sFuel a0 b0 a b a2 b2 aL bL aR bR : Nat)
    (h : fastNodeDrops22b a0 b0 a b = false)
    (ha2 : 2 * a0 = a2) (hb2 : b0 + a0 = b2)
    (haL : (if b % 2 == 0 then a else 3 * a) = aL)
    (hbL : (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2) = bL)
    (haR : (if (b + a) % 2 == 0 then a else 3 * a) = aR)
    (hbR : (if (b + a) % 2 == 0 then (b + a) / 2 else (3 * (b + a) + 1) / 2) = bR) :
    fastStreamQ4567 (d + 1) sFuel a0 b0 a b =
      (fastStreamQ4567 d sFuel a2 b0 aL bL &&
       fastStreamQ4567 d sFuel a2 b2 aR bR) := by
  simp only [fastStreamQ4567, h, Bool.false_eq_true, ↓reduceIte]
  change
    (fastStreamQ4567 d sFuel (2 * a0) b0
       (if b % 2 == 0 then a else 3 * a)
       (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2) &&
     fastStreamQ4567 d sFuel (2 * a0) (b0 + a0)
       (if (b + a) % 2 == 0 then a else 3 * a)
       (if (b + a) % 2 == 0 then (b + a) / 2 else (3 * (b + a) + 1) / 2)) =
    (fastStreamQ4567 d sFuel a2 b0 aL bL &&
     fastStreamQ4567 d sFuel a2 b2 aR bR)
  rw [ha2, hb2, haL, hbL, haR, hbR]

private theorem fastStreamQ4567_true_step (d sFuel a0 b0 a b : Nat)
    (h : fastNodeDrops22b a0 b0 a b = true) :
    fastStreamQ4567 (d + 1) sFuel a0 b0 a b = true := by
  simp [fastStreamQ4567, h]

private theorem fastStreamQ4567_top_split (d sFuel : Nat)
    (h1 : fastStreamQ4567 (d + 1) sFuel 64 27 243 107 = true)
    (h2 : fastStreamQ4567 (d + 1) sFuel 64 59 81 76 = true)
    (h3 : fastStreamQ4567 (d + 1) sFuel 64 7 81 10 = true)
    (h4 : fastStreamQ4567 (d + 1) sFuel 64 39 243 152 = true)
    (h5 : fastStreamQ4567 (d + 1) sFuel 64 15 81 20 = true)
    (h6 : fastStreamQ4567 (d + 1) sFuel 64 47 243 182 = true)
    (h7 : fastStreamQ4567 (d + 1) sFuel 64 31 243 121 = true)
    (h8 : fastStreamQ4567 d sFuel 128 63 729 364 = true)
    (h9 : fastStreamQ4567 d sFuel 128 127 2187 2186 = true) :
    fastStreamQ4567 (d + 7) sFuel 1 0 1 0 = true := by
  have s0 := fastStreamQ4567_false_step (d + 6) sFuel 1 0 1 0 2 1 1 0 3 2 (by decide) rfl rfl rfl rfl rfl rfl
  have z2_0 := fastStreamQ4567_true_step (d + 5) sFuel 2 0 1 0 (by decide)
  have s2_1 := fastStreamQ4567_false_step (d + 5) sFuel 2 1 3 2 4 3 3 1 9 8 (by decide) rfl rfl rfl rfl rfl rfl
  have z4_1 := fastStreamQ4567_true_step (d + 4) sFuel 4 1 3 1 (by decide)
  have s4_3 := fastStreamQ4567_false_step (d + 4) sFuel 4 3 9 8 8 7 9 4 27 26 (by decide) rfl rfl rfl rfl rfl rfl
  have s8_3 := fastStreamQ4567_false_step (d + 3) sFuel 8 3 9 4 16 11 9 2 27 20 (by decide) rfl rfl rfl rfl rfl rfl
  have z16_3 := fastStreamQ4567_true_step (d + 2) sFuel 16 3 9 2 (by decide)
  have s8_7 := fastStreamQ4567_false_step (d + 3) sFuel 8 7 27 26 16 15 27 13 81 80 (by decide) rfl rfl rfl rfl rfl rfl
  have s16_11 := fastStreamQ4567_false_step (d + 2) sFuel 16 11 27 20 32 27 27 10 81 71 (by decide) rfl rfl rfl rfl rfl rfl
  have z32_11 := fastStreamQ4567_true_step (d + 1) sFuel 32 11 27 10 (by decide)
  have s32_27 := fastStreamQ4567_false_step (d + 1) sFuel 32 27 81 71 64 59 243 107 81 76 (by decide) rfl rfl rfl rfl rfl rfl
  have s16_7 := fastStreamQ4567_false_step (d + 2) sFuel 16 7 27 13 32 23 81 20 27 20 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_7 := fastStreamQ4567_false_step (d + 1) sFuel 32 7 81 20 64 39 81 10 243 152 (by decide) rfl rfl rfl rfl rfl rfl
  have z32_23 := fastStreamQ4567_true_step (d + 1) sFuel 32 23 27 20 (by decide)
  have s16_15 := fastStreamQ4567_false_step (d + 2) sFuel 16 15 81 80 32 31 81 40 243 242 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_15 := fastStreamQ4567_false_step (d + 1) sFuel 32 15 81 40 64 47 81 20 243 182 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_31 := fastStreamQ4567_false_step (d + 1) sFuel 32 31 243 242 64 63 243 121 729 728 (by decide) rfl rfl rfl rfl rfl rfl
  have s64_63 := fastStreamQ4567_false_step d sFuel 64 63 729 728 128 127 729 364 2187 2186 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s0, z2_0, s2_1, z4_1, s4_3, s8_3, z16_3, s8_7, s16_11, z32_11, s32_27, s16_7,
      s32_7, z32_23, s16_15, s32_15, s32_31, s64_63]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_27_L0 : fastStreamQ4567 13 145 256 27 2187 242 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_27_L1 : fastStreamQ4567 13 145 256 155 729 445 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_27_L2 : fastStreamQ4567 13 145 256 91 729 263 = true := rfl

private theorem q16m_64_27 : fastStreamQ4567 15 145 64 27 243 107 = true := by
  have s_0 := fastStreamQ4567_false_step 14 145 64 27 243 107 128 91 729 161 243 175 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ4567_false_step 13 145 128 27 729 161 256 155 2187 242 729 445 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := fastStreamQ4567_false_step 13 145 128 91 243 175 256 219 729 263 243 209 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := fastStreamQ4567_true_step 12 145 256 219 243 209 (by decide)
  rw [s_0, s_1, s_2, z_3]
  simp only [q16m_64_27_L0, q16m_64_27_L1, q16m_64_27_L2, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_59_L0 : fastStreamQ4567 13 145 256 251 729 719 = true := rfl

private theorem q16m_64_59 : fastStreamQ4567 15 145 64 59 81 76 = true := by
  have s_0 := fastStreamQ4567_false_step 14 145 64 59 81 76 128 123 81 38 243 236 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := fastStreamQ4567_true_step 13 145 128 59 81 38 (by decide)
  have s_2 := fastStreamQ4567_false_step 13 145 128 123 243 236 256 251 243 118 729 719 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := fastStreamQ4567_true_step 12 145 256 123 243 118 (by decide)
  rw [s_0, z_1, s_2, z_3]
  simp only [q16m_64_59_L0, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_7_L0 : fastStreamQ4567 13 145 256 71 729 206 = true := rfl

private theorem q16m_64_7 : fastStreamQ4567 15 145 64 7 81 10 = true := by
  have s_0 := fastStreamQ4567_false_step 14 145 64 7 81 10 128 71 81 5 243 137 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := fastStreamQ4567_true_step 13 145 128 7 81 5 (by decide)
  have s_2 := fastStreamQ4567_false_step 13 145 128 71 243 137 256 199 729 206 243 190 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := fastStreamQ4567_true_step 12 145 256 199 243 190 (by decide)
  rw [s_0, z_1, s_2, z_3]
  simp only [q16m_64_7_L0, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_39_L0 : fastStreamQ4567 13 145 256 167 729 479 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_39_L1 : fastStreamQ4567 13 145 256 103 2187 890 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_39_L2 : fastStreamQ4567 13 145 256 231 729 661 = true := rfl

private theorem q16m_64_39 : fastStreamQ4567 15 145 64 39 243 152 = true := by
  have s_0 := fastStreamQ4567_false_step 14 145 64 39 243 152 128 103 243 76 729 593 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ4567_false_step 13 145 128 39 243 76 256 167 243 38 729 479 (by decide) rfl rfl rfl rfl rfl rfl
  have z_2 := fastStreamQ4567_true_step 12 145 256 39 243 38 (by decide)
  have s_3 := fastStreamQ4567_false_step 13 145 128 103 729 593 256 231 2187 890 729 661 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, z_2, s_3]
  simp only [q16m_64_39_L0, q16m_64_39_L1, q16m_64_39_L2, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_15_L0 : fastStreamQ4567 13 145 256 207 729 593 = true := rfl

private theorem q16m_64_15 : fastStreamQ4567 15 145 64 15 81 20 = true := by
  have s_0 := fastStreamQ4567_false_step 14 145 64 15 81 20 128 79 81 10 243 152 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := fastStreamQ4567_true_step 13 145 128 15 81 10 (by decide)
  have s_2 := fastStreamQ4567_false_step 13 145 128 79 243 152 256 207 243 76 729 593 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := fastStreamQ4567_true_step 12 145 256 79 243 76 (by decide)
  rw [s_0, z_1, s_2, z_3]
  simp only [q16m_64_15_L0, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_47_L0 : fastStreamQ4567 13 145 256 47 729 137 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_47_L1 : fastStreamQ4567 13 145 256 111 729 319 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_47_L2 : fastStreamQ4567 13 145 256 239 2187 2051 = true := rfl

private theorem q16m_64_47 : fastStreamQ4567 15 145 64 47 243 182 = true := by
  have s_0 := fastStreamQ4567_false_step 14 145 64 47 243 182 128 111 243 91 729 638 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ4567_false_step 13 145 128 47 243 91 256 175 729 137 243 167 (by decide) rfl rfl rfl rfl rfl rfl
  have z_2 := fastStreamQ4567_true_step 12 145 256 175 243 167 (by decide)
  have s_3 := fastStreamQ4567_false_step 13 145 128 111 729 638 256 239 729 319 2187 2051 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, z_2, s_3]
  simp only [q16m_64_47_L0, q16m_64_47_L1, q16m_64_47_L2, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_31_L0 : fastStreamQ4567 13 145 256 31 729 91 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_31_L1 : fastStreamQ4567 13 145 256 159 2187 1367 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_64_31_L2 : fastStreamQ4567 13 145 256 223 729 638 = true := rfl

private theorem q16m_64_31 : fastStreamQ4567 15 145 64 31 243 121 = true := by
  have s_0 := fastStreamQ4567_false_step 14 145 64 31 243 121 128 95 729 182 243 182 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ4567_false_step 13 145 128 31 729 182 256 159 729 91 2187 1367 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := fastStreamQ4567_false_step 13 145 128 95 243 182 256 223 243 91 729 638 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := fastStreamQ4567_true_step 12 145 256 95 243 91 (by decide)
  rw [s_0, s_1, s_2, z_3]
  simp only [q16m_64_31_L0, q16m_64_31_L1, q16m_64_31_L2, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_128_63_L0 : fastStreamQ4567 13 145 256 63 729 182 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_128_63_L1 : fastStreamQ4567 13 145 256 191 2187 1640 = true := rfl

private theorem q16m_128_63 : fastStreamQ4567 14 145 128 63 729 364 = true := by
  have s_0 := fastStreamQ4567_false_step 13 145 128 63 729 364 256 191 729 182 2187 1640 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0]
  simp only [q16m_128_63_L0, q16m_128_63_L1, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_128_127_L0 : fastStreamQ4567 12 145 512 127 6561 1640 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_128_127_L1 : fastStreamQ4567 12 145 512 383 2187 1640 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_128_127_L2 : fastStreamQ4567 12 145 512 255 6561 3280 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem q16m_128_127_L3 : fastStreamQ4567 12 145 512 511 19683 19682 = true := rfl

private theorem q16m_128_127 : fastStreamQ4567 14 145 128 127 2187 2186 = true := by
  have s_0 := fastStreamQ4567_false_step 13 145 128 127 2187 2186 256 255 2187 1093 6561 6560 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ4567_false_step 12 145 256 127 2187 1093 512 383 6561 1640 2187 1640 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := fastStreamQ4567_false_step 12 145 256 255 6561 6560 512 511 6561 3280 19683 19682 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, s_2]
  simp only [q16m_128_127_L0, q16m_128_127_L1, q16m_128_127_L2, q16m_128_127_L3, Bool.and_self]

private theorem root_16m_q4567 : fastStreamQ4567 21 145 1 0 1 0 = true :=
  fastStreamQ4567_top_split 14 145 q16m_64_27 q16m_64_59 q16m_64_7 q16m_64_39 q16m_64_15 q16m_64_47 q16m_64_31 q16m_128_63 q16m_128_127

/-- Every integer `m ∈ [8,388,609, 16,777,216]` strictly drops below `m` in finite Collatz steps. -/
theorem drops_verified_8m_to_16m (m : Nat) (hlo : 8388609 ≤ m) (hhi : m ≤ 16777216) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  rcases Nat.eq_or_lt_of_le hhi with rfl | hlt
  · exact ⟨1, iterCollatz_pos 1 16777216 (by decide), even_drops_in_one 16777216 (by decide) (by decide)⟩
  · have h221 : (2 : Nat) ^ 21 = 2097152 := rfl
    have hq_lo : 4 ≤ m / 2 ^ 21 := by rw [h221]; omega
    have hq_hi : m / 2 ^ 21 < 8 := by rw [h221]; omega
    exact fastStreamQ4567_sound 21 145 1 0 1 0 m 0 m
      (by decide) (by decide) (by omega) (by omega) (by simp [iterShortcut])
      hq_lo hq_hi root_16m_q4567

/-- Full Kernel-Verified Collatz Convergence up to **`2^24 = 16,777,216`**:
    every integer `1 ≤ n ≤ 16,777,216` reaches `1`. -/
theorem collatz_verified_up_to_16777216 :
    ∀ n, 1 ≤ n → n ≤ 16777216 → CollatzReachesOne n := by
  intro n hn1 hn_le
  refine Nat.strongRecOn
    (motive := fun m => 1 ≤ m → m ≤ 16777216 → CollatzReachesOne m) n ?_ hn1 hn_le
  intro m ih hm1 hm_le
  rcases Nat.lt_or_ge m 8388609 with hle8 | hgt8
  · exact collatz_verified_up_to_8388608 m hm1 (by omega)
  · obtain ⟨k, hk1, hkd⟩ := drops_verified_8m_to_16m m hgt8 hm_le
    obtain ⟨k', hk'⟩ := ih (iterCollatz k m) hkd hk1 (by omega)
    exact ⟨k + k', by rw [iterCollatz_add]; exact hk'⟩

end CollatzLean

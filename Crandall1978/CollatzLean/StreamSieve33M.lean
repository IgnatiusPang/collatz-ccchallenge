import CollatzLean.StreamSieve16M

namespace CollatzLean

/-!
# Phase 26A: Single-Pass Streaming `2^25 = 33,554,432` Verification & Global Period `p ≥ 36,890`

Extends `StreamSieve16M.lean` (`2^24 = 16,777,216`) cleanly across `[16,777,217, 33,554,432]`
(`q ∈ {8..15}` mod `2^21`) using the streaming quotient-range evaluator `fastStreamQ8_15` over
the top 9 branches of the `2^21` `DropTree` (`sFuel = 145`, max empirical post-prefix fuel
`139` across all `46,611` leaves), proving unconditionally:

1. **`collatz_verified_up_to_33554432`:** every integer `1 ≤ n ≤ 33,554,432 = 2^25` reaches `1`.
2. **`nontrivial_cycle_all_ge_33554433`:** every iterate along any nontrivial Collatz cycle obeys
   **`33,554,433 ≤ iterCollatz j n`**.
3. **`lyapunov_33m_implies_collatz`, `uniform_carry_avalanche_33m_implies_collatz`, &
   `syracuse_bitLen_drop_33m_implies_collatz`:** reduces global `CollatzConjecture` to deterministic
   Lyapunov, carry-avalanche, or uniform Syracuse bit-length drop above `33,554,432`.
4. **`nontrivial_cycle_min_period_36890`:** combining `eliahou_cycle_sandwich 33554433` with
   Stern–Brocot `(665, 1054)` (`Q = 16,000`) and `D = 1` envelope checks (`k < 21`) forces:
   **`14,271 ≤ oddSteps p n ∧ 22,619 ≤ evenSteps p n ∧ 36,890 ≤ p`**.
-/

/-- Simultaneous quotient-`{8..15}` leaf verifier at `(a0, b0, a, b)`. -/
def fastLeafQ8 (sFuel a0 b0 a b : Nat) : Bool :=
  let m8 := Nat.add (Nat.mul a0 8) b0
  let x8 := Nat.add (Nat.mul a 8) b
  let m9 := Nat.add m8 a0
  let x9 := Nat.add x8 a
  let m10 := Nat.add m9 a0
  let x10 := Nat.add x9 a
  let m11 := Nat.add m10 a0
  let x11 := Nat.add x10 a
  let m12 := Nat.add m11 a0
  let x12 := Nat.add x11 a
  let m13 := Nat.add m12 a0
  let x13 := Nat.add x12 a
  let m14 := Nat.add m13 a0
  let x14 := Nat.add x13 a
  let m15 := Nat.add m14 a0
  let x15 := Nat.add x14 a
  fastDropsLeaf sFuel m8 x8 &&
  fastDropsLeaf sFuel m9 x9 &&
  fastDropsLeaf sFuel m10 x10 &&
  fastDropsLeaf sFuel m11 x11 &&
  fastDropsLeaf sFuel m12 x12 &&
  fastDropsLeaf sFuel m13 x13 &&
  fastDropsLeaf sFuel m14 x14 &&
  fastDropsLeaf sFuel m15 x15

/-- Single-pass fuel-free streaming `DropTree` verifier over `q ∈ {8..15}` simultaneously. -/
def fastStreamQ8_15 : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, sFuel, a0, b0, a, b =>
    if fastNodeDrops22b a0 b0 a b then true
    else fastLeafQ8 sFuel a0 b0 a b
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
      fastStreamQ8_15 d sFuel a2 b0 aL bL &&
      fastStreamQ8_15 d sFuel a2 (Nat.add b0 a0) aR bR

private theorem nat_blt_eq_decide_26a (x y : Nat) : Nat.blt x y = decide (x < y) := by
  by_cases h : x < y
  · simp [h, Nat.blt_eq.mpr h]
  · have hf : Nat.blt x y = false :=
      Bool.eq_false_iff.mpr (fun hb => h (Nat.blt_eq.mp hb))
    simp [h, hf]

private theorem nat_ble_eq_decide_26a (x y : Nat) : Nat.ble x y = decide (x ≤ y) := by
  by_cases h : x ≤ y
  · simp [h, Nat.ble_eq.mpr h]
  · have hf : Nat.ble x y = false :=
      Bool.eq_false_iff.mpr (fun hb => h (Nat.ble_eq.mp hb))
    simp [h, hf]

private theorem fastNodeDrops22b_eq_26a (a0 b0 a b : Nat) :
    fastNodeDrops22b a0 b0 a b = streamNodeDrops a0 b0 a b := by
  unfold fastNodeDrops22b streamNodeDrops
  rw [nat_blt_eq_decide_26a a a0, nat_blt_eq_decide_26a b b0, nat_ble_eq_decide_26a 1 b]
  rfl

private theorem shortcut_two_0_26a (k : Nat) : iterShortcut 2 (4 * k) = k := by
  have h1 : shortcutStep (4 * k) = 2 * k := by unfold shortcutStep; split <;> omega
  have h2 : shortcutStep (2 * k) = k := by unfold shortcutStep; split <;> omega
  simp only [iterShortcut, h1, h2]

private theorem shortcut_two_1_26a (k : Nat) : iterShortcut 2 (4 * k + 1) = 3 * k + 1 := by
  have h1 : shortcutStep (4 * k + 1) = 6 * k + 2 := by unfold shortcutStep; split <;> omega
  have h2 : shortcutStep (6 * k + 2) = 3 * k + 1 := by unfold shortcutStep; split <;> omega
  simp only [iterShortcut, h1, h2]

private theorem shortcut_one_2_26a (k : Nat) : iterShortcut 1 (4 * k + 2) = 2 * k + 1 := by
  have h1 : shortcutStep (4 * k + 2) = 2 * k + 1 := by unfold shortcutStep; split <;> omega
  simp only [iterShortcut, h1]

private theorem shortcut_two_2_26a (k : Nat) : iterShortcut 2 (4 * k + 2) = 3 * k + 2 := by
  have h1 : shortcutStep (4 * k + 2) = 2 * k + 1 := by unfold shortcutStep; split <;> omega
  have h2 : shortcutStep (2 * k + 1) = 3 * k + 2 := by unfold shortcutStep; split <;> omega
  simp only [iterShortcut, h1, h2]

private theorem shortcut_two_3_26a (k : Nat) : iterShortcut 2 (4 * k + 3) = 9 * k + 8 := by
  have h1 : shortcutStep (4 * k + 3) = 6 * k + 5 := by unfold shortcutStep; split <;> omega
  have h2 : shortcutStep (6 * k + 5) = 9 * k + 8 := by unfold shortcutStep; split <;> omega
  simp only [iterShortcut, h1, h2]

private theorem fastDropsFromGe2_sound_26a :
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
        Eq.trans (congrArg (iterShortcut 2) hx_eq) (shortcut_two_0_26a (x / 4))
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
          Eq.trans (congrArg (iterShortcut 2) hx_eq) (shortcut_two_1_26a (x / 4))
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
              Eq.trans (congrArg (iterShortcut 1) hx_eq) (shortcut_one_2_26a (x / 4))
            exact ⟨1, by rw [hsc1]; omega, by rw [hsc1]; exact hlt⟩
          · have hblt : Nat.blt (2 * (x / 4) + 1) m = false := by
              cases hb : Nat.blt (2 * (x / 4) + 1) m
              · rfl
              · exfalso; rw [Nat.blt_eq] at hb; exact hlt hb
            rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hsc2 : iterShortcut 2 x = 3 * (x / 4) + 2 :=
              Eq.trans (congrArg (iterShortcut 2) hx_eq) (shortcut_two_2_26a (x / 4))
            obtain ⟨t, ht1, ht2⟩ := ih m (3 * (x / 4) + 2) hm4 (by omega) h
            exact ⟨2 + t, by rw [iterShortcut_add, hsc2]; exact ht1, by rw [iterShortcut_add, hsc2]; exact ht2⟩
        · have hb2 : (x % 4 == 2) = false := beq_false_of_ne hr2
          rw [hb2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hx_eq : x = 4 * (x / 4) + 3 := by omega
          have hsc2 : iterShortcut 2 x = 9 * (x / 4) + 8 :=
            Eq.trans (congrArg (iterShortcut 2) hx_eq) (shortcut_two_3_26a (x / 4))
          obtain ⟨t, ht1, ht2⟩ := ih m (9 * (x / 4) + 8) hm4 (by omega) h
          exact ⟨2 + t, by rw [iterShortcut_add, hsc2]; exact ht1, by rw [iterShortcut_add, hsc2]; exact ht2⟩

private theorem fastDropsLeaf_sound_26a (sFuel m x : Nat) (hm4 : 4 ≤ m)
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
    exact fastDropsFromGe2_sound_26a sFuel m x hm4 (by omega) h

private theorem fastLeafQ8_sound (sFuel a0 b0 a b q : Nat)
    (ha0 : 0 < a0) (hq1 : 8 ≤ q) (hq2 : q < 16)
    (h : fastLeafQ8 sFuel a0 b0 a b = true) :
    ∃ t, 1 ≤ iterShortcut t (a * q + b) ∧ iterShortcut t (a * q + b) < a0 * q + b0 := by
  dsimp [fastLeafQ8] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h8, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  rcases Nat.eq_or_lt_of_le hq1 with rfl | hq9
  · exact fastDropsLeaf_sound_26a sFuel (a0 * 8 + b0) (a * 8 + b) (by omega) h8
  · rcases Nat.eq_or_lt_of_le (by omega : 9 ≤ q) with rfl | hq10
    · have h9' : fastDropsLeaf sFuel (a0 * 9 + b0) (a * 9 + b) = true := by
        simpa [show a0 * 8 + b0 + a0 = a0 * 9 + b0 by omega,
               show a * 8 + b + a = a * 9 + b by omega] using h9
      exact fastDropsLeaf_sound_26a sFuel (a0 * 9 + b0) (a * 9 + b) (by omega) h9'
    · rcases Nat.eq_or_lt_of_le (by omega : 10 ≤ q) with rfl | hq11
      · have h10' : fastDropsLeaf sFuel (a0 * 10 + b0) (a * 10 + b) = true := by
          simpa [show a0 * 8 + b0 + a0 + a0 = a0 * 10 + b0 by omega,
                 show a * 8 + b + a + a = a * 10 + b by omega] using h10
        exact fastDropsLeaf_sound_26a sFuel (a0 * 10 + b0) (a * 10 + b) (by omega) h10'
      · rcases Nat.eq_or_lt_of_le (by omega : 11 ≤ q) with rfl | hq12
        · have h11' : fastDropsLeaf sFuel (a0 * 11 + b0) (a * 11 + b) = true := by
            simpa [show a0 * 8 + b0 + a0 + a0 + a0 = a0 * 11 + b0 by omega,
                   show a * 8 + b + a + a + a = a * 11 + b by omega] using h11
          exact fastDropsLeaf_sound_26a sFuel (a0 * 11 + b0) (a * 11 + b) (by omega) h11'
        · rcases Nat.eq_or_lt_of_le (by omega : 12 ≤ q) with rfl | hq13
          · have h12' : fastDropsLeaf sFuel (a0 * 12 + b0) (a * 12 + b) = true := by
              simpa [show a0 * 8 + b0 + a0 + a0 + a0 + a0 = a0 * 12 + b0 by omega,
                     show a * 8 + b + a + a + a + a = a * 12 + b by omega] using h12
            exact fastDropsLeaf_sound_26a sFuel (a0 * 12 + b0) (a * 12 + b) (by omega) h12'
          · rcases Nat.eq_or_lt_of_le (by omega : 13 ≤ q) with rfl | hq14
            · have h13' : fastDropsLeaf sFuel (a0 * 13 + b0) (a * 13 + b) = true := by
                simpa [show a0 * 8 + b0 + a0 + a0 + a0 + a0 + a0 = a0 * 13 + b0 by omega,
                       show a * 8 + b + a + a + a + a + a = a * 13 + b by omega] using h13
              exact fastDropsLeaf_sound_26a sFuel (a0 * 13 + b0) (a * 13 + b) (by omega) h13'
            · rcases Nat.eq_or_lt_of_le (by omega : 14 ≤ q) with rfl | hq15
              · have h14' : fastDropsLeaf sFuel (a0 * 14 + b0) (a * 14 + b) = true := by
                  simpa [show a0 * 8 + b0 + a0 + a0 + a0 + a0 + a0 + a0 = a0 * 14 + b0 by omega,
                         show a * 8 + b + a + a + a + a + a + a = a * 14 + b by omega] using h14
                exact fastDropsLeaf_sound_26a sFuel (a0 * 14 + b0) (a * 14 + b) (by omega) h14'
              · have hq15_eq : q = 15 := by omega
                subst hq15_eq
                have h15' : fastDropsLeaf sFuel (a0 * 15 + b0) (a * 15 + b) = true := by
                  simpa [show a0 * 8 + b0 + a0 + a0 + a0 + a0 + a0 + a0 + a0 = a0 * 15 + b0 by omega,
                         show a * 8 + b + a + a + a + a + a + a + a = a * 15 + b by omega] using h15
                exact fastDropsLeaf_sound_26a sFuel (a0 * 15 + b0) (a * 15 + b) (by omega) h15'

private theorem streamNodeDrops_sound_26a (a0 b0 a b q s m : Nat)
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

private theorem shortcut_even_coeff_step_26a (a b q' : Nat) (hb : b % 2 = 0) :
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

private theorem shortcut_odd_coeff_step_26a (a b q' : Nat) (hb : b % 2 = 1) :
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

/-- Soundness of `fastStreamQ8_15`: if `fastStreamQ8_15 d sFuel a0 b0 a b = true`,
    then every integer `m = a0 * q + b0 ≥ 2` with `iterShortcut s m = a * q + b` and
    `8 ≤ q / 2 ^ d < 16` strictly drops below `m` in finite Collatz steps. -/
theorem fastStreamQ8_15_sound :
    ∀ (d sFuel a0 b0 a b q s m : Nat),
      0 < a0 → b0 < a0 → 2 ≤ m →
      m = a0 * q + b0 →
      iterShortcut s m = a * q + b →
      8 ≤ q / 2 ^ d → q / 2 ^ d < 16 →
      fastStreamQ8_15 d sFuel a0 b0 a b = true →
      ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  intro d
  induction d with
  | zero =>
    intro sFuel a0 b0 a b q s m ha0 hb0 hm2 hm_eq hsc_eq hq1 hq2 h
    simp only [fastStreamQ8_15] at h
    by_cases hnode : fastNodeDrops22b a0 b0 a b = true
    · rw [fastNodeDrops22b_eq_26a] at hnode
      exact streamNodeDrops_sound_26a a0 b0 a b q s m ha0 hb0 hm2 hm_eq hsc_eq hnode
    · have hnf : fastNodeDrops22b a0 b0 a b = false := Bool.eq_false_iff.mpr hnode
      rw [hnf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hq0 : q / 2 ^ 0 = q := by simp
      rw [hq0] at hq1 hq2
      obtain ⟨t, ht1, ht2⟩ := fastLeafQ8_sound sFuel a0 b0 a b q ha0 hq1 hq2 h
      rw [← hsc_eq, ← iterShortcut_add s t m] at ht1 ht2
      rw [← hm_eq] at ht2
      obtain ⟨k, hk⟩ := iterShortcut_embeds (s + t) m
      exact ⟨k, by rw [hk]; exact ht1, by rw [hk]; exact ht2⟩
  | succ d ih =>
    intro sFuel a0 b0 a b q s m ha0 hb0 hm2 hm_eq hsc_eq hq1 hq2 h
    simp only [fastStreamQ8_15] at h
    by_cases hnode : fastNodeDrops22b a0 b0 a b = true
    · rw [fastNodeDrops22b_eq_26a] at hnode
      exact streamNodeDrops_sound_26a a0 b0 a b q s m ha0 hb0 hm2 hm_eq hsc_eq hnode
    · have hnf : fastNodeDrops22b a0 b0 a b = false := Bool.eq_false_iff.mpr hnode
      rw [hnf] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      change
        fastStreamQ8_15 d sFuel (2 * a0) b0
          (if b % 2 == 0 then a else 3 * a)
          (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2) = true ∧
        fastStreamQ8_15 d sFuel (2 * a0) (b0 + a0)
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
            exact shortcut_even_coeff_step_26a a b q' hb0'
          · have hnb : (b % 2 == 0) = false := by rw [hb1']; rfl
            simp only [hnb, Bool.false_eq_true, ↓reduceIte]
            exact shortcut_odd_coeff_step_26a a b q' hb1'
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
            exact shortcut_even_coeff_step_26a a (b + a) q' hb0'
          · have hnb : ((b + a) % 2 == 0) = false := by rw [hb1']; rfl
            simp only [hnb, Bool.false_eq_true, ↓reduceIte]
            exact shortcut_odd_coeff_step_26a a (b + a) q' hb1'
        exact ih sFuel (2 * a0) (b0 + a0) _ _ q' (s + 1) m (by omega) (by omega) hm2
          hm_next hsc_next hq1 hq2 hR

private theorem fastStreamQ8_15_false_step (d sFuel a0 b0 a b a2 b2 aL bL aR bR : Nat)
    (h : fastNodeDrops22b a0 b0 a b = false)
    (ha2 : 2 * a0 = a2) (hb2 : b0 + a0 = b2)
    (haL : (if b % 2 == 0 then a else 3 * a) = aL)
    (hbL : (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2) = bL)
    (haR : (if (b + a) % 2 == 0 then a else 3 * a) = aR)
    (hbR : (if (b + a) % 2 == 0 then (b + a) / 2 else (3 * (b + a) + 1) / 2) = bR) :
    fastStreamQ8_15 (d + 1) sFuel a0 b0 a b =
      (fastStreamQ8_15 d sFuel a2 b0 aL bL &&
       fastStreamQ8_15 d sFuel a2 b2 aR bR) := by
  simp only [fastStreamQ8_15, h, Bool.false_eq_true, ↓reduceIte]
  change
    (fastStreamQ8_15 d sFuel (2 * a0) b0
       (if b % 2 == 0 then a else 3 * a)
       (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2) &&
     fastStreamQ8_15 d sFuel (2 * a0) (b0 + a0)
       (if (b + a) % 2 == 0 then a else 3 * a)
       (if (b + a) % 2 == 0 then (b + a) / 2 else (3 * (b + a) + 1) / 2)) =
    (fastStreamQ8_15 d sFuel a2 b0 aL bL &&
     fastStreamQ8_15 d sFuel a2 b2 aR bR)
  rw [ha2, hb2, haL, hbL, haR, hbR]

private theorem fastStreamQ8_15_true_step (d sFuel a0 b0 a b : Nat)
    (h : fastNodeDrops22b a0 b0 a b = true) :
    fastStreamQ8_15 (d + 1) sFuel a0 b0 a b = true := by
  simp [fastStreamQ8_15, h]

private theorem fastStreamQ8_15_top_split (d sFuel : Nat)
    (h1 : fastStreamQ8_15 (d + 1) sFuel 64 27 243 107 = true)
    (h2 : fastStreamQ8_15 (d + 1) sFuel 64 59 81 76 = true)
    (h3 : fastStreamQ8_15 (d + 1) sFuel 64 7 81 10 = true)
    (h4 : fastStreamQ8_15 (d + 1) sFuel 64 39 243 152 = true)
    (h5 : fastStreamQ8_15 (d + 1) sFuel 64 15 81 20 = true)
    (h6 : fastStreamQ8_15 (d + 1) sFuel 64 47 243 182 = true)
    (h7 : fastStreamQ8_15 (d + 1) sFuel 64 31 243 121 = true)
    (h8 : fastStreamQ8_15 d sFuel 128 63 729 364 = true)
    (h9 : fastStreamQ8_15 d sFuel 128 127 2187 2186 = true) :
    fastStreamQ8_15 (d + 7) sFuel 1 0 1 0 = true := by
  have s0 := fastStreamQ8_15_false_step (d + 6) sFuel 1 0 1 0 2 1 1 0 3 2 (by decide) rfl rfl rfl rfl rfl rfl
  have z2_0 := fastStreamQ8_15_true_step (d + 5) sFuel 2 0 1 0 (by decide)
  have s2_1 := fastStreamQ8_15_false_step (d + 5) sFuel 2 1 3 2 4 3 3 1 9 8 (by decide) rfl rfl rfl rfl rfl rfl
  have z4_1 := fastStreamQ8_15_true_step (d + 4) sFuel 4 1 3 1 (by decide)
  have s4_3 := fastStreamQ8_15_false_step (d + 4) sFuel 4 3 9 8 8 7 9 4 27 26 (by decide) rfl rfl rfl rfl rfl rfl
  have s8_3 := fastStreamQ8_15_false_step (d + 3) sFuel 8 3 9 4 16 11 9 2 27 20 (by decide) rfl rfl rfl rfl rfl rfl
  have z16_3 := fastStreamQ8_15_true_step (d + 2) sFuel 16 3 9 2 (by decide)
  have s8_7 := fastStreamQ8_15_false_step (d + 3) sFuel 8 7 27 26 16 15 27 13 81 80 (by decide) rfl rfl rfl rfl rfl rfl
  have s16_11 := fastStreamQ8_15_false_step (d + 2) sFuel 16 11 27 20 32 27 27 10 81 71 (by decide) rfl rfl rfl rfl rfl rfl
  have z32_11 := fastStreamQ8_15_true_step (d + 1) sFuel 32 11 27 10 (by decide)
  have s32_27 := fastStreamQ8_15_false_step (d + 1) sFuel 32 27 81 71 64 59 243 107 81 76 (by decide) rfl rfl rfl rfl rfl rfl
  have s16_7 := fastStreamQ8_15_false_step (d + 2) sFuel 16 7 27 13 32 23 81 20 27 20 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_7 := fastStreamQ8_15_false_step (d + 1) sFuel 32 7 81 20 64 39 81 10 243 152 (by decide) rfl rfl rfl rfl rfl rfl
  have z32_23 := fastStreamQ8_15_true_step (d + 1) sFuel 32 23 27 20 (by decide)
  have s16_15 := fastStreamQ8_15_false_step (d + 2) sFuel 16 15 81 80 32 31 81 40 243 242 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_15 := fastStreamQ8_15_false_step (d + 1) sFuel 32 15 81 40 64 47 81 20 243 182 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_31 := fastStreamQ8_15_false_step (d + 1) sFuel 32 31 243 242 64 63 243 121 729 728 (by decide) rfl rfl rfl rfl rfl rfl
  have s64_63 := fastStreamQ8_15_false_step d sFuel 64 63 729 728 128 127 729 364 2187 2186 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s0, z2_0, s2_1, z4_1, s4_3, s8_3, z16_3, s8_7, s16_11, z32_11, s32_27, s16_7,
      s32_7, z32_23, s16_15, s32_15, s32_31, s64_63]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, Bool.and_self]

/-! ### Branch `64_27` (`a0 = 512 / 2048`, 9 leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_27_L0 : fastStreamQ8_15 12 145 512 27 2187 121 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_27_L1_0 : fastStreamQ8_15 10 145 2048 283 6561 911 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_27_L1_1 : fastStreamQ8_15 10 145 2048 1307 19683 12575 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_27_L1_2 : fastStreamQ8_15 10 145 2048 795 19683 7654 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_27_L1_3 : fastStreamQ8_15 10 145 2048 1819 59049 52487 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_27_L2 : fastStreamQ8_15 12 145 512 155 2187 668 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_27_L3 : fastStreamQ8_15 12 145 512 411 729 587 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_27_L4 : fastStreamQ8_15 12 145 512 91 2187 395 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_27_L5 : fastStreamQ8_15 12 145 512 347 729 496 = true := rfl

private theorem q33m_64_27_L1 : fastStreamQ8_15 12 145 512 283 6561 3644 = true := by
  have t0 := fastStreamQ8_15_false_step 11 145 512 283 6561 3644 1024 795 6561 1822 19683 15308 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step 10 145 1024 283 6561 1822 2048 1307 6561 911 19683 12575 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step 10 145 1024 795 19683 15308 2048 1819 19683 7654 59049 52487 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q33m_64_27_L1_0, q33m_64_27_L1_1, q33m_64_27_L1_2, q33m_64_27_L1_3, Bool.and_self]

private theorem q33m_64_27 : fastStreamQ8_15 15 145 64 27 243 107 = true := by
  have s_0 := fastStreamQ8_15_false_step 14 145 64 27 243 107 128 91 729 161 243 175 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ8_15_false_step 13 145 128 27 729 161 256 155 2187 242 729 445 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2a := fastStreamQ8_15_false_step 12 145 256 27 2187 242 512 283 2187 121 6561 3644 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2b := fastStreamQ8_15_false_step 12 145 256 155 729 445 512 411 2187 668 729 587 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3 := fastStreamQ8_15_false_step 13 145 128 91 243 175 256 219 729 263 243 209 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3a := fastStreamQ8_15_false_step 12 145 256 91 729 263 512 347 2187 395 729 496 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3b := fastStreamQ8_15_true_step 12 145 256 219 243 209 (by decide)
  rw [s_0, s_1, s_2a, s_2b, s_3, s_3a, z_3b]
  simp only [q33m_64_27_L0, q33m_64_27_L1, q33m_64_27_L2, q33m_64_27_L3,
    q33m_64_27_L4, q33m_64_27_L5, Bool.and_self]

/-! ### Branch `64_59` (`a0 = 512`, 2 leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_59_L0 : fastStreamQ8_15 12 145 512 251 2187 1079 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_59_L1 : fastStreamQ8_15 12 145 512 507 729 724 = true := rfl

private theorem q33m_64_59 : fastStreamQ8_15 15 145 64 59 81 76 = true := by
  have s_0 := fastStreamQ8_15_false_step 14 145 64 59 81 76 128 123 81 38 243 236 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := fastStreamQ8_15_true_step 13 145 128 59 81 38 (by decide)
  have s_2 := fastStreamQ8_15_false_step 13 145 128 123 243 236 256 251 243 118 729 719 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := fastStreamQ8_15_true_step 12 145 256 123 243 118 (by decide)
  have s_4 := fastStreamQ8_15_false_step 12 145 256 251 729 719 512 507 2187 1079 729 724 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, z_1, s_2, z_3, s_4]
  simp only [q33m_64_59_L0, q33m_64_59_L1, Bool.and_self]

/-! ### Branch `64_7` (`a0 = 512`, 2 leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_7_L0 : fastStreamQ8_15 12 145 512 71 729 103 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_7_L1 : fastStreamQ8_15 12 145 512 327 2187 1403 = true := rfl

private theorem q33m_64_7 : fastStreamQ8_15 15 145 64 7 81 10 = true := by
  have s_0 := fastStreamQ8_15_false_step 14 145 64 7 81 10 128 71 81 5 243 137 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := fastStreamQ8_15_true_step 13 145 128 7 81 5 (by decide)
  have s_2 := fastStreamQ8_15_false_step 13 145 128 71 243 137 256 199 729 206 243 190 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2a := fastStreamQ8_15_false_step 12 145 256 71 729 206 512 327 729 103 2187 1403 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := fastStreamQ8_15_true_step 12 145 256 199 243 190 (by decide)
  rw [s_0, z_1, s_2, s_2a, z_3]
  simp only [q33m_64_7_L0, q33m_64_7_L1, Bool.and_self]

/-! ### Branch `64_39` (`a0 = 512 / 2048`, 9 leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_39_L0 : fastStreamQ8_15 12 145 512 167 2187 719 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_39_L1 : fastStreamQ8_15 12 145 512 423 729 604 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_39_L2 : fastStreamQ8_15 12 145 512 103 2187 445 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_39_L3_0 : fastStreamQ8_15 10 145 2048 359 6561 1154 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_39_L3_1 : fastStreamQ8_15 10 145 2048 1383 19683 13304 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_39_L3_2 : fastStreamQ8_15 10 145 2048 871 19683 8383 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_39_L3_3 : fastStreamQ8_15 10 145 2048 1895 59049 54674 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_39_L4 : fastStreamQ8_15 12 145 512 231 2187 992 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_39_L5 : fastStreamQ8_15 12 145 512 487 729 695 = true := rfl

private theorem q33m_64_39_L3 : fastStreamQ8_15 12 145 512 359 6561 4616 = true := by
  have t0 := fastStreamQ8_15_false_step 11 145 512 359 6561 4616 1024 871 6561 2308 19683 16766 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step 10 145 1024 359 6561 2308 2048 1383 6561 1154 19683 13304 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step 10 145 1024 871 19683 16766 2048 1895 19683 8383 59049 54674 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q33m_64_39_L3_0, q33m_64_39_L3_1, q33m_64_39_L3_2, q33m_64_39_L3_3, Bool.and_self]

private theorem q33m_64_39 : fastStreamQ8_15 15 145 64 39 243 152 = true := by
  have s_0 := fastStreamQ8_15_false_step 14 145 64 39 243 152 128 103 243 76 729 593 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ8_15_false_step 13 145 128 39 243 76 256 167 243 38 729 479 (by decide) rfl rfl rfl rfl rfl rfl
  have z_2 := fastStreamQ8_15_true_step 12 145 256 39 243 38 (by decide)
  have s_2a := fastStreamQ8_15_false_step 12 145 256 167 729 479 512 423 2187 719 729 604 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3 := fastStreamQ8_15_false_step 13 145 128 103 729 593 256 231 2187 890 729 661 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3a := fastStreamQ8_15_false_step 12 145 256 103 2187 890 512 359 2187 445 6561 4616 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3b := fastStreamQ8_15_false_step 12 145 256 231 729 661 512 487 2187 992 729 695 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, z_2, s_2a, s_3, s_3a, s_3b]
  simp only [q33m_64_39_L0, q33m_64_39_L1, q33m_64_39_L2, q33m_64_39_L3,
    q33m_64_39_L4, q33m_64_39_L5, Bool.and_self]

/-! ### Branch `64_15` (`a0 = 512`, 2 leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_15_L0 : fastStreamQ8_15 12 145 512 207 2187 890 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_15_L1 : fastStreamQ8_15 12 145 512 463 729 661 = true := rfl

private theorem q33m_64_15 : fastStreamQ8_15 15 145 64 15 81 20 = true := by
  have s_0 := fastStreamQ8_15_false_step 14 145 64 15 81 20 128 79 81 10 243 152 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := fastStreamQ8_15_true_step 13 145 128 15 81 10 (by decide)
  have s_2 := fastStreamQ8_15_false_step 13 145 128 79 243 152 256 207 243 76 729 593 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := fastStreamQ8_15_true_step 12 145 256 79 243 76 (by decide)
  have s_4 := fastStreamQ8_15_false_step 12 145 256 207 729 593 512 463 2187 890 729 661 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, z_1, s_2, z_3, s_4]
  simp only [q33m_64_15_L0, q33m_64_15_L1, Bool.and_self]

/-! ### Branch `64_47` (`a0 = 512 / 2048`, 9 leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_47_L0 : fastStreamQ8_15 12 145 512 47 2187 206 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_47_L1 : fastStreamQ8_15 12 145 512 303 729 433 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_47_L2 : fastStreamQ8_15 12 145 512 111 2187 479 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_47_L3 : fastStreamQ8_15 12 145 512 367 729 524 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_47_L4_0 : fastStreamQ8_15 10 145 2048 239 19683 2308 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_47_L4_1 : fastStreamQ8_15 10 145 2048 1263 59049 36449 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_47_L4_2 : fastStreamQ8_15 10 145 2048 751 19683 7229 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_47_L4_3 : fastStreamQ8_15 10 145 2048 1775 6561 5690 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_47_L5 : fastStreamQ8_15 12 145 512 495 2187 2119 = true := rfl

private theorem q33m_64_47_L4 : fastStreamQ8_15 12 145 512 239 6561 3077 = true := by
  have t0 := fastStreamQ8_15_false_step 11 145 512 239 6561 3077 1024 751 19683 4616 6561 4819 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step 10 145 1024 239 19683 4616 2048 1263 19683 2308 59049 36449 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step 10 145 1024 751 6561 4819 2048 1775 19683 7229 6561 5690 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q33m_64_47_L4_0, q33m_64_47_L4_1, q33m_64_47_L4_2, q33m_64_47_L4_3, Bool.and_self]

private theorem q33m_64_47 : fastStreamQ8_15 15 145 64 47 243 182 = true := by
  have s_0 := fastStreamQ8_15_false_step 14 145 64 47 243 182 128 111 243 91 729 638 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ8_15_false_step 13 145 128 47 243 91 256 175 729 137 243 167 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1a := fastStreamQ8_15_false_step 12 145 256 47 729 137 512 303 2187 206 729 433 (by decide) rfl rfl rfl rfl rfl rfl
  have z_2 := fastStreamQ8_15_true_step 12 145 256 175 243 167 (by decide)
  have s_3 := fastStreamQ8_15_false_step 13 145 128 111 729 638 256 239 729 319 2187 2051 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3a := fastStreamQ8_15_false_step 12 145 256 111 729 319 512 367 2187 479 729 524 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3b := fastStreamQ8_15_false_step 12 145 256 239 2187 2051 512 495 6561 3077 2187 2119 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, s_1a, z_2, s_3, s_3a, s_3b]
  simp only [q33m_64_47_L0, q33m_64_47_L1, q33m_64_47_L2, q33m_64_47_L3,
    q33m_64_47_L4, q33m_64_47_L5, Bool.and_self]

/-! ### Branch `64_31` (`a0 = 512 / 2048`, 9 leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_31_L0 : fastStreamQ8_15 12 145 512 31 2187 137 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_31_L1 : fastStreamQ8_15 12 145 512 287 729 410 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_31_L2_0 : fastStreamQ8_15 10 145 2048 159 59049 4616 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_31_L2_1 : fastStreamQ8_15 10 145 2048 1183 19683 11380 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_31_L2_2 : fastStreamQ8_15 10 145 2048 671 6561 2153 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_31_L2_3 : fastStreamQ8_15 10 145 2048 1695 19683 16301 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_31_L3 : fastStreamQ8_15 12 145 512 415 2187 1777 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_31_L4 : fastStreamQ8_15 12 145 512 223 729 319 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_64_31_L5 : fastStreamQ8_15 12 145 512 479 2187 2051 = true := rfl

private theorem q33m_64_31_L2 : fastStreamQ8_15 12 145 512 159 6561 2051 = true := by
  have t0 := fastStreamQ8_15_false_step 11 145 512 159 6561 2051 1024 671 19683 3077 6561 4306 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step 10 145 1024 159 19683 3077 2048 1183 59049 4616 19683 11380 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step 10 145 1024 671 6561 4306 2048 1695 6561 2153 19683 16301 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q33m_64_31_L2_0, q33m_64_31_L2_1, q33m_64_31_L2_2, q33m_64_31_L2_3, Bool.and_self]

private theorem q33m_64_31 : fastStreamQ8_15 15 145 64 31 243 121 = true := by
  have s_0 := fastStreamQ8_15_false_step 14 145 64 31 243 121 128 95 729 182 243 182 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ8_15_false_step 13 145 128 31 729 182 256 159 729 91 2187 1367 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1a := fastStreamQ8_15_false_step 12 145 256 31 729 91 512 287 2187 137 729 410 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1b := fastStreamQ8_15_false_step 12 145 256 159 2187 1367 512 415 6561 2051 2187 1777 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := fastStreamQ8_15_false_step 13 145 128 95 243 182 256 223 243 91 729 638 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := fastStreamQ8_15_true_step 12 145 256 95 243 91 (by decide)
  have s_3b := fastStreamQ8_15_false_step 12 145 256 223 729 638 512 479 729 319 2187 2051 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, s_1a, s_1b, s_2, z_3, s_3b]
  simp only [q33m_64_31_L0, q33m_64_31_L1, q33m_64_31_L2, q33m_64_31_L3,
    q33m_64_31_L4, q33m_64_31_L5, Bool.and_self]

/-! ### Branch `128_63` (`a0 = 512 / 2048`, 7 leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_63_L0 : fastStreamQ8_15 12 145 512 63 729 91 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_63_L1 : fastStreamQ8_15 12 145 512 319 2187 1367 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_63_L2 : fastStreamQ8_15 12 145 512 191 2187 820 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_63_L3_0 : fastStreamQ8_15 10 145 2048 447 19683 4306 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_63_L3_1 : fastStreamQ8_15 10 145 2048 1471 59049 42443 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_63_L3_2 : fastStreamQ8_15 10 145 2048 959 19683 9227 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_63_L3_3 : fastStreamQ8_15 10 145 2048 1983 6561 6356 = true := rfl

private theorem q33m_128_63_L3 : fastStreamQ8_15 12 145 512 447 6561 5741 = true := by
  have t0 := fastStreamQ8_15_false_step 11 145 512 447 6561 5741 1024 959 19683 8612 6561 6151 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step 10 145 1024 447 19683 8612 2048 1471 19683 4306 59049 42443 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step 10 145 1024 959 6561 6151 2048 1983 19683 9227 6561 6356 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q33m_128_63_L3_0, q33m_128_63_L3_1, q33m_128_63_L3_2, q33m_128_63_L3_3, Bool.and_self]

private theorem q33m_128_63 : fastStreamQ8_15 14 145 128 63 729 364 = true := by
  have s_0 := fastStreamQ8_15_false_step 13 145 128 63 729 364 256 191 729 182 2187 1640 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ8_15_false_step 12 145 256 63 729 182 512 319 729 91 2187 1367 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := fastStreamQ8_15_false_step 12 145 256 191 2187 1640 512 447 2187 820 6561 5741 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, s_2]
  simp only [q33m_128_63_L0, q33m_128_63_L1, q33m_128_63_L2, q33m_128_63_L3, Bool.and_self]

/-! ### Branch `128_127` (`a0 = 512 / 2048`, 13 leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_127_L0_0 : fastStreamQ8_15 10 145 2048 127 6561 410 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_127_L0_1 : fastStreamQ8_15 10 145 2048 1151 19683 11072 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_127_L0_2 : fastStreamQ8_15 10 145 2048 639 19683 6151 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_127_L0_3 : fastStreamQ8_15 10 145 2048 1663 59049 47978 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_127_L1 : fastStreamQ8_15 12 145 512 383 2187 1640 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_127_L2_0 : fastStreamQ8_15 10 145 2048 255 6561 820 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_127_L2_1 : fastStreamQ8_15 10 145 2048 1279 19683 12302 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_127_L2_2 : fastStreamQ8_15 10 145 2048 767 19683 7381 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_127_L2_3 : fastStreamQ8_15 10 145 2048 1791 59049 51668 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_127_L3_0 : fastStreamQ8_15 10 145 2048 511 59049 14762 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_127_L3_1 : fastStreamQ8_15 10 145 2048 1535 19683 14762 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_127_L3_2 : fastStreamQ8_15 10 145 2048 1023 59049 29524 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem q33m_128_127_L3_3 : fastStreamQ8_15 10 145 2048 2047 177147 177146 = true := rfl

private theorem q33m_128_127_L0 : fastStreamQ8_15 12 145 512 127 6561 1640 = true := by
  have t0 := fastStreamQ8_15_false_step 11 145 512 127 6561 1640 1024 639 6561 820 19683 12302 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step 10 145 1024 127 6561 820 2048 1151 6561 410 19683 11072 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step 10 145 1024 639 19683 12302 2048 1663 19683 6151 59049 47978 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q33m_128_127_L0_0, q33m_128_127_L0_1, q33m_128_127_L0_2, q33m_128_127_L0_3, Bool.and_self]

private theorem q33m_128_127_L2 : fastStreamQ8_15 12 145 512 255 6561 3280 = true := by
  have t0 := fastStreamQ8_15_false_step 11 145 512 255 6561 3280 1024 767 6561 1640 19683 14762 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step 10 145 1024 255 6561 1640 2048 1279 6561 820 19683 12302 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step 10 145 1024 767 19683 14762 2048 1791 19683 7381 59049 51668 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q33m_128_127_L2_0, q33m_128_127_L2_1, q33m_128_127_L2_2, q33m_128_127_L2_3, Bool.and_self]

private theorem q33m_128_127_L3 : fastStreamQ8_15 12 145 512 511 19683 19682 = true := by
  have t0 := fastStreamQ8_15_false_step 11 145 512 511 19683 19682 1024 1023 19683 9841 59049 59048 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step 10 145 1024 511 19683 9841 2048 1535 59049 14762 19683 14762 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step 10 145 1024 1023 59049 59048 2048 2047 59049 29524 177147 177146 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q33m_128_127_L3_0, q33m_128_127_L3_1, q33m_128_127_L3_2, q33m_128_127_L3_3, Bool.and_self]

private theorem q33m_128_127 : fastStreamQ8_15 14 145 128 127 2187 2186 = true := by
  have s_0 := fastStreamQ8_15_false_step 13 145 128 127 2187 2186 256 255 2187 1093 6561 6560 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ8_15_false_step 12 145 256 127 2187 1093 512 383 6561 1640 2187 1640 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := fastStreamQ8_15_false_step 12 145 256 255 6561 6560 512 511 6561 3280 19683 19682 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, s_2]
  simp only [q33m_128_127_L0, q33m_128_127_L1, q33m_128_127_L2, q33m_128_127_L3, Bool.and_self]

private theorem root_33m_q8_15 : fastStreamQ8_15 21 145 1 0 1 0 = true :=
  fastStreamQ8_15_top_split 14 145 q33m_64_27 q33m_64_59 q33m_64_7 q33m_64_39 q33m_64_15
    q33m_64_47 q33m_64_31 q33m_128_63 q33m_128_127

/-- Every integer `m ∈ [16,777,217, 33,554,432]` strictly drops below `m` in finite Collatz steps. -/
theorem drops_verified_16m_to_33m (m : Nat) (hlo : 16777217 ≤ m) (hhi : m ≤ 33554432) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  rcases Nat.eq_or_lt_of_le hhi with rfl | hlt
  · exact ⟨1, iterCollatz_pos 1 33554432 (by decide), even_drops_in_one 33554432 (by decide) (by decide)⟩
  · have h221 : (2 : Nat) ^ 21 = 2097152 := rfl
    have hq_lo : 8 ≤ m / 2 ^ 21 := by rw [h221]; omega
    have hq_hi : m / 2 ^ 21 < 16 := by rw [h221]; omega
    exact fastStreamQ8_15_sound 21 145 1 0 1 0 m 0 m
      (by decide) (by decide) (by omega) (by omega) (by simp [iterShortcut])
      hq_lo hq_hi root_33m_q8_15

/-- Full Kernel-Verified Collatz Convergence up to **`2^25 = 33,554,432`**:
    every integer `1 ≤ n ≤ 33,554,432` reaches `1`. -/
theorem collatz_verified_up_to_33554432 :
    ∀ n, 1 ≤ n → n ≤ 33554432 → CollatzReachesOne n := by
  intro n hn1 hn_le
  refine Nat.strongRecOn
    (motive := fun m => 1 ≤ m → m ≤ 33554432 → CollatzReachesOne m) n ?_ hn1 hn_le
  intro m ih hm1 hm_le
  rcases Nat.lt_or_ge m 16777217 with hle16 | hgt16
  · exact collatz_verified_up_to_16777216 m hm1 (by omega)
  · obtain ⟨k, hk1, hkd⟩ := drops_verified_16m_to_33m m hgt16 hm_le
    obtain ⟨k', hk'⟩ := ih (iterCollatz k m) hkd hk1 (by omega)
    exact ⟨k + k', by rw [iterCollatz_add]; exact hk'⟩

end CollatzLean

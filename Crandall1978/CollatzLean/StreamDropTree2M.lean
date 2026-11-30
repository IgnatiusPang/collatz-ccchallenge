import CollatzLean.DropTreeMod262144

namespace CollatzLean

/-!
# Phase 20A: Single-Pass Streaming `DropTree` & `2^20` / `2^21` Stopping-Time Densities

Replaces the `O(d²)` prefix re-simulation of `treeDrops`/`treeSurvCount` (`TerrasDensity.lean`,
`DropTreeMod262144.lean`) with an `O(1)`-per-edge, fuel-free single-pass streaming binary
`DropTree` (`streamDrops` / `streamSurvCount`), unlocking deep kernel certification at `2^20`
and `2^21`:

1. **`dropsMod1048576` & `stopping_time_density_mod_1048576`:**
   Certifies **`1,021,248 / 1,048,576` (`97.39%`)** stopping-time density modulo `2^20 = 1,048,576`
   with only **`27,328`** surviving residue classes (`< 2.61%`).
2. **`dropsMod2097152` & `stopping_time_density_mod_2097152`:**
   Certifies **`2,050,541 / 2,097,152` (`97.78%`)** stopping-time density modulo `2^21 = 2,097,152`
   with only **`46,611`** surviving residue classes (`< 2.23%`).
-/

/-- Local base descent test in the single-pass streaming binary `DropTree`:
    either `2 * q` (`m` even), `4 * q + 1` (`m ≡ 1 mod 4`), or `a < a0 ∧ b < b0 ∧ 1 ≤ b`. -/
def streamNodeDrops (a0 b0 a b : Nat) : Bool :=
  (a0 == 2 && b0 == 0) || (a0 == 4 && b0 == 1) || (a < a0 && b < b0 && decide (1 ≤ b))

/-- Single-pass fuel-free streaming `DropTree` evaluator at depth `d`:
    maintains exact affine class `m = a0 * q + b0` and current iterate `iterShortcut s m = a * q + b`,
    taking one exact shortcut step along each `q = 2*q'` / `q = 2*q' + 1` dyadic split. -/
def streamDrops : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, a0, b0, a, b, _ => streamNodeDrops a0 b0 a b
  | d + 1, a0, b0, a, b, m =>
    if streamNodeDrops a0 b0 a b then true
    else if (m / a0) % 2 == 0 then
      let aL := if b % 2 == 0 then a else 3 * a
      let bL := if b % 2 == 0 then b / 2 else (3 * b + 1) / 2
      streamDrops d (2 * a0) b0 aL bL m
    else
      let bR0 := b + a
      let aR := if bR0 % 2 == 0 then a else 3 * a
      let bR := if bR0 % 2 == 0 then bR0 / 2 else (3 * bR0 + 1) / 2
      streamDrops d (2 * a0) (b0 + a0) aR bR m

/-- Exact survivor count (`mod 2^d`) in the single-pass streaming `DropTree` below `(a0, b0, a, b)`. -/
def streamSurvCount : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, a0, b0, a, b => if streamNodeDrops a0 b0 a b then 0 else 1
  | d + 1, a0, b0, a, b =>
    if streamNodeDrops a0 b0 a b then 0
    else
      let aL := if b % 2 == 0 then a else 3 * a
      let bL := if b % 2 == 0 then b / 2 else (3 * b + 1) / 2
      let bR0 := b + a
      let aR := if bR0 % 2 == 0 then a else 3 * a
      let bR := if bR0 % 2 == 0 then bR0 / 2 else (3 * bR0 + 1) / 2
      streamSurvCount d (2 * a0) b0 aL bL +
      streamSurvCount d (2 * a0) (b0 + a0) aR bR

/-- Depth-20 single-pass streaming `DropTree` modulo `1,048,576 = 2^20`. -/
def dropsMod1048576 (n : Nat) : Bool :=
  streamDrops 20 1 0 1 0 n

/-- Depth-21 single-pass streaming `DropTree` modulo `2,097,152 = 2^21`. -/
def dropsMod2097152 (n : Nat) : Bool :=
  streamDrops 21 1 0 1 0 n

private theorem streamNodeDrops_sound (a0 b0 a b q s m : Nat)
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

private theorem shortcut_even_coeff_step (a b q' : Nat) (hb : b % 2 = 0) :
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

private theorem shortcut_odd_coeff_step (a b q' : Nat) (hb : b % 2 = 1) :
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

private theorem div_linear_eq (a0 b0 q : Nat) (hb0 : b0 < a0) :
    (a0 * q + b0) / a0 = q := by
  have ha0 : 0 < a0 := by omega
  rw [Nat.add_comm (a0 * q) b0, Nat.add_mul_div_left b0 q ha0, Nat.div_eq_of_lt hb0, Nat.zero_add]

theorem streamDrops_sound :
    ∀ (d a0 b0 a b q s m : Nat),
      0 < a0 → b0 < a0 → 2 ≤ m → m = a0 * q + b0 → iterShortcut s m = a * q + b →
      streamDrops d a0 b0 a b m = true →
      ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  intro d
  induction d with
  | zero =>
    intro a0 b0 a b q s m ha0 hb0 hm2 hm_eq hsc_eq h
    exact streamNodeDrops_sound a0 b0 a b q s m ha0 hb0 hm2 hm_eq hsc_eq h
  | succ d ih =>
    intro a0 b0 a b q s m ha0 hb0 hm2 hm_eq hsc_eq h
    simp only [streamDrops] at h
    by_cases hnode : streamNodeDrops a0 b0 a b = true
    · exact streamNodeDrops_sound a0 b0 a b q s m ha0 hb0 hm2 hm_eq hsc_eq hnode
    · have hnf : streamNodeDrops a0 b0 a b = false := Bool.eq_false_iff.mpr hnode
      rw [hnf] at h
      have hdiv : m / a0 = q := by rw [hm_eq]; exact div_linear_eq a0 b0 q hb0
      rw [hdiv] at h
      rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
      · have hq0_b : (q % 2 == 0) = true := beq_iff_eq.mpr hq0
        simp only [hq0_b, ↓reduceIte] at h
        let q' := q / 2
        have hq_eq : q = 2 * q' := by omega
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
            exact shortcut_even_coeff_step a b q' hb0'
          · have hnb : (b % 2 == 0) = false := by rw [hb1']; rfl
            simp only [hnb, Bool.false_eq_true, ↓reduceIte]
            exact shortcut_odd_coeff_step a b q' hb1'
        exact ih (2 * a0) b0 _ _ q' (s + 1) m (by omega) (by omega) hm2 hm_next hsc_next h
      · have hq1_b : (q % 2 == 0) = false := by rw [hq1]; rfl
        simp only [hq1_b, Bool.false_eq_true, ↓reduceIte] at h
        let q' := q / 2
        have hq_eq : q = 2 * q' + 1 := by omega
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
            exact shortcut_even_coeff_step a (b + a) q' hb0'
          · have hnb : ((b + a) % 2 == 0) = false := by rw [hb1']; rfl
            simp only [hnb, Bool.false_eq_true, ↓reduceIte]
            exact shortcut_odd_coeff_step a (b + a) q' hb1'
        exact ih (2 * a0) (b0 + a0) _ _ q' (s + 1) m (by omega) (by omega) hm2 hm_next hsc_next h

private theorem streamDrops_periodic :
    ∀ (d a0 b0 a b m q : Nat),
      0 < a0 →
      streamDrops d a0 b0 a b (2 ^ d * a0 * q + m) = streamDrops d a0 b0 a b m := by
  intro d
  induction d with
  | zero =>
    intro _ _ _ _ _ _ _
    rfl
  | succ d ih =>
    intro a0 b0 a b m q ha0
    simp only [streamDrops]
    cases hnd : streamNodeDrops a0 b0 a b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv : ((2 ^ (d + 1) * a0 * q + m) / a0) % 2 = (m / a0) % 2 := by
        have hexp : 2 ^ (d + 1) * a0 * q + m = m + a0 * (2 ^ (d + 1) * q) := by
          rw [Nat.add_comm, Nat.mul_right_comm (2 ^ (d + 1)) a0 q, Nat.mul_comm (2 ^ (d + 1) * q) a0]
        rw [hexp, Nat.add_mul_div_left m (2 ^ (d + 1) * q) ha0]
        have hev : (2 ^ (d + 1) * q) % 2 = 0 := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
          omega
        omega
      rw [hdiv]
      have hpow : 2 ^ (d + 1) * a0 * q + m = 2 ^ d * (2 * a0) * q + m := by
        rw [Nat.pow_succ, Nat.mul_assoc (2 ^ d) 2 a0]
      rw [hpow]
      split
      · exact ih (2 * a0) b0 _ _ m q (by omega)
      · exact ih (2 * a0) (b0 + a0) _ _ m q (by omega)
    · rfl

/-- Exact `2^20 = 1,048,576`-periodicity of `dropsMod1048576`. -/
theorem dropsMod1048576_periodic (q r : Nat) :
    dropsMod1048576 (1048576 * q + r) = dropsMod1048576 r := by
  unfold dropsMod1048576
  have h20 : (1048576 : Nat) = 2 ^ 20 * 1 := rfl
  rw [h20]
  exact streamDrops_periodic 20 1 0 1 0 r q (by decide)

/-- Exact `2^21 = 2,097,152`-periodicity of `dropsMod2097152`. -/
theorem dropsMod2097152_periodic (q r : Nat) :
    dropsMod2097152 (2097152 * q + r) = dropsMod2097152 r := by
  unfold dropsMod2097152
  have h21 : (2097152 : Nat) = 2 ^ 21 * 1 := rfl
  rw [h21]
  exact streamDrops_periodic 21 1 0 1 0 r q (by decide)

private theorem countBelow_even_odd_20a (P : Nat → Bool) (N : Nat) :
    countBelow P (2 * N) =
      countBelow (fun i => P (2 * i)) N + countBelow (fun i => P (2 * i + 1)) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have h2 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    rw [h2]
    simp only [countBelow, ih]
    by_cases h1 : P (2 * N) = true <;> by_cases h2b : P (2 * N + 1) = true <;>
      simp [h1, h2b] <;> omega

private theorem countBelow_complement_20a (P : Nat → Bool) (N : Nat) :
    countBelow P N + countBelow (fun i => !P i) N = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [countBelow]
    by_cases h1 : P N = true <;> simp [h1] <;> omega

private theorem countBelow_false_20a (n : Nat) : countBelow (fun _ => false) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [countBelow, ih]

private theorem countBelow_not_streamDrops_eq (d a0 b0 a b : Nat) (hb0 : b0 < a0) :
    countBelow (fun q => !streamDrops d a0 b0 a b (a0 * q + b0)) (2 ^ d) =
      streamSurvCount d a0 b0 a b := by
  induction d generalizing a0 b0 a b with
  | zero =>
    have h20 : (2 : Nat) ^ 0 = 1 := rfl
    rw [h20]
    simp only [countBelow, streamDrops, streamSurvCount, Nat.zero_add]
    by_cases h : streamNodeDrops a0 b0 a b = true <;> simp [h]
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, countBelow_even_odd_20a]
    simp only [streamSurvCount]
    cases hnd : streamNodeDrops a0 b0 a b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha0 : 0 < a0 := by omega
      have hl :
          (fun q => !streamDrops (d + 1) a0 b0 a b (a0 * (2 * q) + b0)) =
            (fun q => !streamDrops d (2 * a0) b0
              (if b % 2 == 0 then a else 3 * a)
              (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2)
              ((2 * a0) * q + b0)) := by
        funext q
        have hdiv : (a0 * (2 * q) + b0) / a0 = 2 * q := div_linear_eq a0 b0 (2 * q) hb0
        have heq : a0 * (2 * q) + b0 = (2 * a0) * q + b0 := by
          rw [Nat.mul_left_comm a0 2 q, ← Nat.mul_assoc 2 a0 q]
        rw [streamDrops, hnd]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hdiv, Nat.mul_mod_right]
        simp only [beq_self_eq_true, ↓reduceIte, heq]
      have hr :
          (fun q => !streamDrops (d + 1) a0 b0 a b (a0 * (2 * q + 1) + b0)) =
            (fun q => !streamDrops d (2 * a0) (b0 + a0)
              (if (b + a) % 2 == 0 then a else 3 * a)
              (if (b + a) % 2 == 0 then (b + a) / 2 else (3 * (b + a) + 1) / 2)
              ((2 * a0) * q + (b0 + a0))) := by
        funext q
        have hdiv : (a0 * (2 * q + 1) + b0) / a0 = 2 * q + 1 := div_linear_eq a0 b0 (2 * q + 1) hb0
        have hodd_m : (2 * q + 1) % 2 = 1 := by omega
        have hodd : ((2 * q + 1) % 2 == 0) = false := by rw [hodd_m]; rfl
        have heq : a0 * (2 * q + 1) + b0 = (2 * a0) * q + (b0 + a0) := by
          calc
            a0 * (2 * q + 1) + b0 = a0 * (2 * q) + a0 + b0 := by rw [Nat.mul_add, Nat.mul_one]
            _ = (2 * a0) * q + (b0 + a0) := by
                  rw [Nat.mul_left_comm a0 2 q, ← Nat.mul_assoc 2 a0 q]; omega
        rw [streamDrops, hnd]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hdiv, hodd]
        simp only [Bool.false_eq_true, ↓reduceIte, heq]
      rw [hl, hr, ih (2 * a0) b0 _ _ (by omega), ih (2 * a0) (b0 + a0) _ _ (by omega)]
    · simp only [↓reduceIte]
      have htrue : ∀ m, streamDrops (d + 1) a0 b0 a b m = true := by
        intro m
        simp [streamDrops, hnd]
      simp only [htrue, Bool.not_true, countBelow_false_20a]

private theorem streamSurvCount_false_step (d a0 b0 a b a2 b2 aL bL aR bR : Nat)
    (h : streamNodeDrops a0 b0 a b = false)
    (ha2 : 2 * a0 = a2) (hb2 : b0 + a0 = b2)
    (haL : (if b % 2 == 0 then a else 3 * a) = aL)
    (hbL : (if b % 2 == 0 then b / 2 else (3 * b + 1) / 2) = bL)
    (haR : (if (b + a) % 2 == 0 then a else 3 * a) = aR)
    (hbR : (if (b + a) % 2 == 0 then (b + a) / 2 else (3 * (b + a) + 1) / 2) = bR) :
    streamSurvCount (d + 1) a0 b0 a b =
      streamSurvCount d a2 b0 aL bL +
      streamSurvCount d a2 b2 aR bR := by
  simp only [streamSurvCount, h, Bool.false_eq_true, ↓reduceIte, ha2, hb2, haL, hbL, haR, hbR]

private theorem streamSurvCount_true_step (d a0 b0 a b : Nat) (h : streamNodeDrops a0 b0 a b = true) :
    streamSurvCount (d + 1) a0 b0 a b = 0 := by
  simp [streamSurvCount, h]

private theorem streamSurvCount_top_split (d : Nat) :
    streamSurvCount (d + 7) 1 0 1 0 =
      streamSurvCount (d + 1) 64 27 243 107 +
      streamSurvCount (d + 1) 64 59 81 76 +
      streamSurvCount (d + 1) 64 7 81 10 +
      streamSurvCount (d + 1) 64 39 243 152 +
      streamSurvCount (d + 1) 64 15 81 20 +
      streamSurvCount (d + 1) 64 47 243 182 +
      streamSurvCount (d + 1) 64 31 243 121 +
      streamSurvCount d 128 63 729 364 +
      streamSurvCount d 128 127 2187 2186 := by
  have s0 := streamSurvCount_false_step (d + 6) 1 0 1 0 2 1 1 0 3 2 (by decide) rfl rfl rfl rfl rfl rfl
  have z2_0 := streamSurvCount_true_step (d + 5) 2 0 1 0 (by decide)
  have s2_1 := streamSurvCount_false_step (d + 5) 2 1 3 2 4 3 3 1 9 8 (by decide) rfl rfl rfl rfl rfl rfl
  have z4_1 := streamSurvCount_true_step (d + 4) 4 1 3 1 (by decide)
  have s4_3 := streamSurvCount_false_step (d + 4) 4 3 9 8 8 7 9 4 27 26 (by decide) rfl rfl rfl rfl rfl rfl
  have s8_3 := streamSurvCount_false_step (d + 3) 8 3 9 4 16 11 9 2 27 20 (by decide) rfl rfl rfl rfl rfl rfl
  have z16_3 := streamSurvCount_true_step (d + 2) 16 3 9 2 (by decide)
  have s8_7 := streamSurvCount_false_step (d + 3) 8 7 27 26 16 15 27 13 81 80 (by decide) rfl rfl rfl rfl rfl rfl
  have s16_11 := streamSurvCount_false_step (d + 2) 16 11 27 20 32 27 27 10 81 71 (by decide) rfl rfl rfl rfl rfl rfl
  have z32_11 := streamSurvCount_true_step (d + 1) 32 11 27 10 (by decide)
  have s32_27 := streamSurvCount_false_step (d + 1) 32 27 81 71 64 59 243 107 81 76 (by decide) rfl rfl rfl rfl rfl rfl
  have s16_7 := streamSurvCount_false_step (d + 2) 16 7 27 13 32 23 81 20 27 20 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_7 := streamSurvCount_false_step (d + 1) 32 7 81 20 64 39 81 10 243 152 (by decide) rfl rfl rfl rfl rfl rfl
  have z32_23 := streamSurvCount_true_step (d + 1) 32 23 27 20 (by decide)
  have s16_15 := streamSurvCount_false_step (d + 2) 16 15 81 80 32 31 81 40 243 242 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_15 := streamSurvCount_false_step (d + 1) 32 15 81 40 64 47 81 20 243 182 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_31 := streamSurvCount_false_step (d + 1) 32 31 243 242 64 63 243 121 729 728 (by decide) rfl rfl rfl rfl rfl rfl
  have s64_63 := streamSurvCount_false_step d 64 63 729 728 128 127 729 364 2187 2186 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s0, z2_0, Nat.zero_add, s2_1, z4_1, Nat.zero_add, s4_3, s8_3, z16_3, Nat.zero_add,
      s8_7, s16_11, z32_11, Nat.zero_add, s32_27, s16_7, s32_7, z32_23, Nat.add_zero,
      s16_15, s32_15, s32_31, s64_63]
  simp only [Nat.add_assoc, Nat.zero_add]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s20_64_27 : streamSurvCount 14 64 27 243 107 = 4040 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s20_64_59 : streamSurvCount 14 64 59 81 76 = 979 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s20_64_7 : streamSurvCount 14 64 7 81 10 = 979 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s20_64_39 : streamSurvCount 14 64 39 243 152 = 4040 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s20_64_15 : streamSurvCount 14 64 15 81 20 = 979 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s20_64_47 : streamSurvCount 14 64 47 243 182 = 4040 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s20_64_31 : streamSurvCount 14 64 31 243 121 = 4040 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s20_128_63 : streamSurvCount 13 128 63 729 364 = 3061 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s20_128_127 : streamSurvCount 13 128 127 2187 2186 = 5170 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s21_64_27 : streamSurvCount 15 64 27 243 107 = 6841 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s21_64_59 : streamSurvCount 15 64 59 81 76 = 1627 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s21_64_7 : streamSurvCount 15 64 7 81 10 = 1627 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s21_64_39 : streamSurvCount 15 64 39 243 152 = 6841 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s21_64_15 : streamSurvCount 15 64 15 81 20 = 1627 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s21_64_47 : streamSurvCount 15 64 47 243 182 = 6841 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s21_64_31 : streamSurvCount 15 64 31 243 121 = 6841 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s21_128_63 : streamSurvCount 14 128 63 729 364 = 5214 := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem s21_128_127 : streamSurvCount 14 128 127 2187 2186 = 9152 := by decide

private theorem streamSurvCount_root_1048576 : streamSurvCount 20 1 0 1 0 = 27328 := by
  have h := streamSurvCount_top_split 13
  rw [s20_64_27, s20_64_59, s20_64_7, s20_64_39, s20_64_15, s20_64_47,
      s20_64_31, s20_128_63, s20_128_127] at h
  exact h

private theorem streamSurvCount_root_2097152 : streamSurvCount 21 1 0 1 0 = 46611 := by
  have h := streamSurvCount_top_split 14
  rw [s21_64_27, s21_64_59, s21_64_7, s21_64_39, s21_64_15, s21_64_47,
      s21_64_31, s21_128_63, s21_128_127] at h
  exact h

/-- Certified `97.39%` (`1,021,248 / 1,048,576`) Stopping-Time Density Theorem Modulo `2^20`:
    the single-pass streaming `DropTree` (`dropsMod1048576`) certifies **`1,021,248`** dropping
    classes (`27,328` survivors), and every integer `1048576 * q + r ≥ 2` with
    `dropsMod1048576 r = true` strictly drops below itself in finite steps. -/
theorem stopping_time_density_mod_1048576 :
    countBelow dropsMod1048576 1048576 = 1021248 ∧
    ∀ q r, 2 ≤ 1048576 * q + r → dropsMod1048576 r = true →
      ∃ k, 1 ≤ iterCollatz k (1048576 * q + r) ∧ iterCollatz k (1048576 * q + r) < 1048576 * q + r := by
  have hsurv : countBelow (fun r => !dropsMod1048576 r) 1048576 = 27328 := by
    have hc := countBelow_not_streamDrops_eq 20 1 0 1 0 (by omega)
    have hfun : (fun q => !streamDrops 20 1 0 1 0 (1 * q + 0)) = (fun r => !dropsMod1048576 r) := by
      funext q
      simp [dropsMod1048576]
    have h220 : (2 : Nat) ^ 20 = 1048576 := rfl
    rw [hfun, h220] at hc
    rw [hc, streamSurvCount_root_1048576]
  have hcomp := countBelow_complement_20a dropsMod1048576 1048576
  have hdrop : countBelow dropsMod1048576 1048576 = 1021248 := by omega
  refine ⟨hdrop, ?_⟩
  intro q r hge hr
  rw [← dropsMod1048576_periodic q r] at hr
  exact streamDrops_sound 20 1 0 1 0 (1048576 * q + r) 0 (1048576 * q + r)
    (by decide) (by decide) hge (by omega) (by simp [iterShortcut]) hr

/-- Certified `97.78%` (`2,050,541 / 2,097,152`) Stopping-Time Density Theorem Modulo `2^21`:
    the single-pass streaming `DropTree` (`dropsMod2097152`) certifies **`2,050,541`** dropping
    classes (`46,611` survivors), and every integer `2097152 * q + r ≥ 2` with
    `dropsMod2097152 r = true` strictly drops below itself in finite steps. -/
theorem stopping_time_density_mod_2097152 :
    countBelow dropsMod2097152 2097152 = 2050541 ∧
    ∀ q r, 2 ≤ 2097152 * q + r → dropsMod2097152 r = true →
      ∃ k, 1 ≤ iterCollatz k (2097152 * q + r) ∧ iterCollatz k (2097152 * q + r) < 2097152 * q + r := by
  have hsurv : countBelow (fun r => !dropsMod2097152 r) 2097152 = 46611 := by
    have hc := countBelow_not_streamDrops_eq 21 1 0 1 0 (by omega)
    have hfun : (fun q => !streamDrops 21 1 0 1 0 (1 * q + 0)) = (fun r => !dropsMod2097152 r) := by
      funext q
      simp [dropsMod2097152]
    have h221 : (2 : Nat) ^ 21 = 2097152 := rfl
    rw [hfun, h221] at hc
    rw [hc, streamSurvCount_root_2097152]
  have hcomp := countBelow_complement_20a dropsMod2097152 2097152
  have hdrop : countBelow dropsMod2097152 2097152 = 2050541 := by omega
  refine ⟨hdrop, ?_⟩
  intro q r hge hr
  rw [← dropsMod2097152_periodic q r] at hr
  exact streamDrops_sound 21 1 0 1 0 (2097152 * q + r) 0 (2097152 * q + r)
    (by decide) (by decide) hge (by omega) (by simp [iterShortcut]) hr

end CollatzLean

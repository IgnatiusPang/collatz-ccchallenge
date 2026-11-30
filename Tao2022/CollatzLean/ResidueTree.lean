import CollatzLean.Structural
import CollatzLean.Sieve

namespace CollatzLean

/-!
# Phase 11A: Reflected Affine Mod-1024 Residue Tree (`93.75%` Symbolic Stopping-Time Density)

Formalizes a verified symbolic affine shortcut checker `affineDrops` operating on congruence
classes `a * q + b`:
- `affineDrops_sound` proves that whenever `affineDrops` terminates on `a < a0 ∧ b < b0 ∧ 1 ≤ b`,
  every integer `a0 * q + b0` drops strictly below itself in finitely many Collatz steps.
- `stopping_time_density_mod_1024` certifies that out of all `1024` residue classes modulo `1024`,
  `960` (`93.75%`) drop unconditionally (except `n = 1`), leaving only `64` surviving residues
  (`surv1024`) to check in bounded verification (`Sieve500kA`, `Sieve500kB`).
-/

/-- Verified symbolic affine shortcut descent checker on residue class `a * q + b`.
    Requires `1 ≤ b` at termination so `1 ≤ a * q + b` holds uniformly for every `q ≥ 0`. -/
def affineDrops : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, a0, b0, a, b =>
    if a < a0 && b < b0 && decide (1 ≤ b) then true
    else if a % 2 != 0 then false
    else if b % 2 == 0 then affineDrops fuel a0 b0 (a / 2) (b / 2)
    else affineDrops fuel a0 b0 ((3 * a) / 2) ((3 * b + 1) / 2)

private theorem affineDrops_shortcut_sound (fuel a0 b0 a b q : Nat)
    (h : affineDrops fuel a0 b0 a b = true) :
    ∃ m, 1 ≤ iterShortcut m (a * q + b) ∧ iterShortcut m (a * q + b) < a0 * q + b0 := by
  induction fuel generalizing a b with
  | zero =>
    simp [affineDrops] at h
  | succ fuel ih =>
    simp only [affineDrops] at h
    split at h
    · rename_i hbase
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase
      obtain ⟨⟨ha, hb⟩, hb1⟩ := hbase
      have hmul : a * q ≤ a0 * q := Nat.mul_le_mul_right q (by omega)
      exact ⟨0, by simp [iterShortcut]; omega, by simp [iterShortcut]; omega⟩
    · split at h
      · contradiction
      · split at h
        · rename_i hmod_a hmod_b
          have ha0 : a % 2 = 0 := by
            cases hpar : a % 2 with
            | zero => rfl
            | succ _ => simp [hpar] at hmod_a
          have hb0 : b % 2 = 0 := by
            rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
            · exact hb0
            · simp [hb1] at hmod_b
          obtain ⟨m, hm1, hm2⟩ := ih (a / 2) (b / 2) h
          have ha_eq : a = 2 * (a / 2) := by omega
          have hb_eq : b = 2 * (b / 2) := by omega
          have hdiv2 : a * q + b = 2 * ((a / 2) * q + b / 2) := by
            calc
              a * q + b = (2 * (a / 2)) * q + 2 * (b / 2) := by rw [← ha_eq, ← hb_eq]
              _ = 2 * ((a / 2) * q) + 2 * (b / 2) := by rw [Nat.mul_assoc]
              _ = 2 * ((a / 2) * q + b / 2) := (Nat.mul_add 2 _ _).symm
          have hstep : shortcutStep (a * q + b) = (a / 2) * q + b / 2 := by
            unfold shortcutStep
            rw [hdiv2]
            have hm : (2 * ((a / 2) * q + b / 2)) % 2 = 0 := by omega
            simp only [hm, ↓reduceIte]
            omega
          refine ⟨m + 1, ?_, ?_⟩
          · simp only [iterShortcut, hstep]; exact hm1
          · simp only [iterShortcut, hstep]; exact hm2
        · rename_i hmod_a hmod_b
          have ha0 : a % 2 = 0 := by
            cases hpar : a % 2 with
            | zero => rfl
            | succ _ => simp [hpar] at hmod_a
          have hb1 : b % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
            · simp [hb0] at hmod_b
            · exact hb1
          obtain ⟨m, hm1, hm2⟩ := ih ((3 * a) / 2) ((3 * b + 1) / 2) h
          have ha_eq : a = 2 * (a / 2) := by omega
          have h3a : (3 * a) / 2 = 3 * (a / 2) := by rw [ha_eq]; omega
          have h3b1 : 3 * b + 1 = 2 * ((3 * b + 1) / 2) := by omega
          have hmul3 : 3 * (a * q + b) + 1 = 2 * (((3 * a) / 2) * q + (3 * b + 1) / 2) := by
            rw [h3a]
            calc
              3 * (a * q + b) + 1
                  = 3 * ((2 * (a / 2)) * q + b) + 1 := by rw [← ha_eq]
              _ = 3 * (2 * ((a / 2) * q)) + (3 * b + 1) := by
                    rw [Nat.mul_assoc 2, Nat.mul_add, Nat.add_assoc]
              _ = 2 * (3 * ((a / 2) * q)) + 2 * ((3 * b + 1) / 2) := by
                      rw [← Nat.mul_assoc 3 2, Nat.mul_comm 3 2, Nat.mul_assoc 2 3, ← h3b1]
              _ = 2 * (3 * (a / 2) * q + (3 * b + 1) / 2) := by
                      rw [← Nat.mul_assoc 3 (a / 2) q, ← Nat.mul_add]
          have hstep : shortcutStep (a * q + b) = ((3 * a) / 2) * q + (3 * b + 1) / 2 := by
            have hodd : (a * q + b) % 2 ≠ 0 := by
              rw [ha_eq, Nat.mul_assoc]; omega
            unfold shortcutStep
            simp only [hodd, ↓reduceIte]
            rw [hmul3]
            omega
          refine ⟨m + 1, ?_, ?_⟩
          · simp only [iterShortcut, hstep]; exact hm1
          · simp only [iterShortcut, hstep]; exact hm2

/-- Soundness of symbolic affine shortcut descent under standard Collatz iteration. -/
theorem affineDrops_sound (fuel a0 b0 q : Nat)
    (h : affineDrops fuel a0 b0 a0 b0 = true) :
    ∃ k, 1 ≤ iterCollatz k (a0 * q + b0) ∧ iterCollatz k (a0 * q + b0) < a0 * q + b0 := by
  obtain ⟨m, hm1, hm2⟩ := affineDrops_shortcut_sound fuel a0 b0 a0 b0 q h
  obtain ⟨k, hk⟩ := iterShortcut_embeds m (a0 * q + b0)
  exact ⟨k, by rw [hk]; exact hm1, by rw [hk]; exact hm2⟩

/-- Exact list of the `64` surviving residue classes modulo `1024`
    (every other class `m ≥ 2` drops strictly below itself symbolically). -/
def surv1024 : List Nat :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255,
   283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559,
   603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839,
   859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]

private def checkMod1024Cover : Nat → Bool
  | 0 => true
  | r + 1 =>
    (r == 0 || r == 1 || affineDrops 12 1024 r 1024 r || surv1024.contains r) &&
    checkMod1024Cover r

set_option maxRecDepth 10000 in
private theorem mod1024_cover_verified : checkMod1024Cover 1024 = true := by
  decide

private theorem checkMod1024Cover_sound (n r : Nat)
    (h : checkMod1024Cover n = true) (hr : r < n) :
    r = 0 ∨ r = 1 ∨ affineDrops 12 1024 r 1024 r = true ∨ surv1024.contains r = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkMod1024Cover, Bool.and_eq_true] at h
    obtain ⟨hcur, hrest⟩ := h
    rcases Nat.lt_or_ge r n with hlt | hge
    · exact ih hrest hlt
    · have hr_eq : r = n := by omega
      rw [hr_eq]
      simp only [Bool.or_eq_true, beq_iff_eq] at hcur
      rcases hcur with ((h0 | h1) | haff) | hsurv
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl haff))
      · exact Or.inr (Or.inr (Or.inr hsurv))

/-- Certified `93.75%` (`960 / 1024`) Stopping-Time Density Theorem:
    only `64` residue classes modulo `1024` survive symbolic affine descent;
    every integer `m ≥ 2` outside `surv1024` drops strictly below `m`. -/
theorem stopping_time_density_mod_1024 :
    surv1024.length = 64 ∧
    ∀ m, 2 ≤ m → surv1024.contains (m % 1024) = false →
      ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  refine ⟨by decide, ?_⟩
  intro m hm2 hnot
  have hmod_lt : m % 1024 < 1024 := Nat.mod_lt m (by omega)
  have hcov := checkMod1024Cover_sound 1024 (m % 1024) mod1024_cover_verified hmod_lt
  rcases hcov with h0 | h1 | haff | hsurv
  · have heven : m % 2 = 0 := by omega
    exact ⟨1, iterCollatz_pos 1 m (by omega), even_drops_in_one m hm2 heven⟩
  · have hm4 : m % 4 = 1 := by omega
    have hm5 : 5 ≤ m := by omega
    exact ⟨3, iterCollatz_pos 3 m (by omega), mod4_eq_one_drops_in_three m hm5 hm4⟩
  · have hdm : 1024 * (m / 1024) + m % 1024 = m := by omega
    have hdrop := affineDrops_sound 12 1024 (m % 1024) (m / 1024) haff
    rw [hdm] at hdrop
    exact hdrop
  · rw [hsurv] at hnot
    contradiction

/-- Check `dropsShortcut` across an arbitrary list `rs` of residues for `M * q + r`. -/
def checkListAtQ (fuel M q : Nat) : List Nat → Bool
  | [] => true
  | r :: rs => dropsShortcut fuel (M * q + r) (M * q + r) && checkListAtQ fuel M q rs

/-- Check `checkListAtQ` for every quotient `q ∈ [loQ, loQ + count)`. -/
def checkQRange (fuel M loQ : Nat) (rs : List Nat) : Nat → Bool
  | 0 => true
  | count + 1 => checkListAtQ fuel M (loQ + count) rs && checkQRange fuel M loQ rs count

private theorem contains_eq_or_tail (x y : Nat) (ys : List Nat)
    (h : (y :: ys).contains x = true) : x = y ∨ ys.contains x = true := by
  cases hxy : (x == y) with
  | true => exact Or.inl (beq_iff_eq.mp hxy)
  | false =>
    dsimp [List.contains, List.elem] at h
    rw [hxy] at h
    exact Or.inr h

theorem checkListAtQ_sound (fuel M q r : Nat) (rs : List Nat)
    (h : checkListAtQ fuel M q rs = true) (hr : rs.contains r = true) :
    ∃ k, 1 ≤ iterCollatz k (M * q + r) ∧ iterCollatz k (M * q + r) < M * q + r := by
  induction rs with
  | nil =>
    dsimp [List.contains, List.elem] at hr
    contradiction
  | cons y ys ih =>
    simp only [checkListAtQ, Bool.and_eq_true] at h
    rcases contains_eq_or_tail r y ys hr with rfl | htail
    · exact dropsShortcut_sound fuel _ h.1
    · exact ih h.2 htail

theorem checkQRange_sound (fuel M loQ count q r : Nat) (rs : List Nat)
    (h : checkQRange fuel M loQ rs count = true)
    (hlo : loQ ≤ q) (hlt : q < loQ + count) (hr : rs.contains r = true) :
    ∃ k, 1 ≤ iterCollatz k (M * q + r) ∧ iterCollatz k (M * q + r) < M * q + r := by
  induction count with
  | zero => omega
  | succ count ih =>
    simp only [checkQRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge q (loQ + count) with hlt' | hge'
    · exact ih h.2 hlt'
    · have hq : q = loQ + count := by omega
      rw [hq]
      exact checkListAtQ_sound fuel M (loQ + count) r rs h.1 hr

end CollatzLean

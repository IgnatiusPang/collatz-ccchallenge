import CollatzLean.TerrasDensity
import CollatzLean.SternBrocotEliahou

namespace CollatzLean

/-!
# Phase 14A (Part 1): Binary `DropTree` Mod-65,536 Sieve Engine & Subtrees `(16,7)`, `(16,11)`, `(32,15)`

Extends `TerrasDensity.lean` (`nodeDrops`, `treeDrops`) with a kernel-fast binary-tree sieve
(`checkSubtreeQRange`, `checkSubtreeQRange_sound`) that never materializes `List.range 65536`:
pruned internal nodes drop symbolically via `nodeDrops`, while surviving leaves (`2,114 / 65,536`)
check `dropsShortcut 350` over quotients `q ∈ [7, 32)` (covering `m < 2,097,152 = 2^21`).

This module verifies the three depth-11/12 subtrees `(16, 7)`, `(16, 11)`, and `(32, 15)`.
-/

/-- Concrete shortcut drop check for `baseMod * q + r` across `q ∈ [loQ, loQ + count)`. -/
def checkLeafRange (sFuel baseMod r loQ : Nat) : Nat → Bool
  | 0 => true
  | count + 1 =>
    let x := baseMod * (loQ + count) + r
    dropsShortcut sFuel x x && checkLeafRange sFuel baseMod r loQ count

/-- Pruned binary-tree sieve checking all surviving leaves below `(modPow, r)` across `q ∈ [loQ, loQ + count)`. -/
def checkSubtreeQRange : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, fuel, sFuel, modPow, loQ, count, r =>
    if nodeDrops fuel modPow r then true
    else checkLeafRange sFuel modPow r loQ count
  | d + 1, fuel, sFuel, modPow, loQ, count, r =>
    if nodeDrops fuel modPow r then true
    else checkSubtreeQRange d fuel sFuel (2 * modPow) loQ count r &&
         checkSubtreeQRange d fuel sFuel (2 * modPow) loQ count (r + modPow)

theorem nodeDrops_sound_2m (fuel modPow m : Nat) (_hmod : 0 < modPow) (hm2 : 2 ≤ m)
    (h : nodeDrops fuel modPow (m % modPow) = true) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  simp only [nodeDrops, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨hm2_eq, hr0⟩ | ⟨hm4_eq, hr1⟩) | haff
  · rw [hm2_eq] at hr0
    exact ⟨1, iterCollatz_pos 1 m (by omega), even_drops_in_one m hm2 hr0⟩
  · rw [hm4_eq] at hr1
    have hm5 : 5 ≤ m := by omega
    exact ⟨3, iterCollatz_pos 3 m (by omega), mod4_eq_one_drops_in_three m hm5 hr1⟩
  · have hdm : modPow * (m / modPow) + m % modPow = m := Nat.div_add_mod m modPow
    have hdrop := affineDrops_sound fuel modPow (m % modPow) (m / modPow) haff
    rw [hdm] at hdrop
    exact hdrop

theorem checkLeafRange_sound (sFuel baseMod r loQ count q : Nat)
    (h : checkLeafRange sFuel baseMod r loQ count = true)
    (hlo : loQ ≤ q) (hhi : q < loQ + count) :
    ∃ k, 1 ≤ iterCollatz k (baseMod * q + r) ∧ iterCollatz k (baseMod * q + r) < baseMod * q + r := by
  induction count with
  | zero => omega
  | succ count ih =>
    simp only [checkLeafRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge q (loQ + count) with hlt | hge
    · exact ih h.2 hlt
    · have hq : q = loQ + count := by omega
      rw [hq]
      exact dropsShortcut_sound sFuel (baseMod * (loQ + count) + r) h.1

/-- Soundness of the reflected binary-tree quotient range sieve `checkSubtreeQRange`. -/
theorem checkSubtreeQRange_sound :
    ∀ (d fuel sFuel modPow loQ count r m : Nat),
      checkSubtreeQRange d fuel sFuel modPow loQ count r = true →
      0 < modPow → 2 ≤ m → r < modPow → m % modPow = r →
      loQ ≤ m / (2 ^ d * modPow) → m / (2 ^ d * modPow) < loQ + count →
      ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  intro d
  induction d with
  | zero =>
    intro fuel sFuel modPow loQ count r m h hmod hm2 _ hmr hlo hhi
    simp only [checkSubtreeQRange] at h
    cases hnd : nodeDrops fuel modPow r
    · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
      have hpow : 2 ^ 0 * modPow = modPow := by simp
      rw [hpow] at hlo hhi
      have hdm : modPow * (m / modPow) + r = m := by
        rw [← hmr]
        exact Nat.div_add_mod m modPow
      have hleaf := checkLeafRange_sound sFuel modPow r loQ count (m / modPow) h hlo hhi
      rw [hdm] at hleaf
      exact hleaf
    · rw [← hmr] at hnd
      exact nodeDrops_sound_2m fuel modPow m hmod hm2 hnd
  | succ d ih =>
    intro fuel sFuel modPow loQ count r m h hmod hm2 hr hmr hlo hhi
    simp only [checkSubtreeQRange] at h
    cases hnd : nodeDrops fuel modPow r
    · simp only [hnd, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      have hpow_eq : 2 ^ d * (2 * modPow) = 2 ^ (d + 1) * modPow := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [← hpow_eq] at hlo hhi
      have hdm : modPow * (m / modPow) + r = m := by
        rw [← hmr]
        exact Nat.div_add_mod m modPow
      let q2 := (m / modPow) / 2
      rcases Nat.mod_two_eq_zero_or_one (m / modPow) with hpar | hpar
      · have hq2 : m / modPow = 2 * q2 := by omega
        have hm_eq : m = r + q2 * (2 * modPow) := by
          calc
            m = modPow * (m / modPow) + r := hdm.symm
            _ = modPow * (2 * q2) + r := by rw [hq2]
            _ = (2 * modPow) * q2 + r := by
                  rw [Nat.mul_left_comm modPow 2 q2, ← Nat.mul_assoc 2 modPow q2]
            _ = r + q2 * (2 * modPow) := by
                  rw [Nat.add_comm, Nat.mul_comm]
        have hmod2 : m % (2 * modPow) = r := by
          rw [hm_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        exact ih fuel sFuel (2 * modPow) loQ count r m h.1 (by omega) hm2 (by omega) hmod2 hlo hhi
      · have hq2 : m / modPow = 2 * q2 + 1 := by omega
        have hm_eq : m = (r + modPow) + q2 * (2 * modPow) := by
          calc
            m = modPow * (m / modPow) + r := hdm.symm
            _ = modPow * (2 * q2 + 1) + r := by rw [hq2]
            _ = (modPow * (2 * q2) + modPow) + r := by
                  rw [Nat.mul_add, Nat.mul_one]
            _ = (2 * modPow) * q2 + (r + modPow) := by
                  rw [Nat.mul_left_comm modPow 2 q2, ← Nat.mul_assoc 2 modPow q2]
                  omega
            _ = (r + modPow) + q2 * (2 * modPow) := by
                  rw [Nat.add_comm, Nat.mul_comm]
        have hmod2 : m % (2 * modPow) = r + modPow := by
          rw [hm_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        exact ih fuel sFuel (2 * modPow) loQ count (r + modPow) m h.2 (by omega) hm2 (by omega) hmod2 hlo hhi
    · rw [← hmr] at hnd
      exact nodeDrops_sound_2m fuel modPow m hmod hm2 hnd

set_option maxRecDepth 40000 in
private theorem sub_16_7_a : checkSubtreeQRange 12 18 350 16 7 4 7 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_16_7_b : checkSubtreeQRange 12 18 350 16 11 4 7 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_16_7_c : checkSubtreeQRange 12 18 350 16 15 4 7 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_16_7_d : checkSubtreeQRange 12 18 350 16 19 4 7 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_16_7_e : checkSubtreeQRange 12 18 350 16 23 4 7 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_16_7_f : checkSubtreeQRange 12 18 350 16 27 5 7 = true := by decide

theorem sieve2M_sub_16_7 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 16 = 7)
    (hq1 : 7 ≤ m / 65536) (hq2 : m / 65536 < 32) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h65 : (2 ^ 12 * 16 : Nat) = 65536 := rfl
  rcases Nat.lt_or_ge (m / 65536) 11 with h0 | h0
  · exact checkSubtreeQRange_sound 12 18 350 16 7 4 7 m sub_16_7_a (by omega) hm2 (by omega) hmod
      (by rw [h65]; omega) (by rw [h65]; omega)
  · rcases Nat.lt_or_ge (m / 65536) 15 with h1 | h1
    · exact checkSubtreeQRange_sound 12 18 350 16 11 4 7 m sub_16_7_b (by omega) hm2 (by omega) hmod
        (by rw [h65]; omega) (by rw [h65]; omega)
    · rcases Nat.lt_or_ge (m / 65536) 19 with h2 | h2
      · exact checkSubtreeQRange_sound 12 18 350 16 15 4 7 m sub_16_7_c (by omega) hm2 (by omega) hmod
          (by rw [h65]; omega) (by rw [h65]; omega)
      · rcases Nat.lt_or_ge (m / 65536) 23 with h3 | h3
        · exact checkSubtreeQRange_sound 12 18 350 16 19 4 7 m sub_16_7_d (by omega) hm2 (by omega) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)
        · rcases Nat.lt_or_ge (m / 65536) 27 with h4 | h4
          · exact checkSubtreeQRange_sound 12 18 350 16 23 4 7 m sub_16_7_e (by omega) hm2 (by omega) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)
          · exact checkSubtreeQRange_sound 12 18 350 16 27 5 7 m sub_16_7_f (by omega) hm2 (by omega) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)

set_option maxRecDepth 40000 in
private theorem sub_16_11_a : checkSubtreeQRange 12 18 350 16 7 4 11 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_16_11_b : checkSubtreeQRange 12 18 350 16 11 4 11 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_16_11_c : checkSubtreeQRange 12 18 350 16 15 4 11 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_16_11_d : checkSubtreeQRange 12 18 350 16 19 4 11 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_16_11_e : checkSubtreeQRange 12 18 350 16 23 4 11 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_16_11_f : checkSubtreeQRange 12 18 350 16 27 5 11 = true := by decide

theorem sieve2M_sub_16_11 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 16 = 11)
    (hq1 : 7 ≤ m / 65536) (hq2 : m / 65536 < 32) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h65 : (2 ^ 12 * 16 : Nat) = 65536 := rfl
  rcases Nat.lt_or_ge (m / 65536) 11 with h0 | h0
  · exact checkSubtreeQRange_sound 12 18 350 16 7 4 11 m sub_16_11_a (by omega) hm2 (by omega) hmod
      (by rw [h65]; omega) (by rw [h65]; omega)
  · rcases Nat.lt_or_ge (m / 65536) 15 with h1 | h1
    · exact checkSubtreeQRange_sound 12 18 350 16 11 4 11 m sub_16_11_b (by omega) hm2 (by omega) hmod
        (by rw [h65]; omega) (by rw [h65]; omega)
    · rcases Nat.lt_or_ge (m / 65536) 19 with h2 | h2
      · exact checkSubtreeQRange_sound 12 18 350 16 15 4 11 m sub_16_11_c (by omega) hm2 (by omega) hmod
          (by rw [h65]; omega) (by rw [h65]; omega)
      · rcases Nat.lt_or_ge (m / 65536) 23 with h3 | h3
        · exact checkSubtreeQRange_sound 12 18 350 16 19 4 11 m sub_16_11_d (by omega) hm2 (by omega) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)
        · rcases Nat.lt_or_ge (m / 65536) 27 with h4 | h4
          · exact checkSubtreeQRange_sound 12 18 350 16 23 4 11 m sub_16_11_e (by omega) hm2 (by omega) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)
          · exact checkSubtreeQRange_sound 12 18 350 16 27 5 11 m sub_16_11_f (by omega) hm2 (by omega) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)

set_option maxRecDepth 40000 in
private theorem sub_32_15_a : checkSubtreeQRange 11 18 350 32 7 4 15 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_32_15_b : checkSubtreeQRange 11 18 350 32 11 4 15 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_32_15_c : checkSubtreeQRange 11 18 350 32 15 4 15 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_32_15_d : checkSubtreeQRange 11 18 350 32 19 4 15 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_32_15_e : checkSubtreeQRange 11 18 350 32 23 4 15 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_32_15_f : checkSubtreeQRange 11 18 350 32 27 5 15 = true := by decide

theorem sieve2M_sub_32_15 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 32 = 15)
    (hq1 : 7 ≤ m / 65536) (hq2 : m / 65536 < 32) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h65 : (2 ^ 11 * 32 : Nat) = 65536 := rfl
  rcases Nat.lt_or_ge (m / 65536) 11 with h0 | h0
  · exact checkSubtreeQRange_sound 11 18 350 32 7 4 15 m sub_32_15_a (by omega) hm2 (by omega) hmod
      (by rw [h65]; omega) (by rw [h65]; omega)
  · rcases Nat.lt_or_ge (m / 65536) 15 with h1 | h1
    · exact checkSubtreeQRange_sound 11 18 350 32 11 4 15 m sub_32_15_b (by omega) hm2 (by omega) hmod
        (by rw [h65]; omega) (by rw [h65]; omega)
    · rcases Nat.lt_or_ge (m / 65536) 19 with h2 | h2
      · exact checkSubtreeQRange_sound 11 18 350 32 15 4 15 m sub_32_15_c (by omega) hm2 (by omega) hmod
          (by rw [h65]; omega) (by rw [h65]; omega)
      · rcases Nat.lt_or_ge (m / 65536) 23 with h3 | h3
        · exact checkSubtreeQRange_sound 11 18 350 32 19 4 15 m sub_32_15_d (by omega) hm2 (by omega) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)
        · rcases Nat.lt_or_ge (m / 65536) 27 with h4 | h4
          · exact checkSubtreeQRange_sound 11 18 350 32 23 4 15 m sub_32_15_e (by omega) hm2 (by omega) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)
          · exact checkSubtreeQRange_sound 11 18 350 32 27 5 15 m sub_32_15_f (by omega) hm2 (by omega) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)

end CollatzLean

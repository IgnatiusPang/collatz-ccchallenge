import CollatzLean.Sieve2MA

namespace CollatzLean

/-!
# Phase 17A (Part 1): Binary `DropTree` Mod-65,536 Sieve Over `q ∈ [32, 64)` (`[2^21, 2^22)`)

Extends `Sieve2MA.lean` (`checkSubtreeQRange`) across the next dyadic shell `q ∈ [32, 64)`
(`2,097,152 ≤ m < 4,194,304 = 2^22`), certifying the three large subtrees `(16, 7)`, `(16, 11)`,
and `(32, 15)` purely inside Lean's kernel via `decide` (`sFuel = 350`).
-/

set_option maxRecDepth 40000 in
private theorem sub4m_16_7_a : checkSubtreeQRange 12 18 350 16 32 4 7 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_16_7_b : checkSubtreeQRange 12 18 350 16 36 4 7 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_16_7_c : checkSubtreeQRange 12 18 350 16 40 4 7 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_16_7_d : checkSubtreeQRange 12 18 350 16 44 4 7 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_16_7_e : checkSubtreeQRange 12 18 350 16 48 4 7 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_16_7_f : checkSubtreeQRange 12 18 350 16 52 4 7 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_16_7_g : checkSubtreeQRange 12 18 350 16 56 4 7 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_16_7_h : checkSubtreeQRange 12 18 350 16 60 4 7 = true := by decide

theorem sieve4M_sub_16_7 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 16 = 7)
    (hq1 : 32 ≤ m / 65536) (hq2 : m / 65536 < 64) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h65 : (2 ^ 12 * 16 : Nat) = 65536 := rfl
  rcases Nat.lt_or_ge (m / 65536) 36 with h0 | h0
  · exact checkSubtreeQRange_sound 12 18 350 16 32 4 7 m sub4m_16_7_a (by decide) hm2 (by decide) hmod
      (by rw [h65]; omega) (by rw [h65]; omega)
  · rcases Nat.lt_or_ge (m / 65536) 40 with h1 | h1
    · exact checkSubtreeQRange_sound 12 18 350 16 36 4 7 m sub4m_16_7_b (by decide) hm2 (by decide) hmod
        (by rw [h65]; omega) (by rw [h65]; omega)
    · rcases Nat.lt_or_ge (m / 65536) 44 with h2 | h2
      · exact checkSubtreeQRange_sound 12 18 350 16 40 4 7 m sub4m_16_7_c (by decide) hm2 (by decide) hmod
          (by rw [h65]; omega) (by rw [h65]; omega)
      · rcases Nat.lt_or_ge (m / 65536) 48 with h3 | h3
        · exact checkSubtreeQRange_sound 12 18 350 16 44 4 7 m sub4m_16_7_d (by decide) hm2 (by decide) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)
        · rcases Nat.lt_or_ge (m / 65536) 52 with h4 | h4
          · exact checkSubtreeQRange_sound 12 18 350 16 48 4 7 m sub4m_16_7_e (by decide) hm2 (by decide) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)
          · rcases Nat.lt_or_ge (m / 65536) 56 with h5 | h5
            · exact checkSubtreeQRange_sound 12 18 350 16 52 4 7 m sub4m_16_7_f (by decide) hm2 (by decide) hmod
                (by rw [h65]; omega) (by rw [h65]; omega)
            · rcases Nat.lt_or_ge (m / 65536) 60 with h6 | h6
              · exact checkSubtreeQRange_sound 12 18 350 16 56 4 7 m sub4m_16_7_g (by decide) hm2 (by decide) hmod
                  (by rw [h65]; omega) (by rw [h65]; omega)
              · exact checkSubtreeQRange_sound 12 18 350 16 60 4 7 m sub4m_16_7_h (by decide) hm2 (by decide) hmod
                  (by rw [h65]; omega) (by rw [h65]; omega)

set_option maxRecDepth 40000 in
private theorem sub4m_16_11_a : checkSubtreeQRange 12 18 350 16 32 4 11 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_16_11_b : checkSubtreeQRange 12 18 350 16 36 4 11 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_16_11_c : checkSubtreeQRange 12 18 350 16 40 4 11 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_16_11_d : checkSubtreeQRange 12 18 350 16 44 4 11 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_16_11_e : checkSubtreeQRange 12 18 350 16 48 4 11 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_16_11_f : checkSubtreeQRange 12 18 350 16 52 4 11 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_16_11_g : checkSubtreeQRange 12 18 350 16 56 4 11 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_16_11_h : checkSubtreeQRange 12 18 350 16 60 4 11 = true := by decide

theorem sieve4M_sub_16_11 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 16 = 11)
    (hq1 : 32 ≤ m / 65536) (hq2 : m / 65536 < 64) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h65 : (2 ^ 12 * 16 : Nat) = 65536 := rfl
  rcases Nat.lt_or_ge (m / 65536) 36 with h0 | h0
  · exact checkSubtreeQRange_sound 12 18 350 16 32 4 11 m sub4m_16_11_a (by decide) hm2 (by decide) hmod
      (by rw [h65]; omega) (by rw [h65]; omega)
  · rcases Nat.lt_or_ge (m / 65536) 40 with h1 | h1
    · exact checkSubtreeQRange_sound 12 18 350 16 36 4 11 m sub4m_16_11_b (by decide) hm2 (by decide) hmod
        (by rw [h65]; omega) (by rw [h65]; omega)
    · rcases Nat.lt_or_ge (m / 65536) 44 with h2 | h2
      · exact checkSubtreeQRange_sound 12 18 350 16 40 4 11 m sub4m_16_11_c (by decide) hm2 (by decide) hmod
          (by rw [h65]; omega) (by rw [h65]; omega)
      · rcases Nat.lt_or_ge (m / 65536) 48 with h3 | h3
        · exact checkSubtreeQRange_sound 12 18 350 16 44 4 11 m sub4m_16_11_d (by decide) hm2 (by decide) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)
        · rcases Nat.lt_or_ge (m / 65536) 52 with h4 | h4
          · exact checkSubtreeQRange_sound 12 18 350 16 48 4 11 m sub4m_16_11_e (by decide) hm2 (by decide) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)
          · rcases Nat.lt_or_ge (m / 65536) 56 with h5 | h5
            · exact checkSubtreeQRange_sound 12 18 350 16 52 4 11 m sub4m_16_11_f (by decide) hm2 (by decide) hmod
                (by rw [h65]; omega) (by rw [h65]; omega)
            · rcases Nat.lt_or_ge (m / 65536) 60 with h6 | h6
              · exact checkSubtreeQRange_sound 12 18 350 16 56 4 11 m sub4m_16_11_g (by decide) hm2 (by decide) hmod
                  (by rw [h65]; omega) (by rw [h65]; omega)
              · exact checkSubtreeQRange_sound 12 18 350 16 60 4 11 m sub4m_16_11_h (by decide) hm2 (by decide) hmod
                  (by rw [h65]; omega) (by rw [h65]; omega)

set_option maxRecDepth 40000 in
private theorem sub4m_32_15_a : checkSubtreeQRange 11 18 350 32 32 4 15 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_32_15_b : checkSubtreeQRange 11 18 350 32 36 4 15 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_32_15_c : checkSubtreeQRange 11 18 350 32 40 4 15 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_32_15_d : checkSubtreeQRange 11 18 350 32 44 4 15 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_32_15_e : checkSubtreeQRange 11 18 350 32 48 4 15 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_32_15_f : checkSubtreeQRange 11 18 350 32 52 4 15 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_32_15_g : checkSubtreeQRange 11 18 350 32 56 4 15 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_32_15_h : checkSubtreeQRange 11 18 350 32 60 4 15 = true := by decide

theorem sieve4M_sub_32_15 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 32 = 15)
    (hq1 : 32 ≤ m / 65536) (hq2 : m / 65536 < 64) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h65 : (2 ^ 11 * 32 : Nat) = 65536 := rfl
  rcases Nat.lt_or_ge (m / 65536) 36 with h0 | h0
  · exact checkSubtreeQRange_sound 11 18 350 32 32 4 15 m sub4m_32_15_a (by decide) hm2 (by decide) hmod
      (by rw [h65]; omega) (by rw [h65]; omega)
  · rcases Nat.lt_or_ge (m / 65536) 40 with h1 | h1
    · exact checkSubtreeQRange_sound 11 18 350 32 36 4 15 m sub4m_32_15_b (by decide) hm2 (by decide) hmod
        (by rw [h65]; omega) (by rw [h65]; omega)
    · rcases Nat.lt_or_ge (m / 65536) 44 with h2 | h2
      · exact checkSubtreeQRange_sound 11 18 350 32 40 4 15 m sub4m_32_15_c (by decide) hm2 (by decide) hmod
          (by rw [h65]; omega) (by rw [h65]; omega)
      · rcases Nat.lt_or_ge (m / 65536) 48 with h3 | h3
        · exact checkSubtreeQRange_sound 11 18 350 32 44 4 15 m sub4m_32_15_d (by decide) hm2 (by decide) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)
        · rcases Nat.lt_or_ge (m / 65536) 52 with h4 | h4
          · exact checkSubtreeQRange_sound 11 18 350 32 48 4 15 m sub4m_32_15_e (by decide) hm2 (by decide) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)
          · rcases Nat.lt_or_ge (m / 65536) 56 with h5 | h5
            · exact checkSubtreeQRange_sound 11 18 350 32 52 4 15 m sub4m_32_15_f (by decide) hm2 (by decide) hmod
                (by rw [h65]; omega) (by rw [h65]; omega)
            · rcases Nat.lt_or_ge (m / 65536) 60 with h6 | h6
              · exact checkSubtreeQRange_sound 11 18 350 32 56 4 15 m sub4m_32_15_g (by decide) hm2 (by decide) hmod
                  (by rw [h65]; omega) (by rw [h65]; omega)
              · exact checkSubtreeQRange_sound 11 18 350 32 60 4 15 m sub4m_32_15_h (by decide) hm2 (by decide) hmod
                  (by rw [h65]; omega) (by rw [h65]; omega)

end CollatzLean

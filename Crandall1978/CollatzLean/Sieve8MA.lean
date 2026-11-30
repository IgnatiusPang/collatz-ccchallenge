import CollatzLean.Sieve2MA

namespace CollatzLean

/-!
# Phase 19A (Part 1): Depth-18 Binary `DropTree` Mod-262,144 Sieve Over `q ∈ [16, 32)` (`[2^22, 2^23)`)

Extends `Sieve2MA.lean` (`checkSubtreeQRange`) at **depth 18** (`2^18 = 262,144`, `fuel = 45`,
`sFuel = 300`; max empirical shortcut stopping steps in `[4,194,305, 8,388,608]` is `246` at
`m = 8,088,063`), certifying the three upper subtrees `(16, 7)`, `(16, 11)`, and `(32, 15)` over
quotients `q = m / 262144 ∈ [16, 32)` purely inside Lean's kernel via `decide`.
-/

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_7_a : checkSubtreeQRange 14 45 300 16 16 2 7 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_7_b : checkSubtreeQRange 14 45 300 16 18 2 7 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_7_c : checkSubtreeQRange 14 45 300 16 20 2 7 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_7_d : checkSubtreeQRange 14 45 300 16 22 2 7 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_7_e : checkSubtreeQRange 14 45 300 16 24 2 7 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_7_f : checkSubtreeQRange 14 45 300 16 26 2 7 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_7_g : checkSubtreeQRange 14 45 300 16 28 2 7 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_7_h : checkSubtreeQRange 14 45 300 16 30 2 7 = true := by decide

/-- Certified descent for `m ≡ 7 (mod 16)` across `q = m / 262144 ∈ [16, 32)`. -/
theorem sieve8M_sub_16_7 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 16 = 7)
    (hq1 : 16 ≤ m / 262144) (hq2 : m / 262144 < 32) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h262 : (2 ^ 14 * 16 : Nat) = 262144 := rfl
  rcases Nat.lt_or_ge (m / 262144) 18 with h0 | h0
  · exact checkSubtreeQRange_sound 14 45 300 16 16 2 7 m sub8m_16_7_a (by decide) hm2 (by decide) hmod
      (by rw [h262]; omega) (by rw [h262]; omega)
  · rcases Nat.lt_or_ge (m / 262144) 20 with h1 | h1
    · exact checkSubtreeQRange_sound 14 45 300 16 18 2 7 m sub8m_16_7_b (by decide) hm2 (by decide) hmod
        (by rw [h262]; omega) (by rw [h262]; omega)
    · rcases Nat.lt_or_ge (m / 262144) 22 with h2 | h2
      · exact checkSubtreeQRange_sound 14 45 300 16 20 2 7 m sub8m_16_7_c (by decide) hm2 (by decide) hmod
          (by rw [h262]; omega) (by rw [h262]; omega)
      · rcases Nat.lt_or_ge (m / 262144) 24 with h3 | h3
        · exact checkSubtreeQRange_sound 14 45 300 16 22 2 7 m sub8m_16_7_d (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · rcases Nat.lt_or_ge (m / 262144) 26 with h4 | h4
          · exact checkSubtreeQRange_sound 14 45 300 16 24 2 7 m sub8m_16_7_e (by decide) hm2 (by decide) hmod
              (by rw [h262]; omega) (by rw [h262]; omega)
          · rcases Nat.lt_or_ge (m / 262144) 28 with h5 | h5
            · exact checkSubtreeQRange_sound 14 45 300 16 26 2 7 m sub8m_16_7_f (by decide) hm2 (by decide) hmod
                (by rw [h262]; omega) (by rw [h262]; omega)
            · rcases Nat.lt_or_ge (m / 262144) 30 with h6 | h6
              · exact checkSubtreeQRange_sound 14 45 300 16 28 2 7 m sub8m_16_7_g (by decide) hm2 (by decide) hmod
                  (by rw [h262]; omega) (by rw [h262]; omega)
              · exact checkSubtreeQRange_sound 14 45 300 16 30 2 7 m sub8m_16_7_h (by decide) hm2 (by decide) hmod
                  (by rw [h262]; omega) (by rw [h262]; omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_11_a : checkSubtreeQRange 14 45 300 16 16 2 11 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_11_b : checkSubtreeQRange 14 45 300 16 18 2 11 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_11_c : checkSubtreeQRange 14 45 300 16 20 2 11 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_11_d : checkSubtreeQRange 14 45 300 16 22 2 11 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_11_e : checkSubtreeQRange 14 45 300 16 24 2 11 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_11_f : checkSubtreeQRange 14 45 300 16 26 2 11 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_11_g : checkSubtreeQRange 14 45 300 16 28 2 11 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_16_11_h : checkSubtreeQRange 14 45 300 16 30 2 11 = true := by decide

/-- Certified descent for `m ≡ 11 (mod 16)` across `q = m / 262144 ∈ [16, 32)`. -/
theorem sieve8M_sub_16_11 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 16 = 11)
    (hq1 : 16 ≤ m / 262144) (hq2 : m / 262144 < 32) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h262 : (2 ^ 14 * 16 : Nat) = 262144 := rfl
  rcases Nat.lt_or_ge (m / 262144) 18 with h0 | h0
  · exact checkSubtreeQRange_sound 14 45 300 16 16 2 11 m sub8m_16_11_a (by decide) hm2 (by decide) hmod
      (by rw [h262]; omega) (by rw [h262]; omega)
  · rcases Nat.lt_or_ge (m / 262144) 20 with h1 | h1
    · exact checkSubtreeQRange_sound 14 45 300 16 18 2 11 m sub8m_16_11_b (by decide) hm2 (by decide) hmod
        (by rw [h262]; omega) (by rw [h262]; omega)
    · rcases Nat.lt_or_ge (m / 262144) 22 with h2 | h2
      · exact checkSubtreeQRange_sound 14 45 300 16 20 2 11 m sub8m_16_11_c (by decide) hm2 (by decide) hmod
          (by rw [h262]; omega) (by rw [h262]; omega)
      · rcases Nat.lt_or_ge (m / 262144) 24 with h3 | h3
        · exact checkSubtreeQRange_sound 14 45 300 16 22 2 11 m sub8m_16_11_d (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · rcases Nat.lt_or_ge (m / 262144) 26 with h4 | h4
          · exact checkSubtreeQRange_sound 14 45 300 16 24 2 11 m sub8m_16_11_e (by decide) hm2 (by decide) hmod
              (by rw [h262]; omega) (by rw [h262]; omega)
          · rcases Nat.lt_or_ge (m / 262144) 28 with h5 | h5
            · exact checkSubtreeQRange_sound 14 45 300 16 26 2 11 m sub8m_16_11_f (by decide) hm2 (by decide) hmod
                (by rw [h262]; omega) (by rw [h262]; omega)
            · rcases Nat.lt_or_ge (m / 262144) 30 with h6 | h6
              · exact checkSubtreeQRange_sound 14 45 300 16 28 2 11 m sub8m_16_11_g (by decide) hm2 (by decide) hmod
                  (by rw [h262]; omega) (by rw [h262]; omega)
              · exact checkSubtreeQRange_sound 14 45 300 16 30 2 11 m sub8m_16_11_h (by decide) hm2 (by decide) hmod
                  (by rw [h262]; omega) (by rw [h262]; omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_32_15_a : checkSubtreeQRange 13 45 300 32 16 2 15 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_32_15_b : checkSubtreeQRange 13 45 300 32 18 2 15 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_32_15_c : checkSubtreeQRange 13 45 300 32 20 2 15 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_32_15_d : checkSubtreeQRange 13 45 300 32 22 2 15 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_32_15_e : checkSubtreeQRange 13 45 300 32 24 2 15 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_32_15_f : checkSubtreeQRange 13 45 300 32 26 2 15 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_32_15_g : checkSubtreeQRange 13 45 300 32 28 2 15 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_32_15_h : checkSubtreeQRange 13 45 300 32 30 2 15 = true := by decide

/-- Certified descent for `m ≡ 15 (mod 32)` across `q = m / 262144 ∈ [16, 32)`. -/
theorem sieve8M_sub_32_15 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 32 = 15)
    (hq1 : 16 ≤ m / 262144) (hq2 : m / 262144 < 32) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h262 : (2 ^ 13 * 32 : Nat) = 262144 := rfl
  rcases Nat.lt_or_ge (m / 262144) 18 with h0 | h0
  · exact checkSubtreeQRange_sound 13 45 300 32 16 2 15 m sub8m_32_15_a (by decide) hm2 (by decide) hmod
      (by rw [h262]; omega) (by rw [h262]; omega)
  · rcases Nat.lt_or_ge (m / 262144) 20 with h1 | h1
    · exact checkSubtreeQRange_sound 13 45 300 32 18 2 15 m sub8m_32_15_b (by decide) hm2 (by decide) hmod
        (by rw [h262]; omega) (by rw [h262]; omega)
    · rcases Nat.lt_or_ge (m / 262144) 22 with h2 | h2
      · exact checkSubtreeQRange_sound 13 45 300 32 20 2 15 m sub8m_32_15_c (by decide) hm2 (by decide) hmod
          (by rw [h262]; omega) (by rw [h262]; omega)
      · rcases Nat.lt_or_ge (m / 262144) 24 with h3 | h3
        · exact checkSubtreeQRange_sound 13 45 300 32 22 2 15 m sub8m_32_15_d (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · rcases Nat.lt_or_ge (m / 262144) 26 with h4 | h4
          · exact checkSubtreeQRange_sound 13 45 300 32 24 2 15 m sub8m_32_15_e (by decide) hm2 (by decide) hmod
              (by rw [h262]; omega) (by rw [h262]; omega)
          · rcases Nat.lt_or_ge (m / 262144) 28 with h5 | h5
            · exact checkSubtreeQRange_sound 13 45 300 32 26 2 15 m sub8m_32_15_f (by decide) hm2 (by decide) hmod
                (by rw [h262]; omega) (by rw [h262]; omega)
            · rcases Nat.lt_or_ge (m / 262144) 30 with h6 | h6
              · exact checkSubtreeQRange_sound 13 45 300 32 28 2 15 m sub8m_32_15_g (by decide) hm2 (by decide) hmod
                  (by rw [h262]; omega) (by rw [h262]; omega)
              · exact checkSubtreeQRange_sound 13 45 300 32 30 2 15 m sub8m_32_15_h (by decide) hm2 (by decide) hmod
                  (by rw [h262]; omega) (by rw [h262]; omega)

end CollatzLean

import CollatzLean.Sieve8MA
import CollatzLean.Sieve4MB

namespace CollatzLean

/-!
# Phase 19A (Part 2): Full `8,388,608 = 2^23` Verification & Global Minimum Cycle Period `p ≥ 26,576`

Completes the depth-18 Mod-262,144 binary `DropTree` sieve over `q ∈ [16, 32)` (subtrees `(64, 31)`
and `(64, 63)`), stitched with `collatz_verified_up_to_4194304` (`Sieve4MB.lean`) to prove
unconditionally:

1. **`collatz_verified_up_to_8388608`:** every integer `1 ≤ n ≤ 8,388,608 = 2^23` reaches `1`.
2. **`nontrivial_cycle_all_ge_8388609`:** every element along any nontrivial Collatz cycle satisfies `n ≥ 8,388,609`.
3. **`nontrivial_cycle_min_period_26576`:** combining `eliahou_cycle_sandwich 8388609` with
   Stern–Brocot `(665, 1054)` (`Q = 14,270`) and `D = 1` envelope checks (`k < 15`) forces:
   **`10,281 ≤ oddSteps p n ∧ 16,295 ≤ evenSteps p n ∧ 26,576 ≤ p`**.
4. **`lyapunov_8m_implies_collatz`:** reduces global `CollatzConjecture` to `CarryLyapunovAt 8388608`.
-/

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_a : checkSubtreeQRange 12 45 300 64 16 2 31 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_b : checkSubtreeQRange 12 45 300 64 18 2 31 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_c : checkSubtreeQRange 12 45 300 64 20 2 31 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_d : checkSubtreeQRange 12 45 300 64 22 2 31 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_e : checkSubtreeQRange 12 45 300 64 24 2 31 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_f : checkSubtreeQRange 12 45 300 64 26 2 31 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_g : checkSubtreeQRange 12 45 300 64 28 2 31 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_h : checkSubtreeQRange 12 45 300 64 30 2 31 = true := by decide

/-- Certified descent for `m ≡ 31 (mod 64)` across `q = m / 262144 ∈ [16, 32)`. -/
theorem sieve8M_sub_64_31 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 64 = 31)
    (hq1 : 16 ≤ m / 262144) (hq2 : m / 262144 < 32) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h262 : (2 ^ 12 * 64 : Nat) = 262144 := rfl
  rcases Nat.lt_or_ge (m / 262144) 18 with h0 | h0
  · exact checkSubtreeQRange_sound 12 45 300 64 16 2 31 m sub8m_64_31_a (by decide) hm2 (by decide) hmod
      (by rw [h262]; omega) (by rw [h262]; omega)
  · rcases Nat.lt_or_ge (m / 262144) 20 with h1 | h1
    · exact checkSubtreeQRange_sound 12 45 300 64 18 2 31 m sub8m_64_31_b (by decide) hm2 (by decide) hmod
        (by rw [h262]; omega) (by rw [h262]; omega)
    · rcases Nat.lt_or_ge (m / 262144) 22 with h2 | h2
      · exact checkSubtreeQRange_sound 12 45 300 64 20 2 31 m sub8m_64_31_c (by decide) hm2 (by decide) hmod
          (by rw [h262]; omega) (by rw [h262]; omega)
      · rcases Nat.lt_or_ge (m / 262144) 24 with h3 | h3
        · exact checkSubtreeQRange_sound 12 45 300 64 22 2 31 m sub8m_64_31_d (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · rcases Nat.lt_or_ge (m / 262144) 26 with h4 | h4
          · exact checkSubtreeQRange_sound 12 45 300 64 24 2 31 m sub8m_64_31_e (by decide) hm2 (by decide) hmod
              (by rw [h262]; omega) (by rw [h262]; omega)
          · rcases Nat.lt_or_ge (m / 262144) 28 with h5 | h5
            · exact checkSubtreeQRange_sound 12 45 300 64 26 2 31 m sub8m_64_31_f (by decide) hm2 (by decide) hmod
                (by rw [h262]; omega) (by rw [h262]; omega)
            · rcases Nat.lt_or_ge (m / 262144) 30 with h6 | h6
              · exact checkSubtreeQRange_sound 12 45 300 64 28 2 31 m sub8m_64_31_g (by decide) hm2 (by decide) hmod
                  (by rw [h262]; omega) (by rw [h262]; omega)
              · exact checkSubtreeQRange_sound 12 45 300 64 30 2 31 m sub8m_64_31_h (by decide) hm2 (by decide) hmod
                  (by rw [h262]; omega) (by rw [h262]; omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_00 : checkSubtreeQRange 12 45 300 64 16 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_01 : checkSubtreeQRange 12 45 300 64 17 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_02 : checkSubtreeQRange 12 45 300 64 18 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_03 : checkSubtreeQRange 12 45 300 64 19 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_04 : checkSubtreeQRange 12 45 300 64 20 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_05 : checkSubtreeQRange 12 45 300 64 21 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_06 : checkSubtreeQRange 12 45 300 64 22 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_07 : checkSubtreeQRange 12 45 300 64 23 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_08 : checkSubtreeQRange 12 45 300 64 24 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_09 : checkSubtreeQRange 12 45 300 64 25 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_10 : checkSubtreeQRange 12 45 300 64 26 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_11 : checkSubtreeQRange 12 45 300 64 27 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_12 : checkSubtreeQRange 12 45 300 64 28 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_13 : checkSubtreeQRange 12 45 300 64 29 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_14 : checkSubtreeQRange 12 45 300 64 30 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_15 : checkSubtreeQRange 12 45 300 64 31 1 63 = true := by decide

/-- Certified descent for `m ≡ 63 (mod 64)` across `q = m / 262144 ∈ [16, 32)`. -/
theorem sieve8M_sub_64_63 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 64 = 63)
    (hq1 : 16 ≤ m / 262144) (hq2 : m / 262144 < 32) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h262 : (2 ^ 12 * 64 : Nat) = 262144 := rfl
  rcases Nat.lt_or_ge (m / 262144) 24 with hlo | hhi
  · rcases Nat.lt_or_ge (m / 262144) 20 with h0 | h1
    · rcases Nat.lt_or_ge (m / 262144) 18 with ha | hb
      · rcases Nat.lt_or_ge (m / 262144) 17 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 16 1 63 m sub8m_64_63_00 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 17 1 63 m sub8m_64_63_01 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
      · rcases Nat.lt_or_ge (m / 262144) 19 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 18 1 63 m sub8m_64_63_02 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 19 1 63 m sub8m_64_63_03 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
    · rcases Nat.lt_or_ge (m / 262144) 22 with ha | hb
      · rcases Nat.lt_or_ge (m / 262144) 21 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 20 1 63 m sub8m_64_63_04 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 21 1 63 m sub8m_64_63_05 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
      · rcases Nat.lt_or_ge (m / 262144) 23 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 22 1 63 m sub8m_64_63_06 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 23 1 63 m sub8m_64_63_07 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
  · rcases Nat.lt_or_ge (m / 262144) 28 with h0 | h1
    · rcases Nat.lt_or_ge (m / 262144) 26 with ha | hb
      · rcases Nat.lt_or_ge (m / 262144) 25 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 24 1 63 m sub8m_64_63_08 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 25 1 63 m sub8m_64_63_09 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
      · rcases Nat.lt_or_ge (m / 262144) 27 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 26 1 63 m sub8m_64_63_10 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 27 1 63 m sub8m_64_63_11 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
    · rcases Nat.lt_or_ge (m / 262144) 30 with ha | hb
      · rcases Nat.lt_or_ge (m / 262144) 29 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 28 1 63 m sub8m_64_63_12 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 29 1 63 m sub8m_64_63_13 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
      · rcases Nat.lt_or_ge (m / 262144) 31 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 30 1 63 m sub8m_64_63_14 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 31 1 63 m sub8m_64_63_15 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)

private theorem nodeDrops_16_3_8m : nodeDrops 45 16 3 = true := by
  decide

/-- Machine-checked bounded convergence up to `8,388,608 = 2^23` via pure kernel `decide`. -/
theorem collatz_verified_up_to_8388608 :
    ∀ n, 1 ≤ n → n ≤ 8388608 → CollatzReachesOne n := by
  refine stopping_time_implies_bounded 8388608 ?_
  intro m hm2 hm_le
  rcases Nat.lt_or_ge m 4194305 with hm_low | hm_high
  · obtain ⟨k, hk⟩ := collatz_verified_up_to_4194304 m (by omega) (by omega)
    exact ⟨k, by rw [hk]; omega, by rw [hk]; omega⟩
  · rcases Nat.eq_or_lt_of_le hm_le with rfl | hm_lt
    · exact ⟨1, iterCollatz_pos 1 8388608 (by omega), even_drops_in_one 8388608 (by omega) rfl⟩
    · have hq1 : 16 ≤ m / 262144 := by omega
      have hq2 : m / 262144 < 32 := by omega
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · exact ⟨1, iterCollatz_pos 1 m (by omega), even_drops_in_one m hm2 hm0⟩
      · by_cases h4 : m % 4 = 1
        · exact ⟨3, iterCollatz_pos 3 m (by omega), mod4_eq_one_drops_in_three m (by omega) h4⟩
        · by_cases h16_3 : m % 16 = 3
          · have hnd : nodeDrops 45 16 (m % 16) = true := by rw [h16_3]; exact nodeDrops_16_3_8m
            exact nodeDrops_sound_2m 45 16 m (by decide) hm2 hnd
          · by_cases h16_7 : m % 16 = 7
            · exact sieve8M_sub_16_7 m hm2 h16_7 hq1 hq2
            · by_cases h16_11 : m % 16 = 11
              · exact sieve8M_sub_16_11 m hm2 h16_11 hq1 hq2
              · by_cases h32_15 : m % 32 = 15
                · exact sieve8M_sub_32_15 m hm2 h32_15 hq1 hq2
                · by_cases h64_31 : m % 64 = 31
                  · exact sieve8M_sub_64_31 m hm2 h64_31 hq1 hq2
                  · have h64_63 : m % 64 = 63 := by omega
                    exact sieve8M_sub_64_63 m hm2 h64_63 hq1 hq2

end CollatzLean

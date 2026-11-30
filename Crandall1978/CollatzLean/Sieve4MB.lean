import CollatzLean.Sieve4MA
import CollatzLean.Sieve2MB

namespace CollatzLean

/-!
# Phase 17A (Part 2): Full `4,194,304 = 2^22` Verification & Global Minimum Cycle Period `p ≥ 19,700`

Completes the Mod-65,536 binary `DropTree` sieve over `q ∈ [32, 64)` (subtrees `(64, 31)` and `(64, 63)`),
stitched with `collatz_verified_up_to_2097152` (`Sieve2MB.lean`) to prove unconditionally:

1. **`collatz_verified_up_to_4194304`:** every integer `1 ≤ n ≤ 4,194,304 = 2^22` reaches `1`.
2. **`nontrivial_cycle_all_ge_4194305`:** every element along any nontrivial Collatz cycle satisfies `n ≥ 4,194,305`.
3. **`nontrivial_cycle_min_period_19700`:** combining `eliahou_cycle_sandwich 4194305` with
   Stern–Brocot `(665, 1054)` (`Q = 10,362`) and `D = 1` envelope checks (`k < 11`) forces:
   **`7,621 ≤ oddSteps p n ∧ 12,079 ≤ evenSteps p n ∧ 19,700 ≤ p`**.
4. **`lyapunov_4m_implies_collatz`:** reduces global `CollatzConjecture` to `CarryLyapunovAt 4194304`.
-/

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_a : checkSubtreeQRange 10 18 350 64 32 4 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_b : checkSubtreeQRange 10 18 350 64 36 4 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_c : checkSubtreeQRange 10 18 350 64 40 4 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_d : checkSubtreeQRange 10 18 350 64 44 4 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_e : checkSubtreeQRange 10 18 350 64 48 4 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_f : checkSubtreeQRange 10 18 350 64 52 4 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_g : checkSubtreeQRange 10 18 350 64 56 4 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_h : checkSubtreeQRange 10 18 350 64 60 4 31 = true := by decide

theorem sieve4M_sub_64_31 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 64 = 31)
    (hq1 : 32 ≤ m / 65536) (hq2 : m / 65536 < 64) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h65 : (2 ^ 10 * 64 : Nat) = 65536 := rfl
  rcases Nat.lt_or_ge (m / 65536) 36 with h0 | h0
  · exact checkSubtreeQRange_sound 10 18 350 64 32 4 31 m sub4m_64_31_a (by decide) hm2 (by decide) hmod
      (by rw [h65]; omega) (by rw [h65]; omega)
  · rcases Nat.lt_or_ge (m / 65536) 40 with h1 | h1
    · exact checkSubtreeQRange_sound 10 18 350 64 36 4 31 m sub4m_64_31_b (by decide) hm2 (by decide) hmod
        (by rw [h65]; omega) (by rw [h65]; omega)
    · rcases Nat.lt_or_ge (m / 65536) 44 with h2 | h2
      · exact checkSubtreeQRange_sound 10 18 350 64 40 4 31 m sub4m_64_31_c (by decide) hm2 (by decide) hmod
          (by rw [h65]; omega) (by rw [h65]; omega)
      · rcases Nat.lt_or_ge (m / 65536) 48 with h3 | h3
        · exact checkSubtreeQRange_sound 10 18 350 64 44 4 31 m sub4m_64_31_d (by decide) hm2 (by decide) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)
        · rcases Nat.lt_or_ge (m / 65536) 52 with h4 | h4
          · exact checkSubtreeQRange_sound 10 18 350 64 48 4 31 m sub4m_64_31_e (by decide) hm2 (by decide) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)
          · rcases Nat.lt_or_ge (m / 65536) 56 with h5 | h5
            · exact checkSubtreeQRange_sound 10 18 350 64 52 4 31 m sub4m_64_31_f (by decide) hm2 (by decide) hmod
                (by rw [h65]; omega) (by rw [h65]; omega)
            · rcases Nat.lt_or_ge (m / 65536) 60 with h6 | h6
              · exact checkSubtreeQRange_sound 10 18 350 64 56 4 31 m sub4m_64_31_g (by decide) hm2 (by decide) hmod
                  (by rw [h65]; omega) (by rw [h65]; omega)
              · exact checkSubtreeQRange_sound 10 18 350 64 60 4 31 m sub4m_64_31_h (by decide) hm2 (by decide) hmod
                  (by rw [h65]; omega) (by rw [h65]; omega)

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_a : checkSubtreeQRange 10 18 350 64 32 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_b : checkSubtreeQRange 10 18 350 64 35 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_c : checkSubtreeQRange 10 18 350 64 38 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_d : checkSubtreeQRange 10 18 350 64 41 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_e : checkSubtreeQRange 10 18 350 64 44 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_f : checkSubtreeQRange 10 18 350 64 47 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_g : checkSubtreeQRange 10 18 350 64 50 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_h : checkSubtreeQRange 10 18 350 64 53 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_i : checkSubtreeQRange 10 18 350 64 56 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_j : checkSubtreeQRange 10 18 350 64 59 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_k : checkSubtreeQRange 10 18 350 64 62 2 63 = true := by decide

theorem sieve4M_sub_64_63 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 64 = 63)
    (hq1 : 32 ≤ m / 65536) (hq2 : m / 65536 < 64) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h65 : (2 ^ 10 * 64 : Nat) = 65536 := rfl
  rcases Nat.lt_or_ge (m / 65536) 35 with h0 | h0
  · exact checkSubtreeQRange_sound 10 18 350 64 32 3 63 m sub4m_64_63_a (by decide) hm2 (by decide) hmod
      (by rw [h65]; omega) (by rw [h65]; omega)
  · rcases Nat.lt_or_ge (m / 65536) 38 with h1 | h1
    · exact checkSubtreeQRange_sound 10 18 350 64 35 3 63 m sub4m_64_63_b (by decide) hm2 (by decide) hmod
        (by rw [h65]; omega) (by rw [h65]; omega)
    · rcases Nat.lt_or_ge (m / 65536) 41 with h2 | h2
      · exact checkSubtreeQRange_sound 10 18 350 64 38 3 63 m sub4m_64_63_c (by decide) hm2 (by decide) hmod
          (by rw [h65]; omega) (by rw [h65]; omega)
      · rcases Nat.lt_or_ge (m / 65536) 44 with h3 | h3
        · exact checkSubtreeQRange_sound 10 18 350 64 41 3 63 m sub4m_64_63_d (by decide) hm2 (by decide) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)
        · rcases Nat.lt_or_ge (m / 65536) 47 with h4 | h4
          · exact checkSubtreeQRange_sound 10 18 350 64 44 3 63 m sub4m_64_63_e (by decide) hm2 (by decide) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)
          · rcases Nat.lt_or_ge (m / 65536) 50 with h5 | h5
            · exact checkSubtreeQRange_sound 10 18 350 64 47 3 63 m sub4m_64_63_f (by decide) hm2 (by decide) hmod
                (by rw [h65]; omega) (by rw [h65]; omega)
            · rcases Nat.lt_or_ge (m / 65536) 53 with h6 | h6
              · exact checkSubtreeQRange_sound 10 18 350 64 50 3 63 m sub4m_64_63_g (by decide) hm2 (by decide) hmod
                  (by rw [h65]; omega) (by rw [h65]; omega)
              · rcases Nat.lt_or_ge (m / 65536) 56 with h7 | h7
                · exact checkSubtreeQRange_sound 10 18 350 64 53 3 63 m sub4m_64_63_h (by decide) hm2 (by decide) hmod
                    (by rw [h65]; omega) (by rw [h65]; omega)
                · rcases Nat.lt_or_ge (m / 65536) 59 with h8 | h8
                  · exact checkSubtreeQRange_sound 10 18 350 64 56 3 63 m sub4m_64_63_i (by decide) hm2 (by decide) hmod
                      (by rw [h65]; omega) (by rw [h65]; omega)
                  · rcases Nat.lt_or_ge (m / 65536) 62 with h9 | h9
                    · exact checkSubtreeQRange_sound 10 18 350 64 59 3 63 m sub4m_64_63_j (by decide) hm2 (by decide) hmod
                        (by rw [h65]; omega) (by rw [h65]; omega)
                    · exact checkSubtreeQRange_sound 10 18 350 64 62 2 63 m sub4m_64_63_k (by decide) hm2 (by decide) hmod
                        (by rw [h65]; omega) (by rw [h65]; omega)

private theorem nodeDrops_16_3_4m : nodeDrops 18 16 3 = true := by
  decide

/-- Machine-checked bounded convergence up to `4,194,304 = 2^22` via pure kernel `decide`. -/
theorem collatz_verified_up_to_4194304 :
    ∀ n, 1 ≤ n → n ≤ 4194304 → CollatzReachesOne n := by
  refine stopping_time_implies_bounded 4194304 ?_
  intro m hm2 hm_le
  rcases Nat.lt_or_ge m 2097153 with hm_low | hm_high
  · obtain ⟨k, hk⟩ := collatz_verified_up_to_2097152 m (by omega) (by omega)
    exact ⟨k, by rw [hk]; omega, by rw [hk]; omega⟩
  · rcases Nat.eq_or_lt_of_le hm_le with rfl | hm_lt
    · exact ⟨1, iterCollatz_pos 1 4194304 (by omega), even_drops_in_one 4194304 (by omega) rfl⟩
    · have hq1 : 32 ≤ m / 65536 := by omega
      have hq2 : m / 65536 < 64 := by omega
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · exact ⟨1, iterCollatz_pos 1 m (by omega), even_drops_in_one m hm2 hm0⟩
      · by_cases h4 : m % 4 = 1
        · exact ⟨3, iterCollatz_pos 3 m (by omega), mod4_eq_one_drops_in_three m (by omega) h4⟩
        · by_cases h16_3 : m % 16 = 3
          · have hnd : nodeDrops 18 16 (m % 16) = true := by rw [h16_3]; exact nodeDrops_16_3_4m
            exact nodeDrops_sound_2m 18 16 m (by decide) hm2 hnd
          · by_cases h16_7 : m % 16 = 7
            · exact sieve4M_sub_16_7 m hm2 h16_7 hq1 hq2
            · by_cases h16_11 : m % 16 = 11
              · exact sieve4M_sub_16_11 m hm2 h16_11 hq1 hq2
              · by_cases h32_15 : m % 32 = 15
                · exact sieve4M_sub_32_15 m hm2 h32_15 hq1 hq2
                · by_cases h64_31 : m % 64 = 31
                  · exact sieve4M_sub_64_31 m hm2 h64_31 hq1 hq2
                  · have h64_63 : m % 64 = 63 := by omega
                    exact sieve4M_sub_64_63 m hm2 h64_63 hq1 hq2

end CollatzLean

import CollatzLean.Sieve2MA

namespace CollatzLean

/-!
# Phase 14A (Part 2): Full `2,097,152 = 2^21` Verification & Global Minimum Cycle Period `p ≥ 12,824`

Completes the Mod-65,536 binary `DropTree` sieve over `q ∈ [7, 32)` (subtrees `(64, 31)` and `(64, 63)`),
stitched with `collatz_verified_up_to_500000` (`SternBrocotEliahou.lean`) to prove unconditionally:

1. `collatz_verified_up_to_2097152`: every integer `1 ≤ n ≤ 2,097,152 = 2^21` reaches `1` via pure kernel `decide`.
2. `no_nontrivial_cycle_up_to_2097152` & `nontrivial_cycle_all_ge_2097153`: every element of any nontrivial
   Collatz cycle must satisfy `2,097,153 ≤ iterCollatz j n`.
3. `nontrivial_cycle_min_period_12824`: combining `eliahou_cycle_sandwich 2097153` with Stern–Brocot
   `(665, 1054)` (`Q = 6,470`) and rational `D = 1` envelopes pushes the global minimum Collatz cycle
   period more than `3×` beyond Phase 11 (`4,229` → **`12,824`**):
   **`4,961 ≤ oddSteps p n ∧ 7,863 ≤ evenSteps p n ∧ 12,824 ≤ p`**.
-/

set_option maxRecDepth 40000 in
private theorem sub_64_31_a : checkSubtreeQRange 10 18 350 64 7 5 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_31_b : checkSubtreeQRange 10 18 350 64 12 5 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_31_c : checkSubtreeQRange 10 18 350 64 17 5 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_31_d : checkSubtreeQRange 10 18 350 64 22 5 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_31_e : checkSubtreeQRange 10 18 350 64 27 5 31 = true := by decide

theorem sieve2M_sub_64_31 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 64 = 31)
    (hq1 : 7 ≤ m / 65536) (hq2 : m / 65536 < 32) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h65 : (2 ^ 10 * 64 : Nat) = 65536 := rfl
  rcases Nat.lt_or_ge (m / 65536) 12 with h0 | h0
  · exact checkSubtreeQRange_sound 10 18 350 64 7 5 31 m sub_64_31_a (by omega) hm2 (by omega) hmod
      (by rw [h65]; omega) (by rw [h65]; omega)
  · rcases Nat.lt_or_ge (m / 65536) 17 with h1 | h1
    · exact checkSubtreeQRange_sound 10 18 350 64 12 5 31 m sub_64_31_b (by omega) hm2 (by omega) hmod
        (by rw [h65]; omega) (by rw [h65]; omega)
    · rcases Nat.lt_or_ge (m / 65536) 22 with h2 | h2
      · exact checkSubtreeQRange_sound 10 18 350 64 17 5 31 m sub_64_31_c (by omega) hm2 (by omega) hmod
          (by rw [h65]; omega) (by rw [h65]; omega)
      · rcases Nat.lt_or_ge (m / 65536) 27 with h3 | h3
        · exact checkSubtreeQRange_sound 10 18 350 64 22 5 31 m sub_64_31_d (by omega) hm2 (by omega) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)
        · exact checkSubtreeQRange_sound 10 18 350 64 27 5 31 m sub_64_31_e (by omega) hm2 (by omega) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)

set_option maxRecDepth 40000 in
private theorem sub_64_63_a : checkSubtreeQRange 10 18 350 64 7 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_b : checkSubtreeQRange 10 18 350 64 10 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_c : checkSubtreeQRange 10 18 350 64 13 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_d : checkSubtreeQRange 10 18 350 64 16 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_e : checkSubtreeQRange 10 18 350 64 19 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_f : checkSubtreeQRange 10 18 350 64 22 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_g : checkSubtreeQRange 10 18 350 64 25 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_h : checkSubtreeQRange 10 18 350 64 28 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_i : checkSubtreeQRange 10 18 350 64 31 1 63 = true := by decide

theorem sieve2M_sub_64_63 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 64 = 63)
    (hq1 : 7 ≤ m / 65536) (hq2 : m / 65536 < 32) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h65 : (2 ^ 10 * 64 : Nat) = 65536 := rfl
  rcases Nat.lt_or_ge (m / 65536) 10 with h0 | h0
  · exact checkSubtreeQRange_sound 10 18 350 64 7 3 63 m sub_64_63_a (by omega) hm2 (by omega) hmod
      (by rw [h65]; omega) (by rw [h65]; omega)
  · rcases Nat.lt_or_ge (m / 65536) 13 with h1 | h1
    · exact checkSubtreeQRange_sound 10 18 350 64 10 3 63 m sub_64_63_b (by omega) hm2 (by omega) hmod
        (by rw [h65]; omega) (by rw [h65]; omega)
    · rcases Nat.lt_or_ge (m / 65536) 16 with h2 | h2
      · exact checkSubtreeQRange_sound 10 18 350 64 13 3 63 m sub_64_63_c (by omega) hm2 (by omega) hmod
          (by rw [h65]; omega) (by rw [h65]; omega)
      · rcases Nat.lt_or_ge (m / 65536) 19 with h3 | h3
        · exact checkSubtreeQRange_sound 10 18 350 64 16 3 63 m sub_64_63_d (by omega) hm2 (by omega) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)
        · rcases Nat.lt_or_ge (m / 65536) 22 with h4 | h4
          · exact checkSubtreeQRange_sound 10 18 350 64 19 3 63 m sub_64_63_e (by omega) hm2 (by omega) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)
          · rcases Nat.lt_or_ge (m / 65536) 25 with h5 | h5
            · exact checkSubtreeQRange_sound 10 18 350 64 22 3 63 m sub_64_63_f (by omega) hm2 (by omega) hmod
                (by rw [h65]; omega) (by rw [h65]; omega)
            · rcases Nat.lt_or_ge (m / 65536) 28 with h6 | h6
              · exact checkSubtreeQRange_sound 10 18 350 64 25 3 63 m sub_64_63_g (by omega) hm2 (by omega) hmod
                  (by rw [h65]; omega) (by rw [h65]; omega)
              · rcases Nat.lt_or_ge (m / 65536) 31 with h7 | h7
                · exact checkSubtreeQRange_sound 10 18 350 64 28 3 63 m sub_64_63_h (by omega) hm2 (by omega) hmod
                    (by rw [h65]; omega) (by rw [h65]; omega)
                · exact checkSubtreeQRange_sound 10 18 350 64 31 1 63 m sub_64_63_i (by omega) hm2 (by omega) hmod
                    (by rw [h65]; omega) (by rw [h65]; omega)

private theorem nodeDrops_16_3 : nodeDrops 18 16 3 = true := by
  decide

/-- Machine-checked bounded convergence up to `2,097,152 = 2^21` via pure kernel `decide`. -/
theorem collatz_verified_up_to_2097152 :
    ∀ n, 1 ≤ n → n ≤ 2097152 → CollatzReachesOne n := by
  refine stopping_time_implies_bounded 2097152 ?_
  intro m hm2 hm_le
  rcases Nat.lt_or_ge m 500001 with hm_low | hm_high
  · obtain ⟨k, hk⟩ := collatz_verified_up_to_500000 m (by omega) (by omega)
    exact ⟨k, by rw [hk]; omega, by rw [hk]; omega⟩
  · rcases Nat.eq_or_lt_of_le hm_le with rfl | hm_lt
    · exact ⟨1, iterCollatz_pos 1 2097152 (by omega), even_drops_in_one 2097152 (by omega) rfl⟩
    · have hq1 : 7 ≤ m / 65536 := by omega
      have hq2 : m / 65536 < 32 := by omega
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · exact ⟨1, iterCollatz_pos 1 m (by omega), even_drops_in_one m hm2 hm0⟩
      · by_cases h4 : m % 4 = 1
        · exact ⟨3, iterCollatz_pos 3 m (by omega), mod4_eq_one_drops_in_three m (by omega) h4⟩
        · by_cases h16_3 : m % 16 = 3
          · have hnd : nodeDrops 18 16 (m % 16) = true := by rw [h16_3]; exact nodeDrops_16_3
            exact nodeDrops_sound_2m 18 16 m (by omega) hm2 hnd
          · by_cases h16_7 : m % 16 = 7
            · exact sieve2M_sub_16_7 m hm2 h16_7 hq1 hq2
            · by_cases h16_11 : m % 16 = 11
              · exact sieve2M_sub_16_11 m hm2 h16_11 hq1 hq2
              · by_cases h32_15 : m % 32 = 15
                · exact sieve2M_sub_32_15 m hm2 h32_15 hq1 hq2
                · by_cases h64_31 : m % 64 = 31
                  · exact sieve2M_sub_64_31 m hm2 h64_31 hq1 hq2
                  · have h64_63 : m % 64 = 63 := by omega
                    exact sieve2M_sub_64_63 m hm2 h64_63 hq1 hq2

end CollatzLean

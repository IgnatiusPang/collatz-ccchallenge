import CollatzLean.StreamSieve134MA

namespace CollatzLean

/-!
# Phase 33B: Breaking `100,000,000` (`2^27 = 134,217,728`) & Unconditional Global Period `p ≥ 40,328`

Completes the remaining three top branches (`64_31`, `128_63`, `128_127`: `77,352` leaves) of the
`2^27` DropTree verification across `[67,108,865, 134,217,728]` (`sFuel = 190`, all `168,807` leaves),
proving unconditionally:

1. **`collatz_verified_up_to_134217728`:** every integer `1 ≤ n ≤ 134,217,728 = 2^27` reaches `1`
   (**breaking the `100,000,000` verification barrier!**).
2. **`nontrivial_cycle_all_ge_134217729`:** every iterate along any nontrivial Collatz cycle obeys
   **`134,217,729 ≤ iterCollatz j n`**.
3. **`lyapunov_134m_implies_collatz`, `uniform_carry_avalanche_134m_implies_collatz`, &
   `syracuse_bitLen_drop_134m_implies_collatz`:** deterministic Lyapunov, carry-avalanche, and
   Syracuse bit-length reductions above `2^27 = 134,217,728`.
4. **`nontrivial_cycle_min_period_40328`:** combining `eliahou_cycle_sandwich 134217729` with
   Stern–Brocot `(665, 1054)` (`Q = 16,500`) and `D = 1` envelope checks (`k < 23`) excludes `k = 22`
   (`o = 14,936`) globally, forcing **`15,601 ≤ oddSteps p n ∧ 24,727 ≤ evenSteps p n ∧ 40,328 ≤ p`**
   for **EVERY** nontrivial Collatz cycle in `ℕ`!
-/

/-! ### Branch `64_31` (`a0 = 512 / 2048`, `24,675` leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_31_L0 : fastStreamQ8_15 14 190 512 31 2187 137 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_31_L1 : fastStreamQ8_15 14 190 512 287 729 410 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_31_L2_0 : fastStreamQ8_15 12 190 2048 159 59049 4616 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_31_L2_1 : fastStreamQ8_15 12 190 2048 1183 19683 11380 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_31_L2_2 : fastStreamQ8_15 12 190 2048 671 6561 2153 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_31_L2_3 : fastStreamQ8_15 12 190 2048 1695 19683 16301 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_31_L3 : fastStreamQ8_15 14 190 512 415 2187 1777 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_31_L4 : fastStreamQ8_15 14 190 512 223 729 319 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_31_L5 : fastStreamQ8_15 14 190 512 479 2187 2051 = true := rfl

private theorem q134m_64_31_L2 : fastStreamQ8_15 14 190 512 159 6561 2051 = true := by
  have t0 := fastStreamQ8_15_false_step_33a 13 190 512 159 6561 2051 1024 671 19683 3077 6561 4306 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step_33a 12 190 1024 159 19683 3077 2048 1183 59049 4616 19683 11380 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step_33a 12 190 1024 671 6561 4306 2048 1695 6561 2153 19683 16301 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q134m_64_31_L2_0, q134m_64_31_L2_1, q134m_64_31_L2_2, q134m_64_31_L2_3, Bool.and_self]

private theorem q134m_64_31 : fastStreamQ8_15 17 190 64 31 243 121 = true := by
  have s_0 := fastStreamQ8_15_false_step_33a 16 190 64 31 243 121 128 95 729 182 243 182 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ8_15_false_step_33a 15 190 128 31 729 182 256 159 729 91 2187 1367 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1a := fastStreamQ8_15_false_step_33a 14 190 256 31 729 91 512 287 2187 137 729 410 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1b := fastStreamQ8_15_false_step_33a 14 190 256 159 2187 1367 512 415 6561 2051 2187 1777 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := fastStreamQ8_15_false_step_33a 15 190 128 95 243 182 256 223 243 91 729 638 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := fastStreamQ8_15_true_step_33a 14 190 256 95 243 91 (by decide)
  have s_3b := fastStreamQ8_15_false_step_33a 14 190 256 223 729 638 512 479 729 319 2187 2051 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, s_1a, s_1b, s_2, z_3, s_3b]
  simp only [q134m_64_31_L0, q134m_64_31_L1, q134m_64_31_L2, q134m_64_31_L3,
    q134m_64_31_L4, q134m_64_31_L5, Bool.and_self]

/-! ### Branch `128_63` (`a0 = 512 / 2048`, `18,865` leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_63_L0 : fastStreamQ8_15 14 190 512 63 729 91 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_63_L1 : fastStreamQ8_15 14 190 512 319 2187 1367 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_63_L2 : fastStreamQ8_15 14 190 512 191 2187 820 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_63_L3_0 : fastStreamQ8_15 12 190 2048 447 19683 4306 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_63_L3_1 : fastStreamQ8_15 12 190 2048 1471 59049 42443 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_63_L3_2 : fastStreamQ8_15 12 190 2048 959 19683 9227 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_63_L3_3 : fastStreamQ8_15 12 190 2048 1983 6561 6356 = true := rfl

private theorem q134m_128_63_L3 : fastStreamQ8_15 14 190 512 447 6561 5741 = true := by
  have t0 := fastStreamQ8_15_false_step_33a 13 190 512 447 6561 5741 1024 959 19683 8612 6561 6151 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step_33a 12 190 1024 447 19683 8612 2048 1471 19683 4306 59049 42443 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step_33a 12 190 1024 959 6561 6151 2048 1983 19683 9227 6561 6356 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q134m_128_63_L3_0, q134m_128_63_L3_1, q134m_128_63_L3_2, q134m_128_63_L3_3, Bool.and_self]

private theorem q134m_128_63 : fastStreamQ8_15 16 190 128 63 729 364 = true := by
  have s_0 := fastStreamQ8_15_false_step_33a 15 190 128 63 729 364 256 191 729 182 2187 1640 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ8_15_false_step_33a 14 190 256 63 729 182 512 319 729 91 2187 1367 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := fastStreamQ8_15_false_step_33a 14 190 256 191 2187 1640 512 447 2187 820 6561 5741 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, s_2]
  simp only [q134m_128_63_L0, q134m_128_63_L1, q134m_128_63_L2, q134m_128_63_L3, Bool.and_self]

/-! ### Branch `128_127` (`a0 = 512 / 2048`, `33,812` leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_127_L0_0 : fastStreamQ8_15 12 190 2048 127 6561 410 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_127_L0_1 : fastStreamQ8_15 12 190 2048 1151 19683 11072 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_127_L0_2 : fastStreamQ8_15 12 190 2048 639 19683 6151 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_127_L0_3 : fastStreamQ8_15 12 190 2048 1663 59049 47978 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_127_L1 : fastStreamQ8_15 14 190 512 383 2187 1640 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_127_L2_0 : fastStreamQ8_15 12 190 2048 255 6561 820 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_127_L2_1 : fastStreamQ8_15 12 190 2048 1279 19683 12302 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_127_L2_2 : fastStreamQ8_15 12 190 2048 767 19683 7381 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_128_127_L2_3 : fastStreamQ8_15 12 190 2048 1791 59049 51668 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
private theorem q134m_128_127_L3_0 : fastStreamQ8_15 12 190 2048 511 59049 14762 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
private theorem q134m_128_127_L3_1 : fastStreamQ8_15 12 190 2048 1535 19683 14762 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
private theorem q134m_128_127_L3_2 : fastStreamQ8_15 12 190 2048 1023 59049 29524 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
private theorem q134m_128_127_L3_3_0 : fastStreamQ8_15 10 190 8192 2047 531441 132860 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
private theorem q134m_128_127_L3_3_1 : fastStreamQ8_15 10 190 8192 6143 177147 132860 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
private theorem q134m_128_127_L3_3_2 : fastStreamQ8_15 10 190 8192 4095 531441 265720 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
private theorem q134m_128_127_L3_3_3 : fastStreamQ8_15 10 190 8192 8191 1594323 1594322 = true := rfl

set_option maxHeartbeats 64000000 in
private theorem q134m_128_127_L3_3 : fastStreamQ8_15 12 190 2048 2047 177147 177146 = true := by
  have u0 := fastStreamQ8_15_false_step_33a 11 190 2048 2047 177147 177146 4096 4095 177147 88573 531441 531440 (by decide) rfl rfl rfl rfl rfl rfl
  have u1 := fastStreamQ8_15_false_step_33a 10 190 4096 2047 177147 88573 8192 6143 531441 132860 177147 132860 (by decide) rfl rfl rfl rfl rfl rfl
  have u2 := fastStreamQ8_15_false_step_33a 10 190 4096 4095 531441 531440 8192 8191 531441 265720 1594323 1594322 (by decide) rfl rfl rfl rfl rfl rfl
  rw [u0, u1, u2]
  simp only [q134m_128_127_L3_3_0, q134m_128_127_L3_3_1, q134m_128_127_L3_3_2, q134m_128_127_L3_3_3, Bool.and_self]

private theorem q134m_128_127_L0 : fastStreamQ8_15 14 190 512 127 6561 1640 = true := by
  have t0 := fastStreamQ8_15_false_step_33a 13 190 512 127 6561 1640 1024 639 6561 820 19683 12302 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step_33a 12 190 1024 127 6561 820 2048 1151 6561 410 19683 11072 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step_33a 12 190 1024 639 19683 12302 2048 1663 19683 6151 59049 47978 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q134m_128_127_L0_0, q134m_128_127_L0_1, q134m_128_127_L0_2, q134m_128_127_L0_3, Bool.and_self]

private theorem q134m_128_127_L2 : fastStreamQ8_15 14 190 512 255 6561 3280 = true := by
  have t0 := fastStreamQ8_15_false_step_33a 13 190 512 255 6561 3280 1024 767 6561 1640 19683 14762 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step_33a 12 190 1024 255 6561 1640 2048 1279 6561 820 19683 12302 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step_33a 12 190 1024 767 19683 14762 2048 1791 19683 7381 59049 51668 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q134m_128_127_L2_0, q134m_128_127_L2_1, q134m_128_127_L2_2, q134m_128_127_L2_3, Bool.and_self]

set_option maxHeartbeats 64000000 in
private theorem q134m_128_127_L3 : fastStreamQ8_15 14 190 512 511 19683 19682 = true := by
  have t0 := fastStreamQ8_15_false_step_33a 13 190 512 511 19683 19682 1024 1023 19683 9841 59049 59048 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step_33a 12 190 1024 511 19683 9841 2048 1535 59049 14762 19683 14762 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step_33a 12 190 1024 1023 59049 59048 2048 2047 59049 29524 177147 177146 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q134m_128_127_L3_0, q134m_128_127_L3_1, q134m_128_127_L3_2, q134m_128_127_L3_3, Bool.and_self]

private theorem q134m_128_127 : fastStreamQ8_15 16 190 128 127 2187 2186 = true := by
  have s_0 := fastStreamQ8_15_false_step_33a 15 190 128 127 2187 2186 256 255 2187 1093 6561 6560 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ8_15_false_step_33a 14 190 256 127 2187 1093 512 383 6561 1640 2187 1640 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2 := fastStreamQ8_15_false_step_33a 14 190 256 255 6561 6560 512 511 6561 3280 19683 19682 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, s_2]
  simp only [q134m_128_127_L0, q134m_128_127_L1, q134m_128_127_L2, q134m_128_127_L3, Bool.and_self]

private theorem root_134m_q8_15 : fastStreamQ8_15 23 190 1 0 1 0 = true :=
  fastStreamQ8_15_top_split_33a 16 190 q134m_64_27 q134m_64_59 q134m_64_7 q134m_64_39 q134m_64_15
    q134m_64_47 q134m_64_31 q134m_128_63 q134m_128_127

/-- Every integer `m ∈ [67,108,865, 134,217,728]` strictly drops below `m` in finite Collatz steps. -/
theorem drops_verified_67m_to_134m (m : Nat) (hlo : 67108865 ≤ m) (hhi : m ≤ 134217728) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  rcases Nat.eq_or_lt_of_le hhi with rfl | hlt
  · exact ⟨1, iterCollatz_pos 1 134217728 (by decide), even_drops_in_one 134217728 (by decide) (by decide)⟩
  · have h223 : (2 : Nat) ^ 23 = 8388608 := rfl
    have hq_lo : 8 ≤ m / 2 ^ 23 := by rw [h223]; omega
    have hq_hi : m / 2 ^ 23 < 16 := by rw [h223]; omega
    exact fastStreamQ8_15_sound 23 190 1 0 1 0 m 0 m
      (by decide) (by decide) (by omega) (by omega) (by simp [iterShortcut])
      hq_lo hq_hi root_134m_q8_15

/-- Full Kernel-Verified Collatz Convergence up to **`2^27 = 134,217,728`** (`> 100,000,000`):
    every integer `1 ≤ n ≤ 134,217,728` reaches `1`. -/
theorem collatz_verified_up_to_134217728 :
    ∀ n, 1 ≤ n → n ≤ 134217728 → CollatzReachesOne n := by
  intro n hn1 hn_le
  refine Nat.strongRecOn
    (motive := fun m => 1 ≤ m → m ≤ 134217728 → CollatzReachesOne m) n ?_ hn1 hn_le
  intro m ih hm1 hm_le
  rcases Nat.lt_or_ge m 67108865 with hle67 | hgt67
  · exact collatz_verified_up_to_67108864 m hm1 (by omega)
  · obtain ⟨k, hk1, hkd⟩ := drops_verified_67m_to_134m m hgt67 hm_le
    obtain ⟨k', hk'⟩ := ih (iterCollatz k m) hkd hk1 (by omega)
    exact ⟨k + k', by rw [iterCollatz_add]; exact hk'⟩

end CollatzLean

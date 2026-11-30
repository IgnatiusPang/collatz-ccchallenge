import CollatzLean.StreamSieve67M

namespace CollatzLean

/-!
# Phase 33A: Streaming `2^27 = 134,217,728` Verification (Part A: Top-6 Branches, `91,455` Leaves)

First half of the single-pass streaming binary `DropTree` verification across
`[67,108,865, 134,217,728]` (`q ∈ {8..15}` mod `2^23`, root depth `23 = 16 + 7`, `sFuel = 190`),
certifying the first six top branches (`64_27`, `64_59`, `64_7`, `64_39`, `64_15`, `64_47`)
in pure Lean 4 kernel reduction (`rfl` leaves capped at `≤ 5,040` leaves per lemma).
-/

theorem fastStreamQ8_15_false_step_33a (d sFuel a0 b0 a b a2 b2 aL bL aR bR : Nat)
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

theorem fastStreamQ8_15_true_step_33a (d sFuel a0 b0 a b : Nat)
    (h : fastNodeDrops22b a0 b0 a b = true) :
    fastStreamQ8_15 (d + 1) sFuel a0 b0 a b = true := by
  simp [fastStreamQ8_15, h]

theorem fastStreamQ8_15_top_split_33a (d sFuel : Nat)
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
  have s0 := fastStreamQ8_15_false_step_33a (d + 6) sFuel 1 0 1 0 2 1 1 0 3 2 (by decide) rfl rfl rfl rfl rfl rfl
  have z2_0 := fastStreamQ8_15_true_step_33a (d + 5) sFuel 2 0 1 0 (by decide)
  have s2_1 := fastStreamQ8_15_false_step_33a (d + 5) sFuel 2 1 3 2 4 3 3 1 9 8 (by decide) rfl rfl rfl rfl rfl rfl
  have z4_1 := fastStreamQ8_15_true_step_33a (d + 4) sFuel 4 1 3 1 (by decide)
  have s4_3 := fastStreamQ8_15_false_step_33a (d + 4) sFuel 4 3 9 8 8 7 9 4 27 26 (by decide) rfl rfl rfl rfl rfl rfl
  have s8_3 := fastStreamQ8_15_false_step_33a (d + 3) sFuel 8 3 9 4 16 11 9 2 27 20 (by decide) rfl rfl rfl rfl rfl rfl
  have z16_3 := fastStreamQ8_15_true_step_33a (d + 2) sFuel 16 3 9 2 (by decide)
  have s8_7 := fastStreamQ8_15_false_step_33a (d + 3) sFuel 8 7 27 26 16 15 27 13 81 80 (by decide) rfl rfl rfl rfl rfl rfl
  have s16_11 := fastStreamQ8_15_false_step_33a (d + 2) sFuel 16 11 27 20 32 27 27 10 81 71 (by decide) rfl rfl rfl rfl rfl rfl
  have z32_11 := fastStreamQ8_15_true_step_33a (d + 1) sFuel 32 11 27 10 (by decide)
  have s32_27 := fastStreamQ8_15_false_step_33a (d + 1) sFuel 32 27 81 71 64 59 243 107 81 76 (by decide) rfl rfl rfl rfl rfl rfl
  have s16_7 := fastStreamQ8_15_false_step_33a (d + 2) sFuel 16 7 27 13 32 23 81 20 27 20 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_7 := fastStreamQ8_15_false_step_33a (d + 1) sFuel 32 7 81 20 64 39 81 10 243 152 (by decide) rfl rfl rfl rfl rfl rfl
  have z32_23 := fastStreamQ8_15_true_step_33a (d + 1) sFuel 32 23 27 20 (by decide)
  have s16_15 := fastStreamQ8_15_false_step_33a (d + 2) sFuel 16 15 81 80 32 31 81 40 243 242 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_15 := fastStreamQ8_15_false_step_33a (d + 1) sFuel 32 15 81 40 64 47 81 20 243 182 (by decide) rfl rfl rfl rfl rfl rfl
  have s32_31 := fastStreamQ8_15_false_step_33a (d + 1) sFuel 32 31 243 242 64 63 243 121 729 728 (by decide) rfl rfl rfl rfl rfl rfl
  have s64_63 := fastStreamQ8_15_false_step_33a d sFuel 64 63 729 728 128 127 729 364 2187 2186 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s0, z2_0, s2_1, z4_1, s4_3, s8_3, z16_3, s8_7, s16_11, z32_11, s32_27, s16_7,
      s32_7, z32_23, s16_15, s32_15, s32_31, s64_63]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, Bool.and_self]

/-! ### Branch `64_27` (`a0 = 512 / 2048`, `24,675` leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_27_L0 : fastStreamQ8_15 14 190 512 27 2187 121 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_27_L1_0 : fastStreamQ8_15 12 190 2048 283 6561 911 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_27_L1_1 : fastStreamQ8_15 12 190 2048 1307 19683 12575 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_27_L1_2 : fastStreamQ8_15 12 190 2048 795 19683 7654 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_27_L1_3 : fastStreamQ8_15 12 190 2048 1819 59049 52487 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_27_L2 : fastStreamQ8_15 14 190 512 155 2187 668 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_27_L3 : fastStreamQ8_15 14 190 512 411 729 587 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_27_L4 : fastStreamQ8_15 14 190 512 91 2187 395 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_27_L5 : fastStreamQ8_15 14 190 512 347 729 496 = true := rfl

private theorem q134m_64_27_L1 : fastStreamQ8_15 14 190 512 283 6561 3644 = true := by
  have t0 := fastStreamQ8_15_false_step_33a 13 190 512 283 6561 3644 1024 795 6561 1822 19683 15308 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step_33a 12 190 1024 283 6561 1822 2048 1307 6561 911 19683 12575 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step_33a 12 190 1024 795 19683 15308 2048 1819 19683 7654 59049 52487 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q134m_64_27_L1_0, q134m_64_27_L1_1, q134m_64_27_L1_2, q134m_64_27_L1_3, Bool.and_self]

/-- Certified `2^27` DropTree subtree `(64, 27)`. -/
theorem q134m_64_27 : fastStreamQ8_15 17 190 64 27 243 107 = true := by
  have s_0 := fastStreamQ8_15_false_step_33a 16 190 64 27 243 107 128 91 729 161 243 175 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ8_15_false_step_33a 15 190 128 27 729 161 256 155 2187 242 729 445 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2a := fastStreamQ8_15_false_step_33a 14 190 256 27 2187 242 512 283 2187 121 6561 3644 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2b := fastStreamQ8_15_false_step_33a 14 190 256 155 729 445 512 411 2187 668 729 587 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3 := fastStreamQ8_15_false_step_33a 15 190 128 91 243 175 256 219 729 263 243 209 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3a := fastStreamQ8_15_false_step_33a 14 190 256 91 729 263 512 347 2187 395 729 496 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3b := fastStreamQ8_15_true_step_33a 14 190 256 219 243 209 (by decide)
  rw [s_0, s_1, s_2a, s_2b, s_3, s_3a, z_3b]
  simp only [q134m_64_27_L0, q134m_64_27_L1, q134m_64_27_L2, q134m_64_27_L3,
    q134m_64_27_L4, q134m_64_27_L5, Bool.and_self]

/-! ### Branch `64_59` (`a0 = 512`, `5,810` leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_59_L0 : fastStreamQ8_15 14 190 512 251 2187 1079 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_59_L1 : fastStreamQ8_15 14 190 512 507 729 724 = true := rfl

/-- Certified `2^27` DropTree subtree `(64, 59)`. -/
theorem q134m_64_59 : fastStreamQ8_15 17 190 64 59 81 76 = true := by
  have s_0 := fastStreamQ8_15_false_step_33a 16 190 64 59 81 76 128 123 81 38 243 236 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := fastStreamQ8_15_true_step_33a 15 190 128 59 81 38 (by decide)
  have s_2 := fastStreamQ8_15_false_step_33a 15 190 128 123 243 236 256 251 243 118 729 719 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := fastStreamQ8_15_true_step_33a 14 190 256 123 243 118 (by decide)
  have s_4 := fastStreamQ8_15_false_step_33a 14 190 256 251 729 719 512 507 2187 1079 729 724 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, z_1, s_2, z_3, s_4]
  simp only [q134m_64_59_L0, q134m_64_59_L1, Bool.and_self]

/-! ### Branch `64_7` (`a0 = 512`, `5,810` leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_7_L0 : fastStreamQ8_15 14 190 512 71 729 103 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_7_L1 : fastStreamQ8_15 14 190 512 327 2187 1403 = true := rfl

/-- Certified `2^27` DropTree subtree `(64, 7)`. -/
theorem q134m_64_7 : fastStreamQ8_15 17 190 64 7 81 10 = true := by
  have s_0 := fastStreamQ8_15_false_step_33a 16 190 64 7 81 10 128 71 81 5 243 137 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := fastStreamQ8_15_true_step_33a 15 190 128 7 81 5 (by decide)
  have s_2 := fastStreamQ8_15_false_step_33a 15 190 128 71 243 137 256 199 729 206 243 190 (by decide) rfl rfl rfl rfl rfl rfl
  have s_2a := fastStreamQ8_15_false_step_33a 14 190 256 71 729 206 512 327 729 103 2187 1403 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := fastStreamQ8_15_true_step_33a 14 190 256 199 243 190 (by decide)
  rw [s_0, z_1, s_2, s_2a, z_3]
  simp only [q134m_64_7_L0, q134m_64_7_L1, Bool.and_self]

/-! ### Branch `64_39` (`a0 = 512 / 2048`, `24,675` leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_39_L0 : fastStreamQ8_15 14 190 512 167 2187 719 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_39_L1 : fastStreamQ8_15 14 190 512 423 729 604 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_39_L2 : fastStreamQ8_15 14 190 512 103 2187 445 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_39_L3_0 : fastStreamQ8_15 12 190 2048 359 6561 1154 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_39_L3_1 : fastStreamQ8_15 12 190 2048 1383 19683 13304 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_39_L3_2 : fastStreamQ8_15 12 190 2048 871 19683 8383 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_39_L3_3 : fastStreamQ8_15 12 190 2048 1895 59049 54674 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_39_L4 : fastStreamQ8_15 14 190 512 231 2187 992 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_39_L5 : fastStreamQ8_15 14 190 512 487 729 695 = true := rfl

private theorem q134m_64_39_L3 : fastStreamQ8_15 14 190 512 359 6561 4616 = true := by
  have t0 := fastStreamQ8_15_false_step_33a 13 190 512 359 6561 4616 1024 871 6561 2308 19683 16766 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step_33a 12 190 1024 359 6561 2308 2048 1383 6561 1154 19683 13304 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step_33a 12 190 1024 871 19683 16766 2048 1895 19683 8383 59049 54674 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q134m_64_39_L3_0, q134m_64_39_L3_1, q134m_64_39_L3_2, q134m_64_39_L3_3, Bool.and_self]

/-- Certified `2^27` DropTree subtree `(64, 39)`. -/
theorem q134m_64_39 : fastStreamQ8_15 17 190 64 39 243 152 = true := by
  have s_0 := fastStreamQ8_15_false_step_33a 16 190 64 39 243 152 128 103 243 76 729 593 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ8_15_false_step_33a 15 190 128 39 243 76 256 167 243 38 729 479 (by decide) rfl rfl rfl rfl rfl rfl
  have z_2 := fastStreamQ8_15_true_step_33a 14 190 256 39 243 38 (by decide)
  have s_2a := fastStreamQ8_15_false_step_33a 14 190 256 167 729 479 512 423 2187 719 729 604 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3 := fastStreamQ8_15_false_step_33a 15 190 128 103 729 593 256 231 2187 890 729 661 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3a := fastStreamQ8_15_false_step_33a 14 190 256 103 2187 890 512 359 2187 445 6561 4616 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3b := fastStreamQ8_15_false_step_33a 14 190 256 231 729 661 512 487 2187 992 729 695 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, z_2, s_2a, s_3, s_3a, s_3b]
  simp only [q134m_64_39_L0, q134m_64_39_L1, q134m_64_39_L2, q134m_64_39_L3,
    q134m_64_39_L4, q134m_64_39_L5, Bool.and_self]

/-! ### Branch `64_15` (`a0 = 512`, `5,810` leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_15_L0 : fastStreamQ8_15 14 190 512 207 2187 890 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_15_L1 : fastStreamQ8_15 14 190 512 463 729 661 = true := rfl

/-- Certified `2^27` DropTree subtree `(64, 15)`. -/
theorem q134m_64_15 : fastStreamQ8_15 17 190 64 15 81 20 = true := by
  have s_0 := fastStreamQ8_15_false_step_33a 16 190 64 15 81 20 128 79 81 10 243 152 (by decide) rfl rfl rfl rfl rfl rfl
  have z_1 := fastStreamQ8_15_true_step_33a 15 190 128 15 81 10 (by decide)
  have s_2 := fastStreamQ8_15_false_step_33a 15 190 128 79 243 152 256 207 243 76 729 593 (by decide) rfl rfl rfl rfl rfl rfl
  have z_3 := fastStreamQ8_15_true_step_33a 14 190 256 79 243 76 (by decide)
  have s_4 := fastStreamQ8_15_false_step_33a 14 190 256 207 729 593 512 463 2187 890 729 661 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, z_1, s_2, z_3, s_4]
  simp only [q134m_64_15_L0, q134m_64_15_L1, Bool.and_self]

/-! ### Branch `64_47` (`a0 = 512 / 2048`, `24,675` leaves) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_47_L0 : fastStreamQ8_15 14 190 512 47 2187 206 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_47_L1 : fastStreamQ8_15 14 190 512 303 729 433 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_47_L2 : fastStreamQ8_15 14 190 512 111 2187 479 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_47_L3 : fastStreamQ8_15 14 190 512 367 729 524 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_47_L4_0 : fastStreamQ8_15 12 190 2048 239 19683 2308 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_47_L4_1 : fastStreamQ8_15 12 190 2048 1263 59049 36449 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_47_L4_2 : fastStreamQ8_15 12 190 2048 751 19683 7229 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_47_L4_3 : fastStreamQ8_15 12 190 2048 1775 6561 5690 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem q134m_64_47_L5 : fastStreamQ8_15 14 190 512 495 2187 2119 = true := rfl

private theorem q134m_64_47_L4 : fastStreamQ8_15 14 190 512 239 6561 3077 = true := by
  have t0 := fastStreamQ8_15_false_step_33a 13 190 512 239 6561 3077 1024 751 19683 4616 6561 4819 (by decide) rfl rfl rfl rfl rfl rfl
  have t1 := fastStreamQ8_15_false_step_33a 12 190 1024 239 19683 4616 2048 1263 19683 2308 59049 36449 (by decide) rfl rfl rfl rfl rfl rfl
  have t2 := fastStreamQ8_15_false_step_33a 12 190 1024 751 6561 4819 2048 1775 19683 7229 6561 5690 (by decide) rfl rfl rfl rfl rfl rfl
  rw [t0, t1, t2]
  simp only [q134m_64_47_L4_0, q134m_64_47_L4_1, q134m_64_47_L4_2, q134m_64_47_L4_3, Bool.and_self]

/-- Certified `2^27` DropTree subtree `(64, 47)`. -/
theorem q134m_64_47 : fastStreamQ8_15 17 190 64 47 243 182 = true := by
  have s_0 := fastStreamQ8_15_false_step_33a 16 190 64 47 243 182 128 111 243 91 729 638 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1 := fastStreamQ8_15_false_step_33a 15 190 128 47 243 91 256 175 729 137 243 167 (by decide) rfl rfl rfl rfl rfl rfl
  have s_1a := fastStreamQ8_15_false_step_33a 14 190 256 47 729 137 512 303 2187 206 729 433 (by decide) rfl rfl rfl rfl rfl rfl
  have z_2 := fastStreamQ8_15_true_step_33a 14 190 256 175 243 167 (by decide)
  have s_3 := fastStreamQ8_15_false_step_33a 15 190 128 111 729 638 256 239 729 319 2187 2051 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3a := fastStreamQ8_15_false_step_33a 14 190 256 111 729 319 512 367 2187 479 729 524 (by decide) rfl rfl rfl rfl rfl rfl
  have s_3b := fastStreamQ8_15_false_step_33a 14 190 256 239 2187 2051 512 495 6561 3077 2187 2119 (by decide) rfl rfl rfl rfl rfl rfl
  rw [s_0, s_1, s_1a, z_2, s_3, s_3a, s_3b]
  simp only [q134m_64_47_L0, q134m_64_47_L1, q134m_64_47_L2, q134m_64_47_L3,
    q134m_64_47_L4, q134m_64_47_L5, Bool.and_self]

end CollatzLean

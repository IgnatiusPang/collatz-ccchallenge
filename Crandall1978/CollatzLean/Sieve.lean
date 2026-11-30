import CollatzLean.Structural
import CollatzLean.Cycles
import CollatzLean.Steiner

namespace CollatzLean

/-!
# Phase 10B: Algebraic Mod-32 Descent Sieve & Verification Up to `100,000`

Symbolically eliminates 28 of the 32 residue classes modulo `32` via closed-form descent
identities (`even_drops_in_one`, `mod4_eq_one_drops_in_three`, `mod16_eq_3_drops_in_six`,
`mod32_eq_11_drops_in_eight`, `mod32_eq_23_drops_in_eight`), then verifies the 4 remaining
residues `{7, 15, 27, 31} (mod 32)` up to `100,000` using pure kernel `decide` on the
compressed `shortcutStep` trajectory.

Consequently, every element on any nontrivial Collatz cycle must satisfy `100,001 ≤ iterCollatz j n`
(`nontrivial_cycle_all_ge_100001`).
-/

/-- Symbolic 6-step descent for all `n ≡ 3 (mod 16)`:
    `iterCollatz 6 (16 * q + 3) = 9 * q + 2 < 16 * q + 3`. -/
theorem mod16_eq_3_drops_in_six (q : Nat) :
    iterCollatz 6 (16 * q + 3) = 9 * q + 2 := by
  have h1 : collatzStep (16 * q + 3) = 48 * q + 10 := by
    unfold collatzStep; split <;> omega
  have h2 : collatzStep (48 * q + 10) = 24 * q + 5 := by
    unfold collatzStep; split <;> omega
  have h3 : collatzStep (24 * q + 5) = 72 * q + 16 := by
    unfold collatzStep; split <;> omega
  have h4 : collatzStep (72 * q + 16) = 36 * q + 8 := by
    unfold collatzStep; split <;> omega
  have h5 : collatzStep (36 * q + 8) = 18 * q + 4 := by
    unfold collatzStep; split <;> omega
  have h6 : collatzStep (18 * q + 4) = 9 * q + 2 := by
    unfold collatzStep; split <;> omega
  simp only [iterCollatz, h1, h2, h3, h4, h5, h6]

/-- Symbolic 8-step descent for all `n ≡ 11 (mod 32)`:
    `iterCollatz 8 (32 * q + 11) = 27 * q + 10 < 32 * q + 11`. -/
theorem mod32_eq_11_drops_in_eight (q : Nat) :
    iterCollatz 8 (32 * q + 11) = 27 * q + 10 := by
  have h1 : collatzStep (32 * q + 11) = 96 * q + 34 := by
    unfold collatzStep; split <;> omega
  have h2 : collatzStep (96 * q + 34) = 48 * q + 17 := by
    unfold collatzStep; split <;> omega
  have h3 : collatzStep (48 * q + 17) = 144 * q + 52 := by
    unfold collatzStep; split <;> omega
  have h4 : collatzStep (144 * q + 52) = 72 * q + 26 := by
    unfold collatzStep; split <;> omega
  have h5 : collatzStep (72 * q + 26) = 36 * q + 13 := by
    unfold collatzStep; split <;> omega
  have h6 : collatzStep (36 * q + 13) = 108 * q + 40 := by
    unfold collatzStep; split <;> omega
  have h7 : collatzStep (108 * q + 40) = 54 * q + 20 := by
    unfold collatzStep; split <;> omega
  have h8 : collatzStep (54 * q + 20) = 27 * q + 10 := by
    unfold collatzStep; split <;> omega
  simp only [iterCollatz, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Symbolic 8-step descent for all `n ≡ 23 (mod 32)`:
    `iterCollatz 8 (32 * q + 23) = 27 * q + 20 < 32 * q + 23`. -/
theorem mod32_eq_23_drops_in_eight (q : Nat) :
    iterCollatz 8 (32 * q + 23) = 27 * q + 20 := by
  have h1 : collatzStep (32 * q + 23) = 96 * q + 70 := by
    unfold collatzStep; split <;> omega
  have h2 : collatzStep (96 * q + 70) = 48 * q + 35 := by
    unfold collatzStep; split <;> omega
  have h3 : collatzStep (48 * q + 35) = 144 * q + 106 := by
    unfold collatzStep; split <;> omega
  have h4 : collatzStep (144 * q + 106) = 72 * q + 53 := by
    unfold collatzStep; split <;> omega
  have h5 : collatzStep (72 * q + 53) = 216 * q + 160 := by
    unfold collatzStep; split <;> omega
  have h6 : collatzStep (216 * q + 160) = 108 * q + 80 := by
    unfold collatzStep; split <;> omega
  have h7 : collatzStep (108 * q + 80) = 54 * q + 40 := by
    unfold collatzStep; split <;> omega
  have h8 : collatzStep (54 * q + 40) = 27 * q + 20 := by
    unfold collatzStep; split <;> omega
  simp only [iterCollatz, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Fuel-bounded compressed shortcut stopping-time checker. -/
def dropsShortcut : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, start, cur =>
    let next := shortcutStep cur
    if 1 ≤ next && next < start then true
    else dropsShortcut fuel start next

private theorem dropsShortcut_sound_aux (fuel start cur : Nat)
    (h : dropsShortcut fuel start cur = true) :
    ∃ m, 1 ≤ iterShortcut m cur ∧ iterShortcut m cur < start := by
  induction fuel generalizing cur with
  | zero =>
    simp [dropsShortcut] at h
  | succ fuel ih =>
    simp only [dropsShortcut] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨1, hcond⟩
    · obtain ⟨m, hm1, hm2⟩ := ih (shortcutStep cur) h
      exact ⟨m + 1, hm1, hm2⟩

theorem dropsShortcut_sound (fuel start : Nat)
    (h : dropsShortcut fuel start start = true) :
    ∃ k, 1 ≤ iterCollatz k start ∧ iterCollatz k start < start := by
  obtain ⟨m, hm1, hm2⟩ := dropsShortcut_sound_aux fuel start start h
  obtain ⟨k, hk⟩ := iterShortcut_embeds m start
  exact ⟨k, by rw [hk]; exact hm1, by rw [hk]; exact hm2⟩

/-- Checks all 4 surviving mod-32 residues `{7, 15, 27, 31}` for quotients `q ∈ [loQ, loQ + count)`. -/
def checkMod32QuotRange (fuel loQ : Nat) : Nat → Bool
  | 0 => true
  | count + 1 =>
    let q := loQ + count
    dropsShortcut fuel (32 * q + 7) (32 * q + 7) &&
    dropsShortcut fuel (32 * q + 15) (32 * q + 15) &&
    dropsShortcut fuel (32 * q + 27) (32 * q + 27) &&
    dropsShortcut fuel (32 * q + 31) (32 * q + 31) &&
    checkMod32QuotRange fuel loQ count

theorem checkMod32QuotRange_sound (fuel loQ count q : Nat)
    (h : checkMod32QuotRange fuel loQ count = true)
    (hlo : loQ ≤ q) (hlt : q < loQ + count) :
    (∃ k, 1 ≤ iterCollatz k (32 * q + 7) ∧ iterCollatz k (32 * q + 7) < 32 * q + 7) ∧
    (∃ k, 1 ≤ iterCollatz k (32 * q + 15) ∧ iterCollatz k (32 * q + 15) < 32 * q + 15) ∧
    (∃ k, 1 ≤ iterCollatz k (32 * q + 27) ∧ iterCollatz k (32 * q + 27) < 32 * q + 27) ∧
    (∃ k, 1 ≤ iterCollatz k (32 * q + 31) ∧ iterCollatz k (32 * q + 31) < 32 * q + 31) := by
  induction count with
  | zero => omega
  | succ count ih =>
    simp only [checkMod32QuotRange, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h7, h15⟩, h27⟩, h31⟩, hrest⟩ := h
    rcases Nat.lt_or_ge q (loQ + count) with hlt' | hge'
    · exact ih hrest hlt'
    · have hq : q = loQ + count := by omega
      rw [hq]
      exact ⟨dropsShortcut_sound fuel _ h7, dropsShortcut_sound fuel _ h15,
             dropsShortcut_sound fuel _ h27, dropsShortcut_sound fuel _ h31⟩

set_option maxRecDepth 10000 in
private theorem sieve_chunk_0 : checkMod32QuotRange 250 0 313 = true := by decide

set_option maxRecDepth 10000 in
private theorem sieve_chunk_1 : checkMod32QuotRange 250 313 313 = true := by decide

set_option maxRecDepth 10000 in
private theorem sieve_chunk_2 : checkMod32QuotRange 250 626 313 = true := by decide

set_option maxRecDepth 10000 in
private theorem sieve_chunk_3 : checkMod32QuotRange 250 939 313 = true := by decide

set_option maxRecDepth 10000 in
private theorem sieve_chunk_4 : checkMod32QuotRange 250 1252 313 = true := by decide

set_option maxRecDepth 10000 in
private theorem sieve_chunk_5 : checkMod32QuotRange 250 1565 313 = true := by decide

set_option maxRecDepth 10000 in
private theorem sieve_chunk_6 : checkMod32QuotRange 250 1878 313 = true := by decide

set_option maxRecDepth 10000 in
private theorem sieve_chunk_7 : checkMod32QuotRange 250 2191 313 = true := by decide

set_option maxRecDepth 10000 in
private theorem sieve_chunk_8 : checkMod32QuotRange 250 2504 313 = true := by decide

set_option maxRecDepth 10000 in
private theorem sieve_chunk_9 : checkMod32QuotRange 250 2817 308 = true := by decide

private theorem sieve_all_quots_verified (q : Nat) (hq : q < 3125) :
    (∃ k, 1 ≤ iterCollatz k (32 * q + 7) ∧ iterCollatz k (32 * q + 7) < 32 * q + 7) ∧
    (∃ k, 1 ≤ iterCollatz k (32 * q + 15) ∧ iterCollatz k (32 * q + 15) < 32 * q + 15) ∧
    (∃ k, 1 ≤ iterCollatz k (32 * q + 27) ∧ iterCollatz k (32 * q + 27) < 32 * q + 27) ∧
    (∃ k, 1 ≤ iterCollatz k (32 * q + 31) ∧ iterCollatz k (32 * q + 31) < 32 * q + 31) := by
  by_cases h0 : q < 313
  · exact checkMod32QuotRange_sound 250 0 313 q sieve_chunk_0 (by omega) h0
  · by_cases h1 : q < 626
    · exact checkMod32QuotRange_sound 250 313 313 q sieve_chunk_1 (by omega) h1
    · by_cases h2 : q < 939
      · exact checkMod32QuotRange_sound 250 626 313 q sieve_chunk_2 (by omega) h2
      · by_cases h3 : q < 1252
        · exact checkMod32QuotRange_sound 250 939 313 q sieve_chunk_3 (by omega) h3
        · by_cases h4 : q < 1565
          · exact checkMod32QuotRange_sound 250 1252 313 q sieve_chunk_4 (by omega) h4
          · by_cases h5 : q < 1878
            · exact checkMod32QuotRange_sound 250 1565 313 q sieve_chunk_5 (by omega) h5
            · by_cases h6 : q < 2191
              · exact checkMod32QuotRange_sound 250 1878 313 q sieve_chunk_6 (by omega) h6
              · by_cases h7 : q < 2504
                · exact checkMod32QuotRange_sound 250 2191 313 q sieve_chunk_7 (by omega) h7
                · by_cases h8 : q < 2817
                  · exact checkMod32QuotRange_sound 250 2504 313 q sieve_chunk_8 (by omega) h8
                  · exact checkMod32QuotRange_sound 250 2817 308 q sieve_chunk_9 (by omega) (by omega)

/-- Machine-checked bounded convergence via the Mod-32 Descent Sieve:
    every integer `n ∈ [1, 100,000]` reaches `1` under `iterCollatz`. -/
theorem collatz_verified_up_to_100000 :
    ∀ n, 1 ≤ n → n ≤ 100000 → CollatzReachesOne n := by
  refine stopping_time_implies_bounded 100000 ?_
  intro m hm2 hm100000
  rcases Nat.mod_two_eq_zero_or_one m with hpar | hpar
  · exact ⟨1, iterCollatz_pos 1 m (by omega), even_drops_in_one m hm2 hpar⟩
  · have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases hm4 with hm4_1 | hm4_3
    · refine ⟨3, ?_, mod4_eq_one_drops_in_three m (by omega) hm4_1⟩
      exact iterCollatz_pos 3 m (by omega)
    · have hm16 : m % 16 = 3 ∨ m % 16 = 7 ∨ m % 16 = 11 ∨ m % 16 = 15 := by omega
      rcases hm16 with hm16_3 | hm16_rest
      · refine ⟨6, iterCollatz_pos 6 m (by omega), ?_⟩
        have hdm : m = 16 * (m / 16) + 3 := by omega
        rw [hdm, mod16_eq_3_drops_in_six]
        omega
      · have hq_lt : m / 32 < 3125 := by omega
        obtain ⟨h7, h15, h27, h31⟩ := sieve_all_quots_verified (m / 32) hq_lt
        have hm32 :
            m % 32 = 7 ∨ m % 32 = 11 ∨ m % 32 = 15 ∨ m % 32 = 23 ∨ m % 32 = 27 ∨ m % 32 = 31 := by
          omega
        rcases hm32 with h | h | h | h | h | h
        · have hdm : m = 32 * (m / 32) + 7 := by omega
          rw [hdm]; exact h7
        · refine ⟨8, iterCollatz_pos 8 m (by omega), ?_⟩
          have hdm : m = 32 * (m / 32) + 11 := by omega
          rw [hdm, mod32_eq_11_drops_in_eight]
          omega
        · have hdm : m = 32 * (m / 32) + 15 := by omega
          rw [hdm]; exact h15
        · refine ⟨8, iterCollatz_pos 8 m (by omega), ?_⟩
          have hdm : m = 32 * (m / 32) + 23 := by omega
          rw [hdm, mod32_eq_23_drops_in_eight]
          omega
        · have hdm : m = 32 * (m / 32) + 27 := by omega
          rw [hdm]; exact h27
        · have hdm : m = 32 * (m / 32) + 31 := by omega
          rw [hdm]; exact h31

/-- No starting value `n ∈ [1, 100,000]` can belong to any nontrivial Collatz cycle. -/
theorem no_nontrivial_cycle_up_to_100000 :
    ∀ n p, 1 ≤ n → n ≤ 100000 → 1 ≤ p → iterCollatz p n = n →
      n = 1 ∨ n = 2 ∨ n = 4 := by
  intro n p hn1 hn100000 hp hcyc
  exact periodic_reaches_one_in_trivial_cycle n p hp hcyc
    (collatz_verified_up_to_100000 n hn1 hn100000)

private theorem iterCollatz_cycle_shift (j p n : Nat) (hcyc : iterCollatz p n = n) :
    iterCollatz p (iterCollatz j n) = iterCollatz j n := by
  calc
    iterCollatz p (iterCollatz j n) = iterCollatz (j + p) n := (iterCollatz_add j p n).symm
    _ = iterCollatz (p + j) n := by rw [Nat.add_comm]
    _ = iterCollatz j (iterCollatz p n) := iterCollatz_add p j n
    _ = iterCollatz j n := by rw [hcyc]

/-- Every element visited along any nontrivial Collatz cycle must satisfy `100,001 ≤ iterCollatz j n`. -/
theorem nontrivial_cycle_all_ge_100001 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∀ j, 100001 ≤ iterCollatz j n := by
  intro j
  rcases Nat.lt_or_ge (iterCollatz j n) 100001 with hj_lt | hj_ge
  · exfalso
    have hj_le : iterCollatz j n ≤ 100000 := by omega
    have hj_pos : 1 ≤ iterCollatz j n := iterCollatz_pos j n hn
    have hj_reach : CollatzReachesOne (iterCollatz j n) :=
      collatz_verified_up_to_100000 (iterCollatz j n) hj_pos hj_le
    obtain ⟨k, hk⟩ := hj_reach
    have hreach_n : CollatzReachesOne n := ⟨j + k, by rw [iterCollatz_add]; exact hk⟩
    exact hnontriv (periodic_reaches_one_in_trivial_cycle n p hp hcyc hreach_n)
  · exact hj_ge

end CollatzLean

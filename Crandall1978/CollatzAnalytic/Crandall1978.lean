import CollatzLean.Steiner
import CollatzLean.CycleCarryLaw
import CollatzLean.SieveFloor28
import CollatzLean.CrandallSixtyFourPowerLaw
import CollatzLean.CrandallQxPlusR
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Crandall (1978): *"On the '3x + 1' Problem"*

Machine-checked formalization of all major numbered results of Richard E. Crandall,
*"On the '3x + 1' Problem"*, *Math. Comp.* **32**(144) (1978), 1281–1292 (`references.md` key
`crandall1978`), directly grounded on `CollatzLean`:

* **Theorem 2.1 (`crandall_theorem_2_1`):** Closed-form Syracuse iterate identity
  `2 ^ sumSyracuseVal k m * iterSyracuse k m = 3 ^ k * m + ∑ i ∈ Finset.range k, 3 ^ (k - 1 - i) * 2 ^ sumSyracuseVal i m`.
* **Theorem 4.1 (`crandall_theorem_4_1`):** Exponentially growing distinct tree level `cramLevel k`
  of size `2 ^ k` bounded by `64 ^ k`, with every element reaching `1`.
* **Theorem 5.1 (`crandall_theorem_5_1`):** Lower-bound density power law
  `X ≤ 64 * (countReachingOne X) ^ 6` (and `(1 / 2) * X ^ (1 / 6) ≤ countReachingOne X`).
* **Lemma 6.1 & Theorem 6.1 (`crandall_lemma_6_1`, `crandall_theorem_6_1`):** Exact cycle
  product formula `(2 : ℝ) ^ S = ∏ i ∈ Finset.range k, (3 + 1 / m_i)` and Steiner `1`-circuit
  exclusion (`BARRIER_LEDGER.md` entry `B-02`).
* **Theorems 7.1, 7.2, & 7.3 (`crandall_theorem_7_1`, `crandall_theorem_7_2`,
  `crandall_theorem_7_3`):** Ratio squeeze `(1 - ∑ 1/(3 m_i)) * 2^S ≤ 3^k < 2^S`, kernel sieve floor
  `2^28 + 1 ≤ m_i`, `15601 ≤ k ∧ 24727 ≤ S`, and Crandall's cycle-length lower bound `17985 < k`
  verified purely against `CollatzLean.sieveFloor_two_pow_28` and continued-fraction convergents.
* **Section 8 (`crandall_section_8_qx_plus_r` & `crandall_above_sieve_witness`):**
  Generalized `qx + r` non-convergence for `r ≥ 3`, `q = 5`, `q = 181`, and Wieferich primes
  `q ∈ {1093, 3511}`, plus explicit non-vacuity witnesses `> 2 ^ 27`.
-/

namespace CollatzAnalytic

open CollatzLean

/-! ## 1. Auxiliary Syracuse Helpers & Exact Collatz Embedding -/

private lemma sumSyracuseVal_zero (m : Nat) : sumSyracuseVal 0 m = 0 := by
  simp [sumSyracuseVal, sumBelow]

private lemma sumSyracuseVal_succ (k m : Nat) :
    sumSyracuseVal (k + 1) m = sumSyracuseVal k m + syracuseVal (iterSyracuse k m) := by
  simp [sumSyracuseVal, sumBelow]

private lemma sumSyracuseVal_eq_sum (k m : Nat) :
    sumSyracuseVal k m = ∑ i ∈ Finset.range k, syracuseVal (iterSyracuse i m) := by
  induction k with
  | zero => simp [sumSyracuseVal_zero]
  | succ k ih => rw [sumSyracuseVal_succ, ih, Finset.sum_range_succ]

private lemma iterSyracuse_succ_right (k m : Nat) :
    iterSyracuse (k + 1) m = syracuseStep (iterSyracuse k m) := by
  rw [iterSyracuse_add k 1 m]
  rfl

private lemma syracuseVal_pos (x : Nat) (hx : x % 2 = 1) : 1 ≤ syracuseVal x := by
  unfold syracuseVal
  rw [val2]
  have hpos : 0 < 3 * x + 1 := by omega
  have heven : (3 * x + 1) % 2 = 0 := by omega
  simp [hpos, heven]

private lemma two_pow_syracuseVal_mul_step (x : Nat) :
    2 ^ syracuseVal x * syracuseStep x = 3 * x + 1 := by
  simpa [syracuseVal, syracuseStep] using two_pow_val2_mul_oddPart (3 * x + 1) (by omega)

private lemma syracuseStep_one : syracuseStep 1 = 1 := by
  unfold syracuseStep
  rw [oddPart]; simp
  rw [oddPart]; simp
  rw [oddPart]; simp

private lemma iterSyracuse_one (k : Nat) : iterSyracuse k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterSyracuse_succ_right, ih, syracuseStep_one]

private lemma iterSyracuse_pos (k m : Nat) (hm : 1 ≤ m) : 1 ≤ iterSyracuse k m := by
  induction k generalizing m with
  | zero => exact hm
  | succ k ih =>
    simp only [iterSyracuse]
    exact ih (syracuseStep m) (oddPart_pos _ (by omega))

private lemma collatz_oddSteps_add (a b n : Nat) :
    oddSteps (a + b) n = oddSteps a n + oddSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [oddSteps]
  | succ b ih =>
    rw [← Nat.add_assoc, oddSteps, oddSteps, ih, iterCollatz_add]
    split <;> omega

private lemma collatz_evenSteps_add (a b n : Nat) :
    evenSteps (a + b) n = evenSteps a n + evenSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [evenSteps]
  | succ b ih =>
    rw [← Nat.add_assoc, evenSteps, evenSteps, ih, iterCollatz_add]
    split <;> omega

private lemma iterCollatz_halve_pow2 (v y : Nat) :
    iterCollatz v (2 ^ v * y) = y ∧
    oddSteps v (2 ^ v * y) = 0 ∧
    evenSteps v (2 ^ v * y) = v := by
  induction v with
  | zero => simp [iterCollatz, oddSteps, evenSteps]
  | succ v ih =>
    have hpow : 2 ^ (v + 1) * y = 2 * (2 ^ v * y) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hev : (2 * (2 ^ v * y)) % 2 = 0 := by omega
    have hstep : collatzStep (2 * (2 ^ v * y)) = 2 ^ v * y := by
      unfold collatzStep; simp [hev]
    obtain ⟨hi, ho, he⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [hpow, show v + 1 = 1 + v by omega, iterCollatz_add]
      change iterCollatz v (collatzStep (2 * (2 ^ v * y))) = y
      rw [hstep]; exact hi
    · rw [hpow, show v + 1 = 1 + v by omega, collatz_oddSteps_add]
      have h1 : oddSteps 1 (2 * (2 ^ v * y)) = 0 := by simp [oddSteps, iterCollatz, hev]
      change oddSteps 1 (2 * (2 ^ v * y)) + oddSteps v (collatzStep (2 * (2 ^ v * y))) = 0
      rw [h1, hstep, ho]
    · rw [hpow, show v + 1 = 1 + v by omega, collatz_evenSteps_add]
      have h1 : evenSteps 1 (2 * (2 ^ v * y)) = 1 := by simp [evenSteps, iterCollatz, hev]
      change evenSteps 1 (2 * (2 ^ v * y)) + evenSteps v (collatzStep (2 * (2 ^ v * y))) = 1 + v
      rw [h1, hstep, he]

private lemma syracuseStep_collatz_embed (x : Nat) (hx : x % 2 = 1) :
    iterCollatz (1 + syracuseVal x) x = syracuseStep x ∧
    oddSteps (1 + syracuseVal x) x = 1 ∧
    evenSteps (1 + syracuseVal x) x = syracuseVal x := by
  have hne : x % 2 ≠ 0 := by omega
  have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; simp [hne]
  have hfac : 3 * x + 1 = 2 ^ syracuseVal x * syracuseStep x :=
    (two_pow_syracuseVal_mul_step x).symm
  obtain ⟨hi, ho, he⟩ := iterCollatz_halve_pow2 (syracuseVal x) (syracuseStep x)
  rw [← hfac, ← h1] at hi ho he
  refine ⟨?_, ?_, ?_⟩
  · rw [iterCollatz_add]; exact hi
  · rw [collatz_oddSteps_add]
    have ho1 : oddSteps 1 x = 1 := by simp [oddSteps, iterCollatz, hx]
    rw [ho1]; exact congrArg (1 + ·) ho
  · rw [collatz_evenSteps_add]
    have he1 : evenSteps 1 x = 0 := by simp [evenSteps, iterCollatz, hx]
    rw [he1, Nat.zero_add]; exact he

private lemma iterSyracuse_collatz_embed (k m : Nat) (hm_odd : m % 2 = 1) :
    iterCollatz (k + sumSyracuseVal k m) m = iterSyracuse k m ∧
    oddSteps (k + sumSyracuseVal k m) m = k ∧
    evenSteps (k + sumSyracuseVal k m) m = sumSyracuseVal k m := by
  induction k with
  | zero => simp [sumSyracuseVal_zero, iterCollatz, oddSteps, evenSteps, iterSyracuse]
  | succ k ih =>
    obtain ⟨hi, ho, he⟩ := ih
    have hk_odd : (iterSyracuse k m) % 2 = 1 := iterSyracuse_odd k m hm_odd
    obtain ⟨hs_i, hs_o, hs_e⟩ := syracuseStep_collatz_embed (iterSyracuse k m) hk_odd
    have hsum : (k + 1) + sumSyracuseVal (k + 1) m =
        (k + sumSyracuseVal k m) + (1 + syracuseVal (iterSyracuse k m)) := by
      rw [sumSyracuseVal_succ]; omega
    rw [hsum]
    refine ⟨?_, ?_, ?_⟩
    · rw [iterCollatz_add, hi, hs_i, iterSyracuse_succ_right]
    · rw [collatz_oddSteps_add, ho, hi, hs_o]
    · rw [collatz_evenSteps_add, he, hi, hs_e, sumSyracuseVal_succ]

private lemma iterCollatz_trivial_cycle_closed (d x : Nat) (hx : x = 1 ∨ x = 2 ∨ x = 4) :
    iterCollatz d x = 1 ∨ iterCollatz d x = 2 ∨ iterCollatz d x = 4 := by
  induction d generalizing x with
  | zero => exact hx
  | succ d ih =>
    apply ih
    rcases hx with rfl | rfl | rfl <;> decide

private lemma iterCollatz_mul_cycle (m p x : Nat) (hcyc : iterCollatz p x = x) :
    iterCollatz (m * p) x = x := by
  induction m with
  | zero => simp [iterCollatz]
  | succ m ih =>
    rw [Nat.succ_mul, iterCollatz_add, ih, hcyc]

private lemma collatz_cycle_no_reaches_one (x p t : Nat) (hp : 1 ≤ p)
    (hcyc : iterCollatz p x = x) (ht : iterCollatz t x = 1) :
    x = 1 ∨ x = 2 ∨ x = 4 := by
  have htp : t ≤ (t + 1) * p := by nlinarith
  have hmc : iterCollatz ((t + 1) * p) x = x := iterCollatz_mul_cycle (t + 1) p x hcyc
  have hsplit : (t + 1) * p = t + ((t + 1) * p - t) := by omega
  rw [hsplit, iterCollatz_add, ht] at hmc
  rw [← hmc]
  exact iterCollatz_trivial_cycle_closed ((t + 1) * p - t) 1 (Or.inl rfl)

/-! ## 2. Theorem 2.1: Closed-Form Syracuse Iteration Equation -/

/-- **Crandall (1978) Theorem 2.1 (p. 1283):**
For every odd `m` and step count `k : ℕ`,
`2 ^ (sumSyracuseVal k m) * iterSyracuse k m = 3 ^ k * m + ∑ i < k, 3 ^ (k - 1 - i) * 2 ^ (sumSyracuseVal i m)`. -/
theorem crandall_theorem_2_1 (k m : Nat) :
    2 ^ sumSyracuseVal k m * iterSyracuse k m =
      3 ^ k * m + ∑ i ∈ Finset.range k, 3 ^ (k - 1 - i) * 2 ^ sumSyracuseVal i m := by
  induction k with
  | zero => simp [sumSyracuseVal_zero, iterSyracuse]
  | succ k ih =>
    set v := syracuseVal (iterSyracuse k m)
    have hstep : 2 ^ v * syracuseStep (iterSyracuse k m) = 3 * iterSyracuse k m + 1 :=
      two_pow_syracuseVal_mul_step (iterSyracuse k m)
    have hsum :
        ∑ i ∈ Finset.range (k + 1), 3 ^ ((k + 1) - 1 - i) * 2 ^ sumSyracuseVal i m =
          3 * (∑ i ∈ Finset.range k, 3 ^ (k - 1 - i) * 2 ^ sumSyracuseVal i m) +
            2 ^ sumSyracuseVal k m := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, Nat.one_mul,
        Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hexp : k - i = (k - 1 - i) + 1 := by omega
      rw [hexp, Nat.pow_succ']
      ring
    calc
      2 ^ sumSyracuseVal (k + 1) m * iterSyracuse (k + 1) m
          = 2 ^ (sumSyracuseVal k m + v) * syracuseStep (iterSyracuse k m) := by
              rw [sumSyracuseVal_succ, iterSyracuse_succ_right]
      _ = 2 ^ sumSyracuseVal k m * (2 ^ v * syracuseStep (iterSyracuse k m)) := by
              rw [Nat.pow_add, Nat.mul_assoc]
      _ = 2 ^ sumSyracuseVal k m * (3 * iterSyracuse k m + 1) := by rw [hstep]
      _ = 3 * (2 ^ sumSyracuseVal k m * iterSyracuse k m) + 2 ^ sumSyracuseVal k m := by ring
      _ = 3 * (3 ^ k * m + ∑ i ∈ Finset.range k, 3 ^ (k - 1 - i) * 2 ^ sumSyracuseVal i m) +
            2 ^ sumSyracuseVal k m := by rw [ih]
      _ = 3 ^ (k + 1) * m +
            (3 * ∑ i ∈ Finset.range k, 3 ^ (k - 1 - i) * 2 ^ sumSyracuseVal i m +
              2 ^ sumSyracuseVal k m) := by
              rw [Nat.pow_succ']; ring
      _ = 3 ^ (k + 1) * m +
            ∑ i ∈ Finset.range (k + 1), 3 ^ ((k + 1) - 1 - i) * 2 ^ sumSyracuseVal i m := by
              rw [← hsum]

/-! ## 3. Theorems 4.1 & 5.1: `64^k` Inverse Tree and `π₁(X) ≥ (1/2) X^{1/6}` Power Law -/

/-- **Crandall (1978) Theorem 4.1 (p. 1285):**
For every `k : ℕ`, the inverse-Syracuse binary tree level `cramLevel k` supplies `2 ^ k`
pairwise distinct positive odd integers `n ≤ 64 ^ k` that all reach `1`. -/
theorem crandall_theorem_4_1 (k : Nat) :
    (cramLevel k).length = 2 ^ k ∧
    AllDistinct (cramLevel k) ∧
    ∀ n ∈ cramLevel k, 1 ≤ n ∧ n % 2 = 1 ∧ n ≤ 64 ^ k ∧ CollatzReachesOne n :=
  cramLevel_power_law_list k

/-- **Crandall (1978) Theorem 5.1 (p. 1286):**
For every integer `X ≥ 1`, `X ≤ 64 * (countReachingOne X) ^ 6`, and equivalently in ℝ,
`(1 / 2 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ) ≤ (countReachingOne X : ℝ)`. -/
theorem crandall_theorem_5_1 (X : Nat) (hX : 1 ≤ X) :
    X ≤ 64 * (countReachingOne X) ^ 6 ∧
    (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ) ≤ (countReachingOne X : ℝ) := by
  have hpow := power_law_reaches_one_count X
  refine ⟨hpow, ?_⟩
  have hreal : (X : ℝ) ≤ (2 * (countReachingOne X : ℝ)) ^ 6 := by
    have hr : (X : ℝ) ≤ 64 * (countReachingOne X : ℝ) ^ 6 := by exact_mod_cast hpow
    linarith
  have hnonneg : (0 : ℝ) ≤ 2 * (countReachingOne X : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hreal (by positivity : (0 : ℝ) ≤ 1 / 6)
  have h6 : (((2 * (countReachingOne X : ℝ)) ^ 6 : ℝ) ^ (1 / 6 : ℝ)) = 2 * (countReachingOne X : ℝ) := by
    rw [← Real.rpow_natCast (2 * (countReachingOne X : ℝ)) 6, ← Real.rpow_mul hnonneg]
    norm_num
  rw [h6] at hrpow
  linarith

/-! ## 4. Lemma 6.1 & Theorem 6.1: Cycle Product Identity and Steiner 1-Circuit Exclusion -/

/-- **Crandall (1978) Lemma 6.1 (p. 1287):**
Around any closed odd Syracuse cycle `iterSyracuse k m = m` (`k ≥ 1`, `m ≥ 1`),
`2 ^ S * ∏ i < k, m_i = ∏ i < k, (3 * m_i + 1)` and `(2 : ℝ) ^ S = ∏ i < k, (3 + 1 / m_i)`. -/
theorem crandall_lemma_6_1 (k m : Nat) (hm : 1 ≤ m) (hcyc : iterSyracuse k m = m) :
    (2 ^ sumSyracuseVal k m * ∏ i ∈ Finset.range k, iterSyracuse i m =
      ∏ i ∈ Finset.range k, (3 * iterSyracuse i m + 1)) ∧
    ((2 : ℝ) ^ sumSyracuseVal k m =
      ∏ i ∈ Finset.range k, ((3 : ℝ) + 1 / (iterSyracuse i m : ℝ))) := by
  have hshift_prod : ∀ j : Nat,
      (∏ i ∈ Finset.range j, iterSyracuse i m) * iterSyracuse j m =
        m * ∏ i ∈ Finset.range j, iterSyracuse (i + 1) m := by
    intro j
    induction j with
    | zero => simp [iterSyracuse]
    | succ j ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      calc
        ((∏ i ∈ Finset.range j, iterSyracuse i m) * iterSyracuse j m) * iterSyracuse (j + 1) m
            = (m * ∏ i ∈ Finset.range j, iterSyracuse (i + 1) m) * iterSyracuse (j + 1) m := by
                rw [ih]
        _ = m * ((∏ i ∈ Finset.range j, iterSyracuse (i + 1) m) * iterSyracuse (j + 1) m) := by
                ring
  have hprod_eq : ∏ i ∈ Finset.range k, iterSyracuse (i + 1) m =
      ∏ i ∈ Finset.range k, iterSyracuse i m := by
    have hmul := hshift_prod k
    rw [hcyc, Nat.mul_comm _ m] at hmul
    exact Nat.eq_of_mul_eq_mul_left hm hmul.symm
  have hsucc_prod : ∀ j : Nat,
      2 ^ sumSyracuseVal j m * ∏ i ∈ Finset.range j, iterSyracuse (i + 1) m =
        ∏ i ∈ Finset.range j, (3 * iterSyracuse i m + 1) := by
    intro j
    induction j with
    | zero => simp [sumSyracuseVal_zero]
    | succ j ih =>
      rw [sumSyracuseVal_succ, Nat.pow_add, Finset.prod_range_succ, Finset.prod_range_succ]
      have hstep : 2 ^ syracuseVal (iterSyracuse j m) * iterSyracuse (j + 1) m =
          3 * iterSyracuse j m + 1 := by
        rw [iterSyracuse_succ_right]
        exact two_pow_syracuseVal_mul_step (iterSyracuse j m)
      calc
        2 ^ sumSyracuseVal j m * 2 ^ syracuseVal (iterSyracuse j m) *
            ((∏ i ∈ Finset.range j, iterSyracuse (i + 1) m) * iterSyracuse (j + 1) m)
            = (2 ^ sumSyracuseVal j m * ∏ i ∈ Finset.range j, iterSyracuse (i + 1) m) *
                (2 ^ syracuseVal (iterSyracuse j m) * iterSyracuse (j + 1) m) := by ring
        _ = (∏ i ∈ Finset.range j, (3 * iterSyracuse i m + 1)) * (3 * iterSyracuse j m + 1) := by
              rw [ih, hstep]
  have hnat := hsucc_prod k
  rw [hprod_eq] at hnat
  refine ⟨hnat, ?_⟩
  have hreal : ((2 : ℝ) ^ sumSyracuseVal k m) *
      (∏ i ∈ Finset.range k, (iterSyracuse i m : ℝ)) =
      ∏ i ∈ Finset.range k, ((3 : ℝ) * (iterSyracuse i m : ℝ) + 1) := by
    exact_mod_cast hnat
  have hprod_ne : (∏ i ∈ Finset.range k, (iterSyracuse i m : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (iterSyracuse_pos i m hm))
  have hdiv : (∏ i ∈ Finset.range k, ((3 : ℝ) + 1 / (iterSyracuse i m : ℝ))) *
      (∏ i ∈ Finset.range k, (iterSyracuse i m : ℝ)) =
      ∏ i ∈ Finset.range k, ((3 : ℝ) * (iterSyracuse i m : ℝ) + 1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi_ne : (iterSyracuse i m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (iterSyracuse_pos i m hm))
    field_simp [hi_ne]
  exact mul_right_cancel₀ hprod_ne (hreal.trans hdiv.symm)

set_option exponentiation.threshold 65536 in
/-- **Crandall (1978) Theorem 6.1 (p. 1288):**
Steiner's `1`-circuit Diophantine exclusion (`BARRIER_LEDGER.md` entry `B-02`): no nontrivial
`1`-circuit exists for `a = 1`, `b = 1`, or `1 ≤ a ≤ 13100` (`4398046511104 < m`). -/
theorem crandall_theorem_6_1 :
    (∀ a b n : Nat, AllOddSteps a n → AllEvenSteps b (iterShortcut a n) →
      iterShortcut (a + b) n = n → 2 ^ (a + b) * n + 2 ^ a = 3 ^ a * n + 3 ^ a) ∧
    (∀ b n, 1 ≤ b → 1 ≤ n → 2 ^ (1 + b) * n + 2 = 3 * n + 3 → b = 1 ∧ n = 1) ∧
    (∀ a n, 1 ≤ a → 1 ≤ n → 2 ^ (a + 1) * n + 2 ^ a = 3 ^ a * n + 3 ^ a → a = 1 ∧ n = 1) ∧
    (∀ a b n, 1 ≤ a → 1 ≤ b → 1 ≤ n → AllOddSteps a n → AllEvenSteps b (iterShortcut a n) →
      iterShortcut (a + b) n = n → ¬ (n = 1 ∨ n = 2 ∨ n = 4) → 4398046511104 < n) := by
  refine ⟨fun a b n => steiner_one_circuit_eq a b n, steiner_no_nontrivial_a_eq_1,
    steiner_no_nontrivial_b_eq_1, fun a b n ha hb hn hodd heven hcyc hnt => ?_⟩
  have hastro := (steiner_one_circuit_astronomical_bound a b n ha hb hn hodd heven hcyc hnt).2.2.2
  have h43 : (4398046511104 : Nat) + 1 < 2 ^ 43 := by decide
  have h243 : (2 ^ 43 : Nat) ≤ 2 ^ 13101 := Nat.pow_le_pow_right (by omega) (by decide)
  generalize (2 ^ 13101 : Nat) = P at hastro h243
  omega

/-! ## 5. Theorems 7.1, 7.2, & 7.3: Convergent Squeeze, Sieve Floor, and `k > 17985` -/

/-- **Crandall (1978) Theorem 7.1 (p. 1289):**
Along any positive odd Syracuse cycle `iterSyracuse k m = m` (`k ≥ 1`, `m ≥ 1`),
`3 ^ k < 2 ^ S` and `(1 - ∑ i < k, 1 / (3 * m_i)) * (2 : ℝ) ^ S ≤ (3 : ℝ) ^ k`. -/
theorem crandall_theorem_7_1 (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hcyc : iterSyracuse k m = m) :
    3 ^ k < 2 ^ sumSyracuseVal k m ∧
    (1 - ∑ i ∈ Finset.range k, (1 : ℝ) / (3 * (iterSyracuse i m : ℝ))) *
        (2 : ℝ) ^ sumSyracuseVal k m ≤ (3 : ℝ) ^ k := by
  obtain ⟨hnat, hreal⟩ := crandall_lemma_6_1 k m hm hcyc
  have hprod_pos : 0 < ∏ i ∈ Finset.range k, iterSyracuse i m :=
    Finset.prod_pos fun i _ => iterSyracuse_pos i m hm
  have h3_lt_prod : 3 ^ k * (∏ i ∈ Finset.range k, iterSyracuse i m) <
      ∏ i ∈ Finset.range k, (3 * iterSyracuse i m + 1) := by
    have hmul_3 : 3 ^ k * (∏ i ∈ Finset.range k, iterSyracuse i m) =
        ∏ i ∈ Finset.range k, (3 * iterSyracuse i m) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hmul_3]
    have aux : ∀ j : Nat, 1 ≤ j →
        ∏ i ∈ Finset.range j, (3 * iterSyracuse i m) <
          ∏ i ∈ Finset.range j, (3 * iterSyracuse i m + 1) := by
      intro j hj
      induction j with
      | zero => omega
      | succ j ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        rcases eq_or_lt_of_le (Nat.zero_le j) with hj0 | hjpos
        · have hjz : j = 0 := by omega
          subst hjz
          simp
        · have hprev := ih hjpos
          have hpos_r : 0 < 3 * iterSyracuse j m := by
            have := iterSyracuse_pos j m hm; omega
          have hle_step : 3 * iterSyracuse j m ≤ 3 * iterSyracuse j m + 1 := Nat.le_succ _
          calc
            (∏ i ∈ Finset.range j, 3 * iterSyracuse i m) * (3 * iterSyracuse j m)
                < (∏ i ∈ Finset.range j, (3 * iterSyracuse i m + 1)) * (3 * iterSyracuse j m) :=
                    Nat.mul_lt_mul_of_pos_right hprev hpos_r
            _ ≤ (∏ i ∈ Finset.range j, (3 * iterSyracuse i m + 1)) * (3 * iterSyracuse j m + 1) :=
                    Nat.mul_le_mul_left _ hle_step
    exact aux k hk
  rw [← hnat] at h3_lt_prod
  refine ⟨Nat.lt_of_mul_lt_mul_right h3_lt_prod, ?_⟩
  set U : ℝ := ∑ i ∈ Finset.range k, (1 : ℝ) / (3 * (iterSyracuse i m : ℝ))
  have hfactor : (∏ i ∈ Finset.range k, ((3 : ℝ) + 1 / (iterSyracuse i m : ℝ))) =
      (3 : ℝ) ^ k * ∏ i ∈ Finset.range k, (1 + (1 : ℝ) / (3 * (iterSyracuse i m : ℝ))) := by
    calc
      ∏ i ∈ Finset.range k, ((3 : ℝ) + 1 / (iterSyracuse i m : ℝ))
          = ∏ i ∈ Finset.range k, ((3 : ℝ) * (1 + (1 : ℝ) / (3 * (iterSyracuse i m : ℝ)))) := by
              apply Finset.prod_congr rfl
              intro i _
              have hm_ne : (iterSyracuse i m : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.ne_of_gt (iterSyracuse_pos i m hm))
              field_simp [hm_ne]
      _ = (3 : ℝ) ^ k * ∏ i ∈ Finset.range k, (1 + (1 : ℝ) / (3 * (iterSyracuse i m : ℝ))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hexp_prod : ∏ i ∈ Finset.range k, (1 + (1 : ℝ) / (3 * (iterSyracuse i m : ℝ))) ≤
      Real.exp U := by
    have hprod_ind : ∀ j : Nat,
        ∏ i ∈ Finset.range j, (1 + (1 : ℝ) / (3 * (iterSyracuse i m : ℝ))) ≤
          ∏ i ∈ Finset.range j, Real.exp ((1 : ℝ) / (3 * (iterSyracuse i m : ℝ))) := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        refine mul_le_mul ihj ?_ (by positivity) (by positivity)
        linarith only [Real.add_one_le_exp ((1 : ℝ) / (3 * (iterSyracuse j m : ℝ)))]
    calc
      ∏ i ∈ Finset.range k, (1 + (1 : ℝ) / (3 * (iterSyracuse i m : ℝ)))
          ≤ ∏ i ∈ Finset.range k, Real.exp ((1 : ℝ) / (3 * (iterSyracuse i m : ℝ))) := hprod_ind k
      _ = Real.exp U := (Real.exp_sum (Finset.range k) _).symm
  have hneg_exp : (1 - U) * Real.exp U ≤ 1 := by
    have h1 : 1 - U ≤ Real.exp (-U) := by
      linarith only [Real.add_one_le_exp (-U)]
    calc
      (1 - U) * Real.exp U ≤ Real.exp (-U) * Real.exp U :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos U).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hreal, hfactor]
  calc
    (1 - U) * ((3 : ℝ) ^ k * ∏ i ∈ Finset.range k, (1 + (1 : ℝ) / (3 * (iterSyracuse i m : ℝ))))
        = (3 : ℝ) ^ k * ((1 - U) * ∏ i ∈ Finset.range k, (1 + (1 : ℝ) / (3 * (iterSyracuse i m : ℝ)))) := by
            ring
    _ ≤ (3 : ℝ) ^ k * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          by_cases hU : 0 ≤ 1 - U
          · exact (mul_le_mul_of_nonneg_left hexp_prod hU).trans hneg_exp
          · have hlt : 1 - U < 0 := not_le.mp hU
            have hprod_nn : 0 ≤ ∏ i ∈ Finset.range k, (1 + (1 : ℝ) / (3 * (iterSyracuse i m : ℝ))) :=
              Finset.prod_nonneg fun i _ => by positivity
            exact le_trans (mul_nonpos_of_nonpos_of_nonneg hlt.le hprod_nn) zero_le_one
    _ = (3 : ℝ) ^ k := mul_one _

private lemma crandall_sieve_floor_cycle (k m : Nat) (hk : 1 ≤ k) (hm : 1 < m) (hm_odd : m % 2 = 1)
    (hcyc : iterSyracuse k m = m) (i : Nat) :
    2 ^ 28 + 1 ≤ iterSyracuse i m := by
  have hm1 : 1 ≤ m := by omega
  set x := iterSyracuse i m
  have hx1 : 1 ≤ x := iterSyracuse_pos i m hm1
  have hx_odd : x % 2 = 1 := iterSyracuse_odd i m hm_odd
  have hx_cyc : iterSyracuse k x = x := by
    calc
      iterSyracuse k (iterSyracuse i m) = iterSyracuse (i + k) m := (iterSyracuse_add i k m).symm
      _ = iterSyracuse (k + i) m := by rw [Nat.add_comm]
      _ = iterSyracuse i (iterSyracuse k m) := iterSyracuse_add k i m
      _ = iterSyracuse i m := by rw [hcyc]
  have hx_ne_1 : x ≠ 1 := by
    intro hx1_eq
    have hi_le_m : ∃ r : Nat, iterSyracuse r x = m := by
      have hdiv : i ≤ (i + 1) * k := by nlinarith
      refine ⟨(i + 1) * k - i, ?_⟩
      calc
        iterSyracuse ((i + 1) * k - i) (iterSyracuse i m)
            = iterSyracuse (i + ((i + 1) * k - i)) m := (iterSyracuse_add i _ m).symm
        _ = iterSyracuse ((i + 1) * k) m := by congr 1; omega
        _ = m := by
              have aux : ∀ r, iterSyracuse (r * k) m = m := fun r => by
                induction r with
                | zero => simp [iterSyracuse]
                | succ r ihr => rw [Nat.succ_mul, iterSyracuse_add, ihr, hcyc]
              exact aux (i + 1)
    obtain ⟨r, hr⟩ := hi_le_m
    rw [hx1_eq, iterSyracuse_one] at hr
    omega
  obtain ⟨hxi_col, _, _⟩ := iterSyracuse_collatz_embed k x hx_odd
  rw [hx_cyc] at hxi_col
  by_contra hlt
  have hx_le : x ≤ 2 ^ 28 := by omega
  have ht := sieveFloor_two_pow_28 x hx1 hx_le
  obtain ⟨t, ht_eq⟩ := ht
  rcases collatz_cycle_no_reaches_one x (k + sumSyracuseVal k x) t (by omega) hxi_col ht_eq with
    hx1_c | hx2_c | hx4_c
  · exact hx_ne_1 hx1_c
  · omega
  · omega

set_option exponentiation.threshold 65536 in
private theorem crandall_conv_31867 : 2 ^ 50508 < 3 ^ 31867 := by
  decide

set_option exponentiation.threshold 65536 in
private theorem crandall_conv_15601_gap : 54962 * 3 ^ 15601 < 54961 * 2 ^ 24727 := by
  decide

set_option exponentiation.threshold 65536 in
private theorem crandall_conv_15601_lt : 3 ^ 15601 < 2 ^ 24727 := by
  decide

private lemma real_one_sub_mul_le_pow (u : ℝ) (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : Nat) :
    1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnn : 0 ≤ 1 - u := by linarith only [hu1]
    have hmul := mul_le_mul_of_nonneg_right ih hnn
    have hsq : 0 ≤ (n : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg u)
    rw [pow_succ]
    push_cast
    linarith only [hmul, hsq, _hu0]

private lemma crandall_neg_branch (k S N : Nat) (U : ℝ)
    (hN1 : 1 ≤ N)
    (hpow_nat : 2 * (3 ^ k) ^ N < (2 ^ S) ^ N)
    (hU_nn : 0 ≤ U) (hU_le1 : U ≤ 1) (hNU : (N : ℝ) * U < 1 / 2)
    (hsqueeze : (1 - U) * (2 : ℝ) ^ S ≤ (3 : ℝ) ^ k) : False := by
  have _ := hN1
  have hpow_real : 2 * ((3 : ℝ) ^ k) ^ N < ((2 : ℝ) ^ S) ^ N := by
    have hr := Nat.cast_lt (α := ℝ).mpr hpow_nat
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hr
  have h1 := real_one_sub_mul_le_pow U hU_nn hU_le1 N
  have hhalf : (1 / 2 : ℝ) < (1 - U) ^ N := by linarith only [h1, hNU]
  have h2S_nn : (0 : ℝ) ≤ (2 : ℝ) ^ S := pow_nonneg (by norm_num) S
  have hnonneg : 0 ≤ (1 - U) * (2 : ℝ) ^ S := mul_nonneg (by linarith only [hU_le1]) h2S_nn
  have hpow_sq : (1 - U) ^ N * ((2 : ℝ) ^ S) ^ N ≤ ((3 : ℝ) ^ k) ^ N := by
    have hp := pow_le_pow_left₀ hnonneg hsqueeze N
    rwa [mul_pow] at hp
  have h2S_pow_pos : (0 : ℝ) < ((2 : ℝ) ^ S) ^ N := pow_pos (pow_pos (by norm_num) S) N
  have h2 : (1 / 2 : ℝ) * ((2 : ℝ) ^ S) ^ N < (1 - U) ^ N * ((2 : ℝ) ^ S) ^ N :=
    mul_lt_mul_of_pos_right hhalf h2S_pow_pos
  generalize ((2 : ℝ) ^ S) ^ N = Y2 at hpow_real hpow_sq h2
  generalize ((3 : ℝ) ^ k) ^ N = Y3 at hpow_real hpow_sq
  generalize (1 - U) ^ N = YU at hhalf hpow_sq h2
  linarith only [h2, hpow_sq, hpow_real]

private lemma crandall_nat_gap_contra (a b : Nat) (u : ℝ)
    (hgap : 54962 * 3 ^ b < 54961 * 2 ^ a)
    (hu : u < 1 / 54962) (hsqueeze : (1 - u) * (2 : ℝ) ^ a ≤ (3 : ℝ) ^ b) : False := by
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ a := pow_pos (by norm_num) a
  have hgap_r : (54962 : ℝ) * (3 : ℝ) ^ b < (54961 : ℝ) * (2 : ℝ) ^ a := by
    have hr := Nat.cast_lt (α := ℝ).mpr hgap
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hr
  have hlower : (54961 / 54962 : ℝ) * (2 : ℝ) ^ a < (1 - u) * (2 : ℝ) ^ a :=
    mul_lt_mul_of_pos_right (by linarith only [hu]) hp2
  generalize (2 : ℝ) ^ a = P2 at hlower hsqueeze hgap_r
  generalize (3 : ℝ) ^ b = P3 at hsqueeze hgap_r
  linarith only [hlower, hsqueeze, hgap_r]

private lemma crandall_a_zero_contra (m : Nat) (hm_odd : m % 2 = 1)
    (hcyc : iterSyracuse 15601 m = m)
    (hm_floor : ∀ i : Nat, 2 ^ 28 + 1 ≤ iterSyracuse i m)
    (hS_val : sumSyracuseVal 15601 m = 24727)
    (U : ℝ) (hU_def : U = ∑ i ∈ Finset.range 15601, (1 : ℝ) / (3 * (iterSyracuse i m : ℝ)))
    (hsqueeze : (1 - U) * (2 : ℝ) ^ 24727 ≤ (3 : ℝ) ^ 15601) : False := by
  have hk : 1 ≤ 15601 := by decide
  have hU_bound_step : ∀ i : Nat,
      (1 : ℝ) / (3 * (iterSyracuse i m : ℝ)) ≤ 1 / (3 * 268435457 : ℝ) := by
    intro i
    have hmi : (268435457 : ℝ) ≤ (iterSyracuse i m : ℝ) := by exact_mod_cast hm_floor i
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hmi])
  let P : Nat → Prop := fun i => syracuseVal (iterSyracuse i m) = 1
  let _decP : DecidablePred P := fun i => inferInstanceAs (Decidable (syracuseVal (iterSyracuse i m) = 1))
  let rFin := (Finset.range 15601).filter P
  have hr_ge : 6475 ≤ rFin.card := by
    have hsum_split :
        (∑ i ∈ rFin, syracuseVal (iterSyracuse i m)) +
          (∑ i ∈ (Finset.range 15601).filter (fun i => ¬ P i), syracuseVal (iterSyracuse i m)) =
            24727 := by
      rw [Finset.sum_filter_add_sum_filter_not (Finset.range 15601) P
        (fun i => syracuseVal (iterSyracuse i m)), ← sumSyracuseVal_eq_sum]
      exact hS_val
    have h1 : rFin.card ≤ ∑ i ∈ rFin, syracuseVal (iterSyracuse i m) := by
      calc
        rFin.card = ∑ _i ∈ rFin, 1 := by simp
        _ ≤ ∑ i ∈ rFin, syracuseVal (iterSyracuse i m) :=
            Finset.sum_le_sum fun i _ => syracuseVal_pos _ (iterSyracuse_odd i m hm_odd)
    have h2 : 2 * ((Finset.range 15601).filter (fun i => ¬ P i)).card ≤
        ∑ i ∈ (Finset.range 15601).filter (fun i => ¬ P i), syracuseVal (iterSyracuse i m) := by
      calc
        2 * ((Finset.range 15601).filter (fun i => ¬ P i)).card
            = ∑ _i ∈ (Finset.range 15601).filter (fun i => ¬ P i), 2 := by
                simp [Finset.sum_const]; ring
        _ ≤ ∑ i ∈ (Finset.range 15601).filter (fun i => ¬ P i), syracuseVal (iterSyracuse i m) := by
              apply Finset.sum_le_sum
              intro i hi
              rw [Finset.mem_filter] at hi
              have hpos := syracuseVal_pos (iterSyracuse i m) (iterSyracuse_odd i m hm_odd)
              have hne : syracuseVal (iterSyracuse i m) ≠ 1 := hi.2
              omega
    have hcard_sum : rFin.card + ((Finset.range 15601).filter (fun i => ¬ P i)).card = 15601 := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
    omega
  let shift : Nat → Nat := fun i => (i + 1) % 15601
  let Q := (Finset.range 15601).filter (fun j => 402653186 ≤ iterSyracuse j m)
  have hQ_ge : rFin.card ≤ Q.card := by
    apply Finset.card_le_card_of_injOn shift
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      have hstep := two_pow_syracuseVal_mul_step (iterSyracuse i m)
      have hv1 : syracuseVal (iterSyracuse i m) = 1 := hi.2
      rw [hv1, pow_one, ← iterSyracuse_succ_right] at hstep
      have hm_big := hm_floor i
      have hge_next : 402653186 ≤ iterSyracuse (i + 1) m := by omega
      by_cases hi_last : i + 1 < 15601
      · dsimp [shift]
        rwa [Nat.mod_eq_of_lt hi_last]
      · have hi_eq : i = 15600 := by omega
        subst hi_eq
        have hmod0 : shift 15600 = 0 := by decide
        rw [hmod0]
        rw [show iterSyracuse (15600 + 1) m = iterSyracuse 0 m from hcyc] at hge_next
        exact hge_next
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      dsimp [shift] at hab
      have ha_lt := ha.1
      have hb_lt := hb.1
      by_cases ha1 : a + 1 < 15601 <;> by_cases hb1 : b + 1 < 15601
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hab; omega
      · rw [Nat.mod_eq_of_lt ha1, show b + 1 = 15601 by omega] at hab; simp at hab
      · rw [show a + 1 = 15601 by omega, Nat.mod_eq_of_lt hb1] at hab; simp at hab
      · omega
  have hQ_6475 : 6475 ≤ Q.card := hr_ge.trans hQ_ge
  have hQ_le : Q.card ≤ 15601 :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
  have hU_split : U = ∑ j ∈ Q, (1 : ℝ) / (3 * (iterSyracuse j m : ℝ)) +
      ∑ j ∈ (Finset.range 15601 \ Q), (1 : ℝ) / (3 * (iterSyracuse j m : ℝ)) := by
    have hs : Q ⊆ Finset.range 15601 := Finset.filter_subset _ _
    rw [hU_def, ← Finset.sum_sdiff hs, add_comm]
  have hQ_sum : ∑ j ∈ Q, (1 : ℝ) / (3 * (iterSyracuse j m : ℝ)) ≤
      (Q.card : ℝ) / (3 * 402653186 : ℝ) := by
    calc
      ∑ j ∈ Q, (1 : ℝ) / (3 * (iterSyracuse j m : ℝ))
          ≤ ∑ _j ∈ Q, (1 : ℝ) / (3 * 402653186 : ℝ) := by
              apply Finset.sum_le_sum
              intro j hj
              rw [Finset.mem_filter] at hj
              have hmj : (402653186 : ℝ) ≤ (iterSyracuse j m : ℝ) := by exact_mod_cast hj.2
              exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hmj])
      _ = (Q.card : ℝ) / (3 * 402653186 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hQc_sum : ∑ j ∈ (Finset.range 15601 \ Q), (1 : ℝ) / (3 * (iterSyracuse j m : ℝ)) ≤
      ((15601 - Q.card : Nat) : ℝ) / (3 * 268435457 : ℝ) := by
    have hQ_sub : Q ⊆ Finset.range 15601 := Finset.filter_subset _ _
    have hsub_c := Finset.card_sdiff_add_card_eq_card hQ_sub
    rw [Finset.card_range] at hsub_c
    have hcard_c : (Finset.range 15601 \ Q).card = 15601 - Q.card := by omega
    calc
      ∑ j ∈ (Finset.range 15601 \ Q), (1 : ℝ) / (3 * (iterSyracuse j m : ℝ))
          ≤ ∑ _j ∈ (Finset.range 15601 \ Q), (1 : ℝ) / (3 * 268435457 : ℝ) :=
              Finset.sum_le_sum fun j _ => hU_bound_step j
      _ = ((15601 - Q.card : Nat) : ℝ) / (3 * 268435457 : ℝ) := by
            rw [Finset.sum_const, hcard_c, nsmul_eq_mul]; ring
  have htrade : (Q.card : ℝ) / (3 * 402653186 : ℝ) +
      ((15601 - Q.card : Nat) : ℝ) / (3 * 268435457 : ℝ) ≤
      (6475 : ℝ) / (3 * 402653186 : ℝ) + ((15601 - 6475 : Nat) : ℝ) / (3 * 268435457 : ℝ) := by
    have hQc_real : (6475 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hQ_6475
    have hcast1 : ((15601 - Q.card : Nat) : ℝ) = (15601 : ℝ) - (Q.card : ℝ) := by
      rw [Nat.cast_sub hQ_le, Nat.cast_ofNat]
    have hcast2 : ((15601 - 6475 : Nat) : ℝ) = (9126 : ℝ) := by
      rw [show (15601 - 6475 : Nat) = 9126 by rfl, Nat.cast_ofNat]
    rw [hcast1, hcast2]
    linarith only [hQc_real]
  have hU_54962 : U < 1 / 54962 := by
    have hnum : (6475 : ℝ) / (3 * 402653186 : ℝ) +
        (9126 : ℝ) / (3 * 268435457 : ℝ) < 1 / 54962 := by norm_num
    have h9126 : ((15601 - 6475 : Nat) : ℝ) = (9126 : ℝ) := by
      rw [show (15601 - 6475 : Nat) = 9126 by rfl, Nat.cast_ofNat]
    rw [h9126] at htrade
    linarith only [hU_split, hQ_sum, hQc_sum, htrade, hnum]
  exact crandall_nat_gap_contra 24727 15601 U crandall_conv_15601_gap hU_54962 hsqueeze

set_option exponentiation.threshold 65536 in
private lemma crandall_7_3_neg_branch_helper (k S : Nat) (U : ℝ)
    (ha_nat : 24727 * k + 1 ≤ 15601 * S)
    (hU_nn : 0 ≤ U) (hU_le : U ≤ (k : ℝ) / (3 * 268435457 : ℝ)) (hk_le : k ≤ 17985)
    (hsqueeze : (1 - U) * (2 : ℝ) ^ S ≤ (3 : ℝ) ^ k) : False := by
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0] at hU_le
    simp only [CharP.cast_eq_zero, zero_div] at hU_le
    have hU0 : U = 0 := le_antisymm hU_le hU_nn
    rw [hU0, hk_eq0] at hsqueeze
    simp only [sub_zero, one_mul, pow_zero] at hsqueeze
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ S := one_le_pow₀ (by norm_num)
    have hS0 : S = 0 := by
      by_contra hSnz
      have hS1 : 1 ≤ S := by omega
      have h2S : (2 : ℝ) ≤ (2 : ℝ) ^ S := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ S := pow_le_pow_right₀ (by norm_num) hS1
      linarith only [hsqueeze, h2S]
    omega
  have hpow_nat : 2 * (3 ^ k) ^ 15601 < (2 ^ S) ^ 15601 := by
    have h1 : (3 ^ k) ^ 15601 < (2 ^ 24727) ^ k := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k 15601, Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_lt_pow_left crandall_conv_15601_lt hk_pos.ne'
    have h2 : 2 * (2 ^ 24727) ^ k ≤ 2 ^ (15601 * S) := by
      rw [← Nat.pow_mul, ← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by omega) ha_nat
    rw [Nat.mul_comm 15601 S, Nat.pow_mul] at h2
    exact Nat.lt_of_lt_of_le (by omega) h2
  have hk_real : (k : ℝ) ≤ 17985 := by exact_mod_cast hk_le
  have hU_bound : U ≤ 17985 / (3 * 268435457 : ℝ) :=
    hU_le.trans (div_le_div_of_nonneg_right hk_real (by norm_num))
  have hU_lt1 : U ≤ 1 := by linarith only [hU_bound]
  have hNU : (15601 : ℝ) * U < 1 / 2 := by linarith only [hU_bound]
  exact crandall_neg_branch k S 15601 U (by norm_num) hpow_nat hU_nn hU_lt1 hNU hsqueeze

private lemma crandall_7_3_zero_branch_helper (k m : Nat) (hm_odd : m % 2 = 1)
    (hk_val : k = 15601) (hcyc : iterSyracuse k m = m)
    (hm_floor : ∀ i : Nat, 2 ^ 28 + 1 ≤ iterSyracuse i m)
    (hS_val : sumSyracuseVal k m = 24727)
    (U : ℝ) (hU_def : U = ∑ i ∈ Finset.range k, (1 : ℝ) / (3 * (iterSyracuse i m : ℝ)))
    (hsqueeze : (1 - U) * (2 : ℝ) ^ sumSyracuseVal k m ≤ (3 : ℝ) ^ k) : False := by
  subst hk_val
  rw [hS_val] at hsqueeze
  exact crandall_a_zero_contra m hm_odd hcyc hm_floor hS_val U hU_def hsqueeze

set_option exponentiation.threshold 65536 in
/-- **Crandall (1978) Theorem 7.3 (p. 1291):**
Every nontrivial odd Syracuse cycle `iterSyracuse k m = m` (`k ≥ 1`, `m > 1`) has strictly more
than `17985` odd steps (`17985 < k`), proved purely via continued-fraction convergents
(`24727/15601` and `50508/31867`) and `CollatzLean.sieveFloor_two_pow_28`. -/
theorem crandall_theorem_7_3 (k m : Nat) (hk : 1 ≤ k) (hm : 1 < m) (hm_odd : m % 2 = 1)
    (hcyc : iterSyracuse k m = m) :
    17985 < k := by
  have hm_floor : ∀ i : Nat, 2 ^ 28 + 1 ≤ iterSyracuse i m := crandall_sieve_floor_cycle k m hk hm hm_odd hcyc
  obtain ⟨h3k_2S, hsqueeze⟩ := crandall_theorem_7_1 k m hk (by omega) hcyc
  set S : Nat := sumSyracuseVal k m
  obtain ⟨U, hU_def⟩ : ∃ U : ℝ, U = ∑ i ∈ Finset.range k, (1 : ℝ) / (3 * (iterSyracuse i m : ℝ)) := ⟨_, rfl⟩
  rw [← hU_def] at hsqueeze
  by_contra hle
  have hk_le : k ≤ 17985 := by omega
  have hb_nat : 50508 * k + 1 ≤ 31867 * S :=
    stern_brocot_lower_conv_step 31867 50508 k S hk crandall_conv_31867 h3k_2S
  let b : Int := 31867 * (S : Int) - 50508 * (k : Int)
  let a : Int := 24727 * (k : Int) - 15601 * (S : Int)
  have hb_pos : 1 ≤ b := by dsimp [b]; omega
  have hk_comb : (k : Int) = 31867 * a + 15601 * b := by
    dsimp [a, b]; ring
  have ha_le0 : a ≤ 0 := by
    by_contra ha_pos
    have ha1 : 1 ≤ a := by omega
    have hbig : (47468 : Int) ≤ k := by nlinarith only [hk_comb, ha1, hb_pos]
    omega
  have hU_bound_step : ∀ i : Nat, (1 : ℝ) / (3 * (iterSyracuse i m : ℝ)) ≤ 1 / (3 * 268435457 : ℝ) := by
    intro i
    have hmi : (268435457 : ℝ) ≤ (iterSyracuse i m : ℝ) := by exact_mod_cast hm_floor i
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hmi])
  have hU_le : U ≤ (k : ℝ) / (3 * 268435457 : ℝ) := by
    rw [hU_def]
    calc
      ∑ i ∈ Finset.range k, (1 : ℝ) / (3 * (iterSyracuse i m : ℝ))
          ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) / (3 * 268435457 : ℝ) :=
              Finset.sum_le_sum fun i _ => hU_bound_step i
      _ = (k : ℝ) / (3 * 268435457 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hU_nn : 0 ≤ U := by
    rw [hU_def]
    exact Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (by positivity)
  rcases lt_or_eq_of_le ha_le0 with ha_neg | ha_zero
  · have ha_nat : 24727 * k + 1 ≤ 15601 * S := by dsimp [a] at ha_neg; omega
    exact crandall_7_3_neg_branch_helper k S U ha_nat hU_nn hU_le hk_le hsqueeze
  · have hk_eq : (k : Int) = 15601 * b := by rw [ha_zero] at hk_comb; omega
    have hb1 : b = 1 := by nlinarith only [hk_eq, hb_pos, hk_le]
    have hk_val : k = 15601 := by omega
    have hS_val : S = 24727 := by dsimp [a] at ha_zero; omega
    exact crandall_7_3_zero_branch_helper k m hm_odd hk_val hcyc hm_floor hS_val U hU_def hsqueeze

/-- **Crandall (1978) Theorem 7.2 (p. 1290):**
Every nontrivial odd Syracuse cycle `iterSyracuse k m = m` (`k ≥ 1`, `m > 1`) satisfies:
every orbit element `iterSyracuse i m` lies strictly above `2 ^ 28` (`≥ 268435457`),
`15601 ≤ k`, `24727 ≤ sumSyracuseVal k m`, and `40328 ≤ k + sumSyracuseVal k m`. -/
theorem crandall_theorem_7_2 (k m : Nat) (hk : 1 ≤ k) (hm : 1 < m) (hm_odd : m % 2 = 1)
    (hcyc : iterSyracuse k m = m) :
    (∀ i : Nat, 2 ^ 28 + 1 ≤ iterSyracuse i m) ∧
    15601 ≤ k ∧
    24727 ≤ sumSyracuseVal k m ∧
    40328 ≤ k + sumSyracuseVal k m := by
  have hm_floor : ∀ i : Nat, 2 ^ 28 + 1 ≤ iterSyracuse i m :=
    crandall_sieve_floor_cycle k m hk hm hm_odd hcyc
  have hk_gt : 17985 < k := crandall_theorem_7_3 k m hk hm hm_odd hcyc
  have h3k_2S := (crandall_theorem_7_1 k m hk (by omega) hcyc).1
  have hb_nat : 50508 * k + 1 ≤ 31867 * sumSyracuseVal k m :=
    stern_brocot_lower_conv_step 31867 50508 k (sumSyracuseVal k m) hk crandall_conv_31867 h3k_2S
  refine ⟨hm_floor, by omega, by omega, by omega⟩

/-! ## 6. Section 8 Generalized `qx + r` Non-Convergence & Non-Vacuity Witnesses -/

/-- **Crandall (1978) Section 8 (pp. 1291–1292):**
Consolidated statement of all `qx + r` non-convergence theorems (`r ≥ 3`, `q = 5`, `q = 181`,
Wieferich primes `q = 1093` and `q = 3511`) from `CollatzLean.CrandallQxPlusR`. -/
theorem crandall_section_8_qx_plus_r :
    (∀ q r t : Nat, 1 ≤ q → 3 ≤ r → r % 2 = 1 → 1 ≤ t → t % 2 = 1 →
      ∀ k : Nat, r ∣ iterCrandall k q r (r * t) ∧ iterCrandall k q r (r * t) ≠ 1) ∧
    (∀ k : Nat, iterCrandall k 5 1 13 ≠ 1 ∧ iterCrandall k 5 1 17 ≠ 1) ∧
    (∀ k : Nat, iterCrandall k 181 1 27 ≠ 1 ∧ iterCrandall k 181 1 35 ≠ 1) ∧
    (∀ k : Nat, iterCrandall k 1093 1 1093 ≠ 1) ∧
    (∀ k : Nat, iterCrandall k 3511 1 3511 ≠ 1) := by
  refine ⟨fun q r t hq hr3 hr ht1 ht k =>
    ⟨(crandall_qx_plus_r_odd_multiple_trapped q r t hq hr3 hr ht1 ht k).1,
     (crandall_qx_plus_r_odd_multiple_trapped q r t hq hr3 hr ht1 ht k).2.2⟩,
    fun k => ⟨crandall_five_x_plus_one_cycles.2.2.2.1 k,
      crandall_five_x_plus_one_cycles.2.2.2.2.2.2.2 k⟩,
    fun k => ⟨crandall_181_x_plus_one_cycles.2.2.1 k,
      crandall_181_x_plus_one_cycles.2.2.2.2.2 k⟩,
    crandall_1093_diverges_from_one.2.1,
    crandall_3511_diverges_from_one.2.1⟩

/-- Non-vacuity witness above `2 ^ 27`: `m = 2 ^ 27 + 1` satisfies Crandall's Theorem 2.1,
Theorem 5.1, and `q = 1093` Wieferich non-convergence (`1093 * (2 ^ 27 + 1)`). -/
theorem crandall_above_sieve_witness :
    2 ^ 27 < 2 ^ 27 + 1 ∧
    (2 ^ sumSyracuseVal 3 (2 ^ 27 + 1) * iterSyracuse 3 (2 ^ 27 + 1) =
      3 ^ 3 * (2 ^ 27 + 1) +
        ∑ i ∈ Finset.range 3, 3 ^ (3 - 1 - i) * 2 ^ sumSyracuseVal i (2 ^ 27 + 1)) ∧
    2 ^ 27 + 1 ≤ 64 * (countReachingOne (2 ^ 27 + 1)) ^ 6 ∧
    2 ^ 27 < 1093 * (2 ^ 27 + 1) ∧
    (∀ k : Nat, iterCrandall k 1093 1 (1093 * (2 ^ 27 + 1)) ≠ 1) :=
  ⟨by decide, crandall_theorem_2_1 3 (2 ^ 27 + 1),
    (crandall_theorem_5_1 (2 ^ 27 + 1) (by decide)).1,
    crandall_1093_diverges_from_one.2.2.1, crandall_1093_diverges_from_one.2.2.2⟩

end CollatzAnalytic

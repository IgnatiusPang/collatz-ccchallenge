/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.TaoTriangleRenewal

namespace CollatzAnalytic

open scoped BigOperators
open CollatzLean

noncomputable section

/-!
# [Tao (2022), Section 7 (Proposition 7.3) & Section 1 (Proposition 1.17)] Tao (2019) Pass 2 (`M5`): All-Level `ℤ/3^Nℤ` Super-Polynomial Fourier Decay

Implements Milestone `M5` of the Tao (2019) (`tao2019` in `references.md`) formalization pipeline:

1. **Syracuse Horizon Reduction & Two-Sided Pair Chernoff Bounds:**
   Reduces `syracIterCharAt N m ξ` for `m ≥ N` to `syracIterChar N ξ`, and proves pair-step
   lower-slope (`15 / 4`), max-jump, and two-sided sub-exponential Chernoff bounds from
   `geomPairExpect_pow_ratio`.
2. **Same-Wall Persistence & Wall-Exit White-Moat Supermartingale (`Tao` §7 Lemma 7.9):**
   Extends same-wall triangle preservation to arbitrary jumps `c ≤ val2 r₁.natAbs` and uses
   an adapted `{1, 1/100, 2}` martingale multiplier to bound `ℙ(whiteCount < R ∧ blackWallExits ≥ W)`.
3. **Binary-Tree Dichotomy & Diffusive Cascade (`Tao` §7 Lemma 7.10):**
   Proves super-cubic lower growth for the `GoodPair`-free binary tree and combines
   `long_triangle_cell_unique`, `black_diff_wall_congruence`, and `geomPairTupleExpect_interval_le_sqrt`
   via adapted stopping-time chaining to establish `theorem syracIterChar_superpoly_decay : AllLevelFourierDecay`.
4. **Multiplicative-Dependence Foil & Non-Vacuity Above `2^27`.**
-/

/-! ## 1. Horizon Reduction, Monotonicity & Pair-Step Exponential Bounds -/

/-- Super-polynomial decay predicate `AllLevelFourierDecay` for `syracIterCharAt N m ξ`
    over all primitive frequencies `¬ 3 ∣ ξ.val` and horizons `m ≥ N`. -/
def AllLevelFourierDecay : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ N m : ℕ, 1 ≤ N → N ≤ m → ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val →
      ‖syracIterCharAt N m ξ‖ ≤ C * (N : ℝ) ^ (-(A : ℝ))

private theorem geomTupleExpect_const (m : ℕ) (c : ℂ) :
    geomTupleExpect m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [geomTupleExpect]
    simp_rw [ih]
    unfold geomExpect
    have hmul : (fun r : ℕ => (1 / 2 : ℂ) ^ (r + 1) * c) =
        fun r : ℕ => c * (1 / 2 : ℂ) ^ (r + 1) := by funext r; ring
    rw [hmul, tsum_mul_left]
    have hsum_real : (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1)) = 1 := by
      have hs : Summable (fun r : ℕ => (1 / 2 : ℝ) ^ r) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hsh : (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1)) = fun r => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
        funext r; rw [pow_succ']
      rw [hsh, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hsum_c : (∑' r : ℕ, (1 / 2 : ℂ) ^ (r + 1)) = 1 := by
      have hcm : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
      have hc : (fun r : ℕ => (((1 / 2 : ℝ) ^ (r + 1) : ℝ) : ℂ)) = fun r => (1 / 2 : ℂ) ^ (r + 1) := by
        funext r; rw [Complex.ofReal_pow, hcm]
      rw [← hc, ← Complex.ofReal_tsum, hsum_real, Complex.ofReal_one]
    rw [hsum_c, mul_one]

private theorem geomTupleExpect_append (a b : ℕ) (G : List ℕ → ℂ)
    (hG : ∀ l, l.length = a + b → ‖G l‖ ≤ 1) :
    geomTupleExpect (a + b) G =
      geomTupleExpect a (fun l₁ => geomTupleExpect b (fun l₂ => G (l₁ ++ l₂))) := by
  induction a generalizing G with
  | zero =>
    simp only [zero_add, List.nil_append, geomTupleExpect]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [geomTupleExpect]
    unfold geomExpect
    congr 1; funext r; congr 1
    exact ih (fun l => G ((r + 1) :: l)) fun l hl => hG _ (by simp [hl]; omega)

/-- Exact horizon reduction: for `m ≥ N`, `syracIterCharAt N m ξ = syracIterChar N ξ`. -/
theorem syracIterCharAt_eq_of_le {N m : ℕ} (hNm : N ≤ m) (ξ : ZMod (3 ^ N)) :
    syracIterCharAt N m ξ = syracIterChar N ξ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hNm
  unfold syracIterCharAt syracIterChar
  rw [geomTupleExpect_append N r _ (fun _ _ => le_of_eq (norm_stdChar _ _))]
  refine geomTupleExpect_congr_len N _ _ fun l₁ hl₁ => ?_
  have hcongr :
      (fun l₂ : List ℕ =>
        stdChar (3 ^ N) (ξ * syracIterOffset (halfMod3Pow N) (l₁ ++ l₂))) =
      fun _ => stdChar (3 ^ N) (ξ * syracIterOffset (halfMod3Pow N) l₁) := by
    funext l₂
    rw [syracIterOffset_append, hl₁]
    have h3z : ((3 : ZMod (3 ^ N)) ^ N) = 0 := by
      have h : ((3 ^ N : ℕ) : ZMod (3 ^ N)) = 0 := ZMod.natCast_self (3 ^ N)
      push_cast at h
      exact h
    rw [h3z, zero_mul, zero_mul, add_zero]
  rw [hcongr, geomTupleExpect_const]

theorem geomPairExpect_mono_of_bounded (B : ℝ) (g₁ g₂ : ℕ → ℝ)
    (hg₁ : ∀ c, 2 ≤ c → 0 ≤ g₁ c ∧ g₁ c ≤ B)
    (hg₂ : ∀ c, 2 ≤ c → 0 ≤ g₂ c ∧ g₂ c ≤ B)
    (hle : ∀ c, 2 ≤ c → g₁ c ≤ g₂ c) :
    geomPairExpect g₁ ≤ geomPairExpect g₂ := by
  unfold geomPairExpect
  have hsumm : ∀ g : ℕ → ℝ, (∀ c, 2 ≤ c → 0 ≤ g c ∧ g c ≤ B) →
      Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)) := by
    intro g hg
    have hB0 : 0 ≤ B := le_trans (hg 2 le_rfl).1 (hg 2 le_rfl).2
    have hdom := (summable_pair_pow_ratio (t := (1 : ℝ)) (by norm_num) (by norm_num)).mul_left B
    refine Summable.of_norm_bounded_eventually_nat hdom (Filter.Eventually.of_forall fun s => ?_)
    have hsg := hg (s + 2) (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hsg.1]
    calc
      ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)
          ≤ ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * B :=
            mul_le_mul_of_nonneg_left hsg.2 (by positivity)
      _ = B * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (1 : ℝ) ^ (s + 2)) := by simp [mul_comm, mul_assoc]
  exact (hsumm g₁ hg₁).tsum_le_tsum
    (fun s => mul_le_mul_of_nonneg_left (hle (s + 2) (by omega)) (by positivity))
    (hsumm g₂ hg₂)

theorem geomPairExpect_add_of_bounded (B : ℝ) (g₁ g₂ : ℕ → ℝ)
    (hg₁ : ∀ c, 2 ≤ c → 0 ≤ g₁ c ∧ g₁ c ≤ B)
    (hg₂ : ∀ c, 2 ≤ c → 0 ≤ g₂ c ∧ g₂ c ≤ B) :
    geomPairExpect (fun c => g₁ c + g₂ c) = geomPairExpect g₁ + geomPairExpect g₂ := by
  unfold geomPairExpect
  have hsumm : ∀ g : ℕ → ℝ, (∀ c, 2 ≤ c → 0 ≤ g c ∧ g c ≤ B) →
      Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)) := by
    intro g hg
    have hdom := (summable_pair_pow_ratio (t := (1 : ℝ)) (by norm_num) (by norm_num)).mul_left B
    refine Summable.of_norm_bounded_eventually_nat hdom (Filter.Eventually.of_forall fun s => ?_)
    have hsg := hg (s + 2) (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hsg.1]
    calc
      ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)
          ≤ ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * B :=
            mul_le_mul_of_nonneg_left hsg.2 (by positivity)
      _ = B * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (1 : ℝ) ^ (s + 2)) := by simp [mul_comm, mul_assoc]
  have heq : (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (g₁ (s + 2) + g₂ (s + 2))) =
      fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g₁ (s + 2) +
        ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g₂ (s + 2) := by
    funext s; ring
  rw [heq, (hsumm g₁ hg₁).tsum_add (hsumm g₂ hg₂)]

theorem geomPairTupleExpect_mono_of_bounded (m : ℕ) (B : ℝ) (G₁ G₂ : List ℕ → ℝ)
    (hG₁ : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₁ cs ∧ G₁ cs ≤ B)
    (hG₂ : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₂ cs ∧ G₂ cs ≤ B)
    (hle : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → G₁ cs ≤ G₂ cs) :
    geomPairTupleExpect m G₁ ≤ geomPairTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact hle [] rfl (fun _ hc => by simp at hc)
  | succ m ih =>
    simp only [geomPairTupleExpect]
    have hB0 : 0 ≤ B := by
      let l : List ℕ := List.replicate (m + 1) 2
      have hlen : l.length = m + 1 := List.length_replicate
      have h2 : ∀ c ∈ l, 2 ≤ c := fun c hc => by simp [l] at hc; omega
      exact le_trans (hG₁ l hlen h2).1 (hG₁ l hlen h2).2
    refine geomPairExpect_mono_of_bounded B _ _ ?_ ?_ ?_
    · intro c hc
      refine ⟨geomPairTupleExpect_nonneg fun cs hl h2 => ?_, geomPairTupleExpect_le_const m B hB0 _ fun cs hl h2 => ?_⟩
      · exact (hG₁ (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]).1
      · exact hG₁ (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
    · intro c hc
      refine ⟨geomPairTupleExpect_nonneg fun cs hl h2 => ?_, geomPairTupleExpect_le_const m B hB0 _ fun cs hl h2 => ?_⟩
      · exact (hG₂ (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]).1
      · exact hG₂ (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
    · intro c hc
      refine ih _ _ ?_ ?_ ?_
      · intro cs hl h2
        exact hG₁ (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
      · intro cs hl h2
        exact hG₂ (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
      · intro cs hl h2
        exact hle (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]

theorem geomPairTupleExpect_add_of_bounded (m : ℕ) (B : ℝ) (G₁ G₂ : List ℕ → ℝ)
    (hG₁ : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₁ cs ∧ G₁ cs ≤ B)
    (hG₂ : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G₂ cs ∧ G₂ cs ≤ B) :
    geomPairTupleExpect m (fun cs => G₁ cs + G₂ cs) =
      geomPairTupleExpect m G₁ + geomPairTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => rfl
  | succ m ih =>
    simp only [geomPairTupleExpect]
    have hB0 : 0 ≤ B := by
      let l : List ℕ := List.replicate (m + 1) 2
      exact le_trans (hG₁ l List.length_replicate (fun c hc => by simp [l] at hc; omega)).1
        (hG₁ l List.length_replicate (fun c hc => by simp [l] at hc; omega)).2
    have hcongr :
        geomPairExpect (fun c => geomPairTupleExpect m (fun cs => G₁ (c :: cs) + G₂ (c :: cs))) =
          geomPairExpect (fun c => geomPairTupleExpect m (fun cs => G₁ (c :: cs)) +
            geomPairTupleExpect m (fun cs => G₂ (c :: cs))) := by
      unfold geomPairExpect; congr 1; funext s; congr 1
      refine ih (fun cs => G₁ ((s + 2) :: cs)) (fun cs => G₂ ((s + 2) :: cs)) ?_ ?_
      · intro cs hl h2
        exact hG₁ ((s + 2) :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
      · intro cs hl h2
        exact hG₂ ((s + 2) :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]
    rw [hcongr]
    refine geomPairExpect_add_of_bounded B _ _ ?_ ?_
    · intro c hc
      exact ⟨geomPairTupleExpect_nonneg fun cs hl h2 => (hG₁ (c :: cs) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]).1,
        geomPairTupleExpect_le_const m B hB0 _ fun cs hl h2 => hG₁ (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]⟩
    · intro c hc
      exact ⟨geomPairTupleExpect_nonneg fun cs hl h2 => (hG₂ (c :: cs) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]).1,
        geomPairTupleExpect_le_const m B hB0 _ fun cs hl h2 => hG₂ (c :: cs) (by simp [hl]) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]⟩

theorem geomPairTupleExpect_mul_const (m : ℕ) (K : ℝ) (G : List ℕ → ℝ) :
    geomPairTupleExpect m (fun cs => K * G cs) = K * geomPairTupleExpect m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih =>
    simp only [geomPairTupleExpect]
    simp_rw [ih]
    exact geomPairExpect_mul_left K _

private theorem list_map_pow_prod_pairs' (f : ℕ → ℝ) :
    ∀ cs : List ℕ, (cs.map (fun c => f c)).prod = (cs.map f).prod := fun _ => rfl

private theorem list_map_base_pow_prod (b : ℝ) (cs : List ℕ) :
    (cs.map (fun c => b ^ c)).prod = b ^ cs.sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]

/-- Lower-slope exponential contraction for pair-steps: `(10/9)^15 * (81/121)^4 < 1`. -/
def slopeRho34 : ℝ :=
  (10 / 9 : ℝ) ^ 15 * (81 / 121 : ℝ) ^ 4

theorem slopeRho34_pos_lt_one : 0 < slopeRho34 ∧ slopeRho34 < 1 := by
  unfold slopeRho34; constructor <;> norm_num

/-- **Lower-Slope Exponential Chernoff (`4 * A_{2t} ≤ 15 * t`):**
    decay rate `slopeRho34 ^ (t / 4) * (10 / 9) ^ 12`. -/
theorem geomPairTupleExpect_lower_slope_three_four (t : ℕ) :
    geomPairTupleExpect t (fun cs => if 4 * cs.sum ≤ 15 * t then 1 else 0) ≤
      (10 / 9 : ℝ) ^ 12 * slopeRho34 ^ (t / 4) := by
  classical
  have hind := geomPairTupleExpect_indicator_le_prod (m := t)
    (P := fun cs => 4 * cs.sum ≤ 15 * t) (f := fun c => (9 / 10 : ℝ) ^ c)
    (C := (10 / 9 : ℝ) ^ ((15 * t) / 4)) (by positivity) (fun _ => by positivity)
    (summable_pair_pow_ratio (by norm_num) (by norm_num)) ?_
  · rw [geomPairExpect_pow_ratio (by norm_num) (by norm_num)] at hind
    have hval : (9 / 10 : ℝ) / (2 - 9 / 10) = 9 / 11 := by norm_num
    rw [hval, show ((9 / 11 : ℝ) ^ 2) = (81 / 121 : ℝ) by norm_num] at hind
    refine le_trans hind ?_
    set q : ℕ := t / 4
    set r : ℕ := t % 4
    have ht_eq : t = 4 * q + r := by omega
    have hdiv_le : (15 * t) / 4 ≤ 15 * q + 11 := by omega
    have hpow_le : (10 / 9 : ℝ) ^ ((15 * t) / 4) ≤ (10 / 9 : ℝ) ^ (15 * q + 11) :=
      pow_le_pow_right₀ (by norm_num) hdiv_le
    have hpow81 : (81 / 121 : ℝ) ^ t ≤ (81 / 121 : ℝ) ^ (4 * q) := by
      rw [ht_eq, pow_add]
      have h1 : (81 / 121 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 81 / 121) (4 * q)]
    have hprod_le : (10 / 9 : ℝ) ^ ((15 * t) / 4) * (81 / 121 : ℝ) ^ t ≤
        (10 / 9 : ℝ) ^ (15 * q + 11) * (81 / 121 : ℝ) ^ (4 * q) :=
      mul_le_mul hpow_le hpow81 (by positivity) (by positivity)
    refine le_trans hprod_le ?_
    rw [pow_add, pow_mul (10 / 9 : ℝ) 15 q, pow_mul (81 / 121 : ℝ) 4 q]
    have h11 : (10 / 9 : ℝ) ^ 11 ≤ (10 / 9 : ℝ) ^ 12 := by norm_num
    calc
      ((10 / 9 : ℝ) ^ 15) ^ q * (10 / 9 : ℝ) ^ 11 * ((81 / 121 : ℝ) ^ 4) ^ q
          = (10 / 9 : ℝ) ^ 11 * (((10 / 9 : ℝ) ^ 15 * (81 / 121 : ℝ) ^ 4) ^ q) := by
            rw [mul_pow]; ring
      _ ≤ (10 / 9 : ℝ) ^ 12 * slopeRho34 ^ q := by
            unfold slopeRho34
            exact mul_le_mul_of_nonneg_right h11 (by positivity)
  · intro cs _ _ hle
    have hsum_le : cs.sum ≤ (15 * t) / 4 := by omega
    rw [list_map_base_pow_prod]
    have hp : (9 / 10 : ℝ) ^ ((15 * t) / 4) ≤ (9 / 10 : ℝ) ^ cs.sum :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hsum_le
    calc
      (1 : ℝ) = (10 / 9 : ℝ) ^ ((15 * t) / 4) * (9 / 10 : ℝ) ^ ((15 * t) / 4) := by
        rw [← mul_pow]; norm_num
      _ ≤ (10 / 9 : ℝ) ^ ((15 * t) / 4) * (9 / 10 : ℝ) ^ cs.sum :=
        mul_le_mul_of_nonneg_left hp (by positivity)

/-- Single-step large-jump tail: `ℙ(c ≥ D) ≤ 9 * (2 / 3) ^ D`. -/
theorem geomPairExpect_tail_ge (D : ℕ) :
    geomPairExpect (fun c => if D ≤ c then (1 : ℝ) else 0) ≤ 9 * (2 / 3 : ℝ) ^ D := by
  classical
  have hind := geomPairTupleExpect_indicator_le_prod (m := 1)
    (P := fun cs => ∀ c ∈ cs, D ≤ c) (f := fun c => (3 / 2 : ℝ) ^ c)
    (C := (2 / 3 : ℝ) ^ D) (by positivity) (fun _ => by positivity)
    (summable_pair_pow_ratio (by norm_num) (by norm_num)) ?_
  · rw [geomPairExpect_pow_ratio (by norm_num) (by norm_num), pow_one] at hind
    have hval : ((3 / 2 : ℝ) / (2 - 3 / 2)) ^ 2 = 9 := by norm_num
    rw [hval] at hind
    have heq : geomPairExpect (fun c => if D ≤ c then (1 : ℝ) else 0) =
        geomPairTupleExpect 1 (fun cs => if ∀ c ∈ cs, D ≤ c then 1 else 0) := by
      simp only [geomPairTupleExpect, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    rw [heq]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) D]
  · intro cs hlen _ hP
    rcases List.length_eq_one_iff.mp hlen with ⟨c, rfl⟩
    have hc : D ≤ c := hP c (by simp)
    rw [List.map_singleton, List.prod_singleton]
    have hp : (3 / 2 : ℝ) ^ D ≤ (3 / 2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) hc
    calc
      (1 : ℝ) = (2 / 3 : ℝ) ^ D * (3 / 2 : ℝ) ^ D := by rw [← mul_pow]; norm_num
      _ ≤ (2 / 3 : ℝ) ^ D * (3 / 2 : ℝ) ^ c := mul_le_mul_of_nonneg_left hp (by positivity)

/-- `m`-tuple max-jump tail: `ℙ(∃ c ∈ cs, D ≤ c) ≤ 9 * m * (2 / 3) ^ D`. -/
theorem geomPairTupleExpect_max_jump_tail (m D : ℕ) :
    geomPairTupleExpect m (fun cs => if ∃ c ∈ cs, D ≤ c then (1 : ℝ) else 0) ≤
      9 * (m : ℝ) * (2 / 3 : ℝ) ^ D := by
  classical
  induction m with
  | zero =>
    simp [geomPairTupleExpect]
  | succ m ih =>
    simp only [geomPairTupleExpect]
    have hsplit : ∀ c : ℕ, 2 ≤ c →
        geomPairTupleExpect m (fun cs => if ∃ x ∈ c :: cs, D ≤ x then (1 : ℝ) else 0) ≤
          (if D ≤ c then (1 : ℝ) else 0) +
            geomPairTupleExpect m (fun cs => if ∃ x ∈ cs, D ≤ x then (1 : ℝ) else 0) := by
      intro c _
      by_cases hc : D ≤ c
      · rw [if_pos hc]
        have h1 : geomPairTupleExpect m (fun cs => if ∃ x ∈ c :: cs, D ≤ x then (1 : ℝ) else 0) ≤ 1 :=
          geomPairTupleExpect_le_const m 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> constructor <;> norm_num
        have h0 : 0 ≤ geomPairTupleExpect m (fun cs => if ∃ x ∈ cs, D ≤ x then (1 : ℝ) else 0) :=
          geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
        linarith
      · have hif : (if D ≤ c then (1 : ℝ) else 0) = 0 := if_neg hc
        rw [hif, zero_add]
        refine geomPairTupleExpect_mono_of_bounded m 1 _ _
          (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
          (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
          fun cs _ _ => ?_
        by_cases hx : ∃ x ∈ c :: cs, D ≤ x
        · have hx' : ∃ x ∈ cs, D ≤ x := by
            rcases hx with ⟨x, hmem, hDx⟩
            rcases List.mem_cons.mp hmem with rfl | hm
            · exact absurd hDx hc
            · exact ⟨x, hm, hDx⟩
          rw [if_pos hx, if_pos hx']
        · have hx' : ¬ ∃ x ∈ cs, D ≤ x := fun ⟨x, hm, hDx⟩ => hx ⟨x, List.mem_cons_of_mem c hm, hDx⟩
          rw [if_neg hx, if_neg hx']
    have hmono := geomPairExpect_mono_of_bounded 2
      (fun c => geomPairTupleExpect m (fun cs => if ∃ x ∈ c :: cs, D ≤ x then (1 : ℝ) else 0))
      (fun c => (if D ≤ c then (1 : ℝ) else 0) +
        geomPairTupleExpect m (fun cs => if ∃ x ∈ cs, D ≤ x then (1 : ℝ) else 0))
      (fun c _ => ⟨geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num,
        geomPairTupleExpect_le_const m 2 (by norm_num) _ fun _ _ _ => by split_ifs <;> constructor <;> norm_num⟩)
      (fun c _ => ⟨add_nonneg (by by_cases h : D ≤ c <;> simp [h])
        (geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num), by
        have h1 : (if D ≤ c then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have h2 : geomPairTupleExpect m (fun cs => if ∃ x ∈ cs, D ≤ x then (1 : ℝ) else 0) ≤ 1 :=
          geomPairTupleExpect_le_const m 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> constructor <;> norm_num
        linarith⟩)
      hsplit
    have hadd := geomPairExpect_add_of_bounded 1
      (fun c => if D ≤ c then (1 : ℝ) else 0)
      (fun _ => geomPairTupleExpect m (fun cs => if ∃ x ∈ cs, D ≤ x then (1 : ℝ) else 0))
      (fun _ _ => by split_ifs <;> constructor <;> norm_num)
      (fun _ _ => ⟨geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num,
        geomPairTupleExpect_le_const m 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> constructor <;> norm_num⟩)
    have hconst : geomPairExpect (fun _ => geomPairTupleExpect m (fun cs => if ∃ x ∈ cs, D ≤ x then (1 : ℝ) else 0)) =
        geomPairTupleExpect m (fun cs => if ∃ x ∈ cs, D ≤ x then (1 : ℝ) else 0) := by
      have h := geomPairExpect_mul_left (geomPairTupleExpect m (fun cs => if ∃ x ∈ cs, D ≤ x then (1 : ℝ) else 0)) (fun _ => 1)
      simpa [geomPairExpect_const_one] using h
    refine le_trans hmono ?_
    rw [hadd, hconst]
    have ht := geomPairExpect_tail_ge D
    rw [Nat.cast_succ]
    linarith

private theorem one_sub_sq_sq_inv_le_exp {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ14 : δ ≤ 1 / 4) :
    ((1 - δ ^ 2) ^ 2)⁻¹ ≤ Real.exp (4 * δ ^ 2) := by
  have h1 : 0 < (1 - δ ^ 2) ^ 2 := by nlinarith
  have hinv : ((1 - δ ^ 2) ^ 2)⁻¹ ≤ 1 + 4 * δ ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ h1]
    set x : ℝ := δ ^ 2
    have hx0 : 0 ≤ x := sq_nonneg δ
    have hx16 : x ≤ 1 / 16 := by dsimp [x]; nlinarith
    have hpoly : (1 - x) ^ 2 * (1 + 4 * x) - 1 = x * (2 - 7 * x + 4 * x ^ 2) := by ring
    have hpos : 0 ≤ x * (2 - 7 * x + 4 * x ^ 2) :=
      mul_nonneg hx0 (by nlinarith [sq_nonneg x])
    linarith
  exact le_trans hinv (by simpa [add_comm] using Real.add_one_le_exp (4 * δ ^ 2))

/-- **Two-Sided Sub-Exponential Pair Chernoff (`|S_t - 4t| ≥ D`):**
    for `t ≥ 1` and `δ = min (1/4) (D / (20 * t))`, `ℙ(|S_t - 4t| ≥ D) ≤ 2 * exp (- D * δ / 10)`. -/
theorem geomPairTupleExpect_chernoff_dev (t D : ℕ) (ht : 1 ≤ t) :
    let δ : ℝ := min (1 / 4 : ℝ) ((D : ℝ) / (20 * (t : ℝ)))
    geomPairTupleExpect t (fun cs => if (D : ℝ) ≤ |(cs.sum : ℝ) - 4 * (t : ℝ)| then 1 else 0) ≤
      2 * Real.exp (-(D : ℝ) * δ / 10) := by
  classical
  intro δ
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hδ0 : 0 ≤ δ := le_min (by norm_num) (by positivity)
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδD : δ ≤ (D : ℝ) / (20 * (t : ℝ)) := min_le_right _ _
  have hupper :
      geomPairTupleExpect t (fun cs => if (4 * (t : ℝ) + (D : ℝ) ≤ (cs.sum : ℝ)) then 1 else 0) ≤
        Real.exp (-(D : ℝ) * δ / 10) := by
    have hind := geomPairTupleExpect_indicator_le_prod (m := t)
      (P := fun cs => 4 * (t : ℝ) + (D : ℝ) ≤ (cs.sum : ℝ))
      (f := fun c => (1 + δ) ^ c)
      (C := (1 + δ) ^ (-(4 * (t : ℝ) + (D : ℝ))))
      (Real.rpow_nonneg (by linarith) _) (fun _ => pow_nonneg (by linarith) _)
      (summable_pair_pow_ratio (by linarith) (by linarith)) ?_
    · rw [geomPairExpect_pow_ratio (by linarith) (by linarith)] at hind
      have h1d_pos : 0 < 1 + δ := by linarith
      have hsub : (1 + δ) / (2 - (1 + δ)) = (1 + δ) / (1 - δ) := by ring_nf
      rw [hsub] at hind
      have hrhs_eq :
          (1 + δ) ^ (-(4 * (t : ℝ) + (D : ℝ))) * (((1 + δ) / (1 - δ)) ^ 2) ^ t =
            (((1 - δ ^ 2) ^ 2)⁻¹) ^ t * ((1 + δ)⁻¹) ^ D := by
        have hneg : -(4 * (t : ℝ) + (D : ℝ)) = (-4 * (t : ℝ)) + (-(D : ℝ)) := by ring
        rw [hneg, Real.rpow_add h1d_pos]
        have hr1 : (1 + δ) ^ (-4 * (t : ℝ)) = (((1 + δ) ^ 4)⁻¹) ^ t := by
          rw [show (-4 : ℝ) * (t : ℝ) = ((4 * t : ℕ) : ℝ) * (-1) by push_cast; ring,
            Real.rpow_mul h1d_pos.le, Real.rpow_natCast, Real.rpow_neg_one, inv_pow,
            ← pow_mul, mul_comm 4 t, pow_mul]
        have hr2 : (1 + δ) ^ (-(D : ℝ)) = ((1 + δ)⁻¹) ^ D := by
          rw [Real.rpow_neg h1d_pos.le, Real.rpow_natCast, inv_pow]
        rw [hr1, hr2]
        have h1s : 1 - δ ≠ 0 := by linarith
        have hbase : ((1 + δ) ^ 4)⁻¹ * ((1 + δ) / (1 - δ)) ^ 2 = ((1 - δ ^ 2) ^ 2)⁻¹ := by
          rw [show (1 - δ ^ 2) = (1 + δ) * (1 - δ) by ring, mul_pow]
          field_simp [h1d_pos.ne', h1s]
        calc
          (((1 + δ) ^ 4)⁻¹) ^ t * ((1 + δ)⁻¹) ^ D * (((1 + δ) / (1 - δ)) ^ 2) ^ t
              = ((((1 + δ) ^ 4)⁻¹) * ((1 + δ) / (1 - δ)) ^ 2) ^ t * ((1 + δ)⁻¹) ^ D := by
                rw [mul_pow]; ring
          _ = (((1 - δ ^ 2) ^ 2)⁻¹) ^ t * ((1 + δ)⁻¹) ^ D := by rw [hbase]
      rw [hrhs_eq] at hind
      have hterm1 : (((1 - δ ^ 2) ^ 2)⁻¹) ^ t ≤ Real.exp (4 * (t : ℝ) * δ ^ 2) := by
        have hbase := one_sub_sq_sq_inv_le_exp hδ0 hδ14
        calc
          (((1 - δ ^ 2) ^ 2)⁻¹) ^ t ≤ (Real.exp (4 * δ ^ 2)) ^ t :=
            pow_le_pow_left₀ (by positivity) hbase t
          _ = Real.exp (4 * (t : ℝ) * δ ^ 2) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      have hterm2 : ((1 + δ)⁻¹) ^ D ≤ Real.exp (-(D : ℝ) * δ / 2) := by
        have h1 : (1 + δ)⁻¹ ≤ 1 - δ / 2 := by
          rw [inv_le_iff_one_le_mul₀ h1d_pos]
          nlinarith [sq_nonneg δ]
        have h2 : (1 - δ / 2) ≤ Real.exp (-δ / 2) := by
          linarith [Real.add_one_le_exp (-δ / 2)]
        have h0 : 0 ≤ (1 + δ)⁻¹ := by positivity
        calc
          ((1 + δ)⁻¹) ^ D ≤ (Real.exp (-δ / 2)) ^ D :=
            pow_le_pow_left₀ h0 (le_trans h1 h2) D
          _ = Real.exp (-(D : ℝ) * δ / 2) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_mul :
          Real.exp (4 * (t : ℝ) * δ ^ 2) * Real.exp (-(D : ℝ) * δ / 2) ≤
            Real.exp (-(D : ℝ) * δ / 10) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h8t : 4 * (t : ℝ) * δ ≤ (D : ℝ) / 5 := by
          have := mul_le_mul_of_nonneg_left hδD (by positivity : 0 ≤ 4 * (t : ℝ))
          have hrw : 4 * (t : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) = (D : ℝ) / 5 := by
            field_simp [ht_pos.ne']; ring
          linarith
        nlinarith [mul_le_mul_of_nonneg_right h8t hδ0]
      exact le_trans hind (le_trans (mul_le_mul hterm1 hterm2 (by positivity) (by positivity)) hexp_mul)
    · intro cs _ _ hle
      rw [list_map_base_pow_prod]
      have h1d_pos : 0 < 1 + δ := by linarith
      have hpow : (1 + δ) ^ (4 * (t : ℝ) + (D : ℝ)) ≤ (1 + δ) ^ (cs.sum : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hle
      calc
        (1 : ℝ) = (1 + δ) ^ (-(4 * (t : ℝ) + (D : ℝ))) * (1 + δ) ^ (4 * (t : ℝ) + (D : ℝ)) := by
          rw [← Real.rpow_add h1d_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ (1 + δ) ^ (-(4 * (t : ℝ) + (D : ℝ))) * ((1 + δ) ^ cs.sum) := by
          rw [← Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg h1d_pos.le _)
  have hlower :
      geomPairTupleExpect t (fun cs => if ((cs.sum : ℝ) ≤ 4 * (t : ℝ) - (D : ℝ)) then 1 else 0) ≤
        Real.exp (-(D : ℝ) * δ / 10) := by
    have h1d_pos : 0 < 1 - δ := by linarith
    have hind := geomPairTupleExpect_indicator_le_prod (m := t)
      (P := fun cs => (cs.sum : ℝ) ≤ 4 * (t : ℝ) - (D : ℝ))
      (f := fun c => (1 - δ) ^ c)
      (C := (1 - δ) ^ ((D : ℝ) - 4 * (t : ℝ)))
      (Real.rpow_nonneg h1d_pos.le _) (fun _ => pow_nonneg h1d_pos.le _)
      (summable_pair_pow_ratio (by linarith) (by linarith)) ?_
    · rw [geomPairExpect_pow_ratio (by linarith) (by linarith)] at hind
      have hsub : (1 - δ) / (2 - (1 - δ)) = (1 - δ) / (1 + δ) := by ring_nf
      rw [hsub] at hind
      have hrhs_eq :
          (1 - δ) ^ ((D : ℝ) - 4 * (t : ℝ)) * (((1 - δ) / (1 + δ)) ^ 2) ^ t =
            (((1 - δ ^ 2) ^ 2)⁻¹) ^ t * (1 - δ) ^ D := by
        have hpos : (D : ℝ) - 4 * (t : ℝ) = (D : ℝ) + (-4 * (t : ℝ)) := by ring
        rw [hpos, Real.rpow_add h1d_pos, Real.rpow_natCast]
        have hr1 : (1 - δ) ^ (-4 * (t : ℝ)) = (((1 - δ) ^ 4)⁻¹) ^ t := by
          rw [show (-4 : ℝ) * (t : ℝ) = ((4 * t : ℕ) : ℝ) * (-1) by push_cast; ring,
            Real.rpow_mul h1d_pos.le, Real.rpow_natCast, Real.rpow_neg_one, inv_pow,
            ← pow_mul, mul_comm 4 t, pow_mul]
        rw [hr1]
        have h1s : 1 + δ ≠ 0 := by linarith
        have hbase : ((1 - δ) ^ 4)⁻¹ * ((1 - δ) / (1 + δ)) ^ 2 = ((1 - δ ^ 2) ^ 2)⁻¹ := by
          rw [show (1 - δ ^ 2) = (1 - δ) * (1 + δ) by ring, mul_pow]
          field_simp [h1d_pos.ne', h1s]
        calc
          (1 - δ) ^ D * (((1 - δ) ^ 4)⁻¹) ^ t * (((1 - δ) / (1 + δ)) ^ 2) ^ t
              = ((((1 - δ) ^ 4)⁻¹) * ((1 - δ) / (1 + δ)) ^ 2) ^ t * (1 - δ) ^ D := by
                rw [mul_pow]; ring
          _ = (((1 - δ ^ 2) ^ 2)⁻¹) ^ t * (1 - δ) ^ D := by rw [hbase]
      rw [hrhs_eq] at hind
      have hterm1 : (((1 - δ ^ 2) ^ 2)⁻¹) ^ t ≤ Real.exp (4 * (t : ℝ) * δ ^ 2) := by
        have hbase := one_sub_sq_sq_inv_le_exp hδ0 hδ14
        calc
          (((1 - δ ^ 2) ^ 2)⁻¹) ^ t ≤ (Real.exp (4 * δ ^ 2)) ^ t :=
            pow_le_pow_left₀ (by positivity) hbase t
          _ = Real.exp (4 * (t : ℝ) * δ ^ 2) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      have hterm2 : (1 - δ) ^ D ≤ Real.exp (-(D : ℝ) * δ / 2) := by
        have h1 : 1 - δ ≤ Real.exp (-δ) := by
          linarith [Real.add_one_le_exp (-δ)]
        have h2 : Real.exp (-δ) ≤ Real.exp (-δ / 2) := by
          rw [Real.exp_le_exp]; linarith
        calc
          (1 - δ) ^ D ≤ (Real.exp (-δ / 2)) ^ D :=
            pow_le_pow_left₀ h1d_pos.le (le_trans h1 h2) D
          _ = Real.exp (-(D : ℝ) * δ / 2) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_mul :
          Real.exp (4 * (t : ℝ) * δ ^ 2) * Real.exp (-(D : ℝ) * δ / 2) ≤
            Real.exp (-(D : ℝ) * δ / 10) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h8t : 4 * (t : ℝ) * δ ≤ (D : ℝ) / 5 := by
          have := mul_le_mul_of_nonneg_left hδD (by positivity : 0 ≤ 4 * (t : ℝ))
          have hrw : 4 * (t : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) = (D : ℝ) / 5 := by
            field_simp [ht_pos.ne']; ring
          linarith
        nlinarith [mul_le_mul_of_nonneg_right h8t hδ0]
      exact le_trans hind (le_trans (mul_le_mul hterm1 hterm2 (by positivity) (by positivity)) hexp_mul)
    · intro cs _ _ hle
      rw [list_map_base_pow_prod]
      set u : ℝ := (1 - δ)⁻¹
      have hu1 : 1 ≤ u := (one_le_inv₀ h1d_pos).mpr (by linarith)
      have hpow_u : u ^ (cs.sum : ℝ) ≤ u ^ (4 * (t : ℝ) - (D : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hu1 hle
      have hu_left : u ^ (cs.sum : ℝ) = ((1 - δ) ^ cs.sum)⁻¹ := by
        dsimp [u]
        rw [Real.inv_rpow h1d_pos.le, Real.rpow_natCast]
      have hu_right : u ^ (4 * (t : ℝ) - (D : ℝ)) = (1 - δ) ^ ((D : ℝ) - 4 * (t : ℝ)) := by
        dsimp [u]
        rw [Real.inv_rpow h1d_pos.le, ← Real.rpow_neg h1d_pos.le, neg_sub]
      rw [hu_left, hu_right] at hpow_u
      have hpow_nn : 0 < (1 - δ) ^ cs.sum := pow_pos h1d_pos cs.sum
      calc
        (1 : ℝ) = (1 - δ) ^ cs.sum * ((1 - δ) ^ cs.sum)⁻¹ := (mul_inv_cancel₀ hpow_nn.ne').symm
        _ ≤ (1 - δ) ^ cs.sum * (1 - δ) ^ ((D : ℝ) - 4 * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_u hpow_nn.le
        _ = (1 - δ) ^ ((D : ℝ) - 4 * (t : ℝ)) * (1 - δ) ^ cs.sum := mul_comm _ _
  have hmono :
      geomPairTupleExpect t (fun cs => if (D : ℝ) ≤ |(cs.sum : ℝ) - 4 * (t : ℝ)| then 1 else 0) ≤
        geomPairTupleExpect t (fun cs =>
          (if (4 * (t : ℝ) + (D : ℝ) ≤ (cs.sum : ℝ)) then (1 : ℝ) else 0) +
            (if ((cs.sum : ℝ) ≤ 4 * (t : ℝ) - (D : ℝ)) then (1 : ℝ) else 0)) := by
    refine geomPairTupleExpect_mono_of_bounded t 2 _ _
      (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
      (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
      fun cs _ _ => ?_
    by_cases h : (D : ℝ) ≤ |(cs.sum : ℝ) - 4 * (t : ℝ)|
    · rw [if_pos h]
      rcases le_or_gt (4 * (t : ℝ) + (D : ℝ)) (cs.sum : ℝ) with h1 | h1
      · rw [if_pos h1]
        have : 0 ≤ if (cs.sum : ℝ) ≤ 4 * (t : ℝ) - (D : ℝ) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
      · have h2 : (cs.sum : ℝ) ≤ 4 * (t : ℝ) - (D : ℝ) := by
          rcases le_abs.mp h with hge | hneg
          · linarith
          · linarith
        rw [if_pos h2]
        have : 0 ≤ if 4 * (t : ℝ) + (D : ℝ) ≤ (cs.sum : ℝ) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
    · rw [if_neg h]
      split_ifs <;> norm_num
  have hadd := geomPairTupleExpect_add_of_bounded t 1
    (fun cs => if (4 * (t : ℝ) + (D : ℝ) ≤ (cs.sum : ℝ)) then (1 : ℝ) else 0)
    (fun cs => if ((cs.sum : ℝ) ≤ 4 * (t : ℝ) - (D : ℝ)) then (1 : ℝ) else 0)
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
    (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
  rw [hadd] at hmono
  linarith

/-! ## 2. Same-Wall Persistence & Wall-Exit Martingale (`Tao` §7 Lemma 7.9) -/

private theorem projMod3Pow_comp' {n k₁ k₂ : ℕ} (hk₂₁ : k₂ ≤ k₁) (hk₁ : k₁ ≤ n) (z : ZMod (3 ^ n)) :
    ZMod.castHom (pow_dvd_pow 3 hk₂₁) (ZMod (3 ^ k₂)) (projMod3Pow n k₁ hk₁ z) =
      projMod3Pow n k₂ (le_trans hk₂₁ hk₁) z := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  conv_rhs => rw [← ZMod.natCast_zmod_val z]
  simp only [projMod3Pow, map_natCast]

theorem not_three_dvd_mul_halfMod3Pow {n L₀ : ℕ} (hn : 1 ≤ n) {ξ : ZMod (3 ^ n)}
    (hξ : ¬ 3 ∣ ξ.val) :
    ¬ 3 ∣ (ξ * (halfMod3Pow n) ^ L₀).val := by
  have : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
  let φ : ZMod (3 ^ n) →+* ZMod 3 := ZMod.castHom (pow_dvd_pow 3 hn) (ZMod 3)
  have hhalf : φ (halfMod3Pow n) = (2 : ZMod 3) := by
    have h := projMod3Pow_halfMod3Pow n 1 hn
    simpa [φ, projMod3Pow, halfMod3Pow] using h
  have hval : ∀ z : ZMod (3 ^ n), φ z = (z.val : ZMod 3) := fun z => by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    exact map_natCast φ z.val
  intro hdvd
  have h0 : φ (ξ * (halfMod3Pow n) ^ L₀) = 0 := by
    rw [hval]
    exact (ZMod.natCast_eq_zero_iff _ 3).mpr hdvd
  rw [map_mul, map_pow, hhalf] at h0
  have h2_mul : (2 : ZMod 3) ^ L₀ * (2 : ZMod 3) ^ L₀ = 1 := by
    rw [← mul_pow]
    have : (2 : ZMod 3) * 2 = 1 := by decide
    rw [this, one_pow]
  have hkill : φ ξ = 0 := by
    calc
      φ ξ = φ ξ * ((2 : ZMod 3) ^ L₀ * (2 : ZMod 3) ^ L₀) := by rw [h2_mul, mul_one]
      _ = (φ ξ * (2 : ZMod 3) ^ L₀) * (2 : ZMod 3) ^ L₀ := by ring
      _ = 0 := by rw [h0, zero_mul]
  rw [hval] at hkill
  exact hξ ((ZMod.natCast_eq_zero_iff _ 3).mp hkill)

theorem whiteCount_append (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs₁ cs₂ : List ℕ) :
    whiteCount n t L ξ (cs₁ ++ cs₂) =
      whiteCount n t L ξ cs₁ + whiteCount n (t + 2 * cs₁.length) (L + cs₁.sum) ξ cs₂ := by
  induction cs₁ generalizing t L with
  | nil => simp [whiteCount]
  | cons c cs₁ ih =>
    simp only [List.cons_append, List.length_cons, List.sum_cons]
    rw [show whiteCount n t L ξ (c :: (cs₁ ++ cs₂)) =
        (if isWhite n (n - t) (L + 2) ξ then 1 else 0) +
          whiteCount n (t + 2) (L + c) ξ (cs₁ ++ cs₂) from rfl]
    rw [show whiteCount n t L ξ (c :: cs₁) =
        (if isWhite n (n - t) (L + 2) ξ then 1 else 0) +
          whiteCount n (t + 2) (L + c) ξ cs₁ from rfl]
    rw [ih (t + 2) (L + c)]
    have ht_eq : t + 2 + 2 * cs₁.length = t + 2 * (cs₁.length + 1) := by omega
    have hl_eq : L + c + cs₁.sum = L + (c + cs₁.sum) := by omega
    rw [ht_eq, hl_eq, add_assoc]

theorem whiteCount_shift_L (n t L₀ L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    whiteCount n t (L₀ + L) ξ cs = whiteCount n t L (ξ * (halfMod3Pow n) ^ L₀) cs := by
  induction cs generalizing t L with
  | nil => rfl
  | cons c cs ih =>
    rw [show whiteCount n t (L₀ + L) ξ (c :: cs) =
        (if isWhite n (n - t) (L₀ + L + 2) ξ then 1 else 0) +
          whiteCount n (t + 2) (L₀ + L + c) ξ cs from rfl]
    rw [show whiteCount n t L (ξ * (halfMod3Pow n) ^ L₀) (c :: cs) =
        (if isWhite n (n - t) (L + 2) (ξ * (halfMod3Pow n) ^ L₀) then 1 else 0) +
          whiteCount n (t + 2) (L + c) (ξ * (halfMod3Pow n) ^ L₀) cs from rfl]
    have hw : isWhite n (n - t) (L₀ + L + 2) ξ ↔
        isWhite n (n - t) (L + 2) (ξ * (halfMod3Pow n) ^ L₀) := by
      have heq : ξ * (halfMod3Pow n) ^ (L₀ + L + 2) =
          (ξ * (halfMod3Pow n) ^ L₀) * (halfMod3Pow n) ^ (L + 2) := by
        rw [show L₀ + L + 2 = L₀ + (L + 2) by omega, pow_add, mul_assoc]
      simp only [isWhite, heq]
    have hc_eq : L₀ + L + c = L₀ + (L + c) := by omega
    have ih' := ih (t + 2) (L + c)
    rw [hc_eq]
    by_cases hwt : isWhite n (n - t) (L₀ + L + 2) ξ
    · have hwt' : isWhite n (n - t) (L + 2) (ξ * (halfMod3Pow n) ^ L₀) := hw.mp hwt
      simp only [hwt, hwt', ↓reduceIte, ih']
    · have hwt' : ¬ isWhite n (n - t) (L + 2) (ξ * (halfMod3Pow n) ^ L₀) := fun h => hwt (hw.mpr h)
      simp only [hwt, hwt', ↓reduceIte, ih']

private theorem two_pow_mul_odd_eq_cancel' {a₁ a₂ u₁ u₂ : ℕ}
    (hu₁ : u₁ % 2 = 1) (hu₂ : u₂ % 2 = 1) (heq : 2 ^ a₁ * u₁ = 2 ^ a₂ * u₂) :
    a₁ = a₂ ∧ u₁ = u₂ := by
  have ha : a₁ = a₂ := by
    rcases Nat.lt_trichotomy a₁ a₂ with h | h | h
    · obtain ⟨k, hk⟩ : ∃ k, 1 ≤ k ∧ a₂ = a₁ + k := ⟨a₂ - a₁, by omega, by omega⟩
      rw [hk.2, pow_add, mul_assoc] at heq
      have hmul : u₁ = 2 ^ k * u₂ := Nat.mul_left_cancel (pow_pos (by decide) a₁) heq
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hk', pow_succ', mul_assoc] at hmul; omega
    · exact h
    · obtain ⟨k, hk⟩ : ∃ k, 1 ≤ k ∧ a₁ = a₂ + k := ⟨a₁ - a₂, by omega, by omega⟩
      rw [hk.2, pow_add, mul_assoc] at heq
      have hmul : 2 ^ k * u₁ = u₂ := Nat.mul_left_cancel (pow_pos (by decide) a₂) heq
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hk', pow_succ', mul_assoc] at hmul; omega
  subst ha
  exact ⟨rfl, Nat.mul_left_cancel (pow_pos (by decide) a₁) heq⟩

/-- Total `symRep` at `(k, l)` (without dependent proof argument). -/
def symRepAt (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℤ :=
  if hk : k ≤ n then symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) else 0

/-- 2-adic valuation of centered representative at `(k, l)`. -/
def pointVal2 (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℕ :=
  val2 (symRepAt n k l ξ).natAbs

/-- Right triangle wall `l + val2 (symRepAt n k l ξ).natAbs`. -/
def pointWall (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℕ :=
  l + pointVal2 n k l ξ

/-- Odd part of centered representative at `(k, l)`. -/
def oddPartAt (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℕ :=
  oddPart (symRepAt n k l ξ).natAbs

/-- Signed odd representative at wall `pointWall n k l ξ`. -/
def sgnUnitAt (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℤ :=
  if 0 ≤ symRepAt n k l ξ then (oddPartAt n k l ξ : ℤ) else -(oddPartAt n k l ξ : ℤ)

theorem isBlack_iff_symRepAt {n k l : ℕ} {ξ : ZMod (3 ^ n)} :
    isBlack n k l ξ ↔ k ≤ n ∧ 13 ≤ k ∧ |symRepAt n k l ξ| < (3 : ℤ) ^ (k - 12) := by
  constructor
  · rintro ⟨hk, hk13, hlt⟩
    refine ⟨hk, hk13, ?_⟩
    simpa [symRepAt, hk] using hlt
  · rintro ⟨hk, hk13, hlt⟩
    refine ⟨hk, hk13, ?_⟩
    simpa [symRepAt, hk] using hlt

theorem isWhite_iff_symRepAt {n k l : ℕ} {ξ : ZMod (3 ^ n)} :
    isWhite n k l ξ ↔ k ≤ n ∧ 13 ≤ k ∧ (3 : ℤ) ^ (k - 12) ≤ |symRepAt n k l ξ| := by
  constructor
  · rintro ⟨hk, hk13, hle⟩
    refine ⟨hk, hk13, ?_⟩
    simpa [symRepAt, hk] using hle
  · rintro ⟨hk, hk13, hle⟩
    refine ⟨hk, hk13, ?_⟩
    simpa [symRepAt, hk] using hle

/-- **Arbitrary-Jump Same-Wall Formula:** if `15 ≤ k ≤ n`, `¬ 3 ∣ ξ.val`, `(k, l)` is black
    (`|r| < 3^(k - 12)`), and `c ≤ pointVal2 n k l ξ` (even `c ≥ 20`!), then stepping to
    `(k - 2, l + c)` yields `symRepAt n (k - 2) (l + c) ξ = 2^(d - c) * sgnU`, preserving both
    `pointWall` and `oddPartAt`. -/
theorem symRep_same_wall_of_le_val2 {n k l c : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k l ξ)
    (hc : c ≤ pointVal2 n k l ξ) :
    symRepAt n (k - 2) (l + c) ξ =
        (2 : ℤ) ^ (pointVal2 n k l ξ - c) * sgnUnitAt n k l ξ ∧
      pointWall n (k - 2) (l + c) ξ = pointWall n k l ξ ∧
      oddPartAt n (k - 2) (l + c) ξ = oddPartAt n k l ξ := by
  have hk2_le : k - 2 ≤ n := by omega
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have : NeZero (3 ^ (k - 2)) := ⟨pow_ne_zero (k - 2) (by norm_num)⟩
  set r := symRepAt n k l ξ
  have hr_eq : r = symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) := by
    simp [r, symRepAt, hk]
  have hr_ne : r ≠ 0 := by
    rw [hr_eq]
    exact symRep_unit_ne_zero (by omega) hk hξ
  have hr_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
  set d := pointVal2 n k l ξ
  set u := oddPartAt n k l ξ
  have hfact : 2 ^ d * u = r.natAbs := two_pow_val2_mul_oddPart r.natAbs hr_pos
  have hu_odd : u % 2 = 1 := oddPart_odd r.natAbs hr_pos
  set sgnU := sgnUnitAt n k l ξ
  have hsgn_mul : (2 : ℤ) ^ d * sgnU = r := by
    have hnat : ((2 ^ d * u : ℕ) : ℤ) = (r.natAbs : ℤ) := congrArg Nat.cast hfact
    dsimp [sgnU, sgnUnitAt, u, oddPartAt]
    change (2 : ℤ) ^ d * (if 0 ≤ r then (oddPart r.natAbs : ℤ) else -(oddPart r.natAbs : ℤ)) = r
    split_ifs with hr0
    · rw [Int.natAbs_of_nonneg hr0] at hnat
      push_cast at hnat ⊢; exact hnat
    · have hrneg : r ≤ 0 := le_of_not_ge hr0
      have hneg : (r.natAbs : ℤ) = -r := Int.ofNat_natAbs_of_nonpos hrneg
      rw [hneg] at hnat
      have hu_eq : (oddPart r.natAbs : ℤ) = (u : ℤ) := rfl
      rw [hu_eq]
      push_cast at hnat
      linarith
  set r' : ℤ := (2 : ℤ) ^ (d - c) * sgnU
  have hr_split : (2 : ℤ) ^ c * r' = r := by
    dsimp [r']
    calc
      (2 : ℤ) ^ c * ((2 : ℤ) ^ (d - c) * sgnU) = ((2 : ℤ) ^ c * (2 : ℤ) ^ (d - c)) * sgnU := by ring
      _ = (2 : ℤ) ^ (c + (d - c)) * sgnU := by rw [← pow_add]
      _ = (2 : ℤ) ^ d * sgnU := by rw [Nat.add_sub_cancel' hc]
      _ = r := hsgn_mul
  have hz_eq : (r' : ZMod (3 ^ (k - 2))) =
      projMod3Pow n (k - 2) hk2_le (ξ * (halfMod3Pow n) ^ (l + c)) := by
    let ψ : ZMod (3 ^ k) →+* ZMod (3 ^ (k - 2)) :=
      ZMod.castHom (pow_dvd_pow 3 (by omega)) (ZMod (3 ^ (k - 2)))
    have hrz : (r : ZMod (3 ^ (k - 2))) =
        projMod3Pow n (k - 2) hk2_le (ξ * (halfMod3Pow n) ^ l) := by
      have h1 := congrArg ψ (symRep_zmod (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)))
      rw [projMod3Pow_comp' (by omega) hk, map_intCast, ← hr_eq] at h1
      exact h1
    have hmul_z : (2 : ZMod (3 ^ (k - 2))) ^ c * (r' : ZMod (3 ^ (k - 2))) = (r : ZMod (3 ^ (k - 2))) := by
      have h := congrArg (Int.cast : ℤ → ZMod (3 ^ (k - 2))) hr_split
      push_cast at h; exact h
    have hhalf := projMod3Pow_halfMod3Pow n (k - 2) hk2_le
    have hinv : (halfMod3Pow (k - 2)) ^ c * (2 : ZMod (3 ^ (k - 2))) ^ c = 1 := by
      rw [← mul_pow, mul_comm, two_mul_halfMod3Pow, one_pow]
    calc
      (r' : ZMod (3 ^ (k - 2))) =
          ((halfMod3Pow (k - 2)) ^ c * (2 : ZMod (3 ^ (k - 2))) ^ c) * (r' : ZMod (3 ^ (k - 2))) := by
        rw [hinv, one_mul]
      _ = (halfMod3Pow (k - 2)) ^ c * ((2 : ZMod (3 ^ (k - 2))) ^ c * (r' : ZMod (3 ^ (k - 2)))) :=
        mul_assoc _ _ _
      _ = (halfMod3Pow (k - 2)) ^ c * projMod3Pow n (k - 2) hk2_le (ξ * (halfMod3Pow n) ^ l) := by
        rw [hmul_z, hrz]
      _ = (halfMod3Pow (k - 2)) ^ c * (projMod3Pow n (k - 2) hk2_le ξ * (halfMod3Pow (k - 2)) ^ l) := by
        rw [map_mul, map_pow, hhalf]
      _ = projMod3Pow n (k - 2) hk2_le ξ * (halfMod3Pow (k - 2)) ^ (l + c) := by
        rw [pow_add]; ring
      _ = projMod3Pow n (k - 2) hk2_le (ξ * (halfMod3Pow n) ^ (l + c)) := by
        rw [map_mul, map_pow, hhalf]
  have h2small : 2 * |r'| < (3 ^ (k - 2) : ℤ) := by
    have hr_lt : |r| < (3 : ℤ) ^ (k - 12) := (isBlack_iff_symRepAt.mp hb).2.2
    have h2c : (1 : ℤ) ≤ (2 : ℤ) ^ c := one_le_pow₀ (by norm_num)
    have hr'_le : |r'| ≤ |r| := by
      have habs : |r| = (2 : ℤ) ^ c * |r'| := by
        rw [← hr_split, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [abs_nonneg r']
    have hk_eq : (3 : ℤ) ^ (k - 2) = 3 ^ 10 * (3 : ℤ) ^ (k - 12) := by
      rw [← pow_add, show 10 + (k - 12) = k - 2 by omega]
    have h3nn : (0 : ℤ) < (3 : ℤ) ^ (k - 12) := by positivity
    nlinarith
  have hsym_eq : symRepAt n (k - 2) (l + c) ξ = r' := by
    simp only [symRepAt, hk2_le, ↓reduceDIte]
    rw [← hz_eq]
    exact symRep_eq_of_abs_lt (3 ^ (k - 2)) r' h2small
  have hnat_eq : (symRepAt n (k - 2) (l + c) ξ).natAbs = 2 ^ (d - c) * u := by
    rw [hsym_eq]
    have hu_abs : sgnU.natAbs = u := by
      dsimp [sgnU, sgnUnitAt]
      split_ifs
      · exact Int.natAbs_natCast u
      · rw [Int.natAbs_neg]; exact Int.natAbs_natCast u
    have h2nat : ((2 : ℤ) ^ (d - c)).natAbs = 2 ^ (d - c) := by
      have hpow : (2 : ℤ) ^ (d - c) = ((2 ^ (d - c) : ℕ) : ℤ) := by push_cast; rfl
      rw [hpow]; exact Int.natAbs_natCast _
    dsimp [r']
    rw [Int.natAbs_mul, hu_abs, h2nat]
  refine ⟨hsym_eq, ?_, ?_⟩
  · have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by omega
    have hnat_pos : 0 < (symRepAt n (k - 2) (l + c) ξ).natAbs := by rw [hnat_eq]; exact Nat.mul_pos (pow_pos (by decide) _) hu_pos
    have hf_next : 2 ^ pointVal2 n (k - 2) (l + c) ξ * oddPartAt n (k - 2) (l + c) ξ =
        2 ^ (d - c) * u := by
      rw [← hnat_eq]
      exact two_pow_val2_mul_oddPart _ hnat_pos
    have hodd_next : oddPartAt n (k - 2) (l + c) ξ % 2 = 1 :=
      oddPart_odd _ hnat_pos
    have hd_next : pointVal2 n (k - 2) (l + c) ξ = d - c := by
      rcases two_pow_mul_odd_eq_cancel' hodd_next hu_odd hf_next with ⟨hdeq, _⟩
      exact hdeq
    unfold pointWall
    rw [hd_next]
    omega
  · have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by omega
    have hnat_pos : 0 < (symRepAt n (k - 2) (l + c) ξ).natAbs := by rw [hnat_eq]; exact Nat.mul_pos (pow_pos (by decide) _) hu_pos
    have hf_next : 2 ^ pointVal2 n (k - 2) (l + c) ξ * oddPartAt n (k - 2) (l + c) ξ =
        2 ^ (d - c) * u := by
      rw [← hnat_eq]
      exact two_pow_val2_mul_oddPart _ hnat_pos
    have hodd_next : oddPartAt n (k - 2) (l + c) ξ % 2 = 1 :=
      oddPart_odd _ hnat_pos
    rcases two_pow_mul_odd_eq_cancel' hodd_next hu_odd hf_next with ⟨_, hueq⟩
    exact hueq

private theorem summable_diag_pair_weights' (B : ℝ) :
    Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * B) := by
  have h1 := (summable_pair_pow_ratio (t := (1 : ℝ)) (by norm_num) (by norm_num)).mul_right B
  simpa using h1

/-- **Single-Step White-Moat Domination:** for every `d : ℕ`, skipping past the 19-unit white moat
    (`c ≥ d + 20`) has at most `1 / 1000` (hence `≤ 1 / 2`) the probability of landing inside
    the white moat `[d + 1, d + 19]`. -/
theorem geomPairExpect_moat_skip_le (d : ℕ) :
    2 * geomPairExpect (fun c => if d + 20 ≤ c then 1 else 0) ≤
      geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then 1 else 0) := by
  have hpt : ((d + 1 : ℝ) * (1 / 2 : ℝ) ^ (d + 2)) ≤
      geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then 1 else 0) := by
    unfold geomPairExpect
    have hs : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
        (if d + 1 ≤ s + 2 ∧ s + 2 ≤ d + 19 then (1 : ℝ) else 0)) := by
      refine Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights' 1)
        (Filter.Eventually.of_forall fun s => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      split_ifs <;> simp <;> positivity
    have hle := hs.le_tsum d fun s _ => by positivity
    simpa [show d + 1 ≤ d + 2 ∧ d + 2 ≤ d + 19 by omega] using hle
  have htail : geomPairExpect (fun c => if d + 20 ≤ c then 1 else 0) ≤
      80 * (1 / 2 : ℝ) ^ 18 * ((d + 1 : ℝ) * (1 / 2 : ℝ) ^ (d + 2)) := by
    unfold geomPairExpect
    have hs_tail : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
        (if d + 20 ≤ s + 2 then (1 : ℝ) else 0)) := by
      refine Summable.of_norm_bounded_eventually_nat (summable_diag_pair_weights' 1)
        (Filter.Eventually.of_forall fun s => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      split_ifs <;> simp <;> positivity
    have hshift :
        (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
            (if d + 20 ≤ s + 2 then (1 : ℝ) else 0)) =
          ∑' u : ℕ, (((u + d + 18 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (u + d + 18 + 2) := by
      rw [← hs_tail.sum_add_tsum_nat_add (d + 18)]
      have hzero : ∑ s ∈ Finset.range (d + 18), ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
          (if d + 20 ≤ s + 2 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun s hs => by
          have := Finset.mem_range.mp hs
          have hlt : ¬ d + 20 ≤ s + 2 := by omega
          simp [hlt]
      rw [hzero, zero_add]
      congr 1; funext u
      have hge : d + 20 ≤ u + (d + 18) + 2 := by omega
      rw [if_pos hge, mul_one, show u + (d + 18) = u + d + 18 by omega]
    rw [hshift]
    have hlin : ∀ u : ℕ, (((u + d + 18 : ℕ) : ℝ) + 1) ≤ (d + 1 : ℝ) * (20 * (3 / 2 : ℝ) ^ u) := by
      intro u
      have hu : (u : ℝ) + 19 ≤ 20 * (3 / 2 : ℝ) ^ u := by
        induction u with
        | zero => norm_num
        | succ u ih =>
          have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ u := one_le_pow₀ (by norm_num)
          rw [Nat.cast_succ, pow_succ']
          linarith
      have hd1 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      push_cast
      nlinarith
    have hdom_sum : Summable (fun u : ℕ =>
        ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * (3 / 4 : ℝ) ^ u) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hterm_le : ∀ u : ℕ,
        (((u + d + 18 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (u + d + 18 + 2) ≤
          ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * (3 / 4 : ℝ) ^ u := by
      intro u
      have h1 := mul_le_mul_of_nonneg_right (hlin u)
        (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (u + d + 18 + 2))
      refine le_trans h1 ?_
      have hpow_eq : (1 / 2 : ℝ) ^ (u + d + 18 + 2) = (1 / 2 : ℝ) ^ (d + 20) * (1 / 2 : ℝ) ^ u := by
        rw [show u + d + 18 + 2 = (d + 20) + u by omega, pow_add]
      have h34 : (3 / 2 : ℝ) ^ u * (1 / 2 : ℝ) ^ u = (3 / 4 : ℝ) ^ u := by
        rw [← mul_pow]; norm_num
      exact le_of_eq (calc
        ((d + 1 : ℝ) * (20 * (3 / 2 : ℝ) ^ u)) * (1 / 2 : ℝ) ^ (u + d + 18 + 2)
            = ((d + 1 : ℝ) * (20 * (3 / 2 : ℝ) ^ u)) * ((1 / 2 : ℝ) ^ (d + 20) * (1 / 2 : ℝ) ^ u) := by
              rw [hpow_eq]
        _ = ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * ((3 / 2 : ℝ) ^ u * (1 / 2 : ℝ) ^ u) := by ring
        _ = ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * (3 / 4 : ℝ) ^ u := by rw [h34])
    have hs_lhs : Summable (fun u : ℕ =>
        (((u + d + 18 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (u + d + 18 + 2)) :=
      Summable.of_nonneg_of_le (fun u => by positivity) hterm_le hdom_sum
    refine le_trans (hs_lhs.tsum_le_tsum hterm_le hdom_sum) ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have hsplit_half : (1 / 2 : ℝ) ^ (d + 20) = (1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ (d + 2) := by
      rw [show d + 20 = 18 + (d + 2) by omega, pow_add]
    rw [hsplit_half]
    norm_num; ring_nf; exact le_rfl
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (d + 2)]

noncomputable instance (n k l : ℕ) (ξ : ZMod (3 ^ n)) : Decidable (isBlack n k l ξ) :=
  Classical.propDecidable _

/-- Number of wall-moat skips `c_j ≥ d_j + 20` along black steps `j < cs.length - 1`. -/
def moatSkipCount (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | c₁ :: c₂ :: cs =>
    (if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ + 20 ≤ c₁ then 1 else 0) +
      moatSkipCount n (t + 2) (L + c₁) ξ (c₂ :: cs)

/-- Pointwise `{2, 1/2, 1}` supermartingale multiplier for wall-moat skips along `List ℕ`. -/
def moatMartingaleProd (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℝ
  | [] => 1
  | [_] => 1
  | c₁ :: c₂ :: cs =>
    let stepMul : ℝ :=
      if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ + 20 ≤ c₁ then 2
      else if isWhite n (n - (t + 2)) (L + 2 + c₁) ξ then (1 / 2 : ℝ)
      else 1
    stepMul * moatMartingaleProd n (t + 2) (L + c₁) ξ (c₂ :: cs)

private theorem moatMartingaleProd_nonneg (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    0 ≤ moatMartingaleProd n t L ξ cs := by
  induction cs generalizing t L with
  | nil => simp [moatMartingaleProd]
  | cons c₁ rest ih =>
    cases rest with
    | nil => simp [moatMartingaleProd]
    | cons c₂ cs =>
      simp only [moatMartingaleProd]
      refine mul_nonneg (by split_ifs <;> norm_num) (ih (t + 2) (L + c₁))

private theorem moatMartingaleProd_le_two_pow (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    moatMartingaleProd n t L ξ cs ≤ (2 : ℝ) ^ cs.length := by
  induction cs generalizing t L with
  | nil => simp [moatMartingaleProd]
  | cons c₁ rest ih =>
    cases rest with
    | nil => simp [moatMartingaleProd]
    | cons c₂ cs =>
      simp only [moatMartingaleProd]
      have h1 : (if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ + 20 ≤ c₁ then (2 : ℝ)
          else if isWhite n (n - (t + 2)) (L + 2 + c₁) ξ then (1 / 2 : ℝ)
          else 1) ≤ 2 := by split_ifs <;> norm_num
      have h2 := ih (t + 2) (L + c₁)
      have hmul := mul_le_mul h1 h2 (moatMartingaleProd_nonneg _ _ _ _ _) (by norm_num)
      exact le_trans hmul (le_of_eq (by simp only [List.length_cons, pow_succ']))

theorem geomPairTupleExpect_congr_len_real (m : ℕ) (G₁ G₂ : List ℕ → ℝ)
    (h : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → G₁ cs = G₂ cs) :
    geomPairTupleExpect m G₁ = geomPairTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero => exact h [] rfl (fun _ hc => by simp at hc)
  | succ m ih =>
    simp only [geomPairTupleExpect]
    unfold geomPairExpect
    congr 1; funext s; congr 1
    exact ih (fun cs => G₁ ((s + 2) :: cs)) (fun cs => G₂ ((s + 2) :: cs)) fun cs hl h2 =>
      h ((s + 2) :: cs) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]

theorem geomPairTupleExpect_moatMartingale_le_one (n t L m : ℕ) (htm : t + 2 * m + 15 ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    geomPairTupleExpect m (moatMartingaleProd n t L ξ) ≤ 1 := by
  induction m generalizing t L with
  | zero => simp [geomPairTupleExpect, moatMartingaleProd]
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, geomPairTupleExpect]
      have heq : geomPairExpect (fun c => moatMartingaleProd n t L ξ [c]) = 1 := by
        simpa [moatMartingaleProd] using geomPairExpect_const_one
      exact le_of_eq heq
    | succ m' =>
      set m₁ := m' + 1
      let stepFn : ℕ → ℝ := fun c =>
        if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ + 20 ≤ c then 2
        else if isWhite n (n - (t + 2)) (L + 2 + c) ξ then (1 / 2 : ℝ)
        else 1
      have hstep_bd : ∀ c, 2 ≤ c → 0 ≤ stepFn c ∧ stepFn c ≤ 2 := fun c _ => by
        dsimp [stepFn]; split_ifs <;> constructor <;> norm_num
      have hrec : ∀ c : ℕ, 2 ≤ c →
          geomPairTupleExpect m₁ (fun cs => moatMartingaleProd n t L ξ (c :: cs)) ≤ stepFn c := by
        intro c _
        have hcon : geomPairTupleExpect m₁ (fun cs => moatMartingaleProd n t L ξ (c :: cs)) =
            geomPairTupleExpect m₁ (fun cs => stepFn c * moatMartingaleProd n (t + 2) (L + c) ξ cs) := by
          refine geomPairTupleExpect_congr_len_real m₁ _ _ fun cs hlen _ => ?_
          cases cs with
          | nil => simp [m₁] at hlen
          | cons c₂ cs' => rfl
        rw [hcon, geomPairTupleExpect_mul_const]
        have hih := ih (t + 2) (L + c) (by omega)
        have hnn : 0 ≤ stepFn c := (hstep_bd c (by omega)).1
        nlinarith
      have hmono : geomPairTupleExpect (m₁ + 1) (moatMartingaleProd n t L ξ) ≤ geomPairExpect stepFn := by
        simp only [geomPairTupleExpect]
        refine geomPairExpect_mono_of_bounded (2 ^ (m₁ + 1)) _ _ ?_ ?_ hrec
        · intro c _
          refine ⟨geomPairTupleExpect_nonneg fun _ _ _ => moatMartingaleProd_nonneg _ _ _ _ _,
            geomPairTupleExpect_le_const m₁ (2 ^ (m₁ + 1)) (by positivity) _ fun cs hlen _ => ?_⟩
          refine ⟨moatMartingaleProd_nonneg _ _ _ _ _, ?_⟩
          calc
            moatMartingaleProd n t L ξ (c :: cs) ≤ (2 : ℝ) ^ (c :: cs).length :=
              moatMartingaleProd_le_two_pow _ _ _ _ _
            _ = (2 : ℝ) ^ (m₁ + 1) := by simp [hlen]
        · intro c hc
          have h2pow : (2 : ℝ) ≤ 2 ^ (m₁ + 1) := by
            have : 1 ≤ m₁ + 1 := by omega
            exact_mod_cast Nat.le_self_pow (by omega : m₁ + 1 ≠ 0) 2
          exact ⟨(hstep_bd c hc).1, le_trans (hstep_bd c hc).2 h2pow⟩
      refine le_trans hmono ?_
      by_cases hb : isBlack n (n - t) (L + 2) ξ
      · set d := pointVal2 n (n - t) (L + 2) ξ
        have hk_le : n - t ≤ n := Nat.sub_le n t
        have hk15 : 15 ≤ n - t := by omega
        have hrbd : |symRep (3 ^ (n - t)) (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + 2)))| <
            (3 : ℤ) ^ ((n - t) - 12) := by
          simpa [symRepAt, hk_le] using (isBlack_iff_symRepAt.mp hb).2.2
        have hr_lt_k1 : |symRep (3 ^ (n - t)) (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + 2)))| <
            (3 : ℤ) ^ ((n - t) - 1) := by
          refine lt_of_lt_of_le hrbd ?_
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hcw := black_canonical_wall (by omega : 1 ≤ n - t) hk_le hξ hr_lt_k1
        have hu_odd : oddPart (symRep (3 ^ (n - t))
            (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + 2)))).natAbs % 2 = 1 := hcw.1
        have hd_eq : d = val2 (symRep (3 ^ (n - t))
            (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + 2)))).natAbs := by
          simp [d, pointVal2, symRepAt, hk_le]
        have hwall_eq := hcw.2.2
        rw [← hd_eq] at hwall_eq
        set u := oddPart (symRep (3 ^ (n - t))
            (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + 2)))).natAbs
        have hwall_odd : (symRep (3 ^ (n - t))
            (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + 2 + d)))).natAbs % 2 = 1 := by
          rw [hwall_eq]
          have : (if 0 ≤ symRep (3 ^ (n - t)) (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + 2)))
              then (u : ℤ) else -(u : ℤ)).natAbs = u := by split_ifs <;> simp
          rw [this]; exact hu_odd
        have hwall_bd : |symRep (3 ^ (n - t))
            (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + 2 + d)))| < (3 : ℤ) ^ ((n - t) - 12) := by
          rw [hwall_eq]
          have h1 : |(if 0 ≤ symRep (3 ^ (n - t)) (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + 2)))
              then (u : ℤ) else -(u : ℤ))| = (u : ℤ) := by split_ifs <;> simp
          rw [h1]
          have hfact := two_pow_val2_mul_oddPart
            (symRep (3 ^ (n - t)) (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + 2)))).natAbs
            (Int.natAbs_pos.mpr (symRep_unit_ne_zero (by omega) hk_le hξ))
          rw [← hd_eq] at hfact
          have hule : (u : ℤ) ≤ |symRep (3 ^ (n - t)) (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + 2)))| := by
            have h2p : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
            have hunat : u ≤ (symRep (3 ^ (n - t)) (projMod3Pow n (n - t) hk_le (ξ * (halfMod3Pow n) ^ (L + 2)))).natAbs := by
              rw [← hfact]; exact Nat.le_mul_of_pos_left u h2p
            rw [← Int.natCast_natAbs]
            exact_mod_cast hunat
          exact lt_of_le_of_lt hule hrbd
        have hwhite_moat : ∀ c, d + 1 ≤ c → c ≤ d + 19 → isWhite n (n - (t + 2)) (L + 2 + c) ξ := by
          intro c hc1 hc19
          have hwm := white_moat_right_of_wall hk15 hk_le (show 1 ≤ c - d by omega) (show c - d ≤ 19 by omega)
            ξ hwall_odd hwall_bd
          have hksub : n - t - 2 = n - (t + 2) := by omega
          have hlsub : L + 2 + d + (c - d) = L + 2 + c := by omega
          have hwm' : |symRepAt n (n - (t + 2)) (L + 2 + c) ξ| ≥ (3 : ℤ) ^ ((n - (t + 2)) - 12) := by
            have heq_sym : symRepAt n (n - (t + 2)) (L + 2 + c) ξ =
                symRep (3 ^ (n - t - 2)) (projMod3Pow n (n - t - 2) (by omega)
                  (ξ * (halfMod3Pow n) ^ (L + 2 + d + (c - d)))) := by
              have hcongr : ∀ {k₁ k₂ l₁ l₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n),
                  k₁ = k₂ → l₁ = l₂ →
                  symRep (3 ^ k₁) (projMod3Pow n k₁ hk₁ (ξ * (halfMod3Pow n) ^ l₁)) =
                    symRep (3 ^ k₂) (projMod3Pow n k₂ hk₂ (ξ * (halfMod3Pow n) ^ l₂)) := by
                intro k₁ k₂ l₁ l₂ _ _ hk_eq hl_eq
                subst hk_eq; subst hl_eq; rfl
              simp only [symRepAt, show n - (t + 2) ≤ n by omega, ↓reduceDIte]
              exact hcongr (by omega) (by omega) hksub.symm hlsub.symm
            rw [heq_sym, ← hksub]
            simpa [show n - t - 14 = n - t - 2 - 12 by omega] using hwm
          exact isWhite_iff_symRepAt.mpr ⟨by omega, by omega, hwm'⟩
        have hstep_le : ∀ c, 2 ≤ c →
            stepFn c ≤ 1 + (if d + 20 ≤ c then (1 : ℝ) else 0) -
              (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0) := by
          intro c _
          dsimp [stepFn]
          by_cases h20 : d + 20 ≤ c
          · have h1 : isBlack n (n - t) (L + 2) ξ ∧ d + 20 ≤ c := ⟨hb, h20⟩
            rw [if_pos h1, if_pos h20, if_neg (by omega)]; norm_num
          · have h1 : ¬ (isBlack n (n - t) (L + 2) ξ ∧ d + 20 ≤ c) := fun h => h20 h.2
            rw [if_neg h1, if_neg h20]
            by_cases hm : d + 1 ≤ c ∧ c ≤ d + 19
            · rw [if_pos (hwhite_moat c hm.1 hm.2), if_pos hm]; norm_num
            · rw [if_neg hm]; split_ifs <;> norm_num
        have hskip_bd : geomPairExpect (fun c => (1 : ℝ) + (if d + 20 ≤ c then 1 else 0)) =
            1 + geomPairExpect (fun c => if d + 20 ≤ c then 1 else 0) := by
          have h := geomPairExpect_add_of_bounded 1 (fun _ => (1 : ℝ)) (fun c => if d + 20 ≤ c then 1 else 0)
            (fun _ _ => ⟨by norm_num, by norm_num⟩) (fun _ _ => by split_ifs <;> constructor <;> norm_num)
          simpa [geomPairExpect_const_one] using h
        have hhalf_moat : geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0) =
            (1 / 2 : ℝ) * geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then 1 else 0) := by
          have heq : (fun c : ℕ => if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0) =
              fun c => (1 / 2 : ℝ) * (if d + 1 ≤ c ∧ c ≤ d + 19 then 1 else 0) := by
            funext c; split_ifs <;> ring
          rw [heq, geomPairExpect_mul_left]
        have hstep_split : ∀ c, 2 ≤ c →
            stepFn c + (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0) ≤
              (1 : ℝ) + (if d + 20 ≤ c then 1 else 0) := by
          intro c hc; linarith [hstep_le c hc]
        have hsum_step : geomPairExpect (fun c => stepFn c + (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0)) =
            geomPairExpect stepFn + geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0) :=
          geomPairExpect_add_of_bounded 2 stepFn (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0)
            hstep_bd (fun _ _ => by split_ifs <;> constructor <;> norm_num)
        have hmono_step :
            geomPairExpect (fun c => stepFn c + (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0)) ≤
              geomPairExpect (fun c => (1 : ℝ) + (if d + 20 ≤ c then 1 else 0)) := by
          refine geomPairExpect_mono_of_bounded 3 _ _ ?_ ?_ hstep_split
          · intro c hc
            refine ⟨add_nonneg (hstep_bd c hc).1 (by split_ifs <;> norm_num), ?_⟩
            have h1 : (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
            linarith [(hstep_bd c hc).2]
          · intro c _
            split_ifs <;> constructor <;> norm_num
        rw [hsum_step, hskip_bd, hhalf_moat] at hmono_step
        have hms := geomPairExpect_moat_skip_le d
        linarith
      · have hle1 : ∀ c, 2 ≤ c → stepFn c ≤ 1 := fun c _ => by
          dsimp [stepFn]
          have h1 : ¬ (isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ + 20 ≤ c) :=
            fun h => hb h.1
          rw [if_neg h1]
          split_ifs <;> norm_num
        exact geomPairExpect_le_const 1 (by norm_num) stepFn fun c hc => ⟨(hstep_bd c hc).1, hle1 c hc⟩

/-- Number of white indices `1 ≤ j < cs.length` (matched 1-to-1 by the `1/2` steps in `moatMartingaleProd`). -/
def whiteTailCount (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | c₁ :: c₂ :: cs =>
    (if isWhite n (n - (t + 2)) (L + 2 + c₁) ξ then 1 else 0) +
      whiteTailCount n (t + 2) (L + c₁) ξ (c₂ :: cs)

private theorem whiteTailCount_le_whiteCount (n t L : ℕ) (ξ : ZMod (3 ^ n)) (l : List ℕ) :
    whiteTailCount n t L ξ l ≤ whiteCount n t L ξ l := by
  induction l generalizing t L with
  | nil => simp [whiteTailCount, whiteCount]
  | cons c₁ rest ih =>
    cases rest with
    | nil => simp [whiteTailCount, whiteCount]
    | cons c₂ cs =>
      have hwc1 : whiteCount n t L ξ (c₁ :: c₂ :: cs) =
          (if isWhite n (n - t) (L + 2) ξ then 1 else 0) +
            whiteCount n (t + 2) (L + c₁) ξ (c₂ :: cs) := rfl
      have hwc2 : whiteCount n (t + 2) (L + c₁) ξ (c₂ :: cs) =
          (if isWhite n (n - (t + 2)) (L + c₁ + 2) ξ then 1 else 0) +
            whiteCount n (t + 2 + 2) (L + c₁ + c₂) ξ cs := rfl
      cases cs with
      | nil =>
        simp only [whiteTailCount, hwc1, hwc2, whiteCount, add_zero]
        have heq : L + 2 + c₁ = L + c₁ + 2 := by omega
        rw [heq]; omega
      | cons c₃ cs' =>
        have hih := ih (t + 2) (L + c₁)
        simp only [whiteTailCount, hwc1]
        have hsub : whiteTailCount n (t + 2) (L + c₁) ξ (c₂ :: c₃ :: cs') ≤
            whiteCount n (t + 2 + 2) (L + c₁ + c₂) ξ (c₃ :: cs') := by
          -- Notice `whiteTailCount` on `c₂ :: c₃ :: cs'` counts `step 2`..`last`, which equals `whiteCount` on `(t+4, ...)`!
          have hwt_eq : ∀ (t₀ L₀ : ℕ) (l₀ : List ℕ) (c₀ : ℕ),
              whiteTailCount n t₀ L₀ ξ (c₀ :: l₀) ≤ whiteCount n (t₀ + 2) (L₀ + c₀) ξ l₀ := by
            intro t₀ L₀ l₀
            induction l₀ generalizing t₀ L₀ with
            | nil => intro _; simp [whiteTailCount, whiteCount]
            | cons a₀ as₀ ihl =>
              intro c₀
              have hw_a : whiteCount n (t₀ + 2) (L₀ + c₀) ξ (a₀ :: as₀) =
                  (if isWhite n (n - (t₀ + 2)) (L₀ + c₀ + 2) ξ then 1 else 0) +
                    whiteCount n (t₀ + 2 + 2) (L₀ + c₀ + a₀) ξ as₀ := rfl
              rw [whiteTailCount, hw_a, show L₀ + 2 + c₀ = L₀ + c₀ + 2 by omega]
              exact Nat.add_le_add_left (ihl (t₀ + 2) (L₀ + c₀) a₀) _
          have h0 := hwt_eq (t + 2) (L + c₁) (c₃ :: cs') c₂
          simpa [whiteTailCount, show L + 2 + c₁ = L + c₁ + 2 by omega, hwc2] using h0
        have heq : L + 2 + c₁ = L + c₁ + 2 := by omega
        rw [heq]
        have hw_step2 : (if isWhite n (n - (t + 2)) (L + c₁ + 2) ξ then 1 else 0) ≤
            whiteCount n (t + 2) (L + c₁) ξ (c₂ :: c₃ :: cs') := by
          rw [hwc2]; exact Nat.le_add_right _ _
        --Wait: in `whiteTailCount (c₁ :: c₂ :: c₃ :: cs')`, the head is `isWhite(t+2)` and the tail is `whiteTailCount(t+2, c₂ :: c₃ :: cs')`!
        -- So `whiteTailCount(c₁ :: c₂ :: c₃ :: cs') = isWhite(t+2) + whiteTailCount(t+2, c₂ :: c₃ :: cs')` <= `isWhite(t+2) + whiteCount(t+4, c₃ :: cs') = whiteCount(t+2, c₂ :: c₃ :: cs')` <= `whiteCount(t, c₁ :: c₂ :: c₃ :: cs')`!
        calc
          (if isWhite n (n - (t + 2)) (L + c₁ + 2) ξ then 1 else 0) +
              whiteTailCount n (t + 2) (L + c₁) ξ (c₂ :: c₃ :: cs')
              ≤ (if isWhite n (n - (t + 2)) (L + c₁ + 2) ξ then 1 else 0) +
                  whiteCount n (t + 2 + 2) (L + c₁ + c₂) ξ (c₃ :: cs') :=
                Nat.add_le_add_left hsub _
          _ = whiteCount n (t + 2) (L + c₁) ξ (c₂ :: c₃ :: cs') := hwc2.symm
          _ ≤ (if isWhite n (n - t) (L + 2) ξ then 1 else 0) +
                whiteCount n (t + 2) (L + c₁) ξ (c₂ :: c₃ :: cs') := Nat.le_add_left _ _

/-- **White-Moat Wall-Exit Tail (`whiteCount < R ∧ moatSkips ≥ R + B`):**
    bounded cleanly by `(1 / 2) ^ B` using the `{2, 1/2, 1}` supermartingale. -/
theorem geomPairTupleExpect_whiteLt_moat_tail (n t L m R B : ℕ) (htm : t + 2 * m + 15 ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    geomPairTupleExpect m (fun cs =>
        if whiteCount n t L ξ cs < R ∧ R + B ≤ moatSkipCount n t L ξ cs then 1 else 0) ≤
      (1 / 2 : ℝ) ^ B := by
  have hmart := geomPairTupleExpect_moatMartingale_le_one n t L m htm hξ
  have hprod_lb : ∀ (t' L' : ℕ) (l : List ℕ),
      (2 : ℝ) ^ (moatSkipCount n t' L' ξ l) *
          (1 / 2 : ℝ) ^ (whiteTailCount n t' L' ξ l) ≤
        moatMartingaleProd n t' L' ξ l := by
    intro t' L' l
    induction l generalizing t' L' with
    | nil => simp [moatMartingaleProd, moatSkipCount, whiteTailCount]
    | cons c₁ rest ih =>
      cases rest with
      | nil => simp [moatMartingaleProd, moatSkipCount, whiteTailCount]
      | cons c₂ cs' =>
        have ih' := ih (t' + 2) (L' + c₁)
        rw [moatSkipCount, whiteTailCount, moatMartingaleProd]
        set d' := pointVal2 n (n - t') (L' + 2) ξ
        by_cases hskip : isBlack n (n - t') (L' + 2) ξ ∧ d' + 20 ≤ c₁
        · rw [if_pos hskip, if_pos hskip]
          have hwt_le : whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') ≤
              (if isWhite n (n - (t' + 2)) (L' + 2 + c₁) ξ then 1 else 0) +
                whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') := Nat.le_add_left _ _
          have hhalf : (1 / 2 : ℝ) ^ ((if isWhite n (n - (t' + 2)) (L' + 2 + c₁) ξ then 1 else 0) +
              whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs')) ≤
              (1 / 2 : ℝ) ^ whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hwt_le
          rw [add_comm 1 (moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs')), pow_add, pow_one]
          calc
            (2 : ℝ) ^ moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') * 2 *
                (1 / 2 : ℝ) ^ ((if isWhite n (n - (t' + 2)) (L' + 2 + c₁) ξ then 1 else 0) +
                  whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs'))
                ≤ 2 * ((2 : ℝ) ^ moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') *
                    (1 / 2 : ℝ) ^ whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs')) := by
                  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs'))]
            _ ≤ 2 * moatMartingaleProd n (t' + 2) (L' + c₁) ξ (c₂ :: cs') := by nlinarith
        · rw [if_neg hskip, if_neg hskip, zero_add]
          by_cases hwn : isWhite n (n - (t' + 2)) (L' + 2 + c₁) ξ
          · rw [if_pos hwn, if_pos hwn, add_comm 1 _, pow_add, pow_one]
            calc
              (2 : ℝ) ^ moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') *
                  ((1 / 2 : ℝ) ^ whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') * (1 / 2))
                  = (1 / 2 : ℝ) * ((2 : ℝ) ^ moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') *
                      (1 / 2 : ℝ) ^ whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs')) := by ring
              _ ≤ (1 / 2 : ℝ) * moatMartingaleProd n (t' + 2) (L' + c₁) ξ (c₂ :: cs') := by nlinarith
          · rw [if_neg hwn, if_neg hwn, zero_add, one_mul]
            exact ih'
  have hpoint : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
      (if whiteCount n t L ξ cs < R ∧ R + B ≤ moatSkipCount n t L ξ cs then (1 : ℝ) else 0) ≤
        (1 / 2 : ℝ) ^ B * moatMartingaleProd n t L ξ cs := by
    intro cs _ _
    by_cases hcond : whiteCount n t L ξ cs < R ∧ R + B ≤ moatSkipCount n t L ξ cs
    · rw [if_pos hcond]
      have hwt := le_trans (whiteTailCount_le_whiteCount n t L ξ cs) (Nat.le_of_lt hcond.1)
      have hhalf_ge : (1 / 2 : ℝ) ^ R ≤ (1 / 2 : ℝ) ^ whiteTailCount n t L ξ cs :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hwt
      have h2_ge : (2 : ℝ) ^ (R + B) ≤ (2 : ℝ) ^ moatSkipCount n t L ξ cs :=
        pow_le_pow_right₀ (by norm_num) hcond.2
      have hprod1 : (2 : ℝ) ^ B ≤
          (2 : ℝ) ^ moatSkipCount n t L ξ cs * (1 / 2 : ℝ) ^ whiteTailCount n t L ξ cs := by
        have hbase : (2 : ℝ) ^ (R + B) * (1 / 2 : ℝ) ^ R = (2 : ℝ) ^ B := by
          rw [pow_add]; calc (2 : ℝ) ^ R * (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ R = ((2 : ℝ) * (1 / 2)) ^ R * (2 : ℝ) ^ B := by rw [mul_pow]; ring
            _ = (2 : ℝ) ^ B := by norm_num
        calc
          (2 : ℝ) ^ B = (2 : ℝ) ^ (R + B) * (1 / 2 : ℝ) ^ R := hbase.symm
          _ ≤ (2 : ℝ) ^ moatSkipCount n t L ξ cs * (1 / 2 : ℝ) ^ whiteTailCount n t L ξ cs :=
            mul_le_mul h2_ge hhalf_ge (by positivity) (by positivity)
      have hprod2 := le_trans hprod1 (hprod_lb t L cs)
      have h12 : (1 / 2 : ℝ) ^ B * (2 : ℝ) ^ B = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) B]
    · rw [if_neg hcond]
      exact mul_nonneg (by positivity) (moatMartingaleProd_nonneg _ _ _ _ _)
  have hmono :
      geomPairTupleExpect m (fun cs =>
          if whiteCount n t L ξ cs < R ∧ R + B ≤ moatSkipCount n t L ξ cs then 1 else 0) ≤
        geomPairTupleExpect m (fun cs => (1 / 2 : ℝ) ^ B * moatMartingaleProd n t L ξ cs) := by
    refine geomPairTupleExpect_mono_of_bounded m (2 ^ m) _ _
      (fun _ _ _ => ⟨by split_ifs <;> norm_num, by
        split_ifs
        · exact mod_cast Nat.one_le_pow m 2 (by decide)
        · positivity⟩)
      (fun cs hlen _ =>
        ⟨mul_nonneg (by positivity) (moatMartingaleProd_nonneg _ _ _ _ _), by
          have h1 : (1 / 2 : ℝ) ^ B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have h2 := moatMartingaleProd_le_two_pow n t L ξ cs
          rw [hlen] at h2
          calc
            (1 / 2 : ℝ) ^ B * moatMartingaleProd n t L ξ cs ≤ 1 * (2 : ℝ) ^ m :=
              mul_le_mul h1 h2 (moatMartingaleProd_nonneg _ _ _ _ _) (by positivity)
            _ = (2 : ℝ) ^ m := one_mul _⟩)
      hpoint
  rw [geomPairTupleExpect_mul_const] at hmono
  exact le_trans hmono (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) B])

/-- Online prefix-measurable wall-slab epoch state machine along `List ℕ`. -/
structure EpochState where
  step : ℕ
  pos : ℕ
  curEp : ℕ
  nextIdx : ℕ
  inEpoch : Bool
  curStart : ℕ
  curWall : ℕ
  curWidth : ℕ
  justEntered : Bool
  deriving DecidableEq

/-- Initial epoch state at index `0` of `(n, t, L, ξ)`. -/
def initEpochState (n t L : ℕ) (ξ : ZMod (3 ^ n)) : EpochState :=
  if isBlack n (n - t) (L + 2) ξ then
    { step := 0
      pos := 0
      curEp := 0
      nextIdx := 1
      inEpoch := true
      curStart := 0
      curWall := pointWall n (n - t) (L + 2) ξ
      curWidth := pointVal2 n (n - t) (L + 2) ξ
      justEntered := true }
  else
    { step := 0
      pos := 0
      curEp := 0
      nextIdx := 0
      inEpoch := false
      curStart := 0
      curWall := 0
      curWidth := 0
      justEntered := false }

/-- Transition one pair-sum `c` in `EpochState`. -/
def stepEpochState (n t L : ℕ) (ξ : ZMod (3 ^ n)) (st : EpochState) (c : ℕ) : EpochState :=
  let step' := st.step + 1
  let pos' := st.pos + c
  let k' := n - (t + 2 * step')
  let l' := L + 2 + pos'
  if st.inEpoch && decide (l' ≤ st.curWall) then
    { st with step := step', pos := pos', justEntered := false }
  else if isBlack n k' l' ξ then
    { step := step'
      pos := pos'
      curEp := st.nextIdx
      nextIdx := st.nextIdx + 1
      inEpoch := true
      curStart := step'
      curWall := pointWall n k' l' ξ
      curWidth := pointVal2 n k' l' ξ
      justEntered := true }
  else
    { st with step := step', pos := pos', inEpoch := false, justEntered := false }

/-- Run `EpochState` along a prefix `pref : List ℕ`. -/
def runEpochState (n t L : ℕ) (ξ : ZMod (3 ^ n)) (pref : List ℕ) : EpochState :=
  pref.foldl (stepEpochState n t L ξ) (initEpochState n t L ξ)

/-- Prefix-measurable indicator firing strictly once at `pref = cs.take s_x`. -/
def isEpochStartAt (n t L : ℕ) (ξ : ZMod (3 ^ n)) (x : ℕ) (pref : List ℕ) : Bool :=
  let st := runEpochState n t L ξ pref
  st.justEntered && decide (st.curEp = x)

theorem runEpochState_step_pos (n t L : ℕ) (ξ : ZMod (3 ^ n)) (pref : List ℕ) :
    (runEpochState n t L ξ pref).step = pref.length ∧
      (runEpochState n t L ξ pref).pos = pref.sum := by
  have hgen : ∀ (st : EpochState) (l : List ℕ),
      (l.foldl (stepEpochState n t L ξ) st).step = st.step + l.length ∧
      (l.foldl (stepEpochState n t L ξ) st).pos = st.pos + l.sum := by
    intro st l
    induction l generalizing st with
    | nil => simp
    | cons c l ih =>
      simp only [List.foldl_cons, List.length_cons, List.sum_cons]
      have hst : (stepEpochState n t L ξ st c).step = st.step + 1 ∧
          (stepEpochState n t L ξ st c).pos = st.pos + c := by
        dsimp [stepEpochState]
        split_ifs <;> exact ⟨rfl, rfl⟩
      rcases ih (stepEpochState n t L ξ st c) with ⟨hs, hp⟩
      omega
  have hinit : (initEpochState n t L ξ).step = 0 ∧ (initEpochState n t L ξ).pos = 0 := by
    dsimp [initEpochState]; split_ifs <;> exact ⟨rfl, rfl⟩
  have hr := hgen (initEpochState n t L ξ) pref
  unfold runEpochState
  omega

theorem isEpochStartAt_unique (n t L : ℕ) (ξ : ZMod (3 ^ n)) (x : ℕ) (a b : List ℕ) :
    isEpochStartAt n t L ξ x a = true → b ≠ [] → isEpochStartAt n t L ξ x (a ++ b) = false := by
  intro ha hb
  have hinit_inv : (initEpochState n t L ξ).justEntered = true →
      (initEpochState n t L ξ).curEp + 1 ≤ (initEpochState n t L ξ).nextIdx := by
    by_cases h : isBlack n (n - t) (L + 2) ξ <;> simp [initEpochState, h]
  have hfold_inv : ∀ (st : EpochState) (l : List ℕ),
      (st.justEntered = true → st.curEp + 1 ≤ st.nextIdx) →
      (l.foldl (stepEpochState n t L ξ) st).justEntered = true →
      (l.foldl (stepEpochState n t L ξ) st).curEp + 1 ≤ (l.foldl (stepEpochState n t L ξ) st).nextIdx := by
    intro st l hst
    induction l generalizing st with
    | nil => exact hst
    | cons c l ih =>
      simp only [List.foldl_cons]
      refine ih _ ?_
      dsimp [stepEpochState]
      split_ifs
      · intro h; cases h
      · intro _; exact le_rfl
      · intro h; cases h
  have hcur_lt : ∀ (st : EpochState) (l : List ℕ),
      (st.justEntered = true → st.curEp + 1 ≤ st.nextIdx) →
      st.justEntered = true → l ≠ [] →
      (l.foldl (stepEpochState n t L ξ) st).justEntered = false ∨
        st.curEp < (l.foldl (stepEpochState n t L ξ) st).curEp := by
    intro st l hinv hje hne
    have hgt : ∀ (st₀ : EpochState) (l₀ : List ℕ), st.curEp + 1 ≤ st₀.nextIdx →
        (st₀.justEntered = false ∨ st.curEp < st₀.curEp) →
        (l₀.foldl (stepEpochState n t L ξ) st₀).justEntered = false ∨
          st.curEp < (l₀.foldl (stepEpochState n t L ξ) st₀).curEp := by
      intro st₀ l₀
      induction l₀ generalizing st₀ with
      | nil => exact fun _ h => h
      | cons c l₀ ih =>
        intro hn ho
        simp only [List.foldl_cons]
        by_cases h1 : (st₀.inEpoch && decide (L + 2 + (st₀.pos + c) ≤ st₀.curWall)) = true
        · have hs : stepEpochState n t L ξ st₀ c =
              { st₀ with step := st₀.step + 1, pos := st₀.pos + c, justEntered := false } := by
            simp [stepEpochState, h1]
          rw [hs]
          exact ih _ hn (Or.inl rfl)
        · by_cases h2 : isBlack n (n - (t + 2 * (st₀.step + 1))) (L + 2 + (st₀.pos + c)) ξ
          · have hs : stepEpochState n t L ξ st₀ c =
                { step := st₀.step + 1, pos := st₀.pos + c, curEp := st₀.nextIdx,
                  nextIdx := st₀.nextIdx + 1, inEpoch := true, curStart := st₀.step + 1,
                  curWall := pointWall n (n - (t + 2 * (st₀.step + 1))) (L + 2 + (st₀.pos + c)) ξ,
                  curWidth := pointVal2 n (n - (t + 2 * (st₀.step + 1))) (L + 2 + (st₀.pos + c)) ξ,
                  justEntered := true } := by
              simp [stepEpochState, h1, h2]
            rw [hs]
            exact ih _ (by dsimp; omega) (Or.inr (by dsimp; omega))
          · have hs : stepEpochState n t L ξ st₀ c =
                { st₀ with step := st₀.step + 1, pos := st₀.pos + c, inEpoch := false, justEntered := false } := by
              simp [stepEpochState, h1, h2]
            rw [hs]
            exact ih _ hn (Or.inl rfl)
    have hlt := hinv hje
    cases l with
    | nil => exact absurd rfl hne
    | cons c l =>
      simp only [List.foldl_cons]
      by_cases h1 : (st.inEpoch && decide (L + 2 + (st.pos + c) ≤ st.curWall)) = true
      · have hs : stepEpochState n t L ξ st c =
            { st with step := st.step + 1, pos := st.pos + c, justEntered := false } := by
          simp [stepEpochState, h1]
        rw [hs]
        exact hgt _ l hlt (Or.inl rfl)
      · by_cases h2 : isBlack n (n - (t + 2 * (st.step + 1))) (L + 2 + (st.pos + c)) ξ
        · have hs : stepEpochState n t L ξ st c =
              { step := st.step + 1, pos := st.pos + c, curEp := st.nextIdx,
                nextIdx := st.nextIdx + 1, inEpoch := true, curStart := st.step + 1,
                curWall := pointWall n (n - (t + 2 * (st.step + 1))) (L + 2 + (st.pos + c)) ξ,
                curWidth := pointVal2 n (n - (t + 2 * (st.step + 1))) (L + 2 + (st.pos + c)) ξ,
                justEntered := true } := by
            simp [stepEpochState, h1, h2]
          rw [hs]
          exact hgt _ l (by dsimp; omega) (Or.inr (by dsimp; omega))
        · have hs : stepEpochState n t L ξ st c =
              { st with step := st.step + 1, pos := st.pos + c, inEpoch := false, justEntered := false } := by
            simp [stepEpochState, h1, h2]
          rw [hs]
          exact hgt _ l hlt (Or.inl rfl)
  unfold isEpochStartAt runEpochState at ha ⊢
  rw [List.foldl_append]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  have hinv_a := hfold_inv (initEpochState n t L ξ) a hinit_inv
  rcases hcur_lt (a.foldl (stepEpochState n t L ξ) (initEpochState n t L ξ)) b hinv_a ha.1 hb with hf | hgt
  · simp [hf]
  · simp [show (b.foldl (stepEpochState n t L ξ)
      (a.foldl (stepEpochState n t L ξ) (initEpochState n t L ξ))).curEp ≠ x by omega]

/-! ## 3. Pure-`ℕ` Quadratic Binary-Tree `GoodPair` Dichotomy (`Tao` §7 Lemma 7.10) -/

/-- Binary-tree interval lower-bound function: `16 * fTree u ≥ u ^ 2` for all `u : ℕ`. -/
def fTree : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fTree (n + 1) + max 1 (fTree (n / 2))

theorem fTree_mono : ∀ {a b : ℕ}, a ≤ b → fTree a ≤ fTree b := by
  suffices h : ∀ u : ℕ, fTree u ≤ fTree (u + 1) by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (h _)
  intro u
  rcases u with _ | _ | n
  · simp [fTree]
  · simp [fTree]
  · simp [fTree]

theorem sixteen_mul_fTree_ge_sq : ∀ u : ℕ, u ^ 2 ≤ 16 * fTree u := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => simp [fTree]
    | m + 14 =>
      let n : ℕ := m + 12
      have h1 := ih (n + 1) (by omega)
      have h2 := ih (n / 2) (by omega)
      have hdiv : 2 * n + 3 ≤ (n / 2) ^ 2 := by
        have hq : n ≤ 2 * (n / 2) + 1 := by omega
        have hn12 : 12 ≤ n := by dsimp [n]; omega
        nlinarith
      change (n + 2) ^ 2 ≤ 16 * fTree (n + 2)
      simp only [fTree]
      have hmax : (n / 2) ^ 2 ≤ 16 * max 1 (fTree (n / 2)) :=
        le_trans h2 (Nat.mul_le_mul_left 16 (le_max_right 1 _))
      nlinarith

/-- Threshold sequence `B ^ (u + 1)` for the binary-tree dichotomy. -/
def treeThresh (B u : ℕ) : ℕ :=
  B ^ (u + 1)

/-- Scale-invariant log good pair on abstract epochs. -/
def AbstractLogGoodPair (B C_max S_log : ℕ) (d : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (x y : ℕ) : Prop :=
  x < y ∧ B ^ 2 ≤ d x ∧ 4 * C_max * S_log * G x y ≤ Nat.sqrt (d x) ∧
    4 * C_max * S_log * G x y ≤ d y

theorem abstract_binary_tree_dichotomy (K_ep C_max S_log : ℕ)
    (hK : 1 ≤ K_ep) (hC : 1 ≤ C_max) (hS : 1 ≤ S_log)
    (d : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (q_ep : ℕ) (hq : q_ep ≤ K_ep)
    (hG_bd : ∀ a b, a < b → b ≤ q_ep → G a b ≤ K_ep + ∑ j ∈ Finset.Ioo a b, d j) :
    ∀ u l r : ℕ, l < r → r ≤ q_ep →
      (∀ x y, l ≤ x → x < y → y ≤ r → ¬ AbstractLogGoodPair (8 * K_ep * C_max * S_log) C_max S_log d G x y) →
      (treeThresh (8 * K_ep * C_max * S_log) u) ^ 2 ≤ d l →
      treeThresh (8 * K_ep * C_max * S_log) u ≤ d r →
      fTree u ≤ r - l := by
  set B : ℕ := 8 * K_ep * C_max * S_log
  have hB8 : 8 ≤ B := by
    have hKCS : 1 ≤ K_ep * C_max * S_log := Nat.mul_pos (Nat.mul_pos hK hC) hS
    change 8 ≤ 8 * K_ep * C_max * S_log
    nlinarith
  have hB1 : 1 ≤ B := by omega
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro l r hlt hrq hno hdl hdr
    rcases u with _ | _ | n
    · simp [fTree]
    · simp [fTree]; omega
    · have hc_ex : ∃ c ∈ Finset.Ioo l r, treeThresh B (n + 1) ≤ d c := by
        by_contra hnone
        push Not at hnone
        have hsum_le : ∑ j ∈ Finset.Ioo l r, d j ≤ (Finset.Ioo l r).card * treeThresh B (n + 1) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
          exact Nat.le_of_lt (hnone j hj)
        have hcard : (Finset.Ioo l r).card ≤ K_ep := by
          rw [Nat.card_Ioo]
          omega
        have hT1 : 1 ≤ treeThresh B (n + 1) := Nat.one_le_pow _ _ hB1
        have hGlr : G l r ≤ 2 * K_ep * treeThresh B (n + 1) := by
          have h1 := hG_bd l r hlt hrq
          have h2 : (Finset.Ioo l r).card * treeThresh B (n + 1) ≤ K_ep * treeThresh B (n + 1) :=
            Nat.mul_le_mul_right _ hcard
          nlinarith
        have hmul_le : 4 * C_max * S_log * G l r ≤ treeThresh B (n + 2) := by
          have h3 : 4 * C_max * S_log * G l r ≤ 4 * C_max * S_log * (2 * K_ep * treeThresh B (n + 1)) :=
            Nat.mul_le_mul_left _ hGlr
          have hBeq : treeThresh B (n + 2) = B * treeThresh B (n + 1) := by
            simp [treeThresh, pow_succ']
          have hrw : 4 * C_max * S_log * (2 * K_ep * treeThresh B (n + 1)) =
              (8 * K_ep * C_max * S_log) * treeThresh B (n + 1) := by ring
          rw [hrw] at h3
          simpa [B, hBeq] using h3
        have hdl_sqrt : treeThresh B (n + 2) ≤ Nat.sqrt (d l) := by
          rw [Nat.le_sqrt]
          simpa [sq] using hdl
        have hB2_le : B ^ 2 ≤ d l := by
          have hp : B ≤ treeThresh B (n + 2) := by
            simpa [treeThresh] using Nat.pow_le_pow_right hB1 (show 1 ≤ n + 3 by omega)
          have hsq : B ^ 2 ≤ (treeThresh B (n + 2)) ^ 2 := Nat.pow_le_pow_left hp 2
          exact le_trans hsq hdl
        exact hno l r le_rfl hlt le_rfl ⟨hlt, hB2_le, le_trans hmul_le hdl_sqrt, le_trans hmul_le hdr⟩
      rcases hc_ex with ⟨c, hc_mem, hdc⟩
      have hlc : l < c := (Finset.mem_Ioo.mp hc_mem).1
      have hcr : c < r := (Finset.mem_Ioo.mp hc_mem).2
      have hT_mono : treeThresh B (n + 1) ≤ treeThresh B (n + 2) :=
        Nat.pow_le_pow_right hB1 (by omega)
      have hdl_sub : (treeThresh B (n + 1)) ^ 2 ≤ d l :=
        le_trans (Nat.pow_le_pow_left hT_mono 2) hdl
      have hf1 : fTree (n + 1) ≤ c - l :=
        ih (n + 1) (by omega) l c hlc (by omega)
          (fun x y hx hxy hy => hno x y hx hxy (by omega)) hdl_sub hdc
      have hT_half : (treeThresh B (n / 2)) ^ 2 ≤ treeThresh B (n + 1) := by
        simp only [treeThresh, ← pow_mul]
        exact Nat.pow_le_pow_right hB1 (by omega)
      have hdc_sub : (treeThresh B (n / 2)) ^ 2 ≤ d c := le_trans hT_half hdc
      have hdr_sub : treeThresh B (n / 2) ≤ d r := by
        have hp : treeThresh B (n / 2) ≤ treeThresh B (n + 2) :=
          Nat.pow_le_pow_right hB1 (by omega)
        exact le_trans hp hdr
      have hf2 : fTree (n / 2) ≤ r - c :=
        ih (n / 2) (by omega) c r hcr hrq
          (fun x y hx hxy hy => hno x y (by omega) hxy hy) hdc_sub hdr_sub
      have hmax : max 1 (fTree (n / 2)) ≤ r - c := max_le (by omega) hf2
      simp only [fTree]
      omega

theorem abstract_good_pair_exists (K_ep C_max S_log u : ℕ)
    (hK : 1 ≤ K_ep) (hC : 1 ≤ C_max) (hS : 1 ≤ S_log)
    (hu : 16 * K_ep < u ^ 2)
    (d : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (q_ep l r : ℕ) (hlt : l < r) (hrq : r ≤ q_ep) (hq : q_ep ≤ K_ep)
    (hG_bd : ∀ a b, a < b → b ≤ q_ep → G a b ≤ K_ep + ∑ j ∈ Finset.Ioo a b, d j)
    (hdl : (treeThresh (8 * K_ep * C_max * S_log) u) ^ 2 ≤ d l)
    (hdr : treeThresh (8 * K_ep * C_max * S_log) u ≤ d r) :
    ∃ x y, l ≤ x ∧ x < y ∧ y ≤ r ∧
      AbstractLogGoodPair (8 * K_ep * C_max * S_log) C_max S_log d G x y := by
  by_contra hno
  push Not at hno
  have hlen := abstract_binary_tree_dichotomy K_ep C_max S_log hK hC hS d G q_ep hq hG_bd
    u l r hlt hrq hno hdl hdr
  have h16 := sixteen_mul_fTree_ge_sq u
  have h16_le : 16 * K_ep < 16 * fTree u := lt_of_lt_of_le hu h16
  omega

/-! ## 4. Multi-Stage Stopping-Time Strip Bound, `AllLevelFourierDecay` & Foils -/

private theorem geomPairExpect_const' (p : ℝ) : geomPairExpect (fun _ => p) = p := by
  have h : (fun _ : ℕ => p) = fun _ => p * (1 : ℝ) := funext fun _ => (mul_one p).symm
  rw [h, geomPairExpect_mul_left, geomPairExpect_const_one, mul_one]

private theorem geomPairTupleExpect_const_one' (m : ℕ) :
    geomPairTupleExpect m (fun _ => 1) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [geomPairTupleExpect]
    have heq : (fun _ : ℕ => geomPairTupleExpect m (fun _ => (1 : ℝ))) = fun _ => 1 := funext fun _ => ih
    rw [heq]
    exact geomPairExpect_const_one

theorem geomPairTupleExpect_prefix_stopping_le (m : ℕ) (stop : List ℕ → Bool)
    (P : List ℕ → Prop) [DecidablePred P]
    (huniq : ∀ a b, stop a = true → b ≠ [] → stop (a ++ b) = false)
    (p : ℝ) (hp0 : 0 ≤ p)
    (hp : ∀ pref, pref.length ≤ m → (∀ c ∈ pref, 2 ≤ c) → stop pref = true →
      geomPairTupleExpect (m - pref.length) (fun rem => if P (pref ++ rem) then 1 else 0) ≤ p) :
    geomPairTupleExpect m (fun cs => if P cs ∧ ∃ j ≤ m, stop (cs.take j) = true then 1 else 0) ≤ p := by
  induction m generalizing stop P with
  | zero =>
    by_cases h0 : stop [] = true
    · have hbase := hp [] le_rfl (fun _ hc => by simp at hc) h0
      simp only [Nat.sub_zero, List.nil_append, geomPairTupleExpect] at hbase
      simpa [geomPairTupleExpect, h0] using hbase
    · have hf : stop [] = false := Bool.eq_false_iff.mpr h0
      simp [geomPairTupleExpect, hf, hp0]
  | succ m ih =>
    by_cases h0 : stop [] = true
    · have hcongr : geomPairTupleExpect (m + 1)
          (fun cs => if P cs ∧ ∃ j ≤ m + 1, stop (cs.take j) = true then 1 else 0) =
          geomPairTupleExpect (m + 1) (fun cs => if P ([] ++ cs) then 1 else 0) := by
        refine geomPairTupleExpect_congr_len_real (m + 1) _ _ fun cs _ _ => ?_
        have hex : ∃ j ≤ m + 1, stop (cs.take j) = true := ⟨0, Nat.zero_le _, by simp [h0]⟩
        simp [hex]
      rw [hcongr]
      have hbase := hp [] (Nat.zero_le _) (fun _ hc => by simp at hc) h0
      simpa using hbase
    · have hf : stop [] = false := Bool.eq_false_iff.mpr h0
      simp only [geomPairTupleExpect]
      have hpt : ∀ c, 2 ≤ c →
          geomPairTupleExpect m (fun rem =>
            if P (c :: rem) ∧ ∃ j ≤ m + 1, stop ((c :: rem).take j) = true then (1 : ℝ) else 0) ≤ p := by
        intro c hc
        let stop' : List ℕ → Bool := fun l => stop (c :: l)
        let P' : List ℕ → Prop := fun l => P (c :: l)
        have huniq' : ∀ a b, stop' a = true → b ≠ [] → stop' (a ++ b) = false := by
          intro a b ha hb
          exact huniq (c :: a) b ha hb
        have hp' : ∀ pref, pref.length ≤ m → (∀ x ∈ pref, 2 ≤ x) → stop' pref = true →
            geomPairTupleExpect (m - pref.length) (fun rem => if P' (pref ++ rem) then 1 else 0) ≤ p := by
          intro pref hlen h2pref hst
          have hbig := hp (c :: pref) (by simp [hlen])
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2pref x hm]) hst
          simpa [P', List.length_cons, Nat.succ_sub_succ] using hbig
        have hih := ih stop' P' huniq' hp'
        have hcongr : geomPairTupleExpect m (fun rem =>
              if P (c :: rem) ∧ ∃ j ≤ m + 1, stop ((c :: rem).take j) = true then (1 : ℝ) else 0) =
            geomPairTupleExpect m (fun rem =>
              if P' rem ∧ ∃ j ≤ m, stop' (rem.take j) = true then (1 : ℝ) else 0) := by
          refine geomPairTupleExpect_congr_len_real m _ _ fun rem _ _ => ?_
          have heq_ex : (∃ j ≤ m + 1, stop ((c :: rem).take j) = true) ↔
              ∃ j ≤ m, stop' (rem.take j) = true := by
            constructor
            · rintro ⟨j, hj, hst⟩
              cases j with
              | zero => simp [hf] at hst
              | succ j' => exact ⟨j', by omega, by simpa [stop', List.take_succ_cons] using hst⟩
            · rintro ⟨j', hj', hst⟩
              exact ⟨j' + 1, by omega, by simpa [stop', List.take_succ_cons] using hst⟩
          simp only [P', heq_ex]
        rw [hcongr]
        exact hih
      have hmono : geomPairExpect (fun c => geomPairTupleExpect m (fun rem =>
            if P (c :: rem) ∧ ∃ j ≤ m + 1, stop ((c :: rem).take j) = true then 1 else 0)) ≤
          geomPairExpect (fun _ => p) := by
        refine geomPairExpect_mono_of_bounded (max 1 p) _ _ ?_ ?_ fun c hc => hpt c hc
        · intro c hc
          have h0c := geomPairTupleExpect_nonneg (m := m) (fun rem _ _ => by split_ifs <;> norm_num) (G := fun rem =>
            if P (c :: rem) ∧ ∃ j ≤ m + 1, stop ((c :: rem).take j) = true then 1 else 0)
          have h1c := geomPairTupleExpect_le_const m 1 (by norm_num) (fun rem =>
            if P (c :: rem) ∧ ∃ j ≤ m + 1, stop ((c :: rem).take j) = true then 1 else 0)
            (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
          exact ⟨h0c, le_trans h1c (le_max_left 1 p)⟩
        · intro _ _
          exact ⟨hp0, le_max_right 1 p⟩
      exact le_trans hmono (le_of_eq (geomPairExpect_const' p))

theorem geomPairTupleExpect_append_indicator (a b : ℕ) (Q₁ : List ℕ → Prop) [DecidablePred Q₁]
    (Q₂ : List ℕ → List ℕ → Prop) [∀ cs₁, DecidablePred (Q₂ cs₁)]
    (p : ℝ) (hp0 : 0 ≤ p)
    (hp : ∀ cs₁, cs₁.length = a → (∀ c ∈ cs₁, 2 ≤ c) → Q₁ cs₁ →
      geomPairTupleExpect b (fun cs₂ => if Q₂ cs₁ cs₂ then 1 else 0) ≤ p) :
    geomPairTupleExpect (a + b) (fun cs => if Q₁ (cs.take a) ∧ Q₂ (cs.take a) (cs.drop a) then 1 else 0) ≤
      p * geomPairTupleExpect a (fun cs₁ => if Q₁ cs₁ then 1 else 0) := by
  induction a generalizing Q₁ Q₂ with
  | zero =>
    simp only [zero_add, List.take_zero, List.drop_zero, geomPairTupleExpect]
    by_cases h1 : Q₁ []
    · simp only [h1, ↓reduceIte, mul_one, true_and]
      exact hp [] rfl (fun _ hc => by simp at hc) h1
    · have hz : geomPairTupleExpect b (fun cs => if Q₁ [] ∧ Q₂ [] cs then (1 : ℝ) else 0) = 0 := by
        have hcon : (fun cs => if Q₁ [] ∧ Q₂ [] cs then (1 : ℝ) else 0) = fun _ => 0 := by
          funext cs; simp [h1]
        rw [hcon]
        exact le_antisymm (geomPairTupleExpect_le_const b 0 le_rfl _ fun _ _ _ => ⟨le_rfl, le_rfl⟩)
          (geomPairTupleExpect_nonneg fun _ _ _ => le_rfl)
      rw [hz, if_neg h1, mul_zero]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [geomPairTupleExpect]
    have hpt : ∀ c, 2 ≤ c →
        geomPairTupleExpect (a + b) (fun cs =>
          if Q₁ ((c :: cs).take (a + 1)) ∧ Q₂ ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)) then (1 : ℝ) else 0) ≤
          p * geomPairTupleExpect a (fun cs₁ => if Q₁ (c :: cs₁) then 1 else 0) := by
      intro c hc
      have hih := ih (fun cs₁ => Q₁ (c :: cs₁)) (fun cs₁ cs₂ => Q₂ (c :: cs₁) cs₂)
        fun cs₁ hlen h2 hq => hp (c :: cs₁) (by simp [hlen])
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]) hq
      have hcon : geomPairTupleExpect (a + b) (fun cs =>
            if Q₁ ((c :: cs).take (a + 1)) ∧ Q₂ ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)) then (1 : ℝ) else 0) =
          geomPairTupleExpect (a + b) (fun cs =>
            if Q₁ (c :: cs.take a) ∧ Q₂ (c :: cs.take a) (cs.drop a) then (1 : ℝ) else 0) := by
        refine geomPairTupleExpect_congr_len_real (a + b) _ _ fun cs _ _ => ?_
        simp [List.take_succ_cons, List.drop_succ_cons]
      rw [hcon]
      exact hih
    have hmono : geomPairExpect (fun c => geomPairTupleExpect (a + b) (fun cs =>
          if Q₁ ((c :: cs).take (a + 1)) ∧ Q₂ ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)) then 1 else 0)) ≤
        geomPairExpect (fun c => p * geomPairTupleExpect a (fun cs₁ => if Q₁ (c :: cs₁) then 1 else 0)) := by
      refine geomPairExpect_mono_of_bounded (max 1 p) _ _ ?_ ?_ fun c hc => hpt c hc
      · intro c hc
        have h0 := geomPairTupleExpect_nonneg (m := a + b) (fun _ _ _ => by split_ifs <;> norm_num)
          (G := fun cs => if Q₁ ((c :: cs).take (a + 1)) ∧ Q₂ ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)) then 1 else 0)
        have h1 := geomPairTupleExpect_le_const (a + b) 1 (by norm_num)
          (fun cs => if Q₁ ((c :: cs).take (a + 1)) ∧ Q₂ ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)) then 1 else 0)
          (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
        exact ⟨h0, le_trans h1 (le_max_left 1 p)⟩
      · intro c _
        have h0 := geomPairTupleExpect_nonneg (m := a) (fun _ _ _ => by split_ifs <;> norm_num)
          (G := fun cs₁ => if Q₁ (c :: cs₁) then 1 else 0)
        have h1 := geomPairTupleExpect_le_const a 1 (by norm_num)
          (fun cs₁ => if Q₁ (c :: cs₁) then 1 else 0) (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
        exact ⟨mul_nonneg hp0 h0, le_trans (mul_le_of_le_one_right hp0 h1) (le_max_right 1 p)⟩
    exact le_trans hmono (le_of_eq (geomPairExpect_mul_left p _))

theorem geomPairTupleExpect_subslice (i t m : ℕ) (hit : i + t ≤ m)
    (Q : List ℕ → Prop) [DecidablePred Q] :
    geomPairTupleExpect m (fun cs => if Q ((cs.drop i).take t) then 1 else 0) =
      geomPairTupleExpect t (fun sub => if Q sub then 1 else 0) := by
  have htake : ∀ (a b : ℕ) (R : List ℕ → Prop) [DecidablePred R],
      geomPairTupleExpect (a + b) (fun cs => if R (cs.take a) then 1 else 0) =
        geomPairTupleExpect a (fun cs => if R cs then 1 else 0) := by
    intro a b R _
    induction a generalizing R with
    | zero =>
      simp only [zero_add, List.take_zero, geomPairTupleExpect]
      by_cases h : R []
      · simp only [h, ↓reduceIte]
        exact geomPairTupleExpect_const_one' b
      · simp only [h, ↓reduceIte]
        exact le_antisymm (geomPairTupleExpect_le_const b 0 le_rfl _ fun _ _ _ => ⟨le_rfl, le_rfl⟩)
          (geomPairTupleExpect_nonneg fun _ _ _ => le_rfl)
    | succ a ih =>
      rw [Nat.succ_add]
      simp only [geomPairTupleExpect]
      have hcon : (fun c => geomPairTupleExpect (a + b) (fun cs => if R ((c :: cs).take (a + 1)) then (1 : ℝ) else 0)) =
          fun c => geomPairTupleExpect a (fun cs => if R (c :: cs) then (1 : ℝ) else 0) := by
        funext c
        have hcon1 : geomPairTupleExpect (a + b) (fun cs => if R ((c :: cs).take (a + 1)) then (1 : ℝ) else 0) =
            geomPairTupleExpect (a + b) (fun cs => if R (c :: cs.take a) then (1 : ℝ) else 0) :=
          geomPairTupleExpect_congr_len_real (a + b) _ _ fun _ _ _ => rfl
        rw [hcon1]
        exact ih (fun sub => R (c :: sub))
      rw [hcon]
  have hdrop : ∀ (a b : ℕ) (R : List ℕ → Prop) [DecidablePred R],
      geomPairTupleExpect (a + b) (fun cs => if R (cs.drop a) then 1 else 0) =
        geomPairTupleExpect b (fun cs => if R cs then 1 else 0) := by
    intro a b R _
    induction a with
    | zero => simp [geomPairTupleExpect]
    | succ a ih =>
      rw [Nat.succ_add]
      simp only [geomPairTupleExpect]
      have hcon : ∀ c, geomPairTupleExpect (a + b) (fun cs => if R ((c :: cs).drop (a + 1)) then (1 : ℝ) else 0) =
          geomPairTupleExpect b (fun cs => if R cs then (1 : ℝ) else 0) := by
        intro c
        simpa [List.drop_succ_cons] using ih
      have hfn : (fun c => geomPairTupleExpect (a + b) (fun cs => if R ((c :: cs).drop (a + 1)) then (1 : ℝ) else 0)) =
          fun _ => geomPairTupleExpect b (fun cs => if R cs then (1 : ℝ) else 0) :=
        funext hcon
      rw [hfn, geomPairExpect_const']
  have hm_eq : m = i + (t + (m - (i + t))) := by omega
  rw [hm_eq, hdrop i (t + (m - (i + t))) (fun cs => Q (cs.take t))]
  exact htake t (m - (i + t)) Q

theorem geomPairTupleExpect_union_finset {ι : Type*} [DecidableEq ι] (m : ℕ) (S : Finset ι)
    (P : ι → List ℕ → Prop) [∀ x, DecidablePred (P x)] :
    geomPairTupleExpect m (fun cs => if ∃ x ∈ S, P x cs then 1 else 0) ≤
      ∑ x ∈ S, geomPairTupleExpect m (fun cs => if P x cs then 1 else 0) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, ↓reduceIte, Finset.sum_empty]
    exact le_of_eq (le_antisymm (geomPairTupleExpect_le_const m 0 le_rfl _ fun _ _ _ => ⟨le_rfl, le_rfl⟩)
      (geomPairTupleExpect_nonneg fun _ _ _ => le_rfl))
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hpt : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
        (if ∃ x ∈ insert a S, P x cs then (1 : ℝ) else 0) ≤
          (if P a cs then (1 : ℝ) else 0) + (if ∃ x ∈ S, P x cs then (1 : ℝ) else 0) := by
      intro cs _ _
      by_cases hex : ∃ x ∈ insert a S, P x cs
      · rcases hex with ⟨x, hx, hpx⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · simp [hpx]; positivity
        · have hs : ∃ y ∈ S, P y cs := ⟨x, hxs, hpx⟩
          simp [Finset.mem_insert_of_mem hxs, hpx, hs]; positivity
      · have hna : ¬ P a cs := fun h => hex ⟨a, Finset.mem_insert_self a S, h⟩
        have hns : ¬ ∃ x ∈ S, P x cs := fun ⟨x, hx, hpx⟩ => hex ⟨x, Finset.mem_insert_of_mem hx, hpx⟩
        simp [hex, hna, hns]
    have hmono := geomPairTupleExpect_mono_of_bounded m 2 _ _
      (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
      (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
      hpt
    have hadd := geomPairTupleExpect_add_of_bounded m 1
      (fun cs => if P a cs then (1 : ℝ) else 0)
      (fun cs => if ∃ x ∈ S, P x cs then (1 : ℝ) else 0)
      (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
      (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
    rw [hadd] at hmono
    linarith

theorem whiteCount_eq_sum_range (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    whiteCount n t L ξ cs =
      ∑ j ∈ Finset.range cs.length,
        if isWhite n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ then 1 else 0 := by
  induction cs generalizing t L with
  | nil => simp [whiteCount]
  | cons c cs ih =>
    simp only [List.length_cons, Finset.sum_range_succ']
    rw [show whiteCount n t L ξ (c :: cs) =
        (if isWhite n (n - t) (L + 2) ξ then 1 else 0) + whiteCount n (t + 2) (L + c) ξ cs from rfl]
    rw [ih (t + 2) (L + c)]
    have hsum : ∑ k ∈ Finset.range cs.length,
          (if isWhite n (n - (t + 2 * (k + 1))) (L + 2 + ((c :: cs).take (k + 1)).sum) ξ then 1 else 0) =
        ∑ k ∈ Finset.range cs.length,
          (if isWhite n (n - (t + 2 + 2 * k)) (L + c + 2 + (cs.take k).sum) ξ then 1 else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkt : t + 2 * (k + 1) = t + 2 + 2 * k := by omega
      have hkl : L + 2 + ((c :: cs).take (k + 1)).sum = L + c + 2 + (cs.take k).sum := by
        simp only [List.take_succ_cons, List.sum_cons]; omega
      exact ite_congr (by rw [hkt, hkl]) (fun _ => rfl) (fun _ => rfl)
    rw [hsum, add_comm]
    simp

theorem moatSkipCount_eq_sum_range (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    moatSkipCount n t L ξ cs =
      ∑ j ∈ Finset.range (cs.length - 1),
        if isBlack n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ ∧
            pointVal2 n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ + 20 ≤ cs.getD j 0
          then 1 else 0 := by
  induction cs generalizing t L with
  | nil => simp [moatSkipCount]
  | cons c₁ rest ih =>
    cases rest with
    | nil => simp [moatSkipCount]
    | cons c₂ cs =>
      simp only [moatSkipCount, List.length_cons, Nat.add_sub_cancel, Finset.sum_range_succ']
      rw [ih (t + 2) (L + c₁)]
      have hsum : ∑ k ∈ Finset.range cs.length,
            (if isBlack n (n - (t + 2 * (k + 1))) (L + 2 + ((c₁ :: c₂ :: cs).take (k + 1)).sum) ξ ∧
                pointVal2 n (n - (t + 2 * (k + 1))) (L + 2 + ((c₁ :: c₂ :: cs).take (k + 1)).sum) ξ + 20 ≤
                  (c₁ :: c₂ :: cs).getD (k + 1) 0 then 1 else 0) =
          ∑ k ∈ Finset.range cs.length,
            (if isBlack n (n - (t + 2 + 2 * k)) (L + c₁ + 2 + ((c₂ :: cs).take k).sum) ξ ∧
                pointVal2 n (n - (t + 2 + 2 * k)) (L + c₁ + 2 + ((c₂ :: cs).take k).sum) ξ + 20 ≤
                  (c₂ :: cs).getD k 0 then 1 else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hkt : t + 2 * (k + 1) = t + 2 + 2 * k := by omega
        have hkl : L + 2 + ((c₁ :: c₂ :: cs).take (k + 1)).sum = L + c₁ + 2 + ((c₂ :: cs).take k).sum := by
          simp only [List.take_succ_cons, List.sum_cons]; omega
        have hgd : (c₁ :: c₂ :: cs).getD (k + 1) 0 = (c₂ :: cs).getD k 0 := rfl
        exact ite_congr (by rw [hkt, hkl, hgd]) (fun _ => rfl) (fun _ => rfl)
      rw [hsum, add_comm]
      simp [List.getD_cons_zero]

/-- Total number of `EpochState` epochs entered along prefix `cs`. -/
def epochCount (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) : ℕ :=
  (runEpochState n t L ξ cs).nextIdx

/-- Unique step index `s_x ≤ cs.length` where epoch `x` begins (`0` if `x ≥ epochCount`). -/
def epochStartStep (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (x : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (cs.length + 1), if isEpochStartAt n t L ξ x (cs.take j) then j else 0

theorem runEpochState_epoch_inv (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    ∀ x < epochCount n t L ξ cs,
      ∃ j ≤ cs.length, isEpochStartAt n t L ξ x (cs.take j) = true := by
  have hgen : ∀ (pref : List ℕ) (x : ℕ), x < (runEpochState n t L ξ pref).nextIdx →
      ∃ j ≤ pref.length, isEpochStartAt n t L ξ x (pref.take j) = true := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil =>
      intro x hx
      unfold runEpochState initEpochState at hx
      by_cases h : isBlack n (n - t) (L + 2) ξ
      · simp only [List.foldl_nil, h, ↓reduceIte] at hx ⊢
        have hx0 : x = 0 := by omega
        subst hx0
        exact ⟨0, le_rfl, by simp [isEpochStartAt, runEpochState, initEpochState, h]⟩
      · simp only [List.foldl_nil, h, ↓reduceIte] at hx
        omega
    | append_singleton pref c ih =>
      intro x hx
      unfold runEpochState at hx
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hx
      set st := pref.foldl (stepEpochState n t L ξ) (initEpochState n t L ξ)
      change x < (stepEpochState n t L ξ st c).nextIdx at hx
      by_cases h1 : (st.inEpoch && decide (L + 2 + (st.pos + c) ≤ st.curWall)) = true
      · have hs : stepEpochState n t L ξ st c =
            { st with step := st.step + 1, pos := st.pos + c, justEntered := false } := by
          simp [stepEpochState, h1]
        rw [hs] at hx
        obtain ⟨j, hj, hst⟩ := ih x hx
        exact ⟨j, by simp; omega, by simpa [List.take_append_of_le_length hj] using hst⟩
      · by_cases h2 : isBlack n (n - (t + 2 * (st.step + 1))) (L + 2 + (st.pos + c)) ξ
        · have hs : stepEpochState n t L ξ st c =
              { step := st.step + 1, pos := st.pos + c, curEp := st.nextIdx,
                nextIdx := st.nextIdx + 1, inEpoch := true, curStart := st.step + 1,
                curWall := pointWall n (n - (t + 2 * (st.step + 1))) (L + 2 + (st.pos + c)) ξ,
                curWidth := pointVal2 n (n - (t + 2 * (st.step + 1))) (L + 2 + (st.pos + c)) ξ,
                justEntered := true } := by
            simp [stepEpochState, h1, h2]
          rw [hs] at hx
          by_cases hx_last : x = st.nextIdx
          · subst hx_last
            refine ⟨pref.length + 1, by simp, ?_⟩
            have htake : (pref ++ [c]).take (pref.length + 1) = pref ++ [c] := by
              rw [List.take_of_length_le (by simp)]
            rw [htake]
            unfold isEpochStartAt runEpochState
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            change ((stepEpochState n t L ξ st c).justEntered &&
              decide ((stepEpochState n t L ξ st c).curEp = st.nextIdx)) = true
            rw [hs]
            simp
          · have hx_lt : x < st.nextIdx := by dsimp at hx; omega
            obtain ⟨j, hj, hst⟩ := ih x hx_lt
            exact ⟨j, by simp; omega, by simpa [List.take_append_of_le_length hj] using hst⟩
        · have hs : stepEpochState n t L ξ st c =
              { st with step := st.step + 1, pos := st.pos + c, inEpoch := false, justEntered := false } := by
            simp [stepEpochState, h1, h2]
          rw [hs] at hx
          obtain ⟨j, hj, hst⟩ := ih x hx
          exact ⟨j, by simp; omega, by simpa [List.take_append_of_le_length hj] using hst⟩
  exact hgen cs

theorem epochStartStep_spec (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) {x : ℕ}
    (hx : x < epochCount n t L ξ cs) :
    epochStartStep n t L ξ cs x ≤ cs.length ∧
      isEpochStartAt n t L ξ x (cs.take (epochStartStep n t L ξ cs x)) = true := by
  obtain ⟨j, hj, hj_ep⟩ := runEpochState_epoch_inv n t L ξ cs x hx
  have hj_uniq : ∀ j' ∈ Finset.range (cs.length + 1),
      isEpochStartAt n t L ξ x (cs.take j') = true → j' = j := by
    intro j' hj' hst'
    have hj'_le : j' ≤ cs.length := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj'
    rcases lt_trichotomy j' j with hlt | heq | hgt
    · have htake : cs.take j = cs.take j' ++ (cs.take j).drop j' := by
        have h := (List.take_append_drop j' (cs.take j)).symm
        rwa [List.take_take, Nat.min_eq_left hlt.le] at h
      have hne : (cs.take j).drop j' ≠ [] := by
        intro hemp
        have hlen := congrArg List.length hemp
        simp [List.length_drop, List.length_take, Nat.min_eq_left hj] at hlen
        omega
      have hf := isEpochStartAt_unique n t L ξ x (cs.take j') ((cs.take j).drop j') hst' hne
      rw [← htake, hj_ep] at hf
      cases hf
    · exact heq
    · have htake : cs.take j' = cs.take j ++ (cs.take j').drop j := by
        have h := (List.take_append_drop j (cs.take j')).symm
        rwa [List.take_take, Nat.min_eq_left hgt.le] at h
      have hne : (cs.take j').drop j ≠ [] := by
        intro hemp
        have hlen := congrArg List.length hemp
        simp [List.length_drop, List.length_take, Nat.min_eq_left hj'_le] at hlen
        omega
      have hf := isEpochStartAt_unique n t L ξ x (cs.take j) ((cs.take j').drop j) hj_ep hne
      rw [← htake, hst'] at hf
      cases hf
  have hsum : epochStartStep n t L ξ cs x = j := by
    unfold epochStartStep
    rw [Finset.sum_eq_single j]
    · simp [hj_ep]
    · intro b hb hne
      by_cases hbe : isEpochStartAt n t L ξ x (cs.take b) = true
      · exact absurd (hj_uniq b hb hbe) hne
      · simp [hbe]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hsum]
  exact ⟨hj, hj_ep⟩

/-- Exit step `e_x ≤ cs.length` where walk first crosses strictly past `curWall` of epoch `x`. -/
def epochEndStep (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (x : ℕ) : ℕ :=
  let s := epochStartStep n t L ξ cs x
  let w := pointWall n (n - (t + 2 * s)) (L + 2 + (cs.take s).sum) ξ
  let E := (Finset.range (cs.length + 1)).filter
    (fun j => s < j ∧ (w < L + 2 + (cs.take j).sum ∨ j = cs.length))
  if hE : E.Nonempty then E.min' hE else cs.length

/-- Epoch duration parameter `d_x = pointVal2` at `epochStartStep ... x`. -/
def epochWidth (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (x : ℕ) : ℕ :=
  let s := epochStartStep n t L ξ cs x
  pointVal2 n (n - (t + 2 * s)) (L + 2 + (cs.take s).sum) ξ

/-- Epoch right wall `w_x = pointWall` at `epochStartStep ... x`. -/
def epochWall (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (x : ℕ) : ℕ :=
  let s := epochStartStep n t L ξ cs x
  pointWall n (n - (t + 2 * s)) (L + 2 + (cs.take s).sum) ξ

/-- Epoch gap `s_y - e_x` between epochs `x < y`. -/
def epochGap (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (x y : ℕ) : ℕ :=
  epochStartStep n t L ξ cs y - epochEndStep n t L ξ cs x

private theorem runEpochState_justEntered_imp_inEpoch (n t L : ℕ) (ξ : ZMod (3 ^ n)) (pref : List ℕ) :
    (runEpochState n t L ξ pref).justEntered = true → (runEpochState n t L ξ pref).inEpoch = true := by
  induction pref using List.reverseRecOn with
  | nil =>
    by_cases hb : isBlack n (n - t) (L + 2) ξ <;> simp [runEpochState, initEpochState, hb]
  | append_singleton pref c _ =>
    unfold runEpochState; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp [stepEpochState]; split_ifs <;> simp

private theorem runEpochState_pref_invariants (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (pref : List ℕ) (htm : t + 2 * pref.length + 15 ≤ n) (h2 : ∀ c ∈ pref, 2 ≤ c) :
    let st := runEpochState n t L ξ pref
    st.step = pref.length ∧
    st.pos = pref.sum ∧
    (st.inEpoch = false → isWhite n (n - (t + 2 * pref.length)) (L + 2 + st.pos) ξ) ∧
    (st.inEpoch = true →
      st.curStart ≤ pref.length ∧
      st.curEp + 1 = st.nextIdx ∧
      L + 2 + st.pos ≤ st.curWall ∧
      isEpochStartAt n t L ξ st.curEp (pref.take st.curStart) = true ∧
      isBlack n (n - (t + 2 * st.curStart)) (L + 2 + (pref.take st.curStart).sum) ξ ∧
      st.curWall = pointWall n (n - (t + 2 * st.curStart)) (L + 2 + (pref.take st.curStart).sum) ξ ∧
      ((∀ j, st.curStart ≤ j → j ≤ pref.length →
          isBlack n (n - (t + 2 * j)) (L + 2 + (pref.take j).sum) ξ) →
        st.curWall = pointWall n (n - (t + 2 * pref.length)) (L + 2 + st.pos) ξ)) ∧
    (∀ x j, j ≤ pref.length → isEpochStartAt n t L ξ x (pref.take j) = true →
      x < st.nextIdx ∧
      isBlack n (n - (t + 2 * j)) (L + 2 + (pref.take j).sum) ξ ∧
      ((st.inEpoch = true ∧ st.curEp = x) → st.curStart = j) ∧
      (¬ (st.inEpoch = true ∧ st.curEp = x) →
        pointWall n (n - (t + 2 * j)) (L + 2 + (pref.take j).sum) ξ < L + 2 + st.pos)) := by
  induction pref using List.reverseRecOn with
  | nil =>
    by_cases hb : isBlack n (n - t) (L + 2) ξ
    · refine ⟨by simp [runEpochState, initEpochState, hb],
        by simp [runEpochState, initEpochState, hb], ?_, ?_, ?_⟩
      · intro h; simp [runEpochState, initEpochState, hb] at h
      · intro _
        refine ⟨by simp [runEpochState, initEpochState, hb],
          by simp [runEpochState, initEpochState, hb],
          by simp [runEpochState, initEpochState, hb, pointWall],
          by simp [isEpochStartAt, runEpochState, initEpochState, hb],
          by simp [runEpochState, initEpochState, hb],
          by simp [runEpochState, initEpochState, hb],
          fun _ => by simp [runEpochState, initEpochState, hb]⟩
      · intro x j hj hst
        simp only [List.length_nil] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [List.take_nil, isEpochStartAt, runEpochState, List.foldl_nil, initEpochState,
          hb, ↓reduceIte, Bool.true_and, decide_eq_true_eq] at hst
        subst hst
        refine ⟨by simp [runEpochState, initEpochState, hb], hb,
          fun _ => by simp [runEpochState, initEpochState, hb],
          fun hnot => absurd ⟨by simp [runEpochState, initEpochState, hb],
            by simp [runEpochState, initEpochState, hb]⟩ hnot⟩
    · have hw : isWhite n (n - t) (L + 2) ξ := by
        rcases isBlack_or_isWhite (n := n) (k := n - t) (l := L + 2) (by omega) (Nat.sub_le n t) ξ with h | h
        · exact absurd h hb
        · exact h
      refine ⟨by simp [runEpochState, initEpochState, hb],
        by simp [runEpochState, initEpochState, hb],
        fun _ => by simpa [runEpochState, initEpochState, hb] using hw,
        fun h => by simp [runEpochState, initEpochState, hb] at h, ?_⟩
      intro x j hj hst
      simp only [List.length_nil] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [isEpochStartAt, runEpochState, initEpochState, hb] at hst
  | append_singleton pref c ih =>
    have ih' := ih (by simp at htm; omega) (fun y hy => h2 y (by simp [hy]))
    have hst'_eq : runEpochState n t L ξ (pref ++ [c]) =
        stepEpochState n t L ξ (runEpochState n t L ξ pref) c := by
      unfold runEpochState
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hst'_eq]
    dsimp only
    generalize hst_def : runEpochState n t L ξ pref = st at ih' ⊢
    rcases ih' with ⟨hstep, hpos, hwhite_false, hin_true, hstarts⟩
    by_cases h1 : (st.inEpoch && decide (L + 2 + (st.pos + c) ≤ st.curWall)) = true
    · have hstep_eq : stepEpochState n t L ξ st c =
          { st with step := st.step + 1, pos := st.pos + c, justEntered := false } := by
        simp [stepEpochState, h1]
      rw [hstep_eq]
      rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨hst_in, hle_wall⟩
      rw [decide_eq_true_eq] at hle_wall
      rcases hin_true hst_in with ⟨hcs_le, hce_next, _, hcs_start, hcs_blk, hcs_wall, hcs_pw⟩
      refine ⟨by simp [hstep], by simp [hpos],
        fun h => by simp [hst_in] at h, ?_, ?_⟩
      · intro _
        have htake_eq : (pref ++ [c]).take st.curStart = pref.take st.curStart :=
          List.take_append_of_le_length hcs_le
        refine ⟨by simp; omega, hce_next, by dsimp; omega,
          by simpa [htake_eq] using hcs_start, by simpa [htake_eq] using hcs_blk,
          by simpa [htake_eq] using hcs_wall, ?_⟩
        intro hblk_all
        have hblk_pref : ∀ j, st.curStart ≤ j → j ≤ pref.length →
            isBlack n (n - (t + 2 * j)) (L + 2 + (pref.take j).sum) ξ := by
          intro j hj1 hj2
          simpa [List.take_append_of_le_length hj2] using hblk_all j hj1 (by simp; omega)
        have hpw_prev := hcs_pw hblk_pref
        rw [hpos] at hpw_prev
        have hblk_at_prev := hblk_pref pref.length hcs_le le_rfl
        rw [List.take_of_length_le le_rfl] at hblk_at_prev
        have hc_le_val2 : c ≤ pointVal2 n (n - (t + 2 * pref.length)) (L + 2 + pref.sum) ξ := by
          have hw_sum : L + 2 + pref.sum + c ≤ pointWall n (n - (t + 2 * pref.length)) (L + 2 + pref.sum) ξ := by
            rw [← hpw_prev, ← hpos]; omega
          unfold pointWall at hw_sum
          omega
        have hsame := symRep_same_wall_of_le_val2 (n := n) (k := n - (t + 2 * pref.length))
          (l := L + 2 + pref.sum) (c := c) (by simp at htm; omega) (Nat.sub_le _ _) hξ hblk_at_prev hc_le_val2
        have hk_eq : n - (t + 2 * pref.length) - 2 = n - (t + 2 * (pref ++ [c]).length) := by
          simp; omega
        have hl_eq : L + 2 + pref.sum + c = L + 2 + (st.pos + c) := by omega
        dsimp
        rw [hpw_prev, ← hsame.2.1, hk_eq, hl_eq]
      · intro x j hj hst_j
        by_cases hj_last : j = (pref ++ [c]).length
        · subst hj_last
          have htake : (pref ++ [c]).take (pref ++ [c]).length = pref ++ [c] :=
            List.take_of_length_le le_rfl
          rw [htake] at hst_j
          unfold isEpochStartAt at hst_j
          rw [hst'_eq, hst_def, hstep_eq] at hst_j
          simp at hst_j
        · have hj_le : j ≤ pref.length := by simp at hj hj_last; omega
          have htake : (pref ++ [c]).take j = pref.take j := List.take_append_of_le_length hj_le
          rw [htake] at hst_j ⊢
          rcases hstarts x j hj_le hst_j with ⟨hx_lt, hbx, hsame, hpast⟩
          refine ⟨hx_lt, hbx, hsame, fun hnot => ?_⟩
          exact lt_of_lt_of_le (hpast hnot) (by simp [hpos])
    · have h1f : (st.inEpoch && decide (L + 2 + (st.pos + c) ≤ st.curWall)) = false :=
        Bool.eq_false_iff.mpr h1
      have hpos_gt : ∀ x j, j ≤ pref.length → isEpochStartAt n t L ξ x (pref.take j) = true →
          pointWall n (n - (t + 2 * j)) (L + 2 + (pref.take j).sum) ξ < L + 2 + (st.pos + c) := by
        intro x j hj hst_j
        by_cases hcur : st.inEpoch = true ∧ st.curEp = x
        · have hcs := (hstarts x j hj hst_j).2.2.1 hcur
          subst hcs
          have hwall_eq := (hin_true hcur.1).2.2.2.2.2.1
          have hnot_le : ¬ (L + 2 + (st.pos + c) ≤ st.curWall) := by
            intro hle; apply h1; simp [hcur.1, hle]
          rw [← hwall_eq]; omega
        · have hlt := (hstarts x j hj hst_j).2.2.2 hcur; omega
      by_cases h2b : isBlack n (n - (t + 2 * (st.step + 1))) (L + 2 + (st.pos + c)) ξ
      · have hstep_eq : stepEpochState n t L ξ st c =
            { step := st.step + 1, pos := st.pos + c, curEp := st.nextIdx,
              nextIdx := st.nextIdx + 1, inEpoch := true, curStart := st.step + 1,
              curWall := pointWall n (n - (t + 2 * (st.step + 1))) (L + 2 + (st.pos + c)) ξ,
              curWidth := pointVal2 n (n - (t + 2 * (st.step + 1))) (L + 2 + (st.pos + c)) ξ,
              justEntered := true } := by
          simp [stepEpochState, h1f, h2b]
        rw [hstep_eq]
        have hlen_p : (pref ++ [c]).length = st.step + 1 := by simp [hstep]
        have hsum_p : (pref ++ [c]).sum = st.pos + c := by simp [hpos]
        have h2' : isBlack n (n - (t + 2 * (pref ++ [c]).length)) (L + 2 + (pref ++ [c]).sum) ξ := by
          rw [hlen_p, hsum_p]; exact h2b
        have hst_new : isEpochStartAt n t L ξ st.nextIdx (pref ++ [c]) = true := by
          unfold isEpochStartAt
          rw [hst'_eq, hst_def, hstep_eq]
          simp
        refine ⟨by simp [hstep], by simp [hpos], fun h => by simp at h, ?_, ?_⟩
        · intro _
          have htake : (pref ++ [c]).take (st.step + 1) = pref ++ [c] := by
            rw [← hlen_p]; exact List.take_of_length_le le_rfl
          refine ⟨by simp [hstep], rfl, by simp [pointWall],
            by simpa [htake] using hst_new,
            by simpa [htake, hlen_p, hsum_p] using h2b,
            by simp [htake, hlen_p, hsum_p],
            fun _ => by simp [hlen_p, hsum_p]⟩
        · intro x j hj hst_j
          by_cases hj_last : j = (pref ++ [c]).length
          · subst hj_last
            have htake : (pref ++ [c]).take (pref ++ [c]).length = pref ++ [c] :=
              List.take_of_length_le le_rfl
            rw [htake] at hst_j
            unfold isEpochStartAt at hst_j
            rw [hst'_eq, hst_def, hstep_eq] at hst_j
            simp only [Bool.true_and, decide_eq_true_eq] at hst_j
            subst hst_j
            refine ⟨by simp, by rw [htake]; exact h2',
              fun _ => by simp [hlen_p], fun hnot => absurd ⟨rfl, rfl⟩ hnot⟩
          · have hj_le : j ≤ pref.length := by simp at hj hj_last; omega
            have htake : (pref ++ [c]).take j = pref.take j := List.take_append_of_le_length hj_le
            rw [htake] at hst_j ⊢
            rcases hstarts x j hj_le hst_j with ⟨hx_lt, hbx, _, _⟩
            refine ⟨by dsimp; omega, hbx, fun hnot => by dsimp at hnot; omega, fun _ => ?_⟩
            simpa [hpos] using hpos_gt x j hj_le hst_j
      · have hstep_eq : stepEpochState n t L ξ st c =
            { st with step := st.step + 1, pos := st.pos + c, inEpoch := false, justEntered := false } := by
          simp [stepEpochState, h1f, h2b]
        rw [hstep_eq]
        have hlen_p : (pref ++ [c]).length = st.step + 1 := by simp [hstep]
        have hsum_p : (pref ++ [c]).sum = st.pos + c := by simp [hpos]
        have hw' : isWhite n (n - (t + 2 * (pref ++ [c]).length)) (L + 2 + (st.pos + c)) ξ := by
          have hk13 : 13 ≤ n - (t + 2 * (pref ++ [c]).length) := by simp at htm; omega
          rcases isBlack_or_isWhite hk13 (Nat.sub_le _ _) ξ with hb | hw
          · exact absurd (by rwa [← hlen_p]) h2b
          · exact hw
        refine ⟨by simp [hstep], by simp [hpos],
          fun _ => by simpa using hw',
          fun h => by simp at h, ?_⟩
        intro x j hj hst_j
        by_cases hj_last : j = (pref ++ [c]).length
        · subst hj_last
          have htake : (pref ++ [c]).take (pref ++ [c]).length = pref ++ [c] :=
            List.take_of_length_le le_rfl
          rw [htake] at hst_j
          unfold isEpochStartAt at hst_j
          rw [hst'_eq, hst_def, hstep_eq] at hst_j
          simp at hst_j
        · have hj_le : j ≤ pref.length := by simp at hj hj_last; omega
          have htake : (pref ++ [c]).take j = pref.take j := List.take_append_of_le_length hj_le
          rw [htake] at hst_j ⊢
          rcases hstarts x j hj_le hst_j with ⟨hx_lt, hbx, _, _⟩
          refine ⟨hx_lt, hbx, fun hnot => by simp at hnot, fun _ => ?_⟩
          simpa [hpos] using hpos_gt x j hj_le hst_j

theorem runEpochState_prefix_invariants (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (cs : List ℕ) (h2 : ∀ c ∈ cs, 2 ≤ c) (htm : t + 2 * cs.length + 15 ≤ n) :
    ∀ k ≤ cs.length,
      let st := runEpochState n t L ξ (cs.take k)
      st.step = k ∧
      st.pos = (cs.take k).sum ∧
      (st.inEpoch = false → isWhite n (n - (t + 2 * k)) (L + 2 + st.pos) ξ) ∧
      (st.inEpoch = true →
        st.curStart ≤ k ∧
        st.curEp + 1 = st.nextIdx ∧
        L + 2 + st.pos ≤ st.curWall ∧
        isEpochStartAt n t L ξ st.curEp (cs.take st.curStart) = true ∧
        isBlack n (n - (t + 2 * st.curStart)) (L + 2 + (cs.take st.curStart).sum) ξ ∧
        st.curWall = pointWall n (n - (t + 2 * st.curStart)) (L + 2 + (cs.take st.curStart).sum) ξ ∧
        ((∀ j, st.curStart ≤ j → j ≤ k →
            isBlack n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ) →
          st.curWall = pointWall n (n - (t + 2 * k)) (L + 2 + st.pos) ξ)) ∧
      (∀ x j, j ≤ k → isEpochStartAt n t L ξ x (cs.take j) = true →
        x < st.nextIdx ∧
        isBlack n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ ∧
        ((st.inEpoch = true ∧ st.curEp = x) → st.curStart = j) ∧
        (¬ (st.inEpoch = true ∧ st.curEp = x) →
          pointWall n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ < L + 2 + st.pos)) := by
  intro k hk
  have hr := runEpochState_pref_invariants n t L hξ (cs.take k)
    (by rw [List.length_take, Nat.min_eq_left hk]; omega)
    (fun c hc => h2 c (List.mem_of_mem_take hc))
  rcases hr with ⟨hs, hp, hw, hin, hst⟩
  have hlen : (cs.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
  rw [hlen] at hs hw hin hst
  refine ⟨hs, hp, hw, ?_, ?_⟩
  · intro h_in
    rcases hin h_in with ⟨hcs, hce, hpw, hst_ep, hblk, hwall, hwall_end⟩
    have htake_cs : (cs.take k).take (runEpochState n t L ξ (cs.take k)).curStart =
        cs.take (runEpochState n t L ξ (cs.take k)).curStart := by
      rw [List.take_take, Nat.min_eq_left hcs]
    refine ⟨hcs, hce, hpw, by simpa [htake_cs] using hst_ep,
      by simpa [htake_cs] using hblk, by simpa [htake_cs] using hwall, ?_⟩
    intro hblk_all
    exact hwall_end fun j hj1 hj2 => by
      simpa [List.take_take, Nat.min_eq_left hj2] using hblk_all j hj1 hj2
  · intro x j hj hst_j
    have htake_j : (cs.take k).take j = cs.take j := by
      rw [List.take_take, Nat.min_eq_left hj]
    simpa [htake_j] using hst x j hj (by rwa [htake_j])

theorem epochEndStep_le_len (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) (x : ℕ) :
    epochEndStep n t L ξ cs x ≤ cs.length := by
  unfold epochEndStep; dsimp only
  split_ifs with hE
  · have hmem := Finset.min'_mem _ hE
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
  · exact le_rfl

theorem epochStartStep_le_epochEndStep (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) {x : ℕ}
    (hx : x < epochCount n t L ξ cs) :
    epochStartStep n t L ξ cs x ≤ epochEndStep n t L ξ cs x := by
  have hs := (epochStartStep_spec n t L ξ cs hx).1
  unfold epochEndStep; dsimp only
  split_ifs with hE
  · have hmem := Finset.min'_mem _ hE
    exact (Finset.mem_filter.mp hmem).2.1.le
  · exact hs

theorem epoch_order_and_wall_mono (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (cs : List ℕ) (h2 : ∀ c ∈ cs, 2 ≤ c) (htm : t + 2 * cs.length + 15 ≤ n)
    {x y : ℕ} (hxy : x < y) (hy : y < epochCount n t L ξ cs) :
    epochEndStep n t L ξ cs x ≤ epochStartStep n t L ξ cs y ∧
      epochWall n t L ξ cs x < L + 2 + (cs.take (epochStartStep n t L ξ cs y)).sum ∧
      epochWall n t L ξ cs x < epochWall n t L ξ cs y := by
  have hx : x < epochCount n t L ξ cs := lt_trans hxy hy
  rcases epochStartStep_spec n t L ξ cs hx with ⟨hsx_le, hstx⟩
  rcases epochStartStep_spec n t L ξ cs hy with ⟨hsy_le, hsty⟩
  set sx := epochStartStep n t L ξ cs x
  set sy := epochStartStep n t L ξ cs y
  have hinv_y := runEpochState_prefix_invariants n t L hξ cs h2 htm sy hsy_le
  have hsy_lt : sx < sy := by
    by_contra hnot
    have hinv_x := runEpochState_prefix_invariants n t L hξ cs h2 htm sx hsx_le
    have hle_yx : sy ≤ sx := by omega
    have hx_lt_stx : y < (runEpochState n t L ξ (cs.take sx)).nextIdx :=
      (hinv_x.2.2.2.2 y sy hle_yx hsty).1
    have hje_x : (runEpochState n t L ξ (cs.take sx)).justEntered = true := by
      unfold isEpochStartAt at hstx
      exact (Bool.and_eq_true _ _ |>.mp hstx).1
    have hcur_x : (runEpochState n t L ξ (cs.take sx)).curEp = x := by
      unfold isEpochStartAt at hstx
      simpa [decide_eq_true_eq] using (Bool.and_eq_true _ _ |>.mp hstx).2
    have hnxt_eq : (runEpochState n t L ξ (cs.take sx)).curEp + 1 =
        (runEpochState n t L ξ (cs.take sx)).nextIdx :=
      (hinv_x.2.2.2.1 (runEpochState_justEntered_imp_inEpoch n t L ξ _ hje_x)).2.1
    omega
  have hinv_y_x := hinv_y.2.2.2.2 x sx hsy_lt.le hstx
  have hnot_cur : ¬ ((runEpochState n t L ξ (cs.take sy)).inEpoch = true ∧
      (runEpochState n t L ξ (cs.take sy)).curEp = x) := by
    intro hcur
    unfold isEpochStartAt at hsty
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsty
    omega
  have hwx_lt : epochWall n t L ξ cs x < L + 2 + (cs.take sy).sum := by
    have hlt := hinv_y_x.2.2.2 hnot_cur
    rwa [hinv_y.2.1] at hlt
  have hex_le_sy : epochEndStep n t L ξ cs x ≤ sy := by
    unfold epochEndStep; dsimp only
    set E := (Finset.range (cs.length + 1)).filter
      (fun j => sx < j ∧ (epochWall n t L ξ cs x < L + 2 + (cs.take j).sum ∨ j = cs.length))
    have hsy_mem : sy ∈ E := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hsy_lt, Or.inl hwx_lt⟩
    rw [dif_pos ⟨sy, hsy_mem⟩]
    exact Finset.min'_le E sy hsy_mem
  have hwx_lt_wy : epochWall n t L ξ cs x < epochWall n t L ξ cs y := by
    have hwy : L + 2 + (cs.take sy).sum ≤ epochWall n t L ξ cs y :=
      Nat.le_add_right _ _
    exact lt_of_lt_of_le hwx_lt hwy
  exact ⟨hex_le_sy, hwx_lt, hwx_lt_wy⟩

theorem epoch_active_during_interval (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (cs : List ℕ) (h2 : ∀ c ∈ cs, 2 ≤ c) (htm : t + 2 * cs.length + 15 ≤ n)
    {x : ℕ} (hx : x < epochCount n t L ξ cs)
    {j : ℕ} (hj1 : epochStartStep n t L ξ cs x ≤ j) (hj2 : j < epochEndStep n t L ξ cs x) :
    (runEpochState n t L ξ (cs.take j)).inEpoch = true ∧
      (runEpochState n t L ξ (cs.take j)).curEp = x := by
  have hex_le := epochEndStep_le_len n t L ξ cs x
  have hj_le : j ≤ cs.length := by omega
  rcases epochStartStep_spec n t L ξ cs hx with ⟨hsx_le, hstx⟩
  set sx := epochStartStep n t L ξ cs x
  have hinv_j := runEpochState_prefix_invariants n t L hξ cs h2 htm j hj_le
  by_contra hnot
  have hwx_lt := (hinv_j.2.2.2.2 x sx hj1 hstx).2.2.2 hnot
  rw [hinv_j.2.1] at hwx_lt
  rcases eq_or_lt_of_le hj1 with rfl | hj_gt
  · dsimp only [epochWall, pointWall] at hwx_lt; omega
  · unfold epochEndStep at hj2; dsimp only at hj2
    set E := (Finset.range (cs.length + 1)).filter
      (fun m => sx < m ∧ (epochWall n t L ξ cs x < L + 2 + (cs.take m).sum ∨ m = cs.length))
    have hj_mem : j ∈ E := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hj_gt, Or.inl hwx_lt⟩
    rw [dif_pos ⟨j, hj_mem⟩] at hj2
    exact absurd (Finset.min'_le E j hj_mem) (not_le_of_gt hj2)

theorem epoch_duration_le_width (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (cs : List ℕ) (h2 : ∀ c ∈ cs, 2 ≤ c) (htm : t + 2 * cs.length + 15 ≤ n)
    {x : ℕ} (hx : x < epochCount n t L ξ cs) :
    2 * (epochEndStep n t L ξ cs x - 1 - epochStartStep n t L ξ cs x) ≤
        epochWidth n t L ξ cs x ∧
      epochEndStep n t L ξ cs x - epochStartStep n t L ξ cs x ≤
        epochWidth n t L ξ cs x + 1 := by
  rcases epochStartStep_spec n t L ξ cs hx with ⟨hsx_le, hstx⟩
  have hse := epochStartStep_le_epochEndStep n t L ξ cs hx
  have hex_le := epochEndStep_le_len n t L ξ cs x
  set sx := epochStartStep n t L ξ cs x
  set ex := epochEndStep n t L ξ cs x
  by_cases hlt : sx + 1 ≤ ex
  · set j := ex - 1
    have hj1 : sx ≤ j := by omega
    have hj2 : j < ex := by omega
    have hj_le : j ≤ cs.length := by omega
    have hact := epoch_active_during_interval n t L hξ cs h2 htm hx hj1 hj2
    have hinv_j := runEpochState_prefix_invariants n t L hξ cs h2 htm j hj_le
    rcases hinv_j.2.2.2.1 hact.1 with ⟨_, _, hpos_le_w, _, _, hwall_j, _⟩
    have hsx_eq : (runEpochState n t L ξ (cs.take j)).curStart = sx :=
      (hinv_j.2.2.2.2 x sx hj1 hstx).2.2.1 hact
    have hwall_eq : (runEpochState n t L ξ (cs.take j)).curWall = epochWall n t L ξ cs x := by
      rw [hwall_j, hsx_eq]; rfl
    have hsum_diff : 2 * (j - sx) + (cs.take sx).sum ≤ (cs.take j).sum := by
      have hsplit : cs.take j = cs.take sx ++ (cs.take j).drop sx := by
        have h := (List.take_append_drop sx (cs.take j)).symm
        rwa [List.take_take, Nat.min_eq_left hj1] at h
      have h2drop : 2 * (j - sx) ≤ ((cs.take j).drop sx).sum := by
        have hlen : ((cs.take j).drop sx).length = j - sx := by
          simp [List.length_drop, List.length_take, Nat.min_eq_left hj_le]
        have hdrop2 : ∀ l : List ℕ, (∀ c ∈ l, 2 ≤ c) → 2 * l.length ≤ l.sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons a l ihl =>
            have ha := hl a (by simp)
            have hl' := ihl (fun y hy => hl y (by simp [hy]))
            simp only [List.length_cons, List.sum_cons]; omega
        rw [← hlen]
        exact hdrop2 _ fun c hc => h2 c (List.mem_of_mem_take (List.mem_of_mem_drop hc))
      rw [hsplit, List.sum_append]
      omega
    have hle_w : L + 2 + (cs.take j).sum ≤ epochWall n t L ξ cs x := by
      rw [hinv_j.2.1, hwall_eq] at hpos_le_w; exact hpos_le_w
    have hw_def : epochWall n t L ξ cs x = L + 2 + (cs.take sx).sum + epochWidth n t L ξ cs x := rfl
    omega
  · omega

theorem epochStartStep_strictMono (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (cs : List ℕ) (h2 : ∀ c ∈ cs, 2 ≤ c) (htm : t + 2 * cs.length + 15 ≤ n)
    {x y : ℕ} (hxy : x < y) (hy : y < epochCount n t L ξ cs) :
    epochStartStep n t L ξ cs x < epochStartStep n t L ξ cs y := by
  have hx : x < epochCount n t L ξ cs := lt_trans hxy hy
  rcases epochStartStep_spec n t L ξ cs hx with ⟨hsx_le, hstx⟩
  rcases epochStartStep_spec n t L ξ cs hy with ⟨_, hsty⟩
  by_contra hnot
  have hinv_x := runEpochState_prefix_invariants n t L hξ cs h2 htm
    (epochStartStep n t L ξ cs x) hsx_le
  have hyle : epochStartStep n t L ξ cs y ≤ epochStartStep n t L ξ cs x := by omega
  have hy_lt : y < (runEpochState n t L ξ (cs.take (epochStartStep n t L ξ cs x))).nextIdx :=
    (hinv_x.2.2.2.2 y (epochStartStep n t L ξ cs y) hyle hsty).1
  have hje : (runEpochState n t L ξ (cs.take (epochStartStep n t L ξ cs x))).justEntered = true := by
    unfold isEpochStartAt at hstx; exact (Bool.and_eq_true _ _ |>.mp hstx).1
  have hcur : (runEpochState n t L ξ (cs.take (epochStartStep n t L ξ cs x))).curEp = x := by
    unfold isEpochStartAt at hstx; simpa [decide_eq_true_eq] using (Bool.and_eq_true _ _ |>.mp hstx).2
  have hnxt := (hinv_x.2.2.2.1 (runEpochState_justEntered_imp_inEpoch n t L ξ _ hje)).2.1
  omega

theorem epochEndStep_lt_len_of_lt_sub_two (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (cs : List ℕ) (h2 : ∀ c ∈ cs, 2 ≤ c) (htm : t + 2 * cs.length + 15 ≤ n)
    {x : ℕ} (hx : x + 2 < epochCount n t L ξ cs) :
    epochEndStep n t L ξ cs x < cs.length := by
  have hord := epoch_order_and_wall_mono n t L hξ cs h2 htm (by omega : x < x + 1) (by omega)
  have hmono := epochStartStep_strictMono n t L hξ cs h2 htm
    (by omega : x + 1 < epochCount n t L ξ cs - 1) (by omega)
  have hlast := (epochStartStep_spec n t L ξ cs (by omega : epochCount n t L ξ cs - 1 < epochCount n t L ξ cs)).1
  omega

theorem epochStartStep_lt_epochEndStep (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (cs : List ℕ) (h2 : ∀ c ∈ cs, 2 ≤ c) (htm : t + 2 * cs.length + 15 ≤ n)
    {x : ℕ} (hx : x + 1 < epochCount n t L ξ cs) :
    epochStartStep n t L ξ cs x < epochEndStep n t L ξ cs x := by
  have hord := epoch_order_and_wall_mono n t L hξ cs h2 htm (by omega : x < x + 1) hx
  unfold epochEndStep; dsimp only
  split_ifs with hE
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hE)).2.1
  · have hmem : epochStartStep n t L ξ cs (x + 1) ∈ (Finset.range (cs.length + 1)).filter
        (fun j => epochStartStep n t L ξ cs x < j ∧
          (pointWall n (n - (t + 2 * epochStartStep n t L ξ cs x))
              (L + 2 + (cs.take (epochStartStep n t L ξ cs x)).sum) ξ < L + 2 + (cs.take j).sum ∨
            j = cs.length)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        (epochStartStep_spec n t L ξ cs hx).1),
        epochStartStep_strictMono n t L hξ cs h2 htm (by omega : x < x + 1) hx,
        Or.inl hord.2.1⟩
    exact absurd ⟨_, hmem⟩ hE

private theorem list_take_succ_eq_append_getD (cs : List ℕ) {j : ℕ} (hj : j < cs.length) :
    cs.take (j + 1) = cs.take j ++ [cs.getD j 0] := by
  induction cs generalizing j with
  | nil => simp at hj
  | cons a cs ih =>
    cases j with
    | zero => simp [List.getD_cons_zero]
    | succ j =>
      simp only [List.take_succ_cons, List.getD_cons_succ, List.cons_append]
      congr 1
      exact ih (by simp at hj; omega)

private theorem black_wall_exit_ge_twenty {n kj lj lj' : ℕ} (hk15 : 15 ≤ kj) (hkj : kj ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hblk1 : isBlack n kj lj ξ)
    (hblk2 : isBlack n (kj - 2) lj' ξ) (hgt : lj + pointVal2 n kj lj ξ < lj') :
    pointVal2 n kj lj ξ + 20 ≤ lj' - lj := by
  set wx := lj + pointVal2 n kj lj ξ
  set δ := lj' - wx
  have hδ1 : 1 ≤ δ := by omega
  have hδ_not : ¬ δ ≤ 19 := by
    intro hδ19
    have hsmall : |symRep (3 ^ kj) (projMod3Pow n kj hkj (ξ * (halfMod3Pow n) ^ lj))| < (3 : ℤ) ^ (kj - 1) := by
      have h1 := (isBlack_iff_symRepAt.mp hblk1).2.2
      simp only [symRepAt, hkj, ↓reduceDIte] at h1
      have hlt_pow : (3 : ℤ) ^ (kj - 12) < (3 : ℤ) ^ (kj - 1) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      exact lt_trans h1 hlt_pow
    have hcw := black_canonical_wall (n := n) (k := kj) (l := lj) (by omega) hkj hξ hsmall
    have hwall_odd : (symRep (3 ^ kj) (projMod3Pow n kj hkj (ξ * (halfMod3Pow n) ^ wx))).natAbs % 2 = 1 := by
      have hlj_eq : lj + val2 (symRep (3 ^ kj) (projMod3Pow n kj hkj (ξ * (halfMod3Pow n) ^ lj))).natAbs = wx := by
        simp only [symRepAt, hkj, ↓reduceDIte, pointVal2, wx]
      rw [← hlj_eq, hcw.2.2]
      split_ifs
      · exact_mod_cast hcw.1
      · rw [Int.natAbs_neg]; exact_mod_cast hcw.1
    have hwall_bd : |symRep (3 ^ kj) (projMod3Pow n kj hkj (ξ * (halfMod3Pow n) ^ wx))| < (3 : ℤ) ^ (kj - 12) := by
      have hlj_eq : lj + val2 (symRep (3 ^ kj) (projMod3Pow n kj hkj (ξ * (halfMod3Pow n) ^ lj))).natAbs = wx := by
        simp only [symRepAt, hkj, ↓reduceDIte, pointVal2, wx]
      rw [← hlj_eq, hcw.2.2]
      set r := symRep (3 ^ kj) (projMod3Pow n kj hkj (ξ * (halfMod3Pow n) ^ lj))
      have hr_ne : r ≠ 0 := symRep_unit_ne_zero (by omega) hkj hξ
      have hf := two_pow_val2_mul_oddPart r.natAbs (Int.natAbs_pos.mpr hr_ne)
      have h2v : 1 ≤ 2 ^ val2 r.natAbs := Nat.one_le_pow _ 2 (by decide)
      have hu_le : (oddPart r.natAbs : ℤ) ≤ |r| := by
        conv_rhs => rw [Int.abs_eq_natAbs, ← hf]
        exact_mod_cast Nat.le_mul_of_pos_left (oddPart r.natAbs) h2v
      have hrbd := (isBlack_iff_symRepAt.mp hblk1).2.2
      simp only [symRepAt, hkj, ↓reduceDIte] at hrbd
      split_ifs <;> simp only [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)] <;> linarith
    have hw_moat := white_moat_right_of_wall hk15 hkj hδ1 hδ19 ξ hwall_odd hwall_bd
    have hblk_ex' := (isBlack_iff_symRepAt.mp hblk2).2.2
    have hwx_d : wx + δ = lj' := by omega
    simp only [symRepAt, show kj - 2 ≤ n by omega, ↓reduceDIte] at hblk_ex'
    rw [← hwx_d, show kj - 2 - 12 = kj - 14 by omega] at hblk_ex'
    linarith
  omega

private theorem epoch_exit_white_or_moatSkip (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (cs : List ℕ) (h2 : ∀ c ∈ cs, 2 ≤ c) (htm : t + 2 * cs.length + 15 ≤ n)
    {x : ℕ} (hx : x + 2 < epochCount n t L ξ cs) :
    (∃ j ∈ Finset.Ioc (epochStartStep n t L ξ cs x) (epochEndStep n t L ξ cs x),
      isWhite n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ) ∨
    (isBlack n (n - (t + 2 * (epochEndStep n t L ξ cs x - 1)))
        (L + 2 + (cs.take (epochEndStep n t L ξ cs x - 1)).sum) ξ ∧
      pointVal2 n (n - (t + 2 * (epochEndStep n t L ξ cs x - 1)))
        (L + 2 + (cs.take (epochEndStep n t L ξ cs x - 1)).sum) ξ + 20 ≤
        cs.getD (epochEndStep n t L ξ cs x - 1) 0) := by
  have hxq : x < epochCount n t L ξ cs := by omega
  have hex_lt_len : epochEndStep n t L ξ cs x < cs.length :=
    epochEndStep_lt_len_of_lt_sub_two n t L hξ cs h2 htm hx
  set sx := epochStartStep n t L ξ cs x
  set ex := epochEndStep n t L ξ cs x
  have hsx_lt_ex : sx < ex := epochStartStep_lt_epochEndStep n t L hξ cs h2 htm (by omega)
  by_cases hwhite_ex : ∃ j ∈ Finset.Ioc sx ex, isWhite n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ
  · exact Or.inl hwhite_ex
  · right
    push Not at hwhite_ex
    have hblk_all : ∀ j, sx ≤ j → j ≤ ex - 1 →
        isBlack n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ := by
      intro j hj1 hj2
      rcases eq_or_lt_of_le hj1 with rfl | hj_gt
      · exact ((runEpochState_prefix_invariants n t L hξ cs h2 htm sx
          (epochStartStep_spec n t L ξ cs hxq).1).2.2.2.2 x sx le_rfl
          (epochStartStep_spec n t L ξ cs hxq).2).2.1
      · have hj_mem : j ∈ Finset.Ioc sx ex := Finset.mem_Ioc.mpr ⟨hj_gt, by omega⟩
        have hnw := hwhite_ex j hj_mem
        have hk13 : 13 ≤ n - (t + 2 * j) := by omega
        rcases isBlack_or_isWhite hk13 (Nat.sub_le _ _) ξ with hb | hw
        · exact hb
        · exact absurd hw hnw
    have hblk_ex : isBlack n (n - (t + 2 * ex)) (L + 2 + (cs.take ex).sum) ξ := by
      have hj_mem : ex ∈ Finset.Ioc sx ex := Finset.mem_Ioc.mpr ⟨hsx_lt_ex, le_rfl⟩
      have hnw := hwhite_ex ex hj_mem
      have hk13 : 13 ≤ n - (t + 2 * ex) := by omega
      rcases isBlack_or_isWhite hk13 (Nat.sub_le _ _) ξ with hb | hw
      · exact hb
      · exact absurd hw hnw
    set jm := ex - 1
    have hact := epoch_active_during_interval n t L hξ cs h2 htm hxq (by omega : sx ≤ jm) (by omega : jm < ex)
    have hinv_jm := runEpochState_prefix_invariants n t L hξ cs h2 htm jm (by omega)
    have hsx_eq : (runEpochState n t L ξ (cs.take jm)).curStart = sx :=
      (hinv_jm.2.2.2.2 x sx (by omega) (epochStartStep_spec n t L ξ cs hxq).2).2.2.1 hact
    have hwall_eq : (runEpochState n t L ξ (cs.take jm)).curWall = epochWall n t L ξ cs x := by
      rw [(hinv_jm.2.2.2.1 hact.1).2.2.2.2.2.1, hsx_eq]; rfl
    have hpw_jm : epochWall n t L ξ cs x = pointWall n (n - (t + 2 * jm)) (L + 2 + (cs.take jm).sum) ξ := by
      have h7 := (hinv_jm.2.2.2.1 hact.1).2.2.2.2.2.2 (by rw [hsx_eq]; exact hblk_all)
      rw [hwall_eq, hinv_jm.2.1] at h7
      exact h7
    have hex_gt_wall : epochWall n t L ξ cs x < L + 2 + (cs.take ex).sum := by
      have hex_def : ex = epochEndStep n t L ξ cs x := rfl
      unfold epochEndStep at hex_def; dsimp only at hex_def
      split_ifs at hex_def with hE
      · have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ hE)).2.2
        rw [← hex_def] at hmem
        rcases hmem with hlt_w | heq_len
        · exact hlt_w
        · exact absurd heq_len hex_lt_len.ne
      · omega
    have htake_ex : cs.take ex = cs.take jm ++ [cs.getD jm 0] := by
      rw [show ex = jm + 1 by omega]
      exact list_take_succ_eq_append_getD cs (by omega)
    have hsum_ex : (cs.take ex).sum = (cs.take jm).sum + cs.getD jm 0 := by
      rw [htake_ex, List.sum_append, List.sum_singleton]
    have hblk_jm : isBlack n (n - (t + 2 * jm)) (L + 2 + (cs.take jm).sum) ξ := hblk_all jm (by omega) le_rfl
    have hblk_ex2 : isBlack n (n - (t + 2 * jm) - 2) (L + 2 + (cs.take ex).sum) ξ := by
      rwa [show n - (t + 2 * jm) - 2 = n - (t + 2 * ex) by omega]
    have hgt_jm : (L + 2 + (cs.take jm).sum) +
        pointVal2 n (n - (t + 2 * jm)) (L + 2 + (cs.take jm).sum) ξ < L + 2 + (cs.take ex).sum := by
      have hpw_def : pointWall n (n - (t + 2 * jm)) (L + 2 + (cs.take jm).sum) ξ =
          (L + 2 + (cs.take jm).sum) + pointVal2 n (n - (t + 2 * jm)) (L + 2 + (cs.take jm).sum) ξ := rfl
      omega
    have hge20 := black_wall_exit_ge_twenty (by omega : 15 ≤ n - (t + 2 * jm)) (Nat.sub_le _ _) hξ
      hblk_jm hblk_ex2 hgt_jm
    exact ⟨hblk_jm, by omega⟩

theorem epochCount_le_two_add_white_add_moat (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (cs : List ℕ) (h2 : ∀ c ∈ cs, 2 ≤ c) (htm : t + 2 * cs.length + 15 ≤ n) :
    epochCount n t L ξ cs ≤ 2 + whiteCount n t L ξ cs + moatSkipCount n t L ξ cs := by
  set q := epochCount n t L ξ cs
  by_cases hq2 : q ≤ 2
  · omega
  · have hsplit_le : q - 2 ≤
        (Finset.range (q - 2)).sum (fun x =>
          if ∃ j ∈ Finset.Ioc (epochStartStep n t L ξ cs x) (epochEndStep n t L ξ cs x),
              isWhite n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ then 1 else 0) +
        (Finset.range (q - 2)).sum (fun x =>
          if isBlack n (n - (t + 2 * (epochEndStep n t L ξ cs x - 1)))
                (L + 2 + (cs.take (epochEndStep n t L ξ cs x - 1)).sum) ξ ∧
              pointVal2 n (n - (t + 2 * (epochEndStep n t L ξ cs x - 1)))
                (L + 2 + (cs.take (epochEndStep n t L ξ cs x - 1)).sum) ξ + 20 ≤
                cs.getD (epochEndStep n t L ξ cs x - 1) 0 then 1 else 0) := by
      have h1_le : ∀ x ∈ Finset.range (q - 2), 1 ≤
          (if ∃ j ∈ Finset.Ioc (epochStartStep n t L ξ cs x) (epochEndStep n t L ξ cs x),
              isWhite n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ then 1 else 0) +
          (if isBlack n (n - (t + 2 * (epochEndStep n t L ξ cs x - 1)))
                (L + 2 + (cs.take (epochEndStep n t L ξ cs x - 1)).sum) ξ ∧
              pointVal2 n (n - (t + 2 * (epochEndStep n t L ξ cs x - 1)))
                (L + 2 + (cs.take (epochEndStep n t L ξ cs x - 1)).sum) ξ + 20 ≤
                cs.getD (epochEndStep n t L ξ cs x - 1) 0 then 1 else 0) := by
        intro x hx
        have hx' : x < q - 2 := Finset.mem_range.mp hx
        have hx2 : x + 2 < epochCount n t L ξ cs := by dsimp [q] at hx'; omega
        rcases epoch_exit_white_or_moatSkip n t L hξ cs h2 htm hx2 with h | h
        · rw [if_pos h]; omega
        · rw [if_pos h]; omega
      calc q - 2 = ∑ _x ∈ Finset.range (q - 2), 1 := by simp
        _ ≤ _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum h1_le
    have hwhite_le :
        (Finset.range (q - 2)).sum (fun x =>
          if ∃ j ∈ Finset.Ioc (epochStartStep n t L ξ cs x) (epochEndStep n t L ξ cs x),
              isWhite n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ then 1 else 0) ≤
          whiteCount n t L ξ cs := by
      rw [whiteCount_eq_sum_range]
      let f : ℕ → ℕ := fun j => if isWhite n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ then 1 else 0
      have hsub1 : ∀ x ∈ Finset.range (q - 2),
          (if ∃ j ∈ Finset.Ioc (epochStartStep n t L ξ cs x) (epochEndStep n t L ξ cs x),
              isWhite n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ then 1 else 0) ≤
            ∑ j ∈ Finset.Ioc (epochStartStep n t L ξ cs x) (epochEndStep n t L ξ cs x), f j := by
        intro x _
        by_cases hex : ∃ j ∈ Finset.Ioc (epochStartStep n t L ξ cs x) (epochEndStep n t L ξ cs x),
            isWhite n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ
        · rcases hex with ⟨j, hj, hw⟩
          rw [if_pos ⟨j, hj, hw⟩]
          have hj_le : 1 ≤ f j := by dsimp [f]; rw [if_pos hw]
          exact le_trans hj_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
        · rw [if_neg hex]; exact Nat.zero_le _
      have hdisj : (Finset.range (q - 2) : Set ℕ).PairwiseDisjoint
          (fun x => Finset.Ioc (epochStartStep n t L ξ cs x) (epochEndStep n t L ξ cs x)) := by
        intro x hx y hy hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro j hjx hjy
        rcases Finset.mem_Ioc.mp hjx with ⟨hx1, hx2⟩
        rcases Finset.mem_Ioc.mp hjy with ⟨hy1, hy2⟩
        have hxq : x < q - 2 := Finset.mem_range.mp hx
        have hyq : y < q - 2 := Finset.mem_range.mp hy
        have hxc : x < epochCount n t L ξ cs := by dsimp [q] at hxq; omega
        have hyc : y < epochCount n t L ξ cs := by dsimp [q] at hyq; omega
        rcases lt_trichotomy x y with hxy | rfl | hyx
        · have hord := epoch_order_and_wall_mono n t L hξ cs h2 htm hxy hyc
          omega
        · exact hne rfl
        · have hord := epoch_order_and_wall_mono n t L hξ cs h2 htm hyx hxc
          omega
      have hsub2 : (Finset.range (q - 2)).biUnion
            (fun x => Finset.Ioc (epochStartStep n t L ξ cs x) (epochEndStep n t L ξ cs x)) ⊆
          Finset.range cs.length := by
        intro j hj
        rcases Finset.mem_biUnion.mp hj with ⟨x, hx, hj_mem⟩
        have hxq : x < q - 2 := Finset.mem_range.mp hx
        have hx2 : x + 2 < epochCount n t L ξ cs := by dsimp [q] at hxq; omega
        have hex_lt := epochEndStep_lt_len_of_lt_sub_two n t L hξ cs h2 htm hx2
        exact Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Ioc.mp hj_mem).2 hex_lt)
      calc _ ≤ ∑ x ∈ Finset.range (q - 2), ∑ j ∈ Finset.Ioc (epochStartStep n t L ξ cs x) (epochEndStep n t L ξ cs x), f j :=
            Finset.sum_le_sum hsub1
        _ = ∑ j ∈ (Finset.range (q - 2)).biUnion
              (fun x => Finset.Ioc (epochStartStep n t L ξ cs x) (epochEndStep n t L ξ cs x)), f j :=
            (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ j ∈ Finset.range cs.length, f j := Finset.sum_le_sum_of_subset hsub2
    have hmoat_le :
        (Finset.range (q - 2)).sum (fun x =>
          if isBlack n (n - (t + 2 * (epochEndStep n t L ξ cs x - 1)))
                (L + 2 + (cs.take (epochEndStep n t L ξ cs x - 1)).sum) ξ ∧
              pointVal2 n (n - (t + 2 * (epochEndStep n t L ξ cs x - 1)))
                (L + 2 + (cs.take (epochEndStep n t L ξ cs x - 1)).sum) ξ + 20 ≤
                cs.getD (epochEndStep n t L ξ cs x - 1) 0 then 1 else 0) ≤
          moatSkipCount n t L ξ cs := by
      rw [moatSkipCount_eq_sum_range]
      let g : ℕ → ℕ := fun j =>
        if isBlack n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ ∧
            pointVal2 n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ + 20 ≤ cs.getD j 0
          then 1 else 0
      let exm : ℕ → ℕ := fun x => epochEndStep n t L ξ cs x - 1
      have hinj : Set.InjOn exm (Finset.range (q - 2)) := by
        intro x hx y hy heq
        have hxq : x < q - 2 := Finset.mem_range.mp hx
        have hyq : y < q - 2 := Finset.mem_range.mp hy
        have hxc : x + 1 < epochCount n t L ξ cs := by dsimp [q] at hxq; omega
        have hyc : y + 1 < epochCount n t L ξ cs := by dsimp [q] at hyq; omega
        rcases lt_trichotomy x y with hxy | rfl | hyx
        · have hord := epoch_order_and_wall_mono n t L hξ cs h2 htm hxy (by omega)
          have hse_y := epochStartStep_lt_epochEndStep n t L hξ cs h2 htm hyc
          have hse_x := epochStartStep_lt_epochEndStep n t L hξ cs h2 htm hxc
          dsimp [exm] at heq; omega
        · rfl
        · have hord := epoch_order_and_wall_mono n t L hξ cs h2 htm hyx (by omega)
          have hse_y := epochStartStep_lt_epochEndStep n t L hξ cs h2 htm hyc
          have hse_x := epochStartStep_lt_epochEndStep n t L hξ cs h2 htm hxc
          dsimp [exm] at heq; omega
      have hsub_img : (Finset.range (q - 2)).image exm ⊆ Finset.range (cs.length - 1) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
        have hxq : x < q - 2 := Finset.mem_range.mp hx
        have hx2 : x + 2 < epochCount n t L ξ cs := by dsimp [q] at hxq; omega
        have hex_lt := epochEndStep_lt_len_of_lt_sub_two n t L hξ cs h2 htm hx2
        have hse := epochStartStep_lt_epochEndStep n t L hξ cs h2 htm (by omega : x + 1 < epochCount n t L ξ cs)
        have hex1 : 1 ≤ epochEndStep n t L ξ cs x := Nat.lt_of_le_of_lt (Nat.zero_le _) hse
        exact Finset.mem_range.mpr (by dsimp [exm]; omega)
      calc _ = ∑ j ∈ (Finset.range (q - 2)).image exm, g j :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ j ∈ Finset.range (cs.length - 1), g j := Finset.sum_le_sum_of_subset hsub_img
    dsimp [q] at *; omega

private theorem runEpochState_nextIdx_mono (n t L : ℕ) (ξ : ZMod (3 ^ n)) (a b : List ℕ) :
    (runEpochState n t L ξ a).nextIdx ≤ (runEpochState n t L ξ (a ++ b)).nextIdx := by
  induction b using List.reverseRecOn with
  | nil => simp
  | append_singleton b c ih =>
    have hst : runEpochState n t L ξ (a ++ (b ++ [c])) =
        stepEpochState n t L ξ (runEpochState n t L ξ (a ++ b)) c := by
      unfold runEpochState
      rw [← List.append_assoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hst]
    have hstep_le : ∀ st : EpochState, st.nextIdx ≤ (stepEpochState n t L ξ st c).nextIdx := by
      intro st; dsimp [stepEpochState]; split_ifs <;> simp
    exact le_trans ih (hstep_le _)

theorem epoch_interval_covering (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (cs : List ℕ) (h2 : ∀ c ∈ cs, 2 ≤ c) (htm : t + 2 * cs.length + 15 ≤ n)
    {A B : ℕ} (hAB : A ≤ B) (hB : B ≤ cs.length) :
    B - A ≤ whiteCount n t L ξ cs +
      ∑ z ∈ (Finset.range (epochCount n t L ξ cs)).filter
          (fun z => A < epochEndStep n t L ξ cs z ∧ epochStartStep n t L ξ cs z < B),
        (epochWidth n t L ξ cs z + 1) := by
  let S_ep := (Finset.range (epochCount n t L ξ cs)).filter
    (fun z => A < epochEndStep n t L ξ cs z ∧ epochStartStep n t L ξ cs z < B)
  have hcover : ∀ j ∈ Finset.Ico A B,
      isWhite n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ ∨
        ∃ z ∈ S_ep, j ∈ Finset.Ico (epochStartStep n t L ξ cs z) (epochEndStep n t L ξ cs z) := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hjA, hjB⟩
    have hj_le : j ≤ cs.length := by omega
    have hinv_j := runEpochState_prefix_invariants n t L hξ cs h2 htm j hj_le
    by_cases hin : (runEpochState n t L ξ (cs.take j)).inEpoch = true
    · rcases hinv_j.2.2.2.1 hin with ⟨hcs, _, hpw, hst_ep, _, hwall, _⟩
      set z := (runEpochState n t L ξ (cs.take j)).curEp
      have hz_lt_j : z < (runEpochState n t L ξ (cs.take j)).nextIdx :=
        (hinv_j.2.2.2.2 z (runEpochState n t L ξ (cs.take j)).curStart hcs hst_ep).1
      have hmono := runEpochState_nextIdx_mono n t L ξ (cs.take j) (cs.drop j)
      rw [List.take_append_drop] at hmono
      have hz_lt : z < epochCount n t L ξ cs := lt_of_lt_of_le hz_lt_j hmono
      have hsz_eq : epochStartStep n t L ξ cs z = (runEpochState n t L ξ (cs.take j)).curStart := by
        rcases epochStartStep_spec n t L ξ cs hz_lt with ⟨hsz_le, hstz⟩
        set sz := epochStartStep n t L ξ cs z
        rcases lt_trichotomy sz (runEpochState n t L ξ (cs.take j)).curStart with hlt | heq | hgt
        · have htake : cs.take (runEpochState n t L ξ (cs.take j)).curStart =
              cs.take sz ++ ((cs.take (runEpochState n t L ξ (cs.take j)).curStart).drop sz) := by
            have h := (List.take_append_drop sz (cs.take (runEpochState n t L ξ (cs.take j)).curStart)).symm
            rwa [List.take_take, Nat.min_eq_left hlt.le] at h
          have hne : (cs.take (runEpochState n t L ξ (cs.take j)).curStart).drop sz ≠ [] := by
            intro hemp; have hl := congrArg List.length hemp
            simp [List.length_drop, List.length_take, Nat.min_eq_left (by omega : (runEpochState n t L ξ (cs.take j)).curStart ≤ cs.length)] at hl; omega
          have hf := isEpochStartAt_unique n t L ξ z (cs.take sz) _ hstz hne
          rw [← htake, hst_ep] at hf; cases hf
        · exact heq
        · have htake : cs.take sz =
              cs.take (runEpochState n t L ξ (cs.take j)).curStart ++
                ((cs.take sz).drop (runEpochState n t L ξ (cs.take j)).curStart) := by
            have h := (List.take_append_drop (runEpochState n t L ξ (cs.take j)).curStart (cs.take sz)).symm
            rwa [List.take_take, Nat.min_eq_left hgt.le] at h
          have hne : (cs.take sz).drop (runEpochState n t L ξ (cs.take j)).curStart ≠ [] := by
            intro hemp; have hl := congrArg List.length hemp
            simp [List.length_drop, List.length_take, Nat.min_eq_left hsz_le] at hl; omega
          have hf := isEpochStartAt_unique n t L ξ z (cs.take (runEpochState n t L ξ (cs.take j)).curStart) _ hst_ep hne
          rw [← htake, hstz] at hf; cases hf
      have hj_lt_ez : j < epochEndStep n t L ξ cs z := by
        by_contra hnot
        have hez_le_j : epochEndStep n t L ξ cs z ≤ j := by omega
        have hez_lt_len : epochEndStep n t L ξ cs z < cs.length := by omega
        have hez_gt_w : epochWall n t L ξ cs z < L + 2 + (cs.take (epochEndStep n t L ξ cs z)).sum := by
          unfold epochEndStep at hez_lt_len ⊢; dsimp only at hez_lt_len ⊢
          split_ifs at hez_lt_len ⊢ with hE
          · rcases (Finset.mem_filter.mp (Finset.min'_mem _ hE)).2.2 with hw | hl
            · exact hw
            · exact absurd hl hez_lt_len.ne
          · omega
        have hsum_mono : (cs.take (epochEndStep n t L ξ cs z)).sum ≤ (cs.take j).sum := by
          have h := (List.take_append_drop (epochEndStep n t L ξ cs z) (cs.take j)).symm
          rw [List.take_take, Nat.min_eq_left hez_le_j] at h
          have hs := congrArg List.sum h
          rw [List.sum_append] at hs
          omega
        have hwall_eq' : (runEpochState n t L ξ (cs.take j)).curWall = epochWall n t L ξ cs z := by
          rw [hwall, ← hsz_eq]; rfl
        rw [hinv_j.2.1, hwall_eq'] at hpw
        omega
      have hz_mem : z ∈ S_ep := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hz_lt, by omega, by omega⟩
      exact Or.inr ⟨z, hz_mem, Finset.mem_Ico.mpr ⟨by omega, hj_lt_ez⟩⟩
    · left
      have hf : (runEpochState n t L ξ (cs.take j)).inEpoch = false := Bool.eq_false_iff.mpr hin
      have hw := hinv_j.2.2.1 hf
      rwa [hinv_j.2.1] at hw
  have hsub : Finset.Ico A B ⊆
      ((Finset.range cs.length).filter (fun j => isWhite n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ)) ∪
        S_ep.biUnion (fun z => Finset.Ico (epochStartStep n t L ξ cs z) (epochEndStep n t L ξ cs z)) := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hjA, hjB⟩
    rcases hcover j hj with hw | ⟨z, hz, hjz⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hz, hjz⟩)
  have hcard := Finset.card_le_card hsub
  have hcard_un := le_trans hcard (Finset.card_union_le _ _)
  have hwhite_card :
      ((Finset.range cs.length).filter (fun j => isWhite n (n - (t + 2 * j)) (L + 2 + (cs.take j).sum) ξ)).card =
        whiteCount n t L ξ cs := by
    rw [whiteCount_eq_sum_range, Finset.card_filter]
  have hbi_card :
      (S_ep.biUnion (fun z => Finset.Ico (epochStartStep n t L ξ cs z) (epochEndStep n t L ξ cs z))).card ≤
        ∑ z ∈ S_ep, (epochWidth n t L ξ cs z + 1) := by
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun z hz => ?_)
    have hz_lt : z < epochCount n t L ξ cs := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
    rw [Nat.card_Ico]
    exact (epoch_duration_le_width n t L hξ cs h2 htm hz_lt).2
  rw [Nat.card_Ico, hwhite_card] at hcard_un
  exact le_trans hcard_un (Nat.add_le_add_left hbi_card _)

theorem epoch_gap_bound (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (cs : List ℕ) (h2 : ∀ c ∈ cs, 2 ≤ c) (htm : t + 2 * cs.length + 15 ≤ n)
    {x y : ℕ} (hxy : x < y) (hy : y < epochCount n t L ξ cs) :
    epochGap n t L ξ cs x y ≤
      whiteCount n t L ξ cs + epochCount n t L ξ cs +
        ∑ z ∈ Finset.Ioo x y, epochWidth n t L ξ cs z := by
  have hord := epoch_order_and_wall_mono n t L hξ cs h2 htm hxy hy
  have hsy_le := (epochStartStep_spec n t L ξ cs hy).1
  have hcov := epoch_interval_covering n t L hξ cs h2 htm hord.1 hsy_le
  set S_ep := (Finset.range (epochCount n t L ξ cs)).filter
    (fun z => epochEndStep n t L ξ cs x < epochEndStep n t L ξ cs z ∧
      epochStartStep n t L ξ cs z < epochStartStep n t L ξ cs y)
  have hsub_oo : S_ep ⊆ Finset.Ioo x y := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz_r, hz_gt, hz_lt⟩
    have hz_c : z < epochCount n t L ξ cs := Finset.mem_range.mp hz_r
    have hxz : x < z := by
      by_contra hnot
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with rfl | hzx
      · omega
      · have h1 := epoch_order_and_wall_mono n t L hξ cs h2 htm hzx (lt_trans hxy hy)
        have h2s := epochStartStep_le_epochEndStep n t L ξ cs (lt_trans hxy hy)
        omega
    have hzy : z < y := by
      by_contra hnot
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with rfl | hyz
      · omega
      · have h1 := epoch_order_and_wall_mono n t L hξ cs h2 htm hyz hz_c
        have h2s := epochStartStep_le_epochEndStep n t L ξ cs hy
        omega
    exact Finset.mem_Ioo.mpr ⟨hxz, hzy⟩
  have hsum_sub : ∑ z ∈ S_ep, (epochWidth n t L ξ cs z + 1) ≤
      ∑ z ∈ Finset.Ioo x y, (epochWidth n t L ξ cs z + 1) :=
    Finset.sum_le_sum_of_subset hsub_oo
  have h1_rhs : ∑ z ∈ Finset.Ioo x y, (epochWidth n t L ξ cs z + 1) =
      (∑ z ∈ Finset.Ioo x y, epochWidth n t L ξ cs z) + (Finset.Ioo x y).card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard_oo : (Finset.Ioo x y).card ≤ epochCount n t L ξ cs := by
    rw [Nat.card_Ioo]; omega
  have hcov' : epochStartStep n t L ξ cs y - epochEndStep n t L ξ cs x ≤
      whiteCount n t L ξ cs + ∑ z ∈ S_ep, (epochWidth n t L ξ cs z + 1) := hcov
  have hsum_le : ∑ z ∈ S_ep, (epochWidth n t L ξ cs z + 1) ≤
      (∑ z ∈ Finset.Ioo x y, epochWidth n t L ξ cs z) + epochCount n t L ξ cs :=
    le_trans hsum_sub (h1_rhs ▸ Nat.add_le_add_left hcard_oo _)
  change epochStartStep n t L ξ cs y - epochEndStep n t L ξ cs x ≤
    whiteCount n t L ξ cs + epochCount n t L ξ cs +
      ∑ z ∈ Finset.Ioo x y, epochWidth n t L ξ cs z
  omega

/-- **Same-Wall Height Clamp (`same_wall_height_clamp`):**
    Within any strip `ν` (`k_hi - k_lo ≤ D_y / 8`) where left wall entries stay within
    `w_x < L₁, L₂ ≤ w_x + M_L` (`M_L ≤ D_y / 16`) and `u_x < 3 ^ (k_lo - 12)`,
    all entries share the same `(w_ref, s_ref)` and obey `k_hi - k_lo ≤ M_L`. -/
theorem same_wall_height_clamp {n k_x L_x k_hi L₁ k_lo L₂ M_L D_y : ℕ}
    (hk15 : 15 ≤ k_lo) (hk_lh : k_lo ≤ k_hi) (hk_hx : k_hi ≤ k_x) (hkx_le : k_x ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (hblk_x : isBlack n k_x L_x ξ) (hblk₁ : isBlack n k_hi L₁ ξ) (hblk₂ : isBlack n k_lo L₂ ξ)
    (hLx_lt₁ : pointWall n k_x L_x ξ < L₁) (hLx_lt₂ : pointWall n k_x L_x ξ < L₂)
    (hL₁_near : L₁ ≤ pointWall n k_x L_x ξ + M_L)
    (hL₂_near : L₂ ≤ pointWall n k_x L_x ξ + M_L)
    (hd₁ : D_y ≤ pointVal2 n k_hi L₁ ξ) (hd₂ : D_y ≤ pointVal2 n k_lo L₂ ξ)
    (hML_le : M_L ≤ D_y / 16) (hDy16 : 16 ≤ D_y) (hk_diff : k_hi - k_lo ≤ D_y / 8)
    (hux_lt : oddPartAt n k_x L_x ξ < 3 ^ (k_lo - 12)) :
    k_hi - k_lo ≤ M_L := by
  set w_x := pointWall n k_x L_x ξ
  set w₁ := pointWall n k_hi L₁ ξ
  set w₂ := pointWall n k_lo L₂ ξ
  have hpow_3_4 : ∀ m : ℕ, (3 : ℤ) ^ m ≤ (4 : ℤ) ^ m := fun m =>
    pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hS_cond : (3 : ℤ) ^ (k_hi - 12) + (2 : ℤ) ^ M_L * (3 : ℤ) ^ (k_lo - 12) ≤
      (2 : ℤ) ^ D_y * (3 : ℤ) ^ k_lo := by
    have h4eq : ∀ m : ℕ, (4 : ℤ) ^ m = (2 : ℤ) ^ (2 * m) := fun m => by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hkh : (3 : ℤ) ^ (k_hi - 12) ≤ (2 : ℤ) ^ (D_y / 4) * (3 : ℤ) ^ (k_lo - 12) := by
      have hsplit : k_hi - 12 = (k_hi - k_lo) + (k_lo - 12) := by omega
      rw [hsplit, pow_add]
      have hp1 : (3 : ℤ) ^ (k_hi - k_lo) ≤ (2 : ℤ) ^ (D_y / 4) := by
        calc (3 : ℤ) ^ (k_hi - k_lo) ≤ (4 : ℤ) ^ (k_hi - k_lo) := hpow_3_4 _
          _ = (2 : ℤ) ^ (2 * (k_hi - k_lo)) := h4eq _
          _ ≤ (2 : ℤ) ^ (D_y / 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_right hp1 (by positivity)
    have h2M : (2 : ℤ) ^ M_L ≤ (2 : ℤ) ^ (D_y / 16) := pow_le_pow_right₀ (by norm_num) hML_le
    have hsum_2 : (2 : ℤ) ^ (D_y / 4) + (2 : ℤ) ^ (D_y / 16) ≤ (2 : ℤ) ^ D_y := by
      have h1 : (2 : ℤ) ^ (D_y / 4) ≤ (2 : ℤ) ^ (D_y - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℤ) ^ (D_y / 16) ≤ (2 : ℤ) ^ (D_y - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (2 : ℤ) ^ D_y = 2 * (2 : ℤ) ^ (D_y - 1) := by
        calc (2 : ℤ) ^ D_y = (2 : ℤ) ^ (1 + (D_y - 1)) := by congr 1; omega
          _ = 2 * (2 : ℤ) ^ (D_y - 1) := by rw [pow_add]; norm_num
      linarith
    have h3lo : (3 : ℤ) ^ (k_lo - 12) ≤ (3 : ℤ) ^ k_lo :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc (3 : ℤ) ^ (k_hi - 12) + (2 : ℤ) ^ M_L * (3 : ℤ) ^ (k_lo - 12)
        ≤ ((2 : ℤ) ^ (D_y / 4) + (2 : ℤ) ^ (D_y / 16)) * (3 : ℤ) ^ (k_lo - 12) := by
          nlinarith [show (0 : ℤ) ≤ (3 : ℤ) ^ (k_lo - 12) by positivity]
      _ ≤ (2 : ℤ) ^ D_y * (3 : ℤ) ^ k_lo :=
          mul_le_mul hsum_2 h3lo (by positivity) (by positivity)
  have hb₁ := (isBlack_iff_symRepAt.mp hblk₁).2.2
  have hb₂ := (isBlack_iff_symRepAt.mp hblk₂).2.2
  simp only [symRepAt, show k_hi ≤ n by omega, show k_lo ≤ n by omega, ↓reduceDIte] at hb₁ hb₂
  have hw_eq : w₁ = w₂ := by
    by_cases hL : L₁ ≤ L₂
    · exact long_triangle_cell_unique (k_base := k_lo) (by omega) hk_lh le_rfl
        (by omega) (by omega) hL (by omega)
        (by dsimp only [w₁, pointWall]; omega) (by dsimp only [w₂, pointWall]; omega)
        hξ hb₁ hb₂ (by simp [w₁, pointWall, pointVal2, symRepAt, show k_hi ≤ n by omega])
        (by simp [w₂, pointWall, pointVal2, symRepAt, show k_lo ≤ n by omega]) hS_cond
    · have hS2 : (3 : ℤ) ^ (k_lo - 12) + (2 : ℤ) ^ M_L * (3 : ℤ) ^ (k_hi - 12) ≤
          (2 : ℤ) ^ D_y * (3 : ℤ) ^ k_lo := by
        have hkh2 : (2 : ℤ) ^ M_L * (3 : ℤ) ^ (k_hi - 12) ≤
            (2 : ℤ) ^ (D_y / 16) * ((2 : ℤ) ^ (D_y / 4) * (3 : ℤ) ^ (k_lo - 12)) := by
          have hkh_sub : (3 : ℤ) ^ (k_hi - 12) ≤ (2 : ℤ) ^ (D_y / 4) * (3 : ℤ) ^ (k_lo - 12) := by
            rw [show k_hi - 12 = (k_hi - k_lo) + (k_lo - 12) by omega, pow_add]
            exact mul_le_mul_of_nonneg_right
              (le_trans (hpow_3_4 _) (by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)))
              (by positivity)
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hML_le) hkh_sub (by positivity) (by positivity)
        have hmul_pow : (2 : ℤ) ^ (D_y / 16) * (2 : ℤ) ^ (D_y / 4) = (2 : ℤ) ^ (D_y / 16 + D_y / 4) :=
          (pow_add 2 _ _).symm
        have hsum_2 : (1 : ℤ) + (2 : ℤ) ^ (D_y / 16 + D_y / 4) ≤ (2 : ℤ) ^ D_y := by
          have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ (D_y - 1) := one_le_pow₀ (by norm_num)
          have h2 : (2 : ℤ) ^ (D_y / 16 + D_y / 4) ≤ (2 : ℤ) ^ (D_y - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h3 : (2 : ℤ) ^ D_y = 2 * (2 : ℤ) ^ (D_y - 1) := by
            calc (2 : ℤ) ^ D_y = (2 : ℤ) ^ (1 + (D_y - 1)) := by congr 1; omega
              _ = 2 * (2 : ℤ) ^ (D_y - 1) := by rw [pow_add]; norm_num
          linarith
        have h3lo : (3 : ℤ) ^ (k_lo - 12) ≤ (3 : ℤ) ^ k_lo := pow_le_pow_right₀ (by norm_num) (by omega)
        calc (3 : ℤ) ^ (k_lo - 12) + (2 : ℤ) ^ M_L * (3 : ℤ) ^ (k_hi - 12)
            ≤ (1 + (2 : ℤ) ^ (D_y / 16 + D_y / 4)) * (3 : ℤ) ^ (k_lo - 12) := by
              rw [← hmul_pow]; nlinarith [show (0 : ℤ) ≤ (3 : ℤ) ^ (k_lo - 12) by positivity]
          _ ≤ (2 : ℤ) ^ D_y * (3 : ℤ) ^ k_lo := mul_le_mul hsum_2 h3lo (by positivity) (by positivity)
      exact (long_triangle_cell_unique (k_base := k_lo) (by omega) le_rfl hk_lh
        (by omega) (by omega) (by omega) (by omega)
        (by dsimp only [w₂, pointWall]; omega) (by dsimp only [w₁, pointWall]; omega)
        hξ hb₂ hb₁ (by simp [w₂, pointWall, pointVal2, symRepAt, show k_lo ≤ n by omega])
        (by simp [w₁, pointWall, pointVal2, symRepAt, show k_hi ≤ n by omega]) hS2).symm
  set w := w₁
  have hw_gt_wx : w_x < w := by
    have : L₁ ≤ w := by dsimp only [w, w₁, pointWall]; omega
    omega
  set sx := symRep (3 ^ k_x) (projMod3Pow n k_x hkx_le (ξ * (halfMod3Pow n) ^ w_x))
  set shi := symRep (3 ^ k_hi) (projMod3Pow n k_hi (by omega) (ξ * (halfMod3Pow n) ^ w))
  set slo := symRep (3 ^ k_lo) (projMod3Pow n k_lo (by omega) (ξ * (halfMod3Pow n) ^ w))
  have hcw_x := black_canonical_wall (n := n) (k := k_x) (l := L_x) (by omega) hkx_le hξ
    (lt_trans (by simpa [symRepAt, hkx_le] using (isBlack_iff_symRepAt.mp hblk_x).2.2)
      (pow_lt_pow_right₀ (by norm_num) (by omega)))
  have hwx_eq : L_x + val2 (symRep (3 ^ k_x) (projMod3Pow n k_x hkx_le (ξ * (halfMod3Pow n) ^ L_x))).natAbs = w_x := by
    simp only [w_x, pointWall, pointVal2, symRepAt, hkx_le, ↓reduceDIte]
  have hsx_odd : sx.natAbs % 2 = 1 := by
    dsimp [sx]; rw [← hwx_eq, hcw_x.2.2]
    split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> exact hcw_x.1
  have hsx_abs : |sx| = (oddPartAt n k_x L_x ξ : ℤ) := by
    dsimp [sx, oddPartAt]; rw [← hwx_eq, hcw_x.2.2]
    simp only [symRepAt, hkx_le, ↓reduceDIte]
    split_ifs <;> simp [abs_of_nonneg (Int.natCast_nonneg _)]
  have hcw_hi := black_canonical_wall (n := n) (k := k_hi) (l := L₁) (by omega) (by omega) hξ
    (lt_trans hb₁ (pow_lt_pow_right₀ (by norm_num) (by omega)))
  have hw_eq₁ : L₁ + val2 (symRep (3 ^ k_hi) (projMod3Pow n k_hi (by omega) (ξ * (halfMod3Pow n) ^ L₁))).natAbs = w := by
    simp only [w, w₁, pointWall, pointVal2, symRepAt, show k_hi ≤ n by omega, ↓reduceDIte]
  have hshi_odd : shi.natAbs % 2 = 1 := by
    dsimp [shi]; rw [← hw_eq₁, hcw_hi.2.2]
    split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> exact hcw_hi.1
  have hshi_mul : (2 : ℤ) ^ (w - L₁) * |shi| < (3 : ℤ) ^ (k_hi - 12) := by
    set r₁ := symRep (3 ^ k_hi) (projMod3Pow n k_hi (by omega) (ξ * (halfMod3Pow n) ^ L₁))
    have hr1_ne : r₁ ≠ 0 := symRep_unit_ne_zero (by omega) (by omega) hξ
    have hf1 := two_pow_val2_mul_oddPart r₁.natAbs (Int.natAbs_pos.mpr hr1_ne)
    have hshi_eq : |shi| = (oddPart r₁.natAbs : ℤ) := by
      dsimp [shi]; rw [← hw_eq₁, hcw_hi.2.2]
      split_ifs <;> simp [abs_of_nonneg (Int.natCast_nonneg _)]
    have hd_eq : w - L₁ = val2 r₁.natAbs := by
      simp only [w, w₁, pointWall, pointVal2, symRepAt, show k_hi ≤ n by omega, ↓reduceDIte, r₁]
      omega
    have hf1_z : (2 : ℤ) ^ val2 r₁.natAbs * (oddPart r₁.natAbs : ℤ) = |r₁| := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hf1
    rw [hd_eq, hshi_eq, hf1_z]
    exact hb₁
  have hcw_lo := black_canonical_wall (n := n) (k := k_lo) (l := L₂) (by omega) (by omega) hξ
    (lt_trans hb₂ (pow_lt_pow_right₀ (by norm_num) (by omega)))
  have hw_eq₂ : L₂ + val2 (symRep (3 ^ k_lo) (projMod3Pow n k_lo (by omega) (ξ * (halfMod3Pow n) ^ L₂))).natAbs = w := by
    rw [hw_eq]
    simp only [w₂, pointWall, pointVal2, symRepAt, show k_lo ≤ n by omega, ↓reduceDIte]
  have hslo_mul : (2 : ℤ) ^ (w - L₂) * |slo| < (3 : ℤ) ^ (k_lo - 12) := by
    set r₂ := symRep (3 ^ k_lo) (projMod3Pow n k_lo (by omega) (ξ * (halfMod3Pow n) ^ L₂))
    have hr2_ne : r₂ ≠ 0 := symRep_unit_ne_zero (by omega) (by omega) hξ
    have hf2 := two_pow_val2_mul_oddPart r₂.natAbs (Int.natAbs_pos.mpr hr2_ne)
    have hslo_eq : |slo| = (oddPart r₂.natAbs : ℤ) := by
      dsimp [slo]; rw [← hw_eq₂, hcw_lo.2.2]
      split_ifs <;> simp [abs_of_nonneg (Int.natCast_nonneg _)]
    have hd_eq : w - L₂ = val2 r₂.natAbs := by
      rw [hw_eq]
      simp only [w₂, pointWall, pointVal2, symRepAt, show k_lo ≤ n by omega, ↓reduceDIte, r₂]
      omega
    have hf2_z : (2 : ℤ) ^ val2 r₂.natAbs * (oddPart r₂.natAbs : ℤ) = |r₂| := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hf2
    rw [hd_eq, hslo_eq, hf2_z]
    exact hb₂
  have hshi_lt_lo : |shi| < (3 : ℤ) ^ (k_lo - 12) := by
    have h2Dy : (2 : ℤ) ^ D_y ≤ (2 : ℤ) ^ (w - L₁) :=
      pow_le_pow_right₀ (by norm_num) (by dsimp [w, w₁, pointWall]; omega)
    have h2m : (2 : ℤ) ^ D_y * |shi| < (3 : ℤ) ^ (k_hi - 12) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2Dy (abs_nonneg shi)) hshi_mul
    have hk_pow : (3 : ℤ) ^ (k_hi - 12) < (2 : ℤ) ^ D_y * (3 : ℤ) ^ (k_lo - 12) := by
      rw [show k_hi - 12 = (k_hi - k_lo) + (k_lo - 12) by omega, pow_add]
      have hlt2 : (3 : ℤ) ^ (k_hi - k_lo) < (2 : ℤ) ^ D_y := by
        calc (3 : ℤ) ^ (k_hi - k_lo) ≤ (2 : ℤ) ^ (2 * (k_hi - k_lo)) := by
              rw [pow_mul]; norm_num; exact hpow_3_4 _
          _ < (2 : ℤ) ^ D_y := pow_lt_pow_right₀ (by norm_num) (by omega)
      exact mul_lt_mul_of_pos_right hlt2 (by positivity)
    have hmul_lt := lt_trans h2m hk_pow
    exact lt_of_mul_lt_mul_of_nonneg_left hmul_lt (by positivity)
  have hslo_lt_lo : |slo| < (3 : ℤ) ^ (k_lo - 12) := by
    have h1 : 1 ≤ (2 : ℤ) ^ (w - L₂) := one_le_pow₀ (by norm_num)
    exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg slo) h1) hslo_mul
  have hshi_eq_slo : shi = slo := by
    have : NeZero (3 ^ k_lo) := ⟨pow_ne_zero k_lo (by norm_num)⟩
    have : NeZero (3 ^ k_hi) := ⟨pow_ne_zero k_hi (by norm_num)⟩
    let ψ : ZMod (3 ^ k_hi) →+* ZMod (3 ^ k_lo) :=
      ZMod.castHom (pow_dvd_pow 3 hk_lh) (ZMod (3 ^ k_lo))
    have hmod : (shi : ZMod (3 ^ k_lo)) = (slo : ZMod (3 ^ k_lo)) := by
      have h1 := congrArg ψ (symRep_zmod (3 ^ k_hi) (projMod3Pow n k_hi (by omega) (ξ * (halfMod3Pow n) ^ w)))
      rw [projMod3Pow_comp' hk_lh (by omega), map_intCast] at h1
      have h2 := symRep_zmod (3 ^ k_lo) (projMod3Pow n k_lo (by omega) (ξ * (halfMod3Pow n) ^ w))
      exact h1.trans h2.symm
    have hdvd : (3 : ℤ) ^ k_lo ∣ shi - slo := by
      have : ((3 ^ k_lo : ℕ) : ℤ) ∣ shi - slo := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hmod
      simpa [Nat.cast_pow] using this
    have hlt_3lo : |shi - slo| < (3 : ℤ) ^ k_lo := by
      have htri : |shi - slo| ≤ |shi| + |slo| := abs_sub shi slo
      have hsplit : (3 : ℤ) ^ k_lo = (3 : ℤ) ^ 12 * (3 : ℤ) ^ (k_lo - 12) := by
        rw [← pow_add, show 12 + (k_lo - 12) = k_lo by omega]
      have h3_pos : (0 : ℤ) < (3 : ℤ) ^ (k_lo - 12) := by positivity
      have hsum_lt : |shi| + |slo| < 2 * (3 : ℤ) ^ (k_lo - 12) := by linarith
      have h2_le_312 : 2 * (3 : ℤ) ^ (k_lo - 12) ≤ (3 : ℤ) ^ 12 * (3 : ℤ) ^ (k_lo - 12) :=
        mul_le_mul_of_nonneg_right (by norm_num) h3_pos.le
      rw [hsplit]
      exact lt_of_le_of_lt htri (lt_of_lt_of_le hsum_lt h2_le_312)
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q = 0 := by
      by_contra hqne
      have h1q : 1 ≤ |q| := Int.one_le_abs hqne
      have h3nn : (0 : ℤ) ≤ (3 : ℤ) ^ k_lo := by positivity
      have hge : (3 : ℤ) ^ k_lo ≤ |(3 : ℤ) ^ k_lo * q| := by
        rw [abs_mul, abs_of_nonneg h3nn]
        simpa using mul_le_mul_of_nonneg_left h1q h3nn
      rw [← hq] at hge; omega
    rw [hq0, mul_zero] at hq
    exact sub_eq_zero.mp hq
  have hcong := black_diff_wall_congruence (n := n) (k₁ := k_x) (k₂ := k_hi) (l₁ := w_x) (l₂ := w)
    (by omega) hkx_le (by omega) hk_hx hw_gt_wx ξ hsx_odd hshi_odd
  have hbd_cong : (3 : ℤ) ^ k_hi ≤ |sx| + (2 : ℤ) ^ (w - w_x) * |shi| := hcong.2
  have hw_sub : w - w_x = (L₂ - w_x) + (w - L₂) := by
    have : L₂ ≤ w := by rw [hw_eq]; dsimp only [w₂, pointWall]; omega
    omega
  have h2ML : (2 : ℤ) ^ (L₂ - w_x) ≤ (2 : ℤ) ^ M_L := pow_le_pow_right₀ (by norm_num) (by omega)
  have hrhs : |sx| + (2 : ℤ) ^ (w - w_x) * |shi| < (2 : ℤ) ^ (M_L + 1) * (3 : ℤ) ^ (k_lo - 12) := by
    have hsx_lt : |sx| < (3 : ℤ) ^ (k_lo - 12) := by rw [hsx_abs]; exact_mod_cast hux_lt
    have hterm2 : (2 : ℤ) ^ (w - w_x) * |shi| < (2 : ℤ) ^ M_L * (3 : ℤ) ^ (k_lo - 12) := by
      rw [hw_sub, pow_add, mul_assoc, hshi_eq_slo]
      have hlo_pos : (0 : ℤ) < (2 : ℤ) ^ (L₂ - w_x) := by positivity
      have hm1 : (2 : ℤ) ^ (L₂ - w_x) * ((2 : ℤ) ^ (w - L₂) * |slo|) <
          (2 : ℤ) ^ (L₂ - w_x) * (3 : ℤ) ^ (k_lo - 12) :=
        mul_lt_mul_of_pos_left hslo_mul hlo_pos
      have hm2 : (2 : ℤ) ^ (L₂ - w_x) * (3 : ℤ) ^ (k_lo - 12) ≤ (2 : ℤ) ^ M_L * (3 : ℤ) ^ (k_lo - 12) :=
        mul_le_mul_of_nonneg_right h2ML (by positivity)
      exact lt_of_lt_of_le hm1 hm2
    have hpow_1 : (1 : ℤ) + (2 : ℤ) ^ M_L ≤ (2 : ℤ) ^ (M_L + 1) := by
      have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ M_L := one_le_pow₀ (by norm_num)
      rw [pow_succ']; linarith
    calc |sx| + (2 : ℤ) ^ (w - w_x) * |shi|
        < (1 + (2 : ℤ) ^ M_L) * (3 : ℤ) ^ (k_lo - 12) := by linarith
      _ ≤ (2 : ℤ) ^ (M_L + 1) * (3 : ℤ) ^ (k_lo - 12) :=
          mul_le_mul_of_nonneg_right hpow_1 (by positivity)
  have hfinal := lt_of_le_of_lt hbd_cong hrhs
  have hsplit_hi : (3 : ℤ) ^ k_hi = (3 : ℤ) ^ (k_hi - k_lo + 12) * (3 : ℤ) ^ (k_lo - 12) := by
    rw [← pow_add, show k_hi - k_lo + 12 + (k_lo - 12) = k_hi by omega]
  rw [hsplit_hi] at hfinal
  have hdiff_pow : (3 : ℤ) ^ (k_hi - k_lo + 12) < (2 : ℤ) ^ (M_L + 1) :=
    lt_of_mul_lt_mul_of_nonneg_right hfinal (by positivity)
  have h2_lt_3 : (2 : ℤ) ^ (M_L + 1) < (3 : ℤ) ^ (M_L + 12) := by
    have h1 : (2 : ℤ) ^ (M_L + 1) < (3 : ℤ) ^ (M_L + 1) := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have h2 : (3 : ℤ) ^ (M_L + 1) ≤ (3 : ℤ) ^ (M_L + 12) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact lt_of_lt_of_le h1 h2
  have hpow_strict := lt_trans hdiff_pow h2_lt_3
  by_contra hnot
  have hge : (3 : ℤ) ^ (M_L + 12) ≤ (3 : ℤ) ^ (k_hi - k_lo + 12) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  omega

/-! ### Chunk 4.3b: Subinterval Concentration, Pigeonhole Extraction & Multi-Stage Cascade -/

section Chunk43b

open Classical

/-- Every jump in `cs` is bounded by `C_max`. -/
def HasSmallJumps (C_max : ℕ) (cs : List ℕ) : Prop :=
  ∀ c ∈ cs, c ≤ C_max

/-- All subintervals of length `t ≥ L₂ ^ 3` in `cs` satisfy the `Nat.sqrt t * L₂` Chernoff bound. -/
def SubintervalGood (L₂ m : ℕ) (cs : List ℕ) : Prop :=
  ∀ i t : ℕ, i + t ≤ m → L₂ ^ 3 ≤ t →
    |(((cs.drop i).take t).sum : ℝ) - 4 * (t : ℝ)| < (Nat.sqrt t : ℝ) * (L₂ : ℝ)

theorem subinterval_dev_all {C_max L₂ m : ℕ} {cs : List ℕ}
    (hlen : cs.length = m) (h2 : ∀ c ∈ cs, 2 ≤ c)
    (hsmall : HasSmallJumps C_max cs) (hsub : SubintervalGood L₂ m cs)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    |(((cs.drop i).take (j - i)).sum : ℝ) - 4 * ((j - i : ℕ) : ℝ)| ≤
      (Nat.sqrt (j - i) : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) := by
  by_cases hbig : L₂ ^ 3 ≤ j - i
  · have hlt := hsub i (j - i) (by omega) hbig
    have hnn : (0 : ℝ) ≤ ((C_max + 4) * L₂ ^ 3 : ℝ) := by positivity
    linarith
  · have hlt : j - i < L₂ ^ 3 := Nat.lt_of_not_ge hbig
    have hsum_le : ((cs.drop i).take (j - i)).sum ≤ (j - i) * C_max := by
      have hmem : ∀ c ∈ (cs.drop i).take (j - i), c ≤ C_max := fun c hc =>
        hsmall c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
      have hlen_sub : ((cs.drop i).take (j - i)).length ≤ j - i := by
        simp [List.length_take, List.length_drop]
      calc
        ((cs.drop i).take (j - i)).sum ≤ ((cs.drop i).take (j - i)).length * C_max :=
          List.sum_le_length_nsmul _ _ hmem
        _ ≤ (j - i) * C_max := Nat.mul_le_mul_right C_max hlen_sub
    have hsum_r : (((cs.drop i).take (j - i)).sum : ℝ) ≤ (L₂ : ℝ) ^ 3 * (C_max : ℝ) := by
      have h1 : (((cs.drop i).take (j - i)).sum : ℝ) ≤ ((j - i : ℕ) : ℝ) * (C_max : ℝ) := by
        exact_mod_cast hsum_le
      have h2r : ((j - i : ℕ) : ℝ) ≤ (L₂ : ℝ) ^ 3 := by exact_mod_cast hlt.le
      nlinarith [show (0 : ℝ) ≤ C_max by positivity]
    have h4_r : 4 * ((j - i : ℕ) : ℝ) ≤ 4 * (L₂ : ℝ) ^ 3 := by
      have h2r : ((j - i : ℕ) : ℝ) ≤ (L₂ : ℝ) ^ 3 := by exact_mod_cast hlt.le
      linarith
    have hsum_nn : (0 : ℝ) ≤ (((cs.drop i).take (j - i)).sum : ℝ) := by positivity
    have h4_nn : (0 : ℝ) ≤ 4 * ((j - i : ℕ) : ℝ) := by positivity
    have hsqrt_nn : (0 : ℝ) ≤ (Nat.sqrt (j - i) : ℝ) * (L₂ : ℝ) := by positivity
    have hmul_eq : ((C_max + 4) * L₂ ^ 3 : ℝ) = (L₂ : ℝ) ^ 3 * (C_max : ℝ) + 4 * (L₂ : ℝ) ^ 3 := by
      push_cast; ring
    have habs : |(((cs.drop i).take (j - i)).sum : ℝ) - 4 * ((j - i : ℕ) : ℝ)| ≤
        ((C_max + 4) * L₂ ^ 3 : ℝ) := by
      rw [abs_le, hmul_eq]
      constructor <;> linarith
    linarith

private theorem geomPairTupleExpect_subinterval_single_bad (i t m L₂ : ℕ)
    (hit : i + t ≤ m) (hL : 2 ≤ L₂) (htL : L₂ ^ 3 ≤ t) :
    geomPairTupleExpect m
        (fun cs => if (Nat.sqrt t : ℝ) * (L₂ : ℝ) ≤
            |(((cs.drop i).take t).sum : ℝ) - 4 * (t : ℝ)| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
  have ht4 : 4 ≤ t := by
    have h8 : 2 ^ 3 ≤ L₂ ^ 3 := Nat.pow_le_pow_left hL 3
    omega
  have ht1 : 1 ≤ t := by omega
  have hsub := geomPairTupleExpect_subslice i t m hit
    (fun ls => (Nat.sqrt t : ℝ) * (L₂ : ℝ) ≤ |(ls.sum : ℝ) - 4 * (t : ℝ)|)
  rw [hsub]
  set D : ℕ := Nat.sqrt t * L₂
  have hD_cast : (D : ℝ) = (Nat.sqrt t : ℝ) * (L₂ : ℝ) := by
    dsimp [D]; push_cast; rfl
  have hch := geomPairTupleExpect_chernoff_dev t D ht1
  dsimp only at hch
  rw [hD_cast] at hch
  have hle_exp : 2 * Real.exp (-(D : ℝ) * min (1 / 4 : ℝ) ((D : ℝ) / (20 * (t : ℝ))) / 10) ≤
      2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have hsq_ge : (t : ℝ) / 4 ≤ (Nat.sqrt t : ℝ) ^ 2 := by
      have hs1 : 1 ≤ Nat.sqrt t := Nat.sqrt_pos.mpr (by omega)
      have hlt_sq : t < (Nat.sqrt t + 1) ^ 2 := by
        have h := Nat.lt_succ_sqrt t
        nlinarith
      have h2s : Nat.sqrt t + 1 ≤ 2 * Nat.sqrt t := by omega
      have hlt4 : t < 4 * (Nat.sqrt t) ^ 2 := by
        calc
          t < (Nat.sqrt t + 1) ^ 2 := hlt_sq
          _ ≤ (2 * Nat.sqrt t) ^ 2 := Nat.pow_le_pow_left h2s 2
          _ = 4 * (Nat.sqrt t) ^ 2 := by ring
      have hlt4_r : (t : ℝ) < 4 * (Nat.sqrt t : ℝ) ^ 2 := by exact_mod_cast hlt4
      linarith
    by_cases hsmall : (D : ℝ) ≤ 5 * (t : ℝ)
    · have hmin : min (1 / 4 : ℝ) ((D : ℝ) / (20 * (t : ℝ))) = (D : ℝ) / (20 * (t : ℝ)) := by
        refine min_eq_right ?_
        rw [div_le_iff₀ (by positivity)]
        linarith
      rw [hmin]
      have hD2 : (t : ℝ) / 4 * (L₂ : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
        rw [hD_cast]
        calc
          (t : ℝ) / 4 * (L₂ : ℝ) ^ 2 ≤ (Nat.sqrt t : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq_ge (by positivity)
          _ = ((Nat.sqrt t : ℝ) * (L₂ : ℝ)) ^ 2 := by ring
      have hdiv : ((L₂ : ℝ) ^ 2) / 800 ≤ (D : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) / 10 := by
        have hEq : (D : ℝ) * ((D : ℝ) / (20 * (t : ℝ))) / 10 = (D : ℝ) ^ 2 / (200 * (t : ℝ)) := by
          ring
        rw [hEq, le_div_iff₀ (by positivity)]
        calc
          (L₂ : ℝ) ^ 2 / 800 * (200 * (t : ℝ)) = (t : ℝ) / 4 * (L₂ : ℝ) ^ 2 := by ring
          _ ≤ (D : ℝ) ^ 2 := hD2
      linarith
    · have hbig : 5 * (t : ℝ) < (D : ℝ) := lt_of_not_ge hsmall
      have hmin : min (1 / 4 : ℝ) ((D : ℝ) / (20 * (t : ℝ))) = 1 / 4 := by
        refine min_eq_left ?_
        rw [le_div_iff₀ (by positivity)]
        linarith
      rw [hmin]
      have hL2_le_t : (L₂ : ℝ) ^ 2 ≤ (t : ℝ) := by
        have h1 : L₂ ^ 2 ≤ L₂ ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast le_trans h1 htL
      have hdiv : ((L₂ : ℝ) ^ 2) / 800 ≤ (D : ℝ) * (1 / 4 : ℝ) / 10 := by linarith
      linarith
  rw [hD_cast] at hle_exp
  refine le_trans (le_trans (le_of_eq ?_) hch) hle_exp
  rfl

theorem geomPairTupleExpect_subinterval_bad_le (m L₂ : ℕ) (hL : 2 ≤ L₂) :
    geomPairTupleExpect m (fun cs => if SubintervalGood L₂ m cs then (0 : ℝ) else 1) ≤
      2 * ((m : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
  set S : Finset (ℕ × ℕ) :=
    (Finset.range m ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m ∧ L₂ ^ 3 ≤ p.2)
  let Q : (ℕ × ℕ) → List ℕ → Prop := fun p cs =>
    (Nat.sqrt p.2 : ℝ) * (L₂ : ℝ) ≤ |(((cs.drop p.1).take p.2).sum : ℝ) - 4 * (p.2 : ℝ)|
  have himp : ∀ cs : List ℕ, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
      ¬ SubintervalGood L₂ m cs → ∃ p ∈ S, Q p cs := by
    intro cs _ _ hnot
    simp only [SubintervalGood, not_forall, not_lt] at hnot
    rcases hnot with ⟨i, t, hit, htL, hbad⟩
    have ht1 : 1 ≤ t := by
      have h1 : 1 ≤ L₂ ^ 3 := Nat.one_le_pow 3 L₂ (by omega)
      omega
    refine ⟨(i, t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ⟨hit, htL⟩⟩, hbad⟩
  have hmono_u :
      geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m (fun cs => if ∃ p ∈ S, Q p cs then (1 : ℝ) else 0) :=
    geomPairTupleExpect_mono_of_bounded m 1 _ _
      (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
      (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
      (fun cs hlen h2 => by
        by_cases hbad : ¬ SubintervalGood L₂ m cs
        · have hex := himp cs hlen h2 hbad
          simp [hbad, hex]
        · simp only [hbad, ↓reduceIte]
          split_ifs <;> norm_num)
  have hunion :
      geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0) ≤
        ∑ p ∈ S, geomPairTupleExpect m (fun cs => if Q p cs then (1 : ℝ) else 0) :=
    le_trans hmono_u (geomPairTupleExpect_union_finset m S Q)
  have hcongr : geomPairTupleExpect m (fun cs => if SubintervalGood L₂ m cs then (0 : ℝ) else 1) =
      geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0) := by
    refine geomPairTupleExpect_congr_len_real m _ _ fun cs _ _ => ?_
    split_ifs <;> simp_all
  rw [hcongr]
  have hterm : ∀ p ∈ S,
      geomPairTupleExpect m (fun cs => if Q p cs then (1 : ℝ) else 0) ≤
        2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hit, htL⟩
    exact geomPairTupleExpect_subinterval_single_bad p.1 p.2 m L₂ hit hL htL
  have hsum_bd : ∑ p ∈ S, geomPairTupleExpect m (fun cs => if Q p cs then (1 : ℝ) else 0) ≤
      (S.card : ℝ) * (2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800)) := by
    calc
      ∑ p ∈ S, geomPairTupleExpect m (fun cs => if Q p cs then (1 : ℝ) else 0)
          ≤ ∑ _p ∈ S, 2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : S.card ≤ m ^ 2 := by
    by_cases hm0 : m = 0
    · subst hm0
      have hemp : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have := (Finset.mem_filter.mp hp).1
        simp at this
      rw [hemp]; simp
    · have hS_sub : S ⊆ Finset.range m ×ˢ (Finset.Icc 1 m) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_mem, hit, htL⟩
        rcases Finset.mem_product.mp hp_mem with ⟨hp1, _⟩
        have h1 : 1 ≤ L₂ ^ 3 := Nat.one_le_pow 3 L₂ (by omega)
        exact Finset.mem_product.mpr ⟨hp1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hcard_icc : (Finset.Icc 1 m).card = m := by rw [Nat.card_Icc]; omega
      calc
        S.card ≤ (Finset.range m ×ˢ Finset.Icc 1 m).card := Finset.card_le_card hS_sub
        _ = m * m := by rw [Finset.card_product, Finset.card_range, hcard_icc]
        _ = m ^ 2 := by ring
  have hcard_r : (S.card : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hcard_le
  have hexp_nn : 0 ≤ 2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by positivity
  calc
    geomPairTupleExpect m (fun cs => if ¬ SubintervalGood L₂ m cs then (1 : ℝ) else 0)
        ≤ ∑ p ∈ S, geomPairTupleExpect m (fun cs => if Q p cs then (1 : ℝ) else 0) := hunion
    _ ≤ (S.card : ℝ) * (2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800)) := hsum_bd
    _ ≤ (m : ℝ) ^ 2 * (2 * Real.exp (-((L₂ : ℝ) ^ 2) / 800)) := mul_le_mul_of_nonneg_right hcard_r hexp_nn
    _ = 2 * ((m : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by ring

theorem three_pow_le_two_pow_of_eight_le {a b : ℕ} (hab : 8 * a ≤ 5 * b) :
    (3 : ℤ) ^ a ≤ (2 : ℤ) ^ b := by
  have h5_32 : (3 : ℤ) ^ 5 ≤ (2 : ℤ) ^ 8 := by norm_num
  have hp5 : ((3 : ℤ) ^ a) ^ 5 ≤ ((2 : ℤ) ^ b) ^ 5 := by
    calc
      ((3 : ℤ) ^ a) ^ 5 = ((3 : ℤ) ^ 5) ^ a := by rw [← pow_mul, mul_comm a 5, pow_mul]
      _ ≤ ((2 : ℤ) ^ 8) ^ a := pow_le_pow_left₀ (by positivity) h5_32 a
      _ = (2 : ℤ) ^ (8 * a) := by rw [← pow_mul]
      _ ≤ (2 : ℤ) ^ (5 * b) := pow_le_pow_right₀ (by norm_num) hab
      _ = ((2 : ℤ) ^ b) ^ 5 := by rw [← pow_mul, mul_comm b 5]
  by_contra hlt
  have hgt : (2 : ℤ) ^ b < (3 : ℤ) ^ a := lt_of_not_ge hlt
  have hlt5 : ((2 : ℤ) ^ b) ^ 5 < ((3 : ℤ) ^ a) ^ 5 :=
    pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
  omega

theorem two_pow_lt_three_pow_imp {a b : ℕ} (h : (2 : ℤ) ^ a < (3 : ℤ) ^ b) :
    5 * a < 8 * b := by
  by_contra hnot
  have hle := three_pow_le_two_pow_of_eight_le (by omega : 8 * b ≤ 5 * a)
  omega

theorem black_pointVal2_five_lt_eight_k {n k l : ℕ} (hk13 : 13 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k l ξ) :
    5 * pointVal2 n k l ξ < 8 * k := by
  have hb_sym := (isBlack_iff_symRepAt.mp hb).2.2
  set r := symRepAt n k l ξ
  have hr_ne : r ≠ 0 := by
    dsimp [r, symRepAt]
    rw [dif_pos hk]
    exact symRep_unit_ne_zero (by omega) hk hξ
  have h2d_le : (2 : ℤ) ^ pointVal2 n k l ξ ≤ |r| := by
    have hf := two_pow_val2_mul_oddPart r.natAbs (Int.natAbs_pos.mpr hr_ne)
    have hu_pos : 1 ≤ oddPart r.natAbs := Nat.pos_of_ne_zero fun h0 => by
      have : oddPart r.natAbs % 2 = 1 := oddPart_odd r.natAbs (Int.natAbs_pos.mpr hr_ne)
      omega
    have hnat : 2 ^ pointVal2 n k l ξ ≤ r.natAbs := by
      have : pointVal2 n k l ξ = val2 r.natAbs := rfl
      rw [this]
      calc
        2 ^ val2 r.natAbs = 2 ^ val2 r.natAbs * 1 := (mul_one _).symm
        _ ≤ 2 ^ val2 r.natAbs * oddPart r.natAbs := Nat.mul_le_mul_left _ hu_pos
        _ = r.natAbs := hf
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hnat
  have hlt3 : (2 : ℤ) ^ pointVal2 n k l ξ < (3 : ℤ) ^ k :=
    lt_of_lt_of_le (lt_of_le_of_lt h2d_le hb_sym) (pow_le_pow_right₀ (by norm_num) (by omega))
  exact two_pow_lt_three_pow_imp hlt3

private theorem curStart_eq_epochStartStep {n t L : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    {cs : List ℕ} (h2 : ∀ c ∈ cs, 2 ≤ c) (htm : t + 2 * cs.length + 15 ≤ n)
    {j z : ℕ} (hj : j ≤ cs.length)
    (hin : (runEpochState n t L ξ (cs.take j)).inEpoch = true)
    (hz_eq : (runEpochState n t L ξ (cs.take j)).curEp = z) :
    z < epochCount n t L ξ cs ∧
      (runEpochState n t L ξ (cs.take j)).curStart = epochStartStep n t L ξ cs z := by
  have hinv := runEpochState_prefix_invariants n t L hξ cs h2 htm j hj
  rcases hinv.2.2.2.1 hin with ⟨hcs, _, _, hst_ep, _⟩
  have hz_lt_j : z < (runEpochState n t L ξ (cs.take j)).nextIdx := by
    rw [← hz_eq]
    exact (hinv.2.2.2.2 _ _ hcs hst_ep).1
  have hmono := runEpochState_nextIdx_mono n t L ξ (cs.take j) (cs.drop j)
  rw [List.take_append_drop] at hmono
  have hz_lt : z < epochCount n t L ξ cs := lt_of_lt_of_le hz_lt_j hmono
  refine ⟨hz_lt, ?_⟩
  rcases epochStartStep_spec n t L ξ cs hz_lt with ⟨hsz_le, hstz⟩
  set sz := epochStartStep n t L ξ cs z
  set cs_st := (runEpochState n t L ξ (cs.take j)).curStart
  rcases lt_trichotomy sz cs_st with hlt | heq | hgt
  · have htake : cs.take cs_st = cs.take sz ++ ((cs.take cs_st).drop sz) := by
      have h := (List.take_append_drop sz (cs.take cs_st)).symm
      rwa [List.take_take, Nat.min_eq_left hlt.le] at h
    have hne : (cs.take cs_st).drop sz ≠ [] := by
      intro hemp; have hl := congrArg List.length hemp
      simp [List.length_drop, List.length_take] at hl; omega
    have hf := isEpochStartAt_unique n t L ξ z (cs.take sz) _ hstz hne
    rw [hz_eq] at hst_ep
    rw [← htake, hst_ep] at hf; cases hf
  · exact heq.symm
  · have htake : cs.take sz = cs.take cs_st ++ ((cs.take sz).drop cs_st) := by
      have h := (List.take_append_drop cs_st (cs.take sz)).symm
      rwa [List.take_take, Nat.min_eq_left hgt.le] at h
    have hne : (cs.take sz).drop cs_st ≠ [] := by
      intro hemp; have hl := congrArg List.length hemp
      simp [List.length_drop, List.length_take] at hl; omega
    have hst_ep' : isEpochStartAt n t L ξ z (cs.take cs_st) = true := by
      rw [← hz_eq]; exact hst_ep
    have hf := isEpochStartAt_unique n t L ξ z (cs.take cs_st) _ hst_ep' hne
    rw [← htake, hstz] at hf; cases hf

theorem stage_pigeonhole_good_pair {N t_s L₀ m_s k_s R_stage B_skip C_max S_log L₂ u_star : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    {cs : List ℕ} (hlen : cs.length = m_s) (h2 : ∀ c ∈ cs, 2 ≤ c)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200)
    (hk_big : 20000 ≤ k_s)
    (hL2 : 2 ≤ L₂) (hC1 : 1 ≤ C_max) (hS1 : 1 ≤ S_log)
    (h_white : whiteCount N t_s L₀ ξ cs < R_stage)
    (h_moat : moatSkipCount N t_s L₀ ξ cs < R_stage + B_skip)
    (h_small : HasSmallJumps C_max cs)
    (h_sub : SubintervalGood L₂ m_s cs)
    (K_ep B : ℕ)
    (hKep_eq : K_ep = 2 + 3 * R_stage + B_skip)
    (hB_eq : B = 8 * K_ep * C_max * S_log)
    (hu_gt : 16 * K_ep < u_star ^ 2)
    (hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200)
    (hdev_thresh : (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100) :
    ∃ x y, x < y ∧ y < epochCount N t_s L₀ ξ cs ∧ epochCount N t_s L₀ ξ cs ≤ K_ep ∧
      AbstractLogGoodPair B C_max S_log (epochWidth N t_s L₀ ξ cs)
        (fun a b => max 1 (epochGap N t_s L₀ ξ cs a b)) x y := by
  have htm : t_s + 2 * cs.length + 15 ≤ N := by omega
  have hKep_ge : 2 ≤ K_ep := by omega
  have hec_le : epochCount N t_s L₀ ξ cs ≤ 2 + whiteCount N t_s L₀ ξ cs + moatSkipCount N t_s L₀ ξ cs :=
    epochCount_le_two_add_white_add_moat N t_s L₀ hξ cs h2 htm
  have hec_le_K : epochCount N t_s L₀ ξ cs ≤ K_ep := by omega
  let W₀ : ℕ := treeThresh B u_star
  have hB_pos : 0 < B := by rw [hB_eq]; positivity
  have hKm : K_ep * W₀ ^ 2 + K_ep ≤ m_s / 200 := by
    dsimp [W₀]
    linarith [hm_thresh]
  let A_l : ℕ := m_s / 100
  have hAl_le : A_l ≤ cs.length := by omega
  have hcov_l := epoch_interval_covering N t_s L₀ hξ cs h2 htm (Nat.zero_le A_l) hAl_le
  let S_l := (Finset.range (epochCount N t_s L₀ ξ cs)).filter
    (fun z => 0 < epochEndStep N t_s L₀ ξ cs z ∧ epochStartStep N t_s L₀ ξ cs z < A_l)
  have hex_l : ∃ l ∈ S_l, W₀ ^ 2 ≤ epochWidth N t_s L₀ ξ cs l := by
    by_contra hnot
    push_neg at hnot
    have hsum_le : ∑ z ∈ S_l, (epochWidth N t_s L₀ ξ cs z + 1) ≤ S_l.card * W₀ ^ 2 := by
      calc
        ∑ z ∈ S_l, (epochWidth N t_s L₀ ξ cs z + 1) ≤ ∑ _z ∈ S_l, W₀ ^ 2 :=
          Finset.sum_le_sum fun z hz => by have := hnot z hz; omega
        _ = S_l.card * W₀ ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    have hSl_card : S_l.card ≤ K_ep := le_trans (Finset.card_le_card (Finset.filter_subset _ _))
      (by simpa using hec_le_K)
    have htot : A_l - 0 ≤ R_stage + K_ep * W₀ ^ 2 := by
      have h1 : A_l - 0 ≤ whiteCount N t_s L₀ ξ cs + ∑ z ∈ S_l, (epochWidth N t_s L₀ ξ cs z + 1) := hcov_l
      have h2m : S_l.card * W₀ ^ 2 ≤ K_ep * W₀ ^ 2 := Nat.mul_le_mul_right _ hSl_card
      omega
    have hR_le : R_stage ≤ K_ep := by omega
    dsimp only [A_l] at htot
    omega
  rcases hex_l with ⟨l, hl_mem, hdl⟩
  have hl_ec : l < epochCount N t_s L₀ ξ cs := Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1
  have hl_s_lt : epochStartStep N t_s L₀ ξ cs l < A_l := (Finset.mem_filter.mp hl_mem).2.2
  have hdev_r : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m_s),
      |(((cs.drop i).take (j - i)).sum : ℝ) - 4 * ((j - i : ℕ) : ℝ)| ≤ (k_s : ℝ) / 100 := by
    intro i j hij hj
    have hda := subinterval_dev_all hlen h2 h_small h_sub hij hj
    have hsq_le : (Nat.sqrt (j - i) : ℝ) ≤ (Nat.sqrt m_s : ℝ) := by
      exact_mod_cast Nat.sqrt_le_sqrt (by omega : j - i ≤ m_s)
    have hL2_nn : (0 : ℝ) ≤ (L₂ : ℝ) := by positivity
    nlinarith
  have hls_pref := runEpochState_prefix_invariants N t_s L₀ hξ cs h2 htm
    (epochStartStep N t_s L₀ ξ cs l) (epochStartStep_spec N t_s L₀ ξ cs hl_ec).1
  have hls_st := (epochStartStep_spec N t_s L₀ ξ cs hl_ec).2
  have hls_just : (runEpochState N t_s L₀ ξ (cs.take (epochStartStep N t_s L₀ ξ cs l))).justEntered = true ∧
      (runEpochState N t_s L₀ ξ (cs.take (epochStartStep N t_s L₀ ξ cs l))).curEp = l := by
    unfold isEpochStartAt at hls_st
    simp only [Bool.and_eq_true] at hls_st
    exact ⟨hls_st.1, by simpa using hls_st.2⟩
  have hls_in : (runEpochState N t_s L₀ ξ (cs.take (epochStartStep N t_s L₀ ξ cs l))).inEpoch = true :=
    runEpochState_justEntered_imp_inEpoch N t_s L₀ ξ _ hls_just.1
  rcases hls_pref.2.2.2.1 hls_in with ⟨hcs_l, _, _, hst_l, hblk_l, hwall_l, _⟩
  set sl := epochStartStep N t_s L₀ ξ cs l
  have hcur_eq_sl : (runEpochState N t_s L₀ ξ (cs.take sl)).curStart = sl := by
    rcases lt_or_eq_of_le hcs_l with hlt | heq
    · have htake : cs.take sl =
          cs.take (runEpochState N t_s L₀ ξ (cs.take sl)).curStart ++
            ((cs.take sl).drop (runEpochState N t_s L₀ ξ (cs.take sl)).curStart) := by
        have h := (List.take_append_drop (runEpochState N t_s L₀ ξ (cs.take sl)).curStart (cs.take sl)).symm
        rwa [List.take_take, Nat.min_eq_left hlt.le] at h
      have hne : (cs.take sl).drop (runEpochState N t_s L₀ ξ (cs.take sl)).curStart ≠ [] := by
        intro hemp; have hl := congrArg List.length hemp
        have hsl_le := (epochStartStep_spec N t_s L₀ ξ cs hl_ec).1
        simp [List.length_drop, List.length_take] at hl; omega
      have hst_l' : isEpochStartAt N t_s L₀ ξ l (cs.take (runEpochState N t_s L₀ ξ (cs.take sl)).curStart) = true := by
        rw [← hls_just.2]; exact hst_l
      have hf := isEpochStartAt_unique N t_s L₀ ξ l
        (cs.take (runEpochState N t_s L₀ ξ (cs.take sl)).curStart) _ hst_l' hne
      rw [← htake] at hf
      exact absurd hls_st (by simp [hf])
    · exact heq
  rw [hcur_eq_sl] at hblk_l hwall_l
  set kl := N - (t_s + 2 * sl)
  set Ll := L₀ + 2 + (cs.take sl).sum
  have hkl_13 : 13 ≤ kl := by omega
  have hkl_le : kl ≤ N := by omega
  have h5dl := black_pointVal2_five_lt_eight_k hkl_13 hkl_le hξ hblk_l
  have hdl_eq : epochWidth N t_s L₀ ξ cs l = pointVal2 N kl Ll ξ := rfl
  have hwl_eq : epochWall N t_s L₀ ξ cs l = Ll + pointVal2 N kl Ll ξ := rfl
  set j_r : ℕ := (99 * m_s) / 100
  have hjr_le : j_r ≤ cs.length := by omega
  have hwl_lt_jr : epochWall N t_s L₀ ξ cs l < L₀ + 2 + (cs.take j_r).sum := by
    have hdev_sl := hdev_r (Nat.zero_le sl) (by omega)
    have hdev_jr := hdev_r (Nat.zero_le j_r) (by omega)
    simp only [List.drop_zero, Nat.sub_zero] at hdev_sl hdev_jr
    have hsl_sum_r : ((cs.take sl).sum : ℝ) ≤ 4 * (sl : ℝ) + (k_s : ℝ) / 100 := by
      linarith [(abs_le.mp hdev_sl).2]
    have hjr_sum_r : 4 * (j_r : ℝ) - (k_s : ℝ) / 100 ≤ ((cs.take j_r).sum : ℝ) := by
      linarith [(abs_le.mp hdev_jr).1]
    have hsl_r : (sl : ℝ) ≤ (k_s : ℝ) / 200 := by
      have h1 : 200 * sl ≤ k_s := by omega
      have h1r : (200 : ℝ) * (sl : ℝ) ≤ (k_s : ℝ) := by exact_mod_cast h1
      linarith
    have hdl_r : (pointVal2 N kl Ll ξ : ℝ) ≤ (8 * (k_s : ℝ)) / 5 := by
      have h1 : 5 * pointVal2 N kl Ll ξ ≤ 8 * k_s := by omega
      have h1r : 5 * (pointVal2 N kl Ll ξ : ℝ) ≤ 8 * (k_s : ℝ) := by exact_mod_cast h1
      linarith
    have hjr_r : 4 * (j_r : ℝ) ≥ 1.94 * (k_s : ℝ) := by
      have h1 : 194 * k_s ≤ 400 * j_r := by omega
      have h1r : 194 * (k_s : ℝ) ≤ 400 * (j_r : ℝ) := by exact_mod_cast h1
      linarith
    have hlt_r : ((cs.take sl).sum : ℝ) + (pointVal2 N kl Ll ξ : ℝ) < ((cs.take j_r).sum : ℝ) := by
      have hk_pos : (0 : ℝ) < k_s := by exact_mod_cast (by omega : 0 < k_s)
      linarith
    have hlt_nat : (cs.take sl).sum + pointVal2 N kl Ll ξ < (cs.take j_r).sum := by
      exact_mod_cast hlt_r
    rw [hwl_eq]; omega
  have hel_le_jr : epochEndStep N t_s L₀ ξ cs l ≤ j_r := by
    by_contra hnot
    have hjr_lt_el : j_r < epochEndStep N t_s L₀ ξ cs l := Nat.lt_of_not_ge hnot
    have hact := epoch_active_during_interval N t_s L₀ hξ cs h2 htm hl_ec (by
      have hse := epochStartStep_le_epochEndStep N t_s L₀ ξ cs hl_ec
      by_cases hsl_jr : sl ≤ j_r
      · exact hsl_jr
      · have h1 := epochStartStep_spec N t_s L₀ ξ cs hl_ec; omega) hjr_lt_el
    have hjr_pref := runEpochState_prefix_invariants N t_s L₀ hξ cs h2 htm j_r hjr_le
    rcases hjr_pref.2.2.2.1 hact.1 with ⟨_, _, hjr_le_w, _, _, hcurW, _⟩
    have hcur_jr := (curStart_eq_epochStartStep hξ h2 htm hjr_le hact.1 hact.2).2
    have hw_eq_cur : (runEpochState N t_s L₀ ξ (cs.take j_r)).curWall = epochWall N t_s L₀ ξ cs l := by
      rw [hcurW, hcur_jr]; rfl
    rw [hjr_pref.2.1, hw_eq_cur] at hjr_le_w
    omega
  have hcov_r := epoch_interval_covering N t_s L₀ hξ cs h2 htm hjr_le le_rfl
  let S_r := (Finset.range (epochCount N t_s L₀ ξ cs)).filter
    (fun z => j_r < epochEndStep N t_s L₀ ξ cs z ∧ epochStartStep N t_s L₀ ξ cs z < cs.length)
  have hex_r : ∃ r ∈ S_r, W₀ ≤ epochWidth N t_s L₀ ξ cs r := by
    by_contra hnot
    push Not at hnot
    have hsum_le : ∑ z ∈ S_r, (epochWidth N t_s L₀ ξ cs z + 1) ≤ S_r.card * W₀ := by
      calc
        ∑ z ∈ S_r, (epochWidth N t_s L₀ ξ cs z + 1) ≤ ∑ _z ∈ S_r, W₀ :=
          Finset.sum_le_sum fun z hz => by have := hnot z hz; omega
        _ = S_r.card * W₀ := by rw [Finset.sum_const, smul_eq_mul]
    have hSr_card : S_r.card ≤ K_ep := le_trans (Finset.card_le_card (Finset.filter_subset _ _))
      (by simpa using hec_le_K)
    have hW0_le_sq : W₀ ≤ W₀ ^ 2 := by
      calc W₀ = W₀ * 1 := (mul_one _).symm
        _ ≤ W₀ * W₀ := Nat.mul_le_mul_left W₀ (by dsimp [W₀, treeThresh]; exact Nat.one_le_pow _ _ hB_pos)
        _ = W₀ ^ 2 := by ring
    have htot : cs.length - j_r ≤ R_stage + K_ep * W₀ ^ 2 := by
      have h1 : cs.length - j_r ≤ whiteCount N t_s L₀ ξ cs + ∑ z ∈ S_r, (epochWidth N t_s L₀ ξ cs z + 1) := hcov_r
      have h2m : S_r.card * W₀ ≤ K_ep * W₀ ^ 2 := Nat.mul_le_mul hSr_card hW0_le_sq
      omega
    have hR_le : R_stage ≤ K_ep := by omega
    dsimp [j_r] at htot
    omega
  rcases hex_r with ⟨r, hr_mem, hdr⟩
  have hr_ec : r < epochCount N t_s L₀ ξ cs := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
  have hrl_end : epochEndStep N t_s L₀ ξ cs l < epochEndStep N t_s L₀ ξ cs r := by
    have := (Finset.mem_filter.mp hr_mem).2.1
    omega
  have hl_lt_r : l < r := by
    by_contra hnot
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with rfl | hrl
    · omega
    · have hord := epoch_order_and_wall_mono N t_s L₀ hξ cs h2 htm hrl hl_ec
      have hel_lt_r : epochEndStep N t_s L₀ ξ cs r ≤ epochStartStep N t_s L₀ ξ cs l := hord.1
      have hse_l := epochStartStep_le_epochEndStep N t_s L₀ ξ cs hl_ec
      omega
  set q_ep := epochCount N t_s L₀ ξ cs - 1
  have hrq : r ≤ q_ep := by omega
  have hqK : q_ep ≤ K_ep := by omega
  have hG_bd : ∀ a b, a < b → b ≤ q_ep →
      max 1 (epochGap N t_s L₀ ξ cs a b) ≤ K_ep + ∑ j ∈ Finset.Ioo a b, epochWidth N t_s L₀ ξ cs j := by
    intro a b hab hbq
    have hb_ec : b < epochCount N t_s L₀ ξ cs := by omega
    have hgb := epoch_gap_bound N t_s L₀ hξ cs h2 htm hab hb_ec
    have h1_le_K : 1 ≤ K_ep := by omega
    omega
  have hpair := abstract_good_pair_exists K_ep C_max S_log u_star
    (by omega) hC1 hS1 hu_gt (epochWidth N t_s L₀ ξ cs)
    (fun a b => max 1 (epochGap N t_s L₀ ξ cs a b)) q_ep l r hl_lt_r hrq hqK hG_bd
    (by rw [← hB_eq]; exact hdl) (by rw [← hB_eq]; exact hdr)
  rcases hpair with ⟨x, y, _, hxy, hyr, hgood⟩
  rw [← hB_eq] at hgood
  exact ⟨x, y, hxy, lt_of_le_of_lt hyr hr_ec, hec_le_K, hgood⟩

/-- Dyadic good-pair bad event on a stage block `cs`. -/
def PairBadCond (N t_s L₀ m_s C_max S_log L₂ K_ep B : ℕ) (ξ : ZMod (3 ^ N))
    (x y M_gap D_y : ℕ) (cs : List ℕ) : Prop :=
  x < y ∧ y < epochCount N t_s L₀ ξ cs ∧ epochCount N t_s L₀ ξ cs ≤ K_ep ∧
    HasSmallJumps C_max cs ∧ SubintervalGood L₂ m_s cs ∧
    AbstractLogGoodPair B C_max S_log (epochWidth N t_s L₀ ξ cs)
      (fun a b => max 1 (epochGap N t_s L₀ ξ cs a b)) x y ∧
    1 ≤ M_gap ∧ max 1 (epochGap N t_s L₀ ξ cs x y) ≤ M_gap ∧
    (M_gap = 1 ∨ M_gap < 2 * max 1 (epochGap N t_s L₀ ξ cs x y)) ∧
    D_y ≤ epochWidth N t_s L₀ ξ cs y ∧ epochWidth N t_s L₀ ξ cs y < 2 * D_y

private theorem epochStartStep_inEpoch_black_and_wall {n t L : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    {cs : List ℕ} (h2 : ∀ c ∈ cs, 2 ≤ c) (htm : t + 2 * cs.length + 15 ≤ n)
    {z : ℕ} (hz : z < epochCount n t L ξ cs) :
    let s := epochStartStep n t L ξ cs z
    s ≤ cs.length ∧
      (runEpochState n t L ξ (cs.take s)).inEpoch = true ∧
      (runEpochState n t L ξ (cs.take s)).curEp = z ∧
      (runEpochState n t L ξ (cs.take s)).curStart = s ∧
      isBlack n (n - (t + 2 * s)) (L + 2 + (cs.take s).sum) ξ ∧
      epochWidth n t L ξ cs z = pointVal2 n (n - (t + 2 * s)) (L + 2 + (cs.take s).sum) ξ ∧
      epochWall n t L ξ cs z = (L + 2 + (cs.take s).sum) +
        pointVal2 n (n - (t + 2 * s)) (L + 2 + (cs.take s).sum) ξ := by
  have hsp := epochStartStep_spec n t L ξ cs hz
  have hpref := runEpochState_prefix_invariants n t L hξ cs h2 htm _ hsp.1
  have hst := hsp.2
  have hjust : (runEpochState n t L ξ (cs.take (epochStartStep n t L ξ cs z))).justEntered = true ∧
      (runEpochState n t L ξ (cs.take (epochStartStep n t L ξ cs z))).curEp = z := by
    unfold isEpochStartAt at hst
    simp only [Bool.and_eq_true] at hst
    exact ⟨hst.1, by simpa using hst.2⟩
  have hin : (runEpochState n t L ξ (cs.take (epochStartStep n t L ξ cs z))).inEpoch = true :=
    runEpochState_justEntered_imp_inEpoch n t L ξ _ hjust.1
  rcases hpref.2.2.2.1 hin with ⟨_, _, _, _, hblk, _, _⟩
  have hcur := (curStart_eq_epochStartStep hξ h2 htm hsp.1 hin hjust.2).2
  rw [hcur] at hblk
  exact ⟨hsp.1, hin, hjust.2, hcur, hblk, rfl, rfl⟩

private theorem epoch_wall_sandwich_at_next {n t L C_max : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    {cs : List ℕ} (h2 : ∀ c ∈ cs, 2 ≤ c) (htm : t + 2 * cs.length + 15 ≤ n)
    (hsmall : HasSmallJumps C_max cs) {x y M_gap : ℕ}
    (hxy : x < y) (hy : y < epochCount n t L ξ cs)
    (hd_pos : 1 ≤ epochWidth n t L ξ cs x)
    (hgap : epochGap n t L ξ cs x y ≤ M_gap) :
    epochWall n t L ξ cs x < L + 2 + (cs.take (epochStartStep n t L ξ cs y)).sum ∧
      L + 2 + (cs.take (epochStartStep n t L ξ cs y)).sum ≤
        epochWall n t L ξ cs x + (M_gap + 1) * C_max := by
  set sx := epochStartStep n t L ξ cs x
  set ex := epochEndStep n t L ξ cs x
  set sy := epochStartStep n t L ξ cs y
  have hord := epoch_order_and_wall_mono n t L hξ cs h2 htm hxy hy
  refine ⟨hord.2.1, ?_⟩
  have hex_le_sy : ex ≤ sy := hord.1
  have hsy_le : sy ≤ cs.length := (epochStartStep_spec n t L ξ cs hy).1
  have hsx_lt_sy : sx < sy := epochStartStep_strictMono n t L hξ cs h2 htm hxy hy
  have hsx_lt_ex : sx < ex := by
    by_contra hnot
    have hse := epochStartStep_le_epochEndStep n t L ξ cs (lt_trans hxy hy)
    have heq : ex = sx := by omega
    unfold ex epochEndStep at heq
    dsimp only at heq
    set s := epochStartStep n t L ξ cs x
    set w := pointWall n (n - (t + 2 * s)) (L + 2 + (cs.take s).sum) ξ
    set E := (Finset.range (cs.length + 1)).filter
      (fun j => s < j ∧ (w < L + 2 + (cs.take j).sum ∨ j = cs.length))
    have hsy_mem : sy ∈ E := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hsx_lt_sy, Or.inl hord.2.1⟩
    have hne : E.Nonempty := ⟨sy, hsy_mem⟩
    simp only [hne, ↓reduceDIte] at heq
    have hmin_mem := (Finset.mem_filter.mp (Finset.min'_mem E hne)).2.1
    have hlt_sx : sx < E.min' hne := hmin_mem
    rw [← heq] at hlt_sx
    omega
  have hex1_le_w : L + 2 + (cs.take (ex - 1)).sum ≤ epochWall n t L ξ cs x := by
    by_cases hcase : ex - 1 = sx
    · rw [hcase]
      change L + 2 + (cs.take sx).sum ≤ (L + 2 + (cs.take sx).sum) + epochWidth n t L ξ cs x
      omega
    · have hgt : sx < ex - 1 := by omega
      have hex_le_len : ex ≤ cs.length := epochEndStep_le_len n t L ξ cs x
      by_contra hnot
      have hw_lt : epochWall n t L ξ cs x < L + 2 + (cs.take (ex - 1)).sum := by omega
      have h_ex_def : ex = if hE :
          ((Finset.range (cs.length + 1)).filter
            (fun j => sx < j ∧ (epochWall n t L ξ cs x < L + 2 + (cs.take j).sum ∨ j = cs.length))).Nonempty
          then _ else cs.length := rfl
      set E := (Finset.range (cs.length + 1)).filter
        (fun j => sx < j ∧ (epochWall n t L ξ cs x < L + 2 + (cs.take j).sum ∨ j = cs.length))
      have hmem1 : ex - 1 ∈ E := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hgt, Or.inl hw_lt⟩
      have hne : E.Nonempty := ⟨ex - 1, hmem1⟩
      have hmin_le : ex ≤ ex - 1 := by
        have hmin := Finset.min'_le E (ex - 1) hmem1
        have heq : ex = E.min' hne := by
          unfold ex epochEndStep; dsimp only; split_ifs with hne' <;> [rfl; exact absurd hne hne']
        omega
      omega
  have hsum_diff : (cs.take sy).sum - (cs.take (ex - 1)).sum ≤ (M_gap + 1) * C_max := by
    have he1_le_sy : ex - 1 ≤ sy := by omega
    have htake : cs.take sy = cs.take (ex - 1) ++ ((cs.take sy).drop (ex - 1)) := by
      have h := (List.take_append_drop (ex - 1) (cs.take sy)).symm
      rwa [List.take_take, Nat.min_eq_left he1_le_sy] at h
    have hs := congrArg List.sum htake
    rw [List.sum_append] at hs
    have hmem : ∀ c ∈ (cs.take sy).drop (ex - 1), c ≤ C_max := fun c hc =>
      hsmall c (List.mem_of_mem_take (List.mem_of_mem_drop hc))
    have hlen_sub : ((cs.take sy).drop (ex - 1)).length ≤ M_gap + 1 := by
      simp only [List.length_drop, List.length_take, Nat.min_eq_left hsy_le]
      have hgap' : sy - ex ≤ M_gap := hgap
      omega
    have hle_len := List.sum_le_length_nsmul _ C_max hmem
    rw [smul_eq_mul] at hle_len
    have hle_m : ((cs.take sy).drop (ex - 1)).length * C_max ≤ (M_gap + 1) * C_max :=
      Nat.mul_le_mul_right C_max hlen_sub
    omega
  have hsum_le_sy : (cs.take (ex - 1)).sum ≤ (cs.take sy).sum := by
    have he1_le_sy : ex - 1 ≤ sy := by omega
    have htake : cs.take sy = cs.take (ex - 1) ++ ((cs.take sy).drop (ex - 1)) := by
      have h := (List.take_append_drop (ex - 1) (cs.take sy)).symm
      rwa [List.take_take, Nat.min_eq_left he1_le_sy] at h
    have hs := congrArg List.sum htake
    rw [List.sum_append] at hs
    omega
  omega

private theorem geomPairTupleExpect_sum_range (m k : ℕ) (B : ℝ) (f : ℕ → List ℕ → ℝ)
    (hf : ∀ i < k, ∀ l, l.length = m → (∀ c ∈ l, 2 ≤ c) → 0 ≤ f i l ∧ f i l ≤ B) :
    geomPairTupleExpect m (fun l => ∑ i ∈ Finset.range k, f i l) ≤
      ∑ i ∈ Finset.range k, geomPairTupleExpect m (f i) := by
  induction k with
  | zero =>
    have hz : geomPairTupleExpect m (fun l => ∑ i ∈ Finset.range 0, f i l) =
        geomPairTupleExpect m (fun l => (0 : ℝ) * (1 : ℝ)) := by
      refine geomPairTupleExpect_congr_len_real m _ _ fun _ _ _ => ?_
      simp
    rw [hz, geomPairTupleExpect_mul_const, zero_mul]
    simp
  | succ k ih =>
    have hf_k : ∀ i < k, ∀ l, l.length = m → (∀ c ∈ l, 2 ≤ c) → 0 ≤ f i l ∧ f i l ≤ B :=
      fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have ihk := ih hf_k
    have hB_nn : 0 ≤ B := by
      let l0 : List ℕ := List.replicate m 2
      have hl0 : l0.length = m := List.length_replicate ..
      have h20 : ∀ c ∈ l0, 2 ≤ c := fun c hc => by
        rcases List.mem_replicate.mp hc with ⟨_, rfl⟩; omega
      have h0 := hf k (Nat.lt_succ_self k) l0 hl0 h20
      linarith
    have hkB : 0 ≤ max ((k : ℝ) * B) B := le_max_of_le_right hB_nn
    have hadd := geomPairTupleExpect_add_of_bounded m (max ((k : ℝ) * B) B)
      (fun l => ∑ i ∈ Finset.range k, f i l) (f k)
      (fun l hl h2 => ⟨Finset.sum_nonneg fun i hi => (hf_k i (Finset.mem_range.mp hi) l hl h2).1, by
        calc ∑ i ∈ Finset.range k, f i l ≤ ∑ _i ∈ Finset.range k, B :=
              Finset.sum_le_sum fun i hi => (hf_k i (Finset.mem_range.mp hi) l hl h2).2
          _ = (k : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ max ((k : ℝ) * B) B := le_max_left _ _⟩)
      (fun l hl h2 => ⟨(hf k (Nat.lt_succ_self k) l hl h2).1,
        le_trans (hf k (Nat.lt_succ_self k) l hl h2).2 (le_max_right _ _)⟩)
    have hcongr : geomPairTupleExpect m (fun l => ∑ i ∈ Finset.range (k + 1), f i l) =
        geomPairTupleExpect m (fun l => (∑ i ∈ Finset.range k, f i l) + f k l) := by
      refine geomPairTupleExpect_congr_len_real m _ _ fun l _ _ => ?_
      rw [Finset.sum_range_succ]
    rw [hcongr, hadd, Finset.sum_range_succ]
    linarith

private theorem epochStartStep_append_eq_length (N t_s L₀ : ℕ) (ξ : ZMod (3 ^ N)) (x : ℕ)
    (pref rem : List ℕ) (hx_ec : x < epochCount N t_s L₀ ξ (pref ++ rem))
    (hstop : isEpochStartAt N t_s L₀ ξ x pref = true) :
    epochStartStep N t_s L₀ ξ (pref ++ rem) x = pref.length := by
  set cs := pref ++ rem
  set s_x := pref.length
  have htake_pref : cs.take s_x = pref := by simp [cs, s_x]
  rcases epochStartStep_spec N t_s L₀ ξ cs hx_ec with ⟨hsx_le, hst_x⟩
  set sx := epochStartStep N t_s L₀ ξ cs x
  rcases lt_trichotomy sx s_x with hlt | heq | hgt
  · have htk : pref = cs.take sx ++ (pref.drop sx) := by
      rw [← htake_pref]
      have h := (List.take_append_drop sx (cs.take s_x)).symm
      rwa [List.take_take, Nat.min_eq_left hlt.le] at h
    have hne : pref.drop sx ≠ [] := by
      intro hemp; have hl := congrArg List.length hemp
      simp [List.length_drop] at hl; omega
    have hf := isEpochStartAt_unique N t_s L₀ ξ x (cs.take sx) _ hst_x hne
    rw [← htk, hstop] at hf; cases hf
  · exact heq
  · have htk : cs.take sx = pref ++ ((cs.take sx).drop s_x) := by
      have h := (List.take_append_drop s_x (cs.take sx)).symm
      rw [List.take_take, Nat.min_eq_left hgt.le, htake_pref] at h
      exact h
    have hne : (cs.take sx).drop s_x ≠ [] := by
      intro hemp; have hl := congrArg List.length hemp
      simp [List.length_drop, List.length_take, Nat.min_eq_left hsx_le, s_x] at hl; omega
    have hf := isEpochStartAt_unique N t_s L₀ ξ x pref _ hstop hne
    rw [← htk, hst_x] at hf; cases hf

private theorem nat_sqrt_two_mul_le (n : ℕ) : Nat.sqrt (2 * n) ≤ 2 * Nat.sqrt n := by
  by_contra hnot
  have hge : 2 * Nat.sqrt n + 1 ≤ Nat.sqrt (2 * n) := by omega
  have h1 : (2 * Nat.sqrt n + 1) * (2 * Nat.sqrt n + 1) ≤ 2 * n :=
    le_trans (Nat.mul_le_mul hge hge) (Nat.sqrt_le (2 * n))
  have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
    simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n
  nlinarith

private theorem black_oddPart_lt_shifted_three_pow {N k_x k_lo L_x : ℕ}
    (hk15 : 15 ≤ k_lo) (hklh : k_lo ≤ k_x) (hkxN : k_x ≤ N)
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val) (hblk_x : isBlack N k_x L_x ξ)
    (hk_sub : 8 * (k_x - k_lo) ≤ 5 * pointVal2 N k_x L_x ξ) :
    oddPartAt N k_x L_x ξ < 3 ^ (k_lo - 12) := by
  have hb_sym := (isBlack_iff_symRepAt.mp hblk_x).2.2
  set rx := symRepAt N k_x L_x ξ
  set d_x := pointVal2 N k_x L_x ξ
  have hrx_ne : rx ≠ 0 := by
    dsimp [rx, symRepAt]
    simp only [hkxN, ↓reduceDIte]
    exact symRep_unit_ne_zero (by omega) hkxN hξ
  have hf := two_pow_val2_mul_oddPart rx.natAbs (Int.natAbs_pos.mpr hrx_ne)
  have hprod_z : (2 : ℤ) ^ d_x * (oddPartAt N k_x L_x ξ : ℤ) < (3 : ℤ) ^ (k_x - 12) := by
    have h1 : (2 : ℤ) ^ d_x * (oddPartAt N k_x L_x ξ : ℤ) = |rx| := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hf
    rw [h1]; exact hb_sym
  have h3_split : (3 : ℤ) ^ (k_x - 12) = (3 : ℤ) ^ (k_x - k_lo) * (3 : ℤ) ^ (k_lo - 12) := by
    rw [← pow_add, show (k_x - k_lo) + (k_lo - 12) = k_x - 12 by omega]
  have h3_2 := three_pow_le_two_pow_of_eight_le hk_sub
  have hmul_32 : (3 : ℤ) ^ (k_x - 12) ≤ (2 : ℤ) ^ d_x * (3 : ℤ) ^ (k_lo - 12) := by
    rw [h3_split]
    exact mul_le_mul_of_nonneg_right h3_2 (by positivity)
  have hlt_z : (2 : ℤ) ^ d_x * (oddPartAt N k_x L_x ξ : ℤ) <
      (2 : ℤ) ^ d_x * (3 : ℤ) ^ (k_lo - 12) := lt_of_lt_of_le hprod_z hmul_32
  have hux_z := lt_of_mul_lt_mul_of_nonneg_left hlt_z (by positivity)
  exact_mod_cast hux_z

private theorem stage_strip_sum_algebra
    {L₂ C_max S_log M_gap D_y M_L d_x H_span h_t N_strips : ℕ}
    (hL2 : 2 ≤ L₂) (hC1 : 1 ≤ C_max) (hS64 : 64 ≤ S_log)
    (hDy16 : 16 ≤ D_y) (h_t_pos : 1 ≤ h_t) (hht_def : D_y ≤ 16 * h_t + 15)
    (hdx100 : 100 ≤ d_x) (hM1 : 1 ≤ M_gap)
    (hML_le : M_L ≤ 2 * M_gap * C_max)
    (hMgap_dx : 2 * C_max * S_log * M_gap ≤ Nat.sqrt d_x)
    (hMgap_Dy : C_max * S_log * M_gap ≤ D_y)
    (hL3_dx : (C_max + 4) * L₂ ^ 3 ≤ Nat.sqrt d_x)
    (hH_le : H_span ≤ Nat.sqrt d_x + 2 * Nat.sqrt (2 * d_x) * L₂ + 2 * ((C_max + 4) * L₂ ^ 3) + 4)
    (hN_def : N_strips = H_span / h_t + 1) :
    (N_strips : ℝ) * (((M_L * (C_max + 1) + 1 : ℕ) : ℝ) / Real.sqrt (4 * ((d_x / 7 : ℕ) : ℝ) + 1)) ≤
      (6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by
  have hden_ge : Real.sqrt (d_x : ℝ) / 2 ≤ Real.sqrt (4 * ((d_x / 7 : ℕ) : ℝ) + 1) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_div (by positivity : (0 : ℝ) ≤ d_x) _]
    refine Real.sqrt_le_sqrt ?_
    have hdiv7 : (d_x : ℝ) ≤ 7 * ((d_x / 7 : ℕ) : ℝ) + 6 := by
      exact_mod_cast (by omega : d_x ≤ 7 * (d_x / 7) + 6)
    have hdx_r : (100 : ℝ) ≤ (d_x : ℝ) := by exact_mod_cast hdx100
    linarith
  have hwidth_nat : M_L * (C_max + 1) + 1 ≤ 5 * M_gap * C_max ^ 2 := by
    have h1 : M_L * (C_max + 1) ≤ (2 * M_gap * C_max) * (2 * C_max) :=
      Nat.mul_le_mul hML_le (by omega)
    have h2 : 1 ≤ M_gap * C_max ^ 2 := by
      have : 1 ≤ C_max ^ 2 := Nat.one_le_pow 2 C_max hC1
      exact Nat.mul_pos hM1 this
    calc
      M_L * (C_max + 1) + 1 ≤ 4 * (M_gap * C_max ^ 2) + 1 := by linarith [show (2 * M_gap * C_max) * (2 * C_max) = 4 * (M_gap * C_max ^ 2) by ring]
      _ ≤ 5 * (M_gap * C_max ^ 2) := by omega
      _ = 5 * M_gap * C_max ^ 2 := by ring
  have hwidth_r : ((M_L * (C_max + 1) + 1 : ℕ) : ℝ) ≤ 5 * (M_gap : ℝ) * (C_max : ℝ) ^ 2 := by
    exact_mod_cast hwidth_nat
  have hden_pos1 : 0 < Real.sqrt (d_x : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d_x : ℝ) := by exact_mod_cast (by omega : 1 ≤ d_x)
    positivity
  have hprob_each :
      ((M_L * (C_max + 1) + 1 : ℕ) : ℝ) / Real.sqrt (4 * ((d_x / 7 : ℕ) : ℝ) + 1) ≤
        10 * (M_gap : ℝ) * (C_max : ℝ) ^ 2 / Real.sqrt (d_x : ℝ) := by
    calc
      ((M_L * (C_max + 1) + 1 : ℕ) : ℝ) / Real.sqrt (4 * ((d_x / 7 : ℕ) : ℝ) + 1)
          ≤ (5 * (M_gap : ℝ) * (C_max : ℝ) ^ 2) / (Real.sqrt (d_x : ℝ) / 2) :=
            div_le_div₀ (by positivity) hwidth_r hden_pos1 hden_ge
      _ = 10 * (M_gap : ℝ) * (C_max : ℝ) ^ 2 / Real.sqrt (d_x : ℝ) := by ring
  have hnat_sq : (Nat.sqrt d_x : ℝ) ≤ Real.sqrt (d_x : ℝ) := by
    have h1 : (Nat.sqrt d_x : ℝ) ^ 2 ≤ (d_x : ℝ) := by exact_mod_cast Nat.sqrt_le' d_x
    calc
      (Nat.sqrt d_x : ℝ) = Real.sqrt ((Nat.sqrt d_x : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (d_x : ℝ) := Real.sqrt_le_sqrt h1
  have h1_term : 10 * (M_gap : ℝ) * (C_max : ℝ) ^ 2 / Real.sqrt (d_x : ℝ) ≤
      5 * (C_max : ℝ) / (S_log : ℝ) := by
    have hM_r : 2 * (C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ) ≤ Real.sqrt (d_x : ℝ) := by
      have h1 : (2 * C_max * S_log * M_gap : ℝ) ≤ (Nat.sqrt d_x : ℝ) := by exact_mod_cast hMgap_dx
      linarith
    have hmul_le : 10 * (M_gap : ℝ) * (C_max : ℝ) ^ 2 * (S_log : ℝ) ≤ 5 * (C_max : ℝ) * Real.sqrt (d_x : ℝ) := by
      calc
        10 * (M_gap : ℝ) * (C_max : ℝ) ^ 2 * (S_log : ℝ)
            = 5 * (C_max : ℝ) * (2 * (C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ)) := by ring
        _ ≤ 5 * (C_max : ℝ) * Real.sqrt (d_x : ℝ) :=
            mul_le_mul_of_nonneg_left hM_r (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact hmul_le
  have hht_ge : (D_y : ℝ) / 32 ≤ (h_t : ℝ) := by
    have h1 : (1 : ℝ) ≤ (h_t : ℝ) := by exact_mod_cast h_t_pos
    have h2 : (D_y : ℝ) ≤ 16 * (h_t : ℝ) + 15 := by exact_mod_cast hht_def
    have h3 : (16 : ℝ) ≤ D_y := by exact_mod_cast hDy16
    linarith
  have hH_r : (H_span : ℝ) ≤ 10 * Real.sqrt (d_x : ℝ) * (L₂ : ℝ) := by
    have hs2 : (Nat.sqrt (2 * d_x) : ℝ) ≤ 2 * Real.sqrt (d_x : ℝ) := by
      have hnat := nat_sqrt_two_mul_le d_x
      have hr : (Nat.sqrt (2 * d_x) : ℝ) ≤ 2 * (Nat.sqrt d_x : ℝ) := by exact_mod_cast hnat
      linarith
    have hL3_dx_r : ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ Real.sqrt (d_x : ℝ) := by
      have h1 : ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (Nat.sqrt d_x : ℝ) := by exact_mod_cast hL3_dx
      linarith
    have hHr : (H_span : ℝ) ≤ (Nat.sqrt d_x : ℝ) + 2 * (Nat.sqrt (2 * d_x) : ℝ) * L₂ +
        2 * ((C_max + 4) * L₂ ^ 3 : ℝ) + 4 := by exact_mod_cast hH_le
    have h1_le_sdx : (1 : ℝ) ≤ Real.sqrt (d_x : ℝ) := by
      have : (1 : ℝ) ≤ d_x := by exact_mod_cast (by omega : 1 ≤ d_x)
      simpa using Real.sqrt_le_sqrt this
    have hL2_ge : (2 : ℝ) ≤ L₂ := by exact_mod_cast hL2
    have hterm_b : 2 * (Nat.sqrt (2 * d_x) : ℝ) * L₂ ≤ 4 * Real.sqrt (d_x : ℝ) * (L₂ : ℝ) := by
      calc 2 * (Nat.sqrt (2 * d_x) : ℝ) * (L₂ : ℝ)
          ≤ 2 * (2 * Real.sqrt (d_x : ℝ)) * (L₂ : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 (by positivity)) (by positivity)
        _ = 4 * Real.sqrt (d_x : ℝ) * (L₂ : ℝ) := by ring
    have hsd_L2 : Real.sqrt (d_x : ℝ) ≤ Real.sqrt (d_x : ℝ) * (L₂ : ℝ) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have hL3_L2 : 2 * ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ 2 * Real.sqrt (d_x : ℝ) * (L₂ : ℝ) := by
      have h1 : 2 * ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ 2 * Real.sqrt (d_x : ℝ) := by linarith
      have h2 : 2 * Real.sqrt (d_x : ℝ) ≤ 2 * Real.sqrt (d_x : ℝ) * (L₂ : ℝ) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    have h4_L2 : (4 : ℝ) ≤ 2 * Real.sqrt (d_x : ℝ) * (L₂ : ℝ) := by nlinarith
    linarith
  have hMD : (C_max : ℝ) * (S_log : ℝ) * (M_gap : ℝ) ≤ (D_y : ℝ) := by exact_mod_cast hMgap_Dy
  have hDy_term : ((H_span : ℝ) / (h_t : ℝ)) * (10 * (M_gap : ℝ) * (C_max : ℝ) ^ 2 / Real.sqrt (d_x : ℝ)) ≤
      5995 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by
    have hcomb : ((H_span : ℝ) / (h_t : ℝ)) * (10 * (M_gap : ℝ) * (C_max : ℝ) ^ 2 / Real.sqrt (d_x : ℝ)) ≤
        ((10 * Real.sqrt (d_x : ℝ) * (L₂ : ℝ)) / ((D_y : ℝ) / 32)) *
          (10 * (M_gap : ℝ) * (C_max : ℝ) ^ 2 / Real.sqrt (d_x : ℝ)) :=
      mul_le_mul (div_le_div₀ (by positivity) hH_r (by positivity) hht_ge) le_rfl (by positivity) (by positivity)
    have hsd_ne : Real.sqrt (d_x : ℝ) ≠ 0 := by positivity
    have hDy_ne : (D_y : ℝ) ≠ 0 := by positivity
    have halg : ((10 * Real.sqrt (d_x : ℝ) * (L₂ : ℝ)) / ((D_y : ℝ) / 32)) *
          (10 * (M_gap : ℝ) * (C_max : ℝ) ^ 2 / Real.sqrt (d_x : ℝ)) =
        3200 * (L₂ : ℝ) * (C_max : ℝ) * ((M_gap : ℝ) * (C_max : ℝ) / (D_y : ℝ)) := by
      field_simp [hsd_ne, hDy_ne]
      ring
    have hfrac : (M_gap : ℝ) * (C_max : ℝ) / (D_y : ℝ) ≤ 1 / (S_log : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hlast : 3200 * (L₂ : ℝ) * (C_max : ℝ) * ((M_gap : ℝ) * (C_max : ℝ) / (D_y : ℝ)) ≤
        5995 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by
      calc
        3200 * (L₂ : ℝ) * (C_max : ℝ) * ((M_gap : ℝ) * (C_max : ℝ) / (D_y : ℝ))
            ≤ 3200 * (L₂ : ℝ) * (C_max : ℝ) * (1 / (S_log : ℝ)) :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = 3200 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by ring
        _ ≤ 5995 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
    exact le_trans hcomb (le_trans (le_of_eq halg) hlast)
  have hN_le : (N_strips : ℝ) ≤ (H_span : ℝ) / (h_t : ℝ) + 1 := by
    have hdiv : ((H_span / h_t : ℕ) : ℝ) ≤ (H_span : ℝ) / (h_t : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast h_t_pos)]
      exact_mod_cast Nat.div_mul_le_self H_span h_t
    rw [hN_def]; push_cast; linarith
  have hL2_ge : (2 : ℝ) ≤ L₂ := by exact_mod_cast hL2
  have h1_le_L2 : 5 * (C_max : ℝ) / (S_log : ℝ) ≤ 5 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (C_max : ℝ) ≤ (L₂ : ℝ) * (C_max : ℝ) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  calc
    (N_strips : ℝ) * (((M_L * (C_max + 1) + 1 : ℕ) : ℝ) / Real.sqrt (4 * ((d_x / 7 : ℕ) : ℝ) + 1))
        ≤ ((H_span : ℝ) / (h_t : ℝ) + 1) * (10 * (M_gap : ℝ) * (C_max : ℝ) ^ 2 / Real.sqrt (d_x : ℝ)) :=
          mul_le_mul hN_le hprob_each (by positivity) (by positivity)
    _ = ((H_span : ℝ) / (h_t : ℝ)) * (10 * (M_gap : ℝ) * (C_max : ℝ) ^ 2 / Real.sqrt (d_x : ℝ)) +
          10 * (M_gap : ℝ) * (C_max : ℝ) ^ 2 / Real.sqrt (d_x : ℝ) := by ring
    _ ≤ 5995 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) + 5 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) :=
          add_le_add hDy_term (le_trans h1_term h1_le_L2)
    _ = (6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by ring

private theorem stage_pair_strips_total_algebra
    {L₂ C_max S_log M_gap D_y M_L d_x d_x_div7 D_dx H_span h_t N_strips : ℕ}
    (hL2 : 2 ≤ L₂) (hC1 : 1 ≤ C_max) (hS64 : 64 ≤ S_log)
    (hDy16 : 16 ≤ D_y) (h_t_pos : 1 ≤ h_t) (hht_def : D_y ≤ 16 * h_t + 15)
    (hdx100 : 100 ≤ d_x) (hM1 : 1 ≤ M_gap)
    (hML_le : M_L ≤ 2 * M_gap * C_max)
    (hMgap_dx : 2 * C_max * S_log * M_gap ≤ Nat.sqrt d_x)
    (hMgap_Dy : C_max * S_log * M_gap ≤ D_y)
    (hL3_dx : (C_max + 4) * L₂ ^ 3 ≤ Nat.sqrt d_x)
    (h16_ML_sq_dx : 16 * M_L ≤ Nat.sqrt d_x)
    (hDdx_def : D_dx = Nat.sqrt (2 * d_x) * L₂ + (C_max + 4) * L₂ ^ 3)
    (h4_H_hi : 4 * H_span ≤ M_L + 2 * D_dx + 16)
    (hd7 : d_x_div7 = d_x / 7)
    (hN_def : N_strips = H_span / h_t + 1) :
    (N_strips : ℝ) * (((M_L * (C_max + 1) + 1 : ℕ) : ℝ) / Real.sqrt (4 * (d_x_div7 : ℝ) + 1)) ≤
      (6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by
  have hH_nat : H_span ≤ Nat.sqrt d_x + 2 * Nat.sqrt (2 * d_x) * L₂ + 2 * ((C_max + 4) * L₂ ^ 3) + 4 := by
    have hML_sq : M_L ≤ Nat.sqrt d_x := by omega
    have h2_eq : 2 * (Nat.sqrt (2 * d_x) * L₂) = 2 * Nat.sqrt (2 * d_x) * L₂ := by ring
    omega
  rw [hd7]
  exact stage_strip_sum_algebra hL2 hC1 hS64 hDy16 h_t_pos hht_def hdx100 hM1 hML_le
    hMgap_dx hMgap_Dy hL3_dx hH_nat hN_def

private theorem mStage_two_mul_add_fifteen_le {k_s m_s : ℕ}
    (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s) :
    2 * m_s + 15 ≤ k_s ∧ 200 ≤ k_s - 2 * m_s := by omega

private theorem stage_pref_rem_props
    {N t_s L₀ m_s C_max S_log L₂ K_ep B : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (ht_s_N : t_s + 2 * m_s + 15 ≤ N)
    {x y M_gap D_y : ℕ} (hxy : x < y)
    {pref : List ℕ} (hpref_len : pref.length ≤ m_s)
    (hstop : isEpochStartAt N t_s L₀ ξ x pref = true)
    (hdx_pos : 1 ≤ pointVal2 N (N - (t_s + 2 * pref.length)) (L₀ + 2 + pref.sum) ξ)
    (hML_dx : (M_gap + 1) * C_max ≤ pointVal2 N (N - (t_s + 2 * pref.length)) (L₀ + 2 + pref.sum) ξ)
    {D_dx t_min H_span : ℕ}
    (hD_dx_def : D_dx = Nat.sqrt (2 * pointVal2 N (N - (t_s + 2 * pref.length)) (L₀ + 2 + pref.sum) ξ) * L₂ +
        (C_max + 4) * L₂ ^ 3)
    (h4_tmin_hi : 4 * t_min + D_dx ≤ pointVal2 N (N - (t_s + 2 * pref.length)) (L₀ + 2 + pref.sum) ξ)
    (h4_tmin_lo : pointVal2 N (N - (t_s + 2 * pref.length)) (L₀ + 2 + pref.sum) ξ ≤ 4 * t_min + D_dx + 3)
    (h4_H_lo : (M_gap + 1) * C_max + 2 * D_dx + 3 ≤ 4 * H_span)
    (rem : List ℕ) (hrl : rem.length = m_s - pref.length) (hr2 : ∀ c ∈ rem, 2 ≤ c)
    (h2_cs : ∀ c ∈ pref ++ rem, 2 ≤ c)
    (hy_bad : PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y (pref ++ rem)) :
    pref.length ≤ epochStartStep N t_s L₀ ξ (pref ++ rem) y ∧
      epochStartStep N t_s L₀ ξ (pref ++ rem) y ≤ m_s ∧
      t_min ≤ epochStartStep N t_s L₀ ξ (pref ++ rem) y - pref.length ∧
      epochStartStep N t_s L₀ ξ (pref ++ rem) y - pref.length ≤ t_min + H_span ∧
      isBlack N (N - (t_s + 2 * epochStartStep N t_s L₀ ξ (pref ++ rem) y))
        (L₀ + 2 + pref.sum + (rem.take (epochStartStep N t_s L₀ ξ (pref ++ rem) y - pref.length)).sum) ξ ∧
      pointWall N (N - (t_s + 2 * pref.length)) (L₀ + 2 + pref.sum) ξ <
        L₀ + 2 + pref.sum + (rem.take (epochStartStep N t_s L₀ ξ (pref ++ rem) y - pref.length)).sum ∧
      L₀ + 2 + pref.sum + (rem.take (epochStartStep N t_s L₀ ξ (pref ++ rem) y - pref.length)).sum ≤
        pointWall N (N - (t_s + 2 * pref.length)) (L₀ + 2 + pref.sum) ξ + (M_gap + 1) * C_max ∧
      D_y ≤ pointVal2 N (N - (t_s + 2 * epochStartStep N t_s L₀ ξ (pref ++ rem) y))
        (L₀ + 2 + pref.sum + (rem.take (epochStartStep N t_s L₀ ξ (pref ++ rem) y - pref.length)).sum) ξ := by
  rcases hy_bad with ⟨_, hy_ec, _, hsmall, hsub, _, _, hgap_le, _, hDy_lo, _⟩
  set cs := pref ++ rem
  set s_x := pref.length
  set k_x := N - (t_s + 2 * s_x)
  set L_x := L₀ + 2 + pref.sum
  set d_x := pointVal2 N k_x L_x ξ
  set M_L := (M_gap + 1) * C_max
  have hcs_len : cs.length = m_s := by simp [cs, hrl, hpref_len, s_x]
  have htm : t_s + 2 * cs.length + 15 ≤ N := by rw [hcs_len]; exact ht_s_N
  have hsx_eq : epochStartStep N t_s L₀ ξ cs x = s_x :=
    epochStartStep_append_eq_length N t_s L₀ ξ x pref rem (lt_trans hxy hy_ec) hstop
  set sy := epochStartStep N t_s L₀ ξ cs y
  set t := sy - s_x
  have hbwx := epochStartStep_inEpoch_black_and_wall hξ h2_cs htm (lt_trans hxy hy_ec)
  have hbwy := epochStartStep_inEpoch_black_and_wall hξ h2_cs htm hy_ec
  dsimp only at hbwx hbwy
  have hsy_le : sy ≤ m_s := by rw [← hcs_len]; exact hbwy.1
  have hsx_lt_sy : s_x < sy := by
    rw [← hsx_eq]; exact epochStartStep_strictMono N t_s L₀ hξ cs h2_cs htm hxy hy_ec
  have htake_sy : cs.take sy = pref ++ rem.take t := by
    have h : cs.take (s_x + t) = pref ++ rem.take t := by
      dsimp [cs, s_x]
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [show sy = s_x + t by omega]; exact h
  have hL_y_eq : L₀ + 2 + (cs.take sy).sum = L_x + (rem.take t).sum := by
    rw [htake_sy, List.sum_append]; dsimp [L_x]; ring
  have htake_sx : cs.take s_x = pref := by simp [cs, s_x]
  have hdx_pos_w : 1 ≤ epochWidth N t_s L₀ ξ cs x := by
    have : epochWidth N t_s L₀ ξ cs x = d_x := by
      simpa [hsx_eq, k_x, L_x, d_x, htake_sx] using hbwx.2.2.2.2.2.1
    omega
  have hsand := epoch_wall_sandwich_at_next hξ h2_cs htm hsmall hxy hy_ec hdx_pos_w
    (le_trans (Nat.le_max_right 1 _) hgap_le)
  have hwx_eq' : epochWall N t_s L₀ ξ cs x = pointWall N k_x L_x ξ := by
    have hw1 : epochWall N t_s L₀ ξ cs x = (L₀ + 2 + (cs.take (epochStartStep N t_s L₀ ξ cs x)).sum) +
        pointVal2 N (N - (t_s + 2 * epochStartStep N t_s L₀ ξ cs x))
          (L₀ + 2 + (cs.take (epochStartStep N t_s L₀ ξ cs x)).sum) ξ := rfl
    rw [hsx_eq, htake_sx] at hw1; exact hw1
  rw [hwx_eq', hL_y_eq] at hsand
  have hwx_val : pointWall N k_x L_x ξ = L_x + d_x := rfl
  have hrem_sum : d_x < (rem.take t).sum ∧ (rem.take t).sum ≤ d_x + M_L := by
    rw [hwx_val] at hsand; omega
  have h2t_le : 2 * t ≤ (rem.take t).sum := by
    have ht_len : (rem.take t).length = t := by
      rw [List.length_take, Nat.min_eq_left (by omega : t ≤ rem.length)]
    have hmin : (rem.take t).length * 2 ≤ (rem.take t).sum :=
      List.length_nsmul_le_sum _ 2 fun c hc => hr2 c (List.mem_of_mem_take hc)
    omega
  have ht_le_dx : t ≤ 2 * d_x := by omega
  have hdev := subinterval_dev_all hcs_len h2_cs hsmall hsub (by omega : s_x ≤ sy) hsy_le
  have hdrop_take : (cs.drop s_x).take (sy - s_x) = rem.take t := by
    simp [cs, s_x, t]
  rw [hdrop_take] at hdev
  change |((rem.take t).sum : ℝ) - 4 * (t : ℝ)| ≤
    (Nat.sqrt t : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) at hdev
  have hsq_le : (Nat.sqrt t : ℝ) ≤ (Nat.sqrt (2 * d_x) : ℝ) := by
    exact_mod_cast Nat.sqrt_le_sqrt ht_le_dx
  have hdev_r : |((rem.take t).sum : ℝ) - 4 * (t : ℝ)| ≤ (D_dx : ℝ) := by
    have hL2_nn : (0 : ℝ) ≤ L₂ := by positivity
    have h1 : (Nat.sqrt t : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (D_dx : ℝ) := by
      rw [hD_dx_def]; push_cast; nlinarith
    linarith
  have hdev_1 : (rem.take t).sum ≤ 4 * t + D_dx := by
    have hr : ((rem.take t).sum : ℝ) ≤ (4 * t + D_dx : ℝ) := by
      linarith [(abs_le.mp hdev_r).2]
    exact_mod_cast hr
  have hdev_2 : 4 * t ≤ (rem.take t).sum + D_dx := by
    have hr : (4 * t : ℝ) ≤ ((rem.take t).sum : ℝ) + D_dx := by
      linarith [(abs_le.mp hdev_r).1]
    exact_mod_cast hr
  have ht_lo_hi : t_min ≤ t ∧ t ≤ t_min + H_span := by
    have hML_step : M_L + 2 * D_dx + 3 ≤ 4 * H_span := h4_H_lo
    have hdx_hi : d_x ≤ 4 * t_min + D_dx + 3 := h4_tmin_lo
    have hdx_lo : 4 * t_min + D_dx ≤ d_x := h4_tmin_hi
    have hsum_lo : d_x < (rem.take t).sum := hrem_sum.1
    have hsum_hi : (rem.take t).sum ≤ d_x + M_L := hrem_sum.2
    clear hbwx hbwy hsand hdev hdev_r
    constructor <;> omega
  refine ⟨by omega, hsy_le, ht_lo_hi.1, ht_lo_hi.2, ?_, hsand.1, hsand.2, ?_⟩
  · have hb := hbwy.2.2.2.2.1
    rw [hL_y_eq] at hb
    exact hb
  · have hd := hbwy.2.2.2.2.2.1
    rw [hL_y_eq] at hd
    change D_y ≤ pointVal2 N (N - (t_s + 2 * sy)) (L_x + (rem.take t).sum) ξ
    rw [← hd]
    exact hDy_lo

private def RemGoodProps (N t_s L₀ m_s C_max : ℕ)
    (ξ : ZMod (3 ^ N)) (y M_gap D_y : ℕ) (pref : List ℕ) (t_min H_span : ℕ)
    (rem : List ℕ) : Prop :=
  pref.length ≤ epochStartStep N t_s L₀ ξ (pref ++ rem) y ∧
    epochStartStep N t_s L₀ ξ (pref ++ rem) y ≤ m_s ∧
    t_min ≤ epochStartStep N t_s L₀ ξ (pref ++ rem) y - pref.length ∧
    epochStartStep N t_s L₀ ξ (pref ++ rem) y - pref.length ≤ t_min + H_span ∧
    isBlack N (N - (t_s + 2 * epochStartStep N t_s L₀ ξ (pref ++ rem) y))
      (L₀ + 2 + pref.sum + (rem.take (epochStartStep N t_s L₀ ξ (pref ++ rem) y - pref.length)).sum) ξ ∧
    pointWall N (N - (t_s + 2 * pref.length)) (L₀ + 2 + pref.sum) ξ <
      L₀ + 2 + pref.sum + (rem.take (epochStartStep N t_s L₀ ξ (pref ++ rem) y - pref.length)).sum ∧
    L₀ + 2 + pref.sum + (rem.take (epochStartStep N t_s L₀ ξ (pref ++ rem) y - pref.length)).sum ≤
      pointWall N (N - (t_s + 2 * pref.length)) (L₀ + 2 + pref.sum) ξ + (M_gap + 1) * C_max ∧
    D_y ≤ pointVal2 N (N - (t_s + 2 * epochStartStep N t_s L₀ ξ (pref ++ rem) y))
      (L₀ + 2 + pref.sum + (rem.take (epochStartStep N t_s L₀ ξ (pref ++ rem) y - pref.length)).sum) ξ

private theorem stage_strip_clamp_sum
    {N t_s L₀ m_s C_max y M_gap D_y : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    {pref : List ℕ} {s_x k_x L_x d_x M_L t_min H_span h_t : ℕ}
    (hsx_eq : s_x = pref.length)
    (hkx_eq : k_x = N - (t_s + 2 * s_x))
    (hLx_eq : L_x = L₀ + 2 + pref.sum)
    (hd_x_eq : d_x = pointVal2 N k_x L_x ξ)
    (hML_eq : M_L = (M_gap + 1) * C_max)
    (hkx_N : k_x ≤ N)
    (hblk_x : isBlack N k_x L_x ξ)
    {sy_lo t_lo k_lo L_lo t_star : ℕ}
    (hsy_lo_lo : s_x ≤ sy_lo) (_hsy_lo_hi : sy_lo ≤ m_s)
    (ht_lo_eq : t_lo = sy_lo - s_x) (hk_lo_eq : k_lo = N - (t_s + 2 * sy_lo))
    (hkl_lo15 : 15 ≤ k_lo)
    (hblk_lo : isBlack N k_lo L_lo ξ)
    (hlt_lo : pointWall N k_x L_x ξ < L_lo)
    (hle_lo : L_lo ≤ pointWall N k_x L_x ξ + M_L)
    (hDy_lo : D_y ≤ pointVal2 N k_lo L_lo ξ)
    (hux_lt_lo : oddPartAt N k_x L_x ξ < 3 ^ (k_lo - 12))
    (h16_ML_Dy : 16 * M_L ≤ D_y) (hDy16 : 16 ≤ D_y) (h16_ht_hi : 16 * h_t ≤ D_y)
    (ht_star_def : t_star = t_lo - M_L)
    {rem : List ℕ} (hsmall : HasSmallJumps C_max (pref ++ rem))
    (hp : RemGoodProps N t_s L₀ m_s C_max ξ y M_gap D_y pref t_min H_span rem)
    (ht_le_tlo : epochStartStep N t_s L₀ ξ (pref ++ rem) y - s_x ≤ t_lo)
    (ht_diff : t_lo - (epochStartStep N t_s L₀ ξ (pref ++ rem) y - s_x) < h_t) :
    d_x - M_L * C_max ≤ (rem.take t_star).sum ∧ (rem.take t_star).sum ≤ d_x + M_L := by
  set sy := epochStartStep N t_s L₀ ξ (pref ++ rem) y
  set t := sy - s_x
  set k_hi := N - (t_s + 2 * sy)
  set L₁ := L_x + (rem.take t).sum
  have hsy_s : s_x ≤ sy := by rw [hsx_eq]; exact hp.1
  have hsy_ms : sy ≤ m_s := hp.2.1
  have hk_lh : k_lo ≤ k_hi := by
    have ht1 : t_s + 2 * sy ≤ t_s + 2 * sy_lo := by omega
    rw [hk_lo_eq]; dsimp [k_hi]; exact Nat.sub_le_sub_left ht1 N
  have hk_hi_kx : k_hi ≤ k_x := by
    have ht1 : t_s + 2 * s_x ≤ t_s + 2 * sy := by omega
    rw [hkx_eq]; dsimp [k_hi]; exact Nat.sub_le_sub_left ht1 N
  have hk_diff_2t : k_hi - k_lo = 2 * (t_lo - t) := by
    have hk_sub : k_lo ≤ N := by rw [hk_lo_eq]; exact Nat.sub_le _ _
    have hts1 : t_s + 2 * sy ≤ N := by
      have : t_s + 2 * s_x + 2 * sy_lo ≤ N + 2 * sy_lo := by omega
      omega
    -- direct arithmetic with k_lo + (t_s + 2 * sy_lo) = N? Avoid if t_s + 2 * sy_lo > N?
    -- Actually hkl_lo15 : 15 ≤ k_lo and hk_lo_eq : k_lo = N - (t_s + 2 * sy_lo) force t_s + 2 * sy_lo + 15 ≤ N!
    omega
  have hk_diff : k_hi - k_lo ≤ D_y / 8 := by
    have h1 : 8 * (k_hi - k_lo) ≤ D_y := by omega
    omega
  have hblk_hi : isBlack N k_hi L₁ ξ := by
    have h := hp.2.2.2.2.1
    rw [← hsx_eq, ← hLx_eq] at h
    exact h
  have hlt_hi : pointWall N k_x L_x ξ < L₁ := by
    have h := hp.2.2.2.2.2.1
    rw [← hsx_eq, ← hLx_eq, ← hkx_eq] at h
    exact h
  have hle_hi : L₁ ≤ pointWall N k_x L_x ξ + M_L := by
    have h := hp.2.2.2.2.2.2.1
    rw [← hsx_eq, ← hLx_eq, ← hkx_eq, ← hML_eq] at h
    exact h
  have hDy_hi : D_y ≤ pointVal2 N k_hi L₁ ξ := by
    have h := hp.2.2.2.2.2.2.2
    rw [← hsx_eq, ← hLx_eq] at h
    exact h
  have hML_16_div : M_L ≤ D_y / 16 := by omega
  have hclamp := same_wall_height_clamp hkl_lo15 hk_lh hk_hi_kx hkx_N hξ hblk_x
    hblk_hi hblk_lo hlt_hi hlt_lo hle_hi hle_lo hDy_hi hDy_lo hML_16_div hDy16 hk_diff hux_lt_lo
  have ht_lo_sub : t_lo - M_L ≤ t := by omega
  have ht_star_le : t_star ≤ t := by rw [ht_star_def]; exact ht_lo_sub
  have htk : rem.take t = rem.take t_star ++ ((rem.take t).drop t_star) := by
    have h := (List.take_append_drop t_star (rem.take t)).symm
    rwa [List.take_take, Nat.min_eq_left ht_star_le] at h
  have hsum_tk := congrArg List.sum htk
  rw [List.sum_append] at hsum_tk
  have hrem_take_le : (rem.take t_star).sum ≤ (rem.take t).sum := by omega
  have hrem_take_diff : (rem.take t).sum - (rem.take t_star).sum ≤ M_L * C_max := by
    have hsmall_rem : ∀ c ∈ (rem.take t).drop t_star, c ≤ C_max := fun c hc =>
      hsmall c (List.mem_append_right _ (List.mem_of_mem_take (List.mem_of_mem_drop hc)))
    have hlen_dt : ((rem.take t).drop t_star).length ≤ M_L := by
      simp only [List.length_drop, List.length_take]
      omega
    have h1 := List.sum_le_length_nsmul _ C_max hsmall_rem
    rw [smul_eq_mul] at h1
    have h2 := Nat.mul_le_mul_right C_max hlen_dt
    have h3 : ((rem.take t).drop t_star).sum ≤ M_L * C_max := le_trans h1 h2
    omega
  have hwx_eq : pointWall N k_x L_x ξ = L_x + d_x := by
    rw [hd_x_eq]; rfl
  have hrt1 : d_x < (rem.take t).sum := by
    rw [hwx_eq] at hlt_hi; dsimp [L₁] at hlt_hi; omega
  have hrt2 : (rem.take t).sum ≤ d_x + M_L := by
    rw [hwx_eq] at hle_hi; dsimp [L₁] at hle_hi; omega
  have hsub1 : (rem.take t).sum ≤ (rem.take t_star).sum + M_L * C_max := by omega
  exact ⟨Nat.sub_le_of_le_add (le_trans (le_of_lt hrt1) hsub1), le_trans hrem_take_le hrt2⟩

private theorem stage_single_strip_bound
    {N t_s L₀ m_s C_max S_log L₂ K_ep B x y M_gap D_y : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    {pref : List ℕ}
    {s_x k_x L_x d_x M_L D_dx t_min H_span h_t d_x_div7 : ℕ}
    (hsx_eq : s_x = pref.length)
    (hsx_le : s_x ≤ m_s)
    (hkx_eq : k_x = N - (t_s + 2 * s_x))
    (hLx_eq : L_x = L₀ + 2 + pref.sum)
    (hd_x_eq : d_x = pointVal2 N k_x L_x ξ)
    (hML_eq : M_L = (M_gap + 1) * C_max)
    (hkt_N : t_s + 2 * m_s + 15 ≤ N)
    (hblk_x : isBlack N k_x L_x ξ)
    (hB_le_sq_dx : B ≤ Nat.sqrt d_x)
    (hC_le_B : C_max ≤ B)
    (h16_ML_sq_dx : 16 * M_L ≤ Nat.sqrt d_x)
    (h40_ML_dx : 40 * M_L ≤ d_x)
    (h20_Ddx_dx : 20 * D_dx ≤ d_x)
    (h16_ML_Dy : 16 * M_L ≤ D_y) (hDy16 : 16 ≤ D_y)
    (_h_t_pos : 1 ≤ h_t) (h16_ht_hi : 16 * h_t ≤ D_y) (_h16_ht_lo : D_y ≤ 16 * h_t + 15)
    (h4_tmin_hi : 4 * t_min + D_dx ≤ d_x)
    (h4_tmin_lo : d_x ≤ 4 * t_min + D_dx + 3)
    (h4_H_hi : 4 * H_span ≤ M_L + 2 * D_dx + 16)
    (h7_d7 : 7 * d_x_div7 ≤ d_x) (hd7_le : d_x ≤ 7 * d_x_div7 + 6)
    (hdx_100 : 100 ≤ d_x)
    (hrem_props : ∀ rem : List ℕ, rem.length = m_s - s_x → (∀ c ∈ rem, 2 ≤ c) →
      ((∀ c ∈ pref ++ rem, 2 ≤ c) ∧ PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y (pref ++ rem)) →
      RemGoodProps N t_s L₀ m_s C_max ξ y M_gap D_y pref t_min H_span rem)
    (ν : ℕ) :
    geomPairTupleExpect (m_s - s_x)
        (fun rem =>
          if rem.length = m_s - s_x ∧ (∀ c ∈ rem, 2 ≤ c) ∧
              ((∀ c ∈ pref ++ rem, 2 ≤ c) ∧
                PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y (pref ++ rem)) ∧
              t_min + ν * h_t ≤ epochStartStep N t_s L₀ ξ (pref ++ rem) y - s_x ∧
              epochStartStep N t_s L₀ ξ (pref ++ rem) y - s_x < t_min + (ν + 1) * h_t
          then (1 : ℝ) else 0) ≤
      ((M_L * (C_max + 1) + 1 : ℕ) : ℝ) / Real.sqrt (4 * (d_x_div7 : ℝ) + 1) := by
  let Q_rem : List ℕ → Prop := fun rem =>
    (∀ c ∈ pref ++ rem, 2 ≤ c) ∧
      PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y (pref ++ rem)
  let StripRem : List ℕ → Prop := fun rem =>
    rem.length = m_s - s_x ∧ (∀ c ∈ rem, 2 ≤ c) ∧ Q_rem rem ∧
      t_min + ν * h_t ≤ epochStartStep N t_s L₀ ξ (pref ++ rem) y - s_x ∧
      epochStartStep N t_s L₀ ξ (pref ++ rem) y - s_x < t_min + (ν + 1) * h_t
  let offSet := (Finset.range h_t).filter (fun off =>
    ∃ rem : List ℕ, StripRem rem ∧
      epochStartStep N t_s L₀ ξ (pref ++ rem) y - s_x = t_min + ν * h_t + off)
  by_cases hne : offSet.Nonempty
  swap
  · have hzero : geomPairTupleExpect (m_s - s_x) (fun rem => if StripRem rem then (1 : ℝ) else 0) = 0 := by
      have h0 : geomPairTupleExpect (m_s - s_x) (fun rem => if StripRem rem then (1 : ℝ) else 0) =
          geomPairTupleExpect (m_s - s_x) (fun _ => (0 : ℝ)) := by
        refine geomPairTupleExpect_congr_len_real (m_s - s_x) _ _ fun rem _ _ => ?_
        have hns : ¬ StripRem rem := by
          intro hs
          set t_r := epochStartStep N t_s L₀ ξ (pref ++ rem) y - s_x
          set nv := ν * h_t
          have hlb : t_min + nv ≤ t_r := hs.2.2.2.1
          have hub : t_r < t_min + (ν + 1) * h_t := hs.2.2.2.2
          rw [Nat.add_mul, one_mul] at hub
          change t_r < t_min + (nv + h_t) at hub
          have hmem : t_r - (t_min + nv) ∈ offSet := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨rem, hs, ?_⟩⟩
            change t_r = t_min + nv + (t_r - (t_min + nv))
            omega
          exact hne ⟨_, hmem⟩
        simp only [hns, ↓reduceIte]
      rw [h0, show (fun _ : List ℕ => (0 : ℝ)) = fun _ => 0 * (1 : ℝ) by funext; simp,
        geomPairTupleExpect_mul_const, zero_mul]
    rw [hzero]
    positivity
  set off_lo := offSet.max' hne
  have hoff_mem := Finset.mem_filter.mp (Finset.max'_mem offSet hne)
  rcases hoff_mem.2 with ⟨rem_lo, hsr_lo, ht_lo_eq⟩
  set t_lo := t_min + ν * h_t + off_lo
  have hp_lo := hrem_props rem_lo hsr_lo.1 hsr_lo.2.1 hsr_lo.2.2.1
  set sy_lo := epochStartStep N t_s L₀ ξ (pref ++ rem_lo) y
  have hsy_lo_eq : sy_lo - s_x = t_lo := ht_lo_eq
  set k_lo := N - (t_s + 2 * sy_lo)
  set L_lo := L_x + (rem_lo.take t_lo).sum
  have hp_lo_blk : isBlack N k_lo L_lo ξ := by
    have h := hp_lo.2.2.2.2.1
    rw [← hsx_eq, ← hLx_eq] at h
    dsimp only [k_lo, L_lo, sy_lo]; rw [← hsy_lo_eq]; exact h
  have hp_lo_lt : pointWall N k_x L_x ξ < L_lo := by
    have h := hp_lo.2.2.2.2.2.1
    rw [← hsx_eq, ← hLx_eq, ← hkx_eq] at h
    dsimp only [L_lo]; rw [← hsy_lo_eq]; exact h
  have hp_lo_le : L_lo ≤ pointWall N k_x L_x ξ + M_L := by
    have h := hp_lo.2.2.2.2.2.2.1
    rw [← hsx_eq, ← hLx_eq, ← hkx_eq, ← hML_eq] at h
    dsimp only [L_lo]; rw [← hsy_lo_eq]; exact h
  have hp_lo_Dy : D_y ≤ pointVal2 N k_lo L_lo ξ := by
    have h := hp_lo.2.2.2.2.2.2.2
    rw [← hsx_eq, ← hLx_eq] at h
    dsimp only [k_lo, L_lo, sy_lo]; rw [← hsy_lo_eq]; exact h
  have hsy_lo_lo : s_x ≤ sy_lo := by rw [hsx_eq]; exact hp_lo.1
  have hsy_lo_hi : sy_lo ≤ m_s := hp_lo.2.1
  have hkl_lo15 : 15 ≤ k_lo := by dsimp [k_lo]; omega
  have hkx_N : k_x ≤ N := by rw [hkx_eq]; exact Nat.sub_le _ _
  have hk_x_sub_lo : 8 * (k_x - k_lo) ≤ 5 * d_x := by
    have ht_hi_bnd : t_lo ≤ t_min + H_span := by
      rw [← hsy_lo_eq]; dsimp [sy_lo]; rw [hsx_eq]; exact hp_lo.2.2.2.1
    have hkx_klo : k_x - k_lo = 2 * t_lo := by
      have h1 : t_s + 2 * sy_lo ≤ N := by omega
      have h2 : t_s + 2 * s_x ≤ N := by omega
      rw [hkx_eq]; dsimp [k_lo]; omega
    omega
  have hux_lt_lo : oddPartAt N k_x L_x ξ < 3 ^ (k_lo - 12) := by
    rw [hd_x_eq] at hk_x_sub_lo
    exact black_oddPart_lt_shifted_three_pow hkl_lo15 (by omega) hkx_N hξ hblk_x hk_x_sub_lo
  set t_star := t_lo - M_L
  have ht_min_ge : d_x ≤ 5 * t_min := by
    clear hux_lt_lo hk_x_sub_lo; omega
  have h_tmin_7 : d_x_div7 + M_L ≤ t_min := by
    clear hux_lt_lo hk_x_sub_lo; omega
  have ht_star_ge : d_x_div7 ≤ t_star := by
    have : t_min ≤ t_lo := by
      rw [← hsy_lo_eq]; dsimp [sy_lo]; rw [hsx_eq]; exact hp_lo.2.2.1
    dsimp [t_star]; omega
  have ht_star_1 : 1 ≤ t_star := by omega
  have ht_star_le_rem : t_star ≤ m_s - s_x := by dsimp [t_star]; omega
  have hclamp_sum : ∀ rem : List ℕ, rem.length = m_s - s_x → (∀ c ∈ rem, 2 ≤ c) →
      StripRem rem →
      d_x - M_L * C_max ≤ (rem.take t_star).sum ∧ (rem.take t_star).sum ≤ d_x + M_L := by
    intro rem hrl _ hs
    have hp := hrem_props rem hrl hs.2.1 hs.2.2.1
    set t := epochStartStep N t_s L₀ ξ (pref ++ rem) y - s_x
    set nv := ν * h_t
    set off := t - (t_min + nv)
    have hoff_lt : off ≤ off_lo := by
      have hlb : t_min + nv ≤ t := hs.2.2.2.1
      have hub : t < t_min + (ν + 1) * h_t := hs.2.2.2.2
      rw [Nat.add_mul, one_mul] at hub
      change t < t_min + (nv + h_t) at hub
      have hmem_off : off ∈ offSet := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨rem, hs, ?_⟩⟩
        change t = t_min + nv + off; omega
      exact Finset.le_max' offSet _ hmem_off
    have ht_le_tlo : t ≤ t_lo := by
      have hlb : t_min + nv ≤ t := hs.2.2.2.1
      dsimp [t_lo]; change t ≤ t_min + nv + off_lo; omega
    have hoff_r : off_lo < h_t := Finset.mem_range.mp hoff_mem.1
    have hlb : t_min + nv ≤ t := hs.2.2.2.1
    have ht_diff : t_lo - t < h_t := by
      dsimp [t_lo]; change t_min + nv + off_lo - t < h_t; omega
    exact stage_strip_clamp_sum hξ hsx_eq hkx_eq hLx_eq hd_x_eq hML_eq hkx_N hblk_x
      hsy_lo_lo hsy_lo_hi hsy_lo_eq.symm rfl hkl_lo15 hp_lo_blk hp_lo_lt hp_lo_le hp_lo_Dy
      hux_lt_lo h16_ML_Dy hDy16 h16_ht_hi rfl hs.2.2.1.2.2.2.2.1 hp ht_le_tlo ht_diff
  have hmono_sub :
      geomPairTupleExpect (m_s - s_x) (fun rem => if StripRem rem then (1 : ℝ) else 0) ≤
        geomPairTupleExpect (m_s - s_x)
          (fun rem =>
            if d_x - M_L * C_max ≤ (rem.take t_star).sum ∧
                (rem.take t_star).sum ≤ d_x + M_L
            then (1 : ℝ) else 0) :=
    geomPairTupleExpect_mono_of_bounded (m_s - s_x) 1 _ _
      (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
      (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
      fun rem hrl hr2 => by
        by_cases hs : StripRem rem
        · have hc := hclamp_sum rem hrl hr2 hs
          simp only [hs, hc, and_self, ↓reduceIte, le_rfl]
        · simp only [hs, ↓reduceIte]
          split_ifs <;> norm_num
  have hsub_t := geomPairTupleExpect_subslice 0 t_star (m_s - s_x) (by omega)
    (fun ls => d_x - M_L * C_max ≤ ls.sum ∧ ls.sum ≤ d_x + M_L)
  simp only [List.drop_zero] at hsub_t
  have hcongr_sub :
      geomPairTupleExpect (m_s - s_x)
          (fun rem =>
            if d_x - M_L * C_max ≤ (rem.take t_star).sum ∧
                (rem.take t_star).sum ≤ d_x + M_L
            then (1 : ℝ) else 0) =
        geomPairTupleExpect t_star
          (fun ls => if d_x - M_L * C_max ≤ ls.sum ∧ ls.sum ≤ d_x + M_L then (1 : ℝ) else 0) :=
    hsub_t
  have hint_bd := geomPairTupleExpect_interval_le_sqrt t_star (d_x - M_L * C_max) (d_x + M_L) ht_star_1
  have hw_num : (d_x + M_L + 1 - (d_x - M_L * C_max) : ℕ) ≤ M_L * (C_max + 1) + 1 := by
    have hML_sq : M_L ≤ Nat.sqrt d_x := by omega
    have h1 : M_L * C_max ≤ d_x := by
      calc M_L * C_max ≤ Nat.sqrt d_x * B := Nat.mul_le_mul hML_sq hC_le_B
        _ ≤ Nat.sqrt d_x * Nat.sqrt d_x := Nat.mul_le_mul_left _ hB_le_sq_dx
        _ ≤ d_x := Nat.sqrt_le d_x
    have hmc : M_L * (C_max + 1) = M_L * C_max + M_L := by ring
    omega
  have hden_le : Real.sqrt (4 * (d_x_div7 : ℝ) + 1) ≤ Real.sqrt (4 * (t_star : ℝ) + 1) := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : (d_x_div7 : ℝ) ≤ (t_star : ℝ) := by exact_mod_cast ht_star_ge
    linarith
  have hden_pos : 0 < Real.sqrt (4 * (d_x_div7 : ℝ) + 1) := by positivity
  calc
    geomPairTupleExpect (m_s - s_x) (fun rem => if StripRem rem then (1 : ℝ) else 0)
        ≤ geomPairTupleExpect t_star
            (fun ls => if d_x - M_L * C_max ≤ ls.sum ∧ ls.sum ≤ d_x + M_L then (1 : ℝ) else 0) := by
          rw [← hcongr_sub]; exact hmono_sub
    _ ≤ (((d_x + M_L + 1 - (d_x - M_L * C_max) : ℕ) : ℝ)) / Real.sqrt (4 * (t_star : ℝ) + 1) := hint_bd
    _ ≤ ((M_L * (C_max + 1) + 1 : ℕ) : ℝ) / Real.sqrt (4 * (d_x_div7 : ℝ) + 1) :=
        div_le_div₀ (by positivity) (by exact_mod_cast hw_num) hden_pos hden_le

private theorem stage_pair_pref_strip_bound
    {N t_s L₀ m_s k_s C_max S_log L₂ K_ep B : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200)
    (hk_big : 20000 ≤ k_s)
    (hL2 : 2 ≤ L₂) (hC1 : 1 ≤ C_max) (hS64 : 64 ≤ S_log)
    (hB_eq : B = 8 * K_ep * C_max * S_log) (hKep_ge : 4 ≤ K_ep)
    (hL_S : 80 * L₂ ≤ S_log)
    (hL3_S : (C_max + 4) * L₂ ^ 3 ≤ 32 * S_log)
    {x y M_gap D_y : ℕ}
    {pref : List ℕ} (hpref_len : pref.length ≤ m_s)
    (hstop : isEpochStartAt N t_s L₀ ξ x pref = true) :
    geomPairTupleExpect (m_s - pref.length)
        (fun rem =>
          if (∀ c ∈ pref ++ rem, 2 ≤ c) ∧
              PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y (pref ++ rem)
          then (1 : ℝ) else 0) ≤
      (6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by
  have ⟨hm_k, _⟩ := mStage_two_mul_add_fifteen_le hms_eq hk_big
  have hkt_N : t_s + 2 * m_s + 15 ≤ N := by omega
  clear hms_eq hk_big hkt hm_k
  let Q_rem : List ℕ → Prop := fun rem =>
    (∀ c ∈ pref ++ rem, 2 ≤ c) ∧
      PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y (pref ++ rem)
  have hrhs_nn : (0 : ℝ) ≤ (6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by positivity
  by_cases hex : ∃ rem : List ℕ, rem.length = m_s - pref.length ∧ (∀ c ∈ rem, 2 ≤ c) ∧ Q_rem rem
  swap
  · have hzero : geomPairTupleExpect (m_s - pref.length) (fun rem => if Q_rem rem then (1 : ℝ) else 0) = 0 := by
      have h0 : geomPairTupleExpect (m_s - pref.length) (fun rem => if Q_rem rem then (1 : ℝ) else 0) =
          geomPairTupleExpect (m_s - pref.length) (fun _ => (0 : ℝ)) := by
        refine geomPairTupleExpect_congr_len_real (m_s - pref.length) _ _ fun rem hrl hr2 => ?_
        have hn : ¬ Q_rem rem := fun hq => hex ⟨rem, hrl, hr2, hq⟩
        simp [hn]
      rw [h0, show (fun _ : List ℕ => (0 : ℝ)) = fun _ => 0 * (1 : ℝ) by funext; simp,
        geomPairTupleExpect_mul_const, zero_mul]
    linarith
  rcases hex with ⟨rem₀, hrem0_len, _, ⟨h2_0, hbad0⟩⟩
  rcases hbad0 with ⟨hxy, hy_ec0, _, hsmall0, _, hgood0, hM1, hgap0, hM2, hDy_lo0, hDy_hi0⟩
  set cs₀ := pref ++ rem₀
  have hcs0_len : cs₀.length = m_s := by simp [cs₀, hrem0_len, hpref_len]
  have htm0 : t_s + 2 * cs₀.length + 15 ≤ N := by rw [hcs0_len]; exact hkt_N
  set s_x := pref.length
  have hsx_eq0 : epochStartStep N t_s L₀ ξ cs₀ x = s_x :=
    epochStartStep_append_eq_length N t_s L₀ ξ x pref rem₀ (lt_trans hxy hy_ec0) hstop
  set k_x := N - (t_s + 2 * s_x)
  set L_x := L₀ + 2 + pref.sum
  have hbw0 := epochStartStep_inEpoch_black_and_wall hξ h2_0 htm0 (lt_trans hxy hy_ec0)
  dsimp only at hbw0
  have htake_pref0 : cs₀.take s_x = pref := by simp [cs₀, s_x]
  rw [hsx_eq0, htake_pref0] at hbw0
  have hblk_x : isBlack N k_x L_x ξ := hbw0.2.2.2.2.1
  set d_x := pointVal2 N k_x L_x ξ
  have hdx_eq0 : epochWidth N t_s L₀ ξ cs₀ x = d_x := hbw0.2.2.2.2.2.1
  have hB2_dx : B ^ 2 ≤ d_x := by rw [← hdx_eq0]; exact hgood0.2.1
  have hMgap_dx : 2 * C_max * S_log * M_gap ≤ Nat.sqrt d_x := by
    rw [← hdx_eq0]
    have h4le : 4 * C_max * S_log * max 1 (epochGap N t_s L₀ ξ cs₀ x y) ≤
        Nat.sqrt (epochWidth N t_s L₀ ξ cs₀ x) := hgood0.2.2.1
    rcases hM2 with rfl | hlt
    · have hge1 : 1 ≤ max 1 (epochGap N t_s L₀ ξ cs₀ x y) := Nat.le_max_left _ _
      have h1 : 2 * C_max * S_log * 1 ≤ 4 * C_max * S_log * max 1 (epochGap N t_s L₀ ξ cs₀ x y) := by
        calc 2 * C_max * S_log * 1 = 2 * (C_max * S_log) := by ring
          _ ≤ 4 * (C_max * S_log) := by omega
          _ = 4 * C_max * S_log * 1 := by ring
          _ ≤ 4 * C_max * S_log * max 1 (epochGap N t_s L₀ ξ cs₀ x y) := Nat.mul_le_mul_left _ hge1
      exact le_trans h1 h4le
    · have h1 : 2 * C_max * S_log * M_gap ≤ 4 * C_max * S_log * max 1 (epochGap N t_s L₀ ξ cs₀ x y) := by
        calc 2 * C_max * S_log * M_gap ≤ 2 * C_max * S_log * (2 * max 1 (epochGap N t_s L₀ ξ cs₀ x y)) :=
              Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
          _ = 4 * C_max * S_log * max 1 (epochGap N t_s L₀ ξ cs₀ x y) := by ring
      exact le_trans h1 h4le
  have hMgap_Dy : C_max * S_log * M_gap ≤ D_y := by
    have h4le : 4 * C_max * S_log * max 1 (epochGap N t_s L₀ ξ cs₀ x y) ≤ epochWidth N t_s L₀ ξ cs₀ y :=
      hgood0.2.2.2
    rcases hM2 with rfl | hlt
    · have hge1 : 1 ≤ max 1 (epochGap N t_s L₀ ξ cs₀ x y) := Nat.le_max_left _ _
      have h1 : 4 * C_max * S_log * 1 ≤ 4 * C_max * S_log * max 1 (epochGap N t_s L₀ ξ cs₀ x y) :=
        Nat.mul_le_mul_left _ hge1
      set p := C_max * S_log * 1
      have h2w : 4 * p < 2 * D_y := by
        calc 4 * p = 4 * C_max * S_log * 1 := by dsimp [p]; ring
          _ ≤ epochWidth N t_s L₀ ξ cs₀ y := le_trans h1 h4le
          _ < 2 * D_y := hDy_hi0
      omega
    · have h1 : 2 * C_max * S_log * M_gap ≤ 4 * C_max * S_log * max 1 (epochGap N t_s L₀ ξ cs₀ x y) := by
        calc 2 * C_max * S_log * M_gap ≤ 2 * C_max * S_log * (2 * max 1 (epochGap N t_s L₀ ξ cs₀ x y)) :=
              Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
          _ = 4 * C_max * S_log * max 1 (epochGap N t_s L₀ ξ cs₀ x y) := by ring
      set lhs := C_max * S_log * M_gap
      have h2w : 2 * lhs < 2 * D_y := by
        calc 2 * lhs = 2 * C_max * S_log * M_gap := by dsimp [lhs]; ring
          _ ≤ epochWidth N t_s L₀ ξ cs₀ y := le_trans h1 h4le
          _ < 2 * D_y := hDy_hi0
      omega
  have hB_le_sq_dx : B ≤ Nat.sqrt d_x := Nat.le_sqrt.mpr (by simpa [sq] using hB2_dx)
  have hC_le_B : C_max ≤ B := by
    rw [hB_eq]
    have h1 : 1 ≤ 8 * K_ep * S_log := Nat.mul_pos (by omega) (by omega)
    calc C_max = C_max * 1 := (mul_one _).symm
      _ ≤ C_max * (8 * K_ep * S_log) := Nat.mul_le_mul_left C_max h1
      _ = 8 * K_ep * C_max * S_log := by ring
  have hS_sq_le_dx : 32 * S_log ≤ Nat.sqrt d_x := by
    have hB_ge : 32 * S_log ≤ B := by
      rw [hB_eq]
      have h1 : 4 * 1 ≤ K_ep * C_max := Nat.mul_le_mul hKep_ge hC1
      calc 32 * S_log = 8 * (4 * 1) * S_log := by ring
        _ ≤ 8 * (K_ep * C_max) * S_log := Nat.mul_le_mul_right S_log (Nat.mul_le_mul_left 8 h1)
        _ = 8 * K_ep * C_max * S_log := by ring
    exact le_trans hB_ge hB_le_sq_dx
  have h1024_dx : 1024 * S_log ^ 2 ≤ d_x := by
    have hsq := Nat.mul_le_mul hS_sq_le_dx hS_sq_le_dx
    have hsd : Nat.sqrt d_x * Nat.sqrt d_x ≤ d_x := Nat.sqrt_le d_x
    calc 1024 * S_log ^ 2 = (32 * S_log) * (32 * S_log) := by ring
      _ ≤ Nat.sqrt d_x * Nat.sqrt d_x := hsq
      _ ≤ d_x := hsd
  have hdx_100 : 100 ≤ d_x := by
    have h1 : 1024 * 1 ≤ 1024 * S_log ^ 2 :=
      Nat.mul_le_mul_left 1024 (Nat.one_le_pow 2 S_log (by omega))
    omega
  have hsqrt_dx_le : 16 * Nat.sqrt d_x ≤ d_x := by
    have h1 : 16 ≤ Nat.sqrt d_x := by omega
    have hsd := Nat.sqrt_le d_x
    calc 16 * Nat.sqrt d_x ≤ Nat.sqrt d_x * Nat.sqrt d_x := Nat.mul_le_mul_right _ h1
      _ ≤ d_x := hsd
  set M_L := (M_gap + 1) * C_max
  have hML_le_2M : M_L ≤ 2 * M_gap * C_max := by
    dsimp [M_L]
    have h1 : M_gap + 1 ≤ 2 * M_gap := by omega
    calc (M_gap + 1) * C_max ≤ (2 * M_gap) * C_max := Nat.mul_le_mul_right C_max h1
      _ = 2 * M_gap * C_max := by ring
  have hML_Dy : 32 * M_L ≤ D_y := by
    have h1 : 32 * M_L ≤ 64 * M_gap * C_max := by linarith
    have h2 : 64 * M_gap * C_max ≤ C_max * S_log * M_gap := by
      calc 64 * M_gap * C_max = C_max * 64 * M_gap := by ring
        _ ≤ C_max * S_log * M_gap := Nat.mul_le_mul_right M_gap (Nat.mul_le_mul_left C_max hS64)
    exact le_trans h1 (le_trans h2 hMgap_Dy)
  have h16_ML_Dy : 16 * M_L ≤ D_y := by omega
  have hDy16 : 16 ≤ D_y := by
    have h1 : 1 ≤ M_L := by dsimp [M_L]; exact Nat.mul_pos (by omega) hC1
    omega
  have h16_ML_sq_dx : 16 * M_L ≤ Nat.sqrt d_x := by
    have h1 : 16 * M_L ≤ 32 * M_gap * C_max := by linarith
    have h2 : 32 * M_gap * C_max ≤ 2 * C_max * S_log * M_gap := by
      have h16_S : 16 ≤ S_log := by omega
      calc 32 * M_gap * C_max = 2 * C_max * 16 * M_gap := by ring
        _ ≤ 2 * C_max * S_log * M_gap :=
          Nat.mul_le_mul_right M_gap (Nat.mul_le_mul_left (2 * C_max) h16_S)
    exact le_trans h1 (le_trans h2 hMgap_dx)
  have h40_ML_dx : 40 * M_L ≤ d_x := by
    have h1 : 256 * M_L ≤ 16 * Nat.sqrt d_x := by linarith
    omega
  set D_dx := Nat.sqrt (2 * d_x) * L₂ + (C_max + 4) * L₂ ^ 3
  have h20_Ddx_dx : 20 * D_dx ≤ d_x := by
    have hs2 : Nat.sqrt (2 * d_x) ≤ 2 * Nat.sqrt d_x := nat_sqrt_two_mul_le d_x
    have h160 : 80 * L₂ * Nat.sqrt (2 * d_x) ≤ (160 * L₂) * Nat.sqrt d_x := by
      calc 80 * L₂ * Nat.sqrt (2 * d_x) ≤ 80 * L₂ * (2 * Nat.sqrt d_x) := Nat.mul_le_mul_left _ hs2
        _ = 160 * L₂ * Nat.sqrt d_x := by ring
    have h2S : 160 * L₂ ≤ 2 * S_log := by omega
    have h3a : (160 * L₂) * Nat.sqrt d_x ≤ Nat.sqrt d_x * Nat.sqrt d_x := by
      calc 160 * L₂ * Nat.sqrt d_x ≤ (2 * S_log) * Nat.sqrt d_x := Nat.mul_le_mul_right _ h2S
        _ ≤ Nat.sqrt d_x * Nat.sqrt d_x := Nat.mul_le_mul_right _ (by omega)
    have hterm1 : 40 * (Nat.sqrt (2 * d_x) * L₂) ≤ d_x := by
      calc 40 * (Nat.sqrt (2 * d_x) * L₂) ≤ 80 * (Nat.sqrt (2 * d_x) * L₂) := by omega
        _ = 80 * L₂ * Nat.sqrt (2 * d_x) := by ring
        _ ≤ d_x := le_trans h160 (le_trans h3a (Nat.sqrt_le d_x))
    have hterm2 : 40 * ((C_max + 4) * L₂ ^ 3) ≤ d_x := by
      calc 40 * ((C_max + 4) * L₂ ^ 3) ≤ 40 * (32 * S_log) := Nat.mul_le_mul_left 40 hL3_S
        _ = 1280 * S_log := by ring
        _ ≤ (1024 * 64) * S_log := by omega
        _ ≤ (1024 * S_log) * S_log := Nat.mul_le_mul_right S_log (Nat.mul_le_mul_left 1024 hS64)
        _ = 1024 * S_log ^ 2 := by ring
        _ ≤ d_x := h1024_dx
    dsimp [D_dx]; omega
  set t_min := (d_x - D_dx) / 4
  have h4_tmin_hi : 4 * t_min + D_dx ≤ d_x := by
    have h := Nat.div_mul_le_self (d_x - D_dx) 4
    change t_min * 4 ≤ d_x - D_dx at h
    omega
  have h4_tmin_lo : d_x ≤ 4 * t_min + D_dx + 3 := by
    have h := Nat.lt_div_mul_add (a := d_x - D_dx) (by decide : 0 < 4)
    change d_x - D_dx < t_min * 4 + 4 at h
    omega
  set H_span := (M_L + 2 * D_dx) / 4 + 4
  have h4_H_hi : 4 * H_span ≤ M_L + 2 * D_dx + 16 := by
    have h := Nat.div_mul_le_self (M_L + 2 * D_dx) 4
    change (M_L + 2 * D_dx) / 4 * 4 ≤ M_L + 2 * D_dx at h
    dsimp [H_span]; omega
  have h4_H_lo : M_L + 2 * D_dx + 3 ≤ 4 * H_span := by
    have h := Nat.lt_div_mul_add (a := M_L + 2 * D_dx) (by decide : 0 < 4)
    change M_L + 2 * D_dx < (M_L + 2 * D_dx) / 4 * 4 + 4 at h
    dsimp [H_span]; omega
  have hrem_props : ∀ rem : List ℕ, rem.length = m_s - s_x → (∀ c ∈ rem, 2 ≤ c) →
      Q_rem rem →
      RemGoodProps N t_s L₀ m_s C_max ξ y M_gap D_y pref t_min H_span rem := by
    intro rem hrl hr2 ⟨h2_cs, hy_bad⟩
    have hML_dx' : (M_gap + 1) * C_max ≤ pointVal2 N k_x L_x ξ := by change M_L ≤ d_x; omega
    have hdx_pos : 1 ≤ pointVal2 N k_x L_x ξ := by change 1 ≤ d_x; omega
    have hres := stage_pref_rem_props hξ hkt_N hxy hpref_len hstop hdx_pos hML_dx'
      (rfl : D_dx = _) h4_tmin_hi h4_tmin_lo h4_H_lo rem hrl hr2 h2_cs hy_bad
    exact hres
  set h_t := D_y / 16
  have h16_ht_hi : 16 * h_t ≤ D_y := by
    have h := Nat.div_mul_le_self D_y 16; change h_t * 16 ≤ D_y at h; omega
  have h16_ht_lo : D_y ≤ 16 * h_t + 15 := by
    have h := Nat.lt_div_mul_add (a := D_y) (by decide : 0 < 16); change D_y < h_t * 16 + 16 at h; omega
  have h_t_pos : 1 ≤ h_t := by omega
  set d_x_div7 := d_x / 7
  have h7_d7 : 7 * d_x_div7 ≤ d_x := by
    have h := Nat.div_mul_le_self d_x 7; change d_x_div7 * 7 ≤ d_x at h; omega
  have hd7_le : d_x ≤ 7 * d_x_div7 + 6 := by
    have h := Nat.lt_div_mul_add (a := d_x) (by decide : 0 < 7); change d_x < d_x_div7 * 7 + 7 at h; omega
  set N_strips := H_span / h_t + 1
  let StripRem : ℕ → List ℕ → Prop := fun ν rem =>
    rem.length = m_s - s_x ∧ (∀ c ∈ rem, 2 ≤ c) ∧ Q_rem rem ∧
      t_min + ν * h_t ≤ epochStartStep N t_s L₀ ξ (pref ++ rem) y - s_x ∧
      epochStartStep N t_s L₀ ξ (pref ++ rem) y - s_x < t_min + (ν + 1) * h_t
  have hQ_cover : ∀ rem : List ℕ, rem.length = m_s - s_x → (∀ c ∈ rem, 2 ≤ c) → Q_rem rem →
      ∃ ν ∈ Finset.range N_strips, StripRem ν rem := by
    intro rem hrl hr2 hq
    have hp := hrem_props rem hrl hr2 hq
    set t := epochStartStep N t_s L₀ ξ (pref ++ rem) y - s_x
    set ν := (t - t_min) / h_t
    have ht_lo : t_min ≤ t := hp.2.2.1
    have ht_hi : t ≤ t_min + H_span := hp.2.2.2.1
    have ht_span : t - t_min ≤ H_span := by omega
    have hν_lt : ν < N_strips := by
      have : (t - t_min) / h_t ≤ H_span / h_t := Nat.div_le_div_right ht_span
      dsimp [N_strips]; omega
    have hdiv_lt : t - t_min < ν * h_t + h_t := Nat.lt_div_mul_add h_t_pos
    have hmul_le : ν * h_t ≤ t - t_min := Nat.div_mul_le_self _ _
    set nv := ν * h_t
    refine ⟨ν, Finset.mem_range.mpr hν_lt, hrl, hr2, hq, ?_, ?_⟩
    · change t_min + nv ≤ t; omega
    · change t < t_min + (ν + 1) * h_t
      rw [Nat.add_mul, one_mul]
      change t < t_min + (nv + h_t)
      omega
  have hmono_strips :
      geomPairTupleExpect (m_s - s_x) (fun rem => if Q_rem rem then (1 : ℝ) else 0) ≤
        ∑ ν ∈ Finset.range N_strips,
          geomPairTupleExpect (m_s - s_x) (fun rem => if StripRem ν rem then (1 : ℝ) else 0) := by
    have h1_Ns : 1 ≤ N_strips := Nat.le_add_left 1 _
    have h1 :
        geomPairTupleExpect (m_s - s_x) (fun rem => if Q_rem rem then (1 : ℝ) else 0) ≤
          geomPairTupleExpect (m_s - s_x)
            (fun rem => ∑ ν ∈ Finset.range N_strips, if StripRem ν rem then (1 : ℝ) else 0) :=
      geomPairTupleExpect_mono_of_bounded (m_s - s_x) (N_strips : ℝ) _ _
        (fun _ _ _ => ⟨by split_ifs <;> norm_num, by
          split_ifs
          · exact_mod_cast h1_Ns
          · norm_num⟩)
        (fun rem _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num, by
          calc ∑ ν ∈ Finset.range N_strips, (if StripRem ν rem then (1 : ℝ) else 0)
              ≤ ∑ _ν ∈ Finset.range N_strips, (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
            _ = N_strips := by simp⟩)
        fun rem hrl hr2 => by
          by_cases hq : Q_rem rem
          · rcases hQ_cover rem hrl hr2 hq with ⟨ν, hν, hsr⟩
            simp only [hq, ↓reduceIte]
            have h1s : (1 : ℝ) ≤ if StripRem ν rem then 1 else 0 := by simp only [hsr, ↓reduceIte, le_rfl]
            exact le_trans h1s
              (Finset.single_le_sum (f := fun ν => if StripRem ν rem then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hν)
          · simp only [hq, ↓reduceIte]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have h2s := geomPairTupleExpect_sum_range (m_s - s_x) N_strips 1
      (fun ν rem => if StripRem ν rem then (1 : ℝ) else 0)
      (fun _ _ _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    exact le_trans h1 h2s
  have hstrip_each : ∀ ν ∈ Finset.range N_strips,
      geomPairTupleExpect (m_s - s_x) (fun rem => if StripRem ν rem then (1 : ℝ) else 0) ≤
        ((M_L * (C_max + 1) + 1 : ℕ) : ℝ) / Real.sqrt (4 * (d_x_div7 : ℝ) + 1) := by
    intro ν _
    exact stage_single_strip_bound hξ rfl hpref_len rfl rfl rfl rfl hkt_N hblk_x hB_le_sq_dx
      hC_le_B h16_ML_sq_dx h40_ML_dx h20_Ddx_dx h16_ML_Dy hDy16 h_t_pos h16_ht_hi h16_ht_lo
      h4_tmin_hi h4_tmin_lo h4_H_hi h7_d7 hd7_le hdx_100 hrem_props ν
  have hsum_strips :
      (N_strips : ℝ) * (((M_L * (C_max + 1) + 1 : ℕ) : ℝ) / Real.sqrt (4 * (d_x_div7 : ℝ) + 1)) ≤
        (6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) :=
    stage_pair_strips_total_algebra hL2 hC1 hS64 hDy16 h_t_pos h16_ht_lo
      hdx_100 hM1 hML_le_2M hMgap_dx hMgap_Dy (le_trans hL3_S hS_sq_le_dx)
      h16_ML_sq_dx rfl h4_H_hi rfl rfl
  have hsum_fin :
      ∑ ν ∈ Finset.range N_strips,
          geomPairTupleExpect (m_s - s_x) (fun rem => if StripRem ν rem then (1 : ℝ) else 0) ≤
        (N_strips : ℝ) * (((M_L * (C_max + 1) + 1 : ℕ) : ℝ) / Real.sqrt (4 * (d_x_div7 : ℝ) + 1)) := by
    calc
      ∑ ν ∈ Finset.range N_strips,
          geomPairTupleExpect (m_s - s_x) (fun rem => if StripRem ν rem then (1 : ℝ) else 0)
          ≤ ∑ _ν ∈ Finset.range N_strips,
              (((M_L * (C_max + 1) + 1 : ℕ) : ℝ) / Real.sqrt (4 * (d_x_div7 : ℝ) + 1)) :=
            Finset.sum_le_sum hstrip_each
      _ = (N_strips : ℝ) * (((M_L * (C_max + 1) + 1 : ℕ) : ℝ) / Real.sqrt (4 * (d_x_div7 : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact le_trans hmono_strips (le_trans hsum_fin hsum_strips)

theorem stage_pair_strip_bound
    {N t_s L₀ m_s k_s C_max S_log L₂ K_ep B : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200)
    (hk_big : 20000 ≤ k_s)
    (hL2 : 2 ≤ L₂) (hC1 : 1 ≤ C_max) (hS64 : 64 ≤ S_log)
    (hB_eq : B = 8 * K_ep * C_max * S_log) (hKep_ge : 4 ≤ K_ep)
    (hL_S : 80 * L₂ ≤ S_log)
    (hL3_S : (C_max + 4) * L₂ ^ 3 ≤ 32 * S_log)
    (x y M_gap D_y : ℕ) :
    geomPairTupleExpect m_s
        (fun cs => if PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs then (1 : ℝ) else 0) ≤
      (6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := by
  let stop : List ℕ → Bool := isEpochStartAt N t_s L₀ ξ x
  let P : List ℕ → Prop := fun cs =>
    (∀ c ∈ cs, 2 ≤ c) ∧ PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs
  have huniq : ∀ a b, stop a = true → b ≠ [] → stop (a ++ b) = false :=
    fun a b ha hb => isEpochStartAt_unique N t_s L₀ ξ x a b ha hb
  have hstop_le := geomPairTupleExpect_prefix_stopping_le m_s stop P huniq
    ((6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) (by positivity)
    fun pref hplen _ hst => stage_pair_pref_strip_bound hξ hkt hms_eq hk_big hL2 hC1 hS64
      hB_eq hKep_ge hL_S hL3_S hplen hst
  have hcongr :
      geomPairTupleExpect m_s
          (fun cs => if PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs then (1 : ℝ) else 0) =
        geomPairTupleExpect m_s (fun cs => if P cs ∧ ∃ j ≤ m_s, stop (cs.take j) = true then 1 else 0) := by
    refine geomPairTupleExpect_congr_len_real m_s _ _ fun cs _ h2 => ?_
    by_cases hbad : PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ x y M_gap D_y cs
    · have hx_ec : x < epochCount N t_s L₀ ξ cs := lt_trans hbad.1 hbad.2.1
      have hsp := epochStartStep_spec N t_s L₀ ξ cs hx_ec
      have hj : ∃ j ≤ m_s, stop (cs.take j) = true := ⟨epochStartStep N t_s L₀ ξ cs x, by omega, hsp.2⟩
      have hPcs : P cs := ⟨h2, hbad⟩
      simp only [hbad, hPcs, hj, and_self, ↓reduceIte]
    · simp [P, hbad]
  rw [hcongr]
  exact hstop_le

private theorem geomPairTupleExpect_add_four_le {m : ℕ} (P₁ P₂ P₃ P₄ P : List ℕ → Prop)
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃] [DecidablePred P₄] [DecidablePred P]
    (himp : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → P cs → P₁ cs ∨ P₂ cs ∨ P₃ cs ∨ P₄ cs) :
    geomPairTupleExpect m (fun cs => if P cs then (1 : ℝ) else 0) ≤
      geomPairTupleExpect m (fun cs => if P₁ cs then (1 : ℝ) else 0) +
      geomPairTupleExpect m (fun cs => if P₂ cs then (1 : ℝ) else 0) +
      geomPairTupleExpect m (fun cs => if P₃ cs then (1 : ℝ) else 0) +
      geomPairTupleExpect m (fun cs => if P₄ cs then (1 : ℝ) else 0) := by
  have h01 : ∀ Q : List ℕ → Prop, [DecidablePred Q] →
      ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
        (0 : ℝ) ≤ (if Q cs then 1 else 0) ∧ (if Q cs then (1 : ℝ) else 0) ≤ 1 := fun Q _ _ _ _ => by
    split_ifs <;> constructor <;> norm_num
  have hmono :
      geomPairTupleExpect m (fun cs => if P cs then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m (fun cs =>
          ((if P₁ cs then (1 : ℝ) else 0) + (if P₂ cs then 1 else 0)) +
          ((if P₃ cs then (1 : ℝ) else 0) + (if P₄ cs then 1 else 0))) := by
    refine geomPairTupleExpect_mono_of_bounded m 4 _ _
      (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
      (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
      fun cs hlen h2 => ?_
    by_cases hp : P cs
    · rcases himp cs hlen h2 hp with h | h | h | h <;>
        simp only [hp, h, ↓reduceIte] <;> split_ifs <;> norm_num
    · simp only [hp, ↓reduceIte]; split_ifs <;> norm_num
  have h12 := geomPairTupleExpect_add_of_bounded m 1
    (fun cs => if P₁ cs then (1 : ℝ) else 0) (fun cs => if P₂ cs then (1 : ℝ) else 0)
    (h01 P₁) (h01 P₂)
  have h34 := geomPairTupleExpect_add_of_bounded m 1
    (fun cs => if P₃ cs then (1 : ℝ) else 0) (fun cs => if P₄ cs then (1 : ℝ) else 0)
    (h01 P₃) (h01 P₄)
  have h1234 := geomPairTupleExpect_add_of_bounded m 2
    (fun cs => (if P₁ cs then (1 : ℝ) else 0) + (if P₂ cs then 1 else 0))
    (fun cs => (if P₃ cs then (1 : ℝ) else 0) + (if P₄ cs then 1 else 0))
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
    (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
  linarith

theorem stage_whiteCount_prob_bound
    {N t_s L₀ m_s k_s R_stage B_skip C_max S_log L₂ u_star K_ep B : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hk_big : 20000 ≤ k_s)
    (hR1 : 1 ≤ R_stage) (hB1 : 1 ≤ B_skip)
    (hL2_eq : L₂ = Nat.log 2 k_s + 2) (hL2_big : 2 ≤ L₂)
    (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_eq : K_ep = 2 + 3 * R_stage + B_skip)
    (hB_eq : B = 8 * K_ep * C_max * S_log)
    (hu_gt : 16 * K_ep < u_star ^ 2)
    (hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200)
    (hdev_thresh : (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100) :
    geomPairTupleExpect m_s
        (fun cs => if whiteCount N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) ≤
      9 * (m_s : ℝ) * (2 / 3 : ℝ) ^ (C_max + 1) +
        2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) +
        (1 / 2 : ℝ) ^ B_skip +
        (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) := by
  have ⟨hm_k, _⟩ := mStage_two_mul_add_fifteen_le hms_eq hk_big
  have hkt_N : t_s + 2 * m_s + 15 ≤ N := by omega
  have hC1 : 1 ≤ C_max := by omega
  have hS1 : 1 ≤ S_log := by rw [hS_eq]; exact Nat.one_le_pow 14 L₂ (by omega)
  have hS64 : 64 ≤ S_log := by
    have h1 : 2 ^ 14 ≤ L₂ ^ 14 := Nat.pow_le_pow_left hL2_big 14
    rw [hS_eq]; omega
  have hL_S : 80 * L₂ ≤ S_log := by
    have h1 : 2 ^ 13 ≤ L₂ ^ 13 := Nat.pow_le_pow_left hL2_big 13
    have h2 : 80 ≤ L₂ ^ 13 := by omega
    rw [hS_eq, show L₂ ^ 14 = L₂ ^ 13 * L₂ by ring]
    exact Nat.mul_le_mul_right L₂ h2
  have hL3_S : (C_max + 4) * L₂ ^ 3 ≤ 32 * S_log := by
    have h1 : C_max + 4 ≤ 10 * L₂ := by omega
    have h2 : (C_max + 4) * L₂ ^ 3 ≤ 10 * L₂ ^ 4 := by
      calc (C_max + 4) * L₂ ^ 3 ≤ (10 * L₂) * L₂ ^ 3 := Nat.mul_le_mul_right _ h1
        _ = 10 * L₂ ^ 4 := by ring
    have h3 : 1 ≤ L₂ ^ 10 := Nat.one_le_pow 10 L₂ (by omega)
    have h4 : 10 * L₂ ^ 4 ≤ 32 * (L₂ ^ 4 * L₂ ^ 10) := by
      calc 10 * L₂ ^ 4 ≤ 32 * (L₂ ^ 4 * 1) := by omega
        _ ≤ 32 * (L₂ ^ 4 * L₂ ^ 10) := Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left _ h3)
    rw [hS_eq, show L₂ ^ 14 = L₂ ^ 4 * L₂ ^ 10 by ring]
    exact le_trans h2 h4
  have hKep_ge : 4 ≤ K_ep := by omega
  let Idx := (Finset.range K_ep ×ˢ Finset.range K_ep) ×ˢ (Finset.range L₂ ×ˢ Finset.range L₂)
  let P₁ : List ℕ → Prop := fun cs => ∃ c ∈ cs, C_max + 1 ≤ c
  let P₂ : List ℕ → Prop := fun cs => ¬ SubintervalGood L₂ m_s cs
  let P₃ : List ℕ → Prop := fun cs => whiteCount N t_s L₀ ξ cs < R_stage ∧ R_stage + B_skip ≤ moatSkipCount N t_s L₀ ξ cs
  let PairEv : (ℕ × ℕ) × (ℕ × ℕ) → List ℕ → Prop := fun idx cs =>
    PairBadCond N t_s L₀ m_s C_max S_log L₂ K_ep B ξ idx.1.1 idx.1.2 (2 ^ idx.2.1) (2 ^ idx.2.2) cs
  let P₄ : List ℕ → Prop := fun cs => ∃ idx ∈ Idx, PairEv idx cs
  have himp : ∀ cs, cs.length = m_s → (∀ c ∈ cs, 2 ≤ c) →
      whiteCount N t_s L₀ ξ cs < R_stage → P₁ cs ∨ P₂ cs ∨ P₃ cs ∨ P₄ cs := by
    intro cs hlen h2 hwc
    by_cases hsm : HasSmallJumps C_max cs
    swap
    · left; simp only [HasSmallJumps, not_forall, not_le] at hsm
      rcases hsm with ⟨c, hc, hlt⟩; exact ⟨c, hc, by omega⟩
    by_cases hsg : SubintervalGood L₂ m_s cs
    swap
    · right; left; exact hsg
    by_cases hmt : R_stage + B_skip ≤ moatSkipCount N t_s L₀ ξ cs
    · right; right; left; exact ⟨hwc, hmt⟩
    right; right; right
    have hmoat : moatSkipCount N t_s L₀ ξ cs < R_stage + B_skip := Nat.lt_of_not_ge hmt
    rcases stage_pigeonhole_good_pair hξ hlen h2 hkt hms_eq hk_big (by omega) hC1 hS1
      hwc hmoat hsm hsg K_ep B hKep_eq hB_eq hu_gt hm_thresh hdev_thresh with
      ⟨x, y, hxy, hy_ec, hec_K, hgood⟩
    set g := max 1 (epochGap N t_s L₀ ξ cs x y)
    have hsy_le : epochStartStep N t_s L₀ ξ cs y ≤ m_s := by
      rw [← hlen]; exact (epochStartStep_spec N t_s L₀ ξ cs hy_ec).1
    have hg_pos : 1 ≤ g := Nat.le_max_left _ _
    have hg_ks : g ≤ k_s := by
      dsimp [g, epochGap]
      have h1 : epochStartStep N t_s L₀ ξ cs y - epochEndStep N t_s L₀ ξ cs x ≤ m_s := by omega
      omega
    have hk_lt_2 : k_s < 2 ^ (Nat.log 2 k_s + 1) := Nat.lt_pow_succ_log_self (by decide) k_s
    have hg_lt_2 : g < 2 ^ (Nat.log 2 k_s + 1) := lt_of_le_of_lt hg_ks hk_lt_2
    set b_g := Nat.log 2 g
    have hb_g_le : b_g ≤ Nat.log 2 k_s := Nat.log_mono_right hg_ks
    set a_gap := if g ≤ 2 ^ b_g then b_g else b_g + 1
    have ha_gap_lt : a_gap < L₂ := by dsimp [a_gap]; split_ifs <;> omega
    have hg_le_M : g ≤ 2 ^ a_gap := by
      dsimp [a_gap]
      split_ifs with hle
      · exact hle
      · exact (Nat.lt_pow_succ_log_self (by decide) g).le
    have hM_lt : 2 ^ a_gap = 1 ∨ 2 ^ a_gap < 2 * g := by
      have hpow_le : 2 ^ b_g ≤ g := Nat.pow_log_le_self 2 (by omega)
      dsimp [a_gap]
      split_ifs with hle
      · have heq : 2 ^ b_g = g := le_antisymm hpow_le hle
        rw [heq]
        by_cases hg1 : g = 1
        · left; exact hg1
        · right; omega
      · have hlt : 2 ^ b_g < g := Nat.lt_of_not_ge hle
        right; rw [pow_succ']; omega
    have hbw := epochStartStep_inEpoch_black_and_wall hξ h2 (by rw [hlen]; exact hkt_N) hy_ec
    dsimp only at hbw
    set sy := epochStartStep N t_s L₀ ξ cs y
    have hk_y13 : 13 ≤ N - (t_s + 2 * sy) := by omega
    have hk_yN : N - (t_s + 2 * sy) ≤ N := Nat.sub_le _ _
    have h5wy := black_pointVal2_five_lt_eight_k hk_y13 hk_yN hξ hbw.2.2.2.2.1
    rw [← hbw.2.2.2.2.2.1] at h5wy
    have hwy_lt_2k : epochWidth N t_s L₀ ξ cs y < 2 * k_s := by
      have h1 : N - (t_s + 2 * sy) ≤ k_s := by omega
      omega
    have hwy_lt_2L2 : epochWidth N t_s L₀ ξ cs y < 2 ^ L₂ := by
      calc epochWidth N t_s L₀ ξ cs y < 2 * k_s := hwy_lt_2k
        _ < 2 * 2 ^ (Nat.log 2 k_s + 1) := by omega
        _ = 2 ^ (Nat.log 2 k_s + 2) := by ring
        _ = 2 ^ L₂ := by rw [hL2_eq]
    have hwy_pos : 1 ≤ epochWidth N t_s L₀ ξ cs y := by
      have h1 : 4 * C_max * S_log * g ≤ epochWidth N t_s L₀ ξ cs y := hgood.2.2.2
      have h2 : 1 ≤ 4 * C_max * S_log * g := Nat.mul_pos (Nat.mul_pos (by omega) hS1) hg_pos
      omega
    set a_y := Nat.log 2 (epochWidth N t_s L₀ ξ cs y)
    have ha_y_lt : a_y < L₂ := by
      by_contra hnot
      have h2ge : 2 ^ L₂ ≤ 2 ^ a_y := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_le : 2 ^ a_y ≤ epochWidth N t_s L₀ ξ cs y := Nat.pow_log_le_self 2 (by omega)
      omega
    have hDy_lo : 2 ^ a_y ≤ epochWidth N t_s L₀ ξ cs y := Nat.pow_log_le_self 2 (by omega)
    have hDy_hi : epochWidth N t_s L₀ ξ cs y < 2 * 2 ^ a_y := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (epochWidth N t_s L₀ ξ cs y)
      rw [pow_succ'] at h
      exact h
    have h1_M : 1 ≤ 2 ^ a_gap := Nat.one_le_pow a_gap 2 (by decide)
    have hx_K : x < K_ep := Nat.lt_of_lt_of_le (lt_trans hxy hy_ec) hec_K
    have hy_K : y < K_ep := Nat.lt_of_lt_of_le hy_ec hec_K
    have hmem_idx : ((x, y), (a_gap, a_y)) ∈ Idx :=
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hx_K, Finset.mem_range.mpr hy_K⟩,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha_gap_lt, Finset.mem_range.mpr ha_y_lt⟩⟩
    exact ⟨((x, y), (a_gap, a_y)), hmem_idx,
      hxy, hy_ec, hec_K, hsm, hsg, hgood, h1_M, hg_le_M, hM_lt, hDy_lo, hDy_hi⟩
  have hsum4 := geomPairTupleExpect_add_four_le P₁ P₂ P₃ P₄
    (fun cs => whiteCount N t_s L₀ ξ cs < R_stage) himp
  have hb1 : geomPairTupleExpect m_s (fun cs => if P₁ cs then (1 : ℝ) else 0) ≤
      9 * (m_s : ℝ) * (2 / 3 : ℝ) ^ (C_max + 1) :=
    geomPairTupleExpect_max_jump_tail m_s (C_max + 1)
  have hb2 : geomPairTupleExpect m_s (fun cs => if P₂ cs then (1 : ℝ) else 0) ≤
      2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) := by
    have h0 := geomPairTupleExpect_subinterval_bad_le m_s L₂ (by omega)
    have hc : geomPairTupleExpect m_s (fun cs => if P₂ cs then (1 : ℝ) else 0) =
        geomPairTupleExpect m_s (fun cs => if SubintervalGood L₂ m_s cs then (0 : ℝ) else 1) := by
      refine geomPairTupleExpect_congr_len_real m_s _ _ fun cs _ _ => ?_
      dsimp [P₂]; by_cases h : SubintervalGood L₂ m_s cs <;> simp [h]
    rw [hc]; exact h0
  have hb3 : geomPairTupleExpect m_s (fun cs => if P₃ cs then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ B_skip :=
    geomPairTupleExpect_whiteLt_moat_tail N t_s L₀ m_s R_stage B_skip hkt_N hξ
  have hb4 : geomPairTupleExpect m_s (fun cs => if P₄ cs then (1 : ℝ) else 0) ≤
      (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) := by
    have hu := geomPairTupleExpect_union_finset m_s Idx PairEv
    have hpt : ∀ idx ∈ Idx, geomPairTupleExpect m_s (fun cs => if PairEv idx cs then (1 : ℝ) else 0) ≤
        (6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) := fun idx _ =>
      stage_pair_strip_bound hξ hkt hms_eq hk_big hL2_big hC1 hS64 hB_eq hKep_ge hL_S hL3_S
        idx.1.1 idx.1.2 (2 ^ idx.2.1) (2 ^ idx.2.2)
    have hsum_le : ∑ idx ∈ Idx, geomPairTupleExpect m_s (fun cs => if PairEv idx cs then (1 : ℝ) else 0) ≤
        (Idx.card : ℝ) * ((6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) := by
      calc ∑ idx ∈ Idx, geomPairTupleExpect m_s (fun cs => if PairEv idx cs then (1 : ℝ) else 0)
          ≤ ∑ _idx ∈ Idx, ((6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) :=
            Finset.sum_le_sum hpt
        _ = (Idx.card : ℝ) * ((6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Idx.card : ℝ) = (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 := by
      dsimp [Idx]
      simp only [Finset.card_product, Finset.card_range]
      push_cast; ring
    rw [hcard] at hsum_le
    exact le_trans hu hsum_le
  linarith

end Chunk43b

/-! ## 4b. Multi-Stage Supermartingale Cascade & `syracIterChar_superpoly_decay` -/

private theorem pow_eight_le_two_pow {L : ℕ} (hL : 64 ≤ L) : L ^ 8 ≤ 2 ^ (L - 2) := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ L hL ih =>
    have h12 : 12 * (L + 1) ≤ 13 * L := by omega
    have hpow : (12 * (L + 1)) ^ 8 ≤ (13 * L) ^ 8 := Nat.pow_le_pow_left h12 8
    have h13 : (13 : ℕ) ^ 8 < 2 * 12 ^ 8 := by decide
    have hsub : L + 1 - 2 = (L - 2) + 1 := by omega
    have hstep : 12 ^ 8 * (L + 1) ^ 8 ≤ 12 ^ 8 * 2 ^ (L + 1 - 2) := by
      calc 12 ^ 8 * (L + 1) ^ 8 = (12 * (L + 1)) ^ 8 := by ring
        _ ≤ (13 * L) ^ 8 := hpow
        _ = 13 ^ 8 * L ^ 8 := by ring
        _ ≤ (2 * 12 ^ 8) * L ^ 8 := Nat.mul_le_mul_right _ h13.le
        _ ≤ (2 * 12 ^ 8) * 2 ^ (L - 2) := Nat.mul_le_mul_left _ ih
        _ = 12 ^ 8 * 2 ^ ((L - 2) + 1) := by rw [pow_succ']; ring
        _ = 12 ^ 8 * 2 ^ (L + 1 - 2) := by rw [hsub]
    exact Nat.le_of_mul_le_mul_left hstep (by decide)

private theorem geomPairTupleExpect_append_nonneg_mul (a b : ℕ) (B_F B_G M : ℝ)
    (F : List ℕ → ℝ) (G : List ℕ → List ℕ → ℝ)
    (hF : ∀ cs₁, cs₁.length = a → (∀ c ∈ cs₁, 2 ≤ c) → 0 ≤ F cs₁ ∧ F cs₁ ≤ B_F)
    (hG : ∀ cs₁ cs₂, cs₁.length = a → cs₂.length = b →
      (∀ c ∈ cs₁, 2 ≤ c) → (∀ c ∈ cs₂, 2 ≤ c) → 0 ≤ G cs₁ cs₂ ∧ G cs₁ cs₂ ≤ B_G)
    (hmul : ∀ cs₁, cs₁.length = a → (∀ c ∈ cs₁, 2 ≤ c) →
      geomPairTupleExpect b (fun cs₂ => G cs₁ cs₂) ≤ M)
    (hM0 : 0 ≤ M) :
    geomPairTupleExpect (a + b) (fun cs => F (cs.take a) * G (cs.take a) (cs.drop a)) ≤
      M * geomPairTupleExpect a F := by
  induction a generalizing F G with
  | zero =>
    simp only [zero_add, List.take_zero, List.drop_zero, geomPairTupleExpect]
    have hF0 := hF [] rfl fun _ hc => by simp at hc
    rw [geomPairTupleExpect_mul_const b (F []) (fun cs₂ => G [] cs₂)]
    calc F [] * geomPairTupleExpect b (fun cs₂ => G [] cs₂)
        ≤ F [] * M := mul_le_mul_of_nonneg_left (hmul [] rfl fun _ hc => by simp at hc) hF0.1
      _ = M * F [] := mul_comm _ _
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [geomPairTupleExpect]
    have hB_F : 0 ≤ B_F := by
      have hh := hF (List.replicate (a + 1) 2) (List.length_replicate)
        fun x hx => by simp at hx; omega
      exact le_trans hh.1 hh.2
    have hB_G : 0 ≤ B_G := by
      have hh := hG (List.replicate (a + 1) 2) (List.replicate b 2)
        (List.length_replicate) (List.length_replicate)
        (fun x hx => by simp at hx; omega) (fun x hx => by simp at hx; omega)
      exact le_trans hh.1 hh.2
    have hpt : ∀ c, 2 ≤ c →
        geomPairTupleExpect (a + b) (fun cs =>
          F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1))) ≤
          M * geomPairTupleExpect a (fun cs₁ => F (c :: cs₁)) := by
      intro c hc
      have hcon :
          geomPairTupleExpect (a + b) (fun cs =>
            F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1))) =
          geomPairTupleExpect (a + b) (fun cs =>
            F (c :: cs.take a) * G (c :: cs.take a) (cs.drop a)) := by
        refine geomPairTupleExpect_congr_len_real (a + b) _ _ fun cs _ _ => ?_
        simp [List.take_succ_cons, List.drop_succ_cons]
      rw [hcon]
      exact ih (fun cs₁ => F (c :: cs₁)) (fun cs₁ cs₂ => G (c :: cs₁) cs₂)
        (fun cs₁ hlen h2 => hF (c :: cs₁) (by simp [hlen])
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]))
        (fun cs₁ cs₂ h1 h2 hc1 hc2 => hG (c :: cs₁) cs₂ (by simp [h1]) h2
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact hc1 x hm]) hc2)
        (fun cs₁ hlen h2 => hmul (c :: cs₁) (by simp [hlen])
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]))
    let B : ℝ := max (B_F * B_G) (M * B_F)
    have hmono :
        geomPairExpect (fun c => geomPairTupleExpect (a + b) (fun cs =>
          F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)))) ≤
        geomPairExpect (fun c => M * geomPairTupleExpect a (fun cs₁ => F (c :: cs₁))) := by
      refine geomPairExpect_mono_of_bounded B _ _ ?_ ?_ fun c hc => hpt c hc
      · intro c hc
        have h0 : 0 ≤ geomPairTupleExpect (a + b) (fun cs =>
            F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1))) := by
          refine geomPairTupleExpect_nonneg fun cs hlen h2 => ?_
          have htlen : ((c :: cs).take (a + 1)).length = a + 1 := by simp; omega
          have hdlen : ((c :: cs).drop (a + 1)).length = b := by simp; omega
          have hc2 : ∀ x ∈ c :: cs, 2 ≤ x := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]
          have h1 := hF ((c :: cs).take (a + 1)) htlen fun x hx => hc2 x (List.mem_of_mem_take hx)
          have h2' := hG ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)) htlen hdlen
            (fun x hx => hc2 x (List.mem_of_mem_take hx))
            (fun x hx => hc2 x (List.mem_of_mem_drop hx))
          exact mul_nonneg h1.1 h2'.1
        have h1 : geomPairTupleExpect (a + b) (fun cs =>
            F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1))) ≤ B_F * B_G := by
          refine geomPairTupleExpect_le_const (a + b) (B_F * B_G) (mul_nonneg hB_F hB_G) _ fun cs hlen h2 => ?_
          have htlen : ((c :: cs).take (a + 1)).length = a + 1 := by simp; omega
          have hdlen : ((c :: cs).drop (a + 1)).length = b := by simp; omega
          have hc2 : ∀ x ∈ c :: cs, 2 ≤ x := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]
          have h1' := hF ((c :: cs).take (a + 1)) htlen fun x hx => hc2 x (List.mem_of_mem_take hx)
          have h2' := hG ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)) htlen hdlen
            (fun x hx => hc2 x (List.mem_of_mem_take hx))
            (fun x hx => hc2 x (List.mem_of_mem_drop hx))
          exact ⟨mul_nonneg h1'.1 h2'.1, mul_le_mul h1'.2 h2'.2 h2'.1 hB_F⟩
        exact ⟨h0, le_trans h1 (le_max_left _ _)⟩
      · intro c hc
        have h0 : 0 ≤ geomPairTupleExpect a (fun cs₁ => F (c :: cs₁)) := by
          refine geomPairTupleExpect_nonneg fun cs₁ hlen h2 => ?_
          exact (hF (c :: cs₁) (by simp [hlen])
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm])).1
        have h1 : geomPairTupleExpect a (fun cs₁ => F (c :: cs₁)) ≤ B_F := by
          refine geomPairTupleExpect_le_const a B_F hB_F _ fun cs₁ hlen h2 => ?_
          exact hF (c :: cs₁) (by simp [hlen])
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm])
        exact ⟨mul_nonneg hM0 h0, le_trans (mul_le_mul_of_nonneg_left h1 hM0) (le_max_right _ _)⟩
    exact le_trans hmono (le_of_eq (geomPairExpect_mul_left M _))

private theorem stage_prob_rhs_le_inv_two_pow
    {m_s k_s L₂ R_stage B_skip C_max S_log K_ep P_exp t : ℕ}
    (hms_le : m_s ≤ k_s) (hk_lt : k_s < 2 ^ (Nat.log 2 k_s + 1))
    (hL2_eq : L₂ = Nat.log 2 k_s + 2) (hL2_big : 100000000 ≤ L₂)
    (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_L2 : K_ep ≤ L₂) (ht_B : t ≤ B_skip) (ht4_le : t ^ 4 ≤ L₂)
    (htP : 2 ^ (P_exp + 22) + 3 * R_stage + 30 ≤ t) :
    9 * (m_s : ℝ) * (2 / 3 : ℝ) ^ (C_max + 1) +
        2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) +
        (1 / 2 : ℝ) ^ B_skip +
        (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) ≤
      (1 / 2 : ℝ) ^ (P_exp + 1) := by
  have hk_lt_2L2 : k_s < 2 ^ (L₂ - 1) := by
    have h1 : Nat.log 2 k_s + 1 = L₂ - 1 := by omega
    rw [← h1]; exact hk_lt
  have hms_lt : (m_s : ℝ) ≤ (2 : ℝ) ^ L₂ := by
    have h2 : 2 ^ (L₂ - 1) ≤ 2 ^ L₂ := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast le_trans hms_le (le_trans hk_lt_2L2.le h2)
  have hPL2 : P_exp + 22 ≤ L₂ := by
    have h1 : P_exp + 22 < 2 ^ (P_exp + 22) := Nat.lt_two_pow_self
    have h2 : t ≤ L₂ := le_trans (Nat.le_self_pow (by decide) t) ht4_le
    omega
  have ht1_bd : 9 * (m_s : ℝ) * (2 / 3 : ℝ) ^ (C_max + 1) ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have h23 : (2 / 3 : ℝ) ^ (8 * L₂ + 1) ≤ (1 / 2 : ℝ) ^ (4 * L₂) := by
      calc (2 / 3 : ℝ) ^ (8 * L₂ + 1) ≤ (2 / 3 : ℝ) ^ (8 * L₂) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = ((2 / 3 : ℝ) ^ 2) ^ (4 * L₂) := by rw [← pow_mul]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) ^ (4 * L₂) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) (4 * L₂)
    have hm16 : 9 * (m_s : ℝ) ≤ (2 : ℝ) ^ (L₂ + 4) := by
      calc 9 * (m_s : ℝ) ≤ 9 * (2 : ℝ) ^ L₂ := mul_le_mul_of_nonneg_left hms_lt (by norm_num)
        _ ≤ 16 * (2 : ℝ) ^ L₂ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (L₂ + 4) := by rw [pow_add]; norm_num; ring
    have hexp_gap : P_exp + 3 ≤ 3 * L₂ - 4 := by omega
    have h4eq : 4 * L₂ = (L₂ + 4) + (3 * L₂ - 4) := by omega
    have hbd1 : (2 : ℝ) ^ (L₂ + 4) * (1 / 2 : ℝ) ^ (4 * L₂) = (1 / 2 : ℝ) ^ (3 * L₂ - 4) := by
      have hcancel : (2 : ℝ) ^ (L₂ + 4) * (1 / 2 : ℝ) ^ (L₂ + 4) = 1 := by
        rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (L₂ + 4) * (1 / 2 : ℝ) ^ (4 * L₂)
          = (2 : ℝ) ^ (L₂ + 4) * ((1 / 2 : ℝ) ^ (L₂ + 4) * (1 / 2 : ℝ) ^ (3 * L₂ - 4)) := by
            rw [h4eq, pow_add]; ring
        _ = ((2 : ℝ) ^ (L₂ + 4) * (1 / 2 : ℝ) ^ (L₂ + 4)) * (1 / 2 : ℝ) ^ (3 * L₂ - 4) := by ring
        _ = (1 / 2 : ℝ) ^ (3 * L₂ - 4) := by rw [hcancel, one_mul]
    calc 9 * (m_s : ℝ) * (2 / 3 : ℝ) ^ (C_max + 1)
        ≤ (2 : ℝ) ^ (L₂ + 4) * (1 / 2 : ℝ) ^ (4 * L₂) := by
          exact mul_le_mul hm16 (by simpa [hC_eq] using h23) (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ (3 * L₂ - 4) := hbd1
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 3) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_gap
  have ht2_bd : 2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have hm2 : 2 * (m_s : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * L₂ + 1) := by
      have hsq : (m_s : ℝ) ^ 2 ≤ ((2 : ℝ) ^ L₂) ^ 2 := pow_le_pow_left₀ (by positivity) hms_lt 2
      calc 2 * (m_s : ℝ) ^ 2 ≤ 2 * ((2 : ℝ) ^ L₂) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 2 * (2 : ℝ) ^ (2 * L₂) := by rw [← pow_mul, mul_comm L₂ 2]
        _ = (2 : ℝ) ^ (2 * L₂ + 1) := by rw [pow_succ']
    have hL2_exp : 4 * (L₂ : ℝ) ≤ (L₂ : ℝ) ^ 2 / 800 := by
      have h3200 : (3200 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast (by omega : 3200 ≤ L₂)
      have hL0 : (0 : ℝ) ≤ (L₂ : ℝ) := by positivity
      nlinarith
    have hexp_2 : Real.exp (-((L₂ : ℝ) ^ 2) / 800) ≤ (1 / 2 : ℝ) ^ (4 * L₂) := by
      have h2exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hm1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) h2exp
      calc Real.exp (-((L₂ : ℝ) ^ 2) / 800)
          ≤ Real.exp (-(4 * (L₂ : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (((4 * L₂ : ℕ) : ℝ) * (-1)) := by push_cast; ring_nf
        _ = (Real.exp (-1)) ^ (4 * L₂) := Real.exp_nat_mul (-1) (4 * L₂)
        _ ≤ (1 / 2 : ℝ) ^ (4 * L₂) := pow_le_pow_left₀ (Real.exp_pos (-1)).le hm1 (4 * L₂)
    have hexp_gap : P_exp + 3 ≤ 2 * L₂ - 1 := by omega
    have h4eq : 4 * L₂ = (2 * L₂ + 1) + (2 * L₂ - 1) := by omega
    have hbd1 : (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (4 * L₂) = (1 / 2 : ℝ) ^ (2 * L₂ - 1) := by
      have hcancel : (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (2 * L₂ + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (4 * L₂)
          = (2 : ℝ) ^ (2 * L₂ + 1) * ((1 / 2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (2 * L₂ - 1)) := by
            rw [h4eq, pow_add]; ring
        _ = ((2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (2 * L₂ + 1)) * (1 / 2 : ℝ) ^ (2 * L₂ - 1) := by ring
        _ = (1 / 2 : ℝ) ^ (2 * L₂ - 1) := by rw [hcancel, one_mul]
    calc 2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800)
        ≤ (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (4 * L₂) :=
          mul_le_mul hm2 hexp_2 (Real.exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) ^ (2 * L₂ - 1) := hbd1
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 3) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_gap
  have ht3_bd : (1 / 2 : ℝ) ^ B_skip ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have hPB : P_exp + 3 ≤ B_skip := by
      have h1 : P_exp + 3 < 2 ^ (P_exp + 22) := lt_trans (by omega) (Nat.lt_two_pow_self (n := P_exp + 22))
      omega
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hPB
  have ht4_bd :
      (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) ≤
        (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have hL2_r : (0 : ℝ) < L₂ := Nat.cast_pos.mpr (by omega)
    have hKep_r : (K_ep : ℝ) ≤ 2 * (L₂ : ℝ) := by
      exact_mod_cast le_trans hKep_L2 (by omega)
    have hnum : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ))) ≤
        192000 * (L₂ : ℝ) ^ 6 := by
      have hsq : (K_ep : ℝ) ^ 2 ≤ (2 * (L₂ : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hKep_r 2
      have hC_r : (C_max : ℝ) = 8 * (L₂ : ℝ) := by rw [hC_eq]; push_cast; ring
      calc (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)))
          ≤ (2 * (L₂ : ℝ)) ^ 2 * (L₂ : ℝ) ^ 2 * ((6000 : ℝ) * ((L₂ : ℝ) * (8 * (L₂ : ℝ)))) := by
            rw [hC_r]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hsq (by positivity)) le_rfl
              (by positivity) (by positivity)
        _ = 192000 * (L₂ : ℝ) ^ 6 := by ring
    have hS_r : (S_log : ℝ) = (L₂ : ℝ) ^ 14 := by rw [hS_eq]; push_cast; ring
    have hdiv : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) ≤
        192000 / (L₂ : ℝ) ^ 8 := by
      rw [show (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) =
          ((K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((6000 : ℝ) * ((L₂ : ℝ) * (C_max : ℝ)))) / (S_log : ℝ) by ring]
      rw [hS_r, div_le_div_iff₀ (pow_pos hL2_r 14) (pow_pos hL2_r 8)]
      calc _ ≤ (192000 * (L₂ : ℝ) ^ 6) * (L₂ : ℝ) ^ 8 :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = 192000 * (L₂ : ℝ) ^ 14 := by ring
    have h2pow_L : (192000 : ℝ) * (2 : ℝ) ^ (P_exp + 3) ≤ (L₂ : ℝ) ^ 8 := by
      have h1 : 192000 * 2 ^ (P_exp + 3) ≤ 2 ^ (P_exp + 22) := by
        have h19 : 192000 ≤ 2 ^ 19 := by decide
        calc 192000 * 2 ^ (P_exp + 3) ≤ 2 ^ 19 * 2 ^ (P_exp + 3) :=
              Nat.mul_le_mul_right _ h19
          _ = 2 ^ (P_exp + 22) := by rw [← pow_add]; congr 1; omega
      have h2 : 2 ^ (P_exp + 22) ≤ L₂ := by
        have ha : 2 ^ (P_exp + 22) ≤ t := by omega
        exact le_trans ha (le_trans (Nat.le_self_pow (by decide) t) ht4_le)
      have h3 : L₂ ≤ L₂ ^ 8 := Nat.le_self_pow (by decide) L₂
      exact_mod_cast le_trans h1 (le_trans h2 h3)
    have hdiv2 : 192000 / (L₂ : ℝ) ^ 8 ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
      have hcancel : (2 : ℝ) ^ (P_exp + 3) * (1 / 2 : ℝ) ^ (P_exp + 3) = 1 := by
        rw [← mul_pow]; norm_num
      rw [div_le_iff₀ (pow_pos hL2_r 8)]
      calc (192000 : ℝ) = 192000 * ((2 : ℝ) ^ (P_exp + 3) * (1 / 2 : ℝ) ^ (P_exp + 3)) := by
            rw [hcancel, mul_one]
        _ = (192000 * (2 : ℝ) ^ (P_exp + 3)) * (1 / 2 : ℝ) ^ (P_exp + 3) := by ring
        _ ≤ (L₂ : ℝ) ^ 8 * (1 / 2 : ℝ) ^ (P_exp + 3) :=
            mul_le_mul_of_nonneg_right h2pow_L (by positivity)
        _ = (1 / 2 : ℝ) ^ (P_exp + 3) * (L₂ : ℝ) ^ 8 := by ring
    exact le_trans hdiv hdiv2
  have hsum_4 :
      4 * ((1 / 2 : ℝ) ^ (P_exp + 3)) = (1 / 2 : ℝ) ^ (P_exp + 1) := by
    rw [show P_exp + 3 = (P_exp + 1) + 2 by omega, pow_add]; norm_num; ring
  linarith

theorem stage_whiteCount_le_inv_two_pow
    {N t_s L₀ m_s k_s R_stage P_exp : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200)
    (hR1 : 1 ≤ R_stage)
    (ht_req : max 100 (2 ^ (P_exp + 22) + 3 * R_stage + 30) ≤
      Nat.sqrt (Nat.sqrt (Nat.log 2 k_s + 2))) :
    geomPairTupleExpect m_s
        (fun cs => if whiteCount N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ (P_exp + 1) := by
  let L₂ : ℕ := Nat.log 2 k_s + 2
  let t : ℕ := Nat.sqrt (Nat.sqrt L₂)
  let B_skip : ℕ := Nat.sqrt L₂
  let C_max : ℕ := 8 * L₂
  let S_log : ℕ := L₂ ^ 14
  let K_ep : ℕ := 2 + 3 * R_stage + B_skip
  let B : ℕ := 8 * K_ep * C_max * S_log
  let u_star : ℕ := 10 * t
  have ht100 : 100 ≤ t := le_trans (le_max_left _ _) ht_req
  have htP : 2 ^ (P_exp + 22) + 3 * R_stage + 30 ≤ t := le_trans (le_max_right _ _) ht_req
  have ht2_le : t ^ 2 ≤ B_skip := by simpa [t, B_skip, sq] using Nat.sqrt_le (Nat.sqrt L₂)
  have hBskip_le : B_skip ^ 2 ≤ L₂ := by simpa [B_skip, sq] using Nat.sqrt_le L₂
  have ht4_le : t ^ 4 ≤ L₂ := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ ≤ B_skip ^ 2 := Nat.pow_le_pow_left ht2_le 2
      _ ≤ L₂ := hBskip_le
  have hL2_100 : 100000000 ≤ L₂ := by
    have h1 : 100 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht100 4
    omega
  have hk_ne : k_s ≠ 0 := by
    intro hk0; subst hk0; simp [L₂] at hL2_100
  have h2pow_k : 2 ^ (L₂ - 2) ≤ k_s := by
    change 2 ^ (Nat.log 2 k_s) ≤ k_s
    exact Nat.pow_log_le_self 2 hk_ne
  have hpow8 : L₂ ^ 8 ≤ 2 ^ (L₂ - 2) := pow_eight_le_two_pow (by omega)
  have hpow8_k : L₂ ^ 8 ≤ k_s := le_trans hpow8 h2pow_k
  have hk_big : 20000 ≤ k_s := by
    have h1 : 100 ^ 8 ≤ L₂ ^ 8 := Nat.pow_le_pow_left (by omega) 8
    omega
  have hL2_hi : L₂ ≤ 16 * t ^ 4 := by
    have hlt1 : B_skip < (t + 1) ^ 2 := by simpa [t, B_skip, sq] using Nat.lt_succ_sqrt (Nat.sqrt L₂)
    have hlt2 : L₂ < (B_skip + 1) ^ 2 := by simpa [B_skip, sq] using Nat.lt_succ_sqrt L₂
    have h2t : t + 1 ≤ 2 * t := by omega
    have hbt : B_skip + 1 ≤ (2 * t) ^ 2 := le_trans hlt1 (Nat.pow_le_pow_left h2t 2)
    have hL : L₂ ≤ ((2 * t) ^ 2) ^ 2 := le_trans hlt2.le (Nat.pow_le_pow_left hbt 2)
    linarith [show ((2 * t) ^ 2) ^ 2 = 16 * t ^ 4 by ring]
  have hL2_t8 : L₂ ≤ t ^ 8 := by
    have h16 : 16 ≤ t ^ 4 := by
      have h1 : 2 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
    calc L₂ ≤ 16 * t ^ 4 := hL2_hi
      _ ≤ t ^ 4 * t ^ 4 := Nat.mul_le_mul_right _ h16
      _ = t ^ 8 := by ring
  have hBskip_4t2 : B_skip ≤ 4 * t ^ 2 := by
    have hlt1 : B_skip < (t + 1) ^ 2 := by simpa [t, B_skip, sq] using Nat.lt_succ_sqrt (Nat.sqrt L₂)
    have h2t : t + 1 ≤ 2 * t := by omega
    have hsq : (t + 1) ^ 2 ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left h2t 2
    have : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
    omega
  have hKep_5t2 : K_ep ≤ 5 * t ^ 2 := by
    have hpow22 : 2 ≤ 2 ^ (P_exp + 22) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have h3R : 2 + 3 * R_stage ≤ t := by omega
    have htt2 : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
    change 2 + 3 * R_stage + B_skip ≤ 5 * t ^ 2
    omega
  have hu_gt : 16 * K_ep < u_star ^ 2 := by
    have hu2 : u_star ^ 2 = 100 * t ^ 2 := by dsimp [u_star]; ring
    have h1 : 1 ≤ t ^ 2 := by nlinarith
    omega
  have hKep_L2 : K_ep ≤ L₂ := by
    have : 5 * t ^ 2 ≤ t ^ 4 := by nlinarith
    omega
  have hB_le : B ≤ t ^ 136 := by
    have hB1 : B ≤ 64 * L₂ ^ 16 := by
      dsimp [B, C_max, S_log]
      calc 8 * K_ep * (8 * L₂) * L₂ ^ 14
          = 64 * K_ep * L₂ ^ 15 := by ring
        _ ≤ 64 * L₂ * L₂ ^ 15 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hKep_L2)
        _ = 64 * L₂ ^ 16 := by ring
    have hB2 : 64 * L₂ ^ 16 ≤ L₂ ^ 17 := by
      calc 64 * L₂ ^ 16 ≤ L₂ * L₂ ^ 16 := Nat.mul_le_mul_right _ (by omega)
        _ = L₂ ^ 17 := by ring
    have hB3 : L₂ ^ 17 ≤ (t ^ 8) ^ 17 := Nat.pow_le_pow_left hL2_t8 17
    calc B ≤ L₂ ^ 17 := le_trans hB1 hB2
      _ ≤ (t ^ 8) ^ 17 := hB3
      _ = t ^ 136 := by ring
  have hB1 : 1 ≤ B := by
    have hK1 : 1 ≤ K_ep := by omega
    have hC1 : 1 ≤ C_max := by omega
    have hS1 : 1 ≤ S_log := Nat.one_le_pow 14 L₂ (by omega)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK1) hC1) hS1
  have hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200 := by
    have htree : treeThresh B u_star ^ 2 ≤ t ^ (2992 * t) := by
      dsimp [treeThresh, u_star]
      have h1 : B ^ (10 * t + 1) ≤ B ^ (11 * t) :=
        Nat.pow_le_pow_right hB1 (by omega)
      calc (B ^ (10 * t + 1)) ^ 2 ≤ (B ^ (11 * t)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = B ^ (22 * t) := by ring
        _ ≤ (t ^ 136) ^ (22 * t) := Nat.pow_le_pow_left hB_le (22 * t)
        _ = t ^ (2992 * t) := by ring
    have hKep_t3 : K_ep ≤ t ^ 3 := by
      calc K_ep ≤ 5 * t ^ 2 := hKep_5t2
        _ ≤ t * t ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = t ^ 3 := by ring
    have hprod_le : K_ep * (treeThresh B u_star ^ 2 + 1) ≤ t ^ (3000 * t) := by
      have h1 : 1 ≤ t ^ (2992 * t) := Nat.one_le_pow _ t (by omega)
      have h2 : treeThresh B u_star ^ 2 + 1 ≤ 2 * t ^ (2992 * t) := by omega
      have h3 : 2 * t ^ (2992 * t) ≤ t * t ^ (2992 * t) := Nat.mul_le_mul_right _ (by omega)
      calc K_ep * (treeThresh B u_star ^ 2 + 1)
          ≤ t ^ 3 * (t * t ^ (2992 * t)) := Nat.mul_le_mul hKep_t3 (le_trans h2 h3)
        _ = t ^ (2992 * t + 4) := by ring
        _ ≤ t ^ (3000 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have ht_2pow : t ≤ 2 ^ t := (Nat.lt_two_pow_self (n := t)).le
    have hpow_2 : t ^ (3000 * t) ≤ 2 ^ (3000 * t ^ 2) := by
      calc t ^ (3000 * t) ≤ (2 ^ t) ^ (3000 * t) := Nat.pow_le_pow_left ht_2pow (3000 * t)
        _ = 2 ^ (3000 * t ^ 2) := by ring
    have hexp_le : 3000 * t ^ 2 + 20 ≤ L₂ - 2 := by
      have h1 : 3000 * t ^ 2 + 22 ≤ t ^ 4 := by nlinarith
      omega
    have h2pow_mul : 2 ^ 20 * 2 ^ (3000 * t ^ 2) ≤ k_s := by
      rw [← pow_add, show 20 + 3000 * t ^ 2 = 3000 * t ^ 2 + 20 by omega]
      exact le_trans (Nat.pow_le_pow_right (by decide) hexp_le) h2pow_k
    have hmul_k : 2 ^ 20 * (K_ep * (treeThresh B u_star ^ 2 + 1)) ≤ k_s :=
      le_trans (Nat.mul_le_mul_left _ (le_trans hprod_le hpow_2)) h2pow_mul
    omega
  have hdev_thresh :
      (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100 := by
    have hsq_nat : 200 * (Nat.sqrt m_s * L₂) ≤ k_s := by
      have hm_le_k : m_s ≤ k_s := by omega
      have hms_sq : (Nat.sqrt m_s) ^ 2 ≤ k_s := le_trans (by simpa [sq] using Nat.sqrt_le m_s) hm_le_k
      have h4L2 : 40000 * L₂ ^ 2 ≤ k_s := by
        have h1 : 40000 * L₂ ^ 2 ≤ L₂ ^ 8 := by
          have hL40 : 40000 ≤ L₂ ^ 6 := by
            have ha : 100 ^ 6 ≤ L₂ ^ 6 := Nat.pow_le_pow_left (by omega) 6
            omega
          calc 40000 * L₂ ^ 2 ≤ L₂ ^ 6 * L₂ ^ 2 := Nat.mul_le_mul_right _ hL40
            _ = L₂ ^ 8 := by ring
        exact le_trans h1 hpow8_k
      have hsq : (200 * (Nat.sqrt m_s * L₂)) ^ 2 ≤ k_s ^ 2 := by
        calc (200 * (Nat.sqrt m_s * L₂)) ^ 2
            = (Nat.sqrt m_s) ^ 2 * (40000 * L₂ ^ 2) := by ring
          _ ≤ k_s * k_s := Nat.mul_le_mul hms_sq h4L2
          _ = k_s ^ 2 := by ring
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
    have hc_nat : 200 * ((C_max + 4) * L₂ ^ 3) ≤ k_s := by
      have h1 : 200 * ((C_max + 4) * L₂ ^ 3) ≤ 2400 * L₂ ^ 4 := by
        have hC : C_max + 4 ≤ 12 * L₂ := by dsimp [C_max]; omega
        calc 200 * ((C_max + 4) * L₂ ^ 3) ≤ 200 * ((12 * L₂) * L₂ ^ 3) :=
              Nat.mul_le_mul_left 200 (Nat.mul_le_mul_right _ hC)
          _ = 2400 * L₂ ^ 4 := by ring
      have h2 : 2400 * L₂ ^ 4 ≤ L₂ ^ 8 := by
        have ha : 2400 ≤ L₂ ^ 4 := by
          have hb : 100 ^ 4 ≤ L₂ ^ 4 := Nat.pow_le_pow_left (by omega) 4
          omega
        calc 2400 * L₂ ^ 4 ≤ L₂ ^ 4 * L₂ ^ 4 := Nat.mul_le_mul_right _ ha
          _ = L₂ ^ 8 := by ring
      exact le_trans (le_trans h1 h2) hpow8_k
    have hsq_r : (200 : ℝ) * ((Nat.sqrt m_s : ℝ) * (L₂ : ℝ)) ≤ (k_s : ℝ) := by exact_mod_cast hsq_nat
    have hc_r : (200 : ℝ) * ((C_max + 4 : ℝ) * (L₂ : ℝ) ^ 3) ≤ (k_s : ℝ) := by exact_mod_cast hc_nat
    linarith
  have hmain := stage_whiteCount_prob_bound (L₀ := L₀) hξ hkt hms_eq hk_big hR1
    (Nat.sqrt_pos.mpr (by omega)) rfl (by omega) rfl rfl rfl rfl hu_gt hm_thresh hdev_thresh
  have hlt_log : k_s < 2 ^ (Nat.log 2 k_s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k_s
  have ht_B : t ≤ B_skip := le_trans (Nat.le_self_pow (by decide) t) ht2_le
  have hrhs := stage_prob_rhs_le_inv_two_pow (m_s := m_s) (k_s := k_s) (L₂ := L₂)
    (R_stage := R_stage) (B_skip := B_skip) (C_max := C_max)
    (S_log := S_log) (K_ep := K_ep) (P_exp := P_exp) (t := t)
    (by omega) hlt_log rfl hL2_100 rfl rfl hKep_L2 ht_B ht4_le htP
  exact le_trans hmain hrhs

def stageK (N : ℕ) : ℕ → ℕ
  | 0 => N
  | s + 1 => stageK N s - 2 * ((99 * stageK N s) / 200)

def stageM (N s : ℕ) : ℕ := (99 * stageK N s) / 200

def stageT (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => stageT N s + 2 * stageM N s

def stageSumM (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => stageSumM N s + stageM N s

private theorem stageT_eq_two_mul_stageSumM (N s : ℕ) :
    stageT N s = 2 * stageSumM N s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [stageT, stageSumM]
    omega

private theorem stageT_add_stageK (N s : ℕ) :
    stageT N s + stageK N s = N := by
  induction s with
  | zero => simp [stageT, stageK]
  | succ s ih =>
    simp only [stageT, stageK, stageM]
    have h2m : 2 * ((99 * stageK N s) / 200) ≤ stageK N s := by omega
    omega

private theorem N_le_hundred_pow_mul_stageK (N s : ℕ) :
    N ≤ 100 ^ s * stageK N s := by
  induction s with
  | zero => simp [stageK]
  | succ s ih =>
    have hstep : stageK N s ≤ 100 * stageK N (s + 1) := by
      simp only [stageK]
      have hdiv : 2 * ((99 * stageK N s) / 200) ≤ (99 * stageK N s) / 100 := by omega
      have h100 : 100 * (2 * ((99 * stageK N s) / 200)) ≤ 99 * stageK N s := by omega
      omega
    calc N ≤ 100 ^ s * stageK N s := ih
      _ ≤ 100 ^ s * (100 * stageK N (s + 1)) := Nat.mul_le_mul_left _ hstep
      _ = 100 ^ (s + 1) * stageK N (s + 1) := by ring

def stageFactor (N s L : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) (cs_s : List ℕ) : ℝ :=
  if whiteCount N (stageT N s) L ξ cs_s < R_stage then W else 1 / 2

def stageProd (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) : ℕ → List ℕ → ℝ
  | 0, _ => 1
  | s + 1, cs =>
      stageProd N ξ R_stage W s (cs.take (stageSumM N s)) *
        stageFactor N s ((cs.take (stageSumM N s)).sum) ξ R_stage W (cs.drop (stageSumM N s))

def stageGoodCount (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | s + 1, cs =>
      stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) +
        (if R_stage ≤ whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
            (cs.drop (stageSumM N s)) then 1 else 0)

private theorem whiteCount_take_le (n t L : ℕ) (ξ : ZMod (3 ^ n)) (k : ℕ) (cs : List ℕ) :
    whiteCount n t L ξ (cs.take k) ≤ whiteCount n t L ξ cs := by
  conv_rhs => rw [← List.take_append_drop k cs]
  rw [whiteCount_append]
  omega

private theorem stageGoodCount_le (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage s : ℕ) (cs : List ℕ) :
    stageGoodCount N ξ R_stage s cs ≤ s := by
  induction s generalizing cs with
  | zero => exact le_rfl
  | succ s ih =>
    simp only [stageGoodCount]
    have h1 := ih (cs.take (stageSumM N s))
    split_ifs <;> omega

private theorem stageGoodCount_mul_R_le_whiteCount (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage s : ℕ)
    (cs : List ℕ) (hlen : stageSumM N s ≤ cs.length) :
    stageGoodCount N ξ R_stage s cs * R_stage ≤ whiteCount N 0 0 ξ cs := by
  induction s generalizing cs with
  | zero => simp [stageGoodCount]
  | succ s ih =>
    have hsm_le : stageSumM N s ≤ stageSumM N (s + 1) := by simp [stageSumM]
    have hs_len : stageSumM N s ≤ (cs.take (stageSumM N s)).length := by simp; omega
    have ih' := ih (cs.take (stageSumM N s)) hs_len
    have htake_take : (cs.take (stageSumM N s)).take (stageSumM N s) = cs.take (stageSumM N s) :=
      List.take_of_length_le (by simp)
    have hp_len : (cs.take (stageSumM N s)).length = stageSumM N s := by simp; omega
    have hsplit : whiteCount N 0 0 ξ cs =
        whiteCount N 0 0 ξ (cs.take (stageSumM N s)) +
          whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ (cs.drop (stageSumM N s)) := by
      conv_lhs => rw [← List.take_append_drop (stageSumM N s) cs]
      rw [whiteCount_append, hp_len, zero_add, zero_add, stageT_eq_two_mul_stageSumM]
    rw [hsplit]
    simp only [stageGoodCount]
    split_ifs with hR
    · calc (stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) + 1) * R_stage
          = stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) * R_stage + R_stage := by ring
        _ ≤ whiteCount N 0 0 ξ (cs.take (stageSumM N s)) +
              whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ (cs.drop (stageSumM N s)) :=
            Nat.add_le_add ih' hR
    · calc (stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) + 0) * R_stage
          = stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) * R_stage := by ring
        _ ≤ whiteCount N 0 0 ξ (cs.take (stageSumM N s)) +
              whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ (cs.drop (stageSumM N s)) :=
            le_trans ih' (Nat.le_add_right _ _)

private theorem stageProd_eq_pow (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) (s : ℕ)
    (cs : List ℕ) :
    stageProd N ξ R_stage W s cs =
      W ^ (s - stageGoodCount N ξ R_stage s cs) *
        (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs) := by
  induction s generalizing cs with
  | zero => simp [stageProd, stageGoodCount]
  | succ s ih =>
    simp only [stageProd, stageGoodCount, stageFactor]
    rw [ih (cs.take (stageSumM N s))]
    set g := stageGoodCount N ξ R_stage s (cs.take (stageSumM N s))
    have hg_le : g ≤ s := stageGoodCount_le N ξ R_stage s (cs.take (stageSumM N s))
    by_cases hR : R_stage ≤ whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
        (cs.drop (stageSumM N s))
    · have hnot : ¬ whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
          (cs.drop (stageSumM N s)) < R_stage := by omega
      simp only [hR, hnot, ↓reduceIte]
      rw [show (s + 1) - (g + 1) = s - g by omega, pow_succ]
      ring
    · have hlt : whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
          (cs.drop (stageSumM N s)) < R_stage := by omega
      simp only [hR, hlt, ↓reduceIte, add_zero]
      rw [show (s + 1) - g = (s - g) + 1 by omega, pow_succ]
      ring

private theorem stageProd_bounds (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) (hW1 : 1 ≤ W)
    (s : ℕ) (cs : List ℕ) :
    0 ≤ stageProd N ξ R_stage W s cs ∧ stageProd N ξ R_stage W s cs ≤ W ^ s := by
  rw [stageProd_eq_pow]
  have h1 : 0 ≤ W ^ (s - stageGoodCount N ξ R_stage s cs) := pow_nonneg (by linarith) _
  have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs) := by positivity
  refine ⟨mul_nonneg h1 h2, ?_⟩
  have ha : W ^ (s - stageGoodCount N ξ R_stage s cs) ≤ W ^ s :=
    pow_le_pow_right₀ hW1 (Nat.sub_le s _)
  have hb : (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  calc W ^ (s - stageGoodCount N ξ R_stage s cs) * (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs)
      ≤ W ^ s * 1 := mul_le_mul ha hb h2 (pow_nonneg (by linarith) s)
    _ = W ^ s := mul_one _

private theorem stageProd_expect_le_one
    {N R_stage P_exp q : ℕ} {ξ : ZMod (3 ^ N)} (hN1 : 1 ≤ N) (hξ : ¬ 3 ∣ ξ.val)
    (hR1 : 1 ≤ R_stage)
    (hq : ∀ s < q, max 100 (2 ^ (P_exp + 22) + 3 * R_stage + 30) ≤
      Nat.sqrt (Nat.sqrt (Nat.log 2 (stageK N s) + 2))) :
    geomPairTupleExpect (stageSumM N q) (stageProd N ξ R_stage ((2 : ℝ) ^ P_exp) q) ≤ 1 := by
  let W : ℝ := (2 : ℝ) ^ P_exp
  have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
  induction q with
  | zero =>
    simp only [stageSumM, stageProd, geomPairTupleExpect]
    exact le_rfl
  | succ q ih =>
    have hq' : ∀ s < q, max 100 (2 ^ (P_exp + 22) + 3 * R_stage + 30) ≤
        Nat.sqrt (Nat.sqrt (Nat.log 2 (stageK N s) + 2)) :=
      fun s hs => hq s (Nat.lt_succ_of_lt hs)
    have ih' := ih hq'
    have hlast := hq q (Nat.lt_succ_self q)
    simp only [stageSumM]
    have heq :
        geomPairTupleExpect (stageSumM N q + stageM N q) (stageProd N ξ R_stage W (q + 1)) =
          geomPairTupleExpect (stageSumM N q + stageM N q) (fun cs =>
            stageProd N ξ R_stage W q (cs.take (stageSumM N q)) *
              stageFactor N q ((cs.take (stageSumM N q)).sum) ξ R_stage W
                (cs.drop (stageSumM N q))) := rfl
    rw [heq]
    have happ := geomPairTupleExpect_append_nonneg_mul (stageSumM N q) (stageM N q)
      (W ^ q) W 1 (stageProd N ξ R_stage W q)
      (fun cs₁ cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂)
      (fun cs₁ _ _ => stageProd_bounds N ξ R_stage W hW1 q cs₁)
      (fun cs₁ cs₂ _ _ _ _ => by
        dsimp only [stageFactor]
        split_ifs <;> constructor <;> linarith)
      (fun cs₁ _ _ => by
        have hwhite_shift : ∀ cs₂ : List ℕ,
            whiteCount N (stageT N q) cs₁.sum ξ cs₂ =
              whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ := fun cs₂ => by
          simpa using whiteCount_shift_L N (stageT N q) cs₁.sum 0 ξ cs₂
        have hξ' : ¬ 3 ∣ (ξ * (halfMod3Pow N) ^ cs₁.sum).val :=
          not_three_dvd_mul_halfMod3Pow hN1 hξ
        have hst := stage_whiteCount_le_inv_two_pow (L₀ := 0) hξ'
          (stageT_add_stageK N q) rfl hR1 hlast
        have hrewrite :
            geomPairTupleExpect (stageM N q) (fun cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂) =
              1 / 2 + (W - 1 / 2) * geomPairTupleExpect (stageM N q) (fun cs₂ =>
                if whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage
                then (1 : ℝ) else 0) := by
          have hcon :
              geomPairTupleExpect (stageM N q) (fun cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂) =
                geomPairTupleExpect (stageM N q) (fun cs₂ =>
                  1 / 2 + (W - 1 / 2) * (if whiteCount N (stageT N q) 0
                    (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage then (1 : ℝ) else 0)) := by
            refine geomPairTupleExpect_congr_len_real (stageM N q) _ _ fun cs₂ _ _ => ?_
            dsimp only [stageFactor]
            rw [hwhite_shift cs₂]
            split_ifs <;> ring
          rw [hcon]
          have hadd := geomPairTupleExpect_add_of_bounded (stageM N q) W
            (fun _ => (1 / 2 : ℝ))
            (fun cs₂ => (W - 1 / 2) * (if whiteCount N (stageT N q) 0
              (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage then (1 : ℝ) else 0))
            (fun _ _ _ => ⟨by norm_num, by linarith⟩)
            (fun _ _ _ => by split_ifs <;> constructor <;> linarith)
          have hconst_half :
              geomPairTupleExpect (stageM N q) (fun _ => (1 / 2 : ℝ)) = 1 / 2 := by
            rw [show (fun _ : List ℕ => (1 / 2 : ℝ)) = fun _ => (1 / 2 : ℝ) * 1 by funext _; ring,
              geomPairTupleExpect_mul_const, geomPairTupleExpect_const_one', mul_one]
          rw [hadd, hconst_half, geomPairTupleExpect_mul_const]
        rw [hrewrite]
        have hW_sub : 0 ≤ W - 1 / 2 := by linarith
        have hmul_le :
            (W - 1 / 2) * geomPairTupleExpect (stageM N q) (fun cs₂ =>
              if whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage
              then (1 : ℝ) else 0) ≤ (W - 1 / 2) * (1 / 2 : ℝ) ^ (P_exp + 1) :=
          mul_le_mul_of_nonneg_left hst hW_sub
        have hW_half : (W - 1 / 2) * (1 / 2 : ℝ) ^ (P_exp + 1) ≤ 1 / 2 := by
          have hW_eq : W * (1 / 2 : ℝ) ^ (P_exp + 1) = 1 / 2 := by
            dsimp [W]
            rw [pow_succ, ← mul_assoc, ← mul_pow]
            norm_num
          nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (P_exp + 1) by positivity]
        linarith)
      (by norm_num)
    exact le_trans happ (by linarith)

private theorem stage_nat_exponent_ineq {A P_exp q g E_low : ℕ}
    (hP : P_exp = 32 * A + 32)
    (hE : E_low ≤ 16 * A * (q + 1)) (h4g : 4 * g ≤ q) (hq : 4 ≤ q) :
    E_low + g ≤ P_exp * (q - g) := by
  have hg_lt : g ≤ q + 1 := by omega
  have h2qm : q + 1 ≤ 2 * (q - g) := by omega
  have h1 : E_low + g ≤ (16 * A + 1) * (q + 1) := by nlinarith
  have h2 : (16 * A + 1) * (q + 1) ≤ 16 * (A + 1) * (q + 1) := by nlinarith
  have h3 : 16 * (A + 1) * (q + 1) ≤ P_exp * (q - g) := by
    have hP_eq : P_exp = 16 * (A + 1) * 2 := by omega
    calc 16 * (A + 1) * (q + 1)
        ≤ 16 * (A + 1) * (2 * (q - g)) := Nat.mul_le_mul_left (16 * (A + 1)) h2qm
      _ = P_exp * (q - g) := by rw [hP_eq]; ring
  exact le_trans (le_trans h1 h2) h3

private theorem stage_nat_kr_ineq {A K1 R_stage q E_low : ℕ}
    (hR : R_stage = 128 * K1 * (A + 1) + 1)
    (hE : E_low ≤ 16 * A * (q + 1)) (hq : 4 ≤ q) :
    K1 * E_low ≤ ((q + 1) / 4) * R_stage := by
  have hq8 : q + 1 ≤ 8 * ((q + 1) / 4) := by omega
  calc K1 * E_low ≤ K1 * (16 * A * (q + 1)) := Nat.mul_le_mul_left K1 hE
    _ ≤ K1 * (16 * A * (8 * ((q + 1) / 4))) :=
        Nat.mul_le_mul_left K1 (Nat.mul_le_mul_left (16 * A) hq8)
    _ = ((q + 1) / 4) * (128 * K1 * A) := by ring
    _ ≤ ((q + 1) / 4) * R_stage := by
        refine Nat.mul_le_mul_left ((q + 1) / 4) ?_
        have : 128 * K1 * A ≤ 128 * K1 * (A + 1) + 1 := by nlinarith
        omega

/-- Core `M5` theorem (`tao2019` Thm. 6.1): super-polynomial decay `‖syracIterCharAt N m ξ‖ ≤ C_A · N^{-A}`
    over all primitive frequencies `¬ 3 ∣ ξ.val` and horizons `m ≥ N`. -/
theorem syracIterChar_superpoly_decay : AllLevelFourierDecay := by
  intro A
  obtain ⟨K_β, hK_β_le⟩ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one whiteBeta_pos_lt_one.1.le whiteBeta_pos_lt_one.2).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.exists_forall_of_atTop
  set K1 : ℕ := max 1 K_β
  have hK1_le : whiteBeta ^ K1 ≤ 1 / 2 := hK_β_le K1 (le_max_right _ _)
  set R_stage : ℕ := 128 * K1 * (A + 1) + 1
  set P_exp : ℕ := 32 * A + 32
  set T_req : ℕ := max 100 (2 ^ (P_exp + 22) + 3 * R_stage + 30)
  set L_cut : ℕ := 2 * (T_req ^ 4 + 2)
  set N₀ : ℕ := 2 ^ (16 * L_cut + 64)
  let C_out : ℝ := max 1 ((N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) + 2)
  refine ⟨C_out, by positivity, ?_⟩
  intro N m hN1 hNm ξ hξ
  rw [syracIterCharAt_eq_of_le hNm ξ, ← syracIterShiftChar_zero_zero N ξ]
  by_cases hN_small : N < N₀
  · have h1 : ‖syracIterShiftChar N 0 0 N ξ‖ ≤ 1 := by
      have h0 := norm_syracIterChar_shift_le_pair_expect N 0 0 0 N 0 (by omega) ξ
      rw [Nat.mul_zero, Nat.zero_add] at h0
      have hwc0 : ¬ whiteCount N 0 0 ξ [] < 0 := Nat.not_lt_zero _
      simp only [pow_zero, geomPairTupleExpect, hwc0, ↓reduceIte, add_zero] at h0
      exact h0
    have hN_r : (N : ℝ) ≤ N₀ := by exact_mod_cast hN_small.le
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hpowA : (N : ℝ) ^ (A : ℝ) ≤ (N₀ : ℝ) ^ A := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ hN_pos.le hN_r A
    have hrpow : (1 : ℝ) ≤ (N₀ : ℝ) ^ A * (N : ℝ) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hN_pos _)]
      exact hpowA
    have hmax : (N₀ : ℝ) ^ A ≤ C_out :=
      le_trans (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (32 * A + 1) + 2 by positivity]) (le_max_right _ _)
    calc ‖syracIterShiftChar N 0 0 N ξ‖ ≤ 1 := h1
      _ ≤ (N₀ : ℝ) ^ A * (N : ℝ) ^ (-(A : ℝ)) := hrpow
      _ ≤ C_out * (N : ℝ) ^ (-(A : ℝ)) :=
          mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg hN_pos.le _)
  · have hN_ge : N₀ ≤ N := Nat.not_lt.mp hN_small
    set q : ℕ := (Nat.log 2 N) / 16
    have hlog_ge : 16 * L_cut + 64 ≤ Nat.log 2 N := by
      have h1 : 2 ^ (16 * L_cut + 64) ≤ N := hN_ge
      by_contra hnot
      have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
      have h2 : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ (16 * L_cut + 64) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hq_ge : 4 ≤ q := by dsimp [q]; omega
    have hLcut_le_q : L_cut ≤ q := by dsimp [q]; omega
    have hstage_req : ∀ s < q, T_req ≤ Nat.sqrt (Nat.sqrt (Nat.log 2 (stageK N s) + 2)) := by
      intro s hs
      have hN_k : 2 ^ (7 * q + L_cut) ≤ 2 ^ (7 * q) * stageK N s := by
        have h100 : 100 ^ s ≤ 2 ^ (7 * q) := by
          have ha : 100 ≤ 2 ^ 7 := by decide
          calc 100 ^ s ≤ (2 ^ 7) ^ s := Nat.pow_le_pow_left ha s
            _ = 2 ^ (7 * s) := by rw [← pow_mul]
            _ ≤ 2 ^ (7 * q) := Nat.pow_le_pow_right (by decide) (by omega)
        have h7qL : 7 * q + L_cut ≤ Nat.log 2 N := by dsimp [q] at hLcut_le_q ⊢; omega
        calc 2 ^ (7 * q + L_cut) ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) h7qL
          _ ≤ N := Nat.pow_log_le_self 2 (by omega)
          _ ≤ 100 ^ s * stageK N s := N_le_hundred_pow_mul_stageK N s
          _ ≤ 2 ^ (7 * q) * stageK N s := Nat.mul_le_mul_right _ h100
      rw [pow_add] at hN_k
      have h2L_k : 2 ^ L_cut ≤ stageK N s :=
        Nat.le_of_mul_le_mul_left hN_k (pow_pos (by decide) (7 * q))
      have hLcut_log : L_cut ≤ Nat.log 2 (stageK N s) := by
        by_contra hnot
        have hlt : stageK N s < 2 ^ (Nat.log 2 (stageK N s) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (stageK N s)
        have h2 : 2 ^ (Nat.log 2 (stageK N s) + 1) ≤ 2 ^ L_cut :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hT4 : T_req ^ 4 ≤ Nat.log 2 (stageK N s) + 2 := by dsimp [L_cut] at hLcut_log; omega
      have hT2 : T_req ^ 2 ≤ Nat.sqrt (Nat.log 2 (stageK N s) + 2) :=
        Nat.le_sqrt.mpr (by calc T_req ^ 2 * T_req ^ 2 = T_req ^ 4 := by ring
          _ ≤ Nat.log 2 (stageK N s) + 2 := hT4)
      exact Nat.le_sqrt.mpr (by calc T_req * T_req = T_req ^ 2 := by ring
        _ ≤ Nat.sqrt (Nat.log 2 (stageK N s) + 2) := hT2)
    let W : ℝ := (2 : ℝ) ^ P_exp
    have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
    let m_tot : ℕ := stageSumM N q
    let rem : ℕ := N - 2 * m_tot
    have hm_tot_le : 2 * m_tot ≤ N := by
      rw [← stageT_eq_two_mul_stageSumM N q]
      have := stageT_add_stageK N q
      omega
    have hN_split : 2 * m_tot + rem = N := by omega
    let R_total : ℕ := ((q + 1) / 4) * R_stage
    have htri := norm_syracIterChar_shift_le_pair_expect N 0 0 m_tot rem R_total (by omega) ξ
    rw [hN_split] at htri
    have hexp_one : geomPairTupleExpect m_tot (stageProd N ξ R_stage W q) ≤ 1 :=
      stageProd_expect_le_one hN1 hξ (by omega) hstage_req
    let E_low : ℕ := A * (Nat.log 2 N + 1)
    have h_Elow_le : E_low ≤ 16 * A * (q + 1) := by
      have hlog_lt : Nat.log 2 N + 1 ≤ 16 * (q + 1) := by dsimp [q]; omega
      calc E_low = A * (Nat.log 2 N + 1) := rfl
        _ ≤ A * (16 * (q + 1)) := Nat.mul_le_mul_left A hlog_lt
        _ = 16 * A * (q + 1) := by ring
    have h_pt_markov : ∀ cs, cs.length = m_tot → (∀ c ∈ cs, 2 ≤ c) →
        (if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ E_low * stageProd N ξ R_stage W q cs := by
      intro cs hlen _
      by_cases hwc : whiteCount N 0 0 ξ cs < R_total
      · simp only [hwc, ↓reduceIte]
        have hgd : stageGoodCount N ξ R_stage q cs * R_stage ≤ whiteCount N 0 0 ξ cs :=
          stageGoodCount_mul_R_le_whiteCount N ξ R_stage q cs (le_of_eq hlen.symm)
        have hgd_lt : stageGoodCount N ξ R_stage q cs < (q + 1) / 4 := by
          by_contra hnot
          have h1 : ((q + 1) / 4) * R_stage ≤ stageGoodCount N ξ R_stage q cs * R_stage :=
            Nat.mul_le_mul_right R_stage (Nat.not_lt.mp hnot)
          omega
        set g := stageGoodCount N ξ R_stage q cs
        have h4g : 4 * g ≤ q := by omega
        have hexp_nat : E_low + g ≤ P_exp * (q - g) :=
          stage_nat_exponent_ineq rfl h_Elow_le h4g hq_ge
        have h2pow : (2 : ℝ) ^ (E_low + g) ≤ (2 : ℝ) ^ (P_exp * (q - g)) :=
          pow_le_pow_right₀ (by norm_num) hexp_nat
        rw [stageProd_eq_pow]
        change (1 : ℝ) ≤ (1 / 2 : ℝ) ^ E_low * (W ^ (q - g) * (1 / 2 : ℝ) ^ g)
        have hW_eq : W ^ (q - g) = (2 : ℝ) ^ (P_exp * (q - g)) := by
          dsimp [W]; rw [← pow_mul]
        rw [hW_eq, show (1 / 2 : ℝ) ^ E_low = ((2 : ℝ) ^ E_low)⁻¹ by simp [one_div],
          show (1 / 2 : ℝ) ^ g = ((2 : ℝ) ^ g)⁻¹ by simp [one_div]]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (E_low + g) := by positivity
        rw [show ((2 : ℝ) ^ E_low)⁻¹ * ((2 : ℝ) ^ (P_exp * (q - g)) * ((2 : ℝ) ^ g)⁻¹) =
            (2 : ℝ) ^ (P_exp * (q - g)) / (2 : ℝ) ^ (E_low + g) by rw [pow_add]; ring]
        exact (one_le_div hpos).mpr h2pow
      · simp only [hwc, ↓reduceIte]
        exact mul_nonneg (by positivity) (stageProd_bounds N ξ R_stage W hW1 q cs).1
    have hmarkov_mono :
        geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ E_low * geomPairTupleExpect m_tot (stageProd N ξ R_stage W q) := by
      have h1 :
          geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
            geomPairTupleExpect m_tot (fun cs => (1 / 2 : ℝ) ^ E_low * stageProd N ξ R_stage W q cs) :=
        geomPairTupleExpect_mono_of_bounded m_tot (W ^ q) _ _
          (fun _ _ _ => ⟨by split_ifs <;> norm_num,
            le_trans (by split_ifs <;> norm_num : _ ≤ (1 : ℝ)) (one_le_pow₀ hW1)⟩)
          (fun cs _ _ => ⟨mul_nonneg (by positivity) (stageProd_bounds N ξ R_stage W hW1 q cs).1,
            le_trans (mul_le_mul_of_nonneg_left (stageProd_bounds N ξ R_stage W hW1 q cs).2 (by positivity))
              (mul_le_of_le_one_left (pow_nonneg (by linarith) q) (pow_le_one₀ (by norm_num) (by norm_num)))⟩)
          h_pt_markov
      rw [geomPairTupleExpect_mul_const] at h1
      exact h1
    have hmarkov_le :
        geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ E_low :=
      le_trans hmarkov_mono (mul_le_of_le_one_right (by positivity) hexp_one)
    have hKR_le : K1 * E_low ≤ R_total :=
      stage_nat_kr_ineq rfl h_Elow_le hq_ge
    have hbeta_le : whiteBeta ^ R_total ≤ (1 / 2 : ℝ) ^ E_low := by
      calc whiteBeta ^ R_total ≤ whiteBeta ^ (K1 * E_low) :=
            pow_le_pow_of_le_one whiteBeta_pos_lt_one.1.le whiteBeta_pos_lt_one.2.le hKR_le
        _ = (whiteBeta ^ K1) ^ E_low := by rw [pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ E_low := pow_le_pow_left₀ (pow_nonneg whiteBeta_pos_lt_one.1.le K1) hK1_le E_low
    have hhalf_rpow : (1 / 2 : ℝ) ^ E_low ≤ (N : ℝ) ^ (-(A : ℝ)) := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hN_lt : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide) N
      have h_inv : (1 / 2 : ℝ) ^ (Nat.log 2 N + 1) ≤ (N : ℝ)⁻¹ := by
        rw [show (1 / 2 : ℝ) ^ (Nat.log 2 N + 1) = ((2 : ℝ) ^ (Nat.log 2 N + 1))⁻¹ by
          simp [one_div]]
        exact inv_anti₀ hN_pos hN_lt.le
      calc (1 / 2 : ℝ) ^ E_low = ((1 / 2 : ℝ) ^ (Nat.log 2 N + 1)) ^ A := by
            dsimp [E_low]; rw [mul_comm, pow_mul]
        _ ≤ ((N : ℝ)⁻¹) ^ A := pow_le_pow_left₀ (by positivity) h_inv A
        _ = (N : ℝ) ^ (-(A : ℝ)) := by
            rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast, inv_pow]
    have h2_le_Cout : (2 : ℝ) ≤ C_out := by
      have h0 : (0 : ℝ) ≤ (N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) := by positivity
      have h2r : (2 : ℝ) ≤ (N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) + 2 := by linarith
      exact le_trans h2r (le_max_right _ _)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    calc ‖syracIterShiftChar N 0 0 N ξ‖
        ≤ whiteBeta ^ R_total +
            geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) :=
          htri
      _ ≤ (1 / 2 : ℝ) ^ E_low + (1 / 2 : ℝ) ^ E_low := add_le_add hbeta_le hmarkov_le
      _ ≤ (N : ℝ) ^ (-(A : ℝ)) + (N : ℝ) ^ (-(A : ℝ)) := add_le_add hhalf_rpow hhalf_rpow
      _ = 2 * (N : ℝ) ^ (-(A : ℝ)) := by ring
      _ ≤ C_out * (N : ℝ) ^ (-(A : ℝ)) :=
          mul_le_mul_of_nonneg_right h2_le_Cout (Real.rpow_nonneg hN_pos.le _)

/-- Multiplicative mod-3 foil (`tao2019` / `SyracuseMeasure`): when the multiplier base `b`
    satisfies `b % 3 = 1`, every power `b ^ c` remains congruent to `1 mod 3`, so at the nonzero
    frequency `ξ = 3 ^ (N - 1)` in `ZMod (3 ^ N)` (primitive at `N = 1`) the geometric expectation
    `geomExpect (fun c => stdChar (3 ^ N) (ξ * (b : ZMod (3 ^ N)) ^ c))` suffers zero cancellation
    and has norm identically equal to `1`. -/
theorem fourier_nondecay_when_base_one_mod_three
    {N b : ℕ} (hN : 1 ≤ N) (hb : b % 3 = 1) :
    let ξ : ZMod (3 ^ N) := ((3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))
    ξ ≠ 0 ∧
      ‖geomExpect (fun c => stdChar (3 ^ N) (ξ * (b : ZMod (3 ^ N)) ^ c))‖ = 1 := by
  intro ξ
  have : NeZero (3 ^ N) := ⟨Nat.ne_of_gt (pow_pos (by decide) N)⟩
  have h3_lt : 3 ^ (N - 1) < 3 ^ N := by
    have hpow : 3 ^ N = 3 ^ (N - 1) * 3 := by
      rw [← pow_succ]; congr 1; omega
    have hpos : 0 < 3 ^ (N - 1) := pow_pos (by decide) _
    omega
  have hξ_val : ξ.val = 3 ^ (N - 1) := by
    dsimp [ξ]; rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt h3_lt
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    have hv : ξ.val = 0 := by simp [h0]
    have hpos : 0 < 3 ^ (N - 1) := pow_pos (by decide) _
    omega
  have hconst : ∀ c : ℕ, ξ * (b : ZMod (3 ^ N)) ^ c = ξ := by
    intro c
    have hb_pow : b ^ c % 3 = 1 := by
      induction c with
      | zero => simp
      | succ c ih => rw [pow_succ, Nat.mul_mod, ih, hb]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, b ^ c = 1 + 3 * k := ⟨(b ^ c) / 3, by omega⟩
    have h3N : 3 ^ (N - 1) * 3 = 3 ^ N := by
      rw [← pow_succ]; congr 1; omega
    have hnat : 3 ^ (N - 1) * b ^ c = 3 ^ (N - 1) + 3 ^ N * k := by
      calc 3 ^ (N - 1) * b ^ c = 3 ^ (N - 1) * (1 + 3 * k) := by rw [hk]
        _ = 3 ^ (N - 1) + (3 ^ (N - 1) * 3) * k := by ring
        _ = 3 ^ (N - 1) + 3 ^ N * k := by rw [h3N]
    dsimp [ξ]
    rw [← Nat.cast_pow, ← Nat.cast_mul, hnat, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero]
  have hgeom : geomExpect (fun c => stdChar (3 ^ N) (ξ * (b : ZMod (3 ^ N)) ^ c)) =
      stdChar (3 ^ N) ξ := by
    have hcon : (fun c => stdChar (3 ^ N) (ξ * (b : ZMod (3 ^ N)) ^ c)) =
        fun _ => stdChar (3 ^ N) ξ := by
      funext c; rw [hconst c]
    rw [hcon]
    dsimp [geomExpect]
    rw [tsum_mul_right]
    have hsum : (∑' k : ℕ, (1 / 2 : ℂ) ^ (k + 1)) = 1 := by
      have hreal : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
        have h0 : (∑' k : ℕ, (1 / 2 : ℝ) ^ k) = 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
        have h1 : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
          funext k; rw [pow_succ']
        rw [h1, tsum_mul_left, h0]
        norm_num
      have hcast : (∑' k : ℕ, (1 / 2 : ℂ) ^ (k + 1)) =
          ((∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        congr 1; funext k; push_cast; rfl
      rw [hcast, hreal, Complex.ofReal_one]
    rw [hsum, one_mul]
  exact ⟨hξ_ne, by rw [hgeom, norm_stdChar]⟩

private theorem exists_prim_freq_superpoly_at (n : ℕ) (hn : 1 ≤ n) :
    ∃ ξ : ZMod (3 ^ n), ¬ 3 ∣ ξ.val ∧
      ‖syracIterCharAt n n ξ‖ ≤
        (Classical.choose (syracIterChar_superpoly_decay 2)) * (n : ℝ) ^ (-(2 : ℝ)) := by
  have : NeZero (3 ^ n) := ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 3) n)⟩
  have h1_lt : 1 < 3 ^ n := Nat.one_lt_pow (by omega) (by decide : 1 < 3)
  have hval : ((1 : ℕ) : ZMod (3 ^ n)).val = 1 := by
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt h1_lt
  have hndvd : ¬ 3 ∣ ((1 : ℕ) : ZMod (3 ^ n)).val := by
    rw [hval]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact ⟨((1 : ℕ) : ZMod (3 ^ n)), hndvd,
    (Classical.choose_spec (syracIterChar_superpoly_decay 2)).2 n n hn le_rfl _ hndvd⟩

/-- Non-vacuity `> 2 ^ 27` witness for `AllLevelFourierDecay`. -/
example : ∃ n > 2 ^ 27, ∃ ξ : ZMod (3 ^ n), ¬ 3 ∣ ξ.val ∧
    ‖syracIterCharAt n n ξ‖ ≤
      (Classical.choose (syracIterChar_superpoly_decay 2)) * (n : ℝ) ^ (-(2 : ℝ)) :=
  ⟨2 ^ 27 + 1, Nat.lt_succ_self (2 ^ 27),
    exists_prim_freq_superpoly_at (2 ^ 27 + 1) (Nat.succ_pos (2 ^ 27))⟩

#print axioms CollatzAnalytic.syracIterChar_superpoly_decay
#print axioms CollatzAnalytic.fourier_nondecay_when_base_one_mod_three


end
end CollatzAnalytic

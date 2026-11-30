import CollatzLean.TerrasDensity

namespace CollatzLean

/-!
# Phase 18B: Depth-18 Pruned Binary `DropTree` Modulo `262,144` (`97.14%` Stopping Density)

Extends `TerrasDensity.lean` (`stopping_time_density_mod_65536`: `63,422 / 65,536 = 96.77%`) to
depth `18` (`2^18 = 262,144`) using affine fuel `45`, certifying strictly inside Lean's kernel via
`decide` that **`254,649 / 262,144` (`97.14%`)** residue classes unconditionally drop below
themselves (`iterCollatz k m < m`), leaving only **`7,495`** surviving residue classes (`< 2.86%`).
-/

/-- Depth-18 pruned binary `DropTree` modulo `262,144` (`2^18 = 262,144`). -/
def dropsMod262144 (n : Nat) : Bool :=
  treeDrops 18 45 1 n

private theorem treeDrops_periodic :
    ∀ (d fuel modPow m q : Nat),
      treeDrops d fuel modPow (2 ^ d * modPow * q + m) = treeDrops d fuel modPow m := by
  intro d
  induction d with
  | zero =>
    intro fuel modPow m q
    simp only [treeDrops, Nat.pow_zero, Nat.one_mul]
    rw [Nat.add_comm (modPow * q) m, Nat.add_mul_mod_self_left]
  | succ d ih =>
    intro fuel modPow m q
    simp only [treeDrops]
    have hmod : (2 ^ (d + 1) * modPow * q + m) % modPow = m % modPow := by
      have hexp : 2 ^ (d + 1) * modPow * q + m = m + modPow * (2 ^ (d + 1) * q) := by
        rw [Nat.add_comm, Nat.mul_right_comm (2 ^ (d + 1)) modPow q, Nat.mul_comm (2 ^ (d + 1) * q) modPow]
      rw [hexp, Nat.add_mul_mod_self_left]
    rw [hmod]
    cases nodeDrops fuel modPow (m % modPow)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpow : 2 ^ (d + 1) * modPow * q + m = 2 ^ d * (2 * modPow) * q + m := by
        rw [Nat.pow_succ, Nat.mul_assoc (2 ^ d) 2 modPow]
      rw [hpow]
      exact ih fuel (2 * modPow) m q
    · rfl

/-- Exact `262,144`-periodicity of `dropsMod262144`:
    `dropsMod262144 (262144 * q + r) = dropsMod262144 r`. -/
theorem dropsMod262144_periodic (q r : Nat) :
    dropsMod262144 (262144 * q + r) = dropsMod262144 r := by
  unfold dropsMod262144
  have h262 : (262144 : Nat) = 2 ^ 18 * 1 := rfl
  rw [h262]
  exact treeDrops_periodic 18 45 1 r q

private theorem countBelow_even_odd_18b (P : Nat → Bool) (N : Nat) :
    countBelow P (2 * N) =
      countBelow (fun i => P (2 * i)) N + countBelow (fun i => P (2 * i + 1)) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have h2 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    rw [h2]
    simp only [countBelow, ih]
    by_cases h1 : P (2 * N) = true <;> by_cases h2b : P (2 * N + 1) = true <;>
      simp [h1, h2b] <;> omega

private theorem countBelow_complement_18b (P : Nat → Bool) (N : Nat) :
    countBelow P N + countBelow (fun i => !P i) N = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [countBelow]
    by_cases h1 : P N = true <;> simp [h1] <;> omega

private theorem countBelow_not_treeDrops_eq_18b (d fuel modPow r : Nat) (hr : r < modPow) :
    countBelow (fun q => !treeDrops d fuel modPow (modPow * q + r)) (2 ^ d) =
      treeSurvCount d fuel modPow r := by
  induction d generalizing modPow r with
  | zero =>
    have hm : (modPow * 0 + r) % modPow = r := by
      simp only [Nat.mul_zero, Nat.zero_add]
      exact Nat.mod_eq_of_lt hr
    have h20 : 2 ^ 0 = 1 := rfl
    rw [h20]
    simp only [countBelow, treeDrops, treeSurvCount, hm]
    cases nodeDrops fuel modPow r <;> rfl
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, countBelow_even_odd_18b]
    have hm_const : ∀ q, (modPow * q + r) % modPow = r := by
      intro q
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    simp only [treeDrops, hm_const, treeSurvCount]
    cases hnd : nodeDrops fuel modPow r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hl :
          (fun q => !treeDrops d fuel (2 * modPow) (modPow * (2 * q) + r)) =
            (fun q => !treeDrops d fuel (2 * modPow) ((2 * modPow) * q + r)) := by
        funext q
        have heq : modPow * (2 * q) + r = (2 * modPow) * q + r := by
          rw [Nat.mul_left_comm modPow 2 q, ← Nat.mul_assoc 2 modPow q]
        rw [heq]
      have hr_fn :
          (fun q => !treeDrops d fuel (2 * modPow) (modPow * (2 * q + 1) + r)) =
            (fun q => !treeDrops d fuel (2 * modPow) ((2 * modPow) * q + (r + modPow))) := by
        funext q
        have heq : modPow * (2 * q + 1) + r = (2 * modPow) * q + (r + modPow) := by
          calc
            modPow * (2 * q + 1) + r = modPow * (2 * q) + modPow + r := by
              rw [Nat.mul_add, Nat.mul_one]
            _ = (2 * modPow) * q + (r + modPow) := by
              rw [Nat.mul_left_comm modPow 2 q, ← Nat.mul_assoc 2 modPow q]
              omega
        rw [heq]
      rw [hl, hr_fn]
      have ih1 := ih (2 * modPow) r (by omega)
      have ih2 := ih (2 * modPow) (r + modPow) (by omega)
      rw [ih1, ih2]
    · simp only [↓reduceIte, Bool.not_true]
      have hz : ∀ n, countBelow (fun _ => false) n = 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn => simp [countBelow, ihn]
      rw [hz]

private theorem treeSurvCount_false_18b (d fuel modPow r : Nat) (h : nodeDrops fuel modPow r = false) :
    treeSurvCount (d + 1) fuel modPow r =
      treeSurvCount d fuel (2 * modPow) r + treeSurvCount d fuel (2 * modPow) (r + modPow) := by
  simp [treeSurvCount, h]

private theorem treeSurvCount_true_18b (d fuel modPow r : Nat) (h : nodeDrops fuel modPow r = true) :
    treeSurvCount (d + 1) fuel modPow r = 0 := by
  simp [treeSurvCount, h]

private theorem surv18_16_3 : treeSurvCount 14 45 16 3 = 0 := by decide

set_option maxRecDepth 40000 in
private theorem surv18_16_7 : treeSurvCount 14 45 16 7 = 1386 := by decide

set_option maxRecDepth 40000 in
private theorem surv18_16_11 : treeSurvCount 14 45 16 11 = 1386 := by decide

set_option maxRecDepth 40000 in
private theorem surv18_32_15 : treeSurvCount 13 45 32 15 = 1386 := by decide

set_option maxRecDepth 40000 in
private theorem surv18_64_31 : treeSurvCount 12 45 64 31 = 1113 := by decide

set_option maxRecDepth 40000 in
private theorem surv18_64_63 : treeSurvCount 12 45 64 63 = 2224 := by decide

private theorem treeSurvCount_root_262144 : treeSurvCount 18 45 1 0 = 7495 := by
  have h1_0 : nodeDrops 45 1 0 = false := by decide
  have h2_0 : nodeDrops 45 2 0 = true := by decide
  have h2_1 : nodeDrops 45 2 1 = false := by decide
  have h4_1 : nodeDrops 45 4 1 = true := by decide
  have h4_3 : nodeDrops 45 4 3 = false := by decide
  have h8_3 : nodeDrops 45 8 3 = false := by decide
  have h8_7 : nodeDrops 45 8 7 = false := by decide
  have h16_15 : nodeDrops 45 16 15 = false := by decide
  have h32_31 : nodeDrops 45 32 31 = false := by decide
  have htop1 : treeSurvCount 18 45 1 0 =
      treeSurvCount 17 45 2 0 + treeSurvCount 17 45 2 1 := by
    have e := treeSurvCount_false_18b 17 45 1 0 h1_0
    have ha : (2 * 1 : Nat) = 2 := rfl
    have hb : (0 + 1 : Nat) = 1 := rfl
    rw [ha, hb] at e
    exact e
  have h20_zero : treeSurvCount 17 45 2 0 = 0 := treeSurvCount_true_18b 16 45 2 0 h2_0
  have htop2 : treeSurvCount 17 45 2 1 =
      treeSurvCount 16 45 4 1 + treeSurvCount 16 45 4 3 := by
    have e := treeSurvCount_false_18b 16 45 2 1 h2_1
    have ha : (2 * 2 : Nat) = 4 := rfl
    have hb : (1 + 2 : Nat) = 3 := rfl
    rw [ha, hb] at e
    exact e
  have h41_zero : treeSurvCount 16 45 4 1 = 0 := treeSurvCount_true_18b 15 45 4 1 h4_1
  have htop3 : treeSurvCount 16 45 4 3 =
      treeSurvCount 15 45 8 3 + treeSurvCount 15 45 8 7 := by
    have e := treeSurvCount_false_18b 15 45 4 3 h4_3
    have ha : (2 * 4 : Nat) = 8 := rfl
    have hb : (3 + 4 : Nat) = 7 := rfl
    rw [ha, hb] at e
    exact e
  have h16_0 : treeSurvCount 15 45 8 3 =
      treeSurvCount 14 45 16 3 + treeSurvCount 14 45 16 11 := by
    have e := treeSurvCount_false_18b 14 45 8 3 h8_3
    have ha : (2 * 8 : Nat) = 16 := rfl
    have hb : (3 + 8 : Nat) = 11 := rfl
    rw [ha, hb] at e
    exact e
  have h16_1 : treeSurvCount 15 45 8 7 =
      treeSurvCount 14 45 16 7 + treeSurvCount 14 45 16 15 := by
    have e := treeSurvCount_false_18b 14 45 8 7 h8_7
    have ha : (2 * 8 : Nat) = 16 := rfl
    have hb : (7 + 8 : Nat) = 15 := rfl
    rw [ha, hb] at e
    exact e
  have h16_15_split : treeSurvCount 14 45 16 15 =
      treeSurvCount 13 45 32 15 +
      (treeSurvCount 12 45 64 31 + treeSurvCount 12 45 64 63) := by
    have e1 := treeSurvCount_false_18b 13 45 16 15 h16_15
    have ha1 : (2 * 16 : Nat) = 32 := rfl
    have hb1 : (15 + 16 : Nat) = 31 := rfl
    rw [ha1, hb1] at e1
    have e2 := treeSurvCount_false_18b 12 45 32 31 h32_31
    have ha2 : (2 * 32 : Nat) = 64 := rfl
    have hb2 : (31 + 32 : Nat) = 63 := rfl
    rw [ha2, hb2] at e2
    rw [e1, e2]
  rw [htop1, h20_zero, Nat.zero_add, htop2, h41_zero, Nat.zero_add, htop3, h16_0, h16_1, h16_15_split]
  rw [surv18_16_3, surv18_16_7, surv18_16_11, surv18_32_15, surv18_64_31, surv18_64_63]

/-- Certified `97.14%` (`254,649 / 262,144`) Stopping-Time Density Theorem modulo `262,144`:
    the depth-18 pruned binary `DropTree` (`dropsMod262144`) certifies **`254,649`** dropping
    classes (`7,495` survivors), and every integer `262144 * q + r ≥ 2` with
    `dropsMod262144 r = true` strictly drops below itself in finite steps. -/
theorem stopping_time_density_mod_262144 :
    countBelow dropsMod262144 262144 = 254649 ∧
    ∀ q r, 2 ≤ 262144 * q + r → dropsMod262144 r = true →
      ∃ k, 1 ≤ iterCollatz k (262144 * q + r) ∧ iterCollatz k (262144 * q + r) < 262144 * q + r := by
  have hsurv : countBelow (fun r => !dropsMod262144 r) 262144 = 7495 := by
    have hc := countBelow_not_treeDrops_eq_18b 18 45 1 0 (by omega)
    have hfun : (fun q => !treeDrops 18 45 1 (1 * q + 0)) = (fun r => !dropsMod262144 r) := by
      funext q
      simp [dropsMod262144]
    have h218 : 2 ^ 18 = 262144 := rfl
    rw [hfun, h218] at hc
    rw [hc, treeSurvCount_root_262144]
  have hcomp := countBelow_complement_18b dropsMod262144 262144
  have hdrop : countBelow dropsMod262144 262144 = 254649 := by omega
  refine ⟨hdrop, ?_⟩
  intro q r hge hr
  rw [← dropsMod262144_periodic q r] at hr
  exact treeDrops_sound 18 45 1 (262144 * q + r) (by omega) hge hr

end CollatzLean

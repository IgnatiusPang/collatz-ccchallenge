import CollatzLean.ModThreeMarkov
import CollatzLean.Steiner
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Barrier `B-15`: Continuous, Smooth & Real-Analytic Continuation Fixed-Point Obstruction (`SmoothContinuationBarrier`)

Proves via Mathlib's Intermediate Value Theorem (`intermediate_value_Icc'`) that **every**
continuous real interpolation `F : ℝ → ℝ` extending `collatzStep`, `shortcutStep`, or
`syracuseStep` necessarily possesses spurious non-integer fixed points `x_* ∈ (1, 2)` or `(3, 5)`:

1. **Universal Continuous Interpolation Fixed-Point Barriers
   (`continuous_collatz_spurious_fixed_point_barrier`,
    `continuous_shortcut_spurious_fixed_point_barrier`,
    `continuous_syracuse_spurious_fixed_point_barrier`):**
   Because `F 1 > 1` while `F 2 = 1 < 2` (and for `syracuseStep`, `F 3 = 5 > 3` while `F 5 = 1 < 5`),
   continuity forces `F x_* = x_*` on `(1, 2)` (respectively `(3, 5)`), so `F^[k] x_* = x_* ≠ 1`
   for all iterates `k : ℕ`.
2. **Global Continuous Lyapunov Corollary (`no_global_continuous_lyapunov_on_Ioi_one`):**
   No continuous extension `F : ℝ → ℝ` of `collatzStep`, `shortcutStep`, or `syracuseStep` admits
   any real potential `V : ℝ → ℝ` strictly decreasing for all `x > 1`.
3. **Chamberland Cosine Interpolation Witness (`chamberlandStep`, `chamberlandStep_continuous`,
   `chamberlandStep_nat`, `chamberlandStep_has_spurious_real_fixed_point`):**
   Formalizes Chamberland's smooth entire extension of `shortcutStep` and verifies it agrees with
   `shortcutStep` on all `n : ℕ` while exhibiting an irrational/non-integer fixed point `x_* ∈ (1, 2)`
   (`F^[k] x_* = x_* ≠ 1`), witnessing non-vacuity of the universal barrier.
-/

namespace CollatzSynthesis

open CollatzLean

private lemma exists_fixed_point_Ioo_of_gt_lt (F : ℝ → ℝ) (hF : Continuous F)
    {a b : ℝ} (hab : a < b) (ha : a < F a) (hb : F b < b) :
    ∃ x : ℝ, x ∈ Set.Ioo a b ∧ ∀ k : ℕ, F^[k] x = x := by
  have hcont : ContinuousOn (fun x => F x - x) (Set.Icc a b) :=
    (hF.sub continuous_id).continuousOn
  have hmem0 : (0 : ℝ) ∈ Set.Icc (F b - b) (F a - a) := ⟨by linarith, by linarith⟩
  obtain ⟨x, hx_icc, hfx⟩ := intermediate_value_Icc' (le_of_lt hab) hcont hmem0
  have hfixed : F x = x := by linarith
  have hx_ne_a : x ≠ a := by
    intro h
    subst h
    linarith
  have hx_ne_b : x ≠ b := by
    intro h
    subst h
    linarith
  have hx_ioo : x ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hx_icc.1 (Ne.symm hx_ne_a), lt_of_le_of_ne hx_icc.2 hx_ne_b⟩
  exact ⟨x, hx_ioo, fun k => Function.iterate_fixed hfixed k⟩

private lemma not_int_mem_Ioo_one_two {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    ¬ ∃ m : ℤ, (m : ℝ) = x := by
  rintro ⟨m, rfl⟩
  have hm1 : (1 : ℤ) < m := by exact_mod_cast hx.1
  have hm2 : m < (2 : ℤ) := by exact_mod_cast hx.2
  omega

/-- **Universal Continuous Collatz Interpolation Barrier (`B-15a`):**
    every continuous real interpolation `F : ℝ → ℝ` agreeing with `collatzStep` on `ℕ` admits a
    non-integer spurious fixed point `x_* ∈ (1, 2)` (`F^[k] x_* = x_* ≠ 1` for all `k`). -/
theorem continuous_collatz_spurious_fixed_point_barrier
    (F : ℝ → ℝ) (hF : Continuous F) (hnat : ∀ n : ℕ, F n = (collatzStep n : ℝ)) :
    ∃ x : ℝ, x ∈ Set.Ioo (1 : ℝ) 2 ∧
      (¬ ∃ m : ℤ, (m : ℝ) = x) ∧
      ∀ k : ℕ, F^[k] x = x ∧ F^[k] x ≠ 1 := by
  have h1 : (1 : ℝ) < F 1 := by
    have hF1 : F 1 = (collatzStep 1 : ℝ) := by simpa using hnat 1
    have hc1 : collatzStep 1 = 4 := by decide
    rw [hF1, hc1]
    norm_num
  have h2 : F 2 < (2 : ℝ) := by
    have hF2 : F 2 = (collatzStep 2 : ℝ) := by simpa using hnat 2
    have hc2 : collatzStep 2 = 1 := by decide
    rw [hF2, hc2]
    norm_num
  obtain ⟨x, hx, hiter⟩ := exists_fixed_point_Ioo_of_gt_lt F hF (by norm_num : (1 : ℝ) < 2) h1 h2
  exact ⟨x, hx, not_int_mem_Ioo_one_two hx, fun k => ⟨hiter k, by rw [hiter k]; exact ne_of_gt hx.1⟩⟩

/-- **Universal Continuous Shortcut Interpolation Barrier (`B-15b`):**
    every continuous real interpolation `F : ℝ → ℝ` agreeing with `shortcutStep` on `ℕ` admits a
    non-integer spurious fixed point `x_* ∈ (1, 2)` (`F^[k] x_* = x_* ≠ 1` for all `k`). -/
theorem continuous_shortcut_spurious_fixed_point_barrier
    (F : ℝ → ℝ) (hF : Continuous F) (hnat : ∀ n : ℕ, F n = (shortcutStep n : ℝ)) :
    ∃ x : ℝ, x ∈ Set.Ioo (1 : ℝ) 2 ∧
      (¬ ∃ m : ℤ, (m : ℝ) = x) ∧
      ∀ k : ℕ, F^[k] x = x ∧ F^[k] x ≠ 1 := by
  have h1 : (1 : ℝ) < F 1 := by
    have hF1 : F 1 = (shortcutStep 1 : ℝ) := by simpa using hnat 1
    have hs1 : shortcutStep 1 = 2 := by decide
    rw [hF1, hs1]
    norm_num
  have h2 : F 2 < (2 : ℝ) := by
    have hF2 : F 2 = (shortcutStep 2 : ℝ) := by simpa using hnat 2
    have hs2 : shortcutStep 2 = 1 := by decide
    rw [hF2, hs2]
    norm_num
  obtain ⟨x, hx, hiter⟩ := exists_fixed_point_Ioo_of_gt_lt F hF (by norm_num : (1 : ℝ) < 2) h1 h2
  exact ⟨x, hx, not_int_mem_Ioo_one_two hx, fun k => ⟨hiter k, by rw [hiter k]; exact ne_of_gt hx.1⟩⟩

private theorem oddPart_two_pow_mul_odd_sc {a m : ℕ} (hm : m % 2 = 1) :
    oddPart (2 ^ a * m) = m := by
  induction a with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, oddPart]
    split <;> omega
  | succ a ih =>
    have hpos : 0 < 2 ^ a * m := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have hcond : 0 < 2 * (2 ^ a * m) ∧ (2 * (2 ^ a * m)) % 2 = 0 := by omega
    rw [Nat.pow_succ', Nat.mul_assoc]
    conv_lhs => rw [oddPart]
    simp only [hcond, and_self, ↓reduceDIte, Nat.mul_div_right _ (by decide : 0 < 2)]
    exact ih

/-- **Universal Continuous Syracuse Interpolation Barrier (`B-15c`):**
    every continuous real interpolation `F : ℝ → ℝ` agreeing with `syracuseStep` on odd integers
    admits a spurious fixed point `x_* ∈ (3, 5)` that is not an odd integer (`F^[k] x_* = x_* ≠ 1`). -/
theorem continuous_syracuse_spurious_fixed_point_barrier
    (F : ℝ → ℝ) (hF : Continuous F)
    (hodd : ∀ n : ℕ, n % 2 = 1 → F n = (syracuseStep n : ℝ)) :
    ∃ x : ℝ, x ∈ Set.Ioo (3 : ℝ) 5 ∧
      (¬ ∃ m : ℕ, m % 2 = 1 ∧ (m : ℝ) = x) ∧
      ∀ k : ℕ, F^[k] x = x ∧ F^[k] x ≠ 1 := by
  have hsyr3 : syracuseStep 3 = 5 := by
    unfold syracuseStep
    rw [show 3 * 3 + 1 = 2 ^ 1 * 5 by decide]
    exact oddPart_two_pow_mul_odd_sc (by decide)
  have hsyr5 : syracuseStep 5 = 1 := by
    unfold syracuseStep
    rw [show 3 * 5 + 1 = 2 ^ 4 * 1 by decide]
    exact oddPart_two_pow_mul_odd_sc (by decide)
  have h3 : (3 : ℝ) < F 3 := by
    have hF3 : F 3 = (syracuseStep 3 : ℝ) := by simpa using hodd 3 (by decide)
    rw [hF3, hsyr3]
    norm_num
  have h5 : F 5 < (5 : ℝ) := by
    have hF5 : F 5 = (syracuseStep 5 : ℝ) := by simpa using hodd 5 (by decide)
    rw [hF5, hsyr5]
    norm_num
  obtain ⟨x, hx, hiter⟩ := exists_fixed_point_Ioo_of_gt_lt F hF (by norm_num : (3 : ℝ) < 5) h3 h5
  have hnot_odd : ¬ ∃ m : ℕ, m % 2 = 1 ∧ (m : ℝ) = x := by
    rintro ⟨m, hm_odd, rfl⟩
    have hm3 : 3 < m := by exact_mod_cast hx.1
    have hm5 : m < 5 := by exact_mod_cast hx.2
    omega
  exact ⟨x, hx, hnot_odd, fun k => ⟨hiter k, by rw [hiter k]; linarith [hx.1]⟩⟩

/-- **No Global Continuous Real Lyapunov Potential (`B-15d`):**
    no continuous extension `F : ℝ → ℝ` of `collatzStep`, `shortcutStep`, or `syracuseStep`
    can admit any real potential `V : ℝ → ℝ` satisfying `V (F x) < V x` for all `x > 1`. -/
theorem no_global_continuous_lyapunov_on_Ioi_one
    (F : ℝ → ℝ) (hF : Continuous F)
    (hext : (∀ n : ℕ, F n = (collatzStep n : ℝ)) ∨
            (∀ n : ℕ, F n = (shortcutStep n : ℝ)) ∨
            (∀ n : ℕ, n % 2 = 1 → F n = (syracuseStep n : ℝ)))
    (V : ℝ → ℝ) :
    ∃ x : ℝ, 1 < x ∧ V x ≤ V (F x) := by
  rcases hext with hcol | hsh | hsyr
  · obtain ⟨x, hx, _, hiter⟩ := continuous_collatz_spurious_fixed_point_barrier F hF hcol
    have hfix : F x = x := by simpa using (hiter 1).1
    exact ⟨x, hx.1, by rw [hfix]⟩
  · obtain ⟨x, hx, _, hiter⟩ := continuous_shortcut_spurious_fixed_point_barrier F hF hsh
    have hfix : F x = x := by simpa using (hiter 1).1
    exact ⟨x, hx.1, by rw [hfix]⟩
  · obtain ⟨x, hx, _, hiter⟩ := continuous_syracuse_spurious_fixed_point_barrier F hF hsyr
    have hfix : F x = x := by simpa using (hiter 1).1
    exact ⟨x, by linarith [hx.1], by rw [hfix]⟩

/-- Chamberland's smooth entire trigonometric extension of `shortcutStep` to `ℝ`:
    `chamberlandStep x = (x / 2) * cos²(π x / 2) + ((3x + 1) / 2) * sin²(π x / 2)`. -/
noncomputable def chamberlandStep (x : ℝ) : ℝ :=
  (x / 2) * (Real.cos (Real.pi * x / 2)) ^ 2 +
    ((3 * x + 1) / 2) * (Real.sin (Real.pi * x / 2)) ^ 2

theorem chamberlandStep_continuous : Continuous chamberlandStep := by
  unfold chamberlandStep
  fun_prop

theorem chamberlandStep_nat (n : ℕ) : chamberlandStep n = (shortcutStep n : ℝ) := by
  unfold chamberlandStep shortcutStep
  have hneg1_sq : ∀ k : ℕ, ((-1 : ℝ) ^ k) ^ 2 = 1 := fun k => by
    rw [← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]
  rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
  · set m := n / 2
    have hn_eq : n = 2 * m := by omega
    have harg : Real.pi * (n : ℝ) / 2 = (m : ℝ) * Real.pi := by
      have : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hn_eq
      rw [this]
      ring
    have hcos_sq : (Real.cos ((m : ℝ) * Real.pi)) ^ 2 = 1 := by
      rw [Real.cos_nat_mul_pi]
      exact hneg1_sq m
    have hsin_sq : (Real.sin ((m : ℝ) * Real.pi)) ^ 2 = 0 := by
      rw [Real.sin_nat_mul_pi, zero_pow (by decide)]
    rw [harg, hcos_sq, hsin_sq]
    simp only [hev, ↓reduceIte]
    have hn_real : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hn_eq
    have hdiv_real : ((n / 2 : ℕ) : ℝ) = (m : ℝ) := rfl
    rw [hn_real, hdiv_real]
    ring
  · set m := n / 2
    have hn_eq : n = 2 * m + 1 := by omega
    have hne : n % 2 ≠ 0 := by omega
    have hsh_eq : (3 * n + 1) / 2 = 3 * m + 2 := by omega
    have harg : Real.pi * (n : ℝ) / 2 = (m : ℝ) * Real.pi + Real.pi / 2 := by
      have : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hn_eq
      rw [this]
      ring
    have hcos_sq : (Real.cos ((m : ℝ) * Real.pi + Real.pi / 2)) ^ 2 = 0 := by
      rw [Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, zero_pow (by decide)]
    have hsin_sq : (Real.sin ((m : ℝ) * Real.pi + Real.pi / 2)) ^ 2 = 1 := by
      rw [Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
      exact hneg1_sq m
    rw [harg, hcos_sq, hsin_sq]
    simp only [hne, ↓reduceIte, hsh_eq]
    have hn_real : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hn_eq
    rw [hn_real]
    push_cast
    ring

/-- **Chamberland Extension Concrete Obstruction & Non-Vacuity Witness:**
    `chamberlandStep` continuously extends `shortcutStep` on all of `ℕ`, yet admits a spurious
    non-integer fixed point `x_* ∈ (1, 2)` remaining fixed away from `1` for all iterates. -/
theorem chamberlandStep_has_spurious_real_fixed_point :
    ∃ x : ℝ, x ∈ Set.Ioo (1 : ℝ) 2 ∧
      (¬ ∃ m : ℤ, (m : ℝ) = x) ∧
      ∀ k : ℕ, chamberlandStep^[k] x = x ∧ chamberlandStep^[k] x ≠ 1 :=
  continuous_shortcut_spurious_fixed_point_barrier chamberlandStep
    chamberlandStep_continuous chamberlandStep_nat

end CollatzSynthesis

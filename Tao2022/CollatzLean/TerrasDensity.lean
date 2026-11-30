import CollatzLean.MGF
import CollatzLean.ResidueTree

namespace CollatzLean

/-!
# Phase 12C: Terras's 1976 Asymptotic Natural-Density-1 Theorem & Mod-65536 Binary `DropTree`

Closes the gap between `MGF.lean` (`chernoff_terras_exponential_decay`) and `ResidueTree.lean`:

1. `iterShortcut_upper_drift` & `shrinking_implies_drops_above_six_pow`: proves that whenever
   `3 ^ oddShortcutCount k n < 2 ^ k` holds for `n ≥ 6^k`, `n` strictly drops below itself.
2. `terras_asymptotic_density_one`: formalizes **Terras's Theorem (1976)** unconditionally
   in pure Lean 4 arithmetic — for every integer `N ≥ 1`, taking modulus `2 ^ (32 * N)`
   reduces the density of non-dropping residue classes below `1 / N`.
3. `stopping_time_density_mod_65536`: replaces flat residue enumeration with a pruned binary
   suffix `DropTree` of depth `16`, certifying that **63,422 / 65,536 (96.77%)** of all residue
   classes modulo `65,536` drop unconditionally (for `m ≥ 2`), leaving only `2,114` classes.
-/

theorem oddShortcutCount_cons (k n : Nat) :
    oddShortcutCount (k + 1) n =
      (if n % 2 = 1 then 1 else 0) + oddShortcutCount k (shortcutStep n) := by
  induction k generalizing n with
  | zero =>
    simp only [oddShortcutCount, Nat.zero_add, Nat.add_zero]
    rfl
  | succ k ih =>
    have hL : oddShortcutCount (k + 1 + 1) n =
        oddShortcutCount (k + 1) n + (if (iterShortcut (k + 1) n) % 2 = 1 then 1 else 0) := rfl
    have hR : oddShortcutCount (k + 1) (shortcutStep n) =
        oddShortcutCount k (shortcutStep n) +
          (if (iterShortcut k (shortcutStep n)) % 2 = 1 then 1 else 0) := rfl
    have h1 : iterShortcut (k + 1) n = iterShortcut k (shortcutStep n) := rfl
    rw [hL, ih n, hR, h1]
    omega

/-- Upper affine drift envelope along `k` shortcut steps:
    `2 ^ k * (iterShortcut k n + 1) ≤ 3 ^ oddShortcutCount k n * (n + 2 ^ k)`. -/
theorem iterShortcut_upper_drift (k n : Nat) :
    2 ^ k * (iterShortcut k n + 1) ≤ 3 ^ oddShortcutCount k n * (n + 2 ^ k) := by
  induction k generalizing n with
  | zero =>
    simp [iterShortcut, oddShortcutCount]
  | succ k ih =>
    have ih' := ih (shortcutStep n)
    rw [oddShortcutCount_cons]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    change 2 ^ (k + 1) * (iterShortcut k (shortcutStep n) + 1) ≤ _
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · have hif : (if n % 2 = 1 then 1 else 0) = 0 := by split <;> omega
      have hs : shortcutStep n = n / 2 := by unfold shortcutStep; split <;> omega
      rw [hif, Nat.zero_add]
      have hm := Nat.mul_le_mul_left 2 ih'
      have hlin : 2 * (shortcutStep n + 2 ^ k) ≤ n + 2 ^ (k + 1) := by rw [hs, hpow]; omega
      have hr := Nat.mul_le_mul_left (3 ^ oddShortcutCount k (shortcutStep n)) hlin
      calc
        2 ^ (k + 1) * (iterShortcut k (shortcutStep n) + 1)
            = 2 * (2 ^ k * (iterShortcut k (shortcutStep n) + 1)) := by
                rw [hpow, Nat.mul_assoc]
        _ ≤ 2 * (3 ^ oddShortcutCount k (shortcutStep n) * (shortcutStep n + 2 ^ k)) := hm
        _ = 3 ^ oddShortcutCount k (shortcutStep n) * (2 * (shortcutStep n + 2 ^ k)) :=
              Nat.mul_left_comm _ _ _
        _ ≤ 3 ^ oddShortcutCount k (shortcutStep n) * (n + 2 ^ (k + 1)) := hr
    · have hif : (if n % 2 = 1 then 1 else 0) = 1 := by split <;> omega
      have hs : shortcutStep n = (3 * n + 1) / 2 := by unfold shortcutStep; split <;> omega
      rw [hif, Nat.add_comm 1, Nat.pow_succ]
      have hm := Nat.mul_le_mul_left 2 ih'
      have h2k_pos : 1 ≤ 2 ^ k := one_le_pow_pos 2 k (by omega)
      have hlin : 2 * (shortcutStep n + 2 ^ k) ≤ 3 * (n + 2 ^ (k + 1)) := by
        rw [hs, hpow]
        omega
      have hr := Nat.mul_le_mul_left (3 ^ oddShortcutCount k (shortcutStep n)) hlin
      calc
        2 ^ (k + 1) * (iterShortcut k (shortcutStep n) + 1)
            = 2 * (2 ^ k * (iterShortcut k (shortcutStep n) + 1)) := by
                rw [hpow, Nat.mul_assoc]
        _ ≤ 2 * (3 ^ oddShortcutCount k (shortcutStep n) * (shortcutStep n + 2 ^ k)) := hm
        _ = 3 ^ oddShortcutCount k (shortcutStep n) * (2 * (shortcutStep n + 2 ^ k)) :=
              Nat.mul_left_comm _ _ _
        _ ≤ 3 ^ oddShortcutCount k (shortcutStep n) * (3 * (n + 2 ^ (k + 1))) := hr
        _ = (3 ^ oddShortcutCount k (shortcutStep n) * 3) * (n + 2 ^ (k + 1)) :=
              (Nat.mul_assoc _ 3 _).symm

private theorem pow_le_pow_exp_td {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) :
    b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpow : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b (e2 - e1) hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpow
  omega

/-- Above `6^k`, any shrinking `k`-step shortcut parity vector forces strict stopping-time descent. -/
theorem shrinking_implies_drops_above_six_pow (k n : Nat) (_hk : 1 ≤ k)
    (hshrink : 3 ^ oddShortcutCount k n < 2 ^ k) (hn : 6 ^ k ≤ n) :
    ∃ s, 1 ≤ iterCollatz s n ∧ iterCollatz s n < n := by
  have hdr := iterShortcut_upper_drift k n
  have ho_le : oddShortcutCount k n ≤ k := oddShortcutCount_le k n
  have h3_le : 3 ^ oddShortcutCount k n ≤ 3 ^ k := pow_le_pow_exp_td (by omega) ho_le
  have h6_eq : 3 ^ k * 2 ^ k = 6 ^ k := by
    rw [← Nat.mul_pow]
  have hprod2 : 3 ^ oddShortcutCount k n * 2 ^ k ≤ n := by
    calc
      3 ^ oddShortcutCount k n * 2 ^ k ≤ 3 ^ k * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) h3_le
      _ = 6 ^ k := h6_eq
      _ ≤ n := hn
  have hle_2k : 3 ^ oddShortcutCount k n ≤ 2 ^ k - 1 := by omega
  have hprod_n : 3 ^ oddShortcutCount k n * n ≤ (2 ^ k - 1) * n :=
    Nat.mul_le_mul_right n hle_2k
  have h2k_pos : 1 ≤ 2 ^ k := one_le_pow_pos 2 k (by omega)
  have hsub_mul : (2 ^ k - 1) * n = 2 ^ k * n - n := by
    rw [Nat.sub_mul, Nat.one_mul]
  have h6_pos : 1 ≤ 6 ^ k := one_le_pow_pos 6 k (by omega)
  have hle_n_mul : n ≤ 2 ^ k * n := by
    calc
      n = 1 * n := (Nat.one_mul n).symm
      _ ≤ 2 ^ k * n := Nat.mul_le_mul_right n h2k_pos
  have hcomb : 2 ^ k * (iterShortcut k n + 1) ≤ 2 ^ k * n := by
    calc
      2 ^ k * (iterShortcut k n + 1) ≤ 3 ^ oddShortcutCount k n * (n + 2 ^ k) := hdr
      _ = 3 ^ oddShortcutCount k n * n + 3 ^ oddShortcutCount k n * 2 ^ k := Nat.mul_add _ _ _
      _ ≤ (2 ^ k * n - n) + n := Nat.add_le_add (by rw [← hsub_mul]; exact hprod_n) hprod2
      _ = 2 ^ k * n := Nat.sub_add_cancel hle_n_mul
  have hlt : iterShortcut k n < n := by
    have h2k_gt : 0 < 2 ^ k := by omega
    have hsucc : iterShortcut k n + 1 ≤ n := Nat.le_of_mul_le_mul_left hcomb h2k_gt
    omega
  obtain ⟨s, hs⟩ := iterShortcut_embeds k n
  exact ⟨s, iterCollatz_pos s n (by omega), by rw [hs]; exact hlt⟩

private theorem binom_first_order (a d m : Nat) (hm : 1 ≤ m) :
    a ^ m + m * d * a ^ (m - 1) ≤ (a + d) ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
    | succ m' =>
      have ih' := ih (by omega)
      have hm_sub : m' + 1 - 1 = m' := by omega
      have hsucc_sub : m' + 2 - 1 = m' + 1 := by omega
      rw [hm_sub] at ih'
      rw [hsucc_sub, Nat.pow_succ (a + d) (m' + 1)]
      have hmul := Nat.mul_le_mul_right (a + d) ih'
      have hp1 : a ^ (m' + 1) * a = a ^ (m' + 2) := (Nat.pow_succ a (m' + 1)).symm
      have hp2 : a ^ m' * a = a ^ (m' + 1) := (Nat.pow_succ a m').symm
      have hterm : ((m' + 1) * d * a ^ m') * a = (m' + 1) * d * a ^ (m' + 1) := by
        rw [Nat.mul_assoc ((m' + 1) * d) (a ^ m') a, hp2]
      have hsum_d :
          a ^ (m' + 1) * d + (m' + 1) * d * a ^ (m' + 1) = (m' + 2) * d * a ^ (m' + 1) := by
        calc
          a ^ (m' + 1) * d + (m' + 1) * d * a ^ (m' + 1)
              = d * a ^ (m' + 1) + (m' + 1) * d * a ^ (m' + 1) := by rw [Nat.mul_comm _ d]
          _ = (d + (m' + 1) * d) * a ^ (m' + 1) := (Nat.add_mul d ((m' + 1) * d) _).symm
          _ = (1 * d + (m' + 1) * d) * a ^ (m' + 1) := by rw [Nat.one_mul]
          _ = ((1 + (m' + 1)) * d) * a ^ (m' + 1) := by rw [← Nat.add_mul]
          _ = (m' + 2) * d * a ^ (m' + 1) := by rw [Nat.add_comm 1 (m' + 1)]
      have hdist :
          (a ^ (m' + 1) + (m' + 1) * d * a ^ m') * (a + d) =
            a ^ (m' + 2) + (m' + 2) * d * a ^ (m' + 1) + ((m' + 1) * d * a ^ m') * d := by
        calc
          (a ^ (m' + 1) + (m' + 1) * d * a ^ m') * (a + d)
              = (a ^ (m' + 1) + (m' + 1) * d * a ^ m') * a +
                  (a ^ (m' + 1) + (m' + 1) * d * a ^ m') * d := Nat.mul_add _ a d
          _ = (a ^ (m' + 1) * a + ((m' + 1) * d * a ^ m') * a) +
                  (a ^ (m' + 1) * d + ((m' + 1) * d * a ^ m') * d) := by
                rw [Nat.add_mul (a ^ (m' + 1)) ((m' + 1) * d * a ^ m') a,
                    Nat.add_mul (a ^ (m' + 1)) ((m' + 1) * d * a ^ m') d]
          _ = a ^ (m' + 2) + (a ^ (m' + 1) * d + (m' + 1) * d * a ^ (m' + 1)) +
                  ((m' + 1) * d * a ^ m') * d := by
                rw [hp1, hterm]; omega
          _ = a ^ (m' + 2) + (m' + 2) * d * a ^ (m' + 1) + ((m' + 1) * d * a ^ m') * d := by
                rw [hsum_d]
      have hm_eq : m' + 1 + 1 = m' + 2 := rfl
      rw [hm_eq]
      rw [hdist] at hmul
      exact Nat.le_trans (Nat.le_add_right _ (((m' + 1) * d * a ^ m') * d)) hmul

/-- Terras's 1976 Natural-Density-1 Stopping-Time Theorem:
    for every `N ≥ 1`, taking modulus `2 ^ (32 * N)` drives the fraction of non-shrinking residue
    classes below `1 / N`, and every integer `n ≥ 6 ^ (32 * N)` outside that sparse set drops
    strictly below itself in finitely many Collatz steps. -/
theorem terras_asymptotic_density_one (N : Nat) (hN : 1 ≤ N) :
    N * countBelow (nonShrinking8m (4 * N)) (2 ^ (32 * N)) ≤ 2 ^ (32 * N) ∧
    ∀ n, 6 ^ (32 * N) ≤ n →
      nonShrinking8m (4 * N) (n % 2 ^ (32 * N)) = false →
      ∃ s, 1 ≤ iterCollatz s n ∧ iterCollatz s n < n := by
  have hm_pos : 1 ≤ 4 * N := by omega
  have hbin := binom_first_order 65536 18839 (4 * N) hm_pos
  have hsum : 65536 + 18839 = 84375 := rfl
  rw [hsum] at hbin
  have hsplit : 4 * N = (4 * N - 1) + 1 := by omega
  have hN_pow : N * 65536 ^ (4 * N) ≤ 84375 ^ (4 * N) := by
    have hcoeff : N * 65536 ≤ (4 * N) * 18839 := by omega
    have hmul_pow : (N * 65536) * 65536 ^ (4 * N - 1) ≤ ((4 * N) * 18839) * 65536 ^ (4 * N - 1) :=
      Nat.mul_le_mul_right _ hcoeff
    have hpow_split : 65536 ^ (4 * N) = 65536 * 65536 ^ (4 * N - 1) := by
      calc
        65536 ^ (4 * N) = 65536 ^ ((4 * N - 1) + 1) := by rw [← hsplit]
        _ = 65536 ^ (4 * N - 1) * 65536 := Nat.pow_succ 65536 (4 * N - 1)
        _ = 65536 * 65536 ^ (4 * N - 1) := Nat.mul_comm _ 65536
    have hLHS : N * 65536 ^ (4 * N) = (N * 65536) * 65536 ^ (4 * N - 1) := by
      rw [hpow_split, Nat.mul_assoc]
    rw [hLHS]
    exact Nat.le_trans hmul_pow (Nat.le_trans (Nat.le_add_left _ (65536 ^ (4 * N))) hbin)
  have hchern := chernoff_terras_exponential_decay (4 * N)
  have hk_eq : 8 * (4 * N) = 32 * N := by omega
  rw [hk_eq] at hchern
  have hdens : N * countBelow (nonShrinking8m (4 * N)) (2 ^ (32 * N)) ≤ 2 ^ (32 * N) := by
    have hm1 : (N * 65536 ^ (4 * N)) * countBelow (nonShrinking8m (4 * N)) (2 ^ (32 * N)) ≤
        84375 ^ (4 * N) * countBelow (nonShrinking8m (4 * N)) (2 ^ (32 * N)) :=
      Nat.mul_le_mul_right _ hN_pow
    have htot := Nat.le_trans hm1 hchern
    have hreord :
        (N * 65536 ^ (4 * N)) * countBelow (nonShrinking8m (4 * N)) (2 ^ (32 * N)) =
          65536 ^ (4 * N) * (N * countBelow (nonShrinking8m (4 * N)) (2 ^ (32 * N))) := by
      calc
        (N * 65536 ^ (4 * N)) * countBelow (nonShrinking8m (4 * N)) (2 ^ (32 * N))
            = (65536 ^ (4 * N) * N) * countBelow (nonShrinking8m (4 * N)) (2 ^ (32 * N)) := by
                rw [Nat.mul_comm N]
        _ = 65536 ^ (4 * N) * (N * countBelow (nonShrinking8m (4 * N)) (2 ^ (32 * N))) :=
              Nat.mul_assoc _ _ _
    rw [hreord] at htot
    have hpos65 : 0 < 65536 ^ (4 * N) := one_le_pow_pos 65536 (4 * N) (by omega)
    exact Nat.le_of_mul_le_mul_left htot hpos65
  refine ⟨hdens, ?_⟩
  intro n hn hnon
  simp only [nonShrinking8m, decide_eq_false_iff_not] at hnon
  rw [hk_eq] at hnon
  have hcongr := oddShortcutCount_congr (32 * N) n (n % 2 ^ (32 * N)) (Nat.mod_mod n _).symm
  rw [← hcongr] at hnon
  have hshrink : 3 ^ oddShortcutCount (32 * N) n < 2 ^ (32 * N) := by omega
  exact shrinking_implies_drops_above_six_pow (32 * N) n (by omega) hshrink hn

/-- Local suffix check in the pruned binary `DropTree`. -/
def nodeDrops (fuel modPow r : Nat) : Bool :=
  (modPow == 2 && r == 0) || (modPow == 4 && r == 1) || affineDrops fuel modPow r modPow r

/-- Recursive pruned binary `DropTree` evaluating whether `m` is certified to drop within `d` suffix splittings. -/
def treeDrops : Nat → Nat → Nat → Nat → Bool
  | 0, fuel, modPow, m => nodeDrops fuel modPow (m % modPow)
  | d + 1, fuel, modPow, m =>
    if nodeDrops fuel modPow (m % modPow) then true
    else treeDrops d fuel (2 * modPow) m

/-- Exact survivor count (`mod 2^d`) in the pruned binary `DropTree` below `(modPow, r)`. -/
def treeSurvCount : Nat → Nat → Nat → Nat → Nat
  | 0, fuel, modPow, r => if nodeDrops fuel modPow r then 0 else 1
  | d + 1, fuel, modPow, r =>
    if nodeDrops fuel modPow r then 0
    else treeSurvCount d fuel (2 * modPow) r + treeSurvCount d fuel (2 * modPow) (r + modPow)

private theorem nodeDrops_sound (fuel modPow m : Nat) (_hmod : 0 < modPow) (hm2 : 2 ≤ m)
    (h : nodeDrops fuel modPow (m % modPow) = true) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  simp only [nodeDrops, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨hm2_eq, hr0⟩ | ⟨hm4_eq, hr1⟩) | haff
  · rw [hm2_eq] at hr0
    exact ⟨1, iterCollatz_pos 1 m (by omega), even_drops_in_one m hm2 hr0⟩
  · rw [hm4_eq] at hr1
    have hm5 : 5 ≤ m := by omega
    exact ⟨3, iterCollatz_pos 3 m (by omega), mod4_eq_one_drops_in_three m hm5 hr1⟩
  · have hdm : modPow * (m / modPow) + m % modPow = m := Nat.div_add_mod m modPow
    have hdrop := affineDrops_sound fuel modPow (m % modPow) (m / modPow) haff
    rw [hdm] at hdrop
    exact hdrop

/-- Every residue class accepted by `treeDrops` drops unconditionally below itself for all `m ≥ 2`. -/
theorem treeDrops_sound (d fuel modPow m : Nat) (_hmod : 0 < modPow) (hm2 : 2 ≤ m)
    (h : treeDrops d fuel modPow m = true) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  induction d generalizing modPow with
  | zero =>
    exact nodeDrops_sound fuel modPow m (by omega) hm2 h
  | succ d ih =>
    simp only [treeDrops] at h
    cases hnd : nodeDrops fuel modPow (m % modPow)
    · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (2 * modPow) (by omega) h
    · exact nodeDrops_sound fuel modPow m (by omega) hm2 hnd

private theorem countBelow_even_odd (P : Nat → Bool) (N : Nat) :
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

private theorem countBelow_complement (P : Nat → Bool) (N : Nat) :
    countBelow P N + countBelow (fun i => !P i) N = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [countBelow]
    by_cases h1 : P N = true <;> simp [h1] <;> omega

private theorem countBelow_not_treeDrops_eq (d fuel modPow r : Nat) (hr : r < modPow) :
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
    rw [hpow, countBelow_even_odd]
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

private theorem treeSurvCount_false (d fuel modPow r : Nat) (h : nodeDrops fuel modPow r = false) :
    treeSurvCount (d + 1) fuel modPow r =
      treeSurvCount d fuel (2 * modPow) r + treeSurvCount d fuel (2 * modPow) (r + modPow) := by
  simp [treeSurvCount, h]

private theorem treeSurvCount_true (d fuel modPow r : Nat) (h : nodeDrops fuel modPow r = true) :
    treeSurvCount (d + 1) fuel modPow r = 0 := by
  simp [treeSurvCount, h]

set_option maxRecDepth 20000 in
private theorem surv_16_7 : treeSurvCount 12 18 16 7 = 395 := by decide

set_option maxRecDepth 20000 in
private theorem surv_16_11 : treeSurvCount 12 18 16 11 = 395 := by decide

set_option maxRecDepth 20000 in
private theorem surv_32_15 : treeSurvCount 11 18 32 15 = 395 := by decide

set_option maxRecDepth 20000 in
private theorem surv_64_31 : treeSurvCount 10 18 64 31 = 316 := by decide

set_option maxRecDepth 20000 in
private theorem surv_64_63 : treeSurvCount 10 18 64 63 = 613 := by decide

private theorem treeSurvCount_root_val : treeSurvCount 16 18 1 0 = 2114 := by
  have h1 : nodeDrops 18 1 0 = false := by decide
  have h2_0 : nodeDrops 18 2 0 = true := by decide
  have h2_1 : nodeDrops 18 2 1 = false := by decide
  have h4_1 : nodeDrops 18 4 1 = true := by decide
  have h4_3 : nodeDrops 18 4 3 = false := by decide
  have h8_3 : nodeDrops 18 8 3 = false := by decide
  have h8_7 : nodeDrops 18 8 7 = false := by decide
  have h16_3 : nodeDrops 18 16 3 = true := by decide
  have h16_15 : nodeDrops 18 16 15 = false := by decide
  have h32_31 : nodeDrops 18 32 31 = false := by decide
  have h16_0 : treeSurvCount 13 18 8 3 =
      treeSurvCount 12 18 16 3 + treeSurvCount 12 18 16 11 := by
    have e := treeSurvCount_false 12 18 8 3 h8_3
    have ha : (2 * 8 : Nat) = 16 := rfl
    have hb : (3 + 8 : Nat) = 11 := rfl
    rw [ha, hb] at e
    exact e
  have h16_1 : treeSurvCount 13 18 8 7 =
      treeSurvCount 12 18 16 7 + treeSurvCount 12 18 16 15 := by
    have e := treeSurvCount_false 12 18 8 7 h8_7
    have ha : (2 * 8 : Nat) = 16 := rfl
    have hb : (7 + 8 : Nat) = 15 := rfl
    rw [ha, hb] at e
    exact e
  have h16_15_split : treeSurvCount 12 18 16 15 =
      treeSurvCount 11 18 32 15 +
      (treeSurvCount 10 18 64 31 + treeSurvCount 10 18 64 63) := by
    have e1 := treeSurvCount_false 11 18 16 15 h16_15
    have ha1 : (2 * 16 : Nat) = 32 := rfl
    have hb1 : (15 + 16 : Nat) = 31 := rfl
    rw [ha1, hb1] at e1
    have e2 := treeSurvCount_false 10 18 32 31 h32_31
    have ha2 : (2 * 32 : Nat) = 64 := rfl
    have hb2 : (31 + 32 : Nat) = 63 := rfl
    rw [ha2, hb2] at e2
    rw [e1, e2]
  have h16_3_zero : treeSurvCount 12 18 16 3 = 0 :=
    treeSurvCount_true 11 18 16 3 h16_3
  have htop1 : treeSurvCount 16 18 1 0 =
      treeSurvCount 15 18 2 0 + treeSurvCount 15 18 2 1 := by
    have e := treeSurvCount_false 15 18 1 0 h1
    have ha : (2 * 1 : Nat) = 2 := rfl
    have hb : (0 + 1 : Nat) = 1 := rfl
    rw [ha, hb] at e
    exact e
  have h20_zero : treeSurvCount 15 18 2 0 = 0 := treeSurvCount_true 14 18 2 0 h2_0
  have htop2 : treeSurvCount 15 18 2 1 =
      treeSurvCount 14 18 4 1 + treeSurvCount 14 18 4 3 := by
    have e := treeSurvCount_false 14 18 2 1 h2_1
    have ha : (2 * 2 : Nat) = 4 := rfl
    have hb : (1 + 2 : Nat) = 3 := rfl
    rw [ha, hb] at e
    exact e
  have h41_zero : treeSurvCount 14 18 4 1 = 0 := treeSurvCount_true 13 18 4 1 h4_1
  have htop3 : treeSurvCount 14 18 4 3 =
      treeSurvCount 13 18 8 3 + treeSurvCount 13 18 8 7 := by
    have e := treeSurvCount_false 13 18 4 3 h4_3
    have ha : (2 * 4 : Nat) = 8 := rfl
    have hb : (3 + 4 : Nat) = 7 := rfl
    rw [ha, hb] at e
    exact e
  rw [htop1, h20_zero, Nat.zero_add, htop2, h41_zero, Nat.zero_add, htop3]
  rw [h16_0, h16_1, h16_3_zero, Nat.zero_add, h16_15_split]
  rw [surv_16_7, surv_16_11, surv_32_15, surv_64_31, surv_64_63]

/-- Certified `96.77%` (`63,422 / 65,536`) Stopping-Time Density Theorem modulo `65,536`:
    the pruned depth-16 binary `DropTree` certifies `63,422` dropping classes (`2,114` survivors),
    and every integer `m ≥ 2` falling outside those `2,114` classes drops below `m`. -/
theorem stopping_time_density_mod_65536 :
    countBelow (fun r => !treeDrops 16 18 1 r) 65536 = 2114 ∧
    countBelow (treeDrops 16 18 1) 65536 = 63422 ∧
    ∀ m, 2 ≤ m → treeDrops 16 18 1 m = true →
      ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have hsurv : countBelow (fun r => !treeDrops 16 18 1 r) 65536 = 2114 := by
    have hc := countBelow_not_treeDrops_eq 16 18 1 0 (by omega)
    have hfun : (fun q => !treeDrops 16 18 1 (1 * q + 0)) = (fun r => !treeDrops 16 18 1 r) := by
      funext q
      simp
    have h216 : 2 ^ 16 = 65536 := rfl
    rw [hfun, h216] at hc
    rw [hc, treeSurvCount_root_val]
  have hcomp := countBelow_complement (treeDrops 16 18 1) 65536
  have hdrop : countBelow (treeDrops 16 18 1) 65536 = 63422 := by omega
  refine ⟨hsurv, hdrop, ?_⟩
  intro m hm2 hm_tree
  exact treeDrops_sound 16 18 1 m (by omega) hm2 hm_tree

end CollatzLean

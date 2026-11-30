/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.TaoSyracuseWindow
import CollatzAnalytic.SyracuseFourierRecurrence
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CollatzAnalytic

open scoped BigOperators
open CollatzLean

noncomputable section

/-!
# Tao (2022), Sections 2 & 4 (Lemmas 2.1–2.2, 6.2 & `3`-adic Offset Concentration): `Geom(1/2)` Concentration, `2^K` Cylinders, & `ℤ/3^nℤ` Offset Injectivity

Implements Milestone `M2` of the Tao (2019) (`tao2019` in `references.md`) formalization pipeline:

1. **Exact `2`-Adic Syracuse Cylinder Bijection (`syracuseValTuple`, `iterSyracuse_cylinder_affine`,
   `exists_unique_syracuse_cylinder`, `card_syracuse_cylinder_eq_two_pow`):**
   Bridges `2^K` binary cylinders directly to exact `k`-tuples of Syracuse `2`-adic valuations `≥ 1`.
2. **Forward `ℤ/3^nℤ` Offset Map & Lemma 6.2 `ℕ`-Injectivity (`syracIterOffset`,
   `iterSyracuse_zmod_three_pow`, `syracIterOffset_append`, `syracIterScaledNat_injective`):**
   Links `iterSyracuse n x mod 3^n` to `syracIterOffset (halfMod3Pow n) (syracuseValTuple n x).reverse`,
   proves projective consistency mod `3^m` (`m ≤ n`), and formalizes Tao's Lemma 6.2 injectivity of
   rescaled Syracuse offsets on fixed-sum tuples.
3. **Rational-MGF Chernoff Concentration & `5n + 1` Slope Foil (`B-02`):**
   Proves exact exponential-moment lower and upper Chernoff bounds around `A_m ≈ 2m` on
   `Geom(1/2)^m`, proves `five_plus_one_drift_reversal_foil` (`3 < 4` vs. `4 < 5`), and includes a
   `> 2^27` cylinder non-vacuity witness.
-/

/-! ## 1. `2`-Adic Syracuse Valuation Tuples & Cylinder Bijection -/

/-- Exact `k`-tuple of Syracuse `2`-adic valuations along the orbit starting at `x`. -/
def syracuseValTuple : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => syracuseVal x :: syracuseValTuple k (syracuseStep x)

@[simp] theorem syracuseValTuple_zero (x : ℕ) : syracuseValTuple 0 x = [] := rfl

theorem syracuseValTuple_succ (k x : ℕ) :
    syracuseValTuple (k + 1) x = syracuseVal x :: syracuseValTuple k (syracuseStep x) := rfl

@[simp] theorem syracuseValTuple_length (k x : ℕ) : (syracuseValTuple k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [syracuseValTuple, ih]

theorem syracuseValTuple_sum (k x : ℕ) : (syracuseValTuple k x).sum = sumSyracuseVal k x := by
  induction k generalizing x with
  | zero => simp [syracuseValTuple, sumSyracuseVal, sumBelow]
  | succ k ih =>
    have hcomm : ∀ j, iterSyracuse (j + 1) x = iterSyracuse j (syracuseStep x) := by
      intro j
      rfl
    have hstep : sumSyracuseVal (k + 1) x = syracuseVal x + sumSyracuseVal k (syracuseStep x) := by
      clear ih
      induction k with
      | zero => simp [sumSyracuseVal, sumBelow, iterSyracuse]
      | succ k ihk =>
        rw [sumSyracuseVal_succ, ihk, sumSyracuseVal_succ (k) (syracuseStep x)]
        have hEq : iterSyracuse (k + 1) x = iterSyracuse k (syracuseStep x) := rfl
        rw [hEq, Nat.add_assoc]
    rw [syracuseValTuple_succ, List.sum_cons, ih (syracuseStep x), hstep]

theorem syracuseValTuple_succ_right (k x : ℕ) :
    syracuseValTuple (k + 1) x = syracuseValTuple k x ++ [syracuseVal (iterSyracuse k x)] := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [syracuseValTuple_succ, ih (syracuseStep x), ← List.cons_append]
    rfl

theorem syracuseValTuple_add (a b x : ℕ) :
    syracuseValTuple (a + b) x = syracuseValTuple a x ++ syracuseValTuple b (iterSyracuse a x) := by
  induction a generalizing x with
  | zero => simp [iterSyracuse]
  | succ a ih =>
    rw [Nat.succ_add, syracuseValTuple_succ, ih (syracuseStep x), ← List.cons_append]
    rfl

theorem syracuseVal_pos_of_odd {x : ℕ} (hx : x % 2 = 1) : 1 ≤ syracuseVal x := by
  have hfact := two_pow_val2_mul_oddPart (3 * x + 1) (by omega)
  change 2 ^ syracuseVal x * syracuseStep x = 3 * x + 1 at hfact
  by_contra h0
  have hv0 : syracuseVal x = 0 := by omega
  rw [hv0, pow_zero, one_mul] at hfact
  have hodd := syracuseStep_odd x
  omega

theorem syracuseValTuple_pos {k x : ℕ} (hx : x % 2 = 1) :
    ∀ a ∈ syracuseValTuple k x, 1 ≤ a := by
  induction k generalizing x with
  | zero =>
    intro a ha
    simp at ha
  | succ k ih =>
    intro a ha
    rw [syracuseValTuple_succ, List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact syracuseVal_pos_of_odd hx
    · exact ih (syracuseStep_odd x) a hmem

theorem iterSyracuse_cylinder_affine (k r q : ℕ) :
    iterSyracuse k (2 ^ (sumSyracuseVal k r + 1) * q + r) = 2 * 3 ^ k * q + iterSyracuse k r := by
  have hlt : sumSyracuseVal k r < sumSyracuseVal k r + 1 := by omega
  have hid := iterSyracuse_two_pow_add_of_sumVal_lt k (sumSyracuseVal k r + 1) q r hlt
  have hsub : sumSyracuseVal k r + 1 - sumSyracuseVal k r = 1 := by omega
  rw [hsub, pow_one] at hid
  rw [hid]
  ring

theorem syracuseValTuple_cylinder_periodic (k r q : ℕ) :
    syracuseValTuple k (2 ^ (sumSyracuseVal k r + 1) * q + r) = syracuseValTuple k r := by
  induction k generalizing r q with
  | zero => rfl
  | succ k ih =>
    have h1 : sumSyracuseVal (k + 1) r = syracuseVal r + sumSyracuseVal k (syracuseStep r) := by
      have h := syracuseValTuple_sum (k + 1) r
      rw [syracuseValTuple_succ, List.sum_cons, syracuseValTuple_sum] at h
      exact h.symm
    have hv : syracuseVal r < sumSyracuseVal (k + 1) r + 1 := by omega
    have hstep := syracuseStep_two_pow_add_of_val_lt (sumSyracuseVal (k + 1) r + 1) q r hv
    have hsub : sumSyracuseVal (k + 1) r + 1 - syracuseVal r =
        sumSyracuseVal k (syracuseStep r) + 1 := by omega
    have hstep_eq :
        syracuseStep (2 ^ (sumSyracuseVal (k + 1) r + 1) * q + r) =
          2 ^ (sumSyracuseVal k (syracuseStep r) + 1) * (3 * q) + syracuseStep r := by
      rw [hstep.2, hsub]
    rw [syracuseValTuple_succ, syracuseValTuple_succ, hstep.1, hstep_eq, ih (syracuseStep r) (3 * q)]

private theorem two_dvd_pow_of_pos {a : ℕ} (ha : 1 ≤ a) : ∃ t, 2 ^ a = 2 * t := by
  refine ⟨2 ^ (a - 1), ?_⟩
  rw [show 2 ^ a = 2 ^ ((a - 1) + 1) from congrArg (2 ^ ·) (by omega), pow_succ', Nat.mul_comm]

private theorem two_pow_mul_odd_eq_cancel :
    ∀ {a₁ a₂ m₁ m₂ : ℕ}, m₁ % 2 = 1 → m₂ % 2 = 1 →
      2 ^ a₁ * m₁ = 2 ^ a₂ * m₂ → a₁ = a₂ ∧ m₁ = m₂ := by
  intro a₁
  induction a₁ with
  | zero =>
    intro a₂ m₁ m₂ hm1 hm2 heq
    cases a₂ with
    | zero =>
      simp only [pow_zero, one_mul] at heq
      exact ⟨rfl, heq⟩
    | succ a₂' =>
      rw [pow_zero, one_mul, pow_succ'] at heq
      have hev : 2 * (2 ^ a₂' * m₂) = m₁ := by linarith
      omega
  | succ a₁' ih =>
    intro a₂ m₁ m₂ hm1 hm2 heq
    cases a₂ with
    | zero =>
      rw [pow_zero, one_mul, pow_succ'] at heq
      have hev : 2 * (2 ^ a₁' * m₁) = m₂ := by linarith
      omega
    | succ a₂' =>
      rw [pow_succ', pow_succ'] at heq
      have heq' : 2 ^ a₁' * m₁ = 2 ^ a₂' * m₂ := by nlinarith
      obtain ⟨ha, hm⟩ := ih hm1 hm2 heq'
      exact ⟨congrArg Nat.succ ha, hm⟩

private theorem val2_oddPart_eq_of_mul_odd {a u n : ℕ} (hu : u % 2 = 1) (hn : 2 ^ a * u = n) :
    val2 n = a ∧ oddPart n = u := by
  have hpos : 0 < n := by
    have : 0 < 2 ^ a := Nat.pow_pos (by decide)
    have : 0 < u := by omega
    nlinarith
  have hfact := two_pow_val2_mul_oddPart n hpos
  have hodd_n : oddPart n % 2 = 1 := oddPart_odd n hpos
  obtain ⟨ha, hu_eq⟩ := two_pow_mul_odd_eq_cancel hodd_n hu (hfact.trans hn.symm)
  exact ⟨ha, hu_eq⟩

private theorem syracuseVal_step_mod_of_mod_eq {W x y : ℕ} (hW : syracuseVal x < W)
    (hmod : x % 2 ^ W = y % 2 ^ W) :
    syracuseVal x = syracuseVal y ∧
      syracuseStep x % 2 ^ (W - syracuseVal x) = syracuseStep y % 2 ^ (W - syracuseVal x) := by
  set qx : ℕ := x / 2 ^ W
  set qy : ℕ := y / 2 ^ W
  have hx_decomp : x = 2 ^ W * qx + x % 2 ^ W := (Nat.div_add_mod x (2 ^ W)).symm
  have hy_decomp : y = 2 ^ W * qy + y % 2 ^ W := (Nat.div_add_mod y (2 ^ W)).symm
  set a : ℕ := syracuseVal x
  set r : ℕ := x % 2 ^ W
  have hr_y : y % 2 ^ W = r := hmod.symm
  have hx_fact : 2 ^ a * syracuseStep x = 3 * x + 1 :=
    two_pow_val2_mul_oddPart (3 * x + 1) (by omega)
  have hx_odd : syracuseStep x % 2 = 1 := syracuseStep_odd x
  have hWa : W = a + (W - a) := (Nat.add_sub_cancel' hW.le).symm
  have h2W_split : 2 ^ W = 2 ^ a * 2 ^ (W - a) := by
    conv_lhs => rw [hWa, pow_add]
  have hr_mod : 2 ^ a ∣ 3 * r + 1 := by
    have h1 : 2 ^ a ∣ 3 * x + 1 := ⟨syracuseStep x, hx_fact.symm⟩
    have h2 : 3 * x + 1 = 2 ^ a * (2 ^ (W - a) * (3 * qx)) + (3 * r + 1) := by
      conv_lhs => rw [hx_decomp, h2W_split]
      ring
    have hdiv : 2 ^ a ∣ 2 ^ a * (2 ^ (W - a) * (3 * qx)) + (3 * r + 1) := h2 ▸ h1
    exact (Nat.dvd_add_right ⟨_, rfl⟩).mp hdiv
  obtain ⟨u, hu⟩ := hr_mod
  have hx_step_eq : syracuseStep x = 2 ^ (W - a) * (3 * qx) + u := by
    have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
    have hmul : 2 ^ a * syracuseStep x = 2 ^ a * (2 ^ (W - a) * (3 * qx) + u) := by
      rw [hx_fact]
      calc
        3 * x + 1 = 3 * (2 ^ W * qx + r) + 1 := by rw [← hx_decomp]
        _ = 2 ^ a * 2 ^ (W - a) * (3 * qx) + (3 * r + 1) := by rw [h2W_split]; ring
        _ = 2 ^ a * (2 ^ (W - a) * (3 * qx) + u) := by rw [hu]; ring
    exact Nat.mul_left_cancel hpos hmul
  have hW_sub_ge1 : 1 ≤ W - a := by omega
  obtain ⟨tW, htW⟩ := two_dvd_pow_of_pos hW_sub_ge1
  have hu_odd : u % 2 = 1 := by
    rw [hx_step_eq, htW, mul_assoc] at hx_odd
    omega
  have hy_fact : 2 ^ a * (2 ^ (W - a) * (3 * qy) + u) = 3 * y + 1 := by
    calc
      2 ^ a * (2 ^ (W - a) * (3 * qy) + u)
          = 2 ^ a * 2 ^ (W - a) * (3 * qy) + 2 ^ a * u := by ring
      _ = 3 * (2 ^ W * qy + r) + 1 := by rw [← h2W_split, ← hu]; ring
      _ = 3 * y + 1 := by rw [← hr_y, ← hy_decomp]
  have hy_odd_fac : (2 ^ (W - a) * (3 * qy) + u) % 2 = 1 := by
    rw [htW, mul_assoc]; omega
  have hvo := val2_oddPart_eq_of_mul_odd hy_odd_fac hy_fact
  have hval_y : syracuseVal y = a := hvo.1
  have hstep_y : syracuseStep y = 2 ^ (W - a) * (3 * qy) + u := hvo.2
  refine ⟨hval_y.symm, ?_⟩
  rw [hx_step_eq, hstep_y]
  simp [Nat.add_mod, Nat.mul_mod_right]

theorem syracuseValTuple_eq_of_mod_eq {k W x y : ℕ} (hW : sumSyracuseVal k x < W)
    (hmod : x % 2 ^ W = y % 2 ^ W) : syracuseValTuple k x = syracuseValTuple k y := by
  induction k generalizing W x y with
  | zero => rfl
  | succ k ih =>
    have hsum_step : sumSyracuseVal (k + 1) x = syracuseVal x + sumSyracuseVal k (syracuseStep x) := by
      have h := syracuseValTuple_sum (k + 1) x
      rw [syracuseValTuple_succ, List.sum_cons, syracuseValTuple_sum] at h
      exact h.symm
    have hvx : syracuseVal x < W := by omega
    have h1 := syracuseVal_step_mod_of_mod_eq hvx hmod
    have hW_step : sumSyracuseVal k (syracuseStep x) < W - syracuseVal x := by omega
    have hrec := ih hW_step h1.2
    rw [syracuseValTuple_succ, syracuseValTuple_succ, h1.1, hrec]

theorem exists_unique_syracuse_cylinder (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a) :
    ∃! r : ℕ, r < 2 ^ (as.sum + 1) ∧ r % 2 = 1 ∧ syracuseValTuple as.length r = as := by
  induction as with
  | nil =>
    refine ⟨1, ⟨by decide, by decide, rfl⟩, ?_⟩
    rintro r ⟨hr_lt, hr_odd, _⟩
    simp only [List.sum_nil, zero_add, pow_one] at hr_lt
    omega
  | cons a as' ih =>
    have ha : 1 ≤ a := has a (by simp)
    have has' : ∀ b ∈ as', 1 ≤ b := fun b hb => has b (by simp [hb])
    obtain ⟨r', hr'_prop, hr'_uniq⟩ := ih has'
    rcases hr'_prop with ⟨hr'_lt, hr'_odd, hr'_tup⟩
    set E : ℕ := a + as'.sum + 1
    have hE_pos : 1 ≤ E := by omega
    have h2E_pos : 0 < 2 ^ E := Nat.pow_pos (by decide)
    have hcop : Nat.Coprime 3 (2 ^ E) := (by decide : Nat.Coprime 3 2).pow_right E
    let u3 : (ZMod (2 ^ E))ˣ := ZMod.unitOfCoprime 3 hcop
    let targetZ : ZMod (2 ^ E) := ((2 ^ a * r' : ℕ) : ZMod (2 ^ E)) - 1
    let rZ : ZMod (2 ^ E) := ((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) * targetZ
    let r : ℕ := rZ.val
    have hr_lt : r < 2 ^ E := by
      have : NeZero (2 ^ E) := ⟨h2E_pos.ne'⟩
      exact ZMod.val_lt rZ
    have h3r_zmod : ((3 * r + 1 : ℕ) : ZMod (2 ^ E)) = ((2 ^ a * r' : ℕ) : ZMod (2 ^ E)) := by
      have : NeZero (2 ^ E) := ⟨h2E_pos.ne'⟩
      have hrZ_cast : (r : ZMod (2 ^ E)) = rZ := ZMod.natCast_zmod_val rZ
      have hu3_mul : (3 : ZMod (2 ^ E)) * ((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) = 1 := by
        change ((u3 : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) * ((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc
        ((3 * r + 1 : ℕ) : ZMod (2 ^ E))
            = (3 : ZMod (2 ^ E)) * (r : ZMod (2 ^ E)) + 1 := by push_cast; ring
        _ = (3 : ZMod (2 ^ E)) * (((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) * targetZ) + 1 := by
              rw [hrZ_cast]
        _ = ((3 : ZMod (2 ^ E)) * ((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E))) * targetZ + 1 := by
              ring
        _ = 1 * targetZ + 1 := by rw [hu3_mul]
        _ = ((2 ^ a * r' : ℕ) : ZMod (2 ^ E)) := by simp [targetZ]
    have h3r_mod : (3 * r + 1) % 2 ^ E = (2 ^ a * r') % 2 ^ E := by
      have : NeZero (2 ^ E) := ⟨h2E_pos.ne'⟩
      have hv1 : ((3 * r + 1 : ℕ) : ZMod (2 ^ E)).val = (3 * r + 1) % 2 ^ E := ZMod.val_natCast _ _
      have hv2 : ((2 ^ a * r' : ℕ) : ZMod (2 ^ E)).val = (2 ^ a * r') % 2 ^ E := ZMod.val_natCast _ _
      rw [← hv1, ← hv2, h3r_zmod]
    have hr_odd : r % 2 = 1 := by
      obtain ⟨tE, htE⟩ := two_dvd_pow_of_pos hE_pos
      obtain ⟨ta, hta⟩ := two_dvd_pow_of_pos ha
      have h2E_even : 2 ∣ 2 ^ E := ⟨tE, htE⟩
      have hmod2 : (3 * r + 1) % 2 = (2 ^ a * r') % 2 := by
        have h1 : (3 * r + 1) % 2 = ((3 * r + 1) % 2 ^ E) % 2 := (Nat.mod_mod_of_dvd _ h2E_even).symm
        have h2 : (2 ^ a * r') % 2 = ((2 ^ a * r') % 2 ^ E) % 2 := (Nat.mod_mod_of_dvd _ h2E_even).symm
        rw [h1, h3r_mod, ← h2]
      rw [hta, mul_assoc] at hmod2
      omega
    have h2E_eq : 2 ^ E = 2 ^ a * 2 ^ (as'.sum + 1) := by
      dsimp [E]
      rw [show a + as'.sum + 1 = a + (as'.sum + 1) by omega, pow_add]
    have hr'_mod_eq : (2 ^ a * r') % 2 ^ E = 2 ^ a * r' := by
      rw [Nat.mod_eq_of_lt]
      rw [h2E_eq]
      exact Nat.mul_lt_mul_of_pos_left hr'_lt (Nat.pow_pos (by decide))
    rw [hr'_mod_eq] at h3r_mod
    have h3r_eq : 3 * r + 1 = 2 ^ E * ((3 * r + 1) / 2 ^ E) + 2 ^ a * r' := by
      rw [← h3r_mod, Nat.div_add_mod]
    set q : ℕ := (3 * r + 1) / 2 ^ E
    have hstep_fac : 2 ^ a * (2 ^ (as'.sum + 1) * q + r') = 3 * r + 1 := by
      rw [h3r_eq, h2E_eq]; ring
    have hodd_step : (2 ^ (as'.sum + 1) * q + r') % 2 = 1 := by
      obtain ⟨ts, hts⟩ := two_dvd_pow_of_pos (show 1 ≤ as'.sum + 1 by omega)
      rw [hts, mul_assoc]; omega
    have hval_r : syracuseVal r = a ∧ syracuseStep r = 2 ^ (as'.sum + 1) * q + r' :=
      val2_oddPart_eq_of_mul_odd hodd_step hstep_fac
    have htup_r : syracuseValTuple (a :: as').length r = a :: as' := by
      rw [List.length_cons, syracuseValTuple_succ, hval_r.1, hval_r.2]
      have hsum_r' : sumSyracuseVal as'.length r' = as'.sum := by
        rw [← syracuseValTuple_sum, hr'_tup]
      have hper := syracuseValTuple_cylinder_periodic as'.length r' q
      rw [hsum_r'] at hper
      rw [hper, hr'_tup]
    refine ⟨r, ⟨by simpa [E, List.sum_cons, add_assoc] using hr_lt, hr_odd, htup_r⟩, ?_⟩
    rintro s ⟨hs_lt, hs_odd, hs_tup⟩
    have hs_lt' : s < 2 ^ E := by simpa [E, List.sum_cons, add_assoc] using hs_lt
    have hs_head : syracuseVal s = a := by
      rw [List.length_cons, syracuseValTuple_succ, List.cons.injEq] at hs_tup
      exact hs_tup.1
    have hs_tail : syracuseValTuple as'.length (syracuseStep s) = as' := by
      rw [List.length_cons, syracuseValTuple_succ, List.cons.injEq] at hs_tup
      exact hs_tup.2
    set u' : ℕ := syracuseStep s % 2 ^ (as'.sum + 1)
    have hu'_lt : u' < 2 ^ (as'.sum + 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hu'_odd : u' % 2 = 1 := by
      have hodd_s : syracuseStep s % 2 = 1 := syracuseStep_odd s
      obtain ⟨ts, hts⟩ := two_dvd_pow_of_pos (show 1 ≤ as'.sum + 1 by omega)
      have h2div : 2 ∣ 2 ^ (as'.sum + 1) := ⟨ts, hts⟩
      rw [show u' % 2 = syracuseStep s % 2 from Nat.mod_mod_of_dvd _ h2div]
      exact hodd_s
    have hu'_tup : syracuseValTuple as'.length u' = as' := by
      have hsum_step : sumSyracuseVal as'.length (syracuseStep s) < as'.sum + 1 := by
        rw [← syracuseValTuple_sum, hs_tail]
        omega
      have hmod_u : syracuseStep s % 2 ^ (as'.sum + 1) = u' % 2 ^ (as'.sum + 1) := by
        simp [u', Nat.mod_eq_of_lt hu'_lt]
      rw [← syracuseValTuple_eq_of_mod_eq hsum_step hmod_u, hs_tail]
    have hu'_eq : u' = r' := hr'_uniq u' ⟨hu'_lt, hu'_odd, hu'_tup⟩
    have hs_fact : 3 * s + 1 = 2 ^ a * syracuseStep s := by
      have hm := two_pow_val2_mul_oddPart (3 * s + 1) (by omega)
      change 2 ^ syracuseVal s * syracuseStep s = 3 * s + 1 at hm
      rw [hs_head] at hm
      exact hm.symm
    have hs_mod : (3 * s + 1) % 2 ^ E = 2 ^ a * r' := by
      rw [hs_fact, h2E_eq, Nat.mul_mod_mul_left, ← hu'_eq]
    have : NeZero (2 ^ E) := ⟨h2E_pos.ne'⟩
    have hs_zmod : ((3 * s + 1 : ℕ) : ZMod (2 ^ E)) = ((2 ^ a * r' : ℕ) : ZMod (2 ^ E)) := by
      rw [← ZMod.natCast_mod, hs_mod, ← ZMod.natCast_mod, hr'_mod_eq]
    have hdiff : ((3 : ZMod (2 ^ E)) * (s : ZMod (2 ^ E))) = (3 : ZMod (2 ^ E)) * (r : ZMod (2 ^ E)) := by
      have hs1 : ((3 : ZMod (2 ^ E)) * (s : ZMod (2 ^ E)) + 1) = ((2 ^ a * r' : ℕ) : ZMod (2 ^ E)) := by
        simpa [Nat.cast_add, Nat.cast_mul] using hs_zmod
      have hr1 : ((3 : ZMod (2 ^ E)) * (r : ZMod (2 ^ E)) + 1) = ((2 ^ a * r' : ℕ) : ZMod (2 ^ E)) := by
        simpa [Nat.cast_add, Nat.cast_mul] using h3r_zmod
      exact add_right_cancel (hs1.trans hr1.symm)
    have hs_r_zmod : (s : ZMod (2 ^ E)) = (r : ZMod (2 ^ E)) := by
      have hu3_eq : ((u3 : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) = 3 := rfl
      calc
        (s : ZMod (2 ^ E)) = ((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) * (3 * (s : ZMod (2 ^ E))) := by
          rw [← mul_assoc, ← hu3_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = ((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) * (3 * (r : ZMod (2 ^ E))) := by rw [hdiff]
        _ = (r : ZMod (2 ^ E)) := by
          rw [← mul_assoc, ← hu3_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have hval_eq := congrArg ZMod.val hs_r_zmod
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hs_lt', Nat.mod_eq_of_lt hr_lt] at hval_eq
    exact hval_eq

theorem card_syracuse_cylinder_eq_two_pow (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a) (K : ℕ)
    (hK : as.sum ≤ K) :
    ((Finset.range (2 ^ (K + 1))).filter
      (fun n => n % 2 = 1 ∧ syracuseValTuple as.length n = as)).card = 2 ^ (K - as.sum) := by
  obtain ⟨r₀, ⟨hr₀_lt, hr₀_odd, hr₀_tup⟩, hr₀_uniq⟩ := exists_unique_syracuse_cylinder as has
  set S : Finset ℕ := (Finset.range (2 ^ (K + 1))).filter
    (fun n => n % 2 = 1 ∧ syracuseValTuple as.length n = as)
  let f : ℕ → ℕ := fun q => 2 ^ (as.sum + 1) * q + r₀
  have hpow_split : 2 ^ (K + 1) = 2 ^ (as.sum + 1) * 2 ^ (K - as.sum) := by
    rw [← pow_add, show as.sum + 1 + (K - as.sum) = K + 1 by omega]
  have hsum_r₀ : sumSyracuseVal as.length r₀ = as.sum := by
    rw [← syracuseValTuple_sum, hr₀_tup]
  have hf_mem : ∀ q ∈ Finset.range (2 ^ (K - as.sum)), f q ∈ S := by
    intro q hq
    have hq_lt : q < 2 ^ (K - as.sum) := Finset.mem_range.mp hq
    have hfq_lt : f q < 2 ^ (K + 1) := by
      dsimp [f]
      rw [hpow_split]
      calc
        2 ^ (as.sum + 1) * q + r₀ < 2 ^ (as.sum + 1) * q + 2 ^ (as.sum + 1) := by omega
        _ = 2 ^ (as.sum + 1) * (q + 1) := by ring
        _ ≤ 2 ^ (as.sum + 1) * 2 ^ (K - as.sum) := Nat.mul_le_mul_left _ hq_lt
    have hfq_odd : f q % 2 = 1 := by
      dsimp [f]
      obtain ⟨ts, hts⟩ := two_dvd_pow_of_pos (show 1 ≤ as.sum + 1 by omega)
      rw [hts, mul_assoc]; omega
    have hfq_tup : syracuseValTuple as.length (f q) = as := by
      dsimp [f]
      have hper := syracuseValTuple_cylinder_periodic as.length r₀ q
      rw [hsum_r₀] at hper
      rw [hper, hr₀_tup]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hfq_lt, hfq_odd, hfq_tup⟩
  have hf_inj : ∀ q₁ ∈ Finset.range (2 ^ (K - as.sum)), ∀ q₂ ∈ Finset.range (2 ^ (K - as.sum)),
      f q₁ = f q₂ → q₁ = q₂ := by
    intro q₁ _ q₂ _ h
    dsimp [f] at h
    have hpos2 : 0 < (2 : ℕ) ^ (as.sum + 1) := Nat.pow_pos (by decide)
    exact Nat.mul_left_cancel hpos2 (Nat.add_right_cancel h)
  have hf_surj : ∀ n ∈ S, ∃ q ∈ Finset.range (2 ^ (K - as.sum)), f q = n := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_rng, hn_odd, hn_tup⟩
    have hn_lt : n < 2 ^ (K + 1) := Finset.mem_range.mp hn_rng
    set q : ℕ := n / 2 ^ (as.sum + 1)
    set r : ℕ := n % 2 ^ (as.sum + 1)
    have hr_lt : r < 2 ^ (as.sum + 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hr_odd : r % 2 = 1 := by
      obtain ⟨ts, hts⟩ := two_dvd_pow_of_pos (show 1 ≤ as.sum + 1 by omega)
      have h2div : 2 ∣ 2 ^ (as.sum + 1) := ⟨ts, hts⟩
      rw [show r % 2 = n % 2 from Nat.mod_mod_of_dvd _ h2div]
      exact hn_odd
    have hr_tup : syracuseValTuple as.length r = as := by
      have hsum_n : sumSyracuseVal as.length n < as.sum + 1 := by
        rw [← syracuseValTuple_sum, hn_tup]
        omega
      have hmod_nr : n % 2 ^ (as.sum + 1) = r % 2 ^ (as.sum + 1) := by
        simp [r, Nat.mod_eq_of_lt hr_lt]
      rw [← syracuseValTuple_eq_of_mod_eq hsum_n hmod_nr, hn_tup]
    have hr_eq : r = r₀ := hr₀_uniq r ⟨hr_lt, hr_odd, hr_tup⟩
    have hq_lt : q < 2 ^ (K - as.sum) := by
      rw [hpow_split] at hn_lt
      exact Nat.div_lt_of_lt_mul hn_lt
    refine ⟨q, Finset.mem_range.mpr hq_lt, ?_⟩
    dsimp [f]
    rw [← hr_eq]
    exact Nat.div_add_mod n (2 ^ (as.sum + 1))
  calc
    S.card = (Finset.image f (Finset.range (2 ^ (K - as.sum)))).card := by
      congr 1
      ext n
      constructor
      · intro hn
        obtain ⟨q, hq, hfq⟩ := hf_surj n hn
        exact Finset.mem_image.mpr ⟨q, hq, hfq⟩
      · intro hn
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
        exact hf_mem q hq
    _ = (Finset.range (2 ^ (K - as.sum))).card := Finset.card_image_of_injOn hf_inj
    _ = 2 ^ (K - as.sum) := Finset.card_range _

theorem iterSyracuse_le_affine (m n : ℕ) :
    2 ^ sumSyracuseVal m n * iterSyracuse m n ≤ 3 ^ m * n + 3 ^ m * 2 ^ sumSyracuseVal m n := by
  induction m generalizing n with
  | zero =>
    simp [sumSyracuseVal, sumBelow, iterSyracuse]
  | succ m ih =>
    have hsum_comm : sumSyracuseVal (m + 1) n = syracuseVal n + sumSyracuseVal m (syracuseStep n) := by
      have h := syracuseValTuple_sum (m + 1) n
      rw [syracuseValTuple_succ, List.sum_cons, syracuseValTuple_sum] at h
      exact h.symm
    have hstep_fac : 2 ^ syracuseVal n * syracuseStep n = 3 * n + 1 :=
      two_pow_val2_mul_oddPart (3 * n + 1) (by omega)
    have hiter_comm : iterSyracuse (m + 1) n = iterSyracuse m (syracuseStep n) := rfl
    have h1 : 2 ^ sumSyracuseVal (m + 1) n * iterSyracuse (m + 1) n =
        2 ^ syracuseVal n * (2 ^ sumSyracuseVal m (syracuseStep n) * iterSyracuse m (syracuseStep n)) := by
      rw [hsum_comm, pow_add, mul_assoc, hiter_comm]
    have h2 := Nat.mul_le_mul_left (2 ^ syracuseVal n) (ih (syracuseStep n))
    have h3 : 2 ^ syracuseVal n * (3 ^ m * syracuseStep n + 3 ^ m * 2 ^ sumSyracuseVal m (syracuseStep n)) =
        3 ^ m * (2 ^ syracuseVal n * syracuseStep n) + 3 ^ m * 2 ^ sumSyracuseVal (m + 1) n := by
      rw [hsum_comm, pow_add]
      ring
    have h4 : 1 ≤ 2 ^ sumSyracuseVal (m + 1) n := Nat.one_le_pow _ 2 (by decide)
    have h4_3 : 1 ≤ 3 ^ m := Nat.one_le_pow _ 3 (by decide)
    have h5 : 3 ^ m * (3 * n + 1) + 3 ^ m * 2 ^ sumSyracuseVal (m + 1) n ≤
        3 ^ (m + 1) * n + 3 ^ (m + 1) * 2 ^ sumSyracuseVal (m + 1) n := by
      rw [pow_succ']
      nlinarith
    exact le_trans (le_trans (le_of_eq h1) h2) (le_trans (le_of_eq h3) (le_trans (by rw [hstep_fac]) h5))

/-! ## 2. Forward `ℤ/3^nℤ` Offset Map & Fixed-`(length, sum)` `ℕ`-Injectivity -/

/-- Forward Syracuse offset map `F(a₁..a_n) = ∑_{i=1}^n 3^(i-1) * h^(a₁+..+a_i)` over a ring `R`. -/
def syracIterOffset {R : Type*} [CommRing R] (h : R) : List ℕ → R
  | [] => 0
  | a :: l => h ^ a * (1 + 3 * syracIterOffset h l)

@[simp] theorem syracIterOffset_nil {R : Type*} [CommRing R] (h : R) :
    syracIterOffset h [] = 0 := rfl

theorem syracIterOffset_cons {R : Type*} [CommRing R] (h : R) (a : ℕ) (l : List ℕ) :
    syracIterOffset h (a :: l) = h ^ a * (1 + 3 * syracIterOffset h l) := rfl

theorem map_syracIterOffset {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (h : R)
    (l : List ℕ) :
    f (syracIterOffset h l) = syracIterOffset (f h) l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [syracIterOffset_cons, ih, map_ofNat]

theorem syracIterOffset_append {R : Type*} [CommRing R] (h : R) (l₁ l₂ : List ℕ) :
    syracIterOffset h (l₁ ++ l₂) =
      syracIterOffset h l₁ + 3 ^ l₁.length * h ^ l₁.sum * syracIterOffset h l₂ := by
  induction l₁ with
  | nil => simp [syracIterOffset]
  | cons a l₁ ih =>
    simp only [List.cons_append, syracIterOffset_cons, ih, List.length_cons, List.sum_cons,
      pow_add, pow_succ]
    ring

theorem syracIterOffset_snoc {R : Type*} [CommRing R] (h : R) (l : List ℕ) (a : ℕ) :
    syracIterOffset h (l ++ [a]) = syracIterOffset h l + 3 ^ l.length * h ^ (l.sum + a) := by
  rw [syracIterOffset_append, syracIterOffset_cons, syracIterOffset_nil,
    mul_zero, add_zero, mul_one, mul_assoc, ← pow_add]

theorem syracIterOffset_mod_three_ne_zero (l : List ℕ) (hl : l ≠ []) :
    syracIterOffset (2 : ZMod 3) l ≠ 0 := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    rw [syracIterOffset_cons]
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, add_zero, mul_one]
    have hu : (2 : ZMod 3) ^ a * (2 : ZMod 3) ^ a = 1 := by
      rw [← mul_pow]
      have : (2 : ZMod 3) * 2 = 1 := by decide
      rw [this, one_pow]
    intro h0
    have h1 : (2 : ZMod 3) ^ a * (2 : ZMod 3) ^ a = 0 := by rw [h0, zero_mul]
    rw [hu] at h1
    exact (by decide : (1 : ZMod 3) ≠ 0) h1

private theorem iterSyracuse_succ_left (k x : ℕ) :
    iterSyracuse (k + 1) x = syracuseStep (iterSyracuse k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (syracuseStep x)

/-- Exact congruence `(iterSyracuse n x : ZMod (3 ^ n)) = syracIterOffset (halfMod3Pow n) (syracuseValTuple n x).reverse`. -/
theorem iterSyracuse_zmod_three_pow (n x : ℕ) :
    (iterSyracuse n x : ZMod (3 ^ n)) =
      syracIterOffset (halfMod3Pow n) (syracuseValTuple n x).reverse := by
  induction n generalizing x with
  | zero =>
    change ((iterSyracuse 0 x : ℕ) : ZMod 1) = syracIterOffset (halfMod3Pow 0) (syracuseValTuple 0 x).reverse
    exact Subsingleton.elim _ _
  | succ k ih =>
    have hsucc : iterSyracuse (k + 1) x = syracuseStep (iterSyracuse k x) :=
      iterSyracuse_succ_left k x
    have hfac : 2 ^ syracuseVal (iterSyracuse k x) * iterSyracuse (k + 1) x =
        3 * iterSyracuse k x + 1 := by
      rw [hsucc]
      exact two_pow_val2_mul_oddPart (3 * iterSyracuse k x + 1) (by omega)
    have htup : (syracuseValTuple (k + 1) x).reverse =
        syracuseVal (iterSyracuse k x) :: (syracuseValTuple k x).reverse := by
      rw [syracuseValTuple_succ_right, List.reverse_append]
      rfl
    let φ : ZMod (3 ^ (k + 1)) →+* ZMod (3 ^ k) :=
      ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))
    have hφ_half : φ (halfMod3Pow (k + 1)) = halfMod3Pow k := by
      have hmul : φ (2 * halfMod3Pow (k + 1)) = φ 1 := congrArg φ (two_mul_halfMod3Pow (k + 1))
      rw [map_mul, map_ofNat, map_one] at hmul
      calc
        φ (halfMod3Pow (k + 1)) = (halfMod3Pow k * 2) * φ (halfMod3Pow (k + 1)) := by
          rw [mul_comm (halfMod3Pow k) 2, two_mul_halfMod3Pow, one_mul]
        _ = halfMod3Pow k * (2 * φ (halfMod3Pow (k + 1))) := mul_assoc _ _ _
        _ = halfMod3Pow k := by rw [hmul, mul_one]
    have h3_cong : ((3 * iterSyracuse k x : ℕ) : ZMod (3 ^ (k + 1))) =
        3 * syracIterOffset (halfMod3Pow (k + 1)) (syracuseValTuple k x).reverse := by
      set lhsZ : ZMod (3 ^ (k + 1)) := (iterSyracuse k x : ZMod (3 ^ (k + 1)))
      set rhsZ : ZMod (3 ^ (k + 1)) := syracIterOffset (halfMod3Pow (k + 1)) (syracuseValTuple k x).reverse
      have hdiff_mod : φ (lhsZ - rhsZ) = 0 := by
        rw [map_sub, show φ lhsZ = (iterSyracuse k x : ZMod (3 ^ k)) from map_natCast φ _,
          map_syracIterOffset, hφ_half, ih x, sub_self]
      have hdvd_diff : ((3 ^ k : ℕ) : ℤ) ∣ (lhsZ.val : ℤ) - (rhsZ.val : ℤ) := by
        have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
        have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have h1 : φ (lhsZ.val : ZMod (3 ^ (k + 1))) = (lhsZ.val : ZMod (3 ^ k)) := map_natCast φ _
        have h2 : φ (rhsZ.val : ZMod (3 ^ (k + 1))) = (rhsZ.val : ZMod (3 ^ k)) := map_natCast φ _
        rw [ZMod.natCast_zmod_val] at h1 h2
        rw [← h1, ← h2, ← map_sub]
        exact hdiff_mod
      obtain ⟨c, hc⟩ := hdvd_diff
      have hmul3 : ((3 ^ (k + 1) : ℕ) : ℤ) ∣ 3 * (lhsZ.val : ℤ) - 3 * (rhsZ.val : ℤ) := by
        refine ⟨c, ?_⟩
        have : 3 * (lhsZ.val : ℤ) - 3 * (rhsZ.val : ℤ) = 3 * ((lhsZ.val : ℤ) - (rhsZ.val : ℤ)) := by ring
        rw [this, hc, pow_succ']
        push_cast; ring
      have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ (k + 1))).mpr hmul3
      push_cast at hz
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
      have heq := sub_eq_zero.mp hz
      simpa [lhsZ, rhsZ, Nat.cast_mul] using heq
    have hfac_z : (2 : ZMod (3 ^ (k + 1))) ^ syracuseVal (iterSyracuse k x) *
        (iterSyracuse (k + 1) x : ZMod (3 ^ (k + 1))) =
        3 * syracIterOffset (halfMod3Pow (k + 1)) (syracuseValTuple k x).reverse + 1 := by
      have hcast_fac : ((2 ^ syracuseVal (iterSyracuse k x) * iterSyracuse (k + 1) x : ℕ) : ZMod (3 ^ (k + 1))) =
          ((3 * iterSyracuse k x + 1 : ℕ) : ZMod (3 ^ (k + 1))) := congrArg Nat.cast hfac
      push_cast at hcast_fac
      rw [hcast_fac, ← show ((3 * iterSyracuse k x : ℕ) : ZMod (3 ^ (k + 1))) =
        3 * (iterSyracuse k x : ZMod (3 ^ (k + 1))) from Nat.cast_mul 3 _, ← h3_cong]
    rw [htup, syracIterOffset_cons]
    have hinv : (halfMod3Pow (k + 1)) ^ syracuseVal (iterSyracuse k x) *
        (2 : ZMod (3 ^ (k + 1))) ^ syracuseVal (iterSyracuse k x) = 1 := by
      rw [← mul_pow, mul_comm (halfMod3Pow (k + 1)) 2, two_mul_halfMod3Pow, one_pow]
    calc
      (iterSyracuse (k + 1) x : ZMod (3 ^ (k + 1)))
          = ((halfMod3Pow (k + 1)) ^ syracuseVal (iterSyracuse k x) *
              (2 : ZMod (3 ^ (k + 1))) ^ syracuseVal (iterSyracuse k x)) *
              (iterSyracuse (k + 1) x : ZMod (3 ^ (k + 1))) := by rw [hinv, one_mul]
      _ = (halfMod3Pow (k + 1)) ^ syracuseVal (iterSyracuse k x) *
            ((2 : ZMod (3 ^ (k + 1))) ^ syracuseVal (iterSyracuse k x) *
              (iterSyracuse (k + 1) x : ZMod (3 ^ (k + 1)))) := mul_assoc _ _ _
      _ = (halfMod3Pow (k + 1)) ^ syracuseVal (iterSyracuse k x) *
            (1 + 3 * syracIterOffset (halfMod3Pow (k + 1)) (syracuseValTuple k x).reverse) := by
          rw [hfac_z]; ring

/-- Exact integer rescaled offset `2^B * F(l)` (`∑_{i=1}^s 3^(i-1) * 2^(B - (a₁+..+a_i))`). -/
def syracIterScaledNat (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => 2 ^ (B - a) + 3 * syracIterScaledNat (B - a) l

@[simp] theorem syracIterScaledNat_nil (B : ℕ) : syracIterScaledNat B [] = 0 := rfl

theorem syracIterScaledNat_cons (B a : ℕ) (l : List ℕ) :
    syracIterScaledNat B (a :: l) = 2 ^ (B - a) + 3 * syracIterScaledNat (B - a) l := rfl

theorem syracIterScaledNat_snoc (l : List ℕ) (a : ℕ) :
    syracIterScaledNat (l.sum + a) (l ++ [a]) = 2 ^ a * syracIterScaledNat l.sum l + 3 ^ l.length := by
  induction l with
  | nil => simp [syracIterScaledNat]
  | cons b l ih =>
    simp only [List.cons_append, List.sum_cons, List.length_cons, syracIterScaledNat_cons]
    have h1 : b + l.sum + a - b = l.sum + a := by omega
    have h2 : b + l.sum - b = l.sum := by omega
    rw [h1, h2, ih, pow_succ']
    ring

theorem syracIterScaledNat_le (B : ℕ) (l : List ℕ) :
    syracIterScaledNat B l ≤ l.length * 3 ^ l.length * 2 ^ B := by
  induction l generalizing B with
  | nil => simp
  | cons a l ih =>
    simp only [syracIterScaledNat_cons, List.length_cons]
    have h1 : 2 ^ (B - a) ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (Nat.sub_le B a)
    have h2 : syracIterScaledNat (B - a) l ≤ l.length * 3 ^ l.length * 2 ^ B := by
      refine le_trans (ih (B - a)) ?_
      exact Nat.mul_le_mul_left _ h1
    rw [pow_succ']
    have hpow3 : 1 ≤ 3 ^ l.length := Nat.one_le_pow _ 3 (by decide)
    have hpow2 : 1 ≤ 2 ^ B := Nat.one_le_pow _ 2 (by decide)
    nlinarith

theorem syracIterScaledNat_odd_of_ne_nil {l : List ℕ} (hl : l ≠ []) (hpos : ∀ a ∈ l, 1 ≤ a) :
    syracIterScaledNat l.sum l % 2 = 1 := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton l a _ =>
    rw [List.sum_append, List.sum_singleton, syracIterScaledNat_snoc]
    cases l with
    | nil => simp [syracIterScaledNat]
    | cons b l' =>
      have ha : 1 ≤ a := hpos a (by simp)
      obtain ⟨t, ht⟩ := two_dvd_pow_of_pos ha
      have h3_odd : 3 ^ (b :: l').length % 2 = 1 := by
        have : ∀ e : ℕ, 3 ^ e % 2 = 1 := by
          intro e; induction e with | zero => decide | succ e ih => rw [pow_succ]; omega
        exact this _
      rw [ht, mul_assoc]
      omega

theorem syracIterScaledNat_zmod_eq (k : ℕ) (l : List ℕ) :
    ((syracIterScaledNat l.sum l : ℕ) : ZMod (3 ^ k)) =
      (2 : ZMod (3 ^ k)) ^ l.sum * syracIterOffset (halfMod3Pow k) l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, syracIterScaledNat_cons, syracIterOffset_cons]
    have hsub : a + l.sum - a = l.sum := by omega
    rw [hsub]
    push_cast
    rw [ih]
    have hinv : (2 : ZMod (3 ^ k)) ^ a * (halfMod3Pow k) ^ a = 1 := by
      rw [← mul_pow, two_mul_halfMod3Pow, one_pow]
    calc
      (2 : ZMod (3 ^ k)) ^ l.sum + 3 * ((2 : ZMod (3 ^ k)) ^ l.sum * syracIterOffset (halfMod3Pow k) l)
          = (2 : ZMod (3 ^ k)) ^ l.sum * (1 + 3 * syracIterOffset (halfMod3Pow k) l) := by ring
      _ = ((2 : ZMod (3 ^ k)) ^ a * (halfMod3Pow k) ^ a) *
            ((2 : ZMod (3 ^ k)) ^ l.sum * (1 + 3 * syracIterOffset (halfMod3Pow k) l)) := by
            rw [hinv, one_mul]
      _ = (2 : ZMod (3 ^ k)) ^ (a + l.sum) *
            ((halfMod3Pow k) ^ a * (1 + 3 * syracIterOffset (halfMod3Pow k) l)) := by
            rw [pow_add]; ring

/-- **Tao Lemma 6.2 Fixed-`(length, sum)` `ℕ`-Injectivity:** distinct positive exponent tuples
    of the same length and sum yield distinct exact rescaled integers `syracIterScaledNat l.sum l`. -/
theorem syracIterScaledNat_injective :
    ∀ {l₁ l₂ : List ℕ}, l₁.length = l₂.length → l₁.sum = l₂.sum →
      (∀ a ∈ l₁, 1 ≤ a) → (∀ a ∈ l₂, 1 ≤ a) →
      syracIterScaledNat l₁.sum l₁ = syracIterScaledNat l₂.sum l₂ → l₁ = l₂ := by
  intro l₁
  induction l₁ using List.reverseRecOn with
  | nil =>
    intro l₂ hlen _ _ _ _
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | append_singleton l₁' a₁ ih =>
    intro l₂ hlen hsum hpos₁ hpos₂ hval
    induction l₂ using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton l₂' a₂ _ =>
      have hlen' : l₁'.length = l₂'.length := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      cases l₁' with
      | nil =>
        cases l₂' with
        | nil =>
          simp only [List.nil_append, List.sum_singleton] at hsum
          simp [hsum]
        | cons _ _ => simp at hlen'
      | cons b₁ t₁ =>
        cases l₂' with
        | nil => simp at hlen'
        | cons b₂ t₂ =>
          set u₁ : List ℕ := b₁ :: t₁
          set u₂ : List ℕ := b₂ :: t₂
          have hu1_pos : ∀ x ∈ u₁, 1 ≤ x := fun x hx =>
            hpos₁ x (List.mem_append.mpr (Or.inl hx))
          have hu2_pos : ∀ x ∈ u₂, 1 ≤ x := fun x hx =>
            hpos₂ x (List.mem_append.mpr (Or.inl hx))
          have hu1_odd : syracIterScaledNat u₁.sum u₁ % 2 = 1 :=
            syracIterScaledNat_odd_of_ne_nil (by simp [u₁]) hu1_pos
          have hu2_odd : syracIterScaledNat u₂.sum u₂ % 2 = 1 :=
            syracIterScaledNat_odd_of_ne_nil (by simp [u₂]) hu2_pos
          rw [List.sum_append, List.sum_singleton, List.sum_append, List.sum_singleton,
            syracIterScaledNat_snoc, syracIterScaledNat_snoc, hlen'] at hval
          have hmul_eq : 2 ^ a₁ * syracIterScaledNat u₁.sum u₁ =
              2 ^ a₂ * syracIterScaledNat u₂.sum u₂ := by omega
          obtain ⟨ha, hrec⟩ := two_pow_mul_odd_eq_cancel hu1_odd hu2_odd hmul_eq
          have hsum' : u₁.sum = u₂.sum := by
            simp only [List.sum_append, List.sum_singleton] at hsum
            omega
          have hu_eq : u₁ = u₂ := ih hlen' hsum' hu1_pos hu2_pos hrec
          rw [hu_eq, ha]

/-! ## 3. Real `Geom(1/2)^m` Expectations, Rational Chernoff Bounds & `5n + 1` Foil -/

/-- Single-step `Geom(1/2)` real expectation `∑_{a ≥ 1} 2^(-a) * g(a)`. -/
def geomRealExpect (g : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)

/-- Iterated `Geom(1/2)^m` real expectation over `m`-tuples `List ℕ`. -/
def geomRealTupleExpect : ℕ → (List ℕ → ℝ) → ℝ
  | 0, G => G []
  | m + 1, G => geomRealExpect (fun a => geomRealTupleExpect m (fun l => G (a :: l)))

theorem geomRealExpect_const_one : geomRealExpect (fun _ => 1) = 1 := by
  unfold geomRealExpect
  have h : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (1 : ℝ)) = fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    funext k; rw [pow_succ']; ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem summable_geomRealExpect_of_bounded {g : ℕ → ℝ} (B : ℝ) (hg : ∀ a, 1 ≤ a → |g a| ≤ B) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hg 1 (le_refl 1))
  have hgeom : Summable (fun k : ℕ => (B / 2) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (B / 2)
  refine Summable.of_norm_bounded_eventually_nat hgeom (Filter.Eventually.of_forall fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ']
  have := mul_le_mul_of_nonneg_left (hg (k + 1) (by omega)) (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)
  linarith

theorem geomRealTupleExpect_const_one (m : ℕ) :
    geomRealTupleExpect m (fun _ => 1) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [geomRealTupleExpect, ih, geomRealExpect_const_one]

theorem geomRealTupleExpect_nonneg {m : ℕ} {G : List ℕ → ℝ}
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l) :
    0 ≤ geomRealTupleExpect m G := by
  induction m generalizing G with
  | zero => exact hG [] rfl (fun _ ha => by simp at ha)
  | succ m ih =>
    simp only [geomRealTupleExpect, geomRealExpect]
    refine tsum_nonneg fun k => mul_nonneg (by positivity) ?_
    exact ih fun l hl hpos => hG ((k + 1) :: l) (by simp [hl]) fun a ha => by
      rcases List.mem_cons.mp ha with rfl | hmem
      · omega
      · exact hpos a hmem

theorem geomRealExpect_mul_left (c : ℝ) (g : ℕ → ℝ) :
    geomRealExpect (fun a => c * g a) = c * geomRealExpect g := by
  unfold geomRealExpect
  have h : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (c * g (k + 1))) =
      fun k => c * ((1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) := by
    funext k; ring
  rw [h, tsum_mul_left]

theorem geomRealTupleExpect_mul_left (m : ℕ) (c : ℝ) (G : List ℕ → ℝ) :
    geomRealTupleExpect m (fun l => c * G l) = c * geomRealTupleExpect m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih =>
    simp only [geomRealTupleExpect]
    simp_rw [ih]
    exact geomRealExpect_mul_left c _

private theorem geomRealExpect_le_const (C : ℝ) (hC : 0 ≤ C) (g : ℕ → ℝ)
    (hg : ∀ a, 1 ≤ a → 0 ≤ g a ∧ g a ≤ C) : geomRealExpect g ≤ C := by
  unfold geomRealExpect
  have hsum1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) := by
    refine summable_geomRealExpect_of_bounded C fun a ha => ?_
    have := hg a ha
    rw [abs_of_nonneg this.1]
    exact this.2
  have hsum2 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * C) :=
    summable_geomRealExpect_of_bounded C fun _ _ => le_of_eq (abs_of_nonneg hC)
  have hts : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) ≤
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * C :=
    hsum1.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (hg (k + 1) (by omega)).2 (by positivity)) hsum2
  have hrhs : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * C) = C := by
    have h1 := geomRealExpect_mul_left C (fun _ => 1)
    rw [geomRealExpect_const_one, mul_one] at h1
    simpa [geomRealExpect] using h1
  exact hts.trans_eq hrhs

theorem geomRealTupleExpect_le_const (m : ℕ) (C : ℝ) (hC : 0 ≤ C) (G : List ℕ → ℝ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → 0 ≤ G l ∧ G l ≤ C) :
    geomRealTupleExpect m G ≤ C := by
  induction m generalizing G with
  | zero => exact (hG [] rfl (fun _ ha => by simp at ha)).2
  | succ m ih =>
    simp only [geomRealTupleExpect]
    refine geomRealExpect_le_const C hC _ fun a ha => ?_
    refine ⟨geomRealTupleExpect_nonneg ?_, ih _ ?_⟩
    · intro l hl hpos
      exact (hG (a :: l) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hpos x hm]).1
    · intro l hl hpos
      exact hG (a :: l) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hpos x hm]

theorem geomRealTupleExpect_prod (m : ℕ) (f : ℕ → ℝ) :
    geomRealTupleExpect m (fun l => (l.map f).prod) = (geomRealExpect f) ^ m := by
  induction m with
  | zero => simp [geomRealTupleExpect]
  | succ m ih =>
    simp only [geomRealTupleExpect, List.map_cons, List.prod_cons]
    have hstep : ∀ a : ℕ,
        geomRealTupleExpect m (fun l => f a * (l.map f).prod) = f a * (geomRealExpect f) ^ m := by
      intro a
      rw [geomRealTupleExpect_mul_left, ih]
    simp_rw [hstep]
    have hright : geomRealExpect (fun a => f a * (geomRealExpect f) ^ m) =
        (geomRealExpect f) ^ m * geomRealExpect f := by
      have : (fun a => f a * (geomRealExpect f) ^ m) = fun a => (geomRealExpect f) ^ m * f a := by
        funext a; ring
      rw [this, geomRealExpect_mul_left]
    rw [hright, pow_succ', mul_comm]

private theorem geomRealExpect_le_mul_of_le (g f : ℕ → ℝ) (K : ℝ)
    (hg0 : ∀ a, 1 ≤ a → 0 ≤ g a) (hg1 : ∀ a, 1 ≤ a → g a ≤ 1)
    (hf_sum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * f (k + 1)))
    (hle : ∀ a, 1 ≤ a → g a ≤ K * f a) :
    geomRealExpect g ≤ K * geomRealExpect f := by
  unfold geomRealExpect
  have hsum1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * g (k + 1)) := by
    refine summable_geomRealExpect_of_bounded 1 fun a ha => ?_
    rw [abs_of_nonneg (hg0 a ha)]
    exact hg1 a ha
  have hsum2 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (K * f (k + 1))) := by
    have : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (K * f (k + 1))) =
        fun k => K * ((1 / 2 : ℝ) ^ (k + 1) * f (k + 1)) := by
      funext k; ring
    rw [this]
    exact hf_sum.mul_left K
  have hts := hsum1.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (hle (k + 1) (by omega)) (by positivity)) hsum2
  have hmul : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (K * f (k + 1))) =
      K * ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * f (k + 1) := by
    have : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (K * f (k + 1))) =
        fun k => K * ((1 / 2 : ℝ) ^ (k + 1) * f (k + 1)) := by
      funext k; ring
    rw [this, tsum_mul_left]
  exact hts.trans_eq hmul

theorem geomRealTupleExpect_indicator_le_prod {m : ℕ} {P : List ℕ → Prop} [DecidablePred P]
    {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf_nn : ∀ a, 0 ≤ f a)
    (hf_sum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * f (k + 1)))
    (hmaj : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → P l → 1 ≤ C * (l.map f).prod) :
    geomRealTupleExpect m (fun l => if P l then 1 else 0) ≤ C * (geomRealExpect f) ^ m := by
  induction m generalizing P C with
  | zero =>
    by_cases h0 : P []
    · simp only [geomRealTupleExpect, h0, ↓reduceIte, pow_zero, mul_one]
      simpa using hmaj [] rfl (fun _ ha => by simp at ha) h0
    · simp only [geomRealTupleExpect, h0, ↓reduceIte, pow_zero, mul_one]
      exact hC
  | succ m ih =>
    simp only [geomRealTupleExpect]
    let g : ℕ → ℝ := fun a => geomRealTupleExpect m (fun l => if P (a :: l) then 1 else 0)
    change geomRealExpect g ≤ C * (geomRealExpect f) ^ (m + 1)
    have hE_nn : 0 ≤ geomRealExpect f :=
      tsum_nonneg fun k => mul_nonneg (by positivity) (hf_nn (k + 1))
    have hpoint : ∀ a, 1 ≤ a → g a ≤ (C * (geomRealExpect f) ^ m) * f a := by
      intro a ha
      have hsub := ih (hC := mul_nonneg hC (hf_nn a)) (P := fun l => P (a :: l)) ?_
      · dsimp [g]
        linarith
      · intro l hl hpos hPa
        have h1 := hmaj (a :: l) (by simp [hl]) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hpos x hm]) hPa
        simp only [List.map_cons, List.prod_cons] at h1
        linarith
    have hg0 : ∀ a, 1 ≤ a → 0 ≤ g a := fun a _ =>
      geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
    have hg1 : ∀ a, 1 ≤ a → g a ≤ 1 := fun a _ =>
      geomRealTupleExpect_le_const m 1 (by norm_num) _ fun _ _ _ => by
        split_ifs <;> constructor <;> norm_num
    have hbd := geomRealExpect_le_mul_of_le g f (C * (geomRealExpect f) ^ m) hg0 hg1 hf_sum hpoint
    have hrhs : (C * (geomRealExpect f) ^ m) * geomRealExpect f = C * (geomRealExpect f) ^ (m + 1) := by
      rw [pow_succ']
      ring
    exact hbd.trans_eq hrhs

theorem summable_geomRealExpect_pow_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) := by
  have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) =
      fun k => (t / 2) * (t / 2) ^ k := by
    funext k; rw [pow_succ']; ring
  rw [hrew]
  exact (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left (t / 2)

theorem geomRealExpect_pow_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    geomRealExpect (fun a => t ^ a) = t / (2 - t) := by
  unfold geomRealExpect
  have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) =
      fun k => (t / 2) * (t / 2) ^ k := by
    funext k; rw [pow_succ']; ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
  have h2t : 2 - t ≠ 0 := by linarith
  field_simp [h2t]

private theorem list_map_pow_prod (t : ℝ) (l : List ℕ) :
    (l.map (fun a => t ^ a)).prod = t ^ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, pow_add]

/-- **Lower Rational Chernoff Bound (`4 * A_m + D ≤ 7 * m`):** uses exponential tilt `t = 4 / 5`
    (`𝔼[(4/5)^a] = 2/3`) to prove exact exponential decay below rate `7 / 4 < 2`. -/
theorem geomRealTupleExpect_lower_chernoff (m D : ℕ) :
    geomRealTupleExpect m (fun l => if 4 * l.sum + D ≤ 7 * m then 1 else 0) ≤
      (5 / 4 : ℝ) ^ ((7 * m - D) / 4) * (2 / 3 : ℝ) ^ m := by
  classical
  have hind := geomRealTupleExpect_indicator_le_prod (m := m)
    (P := fun l => 4 * l.sum + D ≤ 7 * m) (f := fun a => (4 / 5 : ℝ) ^ a)
    (C := (5 / 4 : ℝ) ^ ((7 * m - D) / 4)) (by positivity) (fun a => by positivity)
    (summable_geomRealExpect_pow_ratio (by norm_num) (by norm_num)) ?_
  · rw [geomRealExpect_pow_ratio (by norm_num) (by norm_num)] at hind
    simpa [show ((4 / 5 : ℝ) / (2 - 4 / 5) = 2 / 3) from by norm_num] using hind
  · intro l _ _ hle
    have hB_le : l.sum ≤ (7 * m - D) / 4 := by omega
    rw [list_map_pow_prod]
    have hpow : (4 / 5 : ℝ) ^ ((7 * m - D) / 4) ≤ (4 / 5 : ℝ) ^ l.sum :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hB_le
    calc
      (1 : ℝ) = (5 / 4 : ℝ) ^ ((7 * m - D) / 4) * (4 / 5 : ℝ) ^ ((7 * m - D) / 4) := by
        rw [← mul_pow]; norm_num
      _ ≤ (5 / 4 : ℝ) ^ ((7 * m - D) / 4) * (4 / 5 : ℝ) ^ l.sum :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Uniform power-form lower Chernoff (`4 * A_m ≤ 7 * m` has probability `≤ (78125 / 82944) ^ (m / 4)`). -/
theorem geomRealTupleExpect_lower_chernoff_pow (m : ℕ) :
    geomRealTupleExpect m (fun l => if 4 * l.sum ≤ 7 * m then 1 else 0) ≤
      (78125 / 82944 : ℝ) ^ (m / 4) := by
  classical
  have h1 := geomRealTupleExpect_lower_chernoff m 0
  simp only [Nat.sub_zero] at h1
  refine le_trans h1 ?_
  set q : ℕ := m / 4
  set r : ℕ := m % 4
  have hm : m = 4 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have hdiv : (7 * m) / 4 = 7 * q + (7 * r) / 4 := by omega
  rw [hdiv, hm, pow_add, pow_add]
  have hq : (5 / 4 : ℝ) ^ (7 * q) * (2 / 3 : ℝ) ^ (4 * q) = (78125 / 82944 : ℝ) ^ q := by
    rw [pow_mul, pow_mul, ← mul_pow]
    norm_num
  have hreorg : ((5 / 4 : ℝ) ^ (7 * q) * (5 / 4 : ℝ) ^ (7 * r / 4)) *
      ((2 / 3 : ℝ) ^ (4 * q) * (2 / 3 : ℝ) ^ r) =
      ((5 / 4 : ℝ) ^ (7 * q) * (2 / 3 : ℝ) ^ (4 * q)) *
        ((5 / 4 : ℝ) ^ (7 * r / 4) * (2 / 3 : ℝ) ^ r) := by ring
  rw [hreorg, hq]
  have hrem_le : (5 / 4 : ℝ) ^ (7 * r / 4) * (2 / 3 : ℝ) ^ r ≤ 1 := by
    rcases hr with h | h | h | h <;> simp [h] <;> norm_num
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 78125 / 82944) q]

/-- **Upper Rational Chernoff Bound (`l.sum ≥ 3 * m + D`):** uses exponential tilt `t = 10 / 9`
    (`𝔼[(10/9)^a] = 5/4`) giving tail `(9/10)^D * (729/800)^m`. -/
theorem geomRealTupleExpect_upper_chernoff_three (m D : ℕ) :
    geomRealTupleExpect m (fun l => if 3 * m + D ≤ l.sum then 1 else 0) ≤
      (9 / 10 : ℝ) ^ D * (729 / 800 : ℝ) ^ m := by
  classical
  have hind := geomRealTupleExpect_indicator_le_prod (m := m)
    (P := fun l => 3 * m + D ≤ l.sum) (f := fun a => (10 / 9 : ℝ) ^ a)
    (C := (9 / 10 : ℝ) ^ (3 * m + D)) (by positivity) (fun a => by positivity)
    (summable_geomRealExpect_pow_ratio (by norm_num) (by norm_num)) ?_
  · rw [geomRealExpect_pow_ratio (by norm_num) (by norm_num)] at hind
    have hpow_eq : (9 / 10 : ℝ) ^ (3 * m + D) * ((10 / 9 : ℝ) / (2 - 10 / 9)) ^ m =
        (9 / 10 : ℝ) ^ D * (729 / 800 : ℝ) ^ m := by
      have hr : (10 / 9 : ℝ) / (2 - 10 / 9) = 5 / 4 := by norm_num
      rw [hr, add_comm (3 * m) D, pow_add, pow_mul]
      have h729 : ((9 / 10 : ℝ) ^ 3) ^ m * (5 / 4 : ℝ) ^ m = (729 / 800 : ℝ) ^ m := by
        rw [← mul_pow]; norm_num
      calc
        (9 / 10 : ℝ) ^ D * ((9 / 10 : ℝ) ^ 3) ^ m * (5 / 4 : ℝ) ^ m
            = (9 / 10 : ℝ) ^ D * (((9 / 10 : ℝ) ^ 3) ^ m * (5 / 4 : ℝ) ^ m) := by ring
        _ = (9 / 10 : ℝ) ^ D * (729 / 800 : ℝ) ^ m := by rw [h729]
    exact hind.trans_eq hpow_eq
  · intro l _ _ hle
    rw [list_map_pow_prod]
    have hpow : (10 / 9 : ℝ) ^ (3 * m + D) ≤ (10 / 9 : ℝ) ^ l.sum :=
      pow_le_pow_right₀ (by norm_num) hle
    calc
      (1 : ℝ) = (9 / 10 : ℝ) ^ (3 * m + D) * (10 / 9 : ℝ) ^ (3 * m + D) := by
        rw [← mul_pow]; norm_num
      _ ≤ (9 / 10 : ℝ) ^ (3 * m + D) * (10 / 9 : ℝ) ^ l.sum :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-- **Tight Upper Rational Chernoff Bound (`5 * l.sum ≥ 11 * m`):** shows deviations above
    `11 / 5 > 2` decay exponentially at rate `(5/4)^5 * (9/10)^11 < 1`. -/
theorem geomRealTupleExpect_upper_chernoff_eleven_fifths (m D : ℕ) :
    geomRealTupleExpect m (fun l => if 11 * m + D ≤ 5 * l.sum then 1 else 0) ≤
      (9 / 10 : ℝ) ^ ((11 * m + D + 4) / 5) * (5 / 4 : ℝ) ^ m := by
  classical
  have hind := geomRealTupleExpect_indicator_le_prod (m := m)
    (P := fun l => 11 * m + D ≤ 5 * l.sum) (f := fun a => (10 / 9 : ℝ) ^ a)
    (C := (9 / 10 : ℝ) ^ ((11 * m + D + 4) / 5)) (by positivity) (fun a => by positivity)
    (summable_geomRealExpect_pow_ratio (by norm_num) (by norm_num)) ?_
  · rw [geomRealExpect_pow_ratio (by norm_num) (by norm_num)] at hind
    simpa [show ((10 / 9 : ℝ) / (2 - 10 / 9) = 5 / 4) from by norm_num] using hind
  · intro l _ _ hle
    have hB_ge : (11 * m + D + 4) / 5 ≤ l.sum := by omega
    rw [list_map_pow_prod]
    have hpow : (10 / 9 : ℝ) ^ ((11 * m + D + 4) / 5) ≤ (10 / 9 : ℝ) ^ l.sum :=
      pow_le_pow_right₀ (by norm_num) hB_ge
    calc
      (1 : ℝ) = (9 / 10 : ℝ) ^ ((11 * m + D + 4) / 5) * (10 / 9 : ℝ) ^ ((11 * m + D + 4) / 5) := by
        rw [← mul_pow]; norm_num
      _ ≤ (9 / 10 : ℝ) ^ ((11 * m + D + 4) / 5) * (10 / 9 : ℝ) ^ l.sum :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

theorem geomRealExpect_tail_ge (J : ℕ) :
    geomRealExpect (fun a => if J ≤ a then 1 else 0) ≤ (1 / 2 : ℝ) ^ (J - 1) := by
  cases J with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.zero_sub, pow_zero]
    exact le_of_eq geomRealExpect_const_one
  | succ J' =>
    unfold geomRealExpect
    have hsumm : Summable (fun k : ℕ =>
        (1 / 2 : ℝ) ^ (k + 1) * (if J' + 1 ≤ k + 1 then (1 : ℝ) else 0)) :=
      summable_geomRealExpect_of_bounded (g := fun a => if J' + 1 ≤ a then (1 : ℝ) else 0) 1
        fun a _ => by split_ifs <;> norm_num
    have hsplit := hsumm.sum_add_tsum_nat_add J'
    have hhead : ∑ r ∈ Finset.range J',
        (1 / 2 : ℝ) ^ (r + 1) * (if J' + 1 ≤ r + 1 then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr_lt : r < J' := Finset.mem_range.mp hr
      simp [show ¬ J' + 1 ≤ r + 1 by omega]
    have hshift : (fun r : ℕ =>
        (1 / 2 : ℝ) ^ (r + J' + 1) * (if J' + 1 ≤ r + J' + 1 then (1 : ℝ) else 0)) =
        fun r => (1 / 2 : ℝ) ^ (J' + 1) * (1 / 2 : ℝ) ^ r := by
      funext r
      simp [show r + J' + 1 = (J' + 1) + r by omega, pow_add]
    rw [hhead, zero_add] at hsplit
    rw [← hsplit, hshift, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have : (1 / 2 : ℝ) ^ (J' + 1) * (1 - 1 / 2 : ℝ)⁻¹ = (1 / 2 : ℝ) ^ J' := by
      rw [pow_succ']
      ring
    exact le_of_eq this

private theorem geomRealExpect_half_pow :
    geomRealExpect (fun a => (1 / 2 : ℝ) ^ a) = 1 / 3 := by
  have h := geomRealExpect_pow_ratio (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  exact h

private theorem geomRealExpect_add_of_summable {g₁ g₂ : ℕ → ℝ}
    (hg1 : Summable (fun k => (1 / 2 : ℝ) ^ (k + 1) * g₁ (k + 1)))
    (hg2 : Summable (fun k => (1 / 2 : ℝ) ^ (k + 1) * g₂ (k + 1))) :
    geomRealExpect (fun a => g₁ a + g₂ a) = geomRealExpect g₁ + geomRealExpect g₂ := by
  unfold geomRealExpect
  have h : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (g₁ (k + 1) + g₂ (k + 1))) =
      fun k => (1 / 2 : ℝ) ^ (k + 1) * g₁ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) * g₂ (k + 1) := by
    funext k; ring
  rw [h, hg1.tsum_add hg2]

private theorem geomRealTupleExpect_scaledNat_le_const (l : List ℕ) :
    (1 / 2 : ℝ) ^ l.sum * (syracIterScaledNat l.sum l : ℝ) ≤ (l.length : ℝ) * 3 ^ l.length := by
  have hle : (syracIterScaledNat l.sum l : ℝ) ≤ (l.length : ℝ) * 3 ^ l.length * (2 : ℝ) ^ l.sum := by
    exact_mod_cast syracIterScaledNat_le l.sum l
  have hinv : (1 / 2 : ℝ) ^ l.sum * (2 : ℝ) ^ l.sum = 1 := by
    rw [← mul_pow]; norm_num
  calc
    (1 / 2 : ℝ) ^ l.sum * (syracIterScaledNat l.sum l : ℝ)
        ≤ (1 / 2 : ℝ) ^ l.sum * ((l.length : ℝ) * 3 ^ l.length * (2 : ℝ) ^ l.sum) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((l.length : ℝ) * 3 ^ l.length) * ((1 / 2 : ℝ) ^ l.sum * (2 : ℝ) ^ l.sum) := by ring
    _ = (l.length : ℝ) * 3 ^ l.length := by rw [hinv, mul_one]

private theorem geomRealTupleExpect_add_mul (m : ℕ) (C₁ C₂ B : ℝ) (hB : 0 ≤ B)
    (G : List ℕ → ℝ) (hbd : ∀ l, l.length = m → (∀ b ∈ l, 1 ≤ b) → 0 ≤ G l ∧ G l ≤ B) :
    geomRealTupleExpect m (fun l => C₁ + C₂ * G l) =
      C₁ + C₂ * geomRealTupleExpect m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m' ihm =>
    simp only [geomRealTupleExpect]
    let subG : ℕ → ℝ := fun a => geomRealTupleExpect m' (fun l => G (a :: l))
    have hsub_eq : ∀ a : ℕ, 1 ≤ a →
        geomRealTupleExpect m' (fun l => C₁ + C₂ * G (a :: l)) = C₁ + C₂ * subG a := by
      intro a ha
      refine ihm (fun l => G (a :: l)) fun l hl hpos => ?_
      exact hbd (a :: l) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact hpos x hm]
    have hg1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * C₁) :=
      summable_geomRealExpect_of_bounded (g := fun _ => C₁) |C₁| (fun _ _ => le_rfl)
    have hsub_bd : ∀ a : ℕ, 1 ≤ a → 0 ≤ subG a ∧ subG a ≤ B := by
      intro a ha
      refine ⟨geomRealTupleExpect_nonneg fun l hl hpos => ?_, geomRealTupleExpect_le_const m' B hB _ fun l hl hpos => ?_⟩
      · exact (hbd (a :: l) (by simp [hl]) fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hm <;> [omega; exact hpos y hm]).1
      · exact hbd (a :: l) (by simp [hl]) fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hm <;> [omega; exact hpos y hm]
    have hg2 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (C₂ * subG (k + 1))) := by
      refine summable_geomRealExpect_of_bounded (g := fun a => C₂ * subG a) (|C₂| * B) fun x hx => ?_
      have := hsub_bd x hx
      rw [abs_mul, abs_of_nonneg this.1]
      exact mul_le_mul_of_nonneg_left this.2 (abs_nonneg C₂)
    have hcongr : geomRealExpect (fun a => geomRealTupleExpect m' (fun l => C₁ + C₂ * G (a :: l))) =
        geomRealExpect (fun a => C₁ + C₂ * subG a) := by
      unfold geomRealExpect
      congr 1; funext k
      dsimp only
      rw [hsub_eq (k + 1) (by omega)]
    rw [hcongr, geomRealExpect_add_of_summable (g₁ := fun _ => C₁) (g₂ := fun a => C₂ * subG a) hg1 hg2,
      geomRealExpect_mul_left]
    have hC1 : geomRealExpect (fun _ => C₁) = C₁ := by
      simpa [mul_one] using (geomRealExpect_mul_left C₁ (fun _ => 1)).trans
        (by rw [geomRealExpect_const_one, mul_one])
    rw [hC1]

/-- **Exact Scaled-Offset Expectation (`s / 3`):** under `Geom(1/2)^s`,
    `𝔼[2^(-A_s) * syracIterScaledNat A_s l] = s / 3`. -/
theorem geomRealTupleExpect_scaledNat (s : ℕ) :
    geomRealTupleExpect s (fun l => (1 / 2 : ℝ) ^ l.sum * (syracIterScaledNat l.sum l : ℝ)) =
      (s : ℝ) / 3 := by
  induction s with
  | zero => simp [geomRealTupleExpect]
  | succ s ih =>
    simp only [geomRealTupleExpect]
    have hdecomp : ∀ a : ℕ,
        geomRealTupleExpect s
          (fun l => (1 / 2 : ℝ) ^ (a :: l).sum * (syracIterScaledNat (a :: l).sum (a :: l) : ℝ)) =
          (1 / 2 : ℝ) ^ a + 3 * (1 / 2 : ℝ) ^ a * ((s : ℝ) / 3) := by
      intro a
      have hterm : (fun l : List ℕ =>
          (1 / 2 : ℝ) ^ (a :: l).sum * (syracIterScaledNat (a :: l).sum (a :: l) : ℝ)) =
          fun l => (1 / 2 : ℝ) ^ a +
            (3 * (1 / 2 : ℝ) ^ a) * ((1 / 2 : ℝ) ^ l.sum * (syracIterScaledNat l.sum l : ℝ)) := by
        funext l
        simp only [List.sum_cons, syracIterScaledNat_cons, show a + l.sum - a = l.sum by omega]
        push_cast
        have hinv : (1 / 2 : ℝ) ^ l.sum * (2 : ℝ) ^ l.sum = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (1 / 2 : ℝ) ^ (a + l.sum) * ((2 : ℝ) ^ l.sum + 3 * (syracIterScaledNat l.sum l : ℝ))
              = (1 / 2 : ℝ) ^ a * ((1 / 2 : ℝ) ^ l.sum * (2 : ℝ) ^ l.sum) +
                  3 * (1 / 2 : ℝ) ^ a * ((1 / 2 : ℝ) ^ l.sum * (syracIterScaledNat l.sum l : ℝ)) := by
                rw [pow_add]; ring
          _ = (1 / 2 : ℝ) ^ a +
                3 * (1 / 2 : ℝ) ^ a * ((1 / 2 : ℝ) ^ l.sum * (syracIterScaledNat l.sum l : ℝ)) := by
              rw [hinv, mul_one]
      rw [hterm]
      rw [geomRealTupleExpect_add_mul s ((1 / 2 : ℝ) ^ a) (3 * (1 / 2 : ℝ) ^ a)
        ((s : ℝ) * 3 ^ s) (by positivity)
        (fun l => (1 / 2 : ℝ) ^ l.sum * (syracIterScaledNat l.sum l : ℝ))
        (fun l hl _ => ⟨by positivity, by simpa [hl] using geomRealTupleExpect_scaledNat_le_const l⟩)]
      rw [ih]
    have hcongr : geomRealExpect (fun a => geomRealTupleExpect s
        (fun l => (1 / 2 : ℝ) ^ (a :: l).sum * (syracIterScaledNat (a :: l).sum (a :: l) : ℝ))) =
        geomRealExpect (fun a => (1 / 2 : ℝ) ^ a + 3 * (1 / 2 : ℝ) ^ a * ((s : ℝ) / 3)) := by
      unfold geomRealExpect
      congr 1; funext k
      dsimp only
      rw [hdecomp (k + 1)]
    have hg1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1)) :=
      summable_geomRealExpect_pow_ratio (by norm_num) (by norm_num)
    have hg2 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (3 * (1 / 2 : ℝ) ^ (k + 1) * ((s : ℝ) / 3))) := by
      have : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (3 * (1 / 2 : ℝ) ^ (k + 1) * ((s : ℝ) / 3))) =
          fun k => (3 * ((s : ℝ) / 3)) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1)) := by
        funext k; ring
      rw [this]
      exact hg1.mul_left _
    rw [hcongr, geomRealExpect_add_of_summable
      (g₁ := fun a => (1 / 2 : ℝ) ^ a) (g₂ := fun a => 3 * (1 / 2 : ℝ) ^ a * ((s : ℝ) / 3)) hg1 hg2]
    have hmul : geomRealExpect (fun a => 3 * (1 / 2 : ℝ) ^ a * ((s : ℝ) / 3)) =
        (3 * ((s : ℝ) / 3)) * geomRealExpect (fun a => (1 / 2 : ℝ) ^ a) := by
      have : (fun a => 3 * (1 / 2 : ℝ) ^ a * ((s : ℝ) / 3)) =
          fun a => (3 * ((s : ℝ) / 3)) * (1 / 2 : ℝ) ^ a := by funext a; ring
      rw [this, geomRealExpect_mul_left]
    rw [hmul, geomRealExpect_half_pow]
    push_cast
    ring

/-- **`B-02` (`3n + 1` vs. `5n + 1`) Slope-Drift Reversal Foil:**
    For `3n + 1`, typical `4` Syracuse steps contract (`3^4 = 81 < 128 = 2^7 < 2^8`);
    for `5n + 1`, the geometric `Geom(1/2)` drift reverses to divergence (`2^11 = 2048 < 3125 = 5^5`). -/
theorem five_plus_one_drift_reversal_foil : 3 ^ 4 < 2 ^ 7 ∧ 2 ^ 11 < 5 ^ 5 := by
  decide

/-! ## 4. Non-Vacuity Above `2^27` -/

/-- Explicit `> 2^27` cylinder and Chernoff witness (`2^25 * 2^4 + 9 > 2^27` sharing the `[2, 1]`
    cylinder with `9`). -/
example :
    2 ^ 27 < 2 ^ 25 * 2 ^ 4 + 9 ∧
    syracuseValTuple 2 (2 ^ 25 * 2 ^ 4 + 9) = [2, 1] ∧
    ((syracIterScaledNat ([2, 1]).sum [2, 1] : ℕ) : ZMod (3 ^ 2)) =
      (2 : ZMod (3 ^ 2)) ^ ([2, 1]).sum * syracIterOffset (halfMod3Pow 2) [2, 1] := by
  refine ⟨by decide, ?_, syracIterScaledNat_zmod_eq 2 [2, 1]⟩
  have h1 : syracuseVal 9 = 2 ∧ syracuseStep 9 = 7 :=
    val2_oddPart_eq_of_mul_odd (by decide) (by decide)
  have h2 : syracuseVal 7 = 1 ∧ syracuseStep 7 = 11 :=
    val2_oddPart_eq_of_mul_odd (by decide) (by decide)
  have ht9 : syracuseValTuple 2 9 = [2, 1] := by
    rw [syracuseValTuple_succ, h1.1, h1.2, syracuseValTuple_succ, h2.1, syracuseValTuple_zero]
  have hsum : sumSyracuseVal 2 9 = 3 := by
    rw [← syracuseValTuple_sum, ht9]
    decide
  have hper := syracuseValTuple_cylinder_periodic 2 9 (2 ^ 25)
  rw [hsum] at hper
  simpa [show 2 ^ (3 + 1) = 2 ^ 4 by rfl, mul_comm, ht9] using hper

end

end CollatzAnalytic

/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Tao (2022), Section 2, Lemma 2.2: General `d`-Dimensional Chernoff / Local Concentration Bound

Formalizes **Tao (2022), Lemma 2.2 (`chern`)** in full generality for any dimension `d ≥ 1`
and any random vector `v : Fin d → ℤ` obeying:
1. Exponential tail (`HasExpTail p c₀ C₀`), and
2. Non-degeneracy (`IsNonDegenerate p`: not supported in any coset of a proper subgroup of `ℤ^d`).

Follows Tao's Section 2 Fourier-analytic proof (`collatz.tex` Lemma `chern`):
* Iterated `d`-dimensional Fourier box integral `boxIntegral` on `[-π, π]^d` and exact
  tilted Fourier inversion for `pmfConv p n L`;
* Moment generating function expansion around `μ = E[v]` and strict characteristic-function
  decay away from `0` and quadratic decay near `0` via non-degeneracy (`IsNonDegenerate p`);
* Optimization of the tilting vector `λ` to yield both **Lemma 2.2 (i)** (`tao_lemma_2_2_pointwise`)
  and **Lemma 2.2 (ii)** (`tao_lemma_2_2_tail`) in terms of Tao's Gaussian-type weight `taoG`.
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology

noncomputable section

section
open Classical

/-! ## 1. Gaussian Weight `taoG` and Lattice Vector Norms -/

/-- Tao's Gaussian-type weight `G_n(x)` from Section 2 (`gaussian-def`):
    `exp(-|x|)` when `n = 0`, and `exp(-|x|² / n) + exp(-|x|)` when `n ≥ 1`. -/
def taoG (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then Real.exp (-|x|) else Real.exp (-(x ^ 2 / (n : ℝ))) + Real.exp (-|x|)

theorem taoG_nonneg (n : ℕ) (x : ℝ) : 0 ≤ taoG n x := by
  unfold taoG
  split_ifs <;> positivity

theorem taoG_mono_abs {n : ℕ} {x y : ℝ} (h : |y| ≤ |x|) : taoG n x ≤ taoG n y := by
  unfold taoG
  split_ifs with hn
  · exact Real.exp_le_exp.mpr (by linarith)
  · have hsq : y ^ 2 ≤ x ^ 2 := by
      have h1 : |y| ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs] using h1
    have hdiv : y ^ 2 / (n : ℝ) ≤ x ^ 2 / (n : ℝ) :=
      div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _)
    exact add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))

/-- Euclidean norm `‖x‖₂` on `Fin d → ℝ`. -/
def vecL2Norm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i) ^ 2)

/-- Integer lattice vector cast to `ℝ^d` and its Euclidean norm. -/
def intVecL2Norm {d : ℕ} (v : Fin d → ℤ) : ℝ :=
  vecL2Norm (fun i => (v i : ℝ))

/-- Standard Euclidean inner product on `Fin d → ℝ`. -/
def vecDot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

theorem vecL2Norm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ vecL2Norm x :=
  Real.sqrt_nonneg _

theorem vecL2Norm_sq {d : ℕ} (x : Fin d → ℝ) :
    vecL2Norm x ^ 2 = ∑ i : Fin d, (x i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem abs_coord_le_vecL2Norm {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ vecL2Norm x := by
  have h1 : (x i) ^ 2 ≤ ∑ j : Fin d, (x j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hsq : Real.sqrt ((x i) ^ 2) ≤ Real.sqrt (∑ j : Fin d, (x j) ^ 2) :=
    Real.sqrt_le_sqrt h1
  simpa [Real.sqrt_sq_eq_abs, vecL2Norm] using hsq

theorem vecDot_abs_le_sum_abs_mul {d : ℕ} (x y : Fin d → ℝ) :
    |vecDot x y| ≤ ∑ i : Fin d, |x i| * |y i| := by
  unfold vecDot
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]

theorem vecDot_abs_le {d : ℕ} (x y : Fin d → ℝ) :
    |vecDot x y| ≤ (d : ℝ) * vecL2Norm x * vecL2Norm y := by
  calc |vecDot x y|
      ≤ ∑ i : Fin d, |x i| * |y i| := vecDot_abs_le_sum_abs_mul x y
    _ ≤ ∑ _i : Fin d, vecL2Norm x * vecL2Norm y :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul (abs_coord_le_vecL2Norm x i) (abs_coord_le_vecL2Norm y i) (abs_nonneg _)
            (vecL2Norm_nonneg x)
    _ = (d : ℝ) * vecL2Norm x * vecL2Norm y := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem intVecL2Norm_zero (d : ℕ) : intVecL2Norm (0 : Fin d → ℤ) = 0 := by
  simp [intVecL2Norm, vecL2Norm]

theorem intVecL2Norm_ge_one_of_ne_zero {d : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0) :
    1 ≤ intVecL2Norm v := by
  have hex : ∃ i : Fin d, v i ≠ 0 := by
    by_contra h
    apply hv; ext i; exact not_not.mp fun hi => h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  have h1 : (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  exact le_trans h1 (abs_coord_le_vecL2Norm (fun j => (v j : ℝ)) i)

/-! ## 2. Discrete PMF, Exponential Tail, Non-Degeneracy & Convolution -/

/-- Discrete probability mass function on `ℤ^d`. -/
structure IsDiscretePMF (d : ℕ) (p : (Fin d → ℤ) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ p v
  tsum_eq_one : ∑' v, p v = 1

theorem IsDiscretePMF.summable {d : ℕ} {p : (Fin d → ℤ) → ℝ} (hp : IsDiscretePMF d p) :
    Summable p := by
  by_contra h
  have hz : ∑' v, p v = 0 := tsum_eq_zero_of_not_summable h
  linarith [hp.tsum_eq_one]

private theorem continuous_finCons {X : Type*} [TopologicalSpace X] {d : ℕ}
    {a : X → ℝ} {b : X → Fin d → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => (Fin.cons (a x) (b x) : Fin (d + 1) → ℝ)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases (motive := fun i => Continuous fun x => (Fin.cons (a x) (b x) : Fin (d + 1) → ℝ) i)
    ?_ ?_ i
  · simp_rw [Fin.cons_zero]; exact ha
  · intro j
    simp_rw [Fin.cons_succ]
    exact (continuous_apply j).comp hb

private theorem tsum_finSum {α ι M : Type*} [DecidableEq ι]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] [T2Space M]
    (s : Finset ι) {f : ι → α → M} (hf : ∀ i ∈ s, Summable (f i)) :
    ∑' a : α, ∑ i ∈ s, f i a = ∑ i ∈ s, ∑' a : α, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hsum_j : Summable (f j) := hf j (Finset.mem_insert_self j s)
    have hsum_s : Summable (fun a => ∑ i ∈ s, f i a) :=
      summable_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun a : α => ∑ i ∈ insert j s, f i a) = fun a => f j a + ∑ i ∈ s, f i a := by
      ext a; rw [Finset.sum_insert hj]
    rw [hfn, hsum_j.tsum_add hsum_s, Finset.sum_insert hj, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem vecDot_sub {d : ℕ} (x y z : Fin d → ℝ) :
    vecDot x (fun i => y i - z i) = vecDot x y - vecDot x z := by
  unfold vecDot
  simp only [mul_sub, Finset.sum_sub_distrib]

private theorem vecDot_add {d : ℕ} (x y z : Fin d → ℝ) :
    vecDot x (fun i => y i + z i) = vecDot x y + vecDot x z := by
  unfold vecDot
  simp only [mul_add, Finset.sum_add_distrib]

private theorem vecDot_smul_right {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    vecDot x (fun i => c * y i) = c * vecDot x y := by
  unfold vecDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private def dimCeil (d : ℕ) : ℝ := max (d : ℝ) 1

private theorem dimCeil_pos (d : ℕ) : 0 < dimCeil d :=
  lt_of_lt_of_le zero_lt_one (le_max_right _ _)

private theorem d_le_dimCeil (d : ℕ) : (d : ℝ) ≤ dimCeil d := le_max_left _ _

private theorem continuous_finSum {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hcont : ∀ i ∈ s, Continuous (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih hcont)

private def reindexAddEquivG (G : Type*) [AddCommGroup G] : G × G ≃ G × G :=
  { toFun := fun x => (x.1 + x.2, x.1)
    invFun := fun y => (y.2, y.1 - y.2)
    left_inv := fun ⟨u, w⟩ => by ext <;> simp
    right_inv := fun ⟨L, u⟩ => by ext <;> simp }

/-- Exponential tail condition `(pvl)` of Lemma 2.2 (`P(|v| ≥ λ) ≪ exp(-c₀ λ)`). -/
def HasExpTail {d : ℕ} (p : (Fin d → ℤ) → ℝ) (c₀ C₀ : ℝ) : Prop :=
  0 < c₀ ∧ 0 < C₀ ∧ ∀ v : Fin d → ℤ, p v ≤ C₀ * Real.exp (-c₀ * intVecL2Norm v)

/-- Non-degeneracy of `p`: not supported in any coset `a + H` of a proper subgroup `H ≠ ⊤` of `ℤ^d`. -/
def IsNonDegenerate {d : ℕ} (p : (Fin d → ℤ) → ℝ) : Prop :=
  ¬ ∃ (H : AddSubgroup (Fin d → ℤ)) (a : Fin d → ℤ), H ≠ ⊤ ∧ ∀ v : Fin d → ℤ, p v ≠ 0 → v - a ∈ H

/-- Finite-box lattice cardinality bound for `‖v‖_∞ ≤ N`: `|(Icc (-N) N)^d| ≤ (2N+1)^d`. -/
private def latticeCube (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)

private theorem mem_latticeCube_iff {d N : ℕ} {v : Fin d → ℤ} :
    v ∈ latticeCube d N ↔ ∀ i : Fin d, |v i| ≤ (N : ℤ) := by
  simp [latticeCube, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

private theorem card_latticeCube (d N : ℕ) :
    (latticeCube d N).card = (2 * N + 1) ^ d := by
  unfold latticeCube
  rw [Fintype.card_piFinset]
  simp [Int.card_Icc]
  congr 1; omega

theorem abs_coord_le_intVecL2Norm {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    |(v i : ℝ)| ≤ intVecL2Norm v :=
  abs_coord_le_vecL2Norm (fun j => (v j : ℝ)) i

theorem sum_abs_le_intVecL2Norm {d : ℕ} (v : Fin d → ℤ) :
    ∑ i : Fin d, |(v i : ℝ)| ≤ (max d 1 : ℝ) * intVecL2Norm v := by
  calc ∑ i : Fin d, |(v i : ℝ)|
      ≤ ∑ _i : Fin d, intVecL2Norm v := Finset.sum_le_sum fun i _ => abs_coord_le_intVecL2Norm v i
    _ = (d : ℝ) * intVecL2Norm v := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (max d 1 : ℝ) * intVecL2Norm v := by
        gcongr
        · exact Real.sqrt_nonneg _
        · exact_mod_cast le_max_left d 1

theorem vecL2Norm_le_sum_abs {d : ℕ} (x : Fin d → ℝ) :
    vecL2Norm x ≤ ∑ i : Fin d, |x i| := by
  rw [vecL2Norm, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  have hsq : ∀ s : Finset (Fin d), ∑ i ∈ s, (x i) ^ 2 ≤ (∑ i ∈ s, |x i|) ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      have ha2 : (x a) ^ 2 = |x a| ^ 2 := (sq_abs (x a)).symm
      have hcross : 0 ≤ 2 * |x a| * ∑ i ∈ s, |x i| :=
        mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      linarith
  exact hsq Finset.univ

theorem vecL2Norm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    vecL2Norm (fun i => x i + y i) ≤ (max d 1 : ℝ) * (vecL2Norm x + vecL2Norm y) := by
  calc vecL2Norm (fun i => x i + y i)
      ≤ ∑ i : Fin d, |x i + y i| := vecL2Norm_le_sum_abs _
    _ ≤ ∑ i : Fin d, (|x i| + |y i|) := Finset.sum_le_sum fun i _ => abs_add_le _ _
    _ ≤ ∑ _i : Fin d, (vecL2Norm x + vecL2Norm y) :=
        Finset.sum_le_sum fun i _ => add_le_add (abs_coord_le_vecL2Norm x i) (abs_coord_le_vecL2Norm y i)
    _ = (d : ℝ) * (vecL2Norm x + vecL2Norm y) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (max d 1 : ℝ) * (vecL2Norm x + vecL2Norm y) := by
        gcongr
        · exact add_nonneg (vecL2Norm_nonneg x) (vecL2Norm_nonneg y)
        · exact_mod_cast le_max_left d 1

theorem vecL2Norm_sub_le {d : ℕ} (x y : Fin d → ℝ) :
    vecL2Norm (fun i => x i - y i) ≤ (max d 1 : ℝ) * (vecL2Norm x + vecL2Norm y) := by
  simpa [sub_eq_add_neg, vecL2Norm, neg_sq] using vecL2Norm_add_le x (fun i => -y i)

theorem vecL2Norm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    vecL2Norm (fun i => c * x i) = |c| * vecL2Norm x := by
  unfold vecL2Norm
  have hsum : ∑ i : Fin d, (c * x i) ^ 2 = c ^ 2 * ∑ i : Fin d, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem vecDot_self_eq_sq {d : ℕ} (x : Fin d → ℝ) :
    vecDot x x = vecL2Norm x ^ 2 := by
  unfold vecDot
  rw [vecL2Norm_sq]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem summable_exp_neg_abs_int {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ => Real.exp (-a * |(k : ℝ)|) := by
  let g : ℤ → ℝ := fun k => Real.exp (-a * |(k : ℝ)|)
  let r : ℝ := Real.exp (-a)
  have hr_nn : 0 ≤ r := Real.exp_pos _ |>.le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine summable_of_sum_le (c := 2 / (1 - r)) (fun k => Real.exp_pos _ |>.le) fun s => ?_
  let N : ℕ := s.sup Int.natAbs
  let T₁ : Finset ℤ := (Finset.range (N + 1)).image Int.ofNat
  let T₂ : Finset ℤ := (Finset.range (N + 1)).image (fun m : ℕ => -(m : ℤ))
  have hs_sub : s ⊆ T₁ ∪ T₂ := by
    intro k hk
    have hle : k.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hk
    have hmem : k.natAbs ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    rcases Int.natAbs_eq k with hpos | hneg
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.natAbs, hmem, hpos.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k.natAbs, hmem, hneg.symm⟩)
  have hg_img1 : ∑ k ∈ T₁, g k ≤ ∑ m ∈ Finset.range (N + 1), r ^ m := by
    calc ∑ k ∈ T₁, g k
        ≤ ∑ m ∈ Finset.range (N + 1), g (Int.ofNat m) :=
            Finset.sum_image_le_of_nonneg fun m _ => Real.exp_pos _ |>.le
      _ = ∑ m ∈ Finset.range (N + 1), r ^ m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            simp only [g, r, Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg hm_nn, ← Real.exp_nat_mul]
            congr 1; ring
  have hg_img2 : ∑ k ∈ T₂, g k ≤ ∑ m ∈ Finset.range (N + 1), r ^ m := by
    calc ∑ k ∈ T₂, g k
        ≤ ∑ m ∈ Finset.range (N + 1), g (-(m : ℤ)) :=
            Finset.sum_image_le_of_nonneg fun m _ => Real.exp_pos _ |>.le
      _ = ∑ m ∈ Finset.range (N + 1), r ^ m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            simp only [g, r, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hm_nn, ← Real.exp_nat_mul]
            congr 1; ring
  have hgeom : ∑ m ∈ Finset.range (N + 1), r ^ m ≤ 1 / (1 - r) := by
    rw [one_div]
    exact sum_le_hasSum (Finset.range (N + 1)) (fun _ _ => pow_nonneg hr_nn _)
      (hasSum_geometric_of_lt_one hr_nn hr_lt)
  calc ∑ k ∈ s, g k
      ≤ ∑ k ∈ T₁ ∪ T₂, g k := Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => Real.exp_pos _ |>.le
    _ = ∑ k ∈ T₁ ∪ (T₂ \ T₁), g k := by rw [Finset.union_sdiff_self_eq_union]
    _ = ∑ k ∈ T₁, g k + ∑ k ∈ T₂ \ T₁, g k := Finset.sum_union disjoint_sdiff_self_right
    _ ≤ ∑ k ∈ T₁, g k + ∑ k ∈ T₂, g k :=
          add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => Real.exp_pos _ |>.le)
    _ ≤ 2 * ∑ m ∈ Finset.range (N + 1), r ^ m := by linarith
    _ ≤ 2 * (1 / (1 - r)) := by linarith
    _ = 2 / (1 - r) := by ring

private theorem latticeShell_summable {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable fun v : Fin d → ℤ => Real.exp (-c * intVecL2Norm v) := by
  let a : ℝ := c / (max d 1 : ℝ)
  have ha : 0 < a := div_pos hc (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1))
  let g : ℤ → ℝ := fun k => Real.exp (-a * |(k : ℝ)|)
  have hg_sum : Summable g := summable_exp_neg_abs_int ha
  refine summable_of_sum_le (c := (∑' k : ℤ, g k) ^ d) (fun _ => Real.exp_pos _ |>.le) fun s => ?_
  let N : ℕ := s.sup fun v => Finset.univ.sup fun i => (v i).natAbs
  have hs_sub : s ⊆ latticeCube d N := by
    intro v hv
    rw [mem_latticeCube_iff]
    intro i
    have hi1 : (v i).natAbs ≤ Finset.univ.sup fun j => (v j).natAbs :=
      Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i)
    have hi2 : (v i).natAbs ≤ N :=
      le_trans hi1 (Finset.le_sup (f := fun v => Finset.univ.sup fun j => (v j).natAbs) hv)
    have hi3 : |v i| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hi2
    exact hi3
  have hdom : ∀ v : Fin d → ℤ, Real.exp (-c * intVecL2Norm v) ≤ ∏ i : Fin d, g (v i) := by
    intro v
    have hsum : -c * intVecL2Norm v ≤ -a * ∑ i : Fin d, |(v i : ℝ)| := by
      have hle := sum_abs_le_intVecL2Norm v
      have hm_pos : (0 : ℝ) < (max d 1 : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
      have := mul_le_mul_of_nonneg_left hle (div_nonneg hc.le hm_pos.le)
      have heq : (c / (max d 1 : ℝ)) * ((max d 1 : ℝ) * intVecL2Norm v) = c * intVecL2Norm v := by
        field_simp [hm_pos.ne']
      linarith
    calc Real.exp (-c * intVecL2Norm v)
        ≤ Real.exp (-a * ∑ i : Fin d, |(v i : ℝ)|) := Real.exp_le_exp.mpr hsum
      _ = Real.exp (∑ i : Fin d, (-a * |(v i : ℝ)|)) := by congr 1; rw [Finset.mul_sum]
      _ = ∏ i : Fin d, g (v i) := by rw [Real.exp_sum]
  have hcube : ∑ v ∈ latticeCube d N, ∏ i : Fin d, g (v i) = (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g k) ^ d := by
    unfold latticeCube
    rw [Finset.sum_prod_piFinset]
    simp [Finset.prod_const]
  have h1d : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g k ≤ ∑' k : ℤ, g k :=
    hg_sum.sum_le_tsum _ fun _ _ => Real.exp_pos _ |>.le
  calc ∑ v ∈ s, Real.exp (-c * intVecL2Norm v)
      ≤ ∑ v ∈ latticeCube d N, Real.exp (-c * intVecL2Norm v) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => Real.exp_pos _ |>.le
    _ ≤ ∑ v ∈ latticeCube d N, ∏ i : Fin d, g (v i) :=
          Finset.sum_le_sum fun v _ => hdom v
    _ = (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g k) ^ d := hcube
    _ ≤ (∑' k : ℤ, g k) ^ d := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.exp_pos _ |>.le) h1d d

theorem summable_pow_mul_exp_neg {d : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable fun v : Fin d → ℤ => intVecL2Norm v ^ k * Real.exp (-c * intVecL2Norm v) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using latticeShell_summable hc
  · let δ : ℝ := c / (2 * (k : ℝ))
    have hδ : 0 < δ := div_pos hc (by positivity)
    have hdom : ∀ v : Fin d → ℤ,
        intVecL2Norm v ^ k * Real.exp (-c * intVecL2Norm v) ≤
          (1 / δ) ^ k * Real.exp (-(c / 2) * intVecL2Norm v) := by
      intro v
      have hx : 0 ≤ intVecL2Norm v := vecL2Norm_nonneg _
      have hlin : δ * intVecL2Norm v ≤ Real.exp (δ * intVecL2Norm v) := by
        linarith [Real.add_one_le_exp (δ * intVecL2Norm v)]
      have hpow : (δ * intVecL2Norm v) ^ k ≤ (Real.exp (δ * intVecL2Norm v)) ^ k :=
        pow_le_pow_left₀ (mul_nonneg hδ.le hx) hlin k
      have hpow2 : intVecL2Norm v ^ k ≤ (1 / δ) ^ k * Real.exp ((c / 2) * intVecL2Norm v) := by
        rw [mul_pow, ← Real.exp_nat_mul] at hpow
        have hkeq : (k : ℝ) * (δ * intVecL2Norm v) = (c / 2) * intVecL2Norm v := by
          dsimp [δ]; field_simp
        rw [hkeq] at hpow
        have hδk : 0 < δ ^ k := pow_pos hδ k
        calc intVecL2Norm v ^ k
            = (δ ^ k)⁻¹ * (δ ^ k * intVecL2Norm v ^ k) := by field_simp [hδk.ne']
          _ ≤ (δ ^ k)⁻¹ * Real.exp ((c / 2) * intVecL2Norm v) := by gcongr
          _ = (1 / δ) ^ k * Real.exp ((c / 2) * intVecL2Norm v) := by
              rw [one_div, inv_pow]
      calc intVecL2Norm v ^ k * Real.exp (-c * intVecL2Norm v)
          ≤ ((1 / δ) ^ k * Real.exp ((c / 2) * intVecL2Norm v)) * Real.exp (-c * intVecL2Norm v) := by
              gcongr
        _ = (1 / δ) ^ k * (Real.exp ((c / 2) * intVecL2Norm v + (-c * intVecL2Norm v))) := by
              rw [mul_assoc, ← Real.exp_add]
        _ = (1 / δ) ^ k * Real.exp (-(c / 2) * intVecL2Norm v) := by congr 2; ring
    refine Summable.of_nonneg_of_le (fun v => mul_nonneg (pow_nonneg (vecL2Norm_nonneg _) _) (Real.exp_pos _ |>.le))
      hdom ((latticeShell_summable (c := c / 2) (half_pos hc)).mul_left _)

theorem summable_prod_mul_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) (hg_nn : ∀ b, 0 ≤ g b)
    (hf : Summable f) (hg : Summable g) :
    Summable fun x : α × β => f x.1 * g x.2 := by
  refine summable_of_sum_le (c := (∑' a, f a) * (∑' b, g b))
    (fun x => mul_nonneg (hf_nn x.1) (hg_nn x.2)) fun s => ?_
  let s₁ : Finset α := s.image Prod.fst
  let s₂ : Finset β := s.image Prod.snd
  have hs : s ⊆ s₁ ×ˢ s₂ := fun x hx =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  calc ∑ x ∈ s, f x.1 * g x.2
      ≤ ∑ x ∈ s₁ ×ˢ s₂, f x.1 * g x.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hs fun x _ _ => mul_nonneg (hf_nn x.1) (hg_nn x.2)
    _ = (∑ a ∈ s₁, f a) * (∑ b ∈ s₂, g b) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (∑' a, f a) * (∑' b, g b) :=
          mul_le_mul (hf.sum_le_tsum s₁ fun a _ => hf_nn a) (hg.sum_le_tsum s₂ fun b _ => hg_nn b)
            (Finset.sum_nonneg fun b _ => hg_nn b) (tsum_nonneg hf_nn)

/-! ## 3. Convolution, Exponential Moments & Tail Bound (Lemma 2.2 ii) -/

/-- Exact `n`-fold discrete convolution of `p` on `ℤ^d`. -/
def pmfConv {d : ℕ} (p : (Fin d → ℤ) → ℝ) : ℕ → (Fin d → ℤ) → ℝ
  | 0, L => if L = 0 then 1 else 0
  | n + 1, L => ∑' u : Fin d → ℤ, p u * pmfConv p n (L - u)

theorem pmfConv_nonneg {d : ℕ} {p : (Fin d → ℤ) → ℝ} (hp : ∀ v, 0 ≤ p v) :
    ∀ n L, 0 ≤ pmfConv p n L
  | 0, L => by dsimp [pmfConv]; split_ifs <;> norm_num
  | n + 1, L => tsum_nonneg fun u => mul_nonneg (hp u) (pmfConv_nonneg hp n (L - u))

theorem pmfConv_le_one {d : ℕ} {p : (Fin d → ℤ) → ℝ} (hp : IsDiscretePMF d p) :
    ∀ n L, pmfConv p n L ≤ 1
  | 0, L => by dsimp [pmfConv]; split_ifs <;> norm_num
  | n + 1, L => by
    dsimp [pmfConv]
    have hle : ∀ u, p u * pmfConv p n (L - u) ≤ p u := fun u =>
      mul_le_of_le_one_right (hp.nonneg u) (pmfConv_le_one hp n (L - u))
    have hsum : Summable p := hp.summable
    have hsum' : Summable fun u => p u * pmfConv p n (L - u) :=
      Summable.of_nonneg_of_le (fun u => mul_nonneg (hp.nonneg u) (pmfConv_nonneg hp.nonneg n (L - u))) hle hsum
    calc ∑' u, p u * pmfConv p n (L - u)
        ≤ ∑' u, p u := hsum'.tsum_le_tsum hle hsum
      _ = 1 := hp.tsum_eq_one

private theorem summable_conv_hasSum_G {G : Type*} [AddCommGroup G]
    (a b : G → ℝ) (ha_nn : ∀ u, 0 ≤ a u) (hb_nn : ∀ w, 0 ≤ b w)
    (ha : Summable a) (hb : Summable b) :
    HasSum (fun L : G => ∑' u : G, a u * b (L - u)) ((∑' u, a u) * (∑' w, b w)) := by
  have hprod_sum : Summable fun x : G × G => a x.1 * b x.2 :=
    summable_prod_mul_of_nonneg ha_nn hb_nn ha hb
  have hfib_sum_eq : ∑' x : G × G, a x.1 * b x.2 = (∑' u, a u) * (∑' w, b w) := by
    have hfib := (hprod_sum.hasSum.prod_fiberwise fun u => (hb.mul_left (a u)).hasSum).tsum_eq
    rw [← hfib]
    have heq : ∀ u, ∑' w, a u * b w = a u * ∑' w, b w := fun u => hb.tsum_mul_left (a u)
    simp_rw [heq]
    exact ha.tsum_mul_right (∑' w, b w)
  have hreidx_sum : Summable fun y : G × G => a y.2 * b (y.1 - y.2) :=
    ((reindexAddEquivG G).symm.summable_iff (f := fun x : G × G => a x.1 * b x.2)).mpr hprod_sum
  have hfiber_sum : ∀ L : G, Summable fun u => a u * b (L - u) := fun L =>
    hreidx_sum.comp_injective (i := fun u : G => (L, u)) fun u₁ u₂ h => by injection h
  have hp_hs : HasSum (fun x : G × G => a x.1 * b x.2) ((∑' u, a u) * (∑' w, b w)) := by
    rw [← hfib_sum_eq]; exact hprod_sum.hasSum
  have hreidx_hasSum : HasSum (fun y : G × G => a y.2 * b (y.1 - y.2))
      ((∑' u, a u) * (∑' w, b w)) :=
    ((reindexAddEquivG G).symm.hasSum_iff (f := fun x : G × G => a x.1 * b x.2)).mpr hp_hs
  exact hreidx_hasSum.prod_fiberwise fun L => (hfiber_sum L).hasSum

private theorem summable_conv_hasSum {d : ℕ} (a b : (Fin d → ℤ) → ℝ)
    (ha_nn : ∀ u, 0 ≤ a u) (hb_nn : ∀ w, 0 ≤ b w)
    (ha : Summable a) (hb : Summable b) :
    HasSum (fun L : Fin d → ℤ => ∑' u : Fin d → ℤ, a u * b (L - u)) ((∑' u, a u) * (∑' w, b w)) :=
  summable_conv_hasSum_G a b ha_nn hb_nn ha hb

private theorem summable_conv_hasSum_C_G {G : Type*} [AddCommGroup G]
    (a b : G → ℂ) (ha_norm : Summable fun u => ‖a u‖) (hb_norm : Summable fun w => ‖b w‖)
    (ha : Summable a) (hb : Summable b) :
    HasSum (fun L : G => ∑' u : G, a u * b (L - u)) ((∑' u, a u) * (∑' w, b w)) := by
  have hprod_real : Summable fun x : G × G => ‖a x.1‖ * ‖b x.2‖ :=
    summable_prod_mul_of_nonneg (f := fun u => ‖a u‖) (g := fun w => ‖b w‖)
      (fun u => norm_nonneg (a u)) (fun w => norm_nonneg (b w)) ha_norm hb_norm
  have hprod_sum : Summable fun x : G × G => a x.1 * b x.2 :=
    Summable.of_norm_bounded hprod_real fun x => by rw [norm_mul]
  have hfib_sum_eq : ∑' x : G × G, a x.1 * b x.2 = (∑' u, a u) * (∑' w, b w) := by
    have hfib := (hprod_sum.hasSum.prod_fiberwise fun u => (hb.mul_left (a u)).hasSum).tsum_eq
    rw [← hfib]
    have heq : ∀ u, ∑' w, a u * b w = a u * ∑' w, b w := fun u => hb.tsum_mul_left (a u)
    simp_rw [heq]
    exact ha.tsum_mul_right (∑' w, b w)
  have hreidx_sum : Summable fun y : G × G => a y.2 * b (y.1 - y.2) :=
    ((reindexAddEquivG G).symm.summable_iff (f := fun x : G × G => a x.1 * b x.2)).mpr hprod_sum
  have hfiber_sum : ∀ L : G, Summable fun u => a u * b (L - u) := fun L =>
    hreidx_sum.comp_injective (i := fun u : G => (L, u)) fun u₁ u₂ h => by injection h
  have hp_hs : HasSum (fun x : G × G => a x.1 * b x.2) ((∑' u, a u) * (∑' w, b w)) := by
    rw [← hfib_sum_eq]; exact hprod_sum.hasSum
  have hreidx_hasSum : HasSum (fun y : G × G => a y.2 * b (y.1 - y.2))
      ((∑' u, a u) * (∑' w, b w)) :=
    ((reindexAddEquivG G).symm.hasSum_iff (f := fun x : G × G => a x.1 * b x.2)).mpr hp_hs
  exact hreidx_hasSum.prod_fiberwise fun L => (hfiber_sum L).hasSum

private theorem summable_conv_hasSum_C {d : ℕ} (a b : (Fin d → ℤ) → ℂ)
    (ha_norm : Summable fun u => ‖a u‖) (hb_norm : Summable fun w => ‖b w‖)
    (ha : Summable a) (hb : Summable b) :
    HasSum (fun L : Fin d → ℤ => ∑' u : Fin d → ℤ, a u * b (L - u)) ((∑' u, a u) * (∑' w, b w)) :=
  summable_conv_hasSum_C_G a b ha_norm hb_norm ha hb

private theorem pmfConv_tilted_step {d : ℕ} {p : (Fin d → ℤ) → ℝ} (hp : ∀ v, 0 ≤ p v)
    (lam : Fin d → ℝ)
    (hsum_p : Summable fun v => p v * Real.exp (vecDot lam (fun i => (v i : ℝ))))
    (n : ℕ)
    (ih_sum : Summable fun w => pmfConv p n w * Real.exp (vecDot lam (fun i => (w i : ℝ))))
    (ih_eq : ∑' w, pmfConv p n w * Real.exp (vecDot lam (fun i => (w i : ℝ))) =
      (∑' v, p v * Real.exp (vecDot lam (fun i => (v i : ℝ)))) ^ n) :
    Summable (fun L => pmfConv p (n + 1) L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) ∧
    ∑' L, pmfConv p (n + 1) L * Real.exp (vecDot lam (fun i => (L i : ℝ))) =
      (∑' v, p v * Real.exp (vecDot lam (fun i => (v i : ℝ)))) ^ (n + 1) := by
  let a : (Fin d → ℤ) → ℝ := fun u => p u * Real.exp (vecDot lam (fun i => (u i : ℝ)))
  let b : (Fin d → ℤ) → ℝ := fun w => pmfConv p n w * Real.exp (vecDot lam (fun i => (w i : ℝ)))
  have hL_hasSum := summable_conv_hasSum a b
    (fun u => mul_nonneg (hp u) (Real.exp_pos _ |>.le))
    (fun w => mul_nonneg (pmfConv_nonneg hp n w) (Real.exp_pos _ |>.le))
    hsum_p ih_sum
  have hL_eq : (fun L : Fin d → ℤ => pmfConv p (n + 1) L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) =
      fun L => ∑' u, a u * b (L - u) := by
    ext L
    change (∑' u, p u * pmfConv p n (L - u)) * Real.exp (vecDot lam (fun i => (L i : ℝ))) = _
    rw [← tsum_mul_right]
    refine tsum_congr fun u => ?_
    have hdot : vecDot lam (fun i => (L i : ℝ)) =
        vecDot lam (fun i => (u i : ℝ)) + vecDot lam (fun i => ((L - u) i : ℝ)) := by
      unfold vecDot
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub]; ring
    rw [hdot, Real.exp_add]
    dsimp [a, b]; ring
  rw [hL_eq]
  refine ⟨hL_hasSum.summable, ?_⟩
  rw [hL_hasSum.tsum_eq, ih_eq, pow_succ']

theorem pmfConv_tilted_summable_and_tsum {d : ℕ} {p : (Fin d → ℤ) → ℝ} (hp : ∀ v, 0 ≤ p v)
    (lam : Fin d → ℝ)
    (hsum_p : Summable fun v => p v * Real.exp (vecDot lam (fun i => (v i : ℝ)))) :
    ∀ n : ℕ,
      Summable (fun L => pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) ∧
      ∑' L, pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ))) =
        (∑' v, p v * Real.exp (vecDot lam (fun i => (v i : ℝ)))) ^ n
  | 0 => by
    have h0 : (fun L : Fin d → ℤ => pmfConv p 0 L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) =
        fun L => if L = 0 then 1 else 0 := by
      ext L
      rcases eq_or_ne L 0 with rfl | hL
      · simp [pmfConv, vecDot]
      · simp [pmfConv, hL]
    rw [h0]
    refine ⟨summable_of_ne_finset_zero (s := {0}) (fun L hL => by
      simp only [Finset.mem_singleton] at hL; simp [hL]), ?_⟩
    simp [tsum_ite_eq]
  | n + 1 => by
    obtain ⟨ih_sum, ih_eq⟩ := pmfConv_tilted_summable_and_tsum hp lam hsum_p n
    exact pmfConv_tilted_step hp lam hsum_p n ih_sum ih_eq

theorem pmfConv_isDiscretePMF {d : ℕ} {p : (Fin d → ℤ) → ℝ} (hp : IsDiscretePMF d p)
    (n : ℕ) : IsDiscretePMF d (pmfConv p n) := by
  have hsum_p : Summable fun v => p v * Real.exp (vecDot (0 : Fin d → ℝ) (fun i => (v i : ℝ))) := by
    have h0 : (fun v : Fin d → ℤ => p v * Real.exp (vecDot (0 : Fin d → ℝ) (fun i => (v i : ℝ)))) = p := by
      ext v; simp [vecDot]
    rw [h0]
    exact hp.summable
  obtain ⟨_, htsum⟩ := pmfConv_tilted_summable_and_tsum hp.nonneg 0 hsum_p n
  refine ⟨pmfConv_nonneg hp.nonneg n, ?_⟩
  simpa [vecDot, hp.tsum_eq_one] using htsum

/-- Mean vector `μ = E[v] ∈ ℝ^d` of `p`. -/
def pmfMean {d : ℕ} (p : (Fin d → ℤ) → ℝ) (i : Fin d) : ℝ :=
  ∑' v : Fin d → ℤ, p v * (v i : ℝ)

theorem pmfMean_summable {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (i : Fin d) :
    Summable fun v : Fin d → ℤ => p v * (v i : ℝ) := by
  refine Summable.of_norm_bounded (g := fun v => C₀ * (intVecL2Norm v ^ 1 * Real.exp (-c₀ * intVecL2Norm v)))
    ((summable_pow_mul_exp_neg htail.1 1).mul_left C₀) fun v => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg v)]
  calc p v * |(v i : ℝ)|
      ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm v)) * intVecL2Norm v :=
        mul_le_mul (htail.2.2 v) (abs_coord_le_intVecL2Norm v i) (abs_nonneg _)
          (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
    _ = C₀ * (intVecL2Norm v ^ 1 * Real.exp (-c₀ * intVecL2Norm v)) := by rw [pow_one]; ring

/-- Real moment generating function `E[exp(λ · v)]`. -/
def realMGF {d : ℕ} (p : (Fin d → ℤ) → ℝ) (lam : Fin d → ℝ) : ℝ :=
  ∑' v : Fin d → ℤ, p v * Real.exp (vecDot lam (fun i => (v i : ℝ)))

theorem tilted_term_summable {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀)
    {lam : Fin d → ℝ} (hlam : vecL2Norm lam ≤ c₀ / (4 * (max d 1 : ℝ))) :
    Summable fun v : Fin d → ℤ => p v * Real.exp (vecDot lam (fun i => (v i : ℝ))) := by
  have hm_pos : (0 : ℝ) < (max d 1 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
  have hlam' : vecL2Norm lam ≤ c₀ / (4 * dimCeil d) := by
    have hcm : (max d 1 : ℝ) = dimCeil d := by
      unfold dimCeil; push_cast; rfl
    rwa [← hcm]
  refine Summable.of_nonneg_of_le (fun v => mul_nonneg (hp.nonneg v) (Real.exp_pos _ |>.le))
    (fun v => ?_) ((latticeShell_summable (c := c₀ / 2) (half_pos htail.1)).mul_left C₀)
  have hdot : vecDot lam (fun i => (v i : ℝ)) ≤ (c₀ / 4) * intVecL2Norm v := by
    have hd_le : (d : ℝ) ≤ dimCeil d := d_le_dimCeil d
    calc vecDot lam (fun i => (v i : ℝ))
        ≤ |vecDot lam (fun i => (v i : ℝ))| := le_abs_self _
      _ ≤ (d : ℝ) * vecL2Norm lam * intVecL2Norm v := vecDot_abs_le _ _
      _ ≤ dimCeil d * (c₀ / (4 * dimCeil d)) * intVecL2Norm v := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hd_le hlam' (vecL2Norm_nonneg _) (dimCeil_pos d).le)
              (vecL2Norm_nonneg _)
      _ = (c₀ / 4) * intVecL2Norm v := by field_simp [(dimCeil_pos d).ne']
  have hexp_le : -(3 * c₀ / 4) * intVecL2Norm v ≤ -(c₀ / 2) * intVecL2Norm v :=
    mul_le_mul_of_nonneg_right (by linarith [htail.1]) (vecL2Norm_nonneg _)
  calc p v * Real.exp (vecDot lam (fun i => (v i : ℝ)))
      ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm v)) * Real.exp ((c₀ / 4) * intVecL2Norm v) :=
          mul_le_mul (htail.2.2 v) (Real.exp_le_exp.mpr hdot) (Real.exp_pos _ |>.le)
            (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
    _ = C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ C₀ * Real.exp (-(c₀ / 2) * intVecL2Norm v) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) htail.2.1.le

/-- Elementary FTC bound: `|exp z - 1| ≤ |z| * exp |z|`. -/
theorem abs_exp_sub_one_le (z : ℝ) : |Real.exp z - 1| ≤ |z| * Real.exp |z| := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.exp (t * z)) (z * Real.exp (s * z)) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => t * z) z s := by
      simpa using (hasDerivAt_id s).mul_const z
    simpa [mul_comm] using h1.exp
  have hint : IntervalIntegrable (fun s : ℝ => z * Real.exp (s * z)) volume 0 1 :=
    (Continuous.mul continuous_const (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_mul, zero_mul, Real.exp_zero] at hftc
  rw [← hftc]
  have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖z * Real.exp (s * z)‖ ≤ |z| * Real.exp |z| := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg z)
    calc s * z ≤ |s * z| := le_abs_self _
      _ = |s| * |z| := abs_mul s z
      _ = s * |z| := by rw [abs_of_pos hs.1]
      _ ≤ 1 * |z| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg z)
      _ = |z| := one_mul _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := |z| * Real.exp |z|) fun s hs => hbd s (by simpa [Set.uIoc_of_le zero_le_one] using hs)

/-- Elementary FTC bound: `|exp y - 1 - y| ≤ y^2 * exp |y|`. -/
theorem abs_exp_sub_one_sub_le (y : ℝ) : |Real.exp y - 1 - y| ≤ y ^ 2 * Real.exp |y| := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.exp (t * y) - 1 - t * y) (y * (Real.exp (s * y) - 1)) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => t * y) y s := by
      simpa using (hasDerivAt_id s).mul_const y
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t * y) - 1 - t * y)
        (Real.exp (s * y) * y - y) s := ((h1.exp.sub_const 1).sub h1)
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ => y * (Real.exp (s * y) - 1)) volume 0 1 :=
    (Continuous.mul continuous_const ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub continuous_const)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_mul, zero_mul, Real.exp_zero, sub_self, sub_zero] at hftc
  rw [← hftc]
  have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖y * (Real.exp (s * y) - 1)‖ ≤ y ^ 2 * Real.exp |y| := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_exp_sub_one_le (s * y)
    have hsy : |s * y| ≤ |y| := by
      rw [abs_mul, abs_of_pos hs.1]
      exact mul_le_of_le_one_left (abs_nonneg y) hs.2
    have h2 : |Real.exp (s * y) - 1| ≤ |y| * Real.exp |y| :=
      le_trans h1 (mul_le_mul hsy (Real.exp_le_exp.mpr hsy) (Real.exp_pos _ |>.le) (abs_nonneg y))
    calc |y| * |Real.exp (s * y) - 1|
        ≤ |y| * (|y| * Real.exp |y|) := mul_le_mul_of_nonneg_left h2 (abs_nonneg y)
      _ = y ^ 2 * Real.exp |y| := by rw [← mul_assoc, ← sq, sq_abs]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := y ^ 2 * Real.exp |y|) fun s hs => hbd s (by simpa [Set.uIoc_of_le zero_le_one] using hs)

/-- Quadratic upper bound on the centered MGF `exp(-λ · μ) * E[exp(λ · v)] ≤ 1 + C_mgf * ‖λ‖²`. -/
theorem centered_mgf_quad_bound {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) :
    ∃ C_mgf : ℝ, 0 < C_mgf ∧ ∀ lam : Fin d → ℝ, vecL2Norm lam ≤ c₀ / (4 * (max d 1 : ℝ)) →
      Real.exp (-vecDot lam (pmfMean p)) * realMGF p lam ≤ 1 + C_mgf * vecL2Norm lam ^ 2 := by
  let lam0 : ℝ := c₀ / (4 * (max d 1 : ℝ))
  have hm_pos : (0 : ℝ) < (max d 1 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
  have hlam0_pos : 0 < lam0 := div_pos htail.1 (by positivity)
  let Mμ : ℝ := vecL2Norm (pmfMean p)
  let B₀ : ℝ := Real.exp ((d : ℝ) * lam0 * Mμ)
  let I₂ : ℝ := ∑' v : Fin d → ℤ, (C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) *
      (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2))
  have hI₂_sum : Summable fun v : Fin d → ℤ =>
      (C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2)) := by
    have h3 : (0 : ℝ) < 3 * c₀ / 4 := by linarith [htail.1]
    have hs0 := (latticeShell_summable (d := d) h3).mul_left (C₀ * (2 * (d : ℝ) ^ 2 * Mμ ^ 2))
    have hs2 := (summable_pow_mul_exp_neg (d := d) h3 2).mul_left (C₀ * (2 * (d : ℝ) ^ 2))
    convert hs2.add hs0 using 1
    ext v; ring
  refine ⟨max 1 (B₀ * I₂), by positivity, fun lam hlam => ?_⟩
  have hlam' : vecL2Norm lam ≤ c₀ / (4 * dimCeil d) := by
    have hcm : (max d 1 : ℝ) = dimCeil d := by
      unfold dimCeil; push_cast; rfl
    rwa [← hcm]
  have htilted_sum := tilted_term_summable hp htail hlam
  have hexp_pull : Real.exp (-vecDot lam (pmfMean p)) * realMGF p lam =
      ∑' v : Fin d → ℤ, p v * Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) := by
    unfold realMGF
    rw [← tsum_mul_left]
    refine tsum_congr fun v => ?_
    rw [vecDot_sub, sub_eq_neg_add, Real.exp_add]; ring
  rw [hexp_pull]
  have hconst_sum : Summable fun v : Fin d → ℤ => p v * vecDot lam (pmfMean p) :=
    hp.summable.mul_right _
  have hv_sum : Summable fun v : Fin d → ℤ => p v * vecDot lam (fun i => (v i : ℝ)) := by
    have hfn : (fun v : Fin d → ℤ => p v * vecDot lam (fun i => (v i : ℝ))) =
        fun v => ∑ i ∈ (Finset.univ : Finset (Fin d)), lam i * (p v * (v i : ℝ)) := by
      ext v; unfold vecDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfn]
    exact summable_sum fun i _ => (pmfMean_summable hp htail i).mul_left (lam i)
  have hsplit_fn : (fun v : Fin d → ℤ => p v * vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) =
      fun v => p v * vecDot lam (fun i => (v i : ℝ)) - p v * vecDot lam (pmfMean p) := by
    ext v; rw [vecDot_sub]; ring
  have hlin_sum : Summable fun v : Fin d → ℤ => p v * vecDot lam (fun i => (v i : ℝ) - pmfMean p i) := by
    rw [hsplit_fn]; exact hv_sum.sub hconst_sum
  have hlin_zero : ∑' v : Fin d → ℤ, p v * vecDot lam (fun i => (v i : ℝ) - pmfMean p i) = 0 := by
    have h1 : ∑' v : Fin d → ℤ, p v * vecDot lam (fun i => (v i : ℝ)) = vecDot lam (pmfMean p) := by
      have hfn : (fun v : Fin d → ℤ => p v * vecDot lam (fun i => (v i : ℝ))) =
          fun v => ∑ i ∈ (Finset.univ : Finset (Fin d)), lam i * (p v * (v i : ℝ)) := by
        ext v; unfold vecDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfn, tsum_finSum Finset.univ fun i _ => (pmfMean_summable hp htail i).mul_left (lam i)]
      unfold vecDot pmfMean
      refine Finset.sum_congr rfl fun i _ => (pmfMean_summable hp htail i).tsum_mul_left (lam i)
    have h2 : ∑' v : Fin d → ℤ, p v * vecDot lam (pmfMean p) = vecDot lam (pmfMean p) := by
      rw [hp.summable.tsum_mul_right _, hp.tsum_eq_one, one_mul]
    rw [hsplit_fn, hv_sum.tsum_sub hconst_sum, h1, h2, sub_self]
  have hp_sum : Summable p := hp.summable
  have hpt : ∀ v : Fin d → ℤ,
      p v * Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) ≤
        p v + p v * vecDot lam (fun i => (v i : ℝ) - pmfMean p i) +
        (vecL2Norm lam ^ 2 * B₀) *
          ((C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2))) := by
    intro v
    let y : ℝ := vecDot lam (fun i => (v i : ℝ) - pmfMean p i)
    have hy : Real.exp y ≤ 1 + y + y ^ 2 * Real.exp |y| := by
      have := (abs_le.mp (abs_exp_sub_one_sub_le y)).2
      linarith
    have hy_abs : |y| ≤ (d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v := by
      have h1 : y = vecDot lam (fun i => (v i : ℝ)) - vecDot lam (pmfMean p) := vecDot_sub _ _ _
      have h2 := vecDot_abs_le lam (fun i => (v i : ℝ))
      have h3 := vecDot_abs_le lam (pmfMean p)
      have h4 : (d : ℝ) * vecL2Norm lam * intVecL2Norm v ≤ (c₀ / 4) * intVecL2Norm v := by
        calc (d : ℝ) * vecL2Norm lam * intVecL2Norm v
            ≤ dimCeil d * (c₀ / (4 * dimCeil d)) * intVecL2Norm v := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul (d_le_dimCeil d) hlam' (vecL2Norm_nonneg _) (dimCeil_pos d).le)
                  (vecL2Norm_nonneg _)
          _ = (c₀ / 4) * intVecL2Norm v := by field_simp [(dimCeil_pos d).ne']
      have h5 : (d : ℝ) * vecL2Norm lam * Mμ ≤ (d : ℝ) * lam0 * Mμ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlam (Nat.cast_nonneg d)) (vecL2Norm_nonneg _)
      calc |y| ≤ |vecDot lam (fun i => (v i : ℝ))| + |vecDot lam (pmfMean p)| := by
              rw [h1]; exact abs_sub _ _
        _ ≤ (c₀ / 4) * intVecL2Norm v + (d : ℝ) * lam0 * Mμ := add_le_add (le_trans h2 h4) (le_trans h3 h5)
        _ = (d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v := by ring
    have hy_sq : y ^ 2 ≤ vecL2Norm lam ^ 2 * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2)) := by
      have h1 : y = vecDot lam (fun i => (v i : ℝ)) - vecDot lam (pmfMean p) := vecDot_sub _ _ _
      have h2 : |y| ≤ (d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ) := by
        calc |y| ≤ |vecDot lam (fun i => (v i : ℝ))| + |vecDot lam (pmfMean p)| := by
                rw [h1]; exact abs_sub _ _
          _ ≤ (d : ℝ) * vecL2Norm lam * intVecL2Norm v + (d : ℝ) * vecL2Norm lam * Mμ :=
                add_le_add (vecDot_abs_le _ _) (vecDot_abs_le _ _)
          _ = (d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ) := by ring
      have hsq : y ^ 2 ≤ ((d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ)) ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hsum_sq : (intVecL2Norm v + Mμ) ^ 2 ≤ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2) := by
        nlinarith [sq_nonneg (intVecL2Norm v - Mμ)]
      calc y ^ 2
          ≤ ((d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ)) ^ 2 := hsq
        _ = vecL2Norm lam ^ 2 * ((d : ℝ) ^ 2 * (intVecL2Norm v + Mμ) ^ 2) := by ring
        _ ≤ vecL2Norm lam ^ 2 * ((d : ℝ) ^ 2 * (2 * (intVecL2Norm v ^ 2 + Mμ ^ 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)) (sq_nonneg _)
        _ = vecL2Norm lam ^ 2 * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2)) := by ring
    have hexp_bd : p v * (y ^ 2 * Real.exp |y|) ≤
        (vecL2Norm lam ^ 2 * B₀) *
          ((C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2))) := by
      have hexp_le : p v * Real.exp |y| ≤ B₀ * (C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) := by
        calc p v * Real.exp |y|
            ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm v)) * Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v) :=
                mul_le_mul (htail.2.2 v) (Real.exp_le_exp.mpr hy_abs) (Real.exp_pos _ |>.le)
                  (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
          _ = Real.exp ((d : ℝ) * lam0 * Mμ) * (C₀ * Real.exp (-c₀ * intVecL2Norm v + (c₀ / 4) * intVecL2Norm v)) := by
                rw [Real.exp_add, Real.exp_add]; ring
          _ = B₀ * (C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) := by congr 3; ring
      calc p v * (y ^ 2 * Real.exp |y|)
          = y ^ 2 * (p v * Real.exp |y|) := by ring
        _ ≤ (vecL2Norm lam ^ 2 * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2))) *
              (B₀ * (C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v))) :=
            mul_le_mul hy_sq hexp_le (mul_nonneg (hp.nonneg v) (Real.exp_pos _ |>.le))
              (mul_nonneg (sq_nonneg _) (by positivity))
        _ = (vecL2Norm lam ^ 2 * B₀) *
              ((C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2))) := by
            ring
    have hmul := mul_le_mul_of_nonneg_left hy (hp.nonneg v)
    linarith
  have hsum_lhs : Summable fun v : Fin d → ℤ => p v * Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) :=
    (htilted_sum.mul_left (Real.exp (-vecDot lam (pmfMean p)))).congr fun v => by
      rw [vecDot_sub, sub_eq_neg_add, Real.exp_add]; ring
  have hsum_rhs : Summable fun v : Fin d → ℤ =>
      p v + p v * vecDot lam (fun i => (v i : ℝ) - pmfMean p i) +
      (vecL2Norm lam ^ 2 * B₀) *
        ((C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2))) :=
    (hp_sum.add hlin_sum).add (hI₂_sum.mul_left _)
  calc ∑' v : Fin d → ℤ, p v * Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i))
      ≤ ∑' v : Fin d → ℤ, (p v + p v * vecDot lam (fun i => (v i : ℝ) - pmfMean p i) +
          (vecL2Norm lam ^ 2 * B₀) *
            ((C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2)))) :=
          hsum_lhs.tsum_le_tsum hpt hsum_rhs
    _ = (∑' v, p v) + (∑' v, p v * vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) +
          (vecL2Norm lam ^ 2 * B₀) * I₂ := by
          rw [(hp_sum.add hlin_sum).tsum_add (hI₂_sum.mul_left _), hp_sum.tsum_add hlin_sum,
            hI₂_sum.tsum_mul_left _]
    _ = 1 + (B₀ * I₂) * vecL2Norm lam ^ 2 := by rw [hp.tsum_eq_one, hlin_zero]; ring
    _ ≤ 1 + max 1 (B₀ * I₂) * vecL2Norm lam ^ 2 := by
          gcongr; exact le_max_right _ _

/-- **Tao (2022), Lemma 2.2 (ii) (`chern`)**: Exponential Chernoff tail bound on
    `ℙ(|L_n - n μ| ≥ λ) ≪ G_n(c₁ λ)`. -/
theorem tao_lemma_2_2_tail {d : ℕ} (hd : 1 ≤ d) {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ (n : ℕ) (lam : ℝ), 0 ≤ lam →
      (∑' L : Fin d → ℤ,
        if lam ≤ vecL2Norm (fun i => (L i : ℝ) - (n : ℝ) * pmfMean p i) then pmfConv p n L else 0) ≤
        C₁ * taoG n (c₁ * lam) := by
  obtain ⟨C_mgf, hC_mgf, hmgf⟩ := centered_mgf_quad_bound hp htail
  have hm_pos : (0 : ℝ) < (max d 1 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
  let lam0 : ℝ := c₀ / (4 * (max d 1 : ℝ))
  have hlam0 : 0 < lam0 := div_pos htail.1 (by positivity)
  let a_fac : ℝ := (1 : ℝ) / (max d 1 : ℝ)
  have ha_pos : 0 < a_fac := div_pos zero_lt_one hm_pos
  -- Choose `c₁` small so `min(lam0, a_fac * lam / (2 * C_mgf * max n 1))` gives the `G_n(c₁ λ)` bound.
  let c₁ : ℝ := min (lam0 * a_fac / 2) (a_fac / Real.sqrt (4 * C_mgf))
  have hc₁ : 0 < c₁ := lt_min (by positivity) (div_pos ha_pos (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨c₁, 2 * (d : ℝ), hc₁, by exact_mod_cast (by omega : 0 < 2 * d), fun n lam hlam_nn => ?_⟩
  rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
  · have hpmf := pmfConv_isDiscretePMF hp n
    have h1 : (∑' L : Fin d → ℤ, if (0 : ℝ) ≤ vecL2Norm (fun i => (L i : ℝ) - (n : ℝ) * pmfMean p i)
        then pmfConv p n L else 0) = 1 := by
      simp only [vecL2Norm_nonneg, ↓reduceIte, hpmf.tsum_eq_one]
    have hg0 : 1 ≤ taoG n (c₁ * 0) := by
      unfold taoG; split_ifs <;> simp <;> positivity
    have hd1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * d)
    nlinarith [taoG_nonneg n (c₁ * 0)]
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · -- For `n = 0`, `pmfConv p 0 L` is supported on `L = 0`, where `‖Δ 0‖₂ = 0 < lam`.
      have hzero : (fun L : Fin d → ℤ =>
          if lam ≤ vecL2Norm (fun i => (L i : ℝ) - (0 : ℕ) * pmfMean p i) then pmfConv p 0 L else 0) =
          fun _ => 0 := by
        ext L
        simp only [Nat.cast_zero, zero_mul, sub_zero]
        rcases eq_or_ne L 0 with rfl | hL0
        · have h0 : vecL2Norm (fun i : Fin d => ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
            simp [vecL2Norm]
          rw [h0, if_neg (not_le_of_gt hlam_pos)]
        · simp [pmfConv, hL0]
      rw [hzero, tsum_zero]
      exact mul_nonneg (by positivity) (taoG_nonneg 0 _)
    · -- Union bound `lam ≤ ‖Δ‖₂` into `2d` signed coordinate events `±Δ_i ≥ a_fac * lam` for `n ≥ 1`.
      let Δ : (Fin d → ℤ) → Fin d → ℝ := fun L i => (L i : ℝ) - (n : ℝ) * pmfMean p i
      let signedTail : ℝ → Fin d → ℝ := fun sgn i =>
        ∑' L : Fin d → ℤ, if a_fac * lam ≤ sgn * Δ L i then pmfConv p n L else 0
      have hpmf := pmfConv_isDiscretePMF hp n
      have hsum_conv : Summable (pmfConv p n) := hpmf.summable
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hcoord_markov : ∀ (sgn : ℝ), |sgn| = 1 → ∀ i : Fin d,
          signedTail sgn i ≤ taoG n (c₁ * lam) := by
        intro sgn hsgn i
        let t : ℝ := min lam0 (a_fac * lam / (2 * C_mgf * (n : ℝ)))
        have ht_nn : 0 ≤ t := le_min hlam0.le (by positivity)
        have ht_le : t ≤ lam0 := min_le_left _ _
        let vvec : Fin d → ℝ := fun j => if j = i then sgn * t else 0
        have hv_norm : vecL2Norm vvec = t := by
          unfold vecL2Norm
          have hsq : ∑ j : Fin d, (vvec j) ^ 2 = t ^ 2 := by
            rw [Finset.sum_eq_single i]
            · simp [vvec]; rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
            · intro j _ hji; simp [vvec, hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hsq, Real.sqrt_sq ht_nn]
        have hv_lam_le : vecL2Norm vvec ≤ c₀ / (4 * (max d 1 : ℝ)) := by rwa [hv_norm]
        have htilted := pmfConv_tilted_summable_and_tsum hp.nonneg vvec
          (tilted_term_summable hp htail hv_lam_le) n
        have hdot_eq : ∀ L : Fin d → ℤ, vecDot vvec (Δ L) = t * (sgn * Δ L i) := by
          intro L; unfold vecDot
          rw [Finset.sum_eq_single i]
          · simp [vvec]; ring
          · intro j _ hji; simp [vvec, hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hmarkov_pt : ∀ L : Fin d → ℤ,
            (if a_fac * lam ≤ sgn * Δ L i then pmfConv p n L else 0) ≤
              Real.exp (-t * (a_fac * lam)) * (pmfConv p n L * Real.exp (vecDot vvec (Δ L))) := by
          intro L
          split_ifs with hL
          · have hexp_ge : 1 ≤ Real.exp (-t * (a_fac * lam) + vecDot vvec (Δ L)) := by
              rw [hdot_eq, Real.one_le_exp_iff]
              have : 0 ≤ t * (sgn * Δ L i - a_fac * lam) := mul_nonneg ht_nn (by linarith)
              linarith
            calc pmfConv p n L
                ≤ pmfConv p n L * Real.exp (-t * (a_fac * lam) + vecDot vvec (Δ L)) :=
                    le_mul_of_one_le_right (hpmf.nonneg L) hexp_ge
              _ = Real.exp (-t * (a_fac * lam)) * (pmfConv p n L * Real.exp (vecDot vvec (Δ L))) := by
                    rw [Real.exp_add]; ring
          · exact mul_nonneg (Real.exp_pos _ |>.le)
              (mul_nonneg (hpmf.nonneg L) (Real.exp_pos _ |>.le))
        have hsum_L_Δ : Summable fun L : Fin d → ℤ => pmfConv p n L * Real.exp (vecDot vvec (Δ L)) := by
          have hpull : (fun L : Fin d → ℤ => pmfConv p n L * Real.exp (vecDot vvec (Δ L))) =
              fun L => Real.exp (-(n : ℝ) * vecDot vvec (pmfMean p)) *
                (pmfConv p n L * Real.exp (vecDot vvec (fun j => (L j : ℝ)))) := by
            ext L
            have hsub : vecDot vvec (Δ L) =
                -(n : ℝ) * vecDot vvec (pmfMean p) + vecDot vvec (fun j => (L j : ℝ)) := by
              unfold Δ
              rw [vecDot_sub, vecDot_smul_right]
              ring
            rw [hsub, Real.exp_add]; ring
          rw [hpull]
          exact htilted.1.mul_left _
        have htsum_L_Δ : ∑' L : Fin d → ℤ, pmfConv p n L * Real.exp (vecDot vvec (Δ L)) ≤
            Real.exp ((n : ℝ) * C_mgf * t ^ 2) := by
          have hpull : ∀ L : Fin d → ℤ, pmfConv p n L * Real.exp (vecDot vvec (Δ L)) =
              Real.exp (-(n : ℝ) * vecDot vvec (pmfMean p)) *
                (pmfConv p n L * Real.exp (vecDot vvec (fun j => (L j : ℝ)))) := by
            intro L
            have hsub : vecDot vvec (Δ L) =
                -(n : ℝ) * vecDot vvec (pmfMean p) + vecDot vvec (fun j => (L j : ℝ)) := by
              unfold Δ
              rw [vecDot_sub, vecDot_smul_right]
              ring
            rw [hsub, Real.exp_add]; ring
          rw [tsum_congr hpull, htilted.1.tsum_mul_left, htilted.2]
          have hmgf_bd := hmgf vvec hv_lam_le
          have hmgf_exp : Real.exp (-vecDot vvec (pmfMean p)) * realMGF p vvec ≤ Real.exp (C_mgf * t ^ 2) := by
            rw [hv_norm] at hmgf_bd
            exact le_trans hmgf_bd (by linarith [Real.add_one_le_exp (C_mgf * t ^ 2)])
          have hpow_eq : Real.exp (-(n : ℝ) * vecDot vvec (pmfMean p)) *
              (∑' v, p v * Real.exp (vecDot vvec (fun j => (v j : ℝ)))) ^ n =
              (Real.exp (-vecDot vvec (pmfMean p)) * realMGF p vvec) ^ n := by
            unfold realMGF
            rw [mul_pow, ← Real.exp_nat_mul]
            congr 2; ring
          rw [hpow_eq]
          calc (Real.exp (-vecDot vvec (pmfMean p)) * realMGF p vvec) ^ n
              ≤ (Real.exp (C_mgf * t ^ 2)) ^ n :=
                pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _ |>.le)
                  (tsum_nonneg fun v => mul_nonneg (hp.nonneg v) (Real.exp_pos _ |>.le))) hmgf_exp n
            _ = Real.exp ((n : ℝ) * C_mgf * t ^ 2) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
        have hite_sum : Summable fun L : Fin d → ℤ =>
            if a_fac * lam ≤ sgn * Δ L i then pmfConv p n L else 0 :=
          Summable.of_nonneg_of_le (fun L => by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])
            (fun L => by split_ifs <;> [exact le_rfl; exact hpmf.nonneg L]) hsum_conv
        have hbound : signedTail sgn i ≤ Real.exp (-t * (a_fac * lam) + (n : ℝ) * C_mgf * t ^ 2) := by
          calc signedTail sgn i
              ≤ ∑' L, Real.exp (-t * (a_fac * lam)) * (pmfConv p n L * Real.exp (vecDot vvec (Δ L))) :=
                  hite_sum.tsum_le_tsum hmarkov_pt (hsum_L_Δ.mul_left _)
            _ = Real.exp (-t * (a_fac * lam)) *
                  (∑' L, pmfConv p n L * Real.exp (vecDot vvec (Δ L))) := hsum_L_Δ.tsum_mul_left _
            _ ≤ Real.exp (-t * (a_fac * lam)) * Real.exp ((n : ℝ) * C_mgf * t ^ 2) := by gcongr
            _ = Real.exp (-t * (a_fac * lam) + (n : ℝ) * C_mgf * t ^ 2) := (Real.exp_add _ _).symm
        refine le_trans hbound ?_
        have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        have ht_branch : t ≤ a_fac * lam / (2 * C_mgf * (n : ℝ)) := min_le_right _ _
        have hquad_le : (n : ℝ) * C_mgf * t ^ 2 ≤ (1 / 2) * (t * (a_fac * lam)) := by
          have h1 : (n : ℝ) * C_mgf * t ≤ (n : ℝ) * C_mgf * (a_fac * lam / (2 * C_mgf * (n : ℝ))) := by
            gcongr
          have h2 : (n : ℝ) * C_mgf * (a_fac * lam / (2 * C_mgf * (n : ℝ))) = (1 / 2) * (a_fac * lam) := by
            field_simp [hn_pos_r.ne', hC_mgf.ne']
          have h3 : (n : ℝ) * C_mgf * t ^ 2 = t * ((n : ℝ) * C_mgf * t) := by ring
          nlinarith [ht_nn]
        have hexp_half : -t * (a_fac * lam) + (n : ℝ) * C_mgf * t ^ 2 ≤ -(t * (a_fac * lam) / 2) := by
          linarith
        rcases le_total lam0 (a_fac * lam / (2 * C_mgf * (n : ℝ))) with hcase | hcase
        · have ht_eq : t = lam0 := min_eq_left hcase
          have hc1_bd : c₁ * lam ≤ lam0 * (a_fac * lam) / 2 := by
            have h1 := mul_le_mul_of_nonneg_right (min_le_left _ _ : c₁ ≤ lam0 * a_fac / 2) hlam_nn
            exact h1.trans_eq (by ring)
          have hle_exp : Real.exp (-t * (a_fac * lam) + (n : ℝ) * C_mgf * t ^ 2) ≤ Real.exp (-(c₁ * lam)) := by
            rw [ht_eq] at hexp_half ⊢
            exact Real.exp_le_exp.mpr (by linarith)
          refine le_trans hle_exp ?_
          unfold taoG
          simp only [Nat.ne_of_gt hn_pos, ↓reduceIte, abs_of_nonneg (mul_nonneg hc₁.le hlam_nn)]
          linarith [Real.exp_pos (-((c₁ * lam) ^ 2 / (n : ℝ)))]
        · have ht_eq : t = a_fac * lam / (2 * C_mgf * (n : ℝ)) := min_eq_right hcase
          have hc1_bd : c₁ ≤ a_fac / Real.sqrt (4 * C_mgf) := min_le_right _ _
          have hc1_sq : (c₁ * lam) ^ 2 / (n : ℝ) ≤ (t * (a_fac * lam)) / 2 := by
            have hc1_sq' : c₁ ^ 2 ≤ a_fac ^ 2 / (4 * C_mgf) := by
              have := pow_le_pow_left₀ hc₁.le hc1_bd 2
              rw [div_pow, Real.sq_sqrt (by positivity)] at this
              exact this
            have h1 : (c₁ * lam) ^ 2 / (n : ℝ) ≤ (a_fac ^ 2 / (4 * C_mgf)) * lam ^ 2 / (n : ℝ) := by
              have : (c₁ * lam) ^ 2 = c₁ ^ 2 * lam ^ 2 := by ring
              rw [this]; gcongr
            have h2 : (a_fac ^ 2 / (4 * C_mgf)) * lam ^ 2 / (n : ℝ) = (t * (a_fac * lam)) / 2 := by
              rw [ht_eq]; field_simp [hn_pos_r.ne', hC_mgf.ne']; ring
            linarith
          have hle_exp : Real.exp (-t * (a_fac * lam) + (n : ℝ) * C_mgf * t ^ 2) ≤
              Real.exp (-((c₁ * lam) ^ 2 / (n : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
          refine le_trans hle_exp ?_
          unfold taoG
          simp only [Nat.ne_of_gt hn_pos, ↓reduceIte]
          linarith [Real.exp_pos (-|c₁ * lam|)]
      -- Assemble the `2d` coordinate union bound.
      have hle_pt : ∀ L : Fin d → ℤ,
          (if lam ≤ vecL2Norm (Δ L) then pmfConv p n L else 0) ≤
            ∑ i : Fin d, ((if a_fac * lam ≤ Δ L i then pmfConv p n L else 0) +
              (if a_fac * lam ≤ -(Δ L i) then pmfConv p n L else 0)) := by
        intro L
        split_ifs with hL
        · have hcoord : ∃ i : Fin d, a_fac * lam ≤ |Δ L i| := by
            by_contra hno
            push_neg at hno
            have hsum_abs : vecL2Norm (Δ L) ≤ ∑ i : Fin d, |Δ L i| := vecL2Norm_le_sum_abs _
            have hlt : ∑ i : Fin d, |Δ L i| < ∑ _i : Fin d, (a_fac * lam) := by
              refine Finset.sum_lt_sum (fun i _ => (hno i).le) ⟨⟨0, hd⟩, Finset.mem_univ _, hno ⟨0, hd⟩⟩
            have heq : ∑ _i : Fin d, (a_fac * lam) = ((d : ℝ) / (max d 1 : ℝ)) * lam := by
              simp [Finset.sum_const, nsmul_eq_mul, a_fac]; ring
            have hd_le : (d : ℝ) / (max d 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast le_max_left d 1) hm_pos.le
            have hlam_lt : ((d : ℝ) / (max d 1 : ℝ)) * lam ≤ lam := by nlinarith [hlam_pos]
            linarith
          obtain ⟨i, hi⟩ := hcoord
          have hor : a_fac * lam ≤ Δ L i ∨ a_fac * lam ≤ -(Δ L i) := by
            rcases abs_cases (Δ L i) with ⟨hpos, _⟩ | ⟨hneg, _⟩ <;> [left; right] <;> linarith
          have hsingle : pmfConv p n L ≤ (if a_fac * lam ≤ Δ L i then pmfConv p n L else 0) +
              (if a_fac * lam ≤ -(Δ L i) then pmfConv p n L else 0) := by
            rcases hor with h1 | h2
            · simp only [h1, ↓reduceIte]
              split_ifs <;> linarith [hpmf.nonneg L]
            · simp only [h2, ↓reduceIte]
              split_ifs <;> linarith [hpmf.nonneg L]
          exact le_trans hsingle (Finset.single_le_sum (f := fun j =>
            (if a_fac * lam ≤ Δ L j then pmfConv p n L else 0) +
            (if a_fac * lam ≤ -(Δ L j) then pmfConv p n L else 0))
            (fun j _ => add_nonneg (by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])
              (by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])) (Finset.mem_univ i))
        · exact Finset.sum_nonneg fun j _ => add_nonneg
            (by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])
            (by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])
      have hsum_lhs : Summable fun L : Fin d → ℤ => if lam ≤ vecL2Norm (Δ L) then pmfConv p n L else 0 :=
        Summable.of_nonneg_of_le (fun L => by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])
          (fun L => by split_ifs <;> [exact le_rfl; exact hpmf.nonneg L]) hsum_conv
      have hsum_pos_i : ∀ i : Fin d, Summable fun L : Fin d → ℤ =>
          if a_fac * lam ≤ Δ L i then pmfConv p n L else 0 := fun i =>
        Summable.of_nonneg_of_le (fun L => by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])
          (fun L => by split_ifs <;> [exact le_rfl; exact hpmf.nonneg L]) hsum_conv
      have hsum_neg_i : ∀ i : Fin d, Summable fun L : Fin d → ℤ =>
          if a_fac * lam ≤ -(Δ L i) then pmfConv p n L else 0 := fun i =>
        Summable.of_nonneg_of_le (fun L => by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])
          (fun L => by split_ifs <;> [exact le_rfl; exact hpmf.nonneg L]) hsum_conv
      have hsum_rhs : Summable fun L : Fin d → ℤ =>
          ∑ i : Fin d, ((if a_fac * lam ≤ Δ L i then pmfConv p n L else 0) +
            (if a_fac * lam ≤ -(Δ L i) then pmfConv p n L else 0)) :=
        summable_sum fun i _ => (hsum_pos_i i).add (hsum_neg_i i)
      calc ∑' L : Fin d → ℤ, (if lam ≤ vecL2Norm (Δ L) then pmfConv p n L else 0)
          ≤ ∑' L : Fin d → ℤ, ∑ i : Fin d, ((if a_fac * lam ≤ Δ L i then pmfConv p n L else 0) +
              (if a_fac * lam ≤ -(Δ L i) then pmfConv p n L else 0)) :=
              hsum_lhs.tsum_le_tsum hle_pt hsum_rhs
        _ = ∑ i ∈ Finset.univ, ∑' L : Fin d → ℤ, ((if a_fac * lam ≤ Δ L i then pmfConv p n L else 0) +
              (if a_fac * lam ≤ -(Δ L i) then pmfConv p n L else 0)) :=
              tsum_finSum Finset.univ fun i _ => (hsum_pos_i i).add (hsum_neg_i i)
        _ = ∑ i : Fin d, (signedTail 1 i + signedTail (-1) i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [(hsum_pos_i i).tsum_add (hsum_neg_i i)]
              simp [signedTail]
        _ ≤ ∑ _i : Fin d, (taoG n (c₁ * lam) + taoG n (c₁ * lam)) := by
              refine Finset.sum_le_sum fun i _ => add_le_add
                (hcoord_markov 1 (by norm_num) i) (hcoord_markov (-1) (by norm_num) i)
        _ = 2 * (d : ℝ) * taoG n (c₁ * lam) := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-! ## 4. Iterated `d`-Dimensional Fourier Box Integral -/

/-- `d`-dimensional cube `[-π, π]^d` in `Fin d → ℝ`. -/
def boxSet (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (-Real.pi) Real.pi

theorem isCompact_boxSet (d : ℕ) : IsCompact (boxSet d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem boxSet_cons {d : ℕ} {t : ℝ} {v : Fin d → ℝ}
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) (hv : v ∈ boxSet d) :
    Fin.cons t v ∈ boxSet (d + 1) := by
  intro i _
  refine Fin.cases ht (fun j => hv j (Set.mem_univ j)) i

theorem boxSet_tail {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ boxSet (d + 1)) :
    Fin.tail w ∈ boxSet d := fun j _ => hw (Fin.succ j) (Set.mem_univ _)

theorem boxSet_head {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ boxSet (d + 1)) :
    w 0 ∈ Set.Icc (-Real.pi) Real.pi := hw 0 (Set.mem_univ _)

/-- Iterated `d`-dimensional real integral over `[-π, π]^d`. -/
def boxIntegralReal : ∀ (d : ℕ), ((Fin d → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | d + 1, f => ∫ t in (-Real.pi)..Real.pi, boxIntegralReal d (fun v => f (Fin.cons t v))

/-- Iterated `d`-dimensional complex integral over `[-π, π]^d`. -/
def boxIntegralC : ∀ (d : ℕ), ((Fin d → ℝ) → ℂ) → ℂ
  | 0, f => f Fin.elim0
  | d + 1, f => ∫ t in (-Real.pi)..Real.pi, boxIntegralC d (fun v => f (Fin.cons t v))

theorem boxIntegralReal_continuous_param {X : Type*} [TopologicalSpace X] :
    ∀ (d : ℕ) {F : X → (Fin d → ℝ) → ℝ},
      Continuous (fun p : X × (Fin d → ℝ) => F p.1 p.2) →
      Continuous (fun x => boxIntegralReal d (F x))
  | 0, F, hF => by
    have h0 : Continuous (fun x => F x Fin.elim0) := hF.comp (continuous_id.prodMk continuous_const)
    simpa [boxIntegralReal] using h0
  | d + 1, F, hF => by
    have hcons : Continuous (fun p : (X × ℝ) × (Fin d → ℝ) => F p.1.1 (Fin.cons p.1.2 p.2)) :=
      hF.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_finCons (continuous_snd.comp continuous_fst) continuous_snd))
    have ih := boxIntegralReal_continuous_param (X := X × ℝ) d
      (F := fun y v => F y.1 (Fin.cons y.2 v)) hcons
    have ih' : Continuous (Function.uncurry fun x t => boxIntegralReal d (fun v => F x (Fin.cons t v))) := ih
    simpa [boxIntegralReal] using
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x t => boxIntegralReal d (fun v => F x (Fin.cons t v))) ih' (-Real.pi) Real.pi

theorem boxIntegralC_continuous_param {X : Type*} [TopologicalSpace X] :
    ∀ (d : ℕ) {F : X → (Fin d → ℝ) → ℂ},
      Continuous (fun p : X × (Fin d → ℝ) => F p.1 p.2) →
      Continuous (fun x => boxIntegralC d (F x))
  | 0, F, hF => by
    have h0 : Continuous (fun x => F x Fin.elim0) := hF.comp (continuous_id.prodMk continuous_const)
    simpa [boxIntegralC] using h0
  | d + 1, F, hF => by
    have hcons : Continuous (fun p : (X × ℝ) × (Fin d → ℝ) => F p.1.1 (Fin.cons p.1.2 p.2)) :=
      hF.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_finCons (continuous_snd.comp continuous_fst) continuous_snd))
    have ih := boxIntegralC_continuous_param (X := X × ℝ) d
      (F := fun y v => F y.1 (Fin.cons y.2 v)) hcons
    have ih' : Continuous (Function.uncurry fun x t => boxIntegralC d (fun v => F x (Fin.cons t v))) := ih
    simpa [boxIntegralC] using
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x t => boxIntegralC d (fun v => F x (Fin.cons t v))) ih' (-Real.pi) Real.pi

theorem boxIntegralReal_mono :
    ∀ (d : ℕ) {f g : (Fin d → ℝ) → ℝ}, Continuous f → Continuous g →
      (∀ t ∈ boxSet d, f t ≤ g t) →
      boxIntegralReal d f ≤ boxIntegralReal d g
  | 0, f, g, _, _, hfg => by
    exact hfg Fin.elim0 (fun i _ => i.elim0)
  | d + 1, f, g, hf, hg, hfg => by
    dsimp [boxIntegralReal]
    have hF_cont : Continuous (fun t => boxIntegralReal d (fun v => f (Fin.cons t v))) :=
      boxIntegralReal_continuous_param (X := ℝ) d (hf.comp (continuous_finCons continuous_fst continuous_snd))
    have hG_cont : Continuous (fun t => boxIntegralReal d (fun v => g (Fin.cons t v))) :=
      boxIntegralReal_continuous_param (X := ℝ) d (hg.comp (continuous_finCons continuous_fst continuous_snd))
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hF_cont.intervalIntegrable _ _) (hG_cont.intervalIntegrable _ _) fun t ht => ?_
    exact boxIntegralReal_mono d (hf.comp (continuous_finCons continuous_const continuous_id))
      (hg.comp (continuous_finCons continuous_const continuous_id)) fun v hv => hfg (Fin.cons t v) (boxSet_cons ht hv)

theorem boxIntegralReal_add :
    ∀ (d : ℕ) {f g : (Fin d → ℝ) → ℝ}, Continuous f → Continuous g →
      boxIntegralReal d (fun t => f t + g t) = boxIntegralReal d f + boxIntegralReal d g
  | 0, f, g, _, _ => rfl
  | d + 1, f, g, hf, hg => by
    dsimp [boxIntegralReal]
    have hinner : (fun t => boxIntegralReal d (fun v => f (Fin.cons t v) + g (Fin.cons t v))) =
        fun t => boxIntegralReal d (fun v => f (Fin.cons t v)) + boxIntegralReal d (fun v => g (Fin.cons t v)) := by
      ext t
      exact boxIntegralReal_add d (hf.comp (continuous_finCons continuous_const continuous_id))
        (hg.comp (continuous_finCons continuous_const continuous_id))
    rw [hinner]
    have hF_cont : Continuous (fun t => boxIntegralReal d (fun v => f (Fin.cons t v))) :=
      boxIntegralReal_continuous_param (X := ℝ) d (hf.comp (continuous_finCons continuous_fst continuous_snd))
    have hG_cont : Continuous (fun t => boxIntegralReal d (fun v => g (Fin.cons t v))) :=
      boxIntegralReal_continuous_param (X := ℝ) d (hg.comp (continuous_finCons continuous_fst continuous_snd))
    exact intervalIntegral.integral_add (hF_cont.intervalIntegrable _ _) (hG_cont.intervalIntegrable _ _)

theorem boxIntegralReal_const :
    ∀ (d : ℕ) (c : ℝ), boxIntegralReal d (fun _ => c) = (2 * Real.pi) ^ d * c
  | 0, c => by simp [boxIntegralReal]
  | d + 1, c => by
    dsimp [boxIntegralReal]
    simp_rw [boxIntegralReal_const d c]
    rw [intervalIntegral.integral_const, sub_neg_eq_add]
    ring

theorem norm_boxIntegralC_le :
    ∀ (d : ℕ) {f : (Fin d → ℝ) → ℂ}, Continuous f →
      ‖boxIntegralC d f‖ ≤ boxIntegralReal d (fun t => ‖f t‖)
  | 0, f, _ => le_rfl
  | d + 1, f, hf => by
    dsimp [boxIntegralC, boxIntegralReal]
    have hbd : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
        ‖boxIntegralC d (fun v => f (Fin.cons t v))‖ ≤
          boxIntegralReal d (fun v => ‖f (Fin.cons t v)‖) := fun t _ =>
      norm_boxIntegralC_le d (hf.comp (continuous_finCons continuous_const continuous_id))
    have hcont : Continuous (fun t => boxIntegralReal d (fun v => ‖f (Fin.cons t v)‖)) :=
      boxIntegralReal_continuous_param (X := ℝ) d (hf.norm.comp (continuous_finCons continuous_fst continuous_snd))
    exact intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
      (ae_of_all _ fun t ht => hbd t (by
        have hIoc : t ∈ Set.Ioc (-Real.pi) Real.pi := by
          simpa [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] using ht
        exact ⟨hIoc.1.le, hIoc.2⟩))
      (hcont.intervalIntegrable _ _)

theorem boxIntegralReal_const_mul :
    ∀ (d : ℕ) (c : ℝ) (f : (Fin d → ℝ) → ℝ),
      boxIntegralReal d (fun t => c * f t) = c * boxIntegralReal d f
  | 0, _, _ => rfl
  | d + 1, c, f => by
    dsimp [boxIntegralReal]
    have hinner : (fun t => boxIntegralReal d (fun v => c * f (Fin.cons t v))) =
        fun t => c * boxIntegralReal d (fun v => f (Fin.cons t v)) := by
      ext t; exact boxIntegralReal_const_mul d c _
    rw [hinner, intervalIntegral.integral_const_mul]

theorem boxIntegralC_const_mul :
    ∀ (d : ℕ) (c : ℂ) (f : (Fin d → ℝ) → ℂ),
      boxIntegralC d (fun t => c * f t) = c * boxIntegralC d f
  | 0, _, _ => rfl
  | d + 1, c, f => by
    dsimp [boxIntegralC]
    have hinner : (fun t => boxIntegralC d (fun v => c * f (Fin.cons t v))) =
        fun t => c * boxIntegralC d (fun v => f (Fin.cons t v)) := by
      ext t; exact boxIntegralC_const_mul d c _
    rw [hinner, intervalIntegral.integral_const_mul]

theorem boxIntegralReal_prod :
    ∀ (d : ℕ) (g : Fin d → ℝ → ℝ), (∀ i, Continuous (g i)) →
      boxIntegralReal d (fun t => ∏ i : Fin d, g i (t i)) =
        ∏ i : Fin d, ∫ s in (-Real.pi)..Real.pi, g i s
  | 0, _, _ => by simp [boxIntegralReal]
  | d + 1, g, hg => by
    dsimp [boxIntegralReal]
    have hinner : (fun t : ℝ => boxIntegralReal d (fun v => ∏ i : Fin (d + 1), g i ((Fin.cons t v : Fin (d + 1) → ℝ) i))) =
        fun t : ℝ => g 0 t * boxIntegralReal d (fun v => ∏ j : Fin d, g j.succ (v j)) := by
      ext t
      have hfn : (fun v : Fin d → ℝ => ∏ i : Fin (d + 1), g i ((Fin.cons t v : Fin (d + 1) → ℝ) i)) =
          fun v => g 0 t * ∏ j : Fin d, g j.succ (v j) := by
        ext v; rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hfn, boxIntegralReal_const_mul]
    rw [hinner, intervalIntegral.integral_mul_const,
      boxIntegralReal_prod d (fun j => g j.succ) (fun j => hg j.succ),
      ← Fin.prod_univ_succ (fun i => ∫ s in (-Real.pi)..Real.pi, g i s)]

theorem boxIntegralC_prod :
    ∀ (d : ℕ) (g : Fin d → ℝ → ℂ), (∀ i, Continuous (g i)) →
      boxIntegralC d (fun t => ∏ i : Fin d, g i (t i)) =
        ∏ i : Fin d, ∫ s in (-Real.pi)..Real.pi, g i s
  | 0, _, _ => by simp [boxIntegralC]
  | d + 1, g, hg => by
    dsimp [boxIntegralC]
    have hinner : (fun t : ℝ => boxIntegralC d (fun v => ∏ i : Fin (d + 1), g i ((Fin.cons t v : Fin (d + 1) → ℝ) i))) =
        fun t : ℝ => g 0 t * boxIntegralC d (fun v => ∏ j : Fin d, g j.succ (v j)) := by
      ext t
      have hfn : (fun v : Fin d → ℝ => ∏ i : Fin (d + 1), g i ((Fin.cons t v : Fin (d + 1) → ℝ) i)) =
          fun v => g 0 t * ∏ j : Fin d, g j.succ (v j) := by
        ext v; rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hfn, boxIntegralC_const_mul]
    rw [hinner, intervalIntegral.integral_mul_const,
      boxIntegralC_prod d (fun j => g j.succ) (fun j => hg j.succ),
      ← Fin.prod_univ_succ (fun i => ∫ s in (-Real.pi)..Real.pi, g i s)]

/-- 1D Fourier orthogonality `∫_{-π}^{π} exp(i k t) dt = 2π` if `k = 0` else `0`. -/
theorem fourier_orthog_1d (k : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℝ) * t) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [intervalIntegral.integral_const, Complex.real_smul]
    push_cast; ring
  · let c : ℂ := Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := h1.cexp.div_const c
      simpa [mul_div_cancel_right₀ (Complex.exp (c * (t : ℂ))) hc] using h2
    have hcont : Continuous fun t : ℝ => Complex.exp (c * (t : ℂ)) :=
      (continuous_const.mul Complex.continuous_ofReal).cexp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
    have hcast : (fun s : ℝ => Complex.exp (Complex.I * (k : ℝ) * s)) =
        fun s : ℝ => Complex.exp (c * (s : ℂ)) := by
      ext s; rfl
    rw [hcast, hftc]
    have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨k, ?_⟩
      dsimp [c]; push_cast; ring
    rw [hper, sub_self]

theorem boxIntegralC_fourier_orthog (d : ℕ) (v : Fin d → ℤ) :
    boxIntegralC d (fun t => Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))) =
      if v = 0 then ((2 * Real.pi) ^ d : ℂ) else 0 := by
  have hprod : (fun t : Fin d → ℝ => Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))) =
      fun t => ∏ i : Fin d, Complex.exp (Complex.I * (v i : ℝ) * t i) := by
    ext t
    unfold vecDot
    push_cast
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => by congr 1; ring
  have hcont_i : ∀ i : Fin d, Continuous fun s : ℝ => Complex.exp (Complex.I * (v i : ℝ) * s) := fun i =>
    ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal).cexp
  rw [hprod, boxIntegralC_prod d _ hcont_i]
  simp_rw [fourier_orthog_1d]
  split_ifs with hv
  · subst hv; simp [Finset.prod_const]
  · have hex : ∃ i : Fin d, v i ≠ 0 := by
      by_contra h; apply hv; ext i; exact not_not.mp fun hi => h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem boxIntegralC_tsum {α : Type*} [Countable α] :
    ∀ (d : ℕ) {F : α → (Fin d → ℝ) → ℂ} {bound : α → ℝ},
      (∀ a, Continuous (F a)) →
      (∀ a, ∀ t ∈ boxSet d, ‖F a t‖ ≤ bound a) →
      Summable bound →
      boxIntegralC d (fun t => ∑' a, F a t) = ∑' a, boxIntegralC d (F a)
  | 0, F, _, _, _, _ => by simp [boxIntegralC]
  | d + 1, F, bound, hF_cont, hF_bd, hbound_sum => by
    dsimp [boxIntegralC]
    let G : α → ℝ → ℂ := fun a t => boxIntegralC d (fun v => F a (Fin.cons t v))
    have hG_cont : ∀ a, Continuous (G a) := fun a =>
      boxIntegralC_continuous_param (X := ℝ) d ((hF_cont a).comp (continuous_finCons continuous_fst continuous_snd))
    have hG_bd : ∀ a, ∀ t ∈ Set.Icc (-Real.pi) Real.pi, ‖G a t‖ ≤ (2 * Real.pi) ^ d * bound a := by
      intro a t ht
      have h1 := norm_boxIntegralC_le d
        ((hF_cont a).comp (continuous_finCons (continuous_const : Continuous fun _ : Fin d → ℝ => t) continuous_id))
      have h2 := boxIntegralReal_mono d
        ((hF_cont a).norm.comp (continuous_finCons (continuous_const : Continuous fun _ : Fin d → ℝ => t) continuous_id))
        continuous_const
        fun v hv => hF_bd a (Fin.cons t v) (boxSet_cons ht hv)
      rw [boxIntegralReal_const] at h2
      exact le_trans h1 h2
    have ih_pt : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
        boxIntegralC d (fun v => ∑' a, F a (Fin.cons t v)) = ∑' a, G a t := by
      intro t ht
      exact boxIntegralC_tsum d
        (fun a => (hF_cont a).comp (continuous_finCons (continuous_const : Continuous fun _ : Fin d → ℝ => t) continuous_id))
        (fun a v hv => hF_bd a (Fin.cons t v) (boxSet_cons ht hv))
        hbound_sum
    have htsum_pt : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
        HasSum (fun a => G a t) (boxIntegralC d (fun v => ∑' a, F a (Fin.cons t v))) := by
      intro t ht
      rw [ih_pt t ht]
      exact (Summable.of_norm_bounded (hbound_sum.mul_left ((2 * Real.pi) ^ d)) (fun a => hG_bd a t ht)).hasSum
    have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := volume) (a := -Real.pi) (b := Real.pi)
      (F := G) (f := fun t => boxIntegralC d (fun v => ∑' a, F a (Fin.cons t v)))
      (fun a _ => (2 * Real.pi) ^ d * bound a)
      (fun a => (hG_cont a).aestronglyMeasurable)
      (fun a => ae_of_all _ fun t ht => hG_bd a t (by
        have hIoc : t ∈ Set.Ioc (-Real.pi) Real.pi := by
          simpa [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] using ht
        exact ⟨hIoc.1.le, hIoc.2⟩))
      (ae_of_all _ fun _ _ => hbound_sum.mul_left _)
      intervalIntegrable_const
      (ae_of_all _ fun t ht => htsum_pt t (by
        have hIoc : t ∈ Set.Ioc (-Real.pi) Real.pi := by
          simpa [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] using ht
        exact ⟨hIoc.1.le, hIoc.2⟩))
    exact hdom.tsum_eq.symm

/-! ## 5. Tilted Characteristic Function, Fourier Inversion & Non-Degeneracy -/

/-- Tilted Fourier transform `E[exp(λ · v + i t · v)]`. -/
def tiltedChar {d : ℕ} (p : (Fin d → ℤ) → ℝ) (lam t : Fin d → ℝ) : ℂ :=
  ∑' v : Fin d → ℤ,
    ((p v * Real.exp (vecDot lam (fun i => (v i : ℝ)))) : ℂ) *
      Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))

theorem vecDot_continuous_left {d : ℕ} (y : Fin d → ℝ) :
    Continuous (fun t : Fin d → ℝ => vecDot t y) := by
  unfold vecDot
  exact continuous_finSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const

theorem vecDot_continuous_right {d : ℕ} (x : Fin d → ℝ) :
    Continuous (fun y : Fin d → ℝ => vecDot x y) := by
  unfold vecDot
  exact continuous_finSum Finset.univ fun i _ => continuous_const.mul (continuous_apply i)

theorem norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem tiltedChar_continuous_t {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀)
    {lam : Fin d → ℝ} (hlam : vecL2Norm lam ≤ c₀ / (4 * (max d 1 : ℝ))) :
    Continuous fun t : Fin d → ℝ => tiltedChar p lam t := by
  refine continuous_tsum (fun v => continuous_const.mul
    ((Complex.continuous_ofReal.comp (vecDot_continuous_left _)).const_mul Complex.I |>.cexp))
    (tilted_term_summable hp htail hlam) fun v t => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_exp_I_mul_real, mul_one,
    Real.norm_of_nonneg (hp.nonneg v), Real.norm_of_nonneg (Real.exp_pos _ |>.le)]

private theorem tiltedChar_pow_step {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀)
    {lam : Fin d → ℝ} (hlam : vecL2Norm lam ≤ c₀ / (4 * (max d 1 : ℝ))) (t : Fin d → ℝ)
    (n : ℕ)
    (ih : (tiltedChar p lam t) ^ n =
      ∑' L : Fin d → ℤ,
        ((pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℂ) *
          Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ))))) :
    (tiltedChar p lam t) ^ (n + 1) =
      ∑' L : Fin d → ℤ,
        ((pmfConv p (n + 1) L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℂ) *
          Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))) := by
  have hsum_real := pmfConv_tilted_summable_and_tsum hp.nonneg lam
    (tilted_term_summable hp htail hlam) n
  let a : (Fin d → ℤ) → ℂ := fun u =>
    ((p u * Real.exp (vecDot lam (fun i => (u i : ℝ)))) : ℂ) *
      Complex.exp (Complex.I * ↑(vecDot t (fun i => (u i : ℝ))))
  let b : (Fin d → ℤ) → ℂ := fun w =>
    ((pmfConv p n w * Real.exp (vecDot lam (fun i => (w i : ℝ)))) : ℂ) *
      Complex.exp (Complex.I * ↑(vecDot t (fun i => (w i : ℝ))))
  have ha_norm : ∀ u, ‖a u‖ = p u * Real.exp (vecDot lam (fun i => (u i : ℝ))) := fun u => by
    dsimp [a]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_exp_I_mul_real, mul_one,
      Real.norm_of_nonneg (hp.nonneg u), Real.norm_of_nonneg (Real.exp_pos _ |>.le)]
  have hb_norm : ∀ w, ‖b w‖ = pmfConv p n w * Real.exp (vecDot lam (fun i => (w i : ℝ))) := fun w => by
    dsimp [b]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_exp_I_mul_real, mul_one,
      Real.norm_of_nonneg (pmfConv_nonneg hp.nonneg n w), Real.norm_of_nonneg (Real.exp_pos _ |>.le)]
  have ha_norm_sum : Summable fun u => ‖a u‖ := by
    simp_rw [ha_norm]; exact tilted_term_summable hp htail hlam
  have hb_norm_sum : Summable fun w => ‖b w‖ := by
    simp_rw [hb_norm]; exact hsum_real.1
  have ha_sum : Summable a := Summable.of_norm_bounded ha_norm_sum fun _ => le_rfl
  have hb_sum : Summable b := Summable.of_norm_bounded hb_norm_sum fun _ => le_rfl
  have hL_hasSum := summable_conv_hasSum_C a b ha_norm_sum hb_norm_sum ha_sum hb_sum
  have hL_eq : ∀ L : Fin d → ℤ,
      ((pmfConv p (n + 1) L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℂ) *
        Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))) = ∑' u, a u * b (L - u) := by
    intro L
    change (((∑' u, p u * pmfConv p n (L - u)) * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℂ) *
        Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))) = _
    have hfib : Summable fun u => p u * pmfConv p n (L - u) :=
      Summable.of_nonneg_of_le (fun u => mul_nonneg (hp.nonneg u) (pmfConv_nonneg hp.nonneg n (L - u)))
        (fun u => mul_le_of_le_one_right (hp.nonneg u) (pmfConv_le_one hp n (L - u))) hp.summable
    have hc_sum : Summable fun u : Fin d → ℤ => Complex.ofRealCLM (p u * pmfConv p n (L - u)) :=
      Complex.ofRealCLM.summable hfib
    rw [Complex.ofReal_tsum]
    change (∑' u, Complex.ofRealCLM (p u * pmfConv p n (L - u))) *
        (Real.exp (vecDot lam (fun i => (L i : ℝ))) : ℂ) *
        Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))) = _
    rw [← hc_sum.tsum_mul_right, ← (hc_sum.mul_right _).tsum_mul_right]
    refine tsum_congr fun u => ?_
    have hc_u : Complex.ofRealCLM (p u * pmfConv p n (L - u)) =
        (p u : ℂ) * (pmfConv p n (L - u) : ℂ) := by simp
    rw [hc_u]
    have hdot_lam : vecDot lam (fun i => (L i : ℝ)) =
        vecDot lam (fun i => (u i : ℝ)) + vecDot lam (fun i => ((L - u) i : ℝ)) := by
      unfold vecDot; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub]; ring
    have hdot_t : vecDot t (fun i => (L i : ℝ)) =
        vecDot t (fun i => (u i : ℝ)) + vecDot t (fun i => ((L - u) i : ℝ)) := by
      unfold vecDot; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub]; ring
    dsimp [a, b]
    rw [hdot_lam, Real.exp_add, hdot_t]
    push_cast
    rw [mul_add, Complex.exp_add]
    simp only [Pi.sub_apply, Int.cast_sub]
    ring
  have hpow_split : (tiltedChar p lam t) ^ (n + 1) = (tiltedChar p lam t) * (tiltedChar p lam t) ^ n :=
    pow_succ' _ _
  rw [hpow_split, ih]
  change (∑' u, a u) * (∑' w, b w) = _
  rw [← hL_hasSum.tsum_eq]
  exact tsum_congr fun L => (hL_eq L).symm

theorem tiltedChar_pow_eq {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀)
    {lam : Fin d → ℝ} (hlam : vecL2Norm lam ≤ c₀ / (4 * (max d 1 : ℝ))) (t : Fin d → ℝ) :
    ∀ n : ℕ, (tiltedChar p lam t) ^ n =
      ∑' L : Fin d → ℤ,
        ((pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℂ) *
          Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ))))
  | 0 => by
    have h0 : (fun L : Fin d → ℤ =>
        ((pmfConv p 0 L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℂ) *
          Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ))))) =
        fun L => if L = 0 then (1 : ℂ) else 0 := by
      ext L
      rcases eq_or_ne L 0 with rfl | hL
      · simp [pmfConv, vecDot]
      · simp [pmfConv, hL]
    rw [pow_zero, h0, tsum_ite_eq]
  | n + 1 => tiltedChar_pow_step hp htail hlam t n (tiltedChar_pow_eq hp htail hlam t n)

theorem tilted_fourier_inversion_bound {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀)
    {lam : Fin d → ℝ} (hlam : vecL2Norm lam ≤ c₀ / (4 * (max d 1 : ℝ)))
    (n : ℕ) (L : Fin d → ℤ) :
    pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ))) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * boxIntegralReal d (fun t => ‖tiltedChar p lam t‖ ^ n) := by
  have hsum_real := (pmfConv_tilted_summable_and_tsum hp.nonneg lam
    (tilted_term_summable hp htail hlam) n).1
  let F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun M t =>
    ((pmfConv p n M * Real.exp (vecDot lam (fun i => (M i : ℝ)))) : ℂ) *
      Complex.exp (Complex.I * ↑(vecDot t (fun i => ((M - L) i : ℝ))))
  have hF_cont : ∀ M, Continuous (F M) := fun M =>
    continuous_const.mul ((Complex.continuous_ofReal.comp (vecDot_continuous_left _)).const_mul Complex.I |>.cexp)
  have hF_bd : ∀ M t, t ∈ boxSet d →
      ‖F M t‖ ≤ pmfConv p n M * Real.exp (vecDot lam (fun i => (M i : ℝ))) := by
    intro M t _
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_exp_I_mul_real, mul_one,
      Real.norm_of_nonneg (pmfConv_nonneg hp.nonneg n M), Real.norm_of_nonneg (Real.exp_pos _ |>.le)]
  have hfn_eq : ∀ t : Fin d → ℝ,
      (tiltedChar p lam t) ^ n * Complex.exp (-Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))) =
        ∑' M : Fin d → ℤ, F M t := by
    intro t
    rw [tiltedChar_pow_eq hp htail hlam t n]
    have hM_sum : Summable fun M : Fin d → ℤ =>
        ((pmfConv p n M * Real.exp (vecDot lam (fun i => (M i : ℝ)))) : ℂ) *
          Complex.exp (Complex.I * ↑(vecDot t (fun i => (M i : ℝ)))) :=
      Summable.of_norm_bounded hsum_real fun M => by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_exp_I_mul_real, mul_one,
          Real.norm_of_nonneg (pmfConv_nonneg hp.nonneg n M), Real.norm_of_nonneg (Real.exp_pos _ |>.le)]
    rw [← hM_sum.tsum_mul_right]
    refine tsum_congr fun M => ?_
    dsimp [F]
    have hdiff : vecDot t (fun i => (M i : ℝ) - (L i : ℝ)) =
        vecDot t (fun i => (M i : ℝ)) - vecDot t (fun i => (L i : ℝ)) :=
      vecDot_sub t (fun i => (M i : ℝ)) (fun i => (L i : ℝ))
    simp only [Pi.sub_apply, Int.cast_sub]
    rw [hdiff]
    push_cast
    rw [mul_sub, Complex.exp_sub]
    have hexp_neg : Complex.exp (-Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))) =
        (Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [hexp_neg]; ring
  have hint_eq : boxIntegralC d (fun t =>
      (tiltedChar p lam t) ^ n * Complex.exp (-Complex.I * ↑(vecDot t (fun i => (L i : ℝ))))) =
      (((2 * Real.pi) ^ d * (pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℝ) : ℂ) := by
    simp_rw [hfn_eq]
    rw [boxIntegralC_tsum d hF_cont hF_bd hsum_real]
    have hterm : ∀ M : Fin d → ℤ, boxIntegralC d (F M) =
        if M = L then
          (((2 * Real.pi) ^ d * (pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℝ) : ℂ)
        else 0 := by
      intro M
      dsimp [F]
      rw [boxIntegralC_const_mul, boxIntegralC_fourier_orthog]
      by_cases hML : M = L
      · subst hML
        have h0 : (fun i => M i - M i) = 0 := funext fun _ => sub_self _
        rw [h0, if_pos rfl, if_pos rfl]
        push_cast; ring
      · have hsub0 : (fun i => M i - L i) ≠ 0 := fun h => hML (funext fun i => sub_eq_zero.mp (congr_fun h i))
        rw [if_neg hsub0, if_neg hML, mul_zero]
    simp_rw [hterm]
    rw [tsum_ite_eq]
  have hnorm_lhs : ‖boxIntegralC d (fun t =>
      (tiltedChar p lam t) ^ n * Complex.exp (-Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))))‖ =
      (2 * Real.pi) ^ d * (pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) := by
    rw [hint_eq, Complex.norm_real, Real.norm_of_nonneg]
    exact mul_nonneg (by positivity) (mul_nonneg (pmfConv_nonneg hp.nonneg n L) (Real.exp_pos _ |>.le))
  have hcont_int : Continuous fun t : Fin d → ℝ =>
      (tiltedChar p lam t) ^ n * Complex.exp (-Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))) :=
    ((tiltedChar_continuous_t hp htail hlam).pow n).mul
      ((Complex.continuous_ofReal.comp (vecDot_continuous_left _)).const_mul (-Complex.I) |>.cexp)
  have hnorm_box := norm_boxIntegralC_le d hcont_int
  have hnorm_fn : (fun t : Fin d → ℝ => ‖(tiltedChar p lam t) ^ n *
      Complex.exp (-Complex.I * ↑(vecDot t (fun i => (L i : ℝ))))‖) =
      fun t => ‖tiltedChar p lam t‖ ^ n := by
    ext t
    have hneg : ‖Complex.exp (-Complex.I * ↑(vecDot t (fun i => (L i : ℝ))))‖ = 1 := by
      rw [show -Complex.I * ↑(vecDot t (fun i => (L i : ℝ))) = Complex.I * ↑(-vecDot t (fun i => (L i : ℝ))) by
        push_cast; ring]
      exact norm_exp_I_mul_real _
    rw [norm_mul, norm_pow, hneg, mul_one]
  rw [hnorm_lhs, hnorm_fn] at hnorm_box
  have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  calc pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))
      = (2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ d *
          (pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ))))) := by
          rw [← Real.rpow_natCast (2 * Real.pi) d, ← mul_assoc, ← Real.rpow_add (by positivity)]
          simp
    _ ≤ (2 * Real.pi) ^ (-(d : ℝ)) * boxIntegralReal d (fun t => ‖tiltedChar p lam t‖ ^ n) := by
          gcongr

/-- Generalized difference functional `diffD q t = ∑_{(v,w)} q(v) q(w) (1 - cos(t · (v - w)))`. -/
def diffD {d : ℕ} (q : (Fin d → ℤ) → ℝ) (t : Fin d → ℝ) : ℝ :=
  ∑' x : (Fin d → ℤ) × (Fin d → ℤ),
    q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))))

theorem char_norm_sq_eq {d : ℕ} {q : (Fin d → ℤ) → ℝ}
    (hq_nn : ∀ v, 0 ≤ q v) (hq_sum : Summable q) (t : Fin d → ℝ) :
    ‖∑' v : Fin d → ℤ, (q v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))‖ ^ 2 =
      (∑' v : Fin d → ℤ, q v) ^ 2 - diffD q t := by
  let a : (Fin d → ℤ) → ℂ := fun v =>
    (q v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))
  have ha_sum : Summable a := Summable.of_norm_bounded hq_sum fun v => by
    dsimp [a]
    rw [norm_mul, Complex.norm_real, norm_exp_I_mul_real, mul_one, Real.norm_of_nonneg (hq_nn v)]
  have hprod_real : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) => q x.1 * q x.2 :=
    summable_prod_mul_of_nonneg hq_nn hq_nn hq_sum hq_sum
  have hprod_c : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) => a x.1 * starRingEnd ℂ (a x.2) := by
    refine Summable.of_norm_bounded hprod_real fun x => ?_
    dsimp [a]
    rw [norm_mul, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      norm_exp_I_mul_real, norm_exp_I_mul_real, mul_one, mul_one,
      Real.norm_of_nonneg (hq_nn x.1), Real.norm_of_nonneg (hq_nn x.2)]
  have hmul_eq : (∑' v, a v) * starRingEnd ℂ (∑' w, a w) =
      ∑' x : (Fin d → ℤ) × (Fin d → ℤ), a x.1 * starRingEnd ℂ (a x.2) := by
    rw [show starRingEnd ℂ (∑' w, a w) = Complex.conjCLE (∑' w, a w) from rfl,
      Complex.conjCLE.map_tsum]
    simp_rw [show ∀ z : ℂ, Complex.conjCLE z = starRingEnd ℂ z from fun _ => rfl]
    have hconj_sum : Summable fun w => starRingEnd ℂ (a w) := Complex.conjCLE.summable.mpr ha_sum
    rw [← ha_sum.tsum_mul_right]
    have hinner : ∀ u, a u * (∑' w, starRingEnd ℂ (a w)) = ∑' w, a u * starRingEnd ℂ (a w) := fun u =>
      (hconj_sum.tsum_mul_left (a u)).symm
    simp_rw [hinner]
    exact (hprod_c.hasSum.prod_fiberwise fun u => (hconj_sum.mul_left (a u)).hasSum).tsum_eq
  have hterm_re : ∀ x : (Fin d → ℤ) × (Fin d → ℤ),
      (a x.1 * starRingEnd ℂ (a x.2)).re =
        q x.1 * q x.2 * Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) := by
    intro x
    dsimp [a]
    have hconj : starRingEnd ℂ ((q x.2 : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (x.2 i : ℝ))))) =
        (q x.2 : ℂ) * Complex.exp (-Complex.I * ↑(vecDot t (fun i => (x.2 i : ℝ)))) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [map_mul]
    rw [hconj]
    have hsub : vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) =
        vecDot t (fun i => (x.1 i : ℝ)) - vecDot t (fun i => (x.2 i : ℝ)) := vecDot_sub _ _ _
    have hexp : Complex.exp (Complex.I * ↑(vecDot t (fun i => (x.1 i : ℝ)))) *
        Complex.exp (-Complex.I * ↑(vecDot t (fun i => (x.2 i : ℝ)))) =
        Complex.exp (↑(vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) * Complex.I) := by
      rw [← Complex.exp_add, hsub]
      congr 1; push_cast; ring
    calc ((q x.1 : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (x.1 i : ℝ)))) *
          ((q x.2 : ℂ) * Complex.exp (-Complex.I * ↑(vecDot t (fun i => (x.2 i : ℝ)))))).re
        = ((q x.1 * q x.2 : ℂ) * (Complex.exp (Complex.I * ↑(vecDot t (fun i => (x.1 i : ℝ)))) *
            Complex.exp (-Complex.I * ↑(vecDot t (fun i => (x.2 i : ℝ)))))).re := by ring_nf
      _ = ((q x.1 * q x.2 : ℝ) * Complex.exp (↑(vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) * Complex.I)).re := by
            rw [hexp]; push_cast; rfl
      _ = q x.1 * q x.2 * Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) := by
            rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hnorm_sq : ‖∑' v, a v‖ ^ 2 = ((∑' v, a v) * starRingEnd ℂ (∑' w, a w)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have htsum_re : (∑' x : (Fin d → ℤ) × (Fin d → ℤ), a x.1 * starRingEnd ℂ (a x.2)).re =
      ∑' x : (Fin d → ℤ) × (Fin d → ℤ), (a x.1 * starRingEnd ℂ (a x.2)).re :=
    Complex.reCLM.map_tsum hprod_c
  have hdiff_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
      q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) :=
    Summable.of_nonneg_of_le
      (fun x => mul_nonneg (mul_nonneg (hq_nn x.1) (hq_nn x.2)) (sub_nonneg.mpr (Real.cos_le_one _)))
      (fun x => by
        have hbd : 1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ≤ 2 := by
          linarith [Real.neg_one_le_cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))]
        have := mul_le_mul_of_nonneg_left hbd (mul_nonneg (hq_nn x.1) (hq_nn x.2))
        linarith)
      (hprod_real.mul_left 2)
  have hq_sq : (∑' v, q v) ^ 2 = ∑' x : (Fin d → ℤ) × (Fin d → ℤ), q x.1 * q x.2 := by
    rw [sq, ← hq_sum.tsum_mul_right]
    exact (hprod_real.hasSum.prod_fiberwise fun u => hq_sum.hasSum.mul_left (q u)).tsum_eq
  rw [hnorm_sq, hmul_eq, htsum_re]
  simp_rw [hterm_re]
  rw [hq_sq]
  unfold diffD
  rw [← hprod_real.tsum_sub hdiff_sum]
  exact tsum_congr fun x => by ring

/-- Elementary FTC cosine lower bound: `1 - cos θ ≥ θ² / 4` on `|θ| ≤ 1`. -/
theorem one_sub_cos_ge_sq_div_four {θ : ℝ} (hθ : |θ| ≤ 1) : θ ^ 2 / 4 ≤ 1 - Real.cos θ := by
  let x : ℝ := |θ|
  have hx0 : 0 ≤ x := abs_nonneg θ
  have hx1 : x ≤ 1 := hθ
  have hpi3 : (1 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hcos_lb : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ Real.cos u := by
    intro u hu
    have hanti := Real.strictAntiOn_cos.antitoneOn
    have hu' : u ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hu.1, le_trans hu.2 (by linarith [Real.pi_gt_three])⟩
    have hpi' : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    simpa [Real.cos_pi_div_three] using hanti hu' hpi' (le_trans hu.2 hpi3)
  have hsin_lb : ∀ s ∈ Set.Icc (0 : ℝ) 1, s / 2 ≤ Real.sin s := by
    intro s hs
    have hftc : Real.sin s = ∫ u in (0 : ℝ)..s, Real.cos u := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) s, HasDerivAt Real.sin (Real.cos u) u := fun u _ =>
        Real.hasDerivAt_sin u
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Real.continuous_cos.intervalIntegrable 0 s)
      simpa [Real.sin_zero] using this.symm
    rw [hftc]
    have hmono := intervalIntegral.integral_mono_on hs.1
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) MeasureTheory.volume 0 s)
      (Real.continuous_cos.intervalIntegrable 0 s) fun u hu => hcos_lb u ⟨hu.1, le_trans hu.2 hs.2⟩
    simpa [intervalIntegral.integral_const, sub_zero, mul_comm, div_eq_mul_inv] using hmono
  have hcos_ftc : 1 - Real.cos x = ∫ s in (0 : ℝ)..x, Real.sin s := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun t => 1 - Real.cos t) (Real.sin s) s := by
      intro s _
      convert (hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s) using 1
      ring
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Real.continuous_sin.intervalIntegrable 0 x)
    simpa [Real.cos_zero] using this.symm
  have hlin_int : ∫ s in (0 : ℝ)..x, (id s / 2) = x ^ 2 / 4 := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun t => t ^ 2 / 4) (id s / 2) s := by
      intro s _; convert ((hasDerivAt_pow 2 s).div_const 4) using 1; dsimp; ring
    have hcont : Continuous fun s : ℝ => id s / 2 := continuous_id.div_const 2
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)
    simpa using this
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx0
    ((continuous_id.div_const 2).intervalIntegrable 0 x)
    (Real.continuous_sin.intervalIntegrable 0 x) fun s hs => hsin_lb s ⟨hs.1, le_trans hs.2 hx1⟩
  rw [hlin_int, ← hcos_ftc] at hmono
  have hcos_abs : Real.cos x = Real.cos θ := Real.cos_abs θ
  have hx_sq : x ^ 2 = θ ^ 2 := sq_abs θ
  linarith

/-- Elementary FTC cosine upper bound: `1 - cos θ ≤ θ² / 2` for all `θ : ℝ`. -/
theorem one_sub_cos_le_sq_div_two (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  let x : ℝ := |θ|
  have hx0 : 0 ≤ x := abs_nonneg θ
  have hsin_ub : ∀ s : ℝ, 0 ≤ s → Real.sin s ≤ s := by
    intro s hs
    have hftc : Real.sin s = ∫ u in (0 : ℝ)..s, Real.cos u := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) s, HasDerivAt Real.sin (Real.cos u) u := fun u _ =>
        Real.hasDerivAt_sin u
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Real.continuous_cos.intervalIntegrable 0 s)
      simpa [Real.sin_zero] using this.symm
    rw [hftc]
    have hmono := intervalIntegral.integral_mono_on hs
      (Real.continuous_cos.intervalIntegrable 0 s)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 s)
      fun u _ => Real.cos_le_one u
    simpa [intervalIntegral.integral_const, sub_zero] using hmono
  have hcos_ftc : 1 - Real.cos x = ∫ s in (0 : ℝ)..x, Real.sin s := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun t => 1 - Real.cos t) (Real.sin s) s := by
      intro s _
      convert (hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s) using 1
      ring
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Real.continuous_sin.intervalIntegrable 0 x)
    simpa [Real.cos_zero] using this.symm
  have hlin_int : ∫ s in (0 : ℝ)..x, id s = x ^ 2 / 2 := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun t => t ^ 2 / 2) (id s) s := by
      intro s _; convert ((hasDerivAt_pow 2 s).div_const 2) using 1; dsimp; ring
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable 0 x)
    simpa using this
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx0
    (Real.continuous_sin.intervalIntegrable 0 x) (continuous_id.intervalIntegrable 0 x)
    fun s hs => hsin_ub s hs.1
  rw [hlin_int, ← hcos_ftc] at hmono
  simpa [x, Real.cos_abs, sq_abs] using hmono

/-- Covariance quadratic form `∑_{(v,w)} p(v) p(w) (t · (v - w))²`. -/
def covQuad {d : ℕ} (p : (Fin d → ℤ) → ℝ) (t : Fin d → ℝ) : ℝ :=
  ∑' x : (Fin d → ℤ) × (Fin d → ℤ),
    p x.1 * p x.2 * (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2

theorem covQuad_summable {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (t : Fin d → ℝ) :
    Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
      p x.1 * p x.2 * (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2 := by
  let g : (Fin d → ℤ) → ℝ := fun v => C₀ * (intVecL2Norm v ^ 2 + 1) * Real.exp (-c₀ * intVecL2Norm v)
  have hg_sum : Summable g := by
    have h0 := (latticeShell_summable (d := d) htail.1).mul_left C₀
    have h2 := (summable_pow_mul_exp_neg (d := d) htail.1 2).mul_left C₀
    convert h2.add h0 using 1
    ext v; dsimp [g]; ring
  have hg_nn : ∀ v, 0 ≤ g v := fun v => mul_nonneg (mul_nonneg htail.2.1.le (by positivity)) (Real.exp_pos _ |>.le)
  have hprod : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
      (2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2) * (g x.1 * g x.2) :=
    (summable_prod_mul_of_nonneg hg_nn hg_nn hg_sum hg_sum).mul_left _
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sq_nonneg _))
    (fun x => ?_) hprod
  have hdot : |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))| ≤
      (d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2) := by
    have hsub : vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) =
        vecDot t (fun i => (x.1 i : ℝ)) - vecDot t (fun i => (x.2 i : ℝ)) := by
      unfold vecDot; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    calc |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))|
        ≤ |vecDot t (fun i => (x.1 i : ℝ))| + |vecDot t (fun i => (x.2 i : ℝ))| := by
            rw [hsub]; exact abs_sub _ _
      _ ≤ (d : ℝ) * vecL2Norm t * intVecL2Norm x.1 + (d : ℝ) * vecL2Norm t * intVecL2Norm x.2 :=
            add_le_add (vecDot_abs_le _ _) (vecDot_abs_le _ _)
      _ = (d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2) := by ring
  have hsq : (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2 ≤
      2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hdot 2
    rw [sq_abs] at h1
    have h2 : (intVecL2Norm x.1 + intVecL2Norm x.2) ^ 2 ≤ 2 * (intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2) := by
      nlinarith [sq_nonneg (intVecL2Norm x.1 - intVecL2Norm x.2)]
    have h3 : intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2 ≤
        (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
      nlinarith [sq_nonneg (intVecL2Norm x.1), sq_nonneg (intVecL2Norm x.2)]
    calc (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2
        ≤ ((d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2)) ^ 2 := h1
      _ = (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 + intVecL2Norm x.2) ^ 2 := by ring
      _ ≤ (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (2 * (intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2)) := by gcongr
      _ ≤ (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (2 * ((intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1))) := by
          gcongr
      _ = 2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by ring
  have hp1 : p x.1 ≤ C₀ * Real.exp (-c₀ * intVecL2Norm x.1) := htail.2.2 x.1
  have hp2 : p x.2 ≤ C₀ * Real.exp (-c₀ * intVecL2Norm x.2) := htail.2.2 x.2
  calc p x.1 * p x.2 * (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2
      ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm x.1)) * (C₀ * Real.exp (-c₀ * intVecL2Norm x.2)) *
          (2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1)) :=
          mul_le_mul (mul_le_mul hp1 hp2 (hp.nonneg x.2) (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le)))
            hsq (sq_nonneg _) (mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
              (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le)))
    _ = 2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (g x.1 * g x.2) := by dsimp [g]; ring

theorem covQuad_continuous {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) :
    Continuous (covQuad p) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let R : ℝ := vecL2Norm t₀ + 1
  have hR_nn : 0 ≤ R := add_nonneg (vecL2Norm_nonneg t₀) zero_le_one
  have hR_open : {t : Fin d → ℝ | vecL2Norm t < R} ∈ nhds t₀ := by
    have hcont : Continuous (vecL2Norm : (Fin d → ℝ) → ℝ) := by
      unfold vecL2Norm
      exact Continuous.sqrt (continuous_finSum Finset.univ fun i _ => (continuous_apply i).pow 2)
    exact (isOpen_lt hcont continuous_const).mem_nhds (by dsimp [R]; linarith)
  have hcont_on : Continuous (fun t : {t : Fin d → ℝ // vecL2Norm t ≤ R} => covQuad p t.1) := by
    let g : (Fin d → ℤ) → ℝ := fun v => C₀ * (intVecL2Norm v ^ 2 + 1) * Real.exp (-c₀ * intVecL2Norm v)
    have hg_sum : Summable g := by
      have h0 := (latticeShell_summable (d := d) htail.1).mul_left C₀
      have h2 := (summable_pow_mul_exp_neg (d := d) htail.1 2).mul_left C₀
      convert h2.add h0 using 1; ext v; dsimp [g]; ring
    have hg_nn : ∀ v, 0 ≤ g v := fun v => mul_nonneg (mul_nonneg htail.2.1.le (by positivity)) (Real.exp_pos _ |>.le)
    have hbd_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
        (2 * (d : ℝ) ^ 2 * R ^ 2) * (g x.1 * g x.2) :=
      (summable_prod_mul_of_nonneg hg_nn hg_nn hg_sum hg_sum).mul_left _
    refine continuous_tsum (fun x => continuous_const.mul
      (((vecDot_continuous_left (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))).comp continuous_subtype_val).pow 2))
      hbd_sum fun x t => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sq_nonneg _))]
    have hdot : |vecDot t.1 (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))| ≤
        (d : ℝ) * R * (intVecL2Norm x.1 + intVecL2Norm x.2) := by
      have hsub : vecDot t.1 (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) =
          vecDot t.1 (fun i => (x.1 i : ℝ)) - vecDot t.1 (fun i => (x.2 i : ℝ)) := by
        unfold vecDot; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      calc |vecDot t.1 (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))|
          ≤ |vecDot t.1 (fun i => (x.1 i : ℝ))| + |vecDot t.1 (fun i => (x.2 i : ℝ))| := by
              rw [hsub]; exact abs_sub _ _
        _ ≤ (d : ℝ) * vecL2Norm t.1 * intVecL2Norm x.1 + (d : ℝ) * vecL2Norm t.1 * intVecL2Norm x.2 :=
              add_le_add (vecDot_abs_le _ _) (vecDot_abs_le _ _)
        _ ≤ (d : ℝ) * R * (intVecL2Norm x.1 + intVecL2Norm x.2) := by
              have := t.2
              have hnn : 0 ≤ (d : ℝ) * (intVecL2Norm x.1 + intVecL2Norm x.2) :=
                mul_nonneg (Nat.cast_nonneg _) (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _))
              nlinarith
    have hsq : (vecDot t.1 (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2 ≤
        2 * (d : ℝ) ^ 2 * R ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hdot 2
      rw [sq_abs] at h1
      have h2 : (intVecL2Norm x.1 + intVecL2Norm x.2) ^ 2 ≤ 2 * (intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2) := by
        nlinarith [sq_nonneg (intVecL2Norm x.1 - intVecL2Norm x.2)]
      have h3 : intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2 ≤
          (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
        nlinarith [sq_nonneg (intVecL2Norm x.1), sq_nonneg (intVecL2Norm x.2)]
      calc (vecDot t.1 (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2
          ≤ ((d : ℝ) * R * (intVecL2Norm x.1 + intVecL2Norm x.2)) ^ 2 := h1
        _ = (d : ℝ) ^ 2 * R ^ 2 * (intVecL2Norm x.1 + intVecL2Norm x.2) ^ 2 := by ring
        _ ≤ (d : ℝ) ^ 2 * R ^ 2 * (2 * (intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2)) := by gcongr
        _ ≤ (d : ℝ) ^ 2 * R ^ 2 * (2 * ((intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1))) := by
            gcongr
        _ = 2 * (d : ℝ) ^ 2 * R ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by ring
    calc p x.1 * p x.2 * (vecDot t.1 (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2
        ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm x.1)) * (C₀ * Real.exp (-c₀ * intVecL2Norm x.2)) *
            (2 * (d : ℝ) ^ 2 * R ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1)) :=
            mul_le_mul (mul_le_mul (htail.2.2 x.1) (htail.2.2 x.2) (hp.nonneg x.2)
              (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le)))
              hsq (sq_nonneg _) (mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
                (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le)))
      _ = 2 * (d : ℝ) ^ 2 * R ^ 2 * (g x.1 * g x.2) := by dsimp [g]; ring
  exact (continuousOn_iff_continuous_domRestrict.mpr hcont_on).continuousAt
    (Filter.mem_of_superset hR_open fun t (ht : vecL2Norm t < R) => show t ∈ {t : Fin d → ℝ | vecL2Norm t ≤ R} from ht.le)

private theorem tsum_eq_zero_of_nonneg {ι : Type*} {f : ι → ℝ}
    (hnn : ∀ i, 0 ≤ f i) (hsum : Summable f) (h0 : ∑' i, f i = 0) (i : ι) : f i = 0 :=
  le_antisymm (h0 ▸ hsum.le_tsum i fun j _ => hnn j) (hnn i)

theorem covQuad_coercive {d : ℕ} (hd : 1 ≤ d) {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (hnd : IsNonDegenerate p) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : Fin d → ℝ, κ * vecL2Norm t ^ 2 ≤ covQuad p t := by
  -- Show `covQuad p t > 0` for `t ≠ 0` by `IsNonDegenerate p`, then minimize on unit sphere `vecL2Norm t = 1`.
  have hpos_ne : ∀ t : Fin d → ℝ, t ≠ 0 → 0 < covQuad p t := by
    intro t ht0
    have hnn : 0 ≤ covQuad p t :=
      tsum_nonneg fun x => mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sq_nonneg _)
    refine lt_of_le_of_ne hnn fun hzero => ?_
    have hsum := covQuad_summable hp htail t
    have hterm0 : ∀ x : (Fin d → ℤ) × (Fin d → ℤ),
        p x.1 * p x.2 * (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2 = 0 :=
      tsum_eq_zero_of_nonneg (fun x => mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sq_nonneg _))
        hsum hzero.symm
    have hex_a : ∃ a : Fin d → ℤ, p a ≠ 0 := by
      by_contra hno
      push Not at hno
      have := hp.tsum_eq_one
      simp [hno] at this
    obtain ⟨a, ha⟩ := hex_a
    let H : AddSubgroup (Fin d → ℤ) :=
      { carrier := {u | vecDot t (fun i => (u i : ℝ)) = 0}
        zero_mem' := by simp [vecDot]
        add_mem' := fun {u v} hu hv => by
          change vecDot t (fun i => ((u + v) i : ℝ)) = 0
          rw [Set.mem_setOf_eq] at hu hv
          unfold vecDot at hu hv ⊢
          simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
          linarith only [hu, hv]
        neg_mem' := fun {u} hu => by
          change vecDot t (fun i => ((-u) i : ℝ)) = 0
          rw [Set.mem_setOf_eq] at hu
          unfold vecDot at hu ⊢
          simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
          linarith only [hu] }
    have hne_top : H ≠ ⊤ := by
      have hex_i : ∃ i : Fin d, t i ≠ 0 := by
        by_contra h; apply ht0; ext i; exact not_not.mp fun hi => h ⟨i, hi⟩
      obtain ⟨i₀, hi₀⟩ := hex_i
      intro htop
      have hmem : Pi.single i₀ (1 : ℤ) ∈ H := htop ▸ AddSubgroup.mem_top _
      change vecDot t (fun i => ((Pi.single i₀ (1 : ℤ) : Fin d → ℤ) i : ℝ)) = 0 at hmem
      unfold vecDot at hmem
      rw [Finset.sum_eq_single i₀] at hmem
      · simp at hmem; exact hi₀ hmem
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    apply hnd
    refine ⟨H, a, hne_top, fun v hv => ?_⟩
    have h0 := hterm0 (v, a)
    rcases mul_eq_zero.mp h0 with hmul | hsq
    · exact absurd hmul (mul_ne_zero hv ha)
    · change vecDot t (fun i => ((v - a) i : ℝ)) = 0
      simpa [Pi.sub_apply, Int.cast_sub] using sq_eq_zero_iff.mp hsq
  -- Minimize `covQuad p` on the compact unit sphere `{t | vecL2Norm t = 1}`.
  let S : Set (Fin d → ℝ) := {t : Fin d → ℝ | vecL2Norm t = 1}
  have hbox_sub : S ⊆ Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
    intro t ht i _
    have h1 := abs_coord_le_vecL2Norm t i
    rw [ht] at h1
    exact abs_le.mp h1
  have hnorm_cont : Continuous (vecL2Norm : (Fin d → ℝ) → ℝ) := by
    unfold vecL2Norm
    exact Continuous.sqrt (continuous_finSum Finset.univ fun i _ => (continuous_apply i).pow 2)
  have hS_closed : IsClosed S := isClosed_eq hnorm_cont continuous_const
  have hS_compact : IsCompact S :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) hS_closed hbox_sub
  have hS_ne : S.Nonempty := by
    let e0 : Fin d := ⟨0, hd⟩
    refine ⟨Pi.single e0 (1 : ℝ), ?_⟩
    change vecL2Norm (Pi.single e0 (1 : ℝ)) = 1
    unfold vecL2Norm
    have hsq : ∑ i : Fin d, ((Pi.single e0 (1 : ℝ)) i) ^ 2 = (1 : ℝ) := by
      rw [Finset.sum_eq_single e0]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ e0) h
    rw [hsq, Real.sqrt_one]
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hS_compact.exists_isMinOn hS_ne (covQuad_continuous hp htail).continuousOn
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0; have : vecL2Norm t₀ = 0 := by simp [h0, vecL2Norm]
    have ht₀_one : vecL2Norm t₀ = 1 := ht₀_mem
    linarith
  refine ⟨covQuad p t₀, hpos_ne t₀ ht₀_ne, fun t => ?_⟩
  rcases eq_or_ne t 0 with rfl | ht_ne
  · simp [vecL2Norm, covQuad, vecDot]
  · have hnt_pos : 0 < vecL2Norm t := by
      by_contra hle
      have h0 : vecL2Norm t = 0 := le_antisymm (le_of_not_gt hle) (vecL2Norm_nonneg t)
      apply ht_ne; ext i
      have := abs_coord_le_vecL2Norm t i
      rw [h0] at this
      exact abs_nonpos_iff.mp this
    let u : Fin d → ℝ := fun i => (vecL2Norm t)⁻¹ * t i
    have hu_mem : u ∈ S := by
      change vecL2Norm u = 1
      rw [vecL2Norm_smul, abs_of_pos (inv_pos.mpr hnt_pos), inv_mul_cancel₀ hnt_pos.ne']
    have hmin_u : covQuad p t₀ ≤ covQuad p u := ht₀_min hu_mem
    have hhom : covQuad p t = vecL2Norm t ^ 2 * covQuad p u := by
      unfold covQuad
      rw [← (covQuad_summable hp htail u).tsum_mul_left]
      refine tsum_congr fun x => ?_
      have hdot_u : vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) =
          vecL2Norm t * vecDot u (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) := by
        unfold vecDot u
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by field_simp [hnt_pos.ne']
      rw [hdot_u, mul_pow]; ring
    rw [hhom, mul_comm (covQuad p t₀)]
    exact mul_le_mul_of_nonneg_left hmin_u (sq_nonneg _)

/-- Near `t = 0`, `diffD p t ≥ c_quad * ‖t‖²` (`1 - ‖φ(t)‖² ≥ c_quad * ‖t‖²`). -/
theorem diffD_quad_lower_near {d : ℕ} (hd : 1 ≤ d) {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (hnd : IsNonDegenerate p) :
    ∃ δ₁ c_quad : ℝ, 0 < δ₁ ∧ 0 < c_quad ∧
      ∀ t : Fin d → ℝ, vecL2Norm t ≤ δ₁ → c_quad * vecL2Norm t ^ 2 ≤ diffD p t := by
  obtain ⟨κ, hκ, hcov⟩ := covQuad_coercive hd hp htail hnd
  let g : (Fin d → ℤ) → ℝ := fun v => C₀ * (intVecL2Norm v ^ 2 + 1) * Real.exp (-c₀ * intVecL2Norm v)
  have hg_sum : Summable g := by
    have h0 := (latticeShell_summable (d := d) htail.1).mul_left C₀
    have h2 := (summable_pow_mul_exp_neg (d := d) htail.1 2).mul_left C₀
    convert h2.add h0 using 1; ext v; dsimp [g]; ring
  have hg_nn : ∀ v, 0 ≤ g v := fun v => mul_nonneg (mul_nonneg htail.2.1.le (by positivity)) (Real.exp_pos _ |>.le)
  let tailCoef : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun x => 2 * (d : ℝ) ^ 2 * (g x.1 * g x.2)
  have htail_sum : Summable tailCoef :=
    (summable_prod_mul_of_nonneg hg_nn hg_nn hg_sum hg_sum).mul_left _
  have htail_nn : ∀ x, 0 ≤ tailCoef x := fun x => mul_nonneg (by positivity) (mul_nonneg (hg_nn x.1) (hg_nn x.2))
  -- Pick finite box `S` capturing all but `< κ / 2` of the weighted quadratic tail.
  have hhas := htail_sum.hasSum
  rw [HasSum, Metric.tendsto_nhds] at hhas
  obtain ⟨S, hS⟩ := (hhas (κ / 2) (half_pos hκ)).exists_forall_of_atTop
  have hS_bd : ∑' x : (Fin d → ℤ) × (Fin d → ℤ), tailCoef x - ∑ x ∈ S, tailCoef x ≤ κ / 2 := by
    have hsub := hS S le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (htail_sum.sum_le_tsum S fun _ _ => htail_nn _))] at hsub
    exact hsub.le
  let M : ℕ := 1 + S.sup fun x => Finset.univ.sup fun i => (x.1 i - x.2 i).natAbs
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let δ₁ : ℝ := min 1 (1 / ((max d 1 : ℝ) ^ 2 * (M : ℝ)))
  have hm_pos : (0 : ℝ) < (max d 1 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
  have hδ₁ : 0 < δ₁ := lt_min zero_lt_one (div_pos zero_lt_one (mul_pos (sq_pos_of_pos hm_pos) hM_pos))
  refine ⟨δ₁, κ / 8, hδ₁, div_pos hκ (by norm_num), fun t ht => ?_⟩
  have ht_le : vecL2Norm t ≤ 1 / ((max d 1 : ℝ) ^ 2 * (M : ℝ)) := le_trans ht (min_le_right _ _)
  -- Step 1: On `x ∈ S`, `|t · (x.1 - x.2)| ≤ 1`.
  have hS_small : ∀ x ∈ S, |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))| ≤ 1 := by
    intro x hx
    have hnorm_diff : intVecL2Norm (x.1 - x.2) ≤ (max d 1 : ℝ) * (M : ℝ) := by
      calc intVecL2Norm (x.1 - x.2)
          ≤ ∑ i : Fin d, |((x.1 - x.2) i : ℝ)| := vecL2Norm_le_sum_abs _
        _ ≤ ∑ _i : Fin d, (M : ℝ) := Finset.sum_le_sum fun i _ => by
              have h1 : (x.1 i - x.2 i).natAbs ≤ Finset.univ.sup fun j => (x.1 j - x.2 j).natAbs :=
                Finset.le_sup (f := fun j => (x.1 j - x.2 j).natAbs) (Finset.mem_univ i)
              have h2 : (x.1 i - x.2 i).natAbs ≤ M :=
                le_trans h1 (le_trans (Finset.le_sup (f := fun y : (Fin d → ℤ) × (Fin d → ℤ) =>
                  Finset.univ.sup fun j => (y.1 j - y.2 j).natAbs) hx) (Nat.le_add_left _ 1))
              rw [← Int.cast_abs, Int.abs_eq_natAbs]
              exact_mod_cast h2
        _ = (d : ℝ) * (M : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (max d 1 : ℝ) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_left d 1 : d ≤ max d 1)) hM_pos.le
    have hd_le : (d : ℝ) ≤ (max d 1 : ℝ) := by exact_mod_cast (le_max_left d 1 : d ≤ max d 1)
    have hdot_cast : vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) =
        vecDot t (fun i => ((x.1 - x.2) i : ℝ)) := by
      unfold vecDot
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub]
    calc |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))|
        = |vecDot t (fun i => ((x.1 - x.2) i : ℝ))| := by rw [hdot_cast]
      _ ≤ (d : ℝ) * vecL2Norm t * intVecL2Norm (x.1 - x.2) := vecDot_abs_le _ _
      _ ≤ (max d 1 : ℝ) * (1 / ((max d 1 : ℝ) ^ 2 * (M : ℝ))) * ((max d 1 : ℝ) * (M : ℝ)) :=
            mul_le_mul (mul_le_mul hd_le ht_le (vecL2Norm_nonneg _) hm_pos.le) hnorm_diff
              (vecL2Norm_nonneg _) (mul_nonneg hm_pos.le (by positivity))
      _ = 1 := by field_simp [hm_pos.ne', hM_pos.ne']
  -- Step 2: Finite sum on `S` captures ≥ `(κ / 2) * ‖t‖²` of `covQuad p t`.
  let covTerm : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun x =>
    p x.1 * p x.2 * (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2
  have hcov_sum := covQuad_summable hp htail t
  have htail_compl_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) => if x ∈ S then 0 else tailCoef x :=
    Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact le_rfl; exact htail_nn x])
      (fun x => by split_ifs <;> [exact htail_nn x; exact le_rfl]) htail_sum
  have hcov_compl_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) => if x ∈ S then 0 else covTerm x :=
    Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact le_rfl; exact mul_nonneg (mul_nonneg (hp.nonneg _) (hp.nonneg _)) (sq_nonneg _)])
      (fun x => by split_ifs <;> [exact mul_nonneg (mul_nonneg (hp.nonneg _) (hp.nonneg _)) (sq_nonneg _); exact le_rfl]) hcov_sum
  have htail_split : ∑' x, tailCoef x = ∑ x ∈ S, tailCoef x + ∑' x, (if x ∈ S then 0 else tailCoef x) := by
    have hsplit : tailCoef = fun x => (if x ∈ S then tailCoef x else 0) + (if x ∈ S then 0 else tailCoef x) := by
      ext x; split_ifs <;> ring
    have hs1 : Summable fun x => if x ∈ S then tailCoef x else 0 :=
      summable_of_ne_finset_zero (s := S) fun x hx => if_neg hx
    calc ∑' x, tailCoef x
        = ∑' x, ((if x ∈ S then tailCoef x else 0) + (if x ∈ S then 0 else tailCoef x)) := by
            conv_lhs => rw [hsplit]
      _ = (∑' x, if x ∈ S then tailCoef x else 0) + ∑' x, (if x ∈ S then 0 else tailCoef x) :=
            hs1.tsum_add htail_compl_sum
      _ = ∑ x ∈ S, tailCoef x + ∑' x, (if x ∈ S then 0 else tailCoef x) := by
            rw [tsum_eq_sum (s := S) (fun x hx => if_neg hx),
              Finset.sum_congr rfl fun x hx => if_pos hx]
  have hcov_split : covQuad p t = ∑ x ∈ S, covTerm x + ∑' x, (if x ∈ S then 0 else covTerm x) := by
    have hsplit : covTerm = fun x => (if x ∈ S then covTerm x else 0) + (if x ∈ S then 0 else covTerm x) := by
      ext x; split_ifs <;> ring
    have hs1 : Summable fun x => if x ∈ S then covTerm x else 0 :=
      summable_of_ne_finset_zero (s := S) fun x hx => if_neg hx
    calc covQuad p t
        = ∑' x, covTerm x := rfl
      _ = ∑' x, ((if x ∈ S then covTerm x else 0) + (if x ∈ S then 0 else covTerm x)) := by
            conv_lhs => rw [hsplit]
      _ = (∑' x, if x ∈ S then covTerm x else 0) + ∑' x, (if x ∈ S then 0 else covTerm x) :=
            hs1.tsum_add hcov_compl_sum
      _ = ∑ x ∈ S, covTerm x + ∑' x, (if x ∈ S then 0 else covTerm x) := by
            rw [tsum_eq_sum (s := S) (fun x hx => if_neg hx),
              Finset.sum_congr rfl fun x hx => if_pos hx]
  have hcov_compl_bd : ∑' x, (if x ∈ S then 0 else covTerm x) ≤ (κ / 2) * vecL2Norm t ^ 2 := by
    have hpt : ∀ x : (Fin d → ℤ) × (Fin d → ℤ),
        (if x ∈ S then 0 else covTerm x) ≤ vecL2Norm t ^ 2 * (if x ∈ S then 0 else tailCoef x) := by
      intro x
      split_ifs with hx
      · simp
      · dsimp [covTerm, tailCoef, g]
        have hdot : |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))| ≤
            (d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2) := by
          have hsub : vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) =
              vecDot t (fun i => (x.1 i : ℝ)) - vecDot t (fun i => (x.2 i : ℝ)) := by
            unfold vecDot; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
          calc |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))|
              ≤ |vecDot t (fun i => (x.1 i : ℝ))| + |vecDot t (fun i => (x.2 i : ℝ))| := by
                  rw [hsub]; exact abs_sub _ _
            _ ≤ (d : ℝ) * vecL2Norm t * intVecL2Norm x.1 + (d : ℝ) * vecL2Norm t * intVecL2Norm x.2 :=
                  add_le_add (vecDot_abs_le _ _) (vecDot_abs_le _ _)
            _ = (d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2) := by ring
        have hsq : (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2 ≤
            2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hdot 2; rw [sq_abs] at h1
          have h2 : (intVecL2Norm x.1 + intVecL2Norm x.2) ^ 2 ≤ 2 * (intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2) := by
            nlinarith [sq_nonneg (intVecL2Norm x.1 - intVecL2Norm x.2)]
          have h3 : intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2 ≤
              (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
            nlinarith [sq_nonneg (intVecL2Norm x.1), sq_nonneg (intVecL2Norm x.2)]
          calc (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2
              ≤ ((d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2)) ^ 2 := h1
            _ = (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 + intVecL2Norm x.2) ^ 2 := by ring
            _ ≤ (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (2 * (intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2)) := by gcongr
            _ ≤ (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (2 * ((intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1))) := by
                gcongr
            _ = 2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by ring
        calc p x.1 * p x.2 * (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2
            ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm x.1)) * (C₀ * Real.exp (-c₀ * intVecL2Norm x.2)) *
                (2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1)) :=
                mul_le_mul (mul_le_mul (htail.2.2 x.1) (htail.2.2 x.2) (hp.nonneg x.2)
                  (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le)))
                  hsq (sq_nonneg _) (mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
                    (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le)))
          _ = vecL2Norm t ^ 2 * (2 * (d : ℝ) ^ 2 *
                ((C₀ * (intVecL2Norm x.1 ^ 2 + 1) * Real.exp (-c₀ * intVecL2Norm x.1)) *
                 (C₀ * (intVecL2Norm x.2 ^ 2 + 1) * Real.exp (-c₀ * intVecL2Norm x.2)))) := by ring
    calc ∑' x, (if x ∈ S then 0 else covTerm x)
        ≤ ∑' x, vecL2Norm t ^ 2 * (if x ∈ S then 0 else tailCoef x) :=
            hcov_compl_sum.tsum_le_tsum hpt (htail_compl_sum.mul_left _)
      _ = vecL2Norm t ^ 2 * ∑' x, (if x ∈ S then 0 else tailCoef x) := htail_compl_sum.tsum_mul_left _
      _ ≤ vecL2Norm t ^ 2 * (κ / 2) := by gcongr; linarith
      _ = (κ / 2) * vecL2Norm t ^ 2 := by ring
  have hS_ge : (κ / 2) * vecL2Norm t ^ 2 ≤ ∑ x ∈ S, covTerm x := by linarith [hcov t]
  -- Step 3: Lower bound `diffD p t` by the finite sum on `S`.
  have hdiff_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
      p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) := by
    have hp_sum : Summable p := hp.summable
    have hprod_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) => 2 * (p x.1 * p x.2) :=
      (summable_prod_mul_of_nonneg hp.nonneg hp.nonneg hp_sum hp_sum).mul_left 2
    refine Summable.of_nonneg_of_le
      (fun x => mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sub_nonneg.mpr (Real.cos_le_one _)))
      (fun x => by
        have hbd : 1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ≤ 2 := by
          linarith [Real.neg_one_le_cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))]
        have := mul_le_mul_of_nonneg_left hbd (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2))
        linarith)
      hprod_sum
  have hS_le_diff : ∑ x ∈ S, (p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))))) ≤
      diffD p t :=
    hdiff_sum.sum_le_tsum S fun x _ =>
      mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sub_nonneg.mpr (Real.cos_le_one _))
  have hS_cos_lb : (1 / 4 : ℝ) * ∑ x ∈ S, covTerm x ≤
      ∑ x ∈ S, (p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hcos := one_sub_cos_ge_sq_div_four (hS_small x hx)
    have hmul := mul_le_mul_of_nonneg_left hcos (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2))
    dsimp [covTerm]; linarith
  linarith

/-- Strict `< 1` characteristic bound away from `0` on `[-π, π]^d \ B(0, δ₁)`. -/
theorem char_strict_lt_one_away {d : ℕ} (hd : 1 ≤ d) {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (hnd : IsNonDegenerate p)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ t : Fin d → ℝ, t ∈ boxSet d → δ₁ ≤ vecL2Norm t → ‖tiltedChar p 0 t‖ ≤ 1 - ε₀ := by
  let K : Set (Fin d → ℝ) := {t ∈ boxSet d | δ₁ ≤ vecL2Norm t}
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨1 / 2, by norm_num, by norm_num, fun t ht hδ => ?_⟩
    have hmem : t ∈ K := ⟨ht, hδ⟩
    rw [hK_empty] at hmem
    exact False.elim hmem
  · have hnorm_cont : Continuous (vecL2Norm : (Fin d → ℝ) → ℝ) := by
      unfold vecL2Norm
      exact Continuous.sqrt (continuous_finSum Finset.univ fun i _ => (continuous_apply i).pow 2)
    have hK_closed : IsClosed K :=
      (isCompact_boxSet d).isClosed.inter (isClosed_le continuous_const hnorm_cont)
    have hK_compact : IsCompact K :=
      IsCompact.of_isClosed_subset (isCompact_boxSet d) hK_closed fun t ht => ht.1
    have hlam0 : vecL2Norm (0 : Fin d → ℝ) ≤ c₀ / (4 * (max d 1 : ℝ)) := by
      simp [vecL2Norm]
      exact div_nonneg htail.1.le (by positivity)
    have hchar_cont : Continuous fun t : Fin d → ℝ => ‖tiltedChar p 0 t‖ :=
      (tiltedChar_continuous_t hp htail hlam0).norm
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hchar_cont.continuousOn
    have hp_sum : Summable p := hp.summable
    have htilted0_eq : ∀ t : Fin d → ℝ, tiltedChar p 0 t =
        ∑' v : Fin d → ℤ, (p v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) := by
      intro t; unfold tiltedChar; simp [vecDot]
    have hnorm_le_one : ‖tiltedChar p 0 t₀‖ ≤ 1 := by
      have hsq := char_norm_sq_eq hp.nonneg hp_sum t₀
      rw [← htilted0_eq t₀, hp.tsum_eq_one, one_pow] at hsq
      have hdiff_nn : 0 ≤ diffD p t₀ :=
        tsum_nonneg fun x => mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sub_nonneg.mpr (Real.cos_le_one _))
      have hsq_le : ‖tiltedChar p 0 t₀‖ ^ 2 ≤ 1 ^ 2 := by linarith
      nlinarith [norm_nonneg (tiltedChar p 0 t₀)]
    have hlt_one : ‖tiltedChar p 0 t₀‖ < 1 := by
      refine lt_of_le_of_ne hnorm_le_one fun heq1 => ?_
      have hsq := char_norm_sq_eq hp.nonneg hp_sum t₀
      rw [← htilted0_eq t₀, hp.tsum_eq_one, heq1, one_pow] at hsq
      have hdiff0 : diffD p t₀ = 0 := by linarith
      have hdiff_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
          p x.1 * p x.2 * (1 - Real.cos (vecDot t₀ (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) := by
        have hprod := (summable_prod_mul_of_nonneg hp.nonneg hp.nonneg hp_sum hp_sum).mul_left 2
        refine Summable.of_nonneg_of_le
          (fun x => mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sub_nonneg.mpr (Real.cos_le_one _)))
          (fun x => by
            have := mul_le_mul_of_nonneg_left
              (by linarith [Real.neg_one_le_cos (vecDot t₀ (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))] :
                1 - Real.cos (vecDot t₀ (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ≤ 2)
              (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2))
            linarith) hprod
      have hterm0 : ∀ x : (Fin d → ℤ) × (Fin d → ℤ),
          p x.1 * p x.2 * (1 - Real.cos (vecDot t₀ (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) = 0 :=
        tsum_eq_zero_of_nonneg
          (fun x => mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sub_nonneg.mpr (Real.cos_le_one _)))
          hdiff_sum hdiff0
      have hex_a : ∃ a : Fin d → ℤ, p a ≠ 0 := by
        by_contra hno; push_neg at hno
        have := hp.tsum_eq_one; simp [hno] at this
      obtain ⟨a, ha⟩ := hex_a
      let H : AddSubgroup (Fin d → ℤ) :=
        { carrier := {u | ∃ k : ℤ, vecDot t₀ (fun i => (u i : ℝ)) = (k : ℝ) * (2 * Real.pi)}
          zero_mem' := ⟨0, by simp [vecDot]⟩
          add_mem' := fun {u v} ⟨ku, hku⟩ ⟨kv, hkv⟩ => ⟨ku + kv, by
            unfold vecDot at hku hkv ⊢
            simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
            push_cast; linarith⟩
          neg_mem' := fun {u} ⟨ku, hku⟩ => ⟨-ku, by
            unfold vecDot at hku ⊢
            simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
            push_cast; linarith⟩ }
      have hnot_top : H ≠ ⊤ := by
        intro htop
        have ht0_zero : t₀ = 0 := by
          ext i
          have hmem : Pi.single i (1 : ℤ) ∈ H := htop ▸ AddSubgroup.mem_top _
          obtain ⟨k, hk⟩ := hmem
          have hdot_single : vecDot t₀ (fun j => ((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℝ)) = t₀ i := by
            unfold vecDot
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hdot_single] at hk
          have hbox : |t₀ i| ≤ Real.pi := abs_le.mpr (ht₀_mem.1 i (Set.mem_univ i))
          have hk_abs : |(k : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
            rw [← abs_of_pos (mul_pos two_pos Real.pi_pos), ← abs_mul, ← hk]; exact hbox
          have hk_le : |(k : ℝ)| ≤ 1 / 2 := by nlinarith [Real.pi_pos]
          have hk0 : k = 0 := by
            by_contra hk_ne
            have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
            linarith
          simp [hk0] at hk; exact hk
        have hnorm0 : vecL2Norm t₀ = 0 := by simp [ht0_zero, vecL2Norm]
        linarith [ht₀_mem.2]
      apply hnd
      refine ⟨H, a, hnot_top, fun v hv => ?_⟩
      have h0 := hterm0 (v, a)
      rcases mul_eq_zero.mp h0 with hmul | hcos
      · exact absurd hmul (mul_ne_zero hv ha)
      · have hcos1 : Real.cos (vecDot t₀ (fun i => ((v - a) i : ℝ))) = 1 := by
          simpa [Pi.sub_apply, Int.cast_sub] using (sub_eq_zero.mp hcos).symm
        rw [Real.cos_eq_one_iff] at hcos1
        obtain ⟨k, hk⟩ := hcos1
        exact ⟨k, hk.symm⟩
    refine ⟨min (1 / 2) (1 - ‖tiltedChar p 0 t₀‖), lt_min (by norm_num) (sub_pos.mpr hlt_one),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun t ht hδ => ?_⟩
    have hmax : ‖tiltedChar p 0 t‖ ≤ ‖tiltedChar p 0 t₀‖ := ht₀_max ⟨ht, hδ⟩
    linarith [min_le_right (1 / 2 : ℝ) (1 - ‖tiltedChar p 0 t₀‖)]

/-! ## 6. Uniform Tilted Decay, 1D Gaussian Integral & Lemma 2.2 (i) -/

private theorem diffD_sub_tsum_le {d : ℕ} (p q : (Fin d → ℤ) → ℝ) (t : Fin d → ℝ) (B : ℝ)
    (hdiff_p_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
      p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))))
    (hdiff_q_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
      q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))))
    (hle : ∑' x : (Fin d → ℤ) × (Fin d → ℤ),
        (p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) -
         q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))))) ≤ B) :
    diffD p t - diffD q t ≤ B := by
  unfold diffD
  rwa [← hdiff_p_sum.tsum_sub hdiff_q_sum]

/-- Uniform normalized tilted characteristic bound across `‖λ‖ ≤ lam1` and `t ∈ [-π, π]^d`. -/
theorem tilted_uniform_bound {d : ℕ} (hd : 1 ≤ d) {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (hnd : IsNonDegenerate p) :
    ∃ lam1 C_mgf c_quad ε₀ δ₁ : ℝ,
      0 < lam1 ∧ lam1 ≤ c₀ / (4 * (max d 1 : ℝ)) ∧ 0 < C_mgf ∧ 0 < c_quad ∧ 0 < ε₀ ∧ 0 < δ₁ ∧
      ∀ lam : Fin d → ℝ, vecL2Norm lam ≤ lam1 → ∀ t : Fin d → ℝ, t ∈ boxSet d →
        Real.exp (-vecDot lam (pmfMean p)) * ‖tiltedChar p lam t‖ ≤
          Real.exp (C_mgf * vecL2Norm lam ^ 2) *
            (if vecL2Norm t ≤ δ₁ then Real.exp (-c_quad * vecL2Norm t ^ 2) else Real.exp (-ε₀)) := by
  obtain ⟨C_mgf, hC_mgf, hmgf⟩ := centered_mgf_quad_bound hp htail
  obtain ⟨δ₁, c_quad0, hδ₁, hc_quad0, hnear⟩ := diffD_quad_lower_near hd hp htail hnd
  obtain ⟨ε₀, hε₀_pos, _, haway⟩ := char_strict_lt_one_away hd hp htail hnd hδ₁
  let lam0 : ℝ := c₀ / (4 * (max d 1 : ℝ))
  have hm_pos : (0 : ℝ) < (max d 1 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
  have hlam0 : 0 < lam0 := div_pos htail.1 (by positivity)
  let Mμ : ℝ := vecL2Norm (pmfMean p)
  -- Linear perturbation bound `|q(λ,v) - p(v)| ≤ ‖λ‖ * K_lin(v)` and `|q(λ,v) q(λ,w) - p(v) p(w)|`.
  let K₁ : (Fin d → ℤ) → ℝ := fun v =>
    C₀ * Real.exp (-(c₀ / 2) * intVecL2Norm v) * ((d : ℝ) * (intVecL2Norm v + Mμ) * Real.exp ((d : ℝ) * lam0 * Mμ))
  let h34 : ℝ := 3 * c₀ / 4
  have hK₁_sum : Summable K₁ := by
    have hs0 := (latticeShell_summable (d := d) (half_pos htail.1)).mul_left (C₀ * (d : ℝ) * Mμ * Real.exp ((d : ℝ) * lam0 * Mμ))
    have hs1 := (summable_pow_mul_exp_neg (d := d) (half_pos htail.1) 1).mul_left (C₀ * (d : ℝ) * Real.exp ((d : ℝ) * lam0 * Mμ))
    convert hs1.add hs0 using 1
    ext v; dsimp [K₁]; ring
  let C_Z : ℝ := ∑' v : Fin d → ℤ, K₁ v
  have hC_Z_nn : 0 ≤ C_Z := tsum_nonneg fun v =>
    mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)))
        (Real.exp_pos _ |>.le))
  -- For `|D(λ,t) - D(0,t)| ≤ C_D * ‖λ‖ * ‖t‖²`:
  let g₂ : (Fin d → ℤ) → ℝ := fun v =>
    C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm v) * (intVecL2Norm v ^ 2 + 1) * (intVecL2Norm v + Mμ + 1) *
      Real.exp ((d : ℝ) * lam0 * Mμ)
  have hg₂_sum : Summable g₂ := by
    have hc4 : (0 : ℝ) < c₀ / 4 := by linarith [htail.1]
    have s0 := (latticeShell_summable (d := d) hc4).mul_left (C₀ * Real.exp ((d : ℝ) * lam0 * Mμ) * (Mμ + 1))
    have s1 := (summable_pow_mul_exp_neg (d := d) hc4 1).mul_left (C₀ * Real.exp ((d : ℝ) * lam0 * Mμ))
    have s2 := (summable_pow_mul_exp_neg (d := d) hc4 2).mul_left (C₀ * Real.exp ((d : ℝ) * lam0 * Mμ) * (Mμ + 1))
    have s3 := (summable_pow_mul_exp_neg (d := d) hc4 3).mul_left (C₀ * Real.exp ((d : ℝ) * lam0 * Mμ))
    convert ((s3.add s2).add (s1.add s0)) using 1
    ext v; dsimp [g₂]; ring
  have hg₂_nn : ∀ v, 0 ≤ g₂ v := fun v => by
    dsimp [g₂]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
      (add_nonneg (sq_nonneg _) zero_le_one)) (add_nonneg (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)) zero_le_one))
      (Real.exp_pos _ |>.le)
  let C_D : ℝ := (2 * (d : ℝ) ^ 3) * ∑' x : (Fin d → ℤ) × (Fin d → ℤ), g₂ x.1 * g₂ x.2
  have hC_D_nn : 0 ≤ C_D := mul_nonneg (by positivity) (tsum_nonneg fun x => mul_nonneg (hg₂_nn x.1) (hg₂_nn x.2))
  let lam1 : ℝ := min lam0 (min (1 / Real.sqrt (4 * C_mgf)) (min (c_quad0 / (2 * max C_D 1)) (ε₀ / (2 * max C_Z 1))))
  have hlam1_pos : 0 < lam1 := lt_min hlam0 (lt_min (div_pos zero_lt_one (Real.sqrt_pos.mpr (mul_pos (by norm_num) hC_mgf)))
    (lt_min (div_pos hc_quad0 (mul_pos two_pos (lt_max_of_lt_right zero_lt_one)))
      (div_pos hε₀_pos (mul_pos two_pos (lt_max_of_lt_right zero_lt_one)))))
  have hlam1_le₀ : lam1 ≤ lam0 := min_le_left _ _
  refine ⟨lam1, C_mgf, c_quad0 / 8, ε₀ / 2, δ₁, hlam1_pos, hlam1_le₀, hC_mgf, div_pos hc_quad0 (by norm_num),
    half_pos hε₀_pos, hδ₁, fun lam hlam t ht => ?_⟩
  have hlam₀ : vecL2Norm lam ≤ lam0 := le_trans hlam hlam1_le₀
  let q : (Fin d → ℤ) → ℝ := fun v => p v * Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i))
  have hq_nn : ∀ v, 0 ≤ q v := fun v => mul_nonneg (hp.nonneg v) (Real.exp_pos _ |>.le)
  have hq_sum : Summable q := ((tilted_term_summable hp htail hlam₀).mul_left (Real.exp (-vecDot lam (pmfMean p)))).congr fun v => by
    dsimp [q]
    rw [vecDot_sub, sub_eq_neg_add, Real.exp_add]; ring
  have hQ_eq : ∑' v, q v = Real.exp (-vecDot lam (pmfMean p)) * realMGF p lam := by
    unfold realMGF
    rw [← (tilted_term_summable hp htail hlam₀).tsum_mul_left]
    refine tsum_congr fun v => ?_
    dsimp [q]
    rw [vecDot_sub, sub_eq_neg_add, Real.exp_add]; ring
  have hz_eq : Real.exp (-vecDot lam (pmfMean p)) * ‖tiltedChar p lam t‖ =
      ‖∑' v : Fin d → ℤ, (q v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))‖ := by
    have hpull : tiltedChar p lam t =
        (Real.exp (vecDot lam (pmfMean p)) : ℂ) *
          ∑' v : Fin d → ℤ, (q v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) := by
      have hsum_c : Summable fun v : Fin d → ℤ =>
          (q v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) :=
        Summable.of_norm_bounded hq_sum fun v => by
          rw [norm_mul, Complex.norm_real, norm_exp_I_mul_real, mul_one, Real.norm_of_nonneg (hq_nn v)]
      rw [← hsum_c.tsum_mul_left]
      unfold tiltedChar
      refine tsum_congr fun v => ?_
      dsimp [q]
      have hadd : vecDot lam (pmfMean p) + vecDot lam (fun i => (v i : ℝ) - pmfMean p i) =
          vecDot lam (fun i => (v i : ℝ)) := by
        rw [vecDot_sub]; ring
      have h1 : (Real.exp (vecDot lam (pmfMean p)) : ℂ) *
          ((p v * Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) : ℝ) : ℂ) =
          ((p v * Real.exp (vecDot lam (fun i => (v i : ℝ))) : ℝ) : ℂ) := by
        norm_cast
        rw [mul_left_comm, ← Real.exp_add, hadd]
      rw [← mul_assoc, h1, ← Complex.ofReal_mul]
    rw [hpull, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hQ_le : ∑' v, q v ≤ 1 + C_mgf * vecL2Norm lam ^ 2 := by
    rw [hQ_eq]; exact hmgf lam hlam₀
  have hQ_exp : ∑' v, q v ≤ Real.exp (C_mgf * vecL2Norm lam ^ 2) :=
    le_trans hQ_le (by linarith [Real.add_one_le_exp (C_mgf * vecL2Norm lam ^ 2)])
  have hq_diff_pt : ∀ v : Fin d → ℤ, |q v - p v| ≤ vecL2Norm lam * K₁ v := by
    intro v
    dsimp [q, K₁]
    have hfactor : p v * Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) - p v =
        p v * (Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) - 1) := by ring
    rw [hfactor, abs_mul, abs_of_nonneg (hp.nonneg v)]
    have hy := abs_exp_sub_one_le (vecDot lam (fun i => (v i : ℝ) - pmfMean p i))
    have hdot : |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)| ≤
        (d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ) := by
      have hsub : vecDot lam (fun i => (v i : ℝ) - pmfMean p i) =
          vecDot lam (fun i => (v i : ℝ)) - vecDot lam (pmfMean p) := vecDot_sub _ _ _
      calc |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)|
          ≤ |vecDot lam (fun i => (v i : ℝ))| + |vecDot lam (pmfMean p)| := by rw [hsub]; exact abs_sub _ _
        _ ≤ (d : ℝ) * vecL2Norm lam * intVecL2Norm v + (d : ℝ) * vecL2Norm lam * Mμ :=
              add_le_add (vecDot_abs_le _ _) (vecDot_abs_le _ _)
        _ = (d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ) := by ring
    have hexp_abs : Real.exp |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)| ≤
        Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v) := by
      refine Real.exp_le_exp.mpr ?_
      have hsub : vecDot lam (fun i => (v i : ℝ) - pmfMean p i) =
          vecDot lam (fun i => (v i : ℝ)) - vecDot lam (pmfMean p) := vecDot_sub _ _ _
      have hd_le_m : (d : ℝ) ≤ (max d 1 : ℝ) := by exact_mod_cast le_max_left d 1
      have h1 : (d : ℝ) * vecL2Norm lam * intVecL2Norm v ≤ (c₀ / 4) * intVecL2Norm v := by
        calc (d : ℝ) * vecL2Norm lam * intVecL2Norm v
            ≤ (max d 1 : ℝ) * lam0 * intVecL2Norm v :=
              mul_le_mul_of_nonneg_right (mul_le_mul hd_le_m hlam₀ (vecL2Norm_nonneg _) hm_pos.le) (vecL2Norm_nonneg _)
          _ = (c₀ / 4) * intVecL2Norm v := by dsimp [lam0]; field_simp [hm_pos.ne']
      have h2 : (d : ℝ) * vecL2Norm lam * Mμ ≤ (d : ℝ) * lam0 * Mμ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam₀ (Nat.cast_nonneg _)) (vecL2Norm_nonneg _)
      calc |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)|
          ≤ |vecDot lam (fun i => (v i : ℝ))| + |vecDot lam (pmfMean p)| := by rw [hsub]; exact abs_sub _ _
        _ ≤ (c₀ / 4) * intVecL2Norm v + (d : ℝ) * lam0 * Mμ := add_le_add (le_trans (vecDot_abs_le _ _) h1)
              (le_trans (vecDot_abs_le _ _) h2)
        _ = (d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v := by ring
    have hdm_nn : 0 ≤ (d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (vecL2Norm_nonneg _)) (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _))
    calc p v * |Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) - 1|
        ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm v)) *
            (((d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ)) *
              Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v)) := by
            refine mul_le_mul (htail.2.2 v) (le_trans hy (mul_le_mul hdot hexp_abs (Real.exp_pos _ |>.le) hdm_nn))
              (abs_nonneg _) (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
      _ = vecL2Norm lam * (C₀ * (Real.exp (-c₀ * intVecL2Norm v) * Real.exp ((c₀ / 4) * intVecL2Norm v)) *
            ((d : ℝ) * (intVecL2Norm v + Mμ) * Real.exp ((d : ℝ) * lam0 * Mμ))) := by
            rw [Real.exp_add]; ring
      _ ≤ vecL2Norm lam * (C₀ * Real.exp (-(c₀ / 2) * intVecL2Norm v) *
            ((d : ℝ) * (intVecL2Norm v + Mμ) * Real.exp ((d : ℝ) * lam0 * Mμ))) := by
            rw [← Real.exp_add]
            have hex : -c₀ * intVecL2Norm v + (c₀ / 4) * intVecL2Norm v ≤ -(c₀ / 2) * intVecL2Norm v := by
              have hcv : 0 ≤ c₀ * intVecL2Norm v := mul_nonneg htail.1.le (vecL2Norm_nonneg _)
              linarith only [hcv]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) htail.2.1.le)
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)))
                  (Real.exp_pos _).le))
              (vecL2Norm_nonneg lam)
  rw [hz_eq]
  split_ifs with ht_near
  · -- Near origin: `‖z(λ, t)‖² = Q(λ)² - diffD(q, t)` and `|diffD(q,t) - diffD(p,t)| ≤ C_D * ‖λ‖ * ‖t‖²`.
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      char_norm_sq_eq hq_nn hq_sum t]
    have hdiff_near := hnear t ht_near
    -- Pointwise bound on `|q(v)q(w) - p(v)p(w)| * (1 - cos(t·(v-w)))`.
    let Δ₂ : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun x =>
      vecDot lam (fun i => (x.1 i : ℝ) - pmfMean p i) + vecDot lam (fun i => (x.2 i : ℝ) - pmfMean p i)
    have hD_diff : diffD p t - diffD q t ≤ (c_quad0 / 2) * vecL2Norm t ^ 2 := by
      have hp_sum : Summable p := hp.summable
      have hdiff_p_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
          p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) :=
        Summable.of_nonneg_of_le (fun x => mul_nonneg (mul_nonneg (hp.nonneg _) (hp.nonneg _)) (sub_nonneg.mpr (Real.cos_le_one _)))
          (fun x => by
            have hle2 : 1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ≤ 2 := by
              linarith only [Real.neg_one_le_cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))]
            exact le_trans (mul_le_mul_of_nonneg_left hle2 (mul_nonneg (hp.nonneg _) (hp.nonneg _)))
              (le_of_eq (by ring)))
          ((summable_prod_mul_of_nonneg hp.nonneg hp.nonneg hp_sum hp_sum).mul_left 2)
      have hdiff_q_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
          q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) :=
        Summable.of_nonneg_of_le (fun x => mul_nonneg (mul_nonneg (hq_nn _) (hq_nn _)) (sub_nonneg.mpr (Real.cos_le_one _)))
          (fun x => by
            have hle2 : 1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ≤ 2 := by
              linarith only [Real.neg_one_le_cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))]
            exact le_trans (mul_le_mul_of_nonneg_left hle2 (mul_nonneg (hq_nn _) (hq_nn _)))
              (le_of_eq (by ring)))
          ((summable_prod_mul_of_nonneg hq_nn hq_nn hq_sum hq_sum).mul_left 2)
      have hdom_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
          (vecL2Norm lam * vecL2Norm t ^ 2 * (2 * (d : ℝ) ^ 3)) * (g₂ x.1 * g₂ x.2) :=
        (summable_prod_mul_of_nonneg hg₂_nn hg₂_nn hg₂_sum hg₂_sum).mul_left _
      have hpt : ∀ x : (Fin d → ℤ) × (Fin d → ℤ),
          p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) -
            q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) ≤
          (vecL2Norm lam * vecL2Norm t ^ 2 * (2 * (d : ℝ) ^ 3)) * (g₂ x.1 * g₂ x.2) := by
        intro x
        have hfac : p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) -
            q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) =
            p x.1 * p x.2 * (1 - Real.exp (Δ₂ x)) * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) := by
          dsimp [q, Δ₂]; rw [Real.exp_add]; ring
        rw [hfac]
        have hcos_nn : 0 ≤ 1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) :=
          sub_nonneg.mpr (Real.cos_le_one _)
        have hcos_ub : 1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ≤
            (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
          have h1 := one_sub_cos_le_sq_div_two (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))
          have hdot : |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))| ≤
              (d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2) := by
            have hsub : vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) =
                vecDot t (fun i => (x.1 i : ℝ)) - vecDot t (fun i => (x.2 i : ℝ)) := vecDot_sub _ _ _
            calc |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))|
                ≤ |vecDot t (fun i => (x.1 i : ℝ))| + |vecDot t (fun i => (x.2 i : ℝ))| := by
                    rw [hsub]; exact abs_sub _ _
              _ ≤ (d : ℝ) * vecL2Norm t * intVecL2Norm x.1 + (d : ℝ) * vecL2Norm t * intVecL2Norm x.2 :=
                    add_le_add (vecDot_abs_le _ _) (vecDot_abs_le _ _)
              _ = (d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2) := by ring
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hdot 2
          rw [sq_abs] at hsq
          have h2 : (intVecL2Norm x.1 + intVecL2Norm x.2) ^ 2 ≤ 2 * (intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2) := by
            nlinarith only [sq_nonneg (intVecL2Norm x.1 - intVecL2Norm x.2)]
          have h3 : intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2 ≤
              (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
            nlinarith only [sq_nonneg (intVecL2Norm x.1), sq_nonneg (intVecL2Norm x.2)]
          have hd2t : 0 ≤ (d : ℝ) ^ 2 * vecL2Norm t ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
          have hsq' : (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2 ≤
              (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (2 * ((intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1))) :=
            le_trans hsq (le_trans (le_of_eq (by ring))
              (mul_le_mul_of_nonneg_left (le_trans h2 (mul_le_mul_of_nonneg_left h3 two_pos.le)) hd2t))
          linarith only [h1, hsq']
        have hexp_diff' : |1 - Real.exp (Δ₂ x)| ≤ |Δ₂ x| * Real.exp |Δ₂ x| := by
          rw [abs_sub_comm]; exact abs_exp_sub_one_le (Δ₂ x)
        have hΔ₂_bd : |Δ₂ x| ≤ (d : ℝ) * vecL2Norm lam * (intVecL2Norm x.1 + Mμ + 1) * (intVecL2Norm x.2 + Mμ + 1) := by
          have hdot_v : ∀ v : Fin d → ℤ, |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)| ≤
              (d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ) := fun v => by
            have hsub : vecDot lam (fun i => (v i : ℝ) - pmfMean p i) =
                vecDot lam (fun i => (v i : ℝ)) - vecDot lam (pmfMean p) := vecDot_sub _ _ _
            calc |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)|
                ≤ |vecDot lam (fun i => (v i : ℝ))| + |vecDot lam (pmfMean p)| := by rw [hsub]; exact abs_sub _ _
              _ ≤ (d : ℝ) * vecL2Norm lam * intVecL2Norm v + (d : ℝ) * vecL2Norm lam * Mμ :=
                    add_le_add (vecDot_abs_le _ _) (vecDot_abs_le _ _)
              _ = (d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ) := by ring
          have h1 := hdot_v x.1
          have h2 := hdot_v x.2
          have hadd_sum : (intVecL2Norm x.1 + Mμ) + (intVecL2Norm x.2 + Mμ) ≤
              (intVecL2Norm x.1 + Mμ + 1) * (intVecL2Norm x.2 + Mμ + 1) := by
            have hMμ_nn : 0 ≤ Mμ := vecL2Norm_nonneg _
            have hx1_nn : 0 ≤ intVecL2Norm x.1 := vecL2Norm_nonneg _
            have hx2_nn : 0 ≤ intVecL2Norm x.2 := vecL2Norm_nonneg _
            nlinarith only [hMμ_nn, hx1_nn, hx2_nn]
          calc |Δ₂ x| ≤ |vecDot lam (fun i => (x.1 i : ℝ) - pmfMean p i)| +
                |vecDot lam (fun i => (x.2 i : ℝ) - pmfMean p i)| := abs_add_le _ _
            _ ≤ (d : ℝ) * vecL2Norm lam * ((intVecL2Norm x.1 + Mμ) + (intVecL2Norm x.2 + Mμ)) := by linarith only [h1, h2]
            _ ≤ (d : ℝ) * vecL2Norm lam * ((intVecL2Norm x.1 + Mμ + 1) * (intVecL2Norm x.2 + Mμ + 1)) :=
                mul_le_mul_of_nonneg_left hadd_sum (mul_nonneg (Nat.cast_nonneg _) (vecL2Norm_nonneg _))
            _ = (d : ℝ) * vecL2Norm lam * (intVecL2Norm x.1 + Mμ + 1) * (intVecL2Norm x.2 + Mμ + 1) := by ring
        have hexp_Δ₂ : Real.exp |Δ₂ x| ≤
            Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.1) *
            Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.2) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hterm : ∀ v : Fin d → ℤ, |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)| ≤
              (d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v := by
            intro v
            have hsub : vecDot lam (fun i => (v i : ℝ) - pmfMean p i) =
                vecDot lam (fun i => (v i : ℝ)) - vecDot lam (pmfMean p) := vecDot_sub _ _ _
            have hd_le_m : (d : ℝ) ≤ (max d 1 : ℝ) := by exact_mod_cast (le_max_left d 1 : d ≤ max d 1)
            have h1 : (d : ℝ) * vecL2Norm lam * intVecL2Norm v ≤ (c₀ / 4) * intVecL2Norm v := by
              calc (d : ℝ) * vecL2Norm lam * intVecL2Norm v
                  ≤ (max d 1 : ℝ) * lam0 * intVecL2Norm v :=
                    mul_le_mul_of_nonneg_right (mul_le_mul hd_le_m hlam₀ (vecL2Norm_nonneg _) hm_pos.le) (vecL2Norm_nonneg _)
                _ = (c₀ / 4) * intVecL2Norm v := by dsimp [lam0]; field_simp [hm_pos.ne']
            have h2 : (d : ℝ) * vecL2Norm lam * Mμ ≤ (d : ℝ) * lam0 * Mμ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam₀ (Nat.cast_nonneg _)) (vecL2Norm_nonneg _)
            calc |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)|
                ≤ |vecDot lam (fun i => (v i : ℝ))| + |vecDot lam (pmfMean p)| := by rw [hsub]; exact abs_sub _ _
              _ ≤ (c₀ / 4) * intVecL2Norm v + (d : ℝ) * lam0 * Mμ :=
                    add_le_add (le_trans (vecDot_abs_le _ _) h1) (le_trans (vecDot_abs_le _ _) h2)
              _ = (d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v := by ring
          calc |Δ₂ x| ≤ |vecDot lam (fun i => (x.1 i : ℝ) - pmfMean p i)| +
                |vecDot lam (fun i => (x.2 i : ℝ) - pmfMean p i)| := abs_add_le _ _
            _ ≤ ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.1) +
                  ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.2) := add_le_add (hterm x.1) (hterm x.2)
            _ = _ := by ring
        have hp_prod : p x.1 * p x.2 * Real.exp |Δ₂ x| ≤
            (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.1) * Real.exp ((d : ℝ) * lam0 * Mμ)) *
            (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.2) * Real.exp ((d : ℝ) * lam0 * Mμ)) := by
          have hv : ∀ v : Fin d → ℤ,
              p v * Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v) ≤
                C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm v) * Real.exp ((d : ℝ) * lam0 * Mμ) := fun v => by
            calc p v * Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v)
                ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm v)) *
                    (Real.exp ((d : ℝ) * lam0 * Mμ) * Real.exp ((c₀ / 4) * intVecL2Norm v)) := by
                    rw [← Real.exp_add]
                    exact mul_le_mul_of_nonneg_right (htail.2.2 v) (Real.exp_pos _).le
              _ = C₀ * (Real.exp (-c₀ * intVecL2Norm v + (c₀ / 4) * intVecL2Norm v)) * Real.exp ((d : ℝ) * lam0 * Mμ) := by
                    rw [Real.exp_add]; ring
              _ ≤ C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm v) * Real.exp ((d : ℝ) * lam0 * Mμ) := by
                    have hcv : 0 ≤ c₀ * intVecL2Norm v := mul_nonneg htail.1.le (vecL2Norm_nonneg _)
                    have hexp_le : Real.exp (-c₀ * intVecL2Norm v + (c₀ / 4) * intVecL2Norm v) ≤
                        Real.exp (-(c₀ / 4) * intVecL2Norm v) := Real.exp_le_exp.mpr (by linarith only [hcv])
                    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le htail.2.1.le) (Real.exp_pos _).le
          calc p x.1 * p x.2 * Real.exp |Δ₂ x|
              ≤ p x.1 * p x.2 * (Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.1) *
                  Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.2)) :=
                  mul_le_mul_of_nonneg_left hexp_Δ₂ (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2))
            _ = (p x.1 * Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.1)) *
                  (p x.2 * Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.2)) := by ring
            _ ≤ _ := mul_le_mul (hv x.1) (hv x.2)
                  (mul_nonneg (hp.nonneg x.2) (Real.exp_pos _).le)
                  (mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _).le) (Real.exp_pos _).le)
        have h1_rhs_nn : 0 ≤ (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.1) * Real.exp ((d : ℝ) * lam0 * Mμ)) *
            (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.2) * Real.exp ((d : ℝ) * lam0 * Mμ)) :=
          mul_nonneg (mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _).le) (Real.exp_pos _).le)
            (mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _).le) (Real.exp_pos _).le)
        have hd3_nn : 0 ≤ (vecL2Norm lam * vecL2Norm t ^ 2 * (d : ℝ) ^ 3) * (g₂ x.1 * g₂ x.2) :=
          mul_nonneg (mul_nonneg (mul_nonneg (vecL2Norm_nonneg _) (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _))
            (mul_nonneg (hg₂_nn x.1) (hg₂_nn x.2))
        have hd3_prod_nn : 0 ≤
            (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.1) * Real.exp ((d : ℝ) * lam0 * Mμ)) *
            (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.2) * Real.exp ((d : ℝ) * lam0 * Mμ)) *
            ((d : ℝ) * vecL2Norm lam * (intVecL2Norm x.1 + Mμ + 1) * (intVecL2Norm x.2 + Mμ + 1)) :=
          mul_nonneg h1_rhs_nn (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (vecL2Norm_nonneg _))
            (add_nonneg (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)) zero_le_one))
            (add_nonneg (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)) zero_le_one))
        have heq_g2 : (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.1) * Real.exp ((d : ℝ) * lam0 * Mμ)) *
            (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.2) * Real.exp ((d : ℝ) * lam0 * Mμ)) *
            ((d : ℝ) * vecL2Norm lam * (intVecL2Norm x.1 + Mμ + 1) * (intVecL2Norm x.2 + Mμ + 1)) *
            ((d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1)) =
            (vecL2Norm lam * vecL2Norm t ^ 2 * (d : ℝ) ^ 3) * (g₂ x.1 * g₂ x.2) := by
          dsimp [g₂]; ring
        have hd3_le : (vecL2Norm lam * vecL2Norm t ^ 2 * (d : ℝ) ^ 3) * (g₂ x.1 * g₂ x.2) ≤
            (vecL2Norm lam * vecL2Norm t ^ 2 * (2 * (d : ℝ) ^ 3)) * (g₂ x.1 * g₂ x.2) := by
          have hd3_le2 : (d : ℝ) ^ 3 ≤ 2 * (d : ℝ) ^ 3 := by linarith only [pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 3]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd3_le2 (mul_nonneg (vecL2Norm_nonneg _) (sq_nonneg _)))
            (mul_nonneg (hg₂_nn x.1) (hg₂_nn x.2))
        calc p x.1 * p x.2 * (1 - Real.exp (Δ₂ x)) * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))))
            ≤ p x.1 * p x.2 * |1 - Real.exp (Δ₂ x)| * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2))) hcos_nn
          _ ≤ (p x.1 * p x.2 * Real.exp |Δ₂ x|) * |Δ₂ x| * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) := by
                have hA := mul_le_mul_of_nonneg_left hexp_diff' (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2))
                have hB := mul_le_mul_of_nonneg_right hA hcos_nn
                exact hB.trans_eq (by ring)
          _ ≤ ((C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.1) * Real.exp ((d : ℝ) * lam0 * Mμ)) *
                (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.2) * Real.exp ((d : ℝ) * lam0 * Mμ))) *
                ((d : ℝ) * vecL2Norm lam * (intVecL2Norm x.1 + Mμ + 1) * (intVecL2Norm x.2 + Mμ + 1)) *
                ((d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1)) :=
                mul_le_mul (mul_le_mul hp_prod hΔ₂_bd (abs_nonneg _) h1_rhs_nn) hcos_ub hcos_nn hd3_prod_nn
          _ = (vecL2Norm lam * vecL2Norm t ^ 2 * (d : ℝ) ^ 3) * (g₂ x.1 * g₂ x.2) := heq_g2
          _ ≤ (vecL2Norm lam * vecL2Norm t ^ 2 * (2 * (d : ℝ) ^ 3)) * (g₂ x.1 * g₂ x.2) := hd3_le
      have hsub_le : ∑' x : (Fin d → ℤ) × (Fin d → ℤ),
          (p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) -
           q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))))) ≤
          (c_quad0 / 2) * vecL2Norm t ^ 2 := by
        calc ∑' x : (Fin d → ℤ) × (Fin d → ℤ),
              (p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) -
               q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))))
            ≤ ∑' x : (Fin d → ℤ) × (Fin d → ℤ),
                (vecL2Norm lam * vecL2Norm t ^ 2 * (2 * (d : ℝ) ^ 3)) * (g₂ x.1 * g₂ x.2) :=
                (hdiff_p_sum.sub hdiff_q_sum).tsum_le_tsum hpt hdom_sum
          _ = vecL2Norm lam * vecL2Norm t ^ 2 * C_D := by
                rw [(summable_prod_mul_of_nonneg hg₂_nn hg₂_nn hg₂_sum hg₂_sum).tsum_mul_left]
                dsimp [C_D]; ring
          _ ≤ (c_quad0 / (2 * max C_D 1)) * vecL2Norm t ^ 2 * C_D := by
                have hlam_CD : vecL2Norm lam ≤ c_quad0 / (2 * max C_D 1) :=
                  le_trans hlam (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hlam_CD (sq_nonneg _)) hC_D_nn
          _ ≤ (c_quad0 / 2) * vecL2Norm t ^ 2 := by
                have hCD_le : C_D ≤ max C_D 1 := le_max_left _ _
                have hm1 : (0 : ℝ) < max C_D 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
                calc (c_quad0 / (2 * max C_D 1)) * vecL2Norm t ^ 2 * C_D
                    ≤ (c_quad0 / (2 * max C_D 1)) * vecL2Norm t ^ 2 * max C_D 1 :=
                        mul_le_mul_of_nonneg_left hCD_le (mul_nonneg (div_nonneg hc_quad0.le (mul_nonneg two_pos.le hm1.le)) (sq_nonneg _))
                  _ = (c_quad0 / 2) * vecL2Norm t ^ 2 := by field_simp [hm1.ne']
      exact diffD_sub_tsum_le p q t ((c_quad0 / 2) * vecL2Norm t ^ 2) hdiff_p_sum hdiff_q_sum hsub_le
    have hdiff_q_ge : (c_quad0 / 2) * vecL2Norm t ^ 2 ≤ diffD q t := by linarith only [hdiff_near, hD_diff]
    have hQ_le_54 : (∑' v, q v) ≤ 5 / 4 := by
      have hlam_mgf : vecL2Norm lam ≤ 1 / Real.sqrt (4 * C_mgf) :=
        le_trans hlam (le_trans (min_le_right _ _) (min_le_left _ _))
      have hsq : vecL2Norm lam ^ 2 ≤ 1 / (4 * C_mgf) := by
        have := pow_le_pow_left₀ (vecL2Norm_nonneg _) hlam_mgf 2
        rwa [div_pow, one_pow, Real.sq_sqrt (mul_pos (by norm_num) hC_mgf).le] at this
      have hCm_le : C_mgf * vecL2Norm lam ^ 2 ≤ 1 / 4 := by
        calc C_mgf * vecL2Norm lam ^ 2 ≤ C_mgf * (1 / (4 * C_mgf)) := mul_le_mul_of_nonneg_left hsq hC_mgf.le
          _ = 1 / 4 := by field_simp [hC_mgf.ne']
      linarith only [hQ_le, hCm_le]
    have hQ_sq_le_2 : (∑' v, q v) ^ 2 ≤ 2 := by
      have hnn : 0 ≤ ∑' v, q v := tsum_nonneg hq_nn
      nlinarith only [hnn, hQ_le_54]
    have hquad_exp : (∑' v, q v) ^ 2 - (c_quad0 / 2) * vecL2Norm t ^ 2 ≤
        (∑' v, q v) ^ 2 * Real.exp (-(c_quad0 / 4) * vecL2Norm t ^ 2) := by
      have h1 : 1 - (c_quad0 / 4) * vecL2Norm t ^ 2 ≤ Real.exp (-(c_quad0 / 4) * vecL2Norm t ^ 2) := by
        linarith only [Real.add_one_le_exp (-(c_quad0 / 4) * vecL2Norm t ^ 2)]
      have hcq_nn : 0 ≤ (c_quad0 / 4) * vecL2Norm t ^ 2 :=
        mul_nonneg (div_nonneg hc_quad0.le (by norm_num)) (sq_nonneg _)
      have h2' : (∑' v, q v) ^ 2 * ((c_quad0 / 4) * vecL2Norm t ^ 2) ≤ 2 * ((c_quad0 / 4) * vecL2Norm t ^ 2) :=
        mul_le_mul_of_nonneg_right hQ_sq_le_2 hcq_nn
      have h2 : (∑' v, q v) ^ 2 * (1 - (c_quad0 / 4) * vecL2Norm t ^ 2) =
          (∑' v, q v) ^ 2 - (∑' v, q v) ^ 2 * ((c_quad0 / 4) * vecL2Norm t ^ 2) := by ring
      calc (∑' v, q v) ^ 2 - (c_quad0 / 2) * vecL2Norm t ^ 2
          ≤ (∑' v, q v) ^ 2 * (1 - (c_quad0 / 4) * vecL2Norm t ^ 2) := by rw [h2]; linarith only [h2']
        _ ≤ (∑' v, q v) ^ 2 * Real.exp (-(c_quad0 / 4) * vecL2Norm t ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have hRHS_sq : (Real.exp (C_mgf * vecL2Norm lam ^ 2) * Real.exp (-(c_quad0 / 8) * vecL2Norm t ^ 2)) ^ 2 =
        Real.exp (C_mgf * vecL2Norm lam ^ 2) ^ 2 * Real.exp (-(c_quad0 / 4) * vecL2Norm t ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul (-(c_quad0 / 8) * vecL2Norm t ^ 2) 2]
      congr 1; congr 1; ring
    rw [hRHS_sq]
    have hQ2_exp : (∑' v, q v) ^ 2 ≤ Real.exp (C_mgf * vecL2Norm lam ^ 2) ^ 2 :=
      pow_le_pow_left₀ (tsum_nonneg hq_nn) hQ_exp 2
    calc (∑' v, q v) ^ 2 - diffD q t
        ≤ (∑' v, q v) ^ 2 - (c_quad0 / 2) * vecL2Norm t ^ 2 := by linarith only [hdiff_q_ge]
      _ ≤ (∑' v, q v) ^ 2 * Real.exp (-(c_quad0 / 4) * vecL2Norm t ^ 2) := hquad_exp
      _ ≤ Real.exp (C_mgf * vecL2Norm lam ^ 2) ^ 2 * Real.exp (-(c_quad0 / 4) * vecL2Norm t ^ 2) :=
            mul_le_mul_of_nonneg_right hQ2_exp (Real.exp_pos _).le
  · -- Away from origin: `‖z(λ, t) - z(0, t)‖ ≤ C_Z * ‖λ‖ ≤ ε₀ / 2`.
    have ht_ge : δ₁ ≤ vecL2Norm t := le_of_not_ge ht_near
    have haway0 := haway t ht ht_ge
    let z0 : ℂ := tiltedChar p 0 t
    have hz0_eq : z0 = ∑' v : Fin d → ℤ, (p v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) := by
      unfold z0 tiltedChar; simp [vecDot]
    let zLam : ℂ := ∑' v : Fin d → ℤ, (q v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))
    have hp_sum : Summable p := hp.summable
    have hzLam_sum : Summable fun v : Fin d → ℤ => (q v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) :=
      Summable.of_norm_bounded hq_sum fun v => by
        rw [norm_mul, Complex.norm_real, norm_exp_I_mul_real, mul_one, Real.norm_of_nonneg (hq_nn v)]
    have hz0_sum : Summable fun v : Fin d → ℤ => (p v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) :=
      Summable.of_norm_bounded hp_sum fun v => by
        rw [norm_mul, Complex.norm_real, norm_exp_I_mul_real, mul_one, Real.norm_of_nonneg (hp.nonneg v)]
    have hdiff_z : ‖zLam - z0‖ ≤ ε₀ / 2 := by
      have hsub_eq : zLam - z0 =
          ∑' v : Fin d → ℤ, ((q v - p v : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) := by
        dsimp [zLam]
        rw [hz0_eq, ← hzLam_sum.tsum_sub hz0_sum]
        refine tsum_congr fun v => by push_cast; ring
      rw [hsub_eq]
      have hterm_norm : ∀ v : Fin d → ℤ,
          ‖((q v - p v : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))‖ ≤ vecL2Norm lam * K₁ v := by
        intro v
        rw [norm_mul, Complex.norm_real, norm_exp_I_mul_real, mul_one, Real.norm_eq_abs]
        exact hq_diff_pt v
      have hsum_c : Summable fun v : Fin d → ℤ =>
          ((q v - p v : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) :=
        Summable.of_norm_bounded (hK₁_sum.mul_left (vecL2Norm lam)) hterm_norm
      have hlam_CZ : vecL2Norm lam ≤ ε₀ / (2 * max C_Z 1) :=
        le_trans hlam (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      calc ‖∑' v, ((q v - p v : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))‖
          ≤ ∑' v, ‖((q v - p v : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))‖ :=
              norm_tsum_le_tsum_norm hsum_c.norm
        _ ≤ ∑' v, vecL2Norm lam * K₁ v := hsum_c.norm.tsum_le_tsum hterm_norm (hK₁_sum.mul_left _)
        _ = vecL2Norm lam * C_Z := hK₁_sum.tsum_mul_left _
        _ ≤ (ε₀ / (2 * max C_Z 1)) * C_Z := by gcongr
        _ ≤ (ε₀ / (2 * max C_Z 1)) * max C_Z 1 := by gcongr; exact le_max_left _ _
        _ = ε₀ / 2 := by
              have hm1 : (0 : ℝ) < max C_Z 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
              field_simp [hm1.ne']
    have htri : ‖zLam‖ ≤ ‖z0‖ + ‖zLam - z0‖ := by
      calc ‖zLam‖ = ‖z0 + (zLam - z0)‖ := by ring_nf
        _ ≤ ‖z0‖ + ‖zLam - z0‖ := norm_add_le _ _
    have hzLam_exp : ‖zLam‖ ≤ Real.exp (-(ε₀ / 2)) := by
      calc ‖zLam‖ ≤ ‖z0‖ + ‖zLam - z0‖ := htri
        _ ≤ (1 - ε₀) + ε₀ / 2 := add_le_add haway0 hdiff_z
        _ = 1 - ε₀ / 2 := by ring
        _ ≤ Real.exp (-(ε₀ / 2)) := by linarith [Real.add_one_le_exp (-(ε₀ / 2))]
    have hone_le : 1 ≤ Real.exp (C_mgf * vecL2Norm lam ^ 2) :=
      Real.one_le_exp (mul_nonneg hC_mgf.le (sq_nonneg _))
    calc ‖zLam‖ ≤ 1 * Real.exp (-(ε₀ / 2)) := by linarith
      _ ≤ Real.exp (C_mgf * vecL2Norm lam ^ 2) * Real.exp (-(ε₀ / 2)) := by gcongr

/-- Elementary 1D Gaussian integral bound `∫_{-π}^{π} exp(-a t²) dt ≤ 2 e / √a` for `a > 0`. -/
theorem gaussian_1d_integral_bound {a : ℝ} (ha : 0 < a) :
    ∫ t in (-Real.pi)..Real.pi, Real.exp (-a * t ^ 2) ≤ (2 * Real.exp 1) / Real.sqrt a := by
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hdom : ∀ t : ℝ, Real.exp (-a * t ^ 2) ≤ Real.exp (1 - Real.sqrt a * |t|) := by
    intro t
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (Real.sqrt a * |t| - 1 / 2) ^ 2 := sq_nonneg _
    have hsqa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hmul : (Real.sqrt a * |t|) ^ 2 = a * t ^ 2 := by
      rw [mul_pow, hsqa2, sq_abs]
    nlinarith
  have hmono : ∫ t in (-Real.pi)..Real.pi, Real.exp (-a * t ^ 2) ≤
      ∫ t in (-Real.pi)..Real.pi, Real.exp (1 - Real.sqrt a * |t|) := by
    have hcont1 : Continuous fun t : ℝ => Real.exp (-a * t ^ 2) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
    have hcont2 : Continuous fun t : ℝ => Real.exp (1 - Real.sqrt a * |t|) :=
      Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul continuous_abs))
    exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _) fun t _ => hdom t
  have hcont2 : Continuous fun t : ℝ => Real.exp (1 - Real.sqrt a * |t|) :=
    Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul continuous_abs))
  have hsplit : ∫ t in (-Real.pi)..Real.pi, Real.exp (1 - Real.sqrt a * |t|) =
      (∫ t in (-Real.pi)..0, Real.exp (1 - Real.sqrt a * |t|)) +
      (∫ t in (0 : ℝ)..Real.pi, Real.exp (1 - Real.sqrt a * |t|)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont2.intervalIntegrable (-Real.pi) 0)
      (hcont2.intervalIntegrable 0 Real.pi)).symm
  have hint_pos : ∫ t in (0 : ℝ)..Real.pi, Real.exp (1 - Real.sqrt a * |t|) ≤ Real.exp 1 / Real.sqrt a := by
    have hcongr : ∫ t in (0 : ℝ)..Real.pi, Real.exp (1 - Real.sqrt a * |t|) =
        ∫ t in (0 : ℝ)..Real.pi, Real.exp (1 - Real.sqrt a * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have h0 : 0 ≤ t := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [Real.pi_pos]
      rw [abs_of_nonneg h0]
    rw [hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun s : ℝ => -(Real.exp (1 - Real.sqrt a * s) / Real.sqrt a))
          (Real.exp (1 - Real.sqrt a * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => 1 - Real.sqrt a * s) (-Real.sqrt a) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (Real.sqrt a)) using 1
        · ext s; simp
        · ring
      have h2 := (h1.exp.div_const (Real.sqrt a)).neg
      convert h2 using 1
      field_simp [hsqa.ne']
    have hc : Continuous fun t : ℝ => Real.exp (1 - Real.sqrt a * t) :=
      Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable 0 Real.pi)]
    have hnn : 0 ≤ Real.exp (1 - Real.sqrt a * Real.pi) / Real.sqrt a := by positivity
    simp only [mul_zero, sub_zero]
    linarith
  have hint_neg : ∫ t in (-Real.pi)..0, Real.exp (1 - Real.sqrt a * |t|) ≤ Real.exp 1 / Real.sqrt a := by
    have hcongr : ∫ t in (-Real.pi)..0, Real.exp (1 - Real.sqrt a * |t|) =
        ∫ t in (-Real.pi)..0, Real.exp (1 + Real.sqrt a * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have h0 : t ≤ 0 := by
        rcases Set.mem_uIcc.mp ht with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [Real.pi_pos]
      rw [abs_of_nonpos h0]; ring_nf
    rw [hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) 0,
        HasDerivAt (fun s : ℝ => Real.exp (1 + Real.sqrt a * s) / Real.sqrt a)
          (Real.exp (1 + Real.sqrt a * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => 1 + Real.sqrt a * s) (Real.sqrt a) t := by
        convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (Real.sqrt a)) using 1
        · ext s; simp
        · ring
      have h2 := h1.exp.div_const (Real.sqrt a)
      convert h2 using 1
      field_simp [hsqa.ne']
    have hc : Continuous fun t : ℝ => Real.exp (1 + Real.sqrt a * t) :=
      Real.continuous_exp.comp (continuous_const.add (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable (-Real.pi) 0)]
    have hnn : 0 ≤ Real.exp (1 + Real.sqrt a * (-Real.pi)) / Real.sqrt a := by positivity
    simp only [mul_zero, add_zero]
    linarith
  have hsum_bd : Real.exp 1 / Real.sqrt a + Real.exp 1 / Real.sqrt a = (2 * Real.exp 1) / Real.sqrt a := by ring
  linarith only [hmono, hsplit, hint_pos, hint_neg, hsum_bd]

/-- Exponential decay beats any polynomial `n^(d/2)`: `exp(-n * ε) ≤ C * n^(-d/2)` for `n ≥ 1`. -/
theorem exp_neg_le_rpow_neg_half {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      Real.exp (-(n : ℝ) * ε) ≤ C * (n : ℝ) ^ (-(d : ℝ) / 2) := by
  let C : ℝ := (Nat.factorial d : ℝ) / ε ^ d
  have hC : 0 < C := div_pos (by exact_mod_cast Nat.factorial_pos d) (pow_pos hε d)
  refine ⟨max 1 C, by positivity, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ d * ε ^ d ≤ (Nat.factorial d : ℝ) * Real.exp ((n : ℝ) * ε) := by
    have := Real.pow_div_factorial_le_exp ((n : ℝ) * ε) (by positivity) d
    have hfac : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
    rw [div_le_iff₀ hfac] at this
    linarith [show (n : ℝ) ^ d * ε ^ d = ((n : ℝ) * ε) ^ d by rw [mul_pow]]
  have h2 : Real.exp (-(n : ℝ) * ε) ≤ C * (n : ℝ) ^ (-(d : ℝ)) := by
    have hinv : Real.exp (-(n : ℝ) * ε) = (Real.exp ((n : ℝ) * ε))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    have hnd_pos : 0 < (n : ℝ) ^ d := pow_pos hn_pos d
    have hpow_r : (n : ℝ) ^ (-(d : ℝ)) = ((n : ℝ) ^ d)⁻¹ := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
    rw [hinv, hpow_r]
    calc (Real.exp ((n : ℝ) * ε))⁻¹
        ≤ ((Nat.factorial d : ℝ) / ((n : ℝ) ^ d * ε ^ d)) := by
            rw [le_div_iff₀ (by positivity)]
            have hexp_pos : 0 < Real.exp ((n : ℝ) * ε) := Real.exp_pos _
            calc (Real.exp ((n : ℝ) * ε))⁻¹ * ((n : ℝ) ^ d * ε ^ d)
                ≤ (Real.exp ((n : ℝ) * ε))⁻¹ * ((Nat.factorial d : ℝ) * Real.exp ((n : ℝ) * ε)) := by gcongr
              _ = (Nat.factorial d : ℝ) := by field_simp [hexp_pos.ne']
      _ = C * ((n : ℝ) ^ d)⁻¹ := by dsimp [C]; ring
  have hrpow_le : (n : ℝ) ^ (-(d : ℝ)) ≤ (n : ℝ) ^ (-(d : ℝ) / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  calc Real.exp (-(n : ℝ) * ε)
      ≤ C * (n : ℝ) ^ (-(d : ℝ)) := h2
    _ ≤ max 1 C * (n : ℝ) ^ (-(d : ℝ) / 2) := by
          gcongr; exact le_max_right _ _

/-- **Tao (2022), Lemma 2.2 (i) (`chern`)**: Local pointwise Chernoff bound
    `ℙ(v₁ + ... + v_n = L) ≪ (max n 1)^(-d/2) G_n(c₁ |L - n μ|)` for every
    non-degenerate exponentially-tailed distribution `p` on `ℤ^d` (`d ≥ 1`). -/
theorem tao_lemma_2_2_pointwise {d : ℕ} (hd : 1 ≤ d) {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (hnd : IsNonDegenerate p) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ (n : ℕ) (L : Fin d → ℤ),
      pmfConv p n L ≤
        C₁ * (max n 1 : ℝ) ^ (-(d : ℝ) / 2) *
          taoG n (c₁ * vecL2Norm (fun i => (L i : ℝ) - (n : ℝ) * pmfMean p i)) := by
  obtain ⟨lam1, C_mgf, c_quad, ε₀, δ₁, hlam1, hlam1₀, hC_mgf, hc_quad, hε₀, hδ₁, hunif⟩ :=
    tilted_uniform_bound hd hp htail hnd
  obtain ⟨C_tail, hC_tail, htail_rpow⟩ := exp_neg_le_rpow_neg_half hε₀ d
  let C_box : ℝ := ((2 * Real.exp 1) / Real.sqrt c_quad) ^ d + (2 * Real.pi) ^ d * C_tail
  let C₁ : ℝ := max 1 ((2 * Real.pi) ^ (-(d : ℝ)) * C_box)
  let c₁ : ℝ := min (lam1 / 2) (1 / (2 * Real.sqrt C_mgf))
  have hc₁ : 0 < c₁ := lt_min (half_pos hlam1) (div_pos zero_lt_one (by positivity))
  refine ⟨c₁, C₁, hc₁, by positivity, fun n L => ?_⟩
  let Δ : Fin d → ℝ := fun i => (L i : ℝ) - (n : ℝ) * pmfMean p i
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · -- Base case `n = 0`: `pmfConv p 0 L` is `1` at `0` and `0` elsewhere.
    rcases eq_or_ne L 0 with rfl | hL0
    · have hΔ0 : Δ = 0 := by ext i; simp [Δ]
      simp only [pmfConv, ↓reduceIte, Nat.cast_zero, Nat.max_eq_right (Nat.zero_le 1)]
      have hG0 : taoG 0 (c₁ * vecL2Norm Δ) = 1 := by simp [hΔ0, vecL2Norm, taoG]
      change 1 ≤ C₁ * (1 : ℝ) ^ (-(d : ℝ) / 2) * taoG 0 (c₁ * vecL2Norm Δ)
      rw [hG0, Real.one_rpow, mul_one, mul_one]
      exact le_max_left _ _
    · simp only [pmfConv, if_neg hL0]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)) (taoG_nonneg 0 _)
  · -- Inductive/Fourier case `n ≥ 1`:
    have hn_eq : (max n 1 : ℝ) = (n : ℝ) := by exact_mod_cast max_eq_left hn_pos
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    -- Step A: For any `lam` with `vecL2Norm lam ≤ lam1`, bound `pmfConv p n L * exp(lam · Δ)` via `boxIntegralReal`.
    have hFourier_step : ∀ lam : Fin d → ℝ, vecL2Norm lam ≤ lam1 →
        pmfConv p n L * Real.exp (vecDot lam Δ) ≤
          ((2 * Real.pi) ^ (-(d : ℝ)) * C_box) * (n : ℝ) ^ (-(d : ℝ) / 2) *
            Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) := by
      intro lam hlam
      have hlam₀ : vecL2Norm lam ≤ c₀ / (4 * (max d 1 : ℝ)) := le_trans hlam hlam1₀
      have hinv := tilted_fourier_inversion_bound hp htail hlam₀ n L
      have hnorm_pull : pmfConv p n L * Real.exp (vecDot lam Δ) =
          Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) *
            (pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) := by
        have hsub : vecDot lam Δ = -(n : ℝ) * vecDot lam (pmfMean p) + vecDot lam (fun i => (L i : ℝ)) := by
          unfold Δ; rw [vecDot_sub, vecDot_smul_right]; ring
        rw [hsub, Real.exp_add]; ring
      have hbox_pt : ∀ t ∈ boxSet d,
          Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) * ‖tiltedChar p lam t‖ ^ n ≤
            Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) *
              (Real.exp (-(n : ℝ) * c_quad * vecL2Norm t ^ 2) + Real.exp (-(n : ℝ) * ε₀)) := by
        intro t ht
        have hbase := hunif lam hlam t ht
        have hpow : Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) * ‖tiltedChar p lam t‖ ^ n ≤
            Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) *
              (if vecL2Norm t ≤ δ₁ then Real.exp (-c_quad * vecL2Norm t ^ 2) else Real.exp (-ε₀)) ^ n := by
          have hpow0 := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hbase n
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hpow0
          have h1 : (n : ℝ) * (-vecDot lam (pmfMean p)) = -(n : ℝ) * vecDot lam (pmfMean p) := by ring
          have h2 : (n : ℝ) * (C_mgf * vecL2Norm lam ^ 2) = (n : ℝ) * C_mgf * vecL2Norm lam ^ 2 := by ring
          rwa [h1, h2] at hpow0
        refine le_trans hpow (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        split_ifs
        · rw [← Real.exp_nat_mul]
          have h1 : (n : ℝ) * (-c_quad * vecL2Norm t ^ 2) = -(n : ℝ) * c_quad * vecL2Norm t ^ 2 := by ring
          rw [h1]; exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [← Real.exp_nat_mul]
          have h1 : (n : ℝ) * (-ε₀) = -(n : ℝ) * ε₀ := by ring
          rw [h1]; exact le_add_of_nonneg_left (Real.exp_pos _).le
      -- Integrate the split bound over `boxSet d`.
      have hcont_lhs : Continuous fun t : Fin d → ℝ =>
          Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) * ‖tiltedChar p lam t‖ ^ n :=
        continuous_const.mul ((tiltedChar_continuous_t hp htail hlam₀).norm.pow n)
      have hnorm_cont : Continuous fun t : Fin d → ℝ => vecL2Norm t ^ 2 := by
        have hsq : (fun t : Fin d → ℝ => vecL2Norm t ^ 2) = fun t => ∑ i : Fin d, (t i) ^ 2 := by
          ext t; exact vecL2Norm_sq t
        rw [hsq]
        exact continuous_finSum Finset.univ fun i _ => (continuous_apply i).pow 2
      have hcont_g : Continuous fun t : Fin d → ℝ => Real.exp (-(n : ℝ) * c_quad * vecL2Norm t ^ 2) :=
        Real.continuous_exp.comp (continuous_const.mul hnorm_cont)
      have hcont_sum : Continuous fun t : Fin d → ℝ =>
          Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) *
            (Real.exp (-(n : ℝ) * c_quad * vecL2Norm t ^ 2) + Real.exp (-(n : ℝ) * ε₀)) :=
        continuous_const.mul (hcont_g.add continuous_const)
      have hbox_mono := boxIntegralReal_mono d hcont_lhs hcont_sum hbox_pt
      have hbox_g : boxIntegralReal d (fun t => Real.exp (-(n : ℝ) * c_quad * vecL2Norm t ^ 2)) ≤
          ((2 * Real.exp 1) / Real.sqrt c_quad) ^ d * (n : ℝ) ^ (-(d : ℝ) / 2) := by
        have hprod_fn : (fun t : Fin d → ℝ => Real.exp (-(n : ℝ) * c_quad * vecL2Norm t ^ 2)) =
            fun t => ∏ i : Fin d, Real.exp (-((n : ℝ) * c_quad) * (t i) ^ 2) := by
          ext t; rw [vecL2Norm_sq, Finset.mul_sum, Real.exp_sum]
          refine Finset.prod_congr rfl fun i _ => by congr 1; ring
        rw [hprod_fn, boxIntegralReal_prod d (fun _ s => Real.exp (-((n : ℝ) * c_quad) * s ^ 2))
          (fun _ => Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))]
        have h1d : ∫ s in (-Real.pi)..Real.pi, Real.exp (-((n : ℝ) * c_quad) * s ^ 2) ≤
            (2 * Real.exp 1) / Real.sqrt ((n : ℝ) * c_quad) :=
          gaussian_1d_integral_bound (mul_pos hn_pos_r hc_quad)
        have h1d_eq : (2 * Real.exp 1) / Real.sqrt ((n : ℝ) * c_quad) =
            ((2 * Real.exp 1) / Real.sqrt c_quad) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [Real.sqrt_mul hn_pos_r.le, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
            Real.rpow_neg hn_pos_r.le, ← Real.sqrt_eq_rpow]
          ring
        have hpow_r : (((2 * Real.exp 1) / Real.sqrt c_quad) * (n : ℝ) ^ (-(1 : ℝ) / 2)) ^ d =
            ((2 * Real.exp 1) / Real.sqrt c_quad) ^ d * (n : ℝ) ^ (-(d : ℝ) / 2) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 2)) d, ← Real.rpow_mul hn_pos_r.le]
          congr 2; ring
        rw [← hpow_r]
        calc ∏ _i : Fin d, ∫ s in (-Real.pi)..Real.pi, Real.exp (-((n : ℝ) * c_quad) * s ^ 2)
            ≤ ∏ _i : Fin d, (((2 * Real.exp 1) / Real.sqrt c_quad) * (n : ℝ) ^ (-(1 : ℝ) / 2)) :=
                Finset.prod_le_prod₀ (fun _ _ => intervalIntegral.integral_nonneg
                  (by linarith [Real.pi_pos]) fun _ _ => Real.exp_pos _ |>.le) fun _ _ =>
                  le_trans h1d (le_of_eq h1d_eq)
          _ = (((2 * Real.exp 1) / Real.sqrt c_quad) * (n : ℝ) ^ (-(1 : ℝ) / 2)) ^ d := by
                simp [Finset.prod_const]
      have hbox_tail : boxIntegralReal d (fun _ => Real.exp (-(n : ℝ) * ε₀)) ≤
          ((2 * Real.pi) ^ d * C_tail) * (n : ℝ) ^ (-(d : ℝ) / 2) := by
        rw [boxIntegralReal_const]
        have := htail_rpow n hn_pos
        calc (2 * Real.pi) ^ d * Real.exp (-(n : ℝ) * ε₀)
            ≤ (2 * Real.pi) ^ d * (C_tail * (n : ℝ) ^ (-(d : ℝ) / 2)) := by gcongr
          _ = ((2 * Real.pi) ^ d * C_tail) * (n : ℝ) ^ (-(d : ℝ) / 2) := by ring
      have hbox_rhs_eq : boxIntegralReal d (fun t =>
            Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) *
              (Real.exp (-(n : ℝ) * c_quad * vecL2Norm t ^ 2) + Real.exp (-(n : ℝ) * ε₀))) =
          Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) *
            (boxIntegralReal d (fun t => Real.exp (-(n : ℝ) * c_quad * vecL2Norm t ^ 2)) +
              boxIntegralReal d (fun _ => Real.exp (-(n : ℝ) * ε₀))) := by
        rw [boxIntegralReal_const_mul, boxIntegralReal_add d hcont_g continuous_const]
      rw [hbox_rhs_eq] at hbox_mono
      have hnorm_box_le : boxIntegralReal d (fun t =>
            Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) * ‖tiltedChar p lam t‖ ^ n) ≤
          Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) * (C_box * (n : ℝ) ^ (-(d : ℝ) / 2)) := by
        refine le_trans hbox_mono ?_
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _ |>.le)
        dsimp [C_box]; linarith
      rw [boxIntegralReal_const_mul] at hnorm_box_le
      calc pmfConv p n L * Real.exp (vecDot lam Δ)
          = Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) *
              (pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) := hnorm_pull
        _ ≤ Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) *
              ((2 * Real.pi) ^ (-(d : ℝ)) * boxIntegralReal d (fun t => ‖tiltedChar p lam t‖ ^ n)) := by
              gcongr
        _ = (2 * Real.pi) ^ (-(d : ℝ)) *
              (Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) * boxIntegralReal d (fun t => ‖tiltedChar p lam t‖ ^ n)) := by
              ring
        _ ≤ (2 * Real.pi) ^ (-(d : ℝ)) * (Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) *
              (C_box * (n : ℝ) ^ (-(d : ℝ) / 2))) := by gcongr
        _ = ((2 * Real.pi) ^ (-(d : ℝ)) * C_box) * (n : ℝ) ^ (-(d : ℝ) / 2) *
              Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) := by ring
    -- Step B: Optimize `lam := -s • Δ`!
    rw [hn_eq]
    rcases le_or_gt (vecL2Norm Δ) (2 * (n : ℝ) * C_mgf * lam1) with hsmall | hlarge
    · -- Small/moderate deviation: choose `lam = +(1 / (2 * n * C_mgf)) • Δ`.
      let s : ℝ := 1 / (2 * (n : ℝ) * C_mgf)
      have hs_pos : 0 < s := by positivity
      let lam : Fin d → ℝ := fun i => s * Δ i
      have hlam_norm : vecL2Norm lam ≤ lam1 := by
        rw [vecL2Norm_smul, abs_of_pos hs_pos]
        calc s * vecL2Norm Δ ≤ s * (2 * (n : ℝ) * C_mgf * lam1) := by gcongr
          _ = lam1 := by dsimp [s]; field_simp [hn_pos_r.ne', hC_mgf.ne']
      have hdot_lam : vecDot lam Δ = s * vecL2Norm Δ ^ 2 := by
        unfold lam vecDot
        have hsum : (∑ i : Fin d, s * Δ i * Δ i) = s * ∑ i : Fin d, Δ i ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum, ← vecL2Norm_sq Δ]
      have hlam_sq : vecL2Norm lam ^ 2 = s ^ 2 * vecL2Norm Δ ^ 2 := by
        rw [vecL2Norm_smul, abs_of_pos hs_pos, mul_pow]
      have hf := hFourier_step lam hlam_norm
      have hexp_shift : pmfConv p n L ≤ ((2 * Real.pi) ^ (-(d : ℝ)) * C_box) * (n : ℝ) ^ (-(d : ℝ) / 2) *
          Real.exp (-vecDot lam Δ + (n : ℝ) * C_mgf * vecL2Norm lam ^ 2) := by
        have hpos_exp : 0 < Real.exp (vecDot lam Δ) := Real.exp_pos _
        calc pmfConv p n L
            = (pmfConv p n L * Real.exp (vecDot lam Δ)) * Real.exp (-vecDot lam Δ) := by
                rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ (((2 * Real.pi) ^ (-(d : ℝ)) * C_box) * (n : ℝ) ^ (-(d : ℝ) / 2) *
                Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2)) * Real.exp (-vecDot lam Δ) := by gcongr
          _ = _ := by rw [mul_assoc _ _ (Real.exp (-vecDot lam Δ)), ← Real.exp_add]; ring_nf
      have hexp_val : -vecDot lam Δ + (n : ℝ) * C_mgf * vecL2Norm lam ^ 2 ≤
          -((c₁ * vecL2Norm Δ) ^ 2 / (n : ℝ)) := by
        rw [hdot_lam, hlam_sq]
        have hc1_sq : c₁ ^ 2 ≤ 1 / (4 * C_mgf) := by
          have : c₁ ≤ 1 / (2 * Real.sqrt C_mgf) := min_le_right _ _
          have := pow_le_pow_left₀ hc₁.le this 2
          rwa [div_pow, one_pow, mul_pow, Real.sq_sqrt hC_mgf.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
        have h_lhs_eq : -(s * vecL2Norm Δ ^ 2) + (n : ℝ) * C_mgf * (s ^ 2 * vecL2Norm Δ ^ 2) =
            -(1 / (4 * C_mgf)) * (vecL2Norm Δ ^ 2 / (n : ℝ)) := by
          dsimp [s]; field_simp [hn_pos_r.ne', hC_mgf.ne']; ring
        have h_rhs_le : (c₁ * vecL2Norm Δ) ^ 2 / (n : ℝ) ≤ (1 / (4 * C_mgf)) * (vecL2Norm Δ ^ 2 / (n : ℝ)) := by
          rw [mul_pow]
          have : c₁ ^ 2 * vecL2Norm Δ ^ 2 ≤ (1 / (4 * C_mgf)) * vecL2Norm Δ ^ 2 := by gcongr
          calc c₁ ^ 2 * vecL2Norm Δ ^ 2 / (n : ℝ) ≤ (1 / (4 * C_mgf)) * vecL2Norm Δ ^ 2 / (n : ℝ) := by gcongr
            _ = (1 / (4 * C_mgf)) * (vecL2Norm Δ ^ 2 / (n : ℝ)) := by ring
        linarith
      have hG_bd : Real.exp (-vecDot lam Δ + (n : ℝ) * C_mgf * vecL2Norm lam ^ 2) ≤
          taoG n (c₁ * vecL2Norm Δ) := by
        refine le_trans (Real.exp_le_exp.mpr hexp_val) ?_
        unfold taoG
        simp only [Nat.ne_of_gt hn_pos, ↓reduceIte]
        linarith [Real.exp_pos (-|c₁ * vecL2Norm Δ|)]
      exact le_trans hexp_shift (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        hG_bd (Real.exp_pos _).le
        (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    · -- Large deviation: choose `lam = +(lam1 / ‖Δ‖) • Δ`.
      have hΔ_pos : 0 < vecL2Norm Δ := by linarith [show 0 < 2 * (n : ℝ) * C_mgf * lam1 by positivity]
      let s : ℝ := lam1 / vecL2Norm Δ
      have hs_pos : 0 < s := div_pos hlam1 hΔ_pos
      let lam : Fin d → ℝ := fun i => s * Δ i
      have hlam_norm : vecL2Norm lam = lam1 := by
        rw [vecL2Norm_smul, abs_of_pos hs_pos]
        dsimp [s]; field_simp [hΔ_pos.ne']
      have hdot_lam : vecDot lam Δ = lam1 * vecL2Norm Δ := by
        unfold lam vecDot
        have hsum : (∑ i : Fin d, s * Δ i * Δ i) = s * ∑ i : Fin d, Δ i ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum, ← vecL2Norm_sq Δ]
        dsimp [s]; field_simp [hΔ_pos.ne']
      have hf := hFourier_step lam hlam_norm.le
      have hexp_shift : pmfConv p n L ≤ ((2 * Real.pi) ^ (-(d : ℝ)) * C_box) * (n : ℝ) ^ (-(d : ℝ) / 2) *
          Real.exp (-vecDot lam Δ + (n : ℝ) * C_mgf * vecL2Norm lam ^ 2) := by
        calc pmfConv p n L
            = (pmfConv p n L * Real.exp (vecDot lam Δ)) * Real.exp (-vecDot lam Δ) := by
                rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ (((2 * Real.pi) ^ (-(d : ℝ)) * C_box) * (n : ℝ) ^ (-(d : ℝ) / 2) *
                Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2)) * Real.exp (-vecDot lam Δ) := by gcongr
          _ = _ := by rw [mul_assoc _ _ (Real.exp (-vecDot lam Δ)), ← Real.exp_add]; ring_nf
      have hexp_val : -vecDot lam Δ + (n : ℝ) * C_mgf * vecL2Norm lam ^ 2 ≤ -(c₁ * vecL2Norm Δ) := by
        rw [hdot_lam, hlam_norm]
        have hlin : (n : ℝ) * C_mgf * lam1 ^ 2 ≤ (lam1 / 2) * vecL2Norm Δ := by nlinarith
        have hc1_le : c₁ ≤ lam1 / 2 := min_le_left _ _
        have hc1_lin : c₁ * vecL2Norm Δ ≤ (lam1 / 2) * vecL2Norm Δ := by gcongr
        linarith
      have hG_bd : Real.exp (-vecDot lam Δ + (n : ℝ) * C_mgf * vecL2Norm lam ^ 2) ≤
          taoG n (c₁ * vecL2Norm Δ) := by
        refine le_trans (Real.exp_le_exp.mpr hexp_val) ?_
        unfold taoG
        simp only [Nat.ne_of_gt hn_pos, ↓reduceIte, abs_of_nonneg (mul_nonneg hc₁.le hΔ_pos.le)]
        linarith [Real.exp_pos (-((c₁ * vecL2Norm Δ) ^ 2 / (n : ℝ)))]
      exact le_trans hexp_shift (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        hG_bd (Real.exp_pos _).le
        (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

/-! ## 7. `Geom(2)` & `Geom(4)` 1D Instantiations of Lemma 2.2 -/

/-- Shifted geometric PMF `Geom(2)` (parameter `q = 1/2`) or `Geom(4)` (`q = 1/4`) on `ℤ`
    viewed in dimension `1`: `P(v 0 = k) = (1 - 1/M) * (1/M)^(k - 1)` for `k ≥ 1`. -/
def geom1DPMF (M : ℕ) (v : Fin 1 → ℤ) : ℝ :=
  if 1 ≤ v 0 then (1 - 1 / (M : ℝ)) * (1 / (M : ℝ)) ^ (v 0 - 1).natAbs else 0

theorem geom1DPMF_isDiscretePMF {M : ℕ} (hM : 2 ≤ M) : IsDiscretePMF 1 (geom1DPMF M) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h1M_nn : 0 ≤ 1 / (M : ℝ) := by positivity
  have h1M_lt : 1 / (M : ℝ) < 1 := by
    rw [div_lt_one hM_pos]; exact_mod_cast (by omega : 1 < M)
  refine ⟨fun v => ?_, ?_⟩
  · unfold geom1DPMF; split_ifs
    · exact mul_nonneg (by linarith) (pow_nonneg h1M_nn _)
    · exact le_rfl
  · let e : ℕ ≃ {v : Fin 1 → ℤ // 1 ≤ v 0} :=
      { toFun := fun n => ⟨fun _ => (n : ℤ) + 1, by dsimp; linarith [Int.natCast_nonneg n]⟩
        invFun := fun v => (v.1 0 - 1).natAbs
        left_inv := fun n => by simp
        right_inv := fun v => by
          ext i
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          have hv : 0 ≤ v.1 0 - 1 := by linarith [v.2]
          simp [Int.natAbs_of_nonneg hv] }
    have hsplit : ∑' v : Fin 1 → ℤ, geom1DPMF M v = ∑' x : {v : Fin 1 → ℤ // 1 ≤ v 0}, geom1DPMF M x.1 :=
      (tsum_congr fun v => by
        dsimp [Set.indicator]
        split_ifs with hv
        · rfl
        · unfold geom1DPMF; simp [hv]).trans (tsum_subtype {v : Fin 1 → ℤ | 1 ≤ v 0} (geom1DPMF M)).symm
    rw [hsplit, ← e.tsum_eq]
    have hfn : (fun n : ℕ => geom1DPMF M (e n).1) = fun n => (1 - 1 / (M : ℝ)) * (1 / (M : ℝ)) ^ n := by
      ext n
      simp [e, geom1DPMF]
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    rw [hfn, (hasSum_geometric_of_lt_one h1M_nn h1M_lt).summable.tsum_mul_left,
      (hasSum_geometric_of_lt_one h1M_nn h1M_lt).tsum_eq]
    field_simp [(by linarith [hM2] : (M : ℝ) - 1 ≠ 0)]

theorem geom1DPMF_hasExpTail {M : ℕ} (hM : 2 ≤ M) :
    HasExpTail (geom1DPMF M) (Real.log (M : ℝ)) (M : ℝ) := by
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  refine ⟨Real.log_pos hM_gt1, hM_pos, fun v => ?_⟩
  unfold geom1DPMF
  split_ifs with hv
  · have hnorm : intVecL2Norm v = ((v 0).natAbs : ℝ) := by
      unfold intVecL2Norm vecL2Norm
      simp [Real.sqrt_sq_eq_abs, Int.cast_abs]
    have hnat : (v 0 - 1).natAbs + 1 = (v 0).natAbs := by omega
    rw [hnorm]
    have hpow_eq : (1 / (M : ℝ)) ^ (v 0 - 1).natAbs =
        (M : ℝ) * Real.exp (-Real.log (M : ℝ) * ((v 0).natAbs : ℝ)) := by
      have hexp : Real.exp (-Real.log (M : ℝ) * ((v 0).natAbs : ℝ)) =
          ((M : ℝ) ^ (v 0).natAbs)⁻¹ := by
        rw [mul_comm, mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hM_pos]
      rw [hexp, one_div, inv_pow, ← hnat, pow_succ]
      field_simp [hM_pos.ne']
    rw [hpow_eq]
    have hle1 : 1 - 1 / (M : ℝ) ≤ 1 := sub_le_self _ (by positivity)
    exact mul_le_of_le_one_left (mul_nonneg hM_pos.le (Real.exp_pos _).le) hle1
  · exact mul_nonneg hM_pos.le (Real.exp_pos _ |>.le)

theorem geom1DPMF_isNonDegenerate {M : ℕ} (hM : 2 ≤ M) :
    IsNonDegenerate (geom1DPMF M) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h1M_pos : 0 < 1 - 1 / (M : ℝ) := by
    have : 1 / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr (by exact_mod_cast (by omega : 1 < M))
    linarith
  have h1M_ne : 1 - (M : ℝ)⁻¹ ≠ 0 := by simpa [one_div] using h1M_pos.ne'
  have hp1 : geom1DPMF M (fun _ => 1) ≠ 0 := by
    unfold geom1DPMF; simp [h1M_ne]
  have hp2 : geom1DPMF M (fun _ => 2) ≠ 0 := by
    unfold geom1DPMF; simp [h1M_ne, hM_pos.ne']
  rintro ⟨H, a, hne_top, hmem⟩
  have h1 : (fun _ : Fin 1 => (1 : ℤ)) - a ∈ H := hmem _ hp1
  have h2 : (fun _ : Fin 1 => (2 : ℤ)) - a ∈ H := hmem _ hp2
  have hdiff : ((fun _ : Fin 1 => (2 : ℤ)) - a) - ((fun _ : Fin 1 => (1 : ℤ)) - a) ∈ H :=
    H.sub_mem h2 h1
  have hone : (fun _ : Fin 1 => (1 : ℤ)) ∈ H := by
    convert hdiff using 1; ext i; simp
  apply hne_top
  rw [eq_top_iff]
  intro x _
  have hx : x = x 0 • (fun _ : Fin 1 => (1 : ℤ)) := by
    ext i; have hi : i = 0 := Fin.eq_zero i; subst hi; simp [smul_eq_mul]
  rw [hx]
  exact H.zsmul_mem hone (x 0)

#print axioms tao_lemma_2_2_tail
#print axioms tao_lemma_2_2_pointwise

end

end

end CollatzAnalytic






/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/

/-!
# Lagarias (1990): The Set of Rational Cycles for the `3x + 1` Problem

Standalone Mathlib-free Lean 4 (`v4.36.0`) formalisation of J. C. Lagarias,
*"The set of rational cycles for the 3x + 1 problem"*, *Acta Arithmetica* **56**(1) (1990), 33–53
(`references.md` key `lagarias1990`), mapping directly to the primary published theorems:

1. **Domain `Q2` ($\mathbb{Q}[(2)] = \mathbb{Z}_{(2)}$) & Shortcut Map `T` (Sections 1–2):**
   Canonical reduced fractions `u / d` with odd positive denominator `d`, shortcut map
   `shortcutQ2`, infinite parity sequence `paritySeq`, and **global injectivity**
   (`paritySeq_injective`).
2. **Theorem 2.1 (`lagarias_theorem_2_1_unique_cycle` & `lagarias_primitive_cycle_iff_irreducible`):**
   Every cyclic parity word `v : List Bool` (`1 ≤ v.length`) realises a unique `v.length`-periodic
   rational `x(v) ∈ Q2` via the closed formula `(2^n - 3^l)^{-1} ∑ v_j 2^j 3^{v_{j+1}+...+v_{n-1}}`,
   and minimal orbit period equals `v.length` iff `v` is cyclic-irreducible (`isIrreducibleWord v`),
   even when `gcd(N(v), D(v)) > 1` (Table 2.2 witness `v = [true, true, false, false, false, false]`,
   `D(v) = 55`, `δ(v) = 11`).
3. **Corollaries 2.1a & 2.1b (`lagarias_corollary_2_1a_distinct_sums`, `lagarias_corollary_2_1b_aperiodic_of_divergent`):**
   Uniqueness of decreasing-exponent `(2, 3)` sums `∑_{i=0}^k 2^{a_i} 3^i` (with counterexample `19`
   when `k` varies) and aperiodicity of every divergent trajectory on `Q2`.
4. **Section 3 (`lagarias_theorem_3_4_infinitely_many_Tk`, `lagarias_theorem_3_5_negative_cycles`):**
   Integer `T_k` cycle correspondence (`2^n - 3^l = ±δ(v)`), invariance of `Z(d, k)` divisor strata,
   infinite lifting of positive primitive cycle members (`Theorem 3.4`), and lower bound
   `x(v) ≤ -1` / exclusion of negative integers `-m` from primitive `T_k` cycles for `k > m`
   (`Theorem 3.5`).
5. **Theorem 4.1 (`lagarias_theorem_4_1_large_modulus`) + `T_{2,b,c}` Rational Extension + `> 2^27` Witness.**
-/

namespace CollatzLean

/-! ## 1. Elementary `Nat` / `Int` Arithmetic & Divisibility Helpers -/

private theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide)
private theorem three_pow_pos (k : Nat) : 0 < 3 ^ k := Nat.pow_pos (by decide)

private theorem two_pow_mod_two {k : Nat} (hk : 1 ≤ k) : 2 ^ k % 2 = 0 := by
  cases k with
  | zero => omega
  | succ k' => rw [Nat.pow_succ]; omega

private theorem three_pow_mod_two (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem odd_dvd_odd {g d : Nat} (hd : d % 2 = 1) (hg : g ∣ d) : g % 2 = 1 := by
  obtain ⟨q, hq⟩ := hg
  rw [hq] at hd
  have hmod := Nat.mul_mod g q 2
  rw [hd] at hmod
  rcases Nat.mod_two_eq_zero_or_one g with hg0 | hg1
  · rw [hg0, Nat.zero_mul] at hmod; omega
  · exact hg1

private theorem div_odd_of_dvd {g d : Nat} (hd : d % 2 = 1) (hg : g ∣ d) : (d / g) % 2 = 1 := by
  obtain ⟨q, hq⟩ := hg
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hp
    · subst h0; simp at hq; omega
    · exact hp
  rw [hq, Nat.mul_div_cancel_left q hgpos]
  rw [hq] at hd
  rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
  · have : (g * q) % 2 = 0 := by rw [Nat.mul_mod, hq0]; simp
    omega
  · exact hq1

private theorem natAbs_two_mod (u : Int) : u.natAbs % 2 = (if u % 2 = 0 then 0 else 1) := by
  cases u with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have : (n : Int) % 2 = 0 := by omega
      simp [h0, this]
    · have : (n : Int) % 2 ≠ 0 := by omega
      simp [h1, this]
  | negSucc n =>
    simp only [Int.natAbs_negSucc]
    rcases Nat.mod_two_eq_zero_or_one (n + 1) with h0 | h1
    · have : (Int.negSucc n) % 2 = 0 := by omega
      simp [h0, this]
    · have : (Int.negSucc n) % 2 ≠ 0 := by omega
      simp [h1, this]

private theorem int_dvd_of_coprime_mul {a b : Nat} {u : Int} (hcop : Nat.Coprime a b)
    (hdvd : (a : Int) ∣ (b : Int) * u) : (a : Int) ∣ u := by
  have h1 : a ∣ ((b : Int) * u).natAbs := Int.ofNat_dvd_left.mp hdvd
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
  exact Int.ofNat_dvd_left.mpr (hcop.dvd_of_dvd_mul_left h1)

private theorem two_dvd_int_iff (u : Int) : (2 : Int) ∣ u ↔ u.natAbs % 2 = 0 := by
  have hm := natAbs_two_mod u
  constructor
  · intro ⟨q, hq⟩
    have h0 : u % 2 = 0 := by omega
    rw [hm]; simp [h0]
  · intro h0
    rw [hm] at h0
    split at h0
    · rename_i heq; exact Int.dvd_of_emod_eq_zero heq
    · omega

private theorem coprime_odd_two_pow {u k : Nat} (hu : u % 2 = 1) : Nat.Coprime u (2 ^ k) := by
  have h2 : Nat.Coprime u 2 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd u 2 ∣ u := Nat.gcd_dvd_left u 2
    have hd2 : Nat.gcd u 2 ∣ 2 := Nat.gcd_dvd_right u 2
    have hodd : Nat.gcd u 2 % 2 = 1 := odd_dvd_odd hu hd1
    have hle : Nat.gcd u 2 ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hpos : 0 < Nat.gcd u 2 := Nat.gcd_pos_of_pos_right u (by decide)
    omega
  exact h2.pow_right k

private theorem coprime_mul_eq_iff (a b c d : Nat)
    (hb : 0 < b) (hd : 0 < d) (hcb : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (hcross : a * d = c * b) : a = c ∧ b = d := by
  have hbd : b ∣ a * d := ⟨c, by rw [hcross, Nat.mul_comm]⟩
  have hdb : d ∣ c * b := ⟨a, by rw [← hcross, Nat.mul_comm]⟩
  have h1 : b ∣ d := hcb.symm.dvd_of_dvd_mul_left hbd
  have h2 : d ∣ b := hcd.symm.dvd_of_dvd_mul_left hdb
  have hbeq : b = d := Nat.dvd_antisymm h1 h2
  subst hbeq
  exact ⟨Nat.eq_of_mul_eq_mul_right hb hcross, rfl⟩

/-! ## 2. Canonical Domain `Q2` ($\mathbb{Q}[(2)] = \mathbb{Z}_{(2)}$) & Shortcut Map -/

/-- Canonical elements of `ℚ[(2)] = {u / d ∈ ℚ : d odd, d ≥ 1}` stored in lowest terms. -/
structure Q2 where
  num : Int
  den : Nat
  den_pos : 0 < den
  den_odd : den % 2 = 1
  cop : Nat.Coprime num.natAbs den
  deriving DecidableEq

theorem Q2.ext_fields {x y : Q2} (hn : x.num = y.num) (hd : x.den = y.den) : x = y := by
  cases x; cases y; simp only [Q2.mk.injEq]; exact ⟨hn, hd⟩

/-- Equality in `Q2` holds iff cross-products agree: `x.num * y.den = y.num * x.den`. -/
theorem Q2.eq_iff_cross (x y : Q2) :
    x = y ↔ x.num * (y.den : Int) = y.num * (x.den : Int) := by
  constructor
  · intro h; subst h; rfl
  · intro hcross
    have habs : x.num.natAbs * y.den = y.num.natAbs * x.den := by
      have h1 : (x.num * (y.den : Int)).natAbs = (y.num * (x.den : Int)).natAbs :=
        congrArg Int.natAbs hcross
      simpa [Int.natAbs_mul] using h1
    obtain ⟨_, hden_eq⟩ :=
      coprime_mul_eq_iff x.num.natAbs x.den y.num.natAbs y.den x.den_pos y.den_pos x.cop y.cop habs
    have hnum_eq : x.num = y.num := by
      have hyd : (y.den : Int) ≠ 0 := by have := y.den_pos; omega
      rw [hden_eq] at hcross
      exact Int.eq_of_mul_eq_mul_right hyd hcross
    exact Q2.ext_fields hnum_eq hden_eq

/-- Smart constructor reducing any fraction `u / d` (`0 < d`, `d % 2 = 1`) into `Q2`. -/
def Q2.mk' (u : Int) (d : Nat) (hd_pos : 0 < d) (hd_odd : d % 2 = 1) : Q2 :=
  let g := Nat.gcd u.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right u.natAbs hd_pos
  have hg_dvd_u : (g : Int) ∣ u := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left u.natAbs d)
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right u.natAbs d
  { num := u / (g : Int)
    den := d / g
    den_pos := Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd_d) hg_pos
    den_odd := div_odd_of_dvd hd_odd hg_dvd_d
    cop := by
      have hdiv_abs : (u / (g : Int)).natAbs = u.natAbs / g := by
        have h1 : (g : Int) * (u / (g : Int)) = u := Int.mul_ediv_cancel' hg_dvd_u
        have h2 : g * (u / (g : Int)).natAbs = u.natAbs := by
          simpa [Int.natAbs_mul] using congrArg Int.natAbs h1
        exact Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hg_pos) h2
      rw [hdiv_abs]
      exact Nat.coprime_div_gcd_div_gcd hg_pos }

theorem Q2.mk'_cross (u : Int) (d : Nat) (hd_pos : 0 < d) (hd_odd : d % 2 = 1) :
    (Q2.mk' u d hd_pos hd_odd).num * (d : Int) = u * ((Q2.mk' u d hd_pos hd_odd).den : Int) := by
  dsimp [Q2.mk']
  let g := Nat.gcd u.natAbs d
  have hg_dvd_u : (g : Int) ∣ u := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left u.natAbs d)
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right u.natAbs d
  have h1 : (g : Int) * (u / (g : Int)) = u := Int.mul_ediv_cancel' hg_dvd_u
  have h2 : (g : Int) * ((d / g : Nat) : Int) = (d : Int) := by
    have hn : g * (d / g) = d := Nat.mul_div_cancel' hg_dvd_d
    have hcast : ((g * (d / g) : Nat) : Int) = (d : Int) := congrArg Nat.cast hn
    simpa [Int.natCast_mul] using hcast
  calc
    (u / (g : Int)) * (d : Int) = (u / (g : Int)) * ((g : Int) * ((d / g : Nat) : Int)) := by rw [h2]
    _ = ((g : Int) * (u / (g : Int))) * ((d / g : Nat) : Int) := by
      rw [Int.mul_comm (g : Int) (u / (g : Int)), Int.mul_assoc]
    _ = u * ((d / g : Nat) : Int) := by rw [h1]

/-- Signed denominator constructor reducing `u / d` (`d ≠ 0`, `d.natAbs` odd) uniformly across signs. -/
def Q2.mkInt (u d : Int) (hd_nz : d ≠ 0) (hd_odd : d.natAbs % 2 = 1) : Q2 :=
  Q2.mk' (if 0 ≤ d then u else -u) d.natAbs (Int.natAbs_pos.mpr hd_nz) hd_odd

theorem Q2.mkInt_cross (u d : Int) (hd_nz : d ≠ 0) (hd_odd : d.natAbs % 2 = 1) :
    (Q2.mkInt u d hd_nz hd_odd).num * d = u * ((Q2.mkInt u d hd_nz hd_odd).den : Int) := by
  unfold Q2.mkInt
  have hc := Q2.mk'_cross (if 0 ≤ d then u else -u) d.natAbs (Int.natAbs_pos.mpr hd_nz) hd_odd
  by_cases hpos : 0 ≤ d
  · have hda : (d.natAbs : Int) = d := Int.natAbs_of_nonneg hpos
    simp only [hpos, ↓reduceIte] at hc ⊢
    rwa [hda] at hc
  · have hneg : d ≤ 0 := by omega
    have hda : (d.natAbs : Int) = -d := Int.ofNat_natAbs_of_nonpos hneg
    simp only [hpos, ↓reduceIte] at hc ⊢
    rw [hda, Int.mul_neg, Int.neg_mul] at hc
    exact Int.neg_inj.mp hc

theorem Q2.eq_mkInt_iff (x : Q2) (u d : Int) (hd_nz : d ≠ 0) (hd_odd : d.natAbs % 2 = 1) :
    x = Q2.mkInt u d hd_nz hd_odd ↔ x.num * d = u * (x.den : Int) := by
  rw [Q2.eq_iff_cross]
  let y := Q2.mkInt u d hd_nz hd_odd
  have hy := Q2.mkInt_cross u d hd_nz hd_odd
  have hyd : (y.den : Int) ≠ 0 := by have := y.den_pos; omega
  constructor
  · intro hxy
    have hmul : (x.num * d) * (y.den : Int) = (u * (x.den : Int)) * (y.den : Int) := by
      calc
        (x.num * d) * (y.den : Int) = (x.num * (y.den : Int)) * d := by
          rw [Int.mul_assoc, Int.mul_comm d, ← Int.mul_assoc]
        _ = (y.num * (x.den : Int)) * d := by rw [hxy]
        _ = (y.num * d) * (x.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (x.den : Int) d, ← Int.mul_assoc]
        _ = (u * (y.den : Int)) * (x.den : Int) := by rw [hy]
        _ = (u * (x.den : Int)) * (y.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
    exact Int.eq_of_mul_eq_mul_right hyd hmul
  · intro hxd
    have hmul : (x.num * (y.den : Int)) * d = (y.num * (x.den : Int)) * d := by
      calc
        (x.num * (y.den : Int)) * d = (x.num * d) * (y.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (y.den : Int) d, ← Int.mul_assoc]
        _ = (u * (x.den : Int)) * (y.den : Int) := by rw [hxd]
        _ = (u * (y.den : Int)) * (x.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (y.den : Int), ← Int.mul_assoc]
        _ = (y.num * d) * (x.den : Int) := by rw [← hy]
        _ = (y.num * (x.den : Int)) * d := by
          rw [Int.mul_assoc, Int.mul_comm d (x.den : Int), ← Int.mul_assoc]
    exact Int.eq_of_mul_eq_mul_right hd_nz hmul

/-- Canonical embedding of `ℤ` into `Q2`. -/
def Q2.ofInt (n : Int) : Q2 :=
  { num := n
    den := 1
    den_pos := by decide
    den_odd := by decide
    cop := Nat.coprime_one_right n.natAbs }

/-- Parity bit `b_0(x) = x mod 2` on `Q2` (`true` iff numerator is odd). -/
def parityBit (x : Q2) : Bool :=
  decide (x.num.natAbs % 2 = 1)

theorem parityBit_eq_of_cross (x : Q2) (u d : Int) (hd_odd : d.natAbs % 2 = 1)
    (hcross : x.num * d = u * (x.den : Int)) :
    parityBit x = decide (u.natAbs % 2 = 1) := by
  have habs : x.num.natAbs * d.natAbs = u.natAbs * x.den := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hcross
  have hmod : (x.num.natAbs * d.natAbs) % 2 = (u.natAbs * x.den) % 2 := congrArg (· % 2) habs
  have hL : (x.num.natAbs * d.natAbs) % 2 = x.num.natAbs % 2 := by
    rw [Nat.mul_mod, hd_odd, Nat.mul_one, Nat.mod_mod]
  have hR : (u.natAbs * x.den) % 2 = u.natAbs % 2 := by
    rw [Nat.mul_mod, x.den_odd, Nat.mul_one, Nat.mod_mod]
  rw [hL, hR] at hmod
  simp [parityBit, hmod]

theorem parityBit_mkInt (u d : Int) (hd_nz : d ≠ 0) (hd_odd : d.natAbs % 2 = 1) :
    parityBit (Q2.mkInt u d hd_nz hd_odd) = decide (u.natAbs % 2 = 1) :=
  parityBit_eq_of_cross (Q2.mkInt u d hd_nz hd_odd) u d hd_odd (Q2.mkInt_cross u d hd_nz hd_odd)

/-- The `3x + 1` shortcut map `T : Q2 → Q2`, `(3x + 1)/2` if odd numerator, `x/2` if even numerator. -/
def shortcutQ2 (x : Q2) : Q2 :=
  if parityBit x then
    Q2.mk' ((3 * x.num + (x.den : Int)) / 2) x.den x.den_pos x.den_odd
  else
    Q2.mk' (x.num / 2) x.den x.den_pos x.den_odd

theorem shortcutQ2_two_mul_cross (x : Q2) :
    (2 : Int) * (shortcutQ2 x).num * (x.den : Int) =
      (if parityBit x then 3 * x.num + (x.den : Int) else x.num) * ((shortcutQ2 x).den : Int) := by
  unfold shortcutQ2
  split
  · rename_i hodd
    have hxnum : x.num.natAbs % 2 = 1 := by simpa [parityBit] using hodd
    have hnum_odd : x.num % 2 = 1 := by
      have hm := natAbs_two_mod x.num; rw [hxnum] at hm; omega
    have hden_odd : (x.den : Int) % 2 = 1 := by have := x.den_odd; omega
    have heven : (2 : Int) ∣ (3 * x.num + (x.den : Int)) := by omega
    have hdiv : (2 : Int) * ((3 * x.num + (x.den : Int)) / 2) = 3 * x.num + (x.den : Int) :=
      Int.mul_ediv_cancel' heven
    have hc := Q2.mk'_cross ((3 * x.num + (x.den : Int)) / 2) x.den x.den_pos x.den_odd
    let sx := Q2.mk' ((3 * x.num + (x.den : Int)) / 2) x.den x.den_pos x.den_odd
    calc
      (2 : Int) * sx.num * (x.den : Int)
          = (2 : Int) * (sx.num * (x.den : Int)) := Int.mul_assoc 2 sx.num (x.den : Int)
      _ = (2 : Int) * (((3 * x.num + (x.den : Int)) / 2) * (sx.den : Int)) := by rw [hc]
      _ = ((2 : Int) * ((3 * x.num + (x.den : Int)) / 2)) * (sx.den : Int) :=
            (Int.mul_assoc 2 ((3 * x.num + (x.den : Int)) / 2) (sx.den : Int)).symm
      _ = (3 * x.num + (x.den : Int)) * (sx.den : Int) := by rw [hdiv]
  · rename_i heven_b
    have hxnum : x.num.natAbs % 2 = 0 := by
      simp only [parityBit, decide_eq_true_eq] at heven_b; omega
    have heven : (2 : Int) ∣ x.num := (two_dvd_int_iff x.num).mpr hxnum
    have hdiv : (2 : Int) * (x.num / 2) = x.num := Int.mul_ediv_cancel' heven
    have hc := Q2.mk'_cross (x.num / 2) x.den x.den_pos x.den_odd
    let sx := Q2.mk' (x.num / 2) x.den x.den_pos x.den_odd
    calc
      (2 : Int) * sx.num * (x.den : Int)
          = (2 : Int) * (sx.num * (x.den : Int)) := Int.mul_assoc 2 sx.num (x.den : Int)
      _ = (2 : Int) * ((x.num / 2) * (sx.den : Int)) := by rw [hc]
      _ = ((2 : Int) * (x.num / 2)) * (sx.den : Int) :=
            (Int.mul_assoc 2 (x.num / 2) (sx.den : Int)).symm
      _ = x.num * (sx.den : Int) := by rw [hdiv]

theorem shortcutQ2_eq_if_cross (x y : Q2)
    (hcross : (if parityBit x then 3 * x.num + (x.den : Int) else x.num) * (y.den : Int) =
      (2 : Int) * y.num * (x.den : Int)) :
    shortcutQ2 x = y := by
  rw [Q2.eq_iff_cross]
  have hsx := shortcutQ2_two_mul_cross x
  have h2xd_nz : (2 : Int) * (x.den : Int) ≠ 0 := by
    have := Int.natCast_pos.mpr x.den_pos; omega
  have hmul : ((shortcutQ2 x).num * (y.den : Int)) * ((2 : Int) * (x.den : Int)) =
      (y.num * ((shortcutQ2 x).den : Int)) * ((2 : Int) * (x.den : Int)) := by
    calc
      ((shortcutQ2 x).num * (y.den : Int)) * ((2 : Int) * (x.den : Int))
          = ((2 : Int) * (shortcutQ2 x).num * (x.den : Int)) * (y.den : Int) := by ac_nf
      _ = ((if parityBit x then 3 * x.num + (x.den : Int) else x.num) * ((shortcutQ2 x).den : Int)) * (y.den : Int) := by rw [hsx]
      _ = ((if parityBit x then 3 * x.num + (x.den : Int) else x.num) * (y.den : Int)) * ((shortcutQ2 x).den : Int) := by ac_nf
      _ = ((2 : Int) * y.num * (x.den : Int)) * ((shortcutQ2 x).den : Int) := by rw [hcross]
      _ = (y.num * ((shortcutQ2 x).den : Int)) * ((2 : Int) * (x.den : Int)) := by ac_nf
  exact Int.eq_of_mul_eq_mul_right h2xd_nz hmul

def iterShortcutQ2 : Nat → Q2 → Q2
  | 0, x => x
  | k + 1, x => iterShortcutQ2 k (shortcutQ2 x)

theorem iterShortcutQ2_add (m n : Nat) (x : Q2) :
    iterShortcutQ2 (m + n) x = iterShortcutQ2 m (iterShortcutQ2 n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hsp : m + (n + 1) = (m + n) + 1 := by omega
    rw [hsp]; exact ih (shortcutQ2 x)

theorem iterShortcutQ2_shift (k : Nat) (x : Q2) :
    iterShortcutQ2 (k + 1) x = shortcutQ2 (iterShortcutQ2 k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (shortcutQ2 x)

/-- Infinite parity sequence `b(x) : ℕ → Bool` on `Q2`. -/
def paritySeq (x : Q2) (k : Nat) : Bool :=
  parityBit (iterShortcutQ2 k x)

theorem paritySeq_succ (x : Q2) (k : Nat) :
    paritySeq (shortcutQ2 x) k = paritySeq x (k + 1) := rfl

theorem paritySeq_add (x : Q2) (m k : Nat) :
    paritySeq (iterShortcutQ2 m x) k = paritySeq x (m + k) := by
  induction m generalizing x with
  | zero => simp [iterShortcutQ2]
  | succ m ih =>
    have h1 : m + 1 + k = (m + k) + 1 := by omega
    rw [h1]; exact ih (shortcutQ2 x)

/-- First `k` parity bits `v_0, ..., v_{k-1}` generated by `x ∈ Q2`. -/
def parityPrefix : Nat → Q2 → List Bool
  | 0, _ => []
  | k + 1, x => parityBit x :: parityPrefix k (shortcutQ2 x)

theorem parityPrefix_length (k : Nat) (x : Q2) : (parityPrefix k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [parityPrefix, ih]

private theorem two_adic_step_id_false (xn yn xd yd sxn syn sxd syd : Int)
    (hsx : 2 * sxn * xd = xn * sxd) (hsy : 2 * syn * yd = yn * syd) :
    (xn * yd - yn * xd) * (sxd * syd) =
      (2 * (xd * yd)) * (sxn * syd - syn * sxd) := by
  have h1 : (xn * yd) * (sxd * syd) = (xn * sxd) * (yd * syd) := by ac_nf
  have h2 : (yn * xd) * (sxd * syd) = (yn * syd) * (xd * sxd) := by ac_nf
  have h3 : (2 * (xd * yd)) * (sxn * syd) = (2 * sxn * xd) * (yd * syd) := by ac_nf
  have h4 : (2 * (xd * yd)) * (syn * sxd) = (2 * syn * yd) * (xd * sxd) := by ac_nf
  rw [Int.sub_mul, Int.mul_sub, h1, h2, h3, h4, hsx, hsy]

private theorem two_adic_step_id_true (xn yn xd yd sxn syn sxd syd : Int)
    (hsx : 2 * sxn * xd = (3 * xn + xd) * sxd)
    (hsy : 2 * syn * yd = (3 * yn + yd) * syd) :
    3 * (xn * yd - yn * xd) * (sxd * syd) =
      (2 * (xd * yd)) * (sxn * syd - syn * sxd) := by
  have h1 : (3 * xn + xd) * sxd * (yd * syd) = (2 * sxn * xd) * (yd * syd) := by rw [← hsx]
  have h2 : (3 * yn + yd) * syd * (xd * sxd) = (2 * syn * yd) * (xd * sxd) := by rw [← hsy]
  have h3xy : 3 * (xn * yd - yn * xd) * (sxd * syd) =
      (3 * xn + xd) * sxd * (yd * syd) - (3 * yn + yd) * syd * (xd * sxd) := by
    rw [Int.mul_sub 3, Int.sub_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have ha : xd * sxd * (yd * syd) = yd * syd * (xd * sxd) := by ac_nf
    have hb : 3 * xn * sxd * (yd * syd) = 3 * (xn * yd) * (sxd * syd) := by ac_nf
    have hc : 3 * yn * syd * (xd * sxd) = 3 * (yn * xd) * (sxd * syd) := by ac_nf
    rw [ha, hb, hc]; omega
  have hr1 : (2 * (xd * yd)) * (sxn * syd) = (2 * sxn * xd) * (yd * syd) := by ac_nf
  have hr2 : (2 * (xd * yd)) * (syn * sxd) = (2 * syn * yd) * (xd * sxd) := by ac_nf
  rw [h3xy, h1, h2, Int.mul_sub, hr1, hr2]

theorem shortcutQ2_two_adic_diff :
    ∀ k (x y : Q2),
      (∀ j < k, paritySeq x j = paritySeq y j) →
      ((2 ^ k : Nat) : Int) ∣ (x.num * (y.den : Int) - y.num * (x.den : Int)) := by
  intro k
  induction k with
  | zero => intro x y _; simp
  | succ k ih =>
    intro x y hagree
    have h0 : parityBit x = parityBit y := hagree 0 (Nat.zero_lt_succ k)
    have htail : ∀ j < k, paritySeq (shortcutQ2 x) j = paritySeq (shortcutQ2 y) j :=
      fun j hj => hagree (j + 1) (Nat.succ_lt_succ hj)
    obtain ⟨q, hq⟩ := ih (shortcutQ2 x) (shortcutQ2 y) htail
    have hsx := shortcutQ2_two_mul_cross x
    have hsy := shortcutQ2_two_mul_cross y
    rw [h0] at hsx
    let sx := shortcutQ2 x
    let sy := shortcutQ2 y
    have hmul_odd1 : (sx.den * sy.den) % 2 = 1 := by
      rw [Nat.mul_mod, sx.den_odd, sy.den_odd]
    have hmul_odd3 : (3 * (sx.den * sy.den)) % 2 = 1 := by
      rw [Nat.mul_mod, hmul_odd1]
    have h2pow_succ : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
      rw [Nat.pow_succ, Int.natCast_mul, Int.mul_comm]; rfl
    have hdiv_nat : ∀ (c : Nat), c % 2 = 1 →
        (c : Int) * (x.num * (y.den : Int) - y.num * (x.den : Int)) =
          (2 * ((x.den : Int) * (y.den : Int))) * (sx.num * (sy.den : Int) - sy.num * (sx.den : Int)) →
        ((2 ^ (k + 1) : Nat) : Int) ∣ (x.num * (y.den : Int) - y.num * (x.den : Int)) := by
      intro c hc_odd heq
      rw [hq] at heq
      have hdiv2k1 : ((2 ^ (k + 1) : Nat) : Int) ∣
          (c : Int) * (x.num * (y.den : Int) - y.num * (x.den : Int)) := by
        refine ⟨((x.den : Int) * (y.den : Int)) * q, ?_⟩
        rw [heq, h2pow_succ]; ac_nf
      exact int_dvd_of_coprime_mul (coprime_odd_two_pow hc_odd).symm hdiv2k1
    cases hpy : parityBit y
    · rw [hpy] at hsx hsy
      simp only [Bool.false_eq_true, ↓reduceIte] at hsx hsy
      refine hdiv_nat (sx.den * sy.den) hmul_odd1 ?_
      have hid := two_adic_step_id_false x.num y.num x.den y.den sx.num sy.num sx.den sy.den hsx hsy
      rw [Int.natCast_mul, Int.mul_comm ((sx.den : Int) * (sy.den : Int))]
      exact hid
    · rw [hpy] at hsx hsy
      simp only [↓reduceIte] at hsx hsy
      refine hdiv_nat (3 * (sx.den * sy.den)) hmul_odd3 ?_
      have hid := two_adic_step_id_true x.num y.num x.den y.den sx.num sy.num sx.den sy.den hsx hsy
      have h3c : ((3 * (sx.den * sy.den) : Nat) : Int) = 3 * ((sx.den : Int) * (sy.den : Int)) := by
        rw [Int.natCast_mul, Int.natCast_mul]; rfl
      rw [h3c, Int.mul_assoc 3 ((sx.den : Int) * (sy.den : Int)),
          Int.mul_comm ((sx.den : Int) * (sy.den : Int)) (x.num * (y.den : Int) - y.num * (x.den : Int)),
          ← Int.mul_assoc 3]
      exact hid

private theorem self_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- **Global Injectivity of `paritySeq` on `ℚ[(2)]` (Lagarias 1990, Section 2, p. 38):**
    Distinct rational numbers in `ℚ[(2)]` have distinct infinite parity sequences. -/
theorem paritySeq_injective (x y : Q2) (h : ∀ k, paritySeq x k = paritySeq y k) : x = y := by
  rw [Q2.eq_iff_cross]
  let Δ := x.num * (y.den : Int) - y.num * (x.den : Int)
  apply Classical.byContradiction
  intro hne
  have hzero : Δ ≠ 0 := by omega
  have habs_pos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hzero
  have hdvd := shortcutQ2_two_adic_diff Δ.natAbs x y (fun j _ => h j)
  have hnat : 2 ^ Δ.natAbs ∣ Δ.natAbs := Int.ofNat_dvd_left.mp hdvd
  have hle : 2 ^ Δ.natAbs ≤ Δ.natAbs := Nat.le_of_dvd habs_pos hnat
  have hlt : Δ.natAbs < 2 ^ Δ.natAbs := self_lt_two_pow Δ.natAbs
  omega

/-! ## 3. Parity Words, Lagarias Cycle Formula (Theorem 2.1), & Primitivity Bijection -/

def wordOddCount : List Bool → Nat
  | [] => 0
  | false :: bs => wordOddCount bs
  | true :: bs => wordOddCount bs + 1

/-- Lagarias numerator `N(v) = ∑_{j=0}^{n-1} v_j 2^j 3^{v_{j+1}+...+v_{n-1}}` (Eq. (2.7b)). -/
def lagariasN : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * lagariasN bs
  | true :: bs => 3 ^ wordOddCount bs + 2 * lagariasN bs

/-- Lagarias denominator `D(v) = 2^{|v|} - 3^{|v|_1}` (Eq. (2.7a)). -/
def lagariasD (v : List Bool) : Int :=
  ((2 ^ v.length : Nat) : Int) - ((3 ^ wordOddCount v : Nat) : Int)

theorem lagariasD_odd {v : List Bool} (hv : 1 ≤ v.length) : (lagariasD v).natAbs % 2 = 1 := by
  unfold lagariasD
  have h2 := two_pow_mod_two hv
  have h3 := three_pow_mod_two (wordOddCount v)
  have h2i : ((2 ^ v.length : Nat) : Int) % 2 = 0 := by omega
  have h3i : ((3 ^ wordOddCount v : Nat) : Int) % 2 = 1 := by omega
  have hm : (((2 ^ v.length : Nat) : Int) - ((3 ^ wordOddCount v : Nat) : Int)) % 2 = 1 := by omega
  have hna := natAbs_two_mod (((2 ^ v.length : Nat) : Int) - ((3 ^ wordOddCount v : Nat) : Int))
  rw [hm] at hna
  simpa using hna

theorem lagariasD_ne_zero {v : List Bool} (hv : 1 ≤ v.length) : lagariasD v ≠ 0 := by
  intro h0
  have hodd := lagariasD_odd hv
  rw [h0] at hodd
  simp at hodd

/-- Cyclic left rotation `σ_k(v)` of a parity word `v`. -/
def rotateWord : Nat → List Bool → List Bool
  | 0, v => v
  | _ + 1, [] => []
  | k + 1, b :: bs => rotateWord k (bs ++ [b])

theorem rotateWord_length (k : Nat) (v : List Bool) : (rotateWord k v).length = v.length := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    cases v with
    | nil => rfl
    | cons b bs =>
      simpa [rotateWord, List.length_append] using ih (bs ++ [b])

theorem wordOddCount_append (u v : List Bool) :
    wordOddCount (u ++ v) = wordOddCount u + wordOddCount v := by
  induction u with
  | nil => simp [wordOddCount]
  | cons b bs ih =>
    cases b <;> simp [wordOddCount, ih] <;> omega

theorem wordOddCount_rotateWord (k : Nat) (v : List Bool) :
    wordOddCount (rotateWord k v) = wordOddCount v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    cases v with
    | nil => rfl
    | cons b bs =>
      rw [rotateWord, ih, wordOddCount_append]
      cases b <;> simp [wordOddCount] <;> omega

theorem rotateWord_add (a b : Nat) (v : List Bool) :
    rotateWord (a + b) v = rotateWord a (rotateWord b v) := by
  induction b generalizing v with
  | zero => simp [rotateWord]
  | succ b ih =>
    cases v with
    | nil =>
      have h0 : rotateWord a [] = [] := by cases a <;> rfl
      simp [rotateWord, h0]
    | cons x xs =>
      have hsp : a + (b + 1) = (a + b) + 1 := by omega
      rw [hsp, rotateWord, rotateWord]
      exact ih (xs ++ [x])

private theorem rotateWord_length_self_aux :
    ∀ n (u w : List Bool), u.length = n → rotateWord n (u ++ w) = w ++ u := by
  intro n
  induction n with
  | zero =>
    intro u w hu
    cases u with
    | nil => simp [rotateWord]
    | cons _ _ => simp at hu
  | succ n ih =>
    intro u w hu
    cases u with
    | nil => simp at hu
    | cons b bs =>
      have hbs : bs.length = n := by simp at hu; omega
      have h1 : (b :: bs) ++ w = b :: (bs ++ w) := rfl
      rw [h1, rotateWord]
      have h2 : (bs ++ w) ++ [b] = bs ++ (w ++ [b]) := List.append_assoc bs w [b]
      rw [h2, ih bs (w ++ [b]) hbs]
      simp [List.append_assoc]

theorem rotateWord_length_self (v : List Bool) : rotateWord v.length v = v := by
  have h := rotateWord_length_self_aux v.length v [] rfl
  simpa using h

theorem lagariasN_append (u v : List Bool) :
    lagariasN (u ++ v) = 3 ^ wordOddCount v * lagariasN u + 2 ^ u.length * lagariasN v := by
  induction u with
  | nil => simp [lagariasN]
  | cons b bs ih =>
    cases b
    · simp only [List.cons_append, lagariasN, List.length_cons, ih]
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_left_comm 2 (3 ^ wordOddCount v) (lagariasN bs),
          Nat.mul_comm (2 ^ bs.length) 2, Nat.mul_assoc 2 (2 ^ bs.length) (lagariasN v)]
    · simp only [List.cons_append, lagariasN, List.length_cons, wordOddCount_append, ih]
      rw [Nat.pow_add, Nat.pow_succ 2 bs.length, Nat.mul_add, Nat.mul_add]
      have h3 : 3 ^ wordOddCount v * 3 ^ wordOddCount bs =
          3 ^ wordOddCount bs * 3 ^ wordOddCount v := Nat.mul_comm _ _
      have h2a : 3 ^ wordOddCount v * (2 * lagariasN bs) =
          2 * (3 ^ wordOddCount v * lagariasN bs) := Nat.mul_left_comm _ _ _
      have h2b : (2 ^ bs.length * 2) * lagariasN v =
          2 * (2 ^ bs.length * lagariasN v) := by
        rw [Nat.mul_comm (2 ^ bs.length) 2, Nat.mul_assoc]
      rw [h3, h2a, h2b]; omega

/-- Lagarias rational cycle point `x(v) = N(v) / (2^{|v|} - 3^{|v|_1}) ∈ Q2` (Eq. (2.1)). -/
def lagariasPoint (v : List Bool) (hv : 1 ≤ v.length) : Q2 :=
  Q2.mkInt (lagariasN v : Int) (lagariasD v) (lagariasD_ne_zero hv) (lagariasD_odd hv)

theorem lagariasPoint_rotate_step (b : Bool) (bs : List Bool) :
    shortcutQ2 (lagariasPoint (b :: bs) (by simp)) =
      lagariasPoint (bs ++ [b]) (by simp [List.length_append]) := by
  have hv1 : 1 ≤ (b :: bs).length := by simp
  have hv2 : 1 ≤ (bs ++ [b]).length := by simp [List.length_append]
  have hlen : (bs ++ [b]).length = (b :: bs).length := by simp [List.length_append]
  have hodd : wordOddCount (bs ++ [b]) = wordOddCount (b :: bs) := by
    rw [wordOddCount_append]; cases b <;> simp [wordOddCount] <;> omega
  have hD_eq : lagariasD (bs ++ [b]) = lagariasD (b :: bs) := by
    simp only [lagariasD, hlen, hodd]
  apply shortcutQ2_eq_if_cross
  let x := lagariasPoint (b :: bs) hv1
  let y := lagariasPoint (bs ++ [b]) hv2
  have hx := Q2.mkInt_cross (lagariasN (b :: bs) : Int) (lagariasD (b :: bs))
    (lagariasD_ne_zero hv1) (lagariasD_odd hv1)
  have hy := Q2.mkInt_cross (lagariasN (bs ++ [b]) : Int) (lagariasD (bs ++ [b]))
    (lagariasD_ne_zero hv2) (lagariasD_odd hv2)
  change x.num * lagariasD (b :: bs) = (lagariasN (b :: bs) : Int) * (x.den : Int) at hx
  change y.num * lagariasD (bs ++ [b]) = (lagariasN (bs ++ [b]) : Int) * (y.den : Int) at hy
  rw [hD_eq] at hy
  have hp : parityBit x = b := by
    have hpb := parityBit_mkInt (lagariasN (b :: bs) : Int) (lagariasD (b :: bs))
      (lagariasD_ne_zero hv1) (lagariasD_odd hv1)
    change parityBit x = decide ((lagariasN (b :: bs) : Int).natAbs % 2 = 1) at hpb
    rw [Int.natAbs_natCast] at hpb
    cases b
    · simp only [lagariasN] at hpb
      have hm : (2 * lagariasN bs) % 2 = 0 := by omega
      simpa [hm] using hpb
    · simp only [lagariasN] at hpb
      have h3m := three_pow_mod_two (wordOddCount bs)
      have hm : (3 ^ wordOddCount bs + 2 * lagariasN bs) % 2 = 1 := by omega
      simpa [hm] using hpb
  rw [hp]
  have hD_nz : lagariasD (b :: bs) ≠ 0 := lagariasD_ne_zero hv1
  have hmul_D : (if b = true then 3 * x.num + (x.den : Int) else x.num) * (y.den : Int) * lagariasD (b :: bs) =
      ((2 : Int) * y.num * (x.den : Int)) * lagariasD (b :: bs) := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hN : lagariasN (bs ++ [false]) = lagariasN bs := by
        rw [lagariasN_append]; simp [wordOddCount, lagariasN]
      have hN0 : lagariasN (false :: bs) = 2 * lagariasN bs := rfl
      calc
        (x.num * (y.den : Int)) * lagariasD (false :: bs)
            = (x.num * lagariasD (false :: bs)) * (y.den : Int) := by ac_nf
        _ = ((lagariasN (false :: bs) : Int) * (x.den : Int)) * (y.den : Int) := by rw [hx]
        _ = (2 * (lagariasN bs : Int)) * (x.den : Int) * (y.den : Int) := by
          rw [hN0, Int.natCast_mul]; rfl
        _ = 2 * ((lagariasN (bs ++ [false]) : Int) * (y.den : Int)) * (x.den : Int) := by
          rw [hN]; ac_nf
        _ = 2 * (y.num * lagariasD (false :: bs)) * (x.den : Int) := by rw [← hy]
        _ = ((2 : Int) * y.num * (x.den : Int)) * lagariasD (false :: bs) := by ac_nf
    · simp only [↓reduceIte]
      have hN_app : lagariasN (bs ++ [true]) = 3 * lagariasN bs + 2 ^ bs.length := by
        rw [lagariasN_append]; simp [wordOddCount, lagariasN]
      have hN1 : lagariasN (true :: bs) = 3 ^ wordOddCount bs + 2 * lagariasN bs := rfl
      have hD1 : lagariasD (true :: bs) = ((2 ^ (bs.length + 1) : Nat) : Int) - ((3 ^ (wordOddCount bs + 1) : Nat) : Int) := by
        simp [lagariasD, wordOddCount]
      have hkey : 3 * (lagariasN (true :: bs) : Int) + lagariasD (true :: bs) =
          2 * (lagariasN (bs ++ [true]) : Int) := by
        rw [hN1, hN_app, hD1]
        have h3s : 3 ^ (wordOddCount bs + 1) = 3 ^ wordOddCount bs * 3 := Nat.pow_succ _ _
        have h2s : 2 ^ (bs.length + 1) = 2 ^ bs.length * 2 := Nat.pow_succ _ _
        rw [h3s, h2s]
        omega
      calc
        ((3 * x.num + (x.den : Int)) * (y.den : Int)) * lagariasD (true :: bs)
            = (3 * (x.num * lagariasD (true :: bs)) + (x.den : Int) * lagariasD (true :: bs)) * (y.den : Int) := by
              rw [Int.add_mul, Int.add_mul, Int.add_mul]
              congr 1 <;> ac_nf
        _ = (3 * ((lagariasN (true :: bs) : Int) * (x.den : Int)) + (x.den : Int) * lagariasD (true :: bs)) * (y.den : Int) := by
              rw [hx]
        _ = (3 * (lagariasN (true :: bs) : Int) + lagariasD (true :: bs)) * (x.den : Int) * (y.den : Int) := by
              rw [Int.add_mul, Int.add_mul, Int.add_mul]
              congr 1 <;> ac_nf
        _ = (2 * (lagariasN (bs ++ [true]) : Int)) * (x.den : Int) * (y.den : Int) := by rw [hkey]
        _ = 2 * ((lagariasN (bs ++ [true]) : Int) * (y.den : Int)) * (x.den : Int) := by ac_nf
        _ = 2 * (y.num * lagariasD (true :: bs)) * (x.den : Int) := by rw [← hy]
        _ = ((2 : Int) * y.num * (x.den : Int)) * lagariasD (true :: bs) := by ac_nf
  exact Int.eq_of_mul_eq_mul_right hD_nz hmul_D

theorem iterShortcutQ2_lagariasPoint (k : Nat) (v : List Bool) (hv : 1 ≤ v.length) :
    iterShortcutQ2 k (lagariasPoint v hv) =
      lagariasPoint (rotateWord k v) (by rw [rotateWord_length]; exact hv) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    cases v with
    | nil => simp at hv
    | cons b bs =>
      simp only [iterShortcutQ2, lagariasPoint_rotate_step]
      exact ih (bs ++ [b]) (by simp [List.length_append])

theorem parityPrefix_rotateWord (k : Nat) (v : List Bool) (_hv : 1 ≤ v.length) :
    ∀ m, m ≤ v.length →
      ∀ (w : List Bool) (hw : 1 ≤ w.length), w = rotateWord k v →
      parityPrefix m (lagariasPoint w hw) = w.take m := by
  intro m
  induction m generalizing k with
  | zero => intro _ w _ _; rfl
  | succ m ih =>
    intro hm w hw hrot
    cases w with
    | nil => simp at hw
    | cons b bs =>
      have hp : parityBit (lagariasPoint (b :: bs) (by simp)) = b := by
        have hpb := parityBit_mkInt (lagariasN (b :: bs) : Int) (lagariasD (b :: bs))
          (lagariasD_ne_zero (by simp)) (lagariasD_odd (by simp))
        rw [Int.natAbs_natCast] at hpb
        cases b
        · have hm2 : (lagariasN (false :: bs)) % 2 = 0 := by simp [lagariasN]
          simpa [lagariasPoint, hm2] using hpb
        · have h3m := three_pow_mod_two (wordOddCount bs)
          have hm2 : (lagariasN (true :: bs)) % 2 = 1 := by simp [lagariasN]; omega
          simpa [lagariasPoint, hm2] using hpb
      have hsc : shortcutQ2 (lagariasPoint (b :: bs) hw) =
          lagariasPoint (bs ++ [b]) (by simp [List.length_append]) :=
        lagariasPoint_rotate_step b bs
      have hrot_succ : bs ++ [b] = rotateWord (k + 1) v := by
        have : rotateWord (k + 1) v = rotateWord 1 (rotateWord k v) := by
          rw [Nat.add_comm]; exact rotateWord_add 1 k v
        rw [this, ← hrot]; rfl
      have ih_res := ih (k + 1) (by omega) (bs ++ [b]) (by simp [List.length_append]) hrot_succ
      have hlen_bs : bs.length + 1 = v.length := by
        have := rotateWord_length k v; rw [← hrot] at this; simp at this; exact this
      have hrot_tail : (bs ++ [b]).take m = bs.take m :=
        List.take_append_of_le_length (by omega)
      simp only [parityPrefix, hp, hsc, ih_res, hrot_tail]
      rfl

private theorem list_head_eq_of_take_one (a : Bool) (l : List Bool) (hl : l ≠ [])
    (h : [a] = l.take 1) : a = l.head hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b bs =>
    simp [List.take] at h
    exact h

theorem paritySeq_lagariasPoint (v : List Bool) (hv : 1 ≤ v.length) (k : Nat) :
    paritySeq (lagariasPoint v hv) k =
      ((rotateWord k v).head (by have h := rotateWord_length k v; intro h0; rw [h0] at h; simp at h; omega)) := by
  have hk := iterShortcutQ2_lagariasPoint k v hv
  unfold paritySeq
  rw [hk]
  have hrot1 : 1 ≤ (rotateWord k v).length := by rw [rotateWord_length]; exact hv
  have hp := parityPrefix_rotateWord k v hv 1 hv (rotateWord k v) hrot1 rfl
  exact list_head_eq_of_take_one _ _ (by have h := rotateWord_length k v; intro h0; rw [h0] at h; simp at h; omega) hp

/-- **Theorem 2.1 (Lagarias 1990, p. 36):** Every binary parity vector `v` (`1 ≤ v.length`)
    determines a unique `v.length`-periodic point `x(v) ∈ Q2` with parity prefix `v`, given explicitly
    by `lagariasPoint v hv`. -/
theorem lagarias_theorem_2_1_unique_cycle (v : List Bool) (hv : 1 ≤ v.length) :
    iterShortcutQ2 v.length (lagariasPoint v hv) = lagariasPoint v hv ∧
    parityPrefix v.length (lagariasPoint v hv) = v ∧
    (∀ y : Q2, iterShortcutQ2 v.length y = y → parityPrefix v.length y = v → y = lagariasPoint v hv) := by
  have hper : iterShortcutQ2 v.length (lagariasPoint v hv) = lagariasPoint v hv := by
    rw [iterShortcutQ2_lagariasPoint]
    congr 1
    exact rotateWord_length_self v
  have hpref : parityPrefix v.length (lagariasPoint v hv) = v := by
    have h0 := parityPrefix_rotateWord 0 v hv v.length (Nat.le_refl _) v hv rfl
    simpa using h0
  refine ⟨hper, hpref, ?_⟩
  intro y hy_per hy_pref
  apply paritySeq_injective
  have hx_per : iterShortcutQ2 v.length (lagariasPoint v hv) = lagariasPoint v hv := hper
  have hpref_agree : ∀ j < v.length, paritySeq y j = paritySeq (lagariasPoint v hv) j := by
    have haux : ∀ m (a b : Q2), parityPrefix m a = parityPrefix m b →
        ∀ j < m, paritySeq a j = paritySeq b j := by
      intro m
      induction m with
      | zero => intro _ _ _ j hj; omega
      | succ m ihm =>
        intro a b hab j hj
        simp only [parityPrefix, List.cons.injEq] at hab
        cases j with
        | zero => exact hab.1
        | succ j =>
          exact ihm (shortcutQ2 a) (shortcutQ2 b) hab.2 j (Nat.lt_of_succ_lt_succ hj)
    exact haux v.length y (lagariasPoint v hv) (hy_pref.trans hpref.symm)
  intro k
  have hmod_y : ∀ q r (z : Q2), iterShortcutQ2 v.length z = z →
      paritySeq z (q * v.length + r) = paritySeq z r := by
    intro q
    induction q with
    | zero => intro r z _; simp
    | succ q ihq =>
      intro r z hz
      have hsp : (q + 1) * v.length + r = v.length + (q * v.length + r) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hsp, ← paritySeq_add z v.length (q * v.length + r), hz]
      exact ihq r z hz
  have hdiv := Nat.div_add_mod k v.length
  have h1 := hmod_y (k / v.length) (k % v.length) y hy_per
  have h2 := hmod_y (k / v.length) (k % v.length) (lagariasPoint v hv) hx_per
  have hk1 : k / v.length * v.length + k % v.length = k := by
    rw [Nat.mul_comm]; exact hdiv
  rw [hk1] at h1 h2
  rw [h1, h2]
  exact hpref_agree (k % v.length) (Nat.mod_lt k hv)

/-- Irreducibility (primitivity) of a nonempty cyclic binary word `v`: all proper rotations differ from `v`. -/
def isIrreducibleWord (v : List Bool) : Prop :=
  1 ≤ v.length ∧ ∀ k, 0 < k → k < v.length → rotateWord k v ≠ v

def isIrreducibleWordBool (v : List Bool) : Bool :=
  decide (1 ≤ v.length) && ((List.range v.length).all fun k => decide (k = 0) || (rotateWord k v != v))

theorem isIrreducibleWord_iff_bool (v : List Bool) :
    isIrreducibleWord v ↔ isIrreducibleWordBool v = true := by
  unfold isIrreducibleWord isIrreducibleWordBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hv, hrot⟩
    refine ⟨hv, fun k hk => ?_⟩
    by_cases hk0 : k = 0
    · left; exact hk0
    · right; exact hrot k (Nat.pos_of_ne_zero hk0) hk
  · rintro ⟨hv, hall⟩
    refine ⟨hv, fun k hk0 hklt => ?_⟩
    rcases hall k hklt with h0 | hne
    · omega
    · exact hne

instance (v : List Bool) : Decidable (isIrreducibleWord v) :=
  decidable_of_iff (isIrreducibleWordBool v = true) (isIrreducibleWord_iff_bool v).symm

/-- **Minimal Period ↔ Irreducible Word Bijection (Lagarias 1990, p. 38):**
    `lagariasPoint v hv` has minimal `shortcutQ2`-period `v.length` iff `v` is cyclic-irreducible,
    even when `gcd(N(v), D(v)) > 1`. -/
theorem lagarias_primitive_cycle_iff_irreducible (v : List Bool) (hv : 1 ≤ v.length) :
    (∀ k, 0 < k → k < v.length → iterShortcutQ2 k (lagariasPoint v hv) ≠ lagariasPoint v hv) ↔
      isIrreducibleWord v := by
  constructor
  · intro hmin
    refine ⟨hv, fun k hk0 hklt hrot => ?_⟩
    apply hmin k hk0 hklt
    rw [iterShortcutQ2_lagariasPoint]
    congr 1
  · rintro ⟨_, hirr⟩ k hk0 hklt heq
    apply hirr k hk0 hklt
    have hk_eq := (iterShortcutQ2_lagariasPoint k v hv).symm.trans heq
    have hpref := congrArg (parityPrefix v.length) hk_eq
    have h1 := parityPrefix_rotateWord k v hv v.length (Nat.le_refl _)
      (rotateWord k v) (by rw [rotateWord_length]; exact hv) rfl
    have h2 := parityPrefix_rotateWord 0 v hv v.length (Nat.le_refl _) v hv rfl
    have hrot_len : (rotateWord k v).take v.length = rotateWord k v :=
      List.take_of_length_le (by rw [rotateWord_length]; exact Nat.le_refl _)
    have hv_len : v.take v.length = v := List.take_of_length_le (Nat.le_refl _)
    rw [hrot_len] at h1
    rw [hv_len] at h2
    exact h1.symm.trans (hpref.trans h2)

/-- Table 2.2 witness (`lagarias1990` p. 39): `v = 110000` is an irreducible period-`6` rational cycle
    with `D(v) = 55` and reduced denominator `δ(v) = 11` (`gcd(N(v), D(v)) = 5 > 1`). -/
theorem lagarias_table2_2_cancellation_witness :
    let v : List Bool := [true, true, false, false, false, false]
    lagariasN v = 5 ∧
    lagariasD v = 55 ∧
    (lagariasPoint v (by decide)).num = 1 ∧
    (lagariasPoint v (by decide)).den = 11 ∧
    isIrreducibleWord v ∧
    iterShortcutQ2 6 (lagariasPoint v (by decide)) = lagariasPoint v (by decide) := by
  decide

/-! ## 4. Corollaries 2.1a & 2.1b: Decreasing `(2, 3)` Sums & Divergent Aperiodicity -/

/-- Decreasing `(2, 3)` sum `∑_{i=0}^{k-1} 2^{a_i} 3^i` stored from lowest `3`-power to highest. -/
def sumTwoThreePow : Nat → List Nat → Nat
  | _, [] => 0
  | idx, a :: rest => 2 ^ a * 3 ^ idx + sumTwoThreePow (idx + 1) rest

/-- Indicator parity word matching `N(w) = ∑ 2^{a_i} 3^i` with length `N` and `1`-positions given by `exps`. -/
def wordOfExponents (len : Nat) (exps : List Nat) : List Bool :=
  (List.range len).map (fun j => decide (j ∈ exps))

theorem lagarias_corollary_2_1a_counterexample_varying_k :
    sumTwoThreePow 0 [4, 0] = 19 ∧ sumTwoThreePow 0 [2, 1, 0] = 19 := by
  decide

private theorem sumTwoThreePow_append_singleton (xs : List Nat) (c idx : Nat) :
    sumTwoThreePow idx (xs ++ [c]) = sumTwoThreePow idx xs + 2 ^ c * 3 ^ (idx + xs.length) := by
  induction xs generalizing idx with
  | nil => simp [sumTwoThreePow]
  | cons x xs ih =>
    simp only [List.cons_append, sumTwoThreePow, List.length_cons, ih (idx + 1)]
    have hsp : idx + 1 + xs.length = idx + (xs.length + 1) := by omega
    rw [hsp, Nat.add_assoc]

private theorem two_pow_dvd_sumTwoThreePow (j : Nat) (xs : List Nat) (m : Nat)
    (hm : ∀ x ∈ xs, m ≤ x) : 2 ^ m ∣ sumTwoThreePow j xs := by
  induction xs generalizing j with
  | nil => simp [sumTwoThreePow]
  | cons x xs ih =>
    simp only [sumTwoThreePow]
    apply Nat.dvd_add
    · have hx : m ≤ x := hm x (by simp)
      have hsp : x = m + (x - m) := by omega
      refine ⟨2 ^ (x - m) * 3 ^ j, ?_⟩
      have hsub : x - m + m = x := by omega
      calc
        2 ^ x * 3 ^ j = 2 ^ (x - m + m) * 3 ^ j := by rw [hsub]
        _ = (2 ^ (x - m) * 2 ^ m) * 3 ^ j := by rw [Nat.pow_add]
        _ = 2 ^ m * (2 ^ (x - m) * 3 ^ j) := by ac_nf
    · exact ih (j + 1) (fun y hy => hm y (by simp [hy]))

private theorem not_two_pow_succ_dvd_two_pow_mul_three_pow (c e : Nat) :
    ¬ (2 ^ (c + 1) ∣ 2 ^ c * 3 ^ e) := by
  intro ⟨q, hq⟩
  have hc_pos : 0 < 2 ^ c := two_pow_pos c
  have h1 : 2 ^ c * 3 ^ e = 2 ^ c * (2 * q) := by
    calc
      2 ^ c * 3 ^ e = 2 ^ (c + 1) * q := hq
      _ = (2 ^ c * 2) * q := by rw [Nat.pow_succ]
      _ = 2 ^ c * (2 * q) := by rw [Nat.mul_assoc]
  have h3 := Nat.eq_of_mul_eq_mul_left hc_pos h1
  have hm := three_pow_mod_two e
  omega

private theorem sumInc_distinct :
    ∀ (cs ds : List Nat) (idx : Nat),
      cs.length = ds.length →
      cs.Pairwise (· < ·) →
      ds.Pairwise (· < ·) →
      sumTwoThreePow idx cs.reverse = sumTwoThreePow idx ds.reverse →
      cs = ds := by
  intro cs
  induction cs with
  | nil =>
    intro ds _ hlen _ _ _
    cases ds with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons c cr ih =>
    intro ds idx hlen hcs hds heq
    cases ds with
    | nil => simp at hlen
    | cons d dr =>
      have hc_tail : ∀ x ∈ cr, c < x := (List.pairwise_cons.mp hcs).1
      have hd_tail : ∀ y ∈ dr, d < y := (List.pairwise_cons.mp hds).1
      have hc_rev : ∀ x ∈ cr.reverse, c + 1 ≤ x := by
        intro x hx
        have := List.mem_reverse.mp hx
        exact hc_tail x this
      have hd_rev : ∀ y ∈ dr.reverse, d + 1 ≤ y := by
        intro y hy
        have := List.mem_reverse.mp hy
        exact hd_tail y this
      simp only [List.reverse_cons, sumTwoThreePow_append_singleton, List.length_reverse] at heq
      have hlen_tail : cr.length = dr.length := by simp at hlen; omega
      have hcd : c = d := by
        rcases Nat.lt_trichotomy c d with hlt | heqc | hgt
        · exfalso
          have hc1 : 2 ^ (c + 1) ∣ sumTwoThreePow idx cr.reverse :=
            two_pow_dvd_sumTwoThreePow idx cr.reverse (c + 1) hc_rev
          have hd1 : 2 ^ (c + 1) ∣ sumTwoThreePow idx dr.reverse :=
            two_pow_dvd_sumTwoThreePow idx dr.reverse (c + 1) (fun y hy => by have := hd_rev y hy; omega)
          have hd2 : 2 ^ (c + 1) ∣ 2 ^ d * 3 ^ (idx + dr.length) := by
            have hsp : (c + 1) + (d - (c + 1)) = d := by omega
            refine ⟨2 ^ (d - (c + 1)) * 3 ^ (idx + dr.length), ?_⟩
            calc
              2 ^ d * 3 ^ (idx + dr.length) = 2 ^ ((c + 1) + (d - (c + 1))) * 3 ^ (idx + dr.length) := by rw [hsp]
              _ = 2 ^ (c + 1) * (2 ^ (d - (c + 1)) * 3 ^ (idx + dr.length)) := by rw [Nat.pow_add, Nat.mul_assoc]
          have hrhs : 2 ^ (c + 1) ∣ sumTwoThreePow idx dr.reverse + 2 ^ d * 3 ^ (idx + dr.length) :=
            Nat.dvd_add hd1 hd2
          rw [← heq] at hrhs
          have hterm := (Nat.dvd_add_right hc1).mp hrhs
          exact not_two_pow_succ_dvd_two_pow_mul_three_pow c (idx + cr.length) hterm
        · exact heqc
        · exfalso
          have hd1 : 2 ^ (d + 1) ∣ sumTwoThreePow idx dr.reverse :=
            two_pow_dvd_sumTwoThreePow idx dr.reverse (d + 1) hd_rev
          have hc1 : 2 ^ (d + 1) ∣ sumTwoThreePow idx cr.reverse :=
            two_pow_dvd_sumTwoThreePow idx cr.reverse (d + 1) (fun x hx => by have := hc_rev x hx; omega)
          have hc2 : 2 ^ (d + 1) ∣ 2 ^ c * 3 ^ (idx + cr.length) := by
            have hsp : (d + 1) + (c - (d + 1)) = c := by omega
            refine ⟨2 ^ (c - (d + 1)) * 3 ^ (idx + cr.length), ?_⟩
            calc
              2 ^ c * 3 ^ (idx + cr.length) = 2 ^ ((d + 1) + (c - (d + 1))) * 3 ^ (idx + cr.length) := by rw [hsp]
              _ = 2 ^ (d + 1) * (2 ^ (c - (d + 1)) * 3 ^ (idx + cr.length)) := by rw [Nat.pow_add, Nat.mul_assoc]
          have hlhs : 2 ^ (d + 1) ∣ sumTwoThreePow idx cr.reverse + 2 ^ c * 3 ^ (idx + cr.length) :=
            Nat.dvd_add hc1 hc2
          rw [heq] at hlhs
          have hterm := (Nat.dvd_add_right hd1).mp hlhs
          exact not_two_pow_succ_dvd_two_pow_mul_three_pow d (idx + dr.length) hterm
      subst hcd
      rw [hlen_tail] at heq
      have hsum_eq : sumTwoThreePow idx cr.reverse = sumTwoThreePow idx dr.reverse := by omega
      have htail_eq := ih dr idx hlen_tail (List.pairwise_cons.mp hcs).2 (List.pairwise_cons.mp hds).2 hsum_eq
      subst htail_eq
      rfl

private theorem pairwise_gt_iff_reverse_lt (xs : List Nat) :
    xs.Pairwise (· > ·) → xs.reverse.Pairwise (· < ·) := by
  intro h
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hc := List.pairwise_cons.mp h
    rw [List.reverse_cons, List.pairwise_append]
    refine ⟨ih hc.2, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact hc.1 a (List.mem_reverse.mp ha)

/-- **Corollary 2.1a (Lagarias 1990, p. 37):** For fixed length `k`, strictly decreasing
    sums `∑_{i=0}^{k-1} 2^{a_i} 3^i` (`a_0 > a_1 > ... > a_{k-1}`) uniquely determine `(a_0, ..., a_{k-1})`. -/
theorem lagarias_corollary_2_1a_distinct_sums :
    ∀ (as bs : List Nat) (idx : Nat),
      as.length = bs.length →
      as.Pairwise (· > ·) →
      bs.Pairwise (· > ·) →
      sumTwoThreePow idx as = sumTwoThreePow idx bs →
      as = bs := by
  intro as bs idx hlen has hbs heq
  have h1 : as.reverse.length = bs.reverse.length := by simpa using hlen
  have h2 := pairwise_gt_iff_reverse_lt as has
  have h3 := pairwise_gt_iff_reverse_lt bs hbs
  have heq' : sumTwoThreePow idx as.reverse.reverse = sumTwoThreePow idx bs.reverse.reverse := by
    simpa using heq
  have hrev := sumInc_distinct as.reverse bs.reverse idx h1 h2 h3 heq'
  have hrev2 := congrArg List.reverse hrev
  simpa using hrev2

/-- An orbit `x₀ ∈ Q2` is divergent if its height `max(|num|, den)` is unbounded. -/
def isDivergentQ2 (x : Q2) : Prop :=
  ∀ B : Nat, ∃ k : Nat, B < (iterShortcutQ2 k x).num.natAbs ∨ B < (iterShortcutQ2 k x).den

/-- An infinite sequence `s : Nat → Bool` is eventually periodic if `∃ k₀ p ≥ 1, ∀ k ≥ k₀, s (k + p) = s k`. -/
def isEventuallyPeriodicSeq (s : Nat → Bool) : Prop :=
  ∃ k0 p : Nat, 1 ≤ p ∧ ∀ k ≥ k0, s (k + p) = s k

private def maxFin : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n + 1, f => Nat.max (f (n + 1)) (maxFin n f)

private theorem maxFin_le : ∀ n (f : Nat → Nat) j, j ≤ n → f j ≤ maxFin n f := by
  intro n
  induction n with
  | zero =>
    intro f j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact Nat.le_refl _
  | succ n ihn =>
    intro f j hj
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · exact Nat.le_trans (ihn f j (by omega)) (Nat.le_max_right _ _)
    · subst heq; exact Nat.le_max_left _ _

/-- **Corollary 2.1b (Lagarias 1990, p. 38):** Every divergent trajectory on `ℚ[(2)]` has an
    aperiodic (non-eventually-periodic) parity sequence. -/
theorem lagarias_corollary_2_1b_aperiodic_of_divergent (x : Q2) (hdiv : isDivergentQ2 x) :
    ¬ isEventuallyPeriodicSeq (paritySeq x) := by
  rintro ⟨k0, p, hp, hper⟩
  let y := iterShortcutQ2 k0 x
  let v := parityPrefix p y
  have hv_len : v.length = p := parityPrefix_length p y
  have hv_pos : 1 ≤ v.length := by rw [hv_len]; exact hp
  let z := lagariasPoint v hv_pos
  have hz_spec := lagarias_theorem_2_1_unique_cycle v hv_pos
  have hy_eq_z : y = z := by
    apply paritySeq_injective
    have hy_per_seq : ∀ m, paritySeq y (m + p) = paritySeq y m := by
      intro m
      have h1 : paritySeq y (m + p) = paritySeq x (k0 + (m + p)) := paritySeq_add x k0 (m + p)
      have h2 : paritySeq y m = paritySeq x (k0 + m) := paritySeq_add x k0 m
      rw [h1, h2]
      have hsp : k0 + (m + p) = (k0 + m) + p := by omega
      rw [hsp]
      exact hper (k0 + m) (by omega)
    have hpref_agree : ∀ j < p, paritySeq y j = paritySeq z j := by
      have haux : ∀ m (a b : Q2), parityPrefix m a = parityPrefix m b →
          ∀ j < m, paritySeq a j = paritySeq b j := by
        intro m
        induction m with
        | zero => intro _ _ _ j hj; omega
        | succ m ihm =>
          intro a b hab j hj
          simp only [parityPrefix, List.cons.injEq] at hab
          cases j with
          | zero => exact hab.1
          | succ j =>
            exact ihm (shortcutQ2 a) (shortcutQ2 b) hab.2 j (Nat.lt_of_succ_lt_succ hj)
      have hv_z : parityPrefix p z = v := by rw [← hv_len]; exact hz_spec.2.1
      exact haux p y z hv_z.symm
    have hmod_seq : ∀ (s : Nat → Bool), (∀ m, s (m + p) = s m) →
        ∀ q r, s (q * p + r) = s r := by
      intro s hs q
      induction q with
      | zero => intro r; simp
      | succ q ihq =>
        intro r
        have hsp : (q + 1) * p + r = (q * p + r) + p := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hsp, hs]
        exact ihq r
    have hz_per_seq : ∀ m, paritySeq z (m + p) = paritySeq z m := by
      intro m
      have hsp : m + p = p + m := by omega
      have hp1 : paritySeq z (p + m) = paritySeq (iterShortcutQ2 p z) m := (paritySeq_add z p m).symm
      have hp2 : iterShortcutQ2 p z = z := by rw [← hv_len]; exact hz_spec.1
      rw [hsp, hp1, hp2]
    intro k
    have h1 := hmod_seq (paritySeq y) hy_per_seq (k / p) (k % p)
    have h2 := hmod_seq (paritySeq z) hz_per_seq (k / p) (k % p)
    have hk : k / p * p + k % p = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k p
    rw [hk] at h1 h2
    rw [h1, h2]
    exact hpref_agree (k % p) (Nat.mod_lt k hp)
  have hbound : ∃ M : Nat, ∀ k : Nat,
      (iterShortcutQ2 k x).num.natAbs ≤ M ∧ (iterShortcutQ2 k x).den ≤ M := by
    let H (t : Nat) : Nat := Nat.max (iterShortcutQ2 t x).num.natAbs (iterShortcutQ2 t x).den
    refine ⟨maxFin (k0 + p) H, fun k => ?_⟩
    rcases Nat.lt_or_ge k k0 with hlt | hge
    · have hle := maxFin_le (k0 + p) H k (by omega)
      exact ⟨Nat.le_trans (Nat.le_max_left _ _) hle, Nat.le_trans (Nat.le_max_right _ _) hle⟩
    · have hred : ∀ q r, iterShortcutQ2 (k0 + (q * p + r)) x = iterShortcutQ2 (k0 + r) x := by
        intro q
        induction q with
        | zero => intro r; simp
        | succ q ihq =>
          intro r
          have hsp0 : k0 + ((q + 1) * p + r) = (q * p + r) + p + k0 := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hy_per : iterShortcutQ2 p y = y := by rw [hy_eq_z, ← hv_len]; exact hz_spec.1
          rw [hsp0, iterShortcutQ2_add, iterShortcutQ2_add]
          change iterShortcutQ2 (q * p + r) (iterShortcutQ2 p y) = iterShortcutQ2 (k0 + r) x
          rw [hy_per]
          have hsp1 : q * p + r + k0 = k0 + (q * p + r) := by omega
          have hback : iterShortcutQ2 (q * p + r) y = iterShortcutQ2 (q * p + r + k0) x :=
            (iterShortcutQ2_add (q * p + r) k0 x).symm
          rw [hback, hsp1]
          exact ihq r
      let d := k - k0
      have hkd : k = k0 + (d / p * p + d % p) := by
        have hm := Nat.div_add_mod d p
        rw [Nat.mul_comm p (d / p)] at hm; omega
      rw [hkd, hred (d / p) (d % p)]
      have hm_lt : d % p < p := Nat.mod_lt d hp
      have hle := maxFin_le (k0 + p) H (k0 + d % p) (by omega)
      exact ⟨Nat.le_trans (Nat.le_max_left _ _) hle, Nat.le_trans (Nat.le_max_right _ _) hle⟩
  obtain ⟨M, hM⟩ := hbound
  obtain ⟨k, hk⟩ := hdiv M
  have := hM k
  omega

/-! ## 5. Integer `T_k` Cycles, `Z(d, k)` Strata, & Theorems 3.4–3.5 -/

/-- The `3x + k` shortcut map `T_k` on `ℤ` (`k ≥ 1`, `gcd(k, 6) = 1`). -/
def shortcutTk (k : Nat) (n : Int) : Int :=
  if n % 2 = 0 then n / 2 else (3 * n + (k : Int)) / 2

def iterShortcutTk (k : Nat) : Nat → Int → Int
  | 0, n => n
  | t + 1, n => iterShortcutTk k t (shortcutTk k n)

/-- **Strata Invariance `Z(d, k)` (Lagarias 1990, Section 3, p. 40):**
    For any `k ≥ 1` coprime to `6` and `d ∣ k`, divisibility by `d` is invariant under `T_k`. -/
theorem lagarias_Z_d_k_invariant (k d : Nat) (hcop6 : Nat.Coprime k 6) (hd : d ∣ k) (n : Int) :
    (d : Int) ∣ n ↔ (d : Int) ∣ shortcutTk k n := by
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | hp
    · subst h0; obtain ⟨q, hq⟩ := hd; rw [Nat.zero_mul] at hq; subst hq; simp at hcop6
    · exact hp
  have hd_cop6 : Nat.Coprime d 6 := hcop6.coprime_dvd_left hd
  have hd_odd : d % 2 = 1 := by
    have h2 : Nat.Coprime d 2 := hd_cop6.coprime_dvd_right (by decide : 2 ∣ 6)
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
    · exfalso
      have hdvd2 : 2 ∣ Nat.gcd d 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_refl 2)
      rw [h2.gcd_eq_one] at hdvd2; omega
    · exact h1
  have hd_cop2 : Nat.Coprime d 2 := by simpa using (coprime_odd_two_pow (k := 1) hd_odd)
  have hd_cop3 : Nat.Coprime d 3 := hd_cop6.coprime_dvd_right (by decide : 3 ∣ 6)
  have hdk : (d : Int) ∣ (k : Int) := Int.ofNat_dvd.mpr hd
  unfold shortcutTk
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hpar | hpar
  · simp only [hpar, ↓reduceIte]
    have h2 : (2 : Int) * (n / 2) = n := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hpar)
    constructor
    · intro hdn
      have hmul : (d : Int) ∣ (2 : Int) * (n / 2) := by rw [h2]; exact hdn
      exact int_dvd_of_coprime_mul hd_cop2 hmul
    · intro hdq
      rcases hdq with ⟨m, hm⟩
      refine ⟨2 * m, ?_⟩
      rw [← h2, hm]
      ac_nf
  · have hne : n % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hmodk : (k : Int) % 2 = 1 := by
      have hk2 : Nat.Coprime k 2 := hcop6.coprime_dvd_right (by decide : 2 ∣ 6)
      have hk_odd : k % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
        · exfalso
          have : 2 ∣ Nat.gcd k 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_refl 2)
          rw [hk2.gcd_eq_one] at this; omega
        · exact h1
      omega
    have heven : (2 : Int) ∣ (3 * n + (k : Int)) := by omega
    have h2 : (2 : Int) * ((3 * n + (k : Int)) / 2) = 3 * n + (k : Int) :=
      Int.mul_ediv_cancel' heven
    constructor
    · intro hdn
      have h3n : (d : Int) ∣ 3 * n := by
        rcases hdn with ⟨m, hm⟩
        exact ⟨3 * m, by rw [hm]; ac_nf⟩
      have h3k : (d : Int) ∣ 3 * n + (k : Int) := Int.dvd_add h3n hdk
      rw [← h2] at h3k
      exact int_dvd_of_coprime_mul hd_cop2 h3k
    · intro hdq
      have h3k : (d : Int) ∣ 3 * n + (k : Int) := by
        rcases hdq with ⟨m, hm⟩
        refine ⟨2 * m, ?_⟩
        rw [← h2, hm]
        ac_nf
      have h3n : (d : Int) ∣ 3 * n := by
        have := Int.dvd_sub h3k hdk
        simpa using this
      exact int_dvd_of_coprime_mul hd_cop3 h3n

theorem lagariasPoint_den_coprime_six (v : List Bool) (hv : 1 ≤ v.length) :
    Nat.Coprime (lagariasPoint v hv).den 6 := by
  let x := lagariasPoint v hv
  have hodd : x.den % 2 = 1 := x.den_odd
  have hcop2 : Nat.Coprime x.den 2 := by simpa using (coprime_odd_two_pow (k := 1) hodd)
  have hnot3 : ¬ (3 ∣ x.den) := by
    by_cases hl : 1 ≤ wordOddCount v
    · intro hdvd3
      have hcross := Q2.mkInt_cross (lagariasN v : Int) (lagariasD v)
        (lagariasD_ne_zero hv) (lagariasD_odd hv)
      change x.num * lagariasD v = (lagariasN v : Int) * (x.den : Int) at hcross
      have h3D : ((3 : Nat) : Int) ∣ lagariasD v := by
        have habs : x.num.natAbs * (lagariasD v).natAbs = lagariasN v * x.den := by
          simpa [Int.natAbs_mul] using congrArg Int.natAbs hcross
        have hxd : x.den ∣ x.num.natAbs * (lagariasD v).natAbs := ⟨lagariasN v, by rw [habs, Nat.mul_comm]⟩
        have hdd : x.den ∣ (lagariasD v).natAbs := x.cop.symm.dvd_of_dvd_mul_left hxd
        exact Int.ofNat_dvd_left.mpr (Nat.dvd_trans hdvd3 hdd)
      have h3pow : ((3 : Nat) : Int) ∣ ((3 ^ wordOddCount v : Nat) : Int) := by
        let m := wordOddCount v - 1
        have hsp : wordOddCount v = m + 1 := by omega
        have hpow3 : 3 ^ wordOddCount v = 3 * 3 ^ m := by rw [hsp, Nat.pow_succ, Nat.mul_comm]
        exact Int.ofNat_dvd.mpr ⟨3 ^ m, hpow3⟩
      have h2pow : ((3 : Nat) : Int) ∣ ((2 ^ v.length : Nat) : Int) := by
        have : ((2 ^ v.length : Nat) : Int) = lagariasD v + ((3 ^ wordOddCount v : Nat) : Int) := by
          unfold lagariasD
          exact (Int.sub_add_cancel ((2 ^ v.length : Nat) : Int) ((3 ^ wordOddCount v : Nat) : Int)).symm
        rw [this]
        exact Int.dvd_add h3D h3pow
      have hnat2 : 3 ∣ 2 ^ v.length := Int.ofNat_dvd.mp h2pow
      have hcop23 : Nat.Coprime (2 ^ v.length) 3 := (by decide : Nat.Coprime 2 3).pow_left v.length
      have hgcd : 3 ∣ Nat.gcd 3 (2 ^ v.length) := Nat.dvd_gcd (Nat.dvd_refl 3) hnat2
      rw [hcop23.symm.gcd_eq_one] at hgcd
      omega
    · have hl0 : wordOddCount v = 0 := by omega
      have aux_n0 : ∀ u : List Bool, wordOddCount u = 0 → lagariasN u = 0 := by
        intro u hu
        induction u with
        | nil => rfl
        | cons b bs ih =>
          cases b
          · have hrec : lagariasN (false :: bs) = 2 * lagariasN bs := rfl
            have hbs : wordOddCount bs = 0 := hu
            rw [hrec, ih hbs]
          · simp [wordOddCount] at hu
      have hN0 : lagariasN v = 0 := aux_n0 v hl0
      have hzero : Q2.ofInt 0 = lagariasPoint v hv := by
        unfold lagariasPoint
        rw [Q2.eq_mkInt_iff]
        simp [Q2.ofInt, hN0]
      have hden1 : x.den = 1 := by
        change (lagariasPoint v hv).den = 1
        rw [← hzero]; rfl
      intro h3; rw [hden1] at h3; omega
  have hcop3 : Nat.Coprime x.den 3 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd x.den 3 ∣ x.den := Nat.gcd_dvd_left x.den 3
    have hd2 : Nat.gcd x.den 3 ∣ 3 := Nat.gcd_dvd_right x.den 3
    have hle : Nat.gcd x.den 3 ≤ 3 := Nat.le_of_dvd (by decide) hd2
    have hpos : 0 < Nat.gcd x.den 3 := Nat.gcd_pos_of_pos_right x.den (by decide)
    rcases (by omega : Nat.gcd x.den 3 = 1 ∨ Nat.gcd x.den 3 = 2 ∨ Nat.gcd x.den 3 = 3) with h1 | h2 | h3
    · exact h1
    · exfalso; have : 2 ∣ 3 := by rw [← h2]; exact hd2
      omega
    · exfalso; exact hnot3 (by rw [← h3]; exact hd1)
  have h23 : 2 * 3 = 6 := rfl
  rw [← h23]
  exact hcop2.mul_right hcop3

/-- Clearing denominators maps every rational cycle `x(v) = u / k` to a primitive integer `T_k` cycle! -/
theorem lagarias_rational_cycle_lifts_to_Tk (v : List Bool) (hv : 1 ≤ v.length) :
    let x := lagariasPoint v hv
    shortcutTk x.den x.num = (shortcutQ2 x).num ∧
    ((shortcutQ2 x).den = x.den) := by
  intro x
  have hden_odd : x.den % 2 = 1 := x.den_odd
  have hcop6 : Nat.Coprime x.den 6 := lagariasPoint_den_coprime_six v hv
  have hcop3 : Nat.Coprime x.den 3 := hcop6.coprime_dvd_right (by decide : 3 ∣ 6)
  have hcross := shortcutQ2_two_mul_cross x
  let y := shortcutQ2 x
  have hc_step : y.num = shortcutTk x.den x.num ∧ y.den = x.den := by
    unfold shortcutTk
    rcases (by omega : x.num % 2 = 0 ∨ x.num % 2 = 1) with hpar | hpar
    · have hp : parityBit x = false := by
        have hm := natAbs_two_mod x.num; simp [hpar] at hm; simp [parityBit, hm]
      simp only [hpar, ↓reduceIte]
      have hdiv2 : (2 : Int) * (x.num / 2) = x.num := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hpar)
      have hcop_div : Nat.Coprime (x.num / 2).natAbs x.den := by
        have habs : 2 * (x.num / 2).natAbs = x.num.natAbs := by
          simpa [Int.natAbs_mul] using congrArg Int.natAbs hdiv2
        exact x.cop.coprime_dvd_left ⟨2, by rw [Nat.mul_comm, habs]⟩
      have hyeq : y = Q2.mk (x.num / 2) x.den x.den_pos x.den_odd hcop_div := by
        rw [Q2.eq_iff_cross]
        dsimp
        rw [hp] at hcross
        simp only [Bool.false_eq_true, ↓reduceIte] at hcross
        have hmul : (y.num * (x.den : Int)) * 2 = ((x.num / 2) * (y.den : Int)) * 2 := by
          calc
            (y.num * (x.den : Int)) * 2 = 2 * y.num * (x.den : Int) := by ac_nf
            _ = x.num * (y.den : Int) := hcross
            _ = (2 * (x.num / 2)) * (y.den : Int) := by rw [hdiv2]
            _ = ((x.num / 2) * (y.den : Int)) * 2 := by ac_nf
        exact Int.eq_of_mul_eq_mul_right (by decide) hmul
      exact ⟨by rw [hyeq], by rw [hyeq]⟩
    · have hne : x.num % 2 ≠ 0 := by omega
      have hp : parityBit x = true := by
        have hm := natAbs_two_mod x.num; simp [hne] at hm; simp [parityBit, hm]
      simp only [hne, ↓reduceIte]
      have heven : (2 : Int) ∣ (3 * x.num + (x.den : Int)) := by have := hden_odd; omega
      have hdiv2 : (2 : Int) * ((3 * x.num + (x.den : Int)) / 2) = 3 * x.num + (x.den : Int) :=
        Int.mul_ediv_cancel' heven
      have hcop_div : Nat.Coprime ((3 * x.num + (x.den : Int)) / 2).natAbs x.den := by
        rw [Nat.coprime_iff_gcd_eq_one]
        apply Classical.byContradiction
        intro hgne
        have hg_pos : 0 < Nat.gcd ((3 * x.num + (x.den : Int)) / 2).natAbs x.den :=
          Nat.gcd_pos_of_pos_right _ x.den_pos
        let g := Nat.gcd ((3 * x.num + (x.den : Int)) / 2).natAbs x.den
        have hg_le1 : 2 ≤ g := by omega
        have hg_den : g ∣ x.den := Nat.gcd_dvd_right _ _
        have hg_q : (g : Int) ∣ ((3 * x.num + (x.den : Int)) / 2) :=
          Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
        have hg_3x : (g : Int) ∣ 3 * x.num + (x.den : Int) := by
          rcases hg_q with ⟨m, hm⟩
          refine ⟨2 * m, ?_⟩
          rw [← hdiv2, hm]; ac_nf
        have hg_den_i : (g : Int) ∣ (x.den : Int) := Int.ofNat_dvd.mpr hg_den
        have hg_3n : (g : Int) ∣ 3 * x.num := by
          have := Int.dvd_sub hg_3x hg_den_i; simpa using this
        have hg_cop3 : Nat.Coprime g 3 := hcop3.coprime_dvd_left hg_den
        have hg_n : (g : Int) ∣ x.num := int_dvd_of_coprime_mul hg_cop3 hg_3n
        have hg_na : g ∣ x.num.natAbs := Int.ofNat_dvd_left.mp hg_n
        have hle : g ≤ 1 := by
          have : g ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd hg_na hg_den
          rw [x.cop.gcd_eq_one] at this
          exact Nat.le_of_dvd (by decide) this
        omega
      have hyeq : y = Q2.mk ((3 * x.num + (x.den : Int)) / 2) x.den x.den_pos x.den_odd hcop_div := by
        rw [Q2.eq_iff_cross]
        dsimp
        rw [hp] at hcross
        simp only [↓reduceIte] at hcross
        have hmul : (y.num * (x.den : Int)) * 2 = (((3 * x.num + (x.den : Int)) / 2) * (y.den : Int)) * 2 := by
          calc
            (y.num * (x.den : Int)) * 2 = 2 * y.num * (x.den : Int) := by ac_nf
            _ = (3 * x.num + (x.den : Int)) * (y.den : Int) := hcross
            _ = (2 * ((3 * x.num + (x.den : Int)) / 2)) * (y.den : Int) := by rw [hdiv2]
            _ = (((3 * x.num + (x.den : Int)) / 2) * (y.den : Int)) * 2 := by ac_nf
        exact Int.eq_of_mul_eq_mul_right (by decide) hmul
      exact ⟨by rw [hyeq], by rw [hyeq]⟩
  exact ⟨hc_step.1.symm, hc_step.2⟩

private theorem exists_two_pow_mod_eq_one (M : Nat) (hM_pos : 0 < M) (hM_odd : M % 2 = 1) :
    ∃ p : Nat, 1 ≤ p ∧ 2 ^ p % M = 1 % M := by
  have hpig : ∀ (f : Nat → Nat), (∀ i, f i < M) → ∃ i j : Nat, i < j ∧ j ≤ M ∧ f i = f j := by
    have hcard : ∀ (n : Nat) (L : List Nat), L.Nodup → (∀ x ∈ L, x < n) → L.length ≤ n := by
      intro n
      induction n with
      | zero =>
        intro L _ hlt
        cases L with
        | nil => simp
        | cons a _ => exfalso; exact absurd (hlt a (by simp)) (by omega)
      | succ n ihn =>
        intro L hnd hlt
        let L' := L.filter (fun x => x != n)
        have hnd' : L'.Nodup := hnd.filter _
        have hlt' : ∀ x ∈ L', x < n := by
          intro x hx
          have hm := List.mem_filter.mp hx
          have hx_lt := hlt x hm.1
          have hx_ne : x ≠ n := by simpa [bne_iff_ne] using hm.2
          omega
        have hle' := ihn L' hnd' hlt'
        have hpart : ∀ (xs : List Nat), xs.length =
            (xs.filter (fun x => x != n)).length + (xs.filter (fun x => x == n)).length := by
          intro xs
          induction xs with
          | nil => simp
          | cons a as iha =>
            simp only [List.filter_cons]
            cases h : (a == n)
            · have hne : (a != n) = true := by rw [bne, h]; rfl
              simp [hne]; omega
            · have hne : (a != n) = false := by rw [bne, h]; rfl
              simp [hne]; omega
        have hle1 : (L.filter (fun x => x == n)).length ≤ 1 := by
          have hnd2 : (L.filter (fun x => x == n)).Nodup := hnd.filter _
          have hall : ∀ x ∈ L.filter (fun x => x == n), x = n := by
            intro x hx
            exact beq_iff_eq.mp (List.mem_filter.mp hx).2
          cases hf : L.filter (fun x => x == n) with
          | nil => simp
          | cons a as =>
            cases as with
            | nil => simp
            | cons b bs =>
              exfalso
              rw [hf] at hnd2
              have ha : a = n := hall a (by rw [hf]; simp)
              have hb : b = n := hall b (by rw [hf]; simp)
              have hne : a ∉ b :: bs := (List.nodup_cons.mp hnd2).1
              apply hne
              rw [ha, hb]; simp
        have hpl := hpart L
        change L.length ≤ n + 1
        dsimp [L'] at hle'
        omega
    intro f hf
    let seq := (List.range (M + 1)).map f
    have hnotnd : ¬ seq.Nodup := by
      intro hnd
      have hlen := hcard M seq hnd (by
        intro y hy
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
        exact hf i)
      have hseq_len : seq.length = M + 1 := by simp [seq]
      omega
    have hex : ∀ (k : Nat), ¬ ((List.range k).map f).Nodup →
        ∃ i j, i < j ∧ j < k ∧ f i = f j := by
      intro k
      induction k with
      | zero => intro h; exfalso; apply h; simp
      | succ k ihk =>
        intro hnot
        rw [List.range_succ, List.map_append, List.map_singleton] at hnot
        by_cases hprev : ((List.range k).map f).Nodup
        · have hmem : f k ∈ (List.range k).map f := by
            apply Classical.byContradiction
            intro hnm
            apply hnot
            rw [List.nodup_append]
            refine ⟨hprev, (by simp : [f k].Nodup), fun a ha b hb => ?_⟩
            simp only [List.mem_singleton] at hb
            subst hb
            intro heq
            rw [heq] at ha
            exact hnm ha
          obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_map.mp hmem
          have hi_lt : i < k := List.mem_range.mp hi_mem
          exact ⟨i, k, hi_lt, Nat.lt_succ_self k, hi_eq⟩
        · obtain ⟨i, j, hij, hjk, heq⟩ := ihk hprev
          exact ⟨i, j, hij, Nat.lt_succ_of_lt hjk, heq⟩
    obtain ⟨i, j, hij, hjk, heq⟩ := hex (M + 1) hnotnd
    exact ⟨i, j, hij, Nat.lt_succ_iff.mp hjk, heq⟩
  obtain ⟨i, j, hij, _, heq⟩ := hpig (fun k => 2 ^ k % M) (fun k => Nat.mod_lt _ hM_pos)
  refine ⟨j - i, by omega, ?_⟩
  have hsp : j = i + (j - i) := by omega
  rw [hsp, Nat.pow_add] at heq
  have hdvd_diff : M ∣ (2 ^ i * 2 ^ (j - i) - 2 ^ i * 1) := by
    have hmod_sub : (2 ^ i * 2 ^ (j - i)) % M = (2 ^ i * 1) % M := by
      simpa using heq.symm
    have h1 := Nat.div_add_mod (2 ^ i * 2 ^ (j - i)) M
    have h2 := Nat.div_add_mod (2 ^ i * 1) M
    rw [hmod_sub] at h1
    refine ⟨(2 ^ i * 2 ^ (j - i)) / M - (2 ^ i * 1) / M, ?_⟩
    rw [Nat.mul_sub]
    omega
  have hfac : 2 ^ i * 2 ^ (j - i) - 2 ^ i * 1 = 2 ^ i * (2 ^ (j - i) - 1) := by
    rw [Nat.mul_sub]
  rw [hfac] at hdvd_diff
  have hcop : Nat.Coprime (2 ^ i) M := (coprime_odd_two_pow hM_odd).symm
  have hdvd1 : M ∣ (2 ^ (j - i) - 1) := hcop.symm.dvd_of_dvd_mul_left hdvd_diff
  obtain ⟨q, hq⟩ := hdvd1
  have hpos1 : 1 ≤ 2 ^ (j - i) := two_pow_pos (j - i)
  have heq1 : 2 ^ (j - i) = M * q + 1 := by omega
  rw [heq1, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right]

/-- **Theorem 3.4 (Lagarias 1990, p. 44):** If a positive rational cycle word `v` (`0 < D(v)`,
    `v.head? = some true`, so `N(v)` is odd) represents `n₀ / k₀` in lowest terms, then appending
    `t * p` trailing `0`s (where `2^p ≡ 1 (mod N(v))`) preserves the exact reduced numerator `n₀`
    while scaling the reduced denominator `k_t → ∞` across infinitely many `T_{k_t}`! -/
theorem lagarias_theorem_3_4_infinitely_many_Tk (v : List Bool) (hv : 1 ≤ v.length)
    (hhead : v.head? = some true) (hDpos : 0 < lagariasD v) :
    ∃ p : Nat, 1 ≤ p ∧ ∀ t : Nat,
      let w := v ++ List.replicate (t * p) false
      have hw : 1 ≤ w.length := by
        show 1 ≤ (v ++ List.replicate (t * p) false).length
        rw [List.length_append]; omega
      (lagariasPoint w hw).num = (lagariasPoint v hv).num ∧
      ((2 ^ (v.length + t * p) : Nat) : Int) - ((3 ^ wordOddCount v : Nat) : Int) ≤
        (lagariasN v : Int) * ((lagariasPoint w hw).den : Int) := by
  have hN_odd : lagariasN v % 2 = 1 := by
    cases v with
    | nil => simp at hhead
    | cons b bs =>
      simp at hhead; subst hhead
      have h3m := three_pow_mod_two (wordOddCount bs)
      simp [lagariasN]; omega
  have hN_pos : 0 < lagariasN v := by omega
  obtain ⟨p, hp, hpow⟩ := exists_two_pow_mod_eq_one (lagariasN v) hN_pos hN_odd
  refine ⟨p, hp, fun t => ?_⟩
  intro w hw
  have hNw : lagariasN w = lagariasN v := by
    simp only [w, lagariasN_append]
    have hrep0 : ∀ m, lagariasN (List.replicate m false) = 0 ∧ wordOddCount (List.replicate m false) = 0 := by
      intro m; induction m with
      | zero => exact ⟨rfl, rfl⟩
      | succ m ihm => simp [List.replicate_succ, lagariasN, wordOddCount, ihm]
    obtain ⟨h1, h2⟩ := hrep0 (t * p)
    rw [h1, h2]; simp
  have hlenw : w.length = v.length + t * p := by simp [w]
  have hoddw : wordOddCount w = wordOddCount v := by
    have hrep0 : ∀ m, wordOddCount (List.replicate m false) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => simp [List.replicate_succ, wordOddCount, ihm]
    simp [w, wordOddCount_append, hrep0]
  have hDw : lagariasD w = ((2 ^ (v.length + t * p) : Nat) : Int) - ((3 ^ wordOddCount v : Nat) : Int) := by
    simp [lagariasD, hlenw, hoddw]
  have hDv_nat : 3 ^ wordOddCount v < 2 ^ v.length := by
    unfold lagariasD at hDpos
    have hlt : ((3 ^ wordOddCount v : Nat) : Int) < ((2 ^ v.length : Nat) : Int) := by omega
    exact Int.ofNat_lt.mp hlt
  have hDw_nat : 3 ^ wordOddCount v < 2 ^ (v.length + t * p) := by
    have hle : 2 ^ v.length ≤ 2 ^ (v.length + t * p) := by
      rw [Nat.pow_add]
      exact Nat.le_mul_of_pos_right _ (two_pow_pos (t * p))
    omega
  have hDw_pos : 0 < lagariasD w := by
    rw [hDw]
    exact Int.sub_pos.mpr (Int.ofNat_lt.mpr hDw_nat)
  have htp_mod : 2 ^ (t * p) % lagariasN v = 1 % lagariasN v := by
    clear w hw hNw hlenw hoddw hDw hDw_nat hDw_pos
    induction t with
    | zero => simp
    | succ t iht =>
      have hsp : (t + 1) * p = t * p + p := by rw [Nat.add_mul, Nat.one_mul]
      rw [hsp, Nat.pow_add, Nat.mul_mod, iht, hpow, ← Nat.mul_mod, Nat.one_mul]
  have hdvd_diff : lagariasN v ∣ (2 ^ (t * p) - 1) := by
    have h1 : 1 ≤ 2 ^ (t * p) := two_pow_pos (t * p)
    have hm := Nat.div_add_mod (2 ^ (t * p)) (lagariasN v)
    rcases Nat.eq_or_lt_of_le hN_pos with hN1 | hNgt
    · rw [← hN1]; exact Nat.one_dvd _
    · have h1m : 1 % lagariasN v = 1 := Nat.mod_eq_of_lt hNgt
      rw [h1m] at htp_mod
      rw [htp_mod] at hm
      exact ⟨2 ^ (t * p) / lagariasN v, by omega⟩
  obtain ⟨q, hq⟩ := hdvd_diff
  have hD_add : (lagariasD w).natAbs = (lagariasD v).natAbs + lagariasN v * (2 ^ v.length * q) := by
    have h2tp1 : 2 ^ (t * p) = lagariasN v * q + 1 := by
      have := two_pow_pos (t * p); omega
    have hnat_eq : 2 ^ (v.length + t * p) - 3 ^ wordOddCount v =
        (2 ^ v.length - 3 ^ wordOddCount v) + lagariasN v * (2 ^ v.length * q) := by
      have hmul : 2 ^ (v.length + t * p) = 2 ^ v.length + lagariasN v * (2 ^ v.length * q) := by
        rw [Nat.pow_add, h2tp1, Nat.mul_add, Nat.mul_one,
            Nat.mul_comm (2 ^ v.length) (lagariasN v * q),
            Nat.mul_assoc (lagariasN v) q (2 ^ v.length),
            Nat.mul_comm q (2 ^ v.length), Nat.add_comm]
      omega
    have hDw_abs : (lagariasD w).natAbs = 2 ^ (v.length + t * p) - 3 ^ wordOddCount v := by
      have hcast : ((2 ^ (v.length + t * p) - 3 ^ wordOddCount v : Nat) : Int) = lagariasD w := by
        rw [hDw, Int.natCast_sub (Nat.le_of_lt hDw_nat)]
      rw [← hcast, Int.natAbs_natCast]
    have hDv_abs : (lagariasD v).natAbs = 2 ^ v.length - 3 ^ wordOddCount v := by
      have hcast : ((2 ^ v.length - 3 ^ wordOddCount v : Nat) : Int) = lagariasD v := by
        unfold lagariasD
        rw [Int.natCast_sub (Nat.le_of_lt hDv_nat)]
      rw [← hcast, Int.natAbs_natCast]
    rw [hDw_abs, hDv_abs, hnat_eq]
  have hgcd_eq : Nat.gcd (lagariasN w) (lagariasD w).natAbs =
      Nat.gcd (lagariasN v) (lagariasD v).natAbs := by
    rw [hNw, hD_add]
    exact Nat.gcd_add_mul_left_right (lagariasN v) (lagariasD v).natAbs (2 ^ v.length * q)
  have hnum_eq : (lagariasPoint w hw).num = (lagariasPoint v hv).num := by
    unfold lagariasPoint Q2.mkInt Q2.mk'
    have hDw_nn : 0 ≤ lagariasD w := Int.le_of_lt hDw_pos
    have hDv_nn : 0 ≤ lagariasD v := Int.le_of_lt hDpos
    simp only [hDw_nn, hDv_nn, ↓reduceIte, Int.natAbs_natCast]
    rw [hNw]
    have hgcd_eq' : Nat.gcd (lagariasN v) (lagariasD w).natAbs =
        Nat.gcd (lagariasN v) (lagariasD v).natAbs := by
      simpa [hNw] using hgcd_eq
    rw [hgcd_eq']
  have hden_ge : ((2 ^ (v.length + t * p) : Nat) : Int) - ((3 ^ wordOddCount v : Nat) : Int) ≤
      (lagariasN v : Int) * ((lagariasPoint w hw).den : Int) := by
    have hcross := Q2.mkInt_cross (lagariasN w : Int) (lagariasD w) (lagariasD_ne_zero hw) (lagariasD_odd hw)
    change (lagariasPoint w hw).num * lagariasD w = (lagariasN w : Int) * ((lagariasPoint w hw).den : Int) at hcross
    have hnum_ge1 : 1 ≤ (lagariasPoint w hw).num := by
      have hpos_prod : 0 < (lagariasPoint w hw).num * lagariasD w := by
        rw [hcross, hNw]
        exact Int.mul_pos (Int.natCast_pos.mpr hN_pos) (Int.natCast_pos.mpr (lagariasPoint w hw).den_pos)
      apply Classical.byContradiction
      intro hbad
      have hnle : (lagariasPoint w hw).num ≤ 0 := by omega
      have hprod : (lagariasPoint w hw).num * lagariasD w ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg hnle (Int.le_of_lt hDw_pos)
      omega
    have hle_mul : lagariasD w ≤ (lagariasPoint w hw).num * lagariasD w := by
      have h1 : 1 * lagariasD w ≤ (lagariasPoint w hw).num * lagariasD w :=
        Int.mul_le_mul_of_nonneg_right hnum_ge1 (Int.le_of_lt hDw_pos)
      simpa using h1
    rw [← hDw]
    rw [hcross, hNw] at hle_mul
    exact hle_mul
  exact ⟨hnum_eq, hden_ge⟩

/-- **Universal `N(v) + 2^{|v|} ≥ 3^{|v|_1}` Lower Bound (Lagarias 1990, Eq. (3.9), p. 45):**
    Holds identically for ALL parity words `v : List Bool`. -/
theorem lagarias_numerator_ge_three_pow_sub_two_pow (v : List Bool) :
    3 ^ wordOddCount v ≤ lagariasN v + 2 ^ v.length := by
  have hodd_bound : ∀ u : List Bool, 3 ^ wordOddCount u ≤ lagariasN u + 2 ^ wordOddCount u := by
    intro u
    induction u with
    | nil => simp [wordOddCount, lagariasN]
    | cons b bs ih =>
      cases b
      · simp only [wordOddCount, lagariasN]; omega
      · simp only [wordOddCount, lagariasN]
        rw [Nat.pow_succ 3 (wordOddCount bs), Nat.pow_succ 2 (wordOddCount bs)]
        omega
  have hcount_le : wordOddCount v ≤ v.length := by
    induction v with
    | nil => simp [wordOddCount]
    | cons b bs ih => cases b <;> simp [wordOddCount] <;> omega
  have hpow_le : 2 ^ wordOddCount v ≤ 2 ^ v.length := by
    have hsp : v.length = wordOddCount v + (v.length - wordOddCount v) := by omega
    rw [hsp, Nat.pow_add]
    exact Nat.le_mul_of_pos_right _ (two_pow_pos _)
  have hb := hodd_bound v
  omega

/-- **Theorem 3.5 (`x(v) ≤ -1` for negative cycles, Lagarias 1990, p. 45):**
    Whenever `3^{|v|_1} > 2^{|v|}` (`x(v) < 0`), `x(v) ≤ -1` (`x.den ≤ (-x.num).natAbs`),
    ruling out every negative integer `-m` (`m ≥ 1`) from primitive `T_k` cycles when `k > m`. -/
theorem lagarias_theorem_3_5_negative_cycles (v : List Bool) (hv : 1 ≤ v.length)
    (hneg : 2 ^ v.length < 3 ^ wordOddCount v) :
    let x := lagariasPoint v hv
    x.num ≤ -(x.den : Int) ∧
    (∀ m : Nat, 1 ≤ m → x.num = -(m : Int) → x.den ≤ m) := by
  intro x
  have hD_neg : lagariasD v < 0 := by
    unfold lagariasD
    have hlt : ((2 ^ v.length : Nat) : Int) < ((3 ^ wordOddCount v : Nat) : Int) := Int.ofNat_lt.mpr hneg
    omega
  have hcross := Q2.mkInt_cross (lagariasN v : Int) (lagariasD v) (lagariasD_ne_zero hv) (lagariasD_odd hv)
  change x.num * lagariasD v = (lagariasN v : Int) * (x.den : Int) at hcross
  have hN_ge := lagarias_numerator_ge_three_pow_sub_two_pow v
  have hD_abs : -lagariasD v ≤ (lagariasN v : Int) := by
    unfold lagariasD
    omega
  have hnum_le : x.num ≤ -(x.den : Int) := by
    have hneg_prod : (-x.num) * (-lagariasD v) = (lagariasN v : Int) * (x.den : Int) := by
      have : (-x.num) * (-lagariasD v) = x.num * lagariasD v := Int.neg_mul_neg _ _
      rw [this, hcross]
    have hpos_D : 0 < -lagariasD v := by omega
    have hle_prod : (x.den : Int) * (-lagariasD v) ≤ (-x.num) * (-lagariasD v) := by
      rw [hneg_prod]
      have hxden_nn : 0 ≤ (x.den : Int) := Int.natCast_nonneg _
      have := Int.mul_le_mul_of_nonneg_left hD_abs hxden_nn
      simpa [Int.mul_comm] using this
    apply Classical.byContradiction
    intro hbad
    have hlt : -x.num < (x.den : Int) := by omega
    have := Int.mul_lt_mul_of_pos_right hlt hpos_D
    omega
  refine ⟨hnum_le, fun m _ hxm => ?_⟩
  rw [hxm] at hnum_le
  omega

private theorem wordOddCount_le_length : ∀ (l : List Bool), wordOddCount l ≤ l.length
  | [] => Nat.le_refl 0
  | false :: xs => by
    simp only [wordOddCount, List.length_cons]
    exact Nat.le_succ_of_le (wordOddCount_le_length xs)
  | true :: xs => by
    simp only [wordOddCount, List.length_cons]
    exact Nat.succ_le_succ (wordOddCount_le_length xs)

/-- **Theorem 4.1 (`M > 3^n` Residue-Class Upper Bound, Lagarias 1990, p. 47):**
    Every `n`-bit word `v` satisfies `N(v) ≤ 3^n - 2^n`, so modulo any `M > 3^n - 2^n`, any residue
    class contains at most one possible value of `N(v)` (attained at most once per odd-count `l` by
    Corollary 2.1a). -/
theorem lagarias_numerator_upper_bound (v : List Bool) :
    lagariasN v + 2 ^ v.length ≤ 3 ^ v.length := by
  induction v with
  | nil => simp [lagariasN]
  | cons b bs ih =>
    have h3pow : 3 ^ wordOddCount bs ≤ 3 ^ bs.length := by
      have hcount_le : wordOddCount bs ≤ bs.length := wordOddCount_le_length bs
      have hsp : bs.length = wordOddCount bs + (bs.length - wordOddCount bs) := by omega
      rw [hsp, Nat.pow_add]
      exact Nat.le_mul_of_pos_right _ (three_pow_pos _)
    have h2s : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by rw [Nat.pow_succ]; omega
    have h3s : 3 ^ (bs.length + 1) = 3 * 3 ^ bs.length := by rw [Nat.pow_succ]; omega
    cases b
    · simp only [lagariasN, List.length_cons, h2s, h3s]; omega
    · simp only [lagariasN, List.length_cons, h2s, h3s]; omega

theorem lagarias_theorem_4_1_large_modulus_injective (u v : List Bool) (M : Nat)
    (hlen : u.length = v.length) (hM : 3 ^ u.length < M)
    (hmod : lagariasN u % M = lagariasN v % M) : lagariasN u = lagariasN v := by
  have hu := lagarias_numerator_upper_bound u
  have hv := lagarias_numerator_upper_bound v
  rw [← hlen] at hv
  have hu_pos : 1 ≤ 2 ^ u.length := two_pow_pos u.length
  have hv_pos : 1 ≤ 2 ^ v.length := two_pow_pos v.length
  have hlt1 : lagariasN u < M := by omega
  have hlt2 : lagariasN v < M := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
  exact hmod

/-! ## 6. Generalised `T_{2,b,c}` Rational Cycle Extension & `> 2^27` Witness -/

def lagariasGenN (b : Nat) : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * lagariasGenN b bs
  | true :: bs => b ^ wordOddCount bs + 2 * lagariasGenN b bs

def lagariasGenD (b : Nat) (v : List Bool) : Int :=
  ((2 ^ v.length : Nat) : Int) - ((b ^ wordOddCount v : Nat) : Int)

theorem lagariasGenD_odd (b : Nat) (hb : b % 2 = 1) {v : List Bool} (hv : 1 ≤ v.length) :
    (lagariasGenD b v).natAbs % 2 = 1 := by
  unfold lagariasGenD
  have hb_pow : ∀ k, b ^ k % 2 = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, hb, ih]
  have h2 := two_pow_mod_two hv
  have h3 := hb_pow (wordOddCount v)
  have h2i : ((2 ^ v.length : Nat) : Int) % 2 = 0 := by omega
  have h3i : ((b ^ wordOddCount v : Nat) : Int) % 2 = 1 := by omega
  have hm : (((2 ^ v.length : Nat) : Int) - ((b ^ wordOddCount v : Nat) : Int)) % 2 = 1 := by omega
  have hna := natAbs_two_mod (((2 ^ v.length : Nat) : Int) - ((b ^ wordOddCount v : Nat) : Int))
  rw [hm] at hna
  simpa using hna

def shortcutGenQ2 (b c : Nat) (_hb : b % 2 = 1) (_hc : c % 2 = 1) (x : Q2) : Q2 :=
  if parityBit x then
    Q2.mk' (((b : Int) * x.num + (c : Int) * (x.den : Int)) / 2) x.den x.den_pos x.den_odd
  else
    Q2.mk' (x.num / 2) x.den x.den_pos x.den_odd

private theorem shortcutGenQ2_eq_if_cross (b c : Nat) (hb : b % 2 = 1) (hc : c % 2 = 1) (x y : Q2)
    (hcross : (if parityBit x then (b : Int) * x.num + (c : Int) * (x.den : Int) else x.num) * (y.den : Int) =
      (2 : Int) * y.num * (x.den : Int)) :
    shortcutGenQ2 b c hb hc x = y := by
  rw [Q2.eq_iff_cross]
  unfold shortcutGenQ2
  have h2xd_nz : (2 : Int) * (x.den : Int) ≠ 0 := by
    have := Int.natCast_pos.mpr x.den_pos; omega
  cases hpx : parityBit x
  · simp only [hpx, Bool.false_eq_true, ↓reduceIte] at hcross ⊢
    have hxnum : x.num.natAbs % 2 = 0 := by
      simp only [parityBit, decide_eq_false_iff_not] at hpx; omega
    have h2div : (2 : Int) * (x.num / 2) = x.num := Int.mul_ediv_cancel' ((two_dvd_int_iff x.num).mpr hxnum)
    let sx := Q2.mk' (x.num / 2) x.den x.den_pos x.den_odd
    have hsx := Q2.mk'_cross (x.num / 2) x.den x.den_pos x.den_odd
    have hmul : (sx.num * (y.den : Int)) * ((2 : Int) * (x.den : Int)) =
        (y.num * (sx.den : Int)) * ((2 : Int) * (x.den : Int)) := by
      calc
        (sx.num * (y.den : Int)) * ((2 : Int) * (x.den : Int))
            = (2 * (sx.num * (x.den : Int))) * (y.den : Int) := by ac_nf
        _ = (2 * ((x.num / 2) * (sx.den : Int))) * (y.den : Int) := by rw [hsx]
        _ = ((2 * (x.num / 2)) * (y.den : Int)) * (sx.den : Int) := by ac_nf
        _ = (x.num * (y.den : Int)) * (sx.den : Int) := by rw [h2div]
        _ = ((2 : Int) * y.num * (x.den : Int)) * (sx.den : Int) := by rw [hcross]
        _ = (y.num * (sx.den : Int)) * ((2 : Int) * (x.den : Int)) := by ac_nf
    exact Int.eq_of_mul_eq_mul_right h2xd_nz hmul
  · simp only [hpx, ↓reduceIte] at hcross ⊢
    have hxnum : x.num.natAbs % 2 = 1 := by simpa [parityBit] using hpx
    have hx_odd : x.num % 2 = 1 := by
      have hm := natAbs_two_mod x.num; rw [hxnum] at hm; omega
    have hbi : (b : Int) % 2 = 1 := by omega
    have hci : (c : Int) % 2 = 1 := by omega
    have hdi : (x.den : Int) % 2 = 1 := by have := x.den_odd; omega
    have heven : (2 : Int) ∣ ((b : Int) * x.num + (c : Int) * (x.den : Int)) := by
      have hp1 : ((b : Int) * x.num) % 2 = 1 := by rw [Int.mul_emod, hbi, hx_odd]; decide
      have hp2 : ((c : Int) * (x.den : Int)) % 2 = 1 := by rw [Int.mul_emod, hci, hdi]; decide
      omega
    have h2div : (2 : Int) * (((b : Int) * x.num + (c : Int) * (x.den : Int)) / 2) =
        (b : Int) * x.num + (c : Int) * (x.den : Int) := Int.mul_ediv_cancel' heven
    let sx := Q2.mk' (((b : Int) * x.num + (c : Int) * (x.den : Int)) / 2) x.den x.den_pos x.den_odd
    have hsx := Q2.mk'_cross (((b : Int) * x.num + (c : Int) * (x.den : Int)) / 2) x.den x.den_pos x.den_odd
    have hmul : (sx.num * (y.den : Int)) * ((2 : Int) * (x.den : Int)) =
        (y.num * (sx.den : Int)) * ((2 : Int) * (x.den : Int)) := by
      calc
        (sx.num * (y.den : Int)) * ((2 : Int) * (x.den : Int))
            = (2 * (sx.num * (x.den : Int))) * (y.den : Int) := by ac_nf
        _ = (2 * ((((b : Int) * x.num + (c : Int) * (x.den : Int)) / 2) * (sx.den : Int))) * (y.den : Int) := by rw [hsx]
        _ = ((2 * (((b : Int) * x.num + (c : Int) * (x.den : Int)) / 2)) * (y.den : Int)) * (sx.den : Int) := by ac_nf
        _ = (((b : Int) * x.num + (c : Int) * (x.den : Int)) * (y.den : Int)) * (sx.den : Int) := by rw [h2div]
        _ = ((2 : Int) * y.num * (x.den : Int)) * (sx.den : Int) := by rw [hcross]
        _ = (y.num * (sx.den : Int)) * ((2 : Int) * (x.den : Int)) := by ac_nf
    exact Int.eq_of_mul_eq_mul_right h2xd_nz hmul

theorem gen_rational_cycle_step (b c : Nat) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (a : Bool) (bs : List Bool) :
    let u := Q2.mkInt ((c : Int) * (lagariasGenN b (a :: bs) : Int)) (lagariasGenD b (a :: bs))
      (by intro h0; have := lagariasGenD_odd b hb (by simp : 1 ≤ (a :: bs).length); rw [h0] at this; simp at this)
      (lagariasGenD_odd b hb (by simp : 1 ≤ (a :: bs).length))
    let w := Q2.mkInt ((c : Int) * (lagariasGenN b (bs ++ [a]) : Int)) (lagariasGenD b (bs ++ [a]))
      (by intro h0; have := lagariasGenD_odd b hb (by simp [List.length_append] : 1 ≤ (bs ++ [a]).length); rw [h0] at this; simp at this)
      (lagariasGenD_odd b hb (by simp [List.length_append] : 1 ≤ (bs ++ [a]).length))
    shortcutGenQ2 b c hb hc u = w := by
  intro u w
  have lagariasGenN_append : ∀ x y : List Bool,
      lagariasGenN b (x ++ y) = b ^ wordOddCount y * lagariasGenN b x + 2 ^ x.length * lagariasGenN b y := by
    intro x y
    induction x with
    | nil => simp [lagariasGenN]
    | cons h hs ih =>
      cases h
      · simp only [List.cons_append, lagariasGenN, List.length_cons, ih]
        rw [Nat.pow_succ, Nat.mul_add]; congr 1 <;> ac_nf
      · simp only [List.cons_append, lagariasGenN, List.length_cons, wordOddCount_append, ih]
        rw [Nat.pow_add, Nat.pow_succ 2 hs.length, Nat.mul_add, Nat.mul_add]
        have h3 : b ^ wordOddCount y * b ^ wordOddCount hs =
            b ^ wordOddCount hs * b ^ wordOddCount y := Nat.mul_comm _ _
        have h2a : b ^ wordOddCount y * (2 * lagariasGenN b hs) =
            2 * (b ^ wordOddCount y * lagariasGenN b hs) := by ac_nf
        have h2b : (2 ^ hs.length * 2) * lagariasGenN b y =
            2 * (2 ^ hs.length * lagariasGenN b y) := by ac_nf
        rw [h3, h2a, h2b]; omega
  have hDu_nz : lagariasGenD b (a :: bs) ≠ 0 := by
    intro h0; have := lagariasGenD_odd b hb (by simp : 1 ≤ (a :: bs).length); rw [h0] at this; simp at this
  have hDw_eq : lagariasGenD b (bs ++ [a]) = lagariasGenD b (a :: bs) := by
    have hlen : (bs ++ [a]).length = (a :: bs).length := by simp [List.length_append]
    have hodd : wordOddCount (bs ++ [a]) = wordOddCount (a :: bs) := by
      rw [wordOddCount_append]; cases a <;> simp [wordOddCount] <;> omega
    simp only [lagariasGenD, hlen, hodd]
  have hu_cross := Q2.mkInt_cross ((c : Int) * (lagariasGenN b (a :: bs) : Int)) (lagariasGenD b (a :: bs))
    hDu_nz (lagariasGenD_odd b hb (by simp : 1 ≤ (a :: bs).length))
  have hw_cross := Q2.mkInt_cross ((c : Int) * (lagariasGenN b (bs ++ [a]) : Int)) (lagariasGenD b (bs ++ [a]))
    (by rw [hDw_eq]; exact hDu_nz) (lagariasGenD_odd b hb (by simp [List.length_append] : 1 ≤ (bs ++ [a]).length))
  change u.num * lagariasGenD b (a :: bs) = (c : Int) * (lagariasGenN b (a :: bs) : Int) * (u.den : Int) at hu_cross
  change w.num * lagariasGenD b (bs ++ [a]) = (c : Int) * (lagariasGenN b (bs ++ [a]) : Int) * (w.den : Int) at hw_cross
  rw [hDw_eq] at hw_cross
  have hpb : parityBit u = a := by
    have h1 := parityBit_mkInt ((c : Int) * (lagariasGenN b (a :: bs) : Int)) (lagariasGenD b (a :: bs))
      hDu_nz (lagariasGenD_odd b hb (by simp : 1 ≤ (a :: bs).length))
    change parityBit u = decide (((c : Int) * (lagariasGenN b (a :: bs) : Int)).natAbs % 2 = 1) at h1
    have hnat : ((c : Int) * (lagariasGenN b (a :: bs) : Int)).natAbs = c * lagariasGenN b (a :: bs) := by
      have : (c : Int) * (lagariasGenN b (a :: bs) : Int) = ((c * lagariasGenN b (a :: bs) : Nat) : Int) := by
        push_cast; rfl
      rw [this, Int.natAbs_natCast]
    rw [hnat, Nat.mul_mod, hc, Nat.one_mul, Nat.mod_mod] at h1
    cases a
    · simp only [lagariasGenN] at h1
      have : (2 * lagariasGenN b bs) % 2 = 0 := by omega
      simpa [this] using h1
    · simp only [lagariasGenN] at h1
      have hbpow : ∀ k, b ^ k % 2 = 1 := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, hb, ih]
      have h3m := hbpow (wordOddCount bs)
      have : (b ^ wordOddCount bs + 2 * lagariasGenN b bs) % 2 = 1 := by omega
      simpa [this] using h1
  apply shortcutGenQ2_eq_if_cross b c hb hc u w
  rw [hpb]
  have hmul_D : (if a = true then (b : Int) * u.num + (c : Int) * (u.den : Int) else u.num) *
      (w.den : Int) * lagariasGenD b (a :: bs) = ((2 : Int) * w.num * (u.den : Int)) * lagariasGenD b (a :: bs) := by
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hN : lagariasGenN b (bs ++ [false]) = lagariasGenN b bs := by
        rw [lagariasGenN_append]
        have h0 : lagariasGenN b [false] = 0 := rfl
        rw [h0]; simp [wordOddCount]
      have hN0 : lagariasGenN b (false :: bs) = 2 * lagariasGenN b bs := rfl
      calc
        (u.num * (w.den : Int)) * lagariasGenD b (false :: bs)
            = (u.num * lagariasGenD b (false :: bs)) * (w.den : Int) := by ac_nf
        _ = ((c : Int) * (lagariasGenN b (false :: bs) : Int) * (u.den : Int)) * (w.den : Int) := by rw [hu_cross]
        _ = (2 * ((c : Int) * (lagariasGenN b (bs ++ [false]) : Int) * (w.den : Int))) * (u.den : Int) := by
          rw [hN0, hN, Int.natCast_mul]; ac_nf
        _ = (2 * (w.num * lagariasGenD b (false :: bs))) * (u.den : Int) := by rw [← hw_cross]
        _ = ((2 : Int) * w.num * (u.den : Int)) * lagariasGenD b (false :: bs) := by ac_nf
    · simp only [↓reduceIte]
      have hN_app : lagariasGenN b (bs ++ [true]) = b * lagariasGenN b bs + 2 ^ bs.length := by
        rw [lagariasGenN_append]; simp [wordOddCount, lagariasGenN]
      have hN1 : lagariasGenN b (true :: bs) = b ^ wordOddCount bs + 2 * lagariasGenN b bs := rfl
      have hD1 : lagariasGenD b (true :: bs) =
          ((2 ^ (bs.length + 1) : Nat) : Int) - ((b ^ (wordOddCount bs + 1) : Nat) : Int) := by
        simp [lagariasGenD, wordOddCount]
      have hkey : (b : Int) * ((c : Int) * (lagariasGenN b (true :: bs) : Int)) +
          (c : Int) * lagariasGenD b (true :: bs) =
          2 * ((c : Int) * (lagariasGenN b (bs ++ [true]) : Int)) := by
        rw [hN1, hN_app, hD1]
        have hbs : b ^ (wordOddCount bs + 1) = b ^ wordOddCount bs * b := Nat.pow_succ _ _
        have h2s : 2 ^ (bs.length + 1) = 2 ^ bs.length * 2 := Nat.pow_succ _ _
        rw [hbs, h2s]
        have hsumL : ((b ^ wordOddCount bs + 2 * lagariasGenN b bs : Nat) : Int) =
            ((b ^ wordOddCount bs : Nat) : Int) + 2 * (lagariasGenN b bs : Int) := by
          rw [Int.natCast_add, Int.natCast_mul]; rfl
        have hsumR : ((b * lagariasGenN b bs + 2 ^ bs.length : Nat) : Int) =
            (b : Int) * (lagariasGenN b bs : Int) + ((2 ^ bs.length : Nat) : Int) := by
          rw [Int.natCast_add, Int.natCast_mul]
        rw [hsumL, hsumR]
        have ha1 : (b : Int) * ((c : Int) * (((b ^ wordOddCount bs : Nat) : Int) + 2 * (lagariasGenN b bs : Int))) =
            (c : Int) * ((b : Int) * ((b ^ wordOddCount bs : Nat) : Int) + 2 * ((b : Int) * (lagariasGenN b bs : Int))) := by
          rw [Int.mul_add, Int.mul_add, Int.mul_add]
          congr 1 <;> ac_nf
        have ha2 : (c : Int) * (((2 ^ bs.length * 2 : Nat) : Int) - ((b ^ wordOddCount bs * b : Nat) : Int)) =
            2 * ((c : Int) * ((2 ^ bs.length : Nat) : Int)) - (c : Int) * ((b : Int) * ((b ^ wordOddCount bs : Nat) : Int)) := by
          rw [Int.natCast_mul, Int.natCast_mul, Int.mul_sub]
          have h2eq : ((2 : Nat) : Int) = 2 := rfl
          have h2L : (c : Int) * (((2 ^ bs.length : Nat) : Int) * ((2 : Nat) : Int)) =
              2 * ((c : Int) * ((2 ^ bs.length : Nat) : Int)) := by rw [h2eq]; ac_nf
          have hbR : (c : Int) * (((b ^ wordOddCount bs : Nat) : Int) * (b : Int)) =
              (c : Int) * ((b : Int) * ((b ^ wordOddCount bs : Nat) : Int)) := by ac_nf
          rw [h2L, hbR]
        have ha3 : 2 * ((c : Int) * ((b : Int) * (lagariasGenN b bs : Int) + ((2 ^ bs.length : Nat) : Int))) =
            (c : Int) * (2 * ((b : Int) * (lagariasGenN b bs : Int))) + 2 * ((c : Int) * ((2 ^ bs.length : Nat) : Int)) := by
          rw [Int.mul_add, Int.mul_add]
          congr 1 <;> ac_nf
        rw [ha1, ha2, ha3, Int.mul_add]
        omega
      calc
        (((b : Int) * u.num + (c : Int) * (u.den : Int)) * (w.den : Int)) * lagariasGenD b (true :: bs)
            = ((b : Int) * (u.num * lagariasGenD b (true :: bs)) + (c : Int) * (u.den : Int) * lagariasGenD b (true :: bs)) *
                (w.den : Int) := by
              rw [Int.add_mul, Int.add_mul, Int.add_mul]
              congr 1 <;> ac_nf
        _ = (((b : Int) * ((c : Int) * (lagariasGenN b (true :: bs) : Int)) + (c : Int) * lagariasGenD b (true :: bs)) * (u.den : Int)) *
              (w.den : Int) := by
            rw [hu_cross, Int.add_mul, Int.add_mul, Int.add_mul]
            congr 1 <;> ac_nf
        _ = ((2 * ((c : Int) * (lagariasGenN b (bs ++ [true]) : Int))) * (u.den : Int)) * (w.den : Int) := by rw [hkey]
        _ = (2 * ((c : Int) * (lagariasGenN b (bs ++ [true]) : Int) * (w.den : Int))) * (u.den : Int) := by ac_nf
        _ = (2 * (w.num * lagariasGenD b (true :: bs))) * (u.den : Int) := by rw [← hw_cross]
        _ = ((2 : Int) * w.num * (u.den : Int)) * lagariasGenD b (true :: bs) := by ac_nf
  exact Int.eq_of_mul_eq_mul_right hDu_nz hmul_D

/-- Explicit `> 2^27` (`S = 28`) primitive rational cycle witness: `x(1 0^{27}) = 1 / (2^{28} - 3)`
    has denominator `268,435,453 > 2^27` and minimal period `28`. -/
def lagariasWord28 : List Bool :=
  true :: List.replicate 27 false

theorem lagarias_gt_two_pow_27_witness :
    let x := lagariasPoint lagariasWord28 (by decide)
    2 ^ 27 < x.den ∧
    x.num = 1 ∧
    x.den = 268435453 ∧
    isIrreducibleWord lagariasWord28 ∧
    iterShortcutQ2 28 x = x := by
  have hdec :
      let x := lagariasPoint lagariasWord28 (by decide)
      2 ^ 27 < x.den ∧ x.num = 1 ∧ x.den = 268435453 ∧ isIrreducibleWord lagariasWord28 := by
    decide
  have hper : iterShortcutQ2 28 (lagariasPoint lagariasWord28 (by decide)) =
      lagariasPoint lagariasWord28 (by decide) :=
    (lagarias_theorem_2_1_unique_cycle lagariasWord28 (by decide)).1
  exact ⟨hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2, hper⟩

end CollatzLean


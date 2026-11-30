import CollatzLean.CycleCarryLaw

/-!
# Crandall (1978) Section 8: Generalized `qx + r` Map, Cycles & Wieferich Prime Non-Convergence

Clean-room Mathlib-free (`Init`/`Std` only) formalization of Section 8 of Richard E. Crandall,
*"On the '3x + 1' Problem"*, *Math. Comp.* **32**(144) (1978), 1281–1292 (`references.md` key
`crandall1978`), directly generalizing `CollatzLean.syracuseStep`:

1. **`crandallStep` & `iterCrandall` (`C_{q,r}`):**
   Generalized accelerated map `C_{q,r}(m) = oddPart (q * m + r)` on positive odd integers,
   coinciding with `syracuseStep` at `(q, r) = (3, 1)`.
2. **`crandall_qx_plus_r_nonconvergence` (`r ≥ 3`):**
   Whenever `q ≥ 1` is odd and `r ≥ 3` is odd, every odd multiple `m = r * (2 * t + 1)`
   (including witnesses `> 2 ^ 27`) satisfies `r ∣ iterCrandall k q r m` for all `k : Nat`,
   hence `iterCrandall k q r m ≠ 1`.
3. **`crandall_five_x_plus_one_cycles` & `crandall_181_x_plus_one_cycles` (`q = 5, 181`):**
   Kernel-verified nontrivial periodic orbits `13 → 33 → 83 → 13` and `17 → 43 → 27 → 17` for
   `q = 5`, and `27 → 611 → 27` and `35 → 99 → 35` for `q = 181`, proving non-convergence to `1`.
4. **`crandall_wieferich_height_two_empty`, `crandall_1093_diverges_from_one`, &
   `crandall_3511_diverges_from_one`:**
   Proves Crandall's general Wieferich criterion: if `2^a % q = 1 → 2^a % (q * q) = 1`, then no
   odd integer has height `≥ 2` above `1`. Uses Euclidean `gcd` + prime-factor order check via
   structurally recursive `powModFuel` (`decide`, zero `ofReduceBool`) for `q = 1093` and
   `q = 3511`, with concrete witnesses strictly above `2 ^ 27`.
-/

namespace CollatzLean

/-! ## 1. Generalized `qx + r` Accelerated Syracuse Map -/

/-- Crandall's accelerated odd-to-odd `qx + r` map `C_{q,r}(m) = oddPart (q * m + r)`. -/
def crandallStep (q r m : Nat) : Nat :=
  oddPart (q * m + r)

/-- Iterate `crandallStep q r` `k` times from `m`. -/
def iterCrandall : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => m
  | k + 1, q, r, m => iterCrandall k q r (crandallStep q r m)

@[simp]
theorem iterCrandall_zero (q r m : Nat) : iterCrandall 0 q r m = m := rfl

@[simp]
theorem iterCrandall_succ (k q r m : Nat) :
    iterCrandall (k + 1) q r m = iterCrandall k q r (crandallStep q r m) := rfl

theorem iterCrandall_add (a b q r m : Nat) :
    iterCrandall (a + b) q r m = iterCrandall b q r (iterCrandall a q r m) := by
  induction a generalizing m with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, iterCrandall_succ, iterCrandall_succ, ih]

/-- Specializing `(q, r) = (3, 1)` recovers `CollatzLean.syracuseStep`. -/
@[simp]
theorem crandallStep_three_one (m : Nat) : crandallStep 3 1 m = syracuseStep m := rfl

theorem iterCrandall_three_one (k m : Nat) :
    iterCrandall k 3 1 m = iterSyracuse k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [iterCrandall_succ, crandallStep_three_one]
    exact ih (syracuseStep m)

private theorem q_mul_m_plus_r_pos {q r m : Nat} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    1 ≤ q * m + r := by
  have hqm : 1 ≤ q * m := Nat.mul_pos hq hm
  omega

theorem crandallStep_pos (q r m : Nat) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    1 ≤ crandallStep q r m := by
  unfold crandallStep
  exact oddPart_pos _ (q_mul_m_plus_r_pos hq hm)

theorem crandallStep_odd (q r m : Nat) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (crandallStep q r m) % 2 = 1 := by
  unfold crandallStep
  exact oddPart_odd _ (q_mul_m_plus_r_pos hq hm)

theorem crandallStep_pow_mul (q r m : Nat) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    ∃ a, 2 ^ a * crandallStep q r m = q * m + r := by
  unfold crandallStep
  exact oddPart_pow_two_mul _ (q_mul_m_plus_r_pos hq hm)

theorem iterCrandall_pos (k q r m : Nat) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    1 ≤ iterCrandall k q r m := by
  induction k generalizing m with
  | zero => exact hm
  | succ k ih => exact ih (crandallStep q r m) (crandallStep_pos q r m hq hm)

theorem iterCrandall_odd (k q r m : Nat) (hq : 1 ≤ q) (hm : 1 ≤ m) (hodd : m % 2 = 1) :
    (iterCrandall k q r m) % 2 = 1 := by
  induction k generalizing m with
  | zero => exact hodd
  | succ k ih =>
    exact ih (crandallStep q r m) (crandallStep_pos q r m hq hm) (crandallStep_odd q r m hq hm)

/-! ## 2. General `r ≥ 3` Dead-End Families -/

private theorem odd_mul_odd_mod_two {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b) % 2 = 1 := by
  rw [Nat.mul_mod, ha, hb]

private theorem oddPart_mul_odd_left (r u : Nat) (hr : r % 2 = 1) (hr1 : 1 ≤ r) (hu1 : 1 ≤ u) :
    oddPart (r * u) = r * oddPart u := by
  refine Nat.strongRecOn (motive := fun x => 1 ≤ x → oddPart (r * x) = r * oddPart x) u ?_ hu1
  intro x ih hx
  by_cases hx_par : x % 2 = 0
  · have hpos_rx : 0 < r * x := Nat.mul_pos hr1 hx
    have hpar_rx : (r * x) % 2 = 0 := by rw [Nat.mul_mod, hx_par]; simp
    obtain ⟨v, hv⟩ : ∃ v, x = 2 * v := ⟨x / 2, by omega⟩
    have hdiv_rx : (r * x) / 2 = r * (x / 2) := by
      have hmul : r * x = 2 * (r * v) := by
        rw [hv, ← Nat.mul_assoc, Nat.mul_comm r 2, Nat.mul_assoc]
      have hxdiv : x / 2 = v := by
        rw [hv, Nat.mul_div_right _ (by decide : 0 < 2)]
      rw [hmul, Nat.mul_div_right _ (by decide : 0 < 2), hxdiv]
    have hlhs : oddPart (r * x) = oddPart ((r * x) / 2) := by
      rw [oddPart]
      split
      · rfl
      · rename_i hneg
        exfalso
        exact hneg ⟨hpos_rx, hpar_rx⟩
    have hrhs : oddPart x = oddPart (x / 2) := by
      rw [oddPart]
      split
      · rfl
      · rename_i hneg
        exfalso
        exact hneg ⟨hx, hx_par⟩
    rw [hlhs, hdiv_rx, hrhs]
    exact ih (x / 2) (by omega) (by omega)
  · have hx_odd : x % 2 = 1 := by omega
    have hodd_rx : (r * x) % 2 = 1 := odd_mul_odd_mod_two hr hx_odd
    have hlhs : oddPart (r * x) = r * x := by
      rw [oddPart]
      split
      · rename_i hpos
        omega
      · rfl
    have hrhs : oddPart x = x := by
      rw [oddPart]
      split
      · rename_i hpos
        omega
      · rfl
    rw [hlhs, hrhs]

/-- **Crandall (1978) Section 8 (`r ≥ 3` Non-Convergence):**
For every odd `q ≥ 1`, odd `r ≥ 3`, and odd `t ≥ 1`, every iterate `iterCrandall k q r (r * t)`
remains a positive odd multiple of `r`, so `r * t` never visits `1`. -/
theorem crandall_qx_plus_r_odd_multiple_trapped (q r t : Nat)
    (hq1 : 1 ≤ q) (hr3 : 3 ≤ r) (hr : r % 2 = 1)
    (ht1 : 1 ≤ t) (ht : t % 2 = 1) :
    ∀ k : Nat, r ∣ iterCrandall k q r (r * t) ∧
      (iterCrandall k q r (r * t)) % 2 = 1 ∧
      iterCrandall k q r (r * t) ≠ 1 := by
  have hinv : ∀ m : Nat, 1 ≤ m → m % 2 = 1 → r ∣ m →
      r ∣ crandallStep q r m ∧ 1 ≤ crandallStep q r m ∧ (crandallStep q r m) % 2 = 1 := by
    intro m hm1 _ ⟨u, hu⟩
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with rfl | hpos
      · simp at hu; omega
      · exact hpos
    have hqu1 : 1 ≤ q * u + 1 := by omega
    have heq : crandallStep q r m = r * oddPart (q * u + 1) := by
      unfold crandallStep
      have hlin : q * (r * u) + r = r * (q * u + 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm q r, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      rw [hu, hlin]
      exact oddPart_mul_odd_left r (q * u + 1) hr (by omega) hqu1
    refine ⟨⟨oddPart (q * u + 1), heq⟩, crandallStep_pos q r m hq1 hm1, crandallStep_odd q r m hq1 hm1⟩
  have hstep : ∀ k m : Nat, 1 ≤ m → m % 2 = 1 → r ∣ m →
      r ∣ iterCrandall k q r m ∧ 1 ≤ iterCrandall k q r m ∧ (iterCrandall k q r m) % 2 = 1 := by
    intro k
    induction k with
    | zero =>
      intro m hm1 hm_odd hdvd
      exact ⟨hdvd, hm1, hm_odd⟩
    | succ k ih =>
      intro m hm1 hm_odd hdvd
      obtain ⟨hd1, hm1', hm_odd'⟩ := hinv m hm1 hm_odd hdvd
      exact ih (crandallStep q r m) hm1' hm_odd' hd1
  intro k
  have hm1 : 1 ≤ r * t := Nat.mul_pos (by omega) ht1
  have hm_odd : (r * t) % 2 = 1 := odd_mul_odd_mod_two hr ht
  obtain ⟨hdvd, _, hodd⟩ := hstep k (r * t) hm1 hm_odd ⟨t, rfl⟩
  refine ⟨hdvd, hodd, ?_⟩
  intro h1
  rw [h1] at hdvd
  have hr_le1 : r ≤ 1 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Above-`2^27` non-vacuity witness for `r ≥ 3` non-convergence. -/
theorem crandall_qx_plus_r_above_sieve_witness (q r : Nat)
    (hq1 : 1 ≤ q) (hr3 : 3 ≤ r) (hr : r % 2 = 1) :
    2 ^ 27 < r * (2 ^ 27 + 1) ∧ ∀ k : Nat, iterCrandall k q r (r * (2 ^ 27 + 1)) ≠ 1 := by
  have hle : 2 ^ 27 + 1 ≤ r * (2 ^ 27 + 1) := by
    have h1 : 1 * (2 ^ 27 + 1) ≤ r * (2 ^ 27 + 1) := Nat.mul_le_mul_right _ (by omega)
    simpa [Nat.one_mul] using h1
  exact ⟨by omega, fun k =>
    (crandall_qx_plus_r_odd_multiple_trapped q r (2 ^ 27 + 1) hq1 hr3 hr
      (by decide) (by decide) k).2.2⟩

/-! ## 3. Explicit Cycles for `q = 5` and `q = 181` -/

private theorem iterCrandall_period_mod (k q r m : Nat) (_hk : 1 ≤ k)
    (hcyc : iterCrandall k q r m = m) :
    ∀ s : Nat, iterCrandall s q r m = iterCrandall (s % k) q r m := by
  have hmul : ∀ p : Nat, iterCrandall (k * p) q r m = m := by
    intro p
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [Nat.mul_succ, iterCrandall_add, ih, hcyc]
  intro s
  have hs : s = k * (s / k) + s % k := (Nat.div_add_mod s k).symm
  have hrew : iterCrandall s q r m = iterCrandall (k * (s / k) + s % k) q r m := by rw [← hs]
  rw [hrew, iterCrandall_add, hmul (s / k)]

/-- **Crandall (1978) `5x + 1` Counterexamples:**
`13 → 33 → 83 → 13` and `17 → 43 → 27 → 17` are nontrivial `3`-cycles avoiding `1`. -/
theorem crandall_five_x_plus_one_cycles :
    crandallStep 5 1 13 = 33 ∧ crandallStep 5 1 33 = 83 ∧ crandallStep 5 1 83 = 13 ∧
    (∀ k : Nat, iterCrandall k 5 1 13 ≠ 1) ∧
    crandallStep 5 1 17 = 43 ∧ crandallStep 5 1 43 = 27 ∧ crandallStep 5 1 27 = 17 ∧
    (∀ k : Nat, iterCrandall k 5 1 17 ≠ 1) := by
  have hs13 : crandallStep 5 1 13 = 33 := by
    unfold crandallStep
    rw [show 5 * 13 + 1 = 2 ^ 1 * 33 by decide]
    exact oddPart_two_pow_mul_odd 1 33 (by decide)
  have hs33 : crandallStep 5 1 33 = 83 := by
    unfold crandallStep
    rw [show 5 * 33 + 1 = 2 ^ 1 * 83 by decide]
    exact oddPart_two_pow_mul_odd 1 83 (by decide)
  have hs83 : crandallStep 5 1 83 = 13 := by
    unfold crandallStep
    rw [show 5 * 83 + 1 = 2 ^ 5 * 13 by decide]
    exact oddPart_two_pow_mul_odd 5 13 (by decide)
  have hs17 : crandallStep 5 1 17 = 43 := by
    unfold crandallStep
    rw [show 5 * 17 + 1 = 2 ^ 1 * 43 by decide]
    exact oddPart_two_pow_mul_odd 1 43 (by decide)
  have hs43 : crandallStep 5 1 43 = 27 := by
    unfold crandallStep
    rw [show 5 * 43 + 1 = 2 ^ 3 * 27 by decide]
    exact oddPart_two_pow_mul_odd 3 27 (by decide)
  have hs27 : crandallStep 5 1 27 = 17 := by
    unfold crandallStep
    rw [show 5 * 27 + 1 = 2 ^ 3 * 17 by decide]
    exact oddPart_two_pow_mul_odd 3 17 (by decide)
  have hc13 : iterCrandall 3 5 1 13 = 13 := by
    simp only [iterCrandall, hs13, hs33, hs83]
  have hc17 : iterCrandall 3 5 1 17 = 17 := by
    simp only [iterCrandall, hs17, hs43, hs27]
  refine ⟨hs13, hs33, hs83, ?_, hs17, hs43, hs27, ?_⟩
  · intro k
    rw [iterCrandall_period_mod 3 5 1 13 (by decide) hc13 k]
    have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
    match hrem : k % 3 with
    | 0 => decide
    | 1 => simp [iterCrandall, hs13]
    | 2 => simp [iterCrandall, hs13, hs33]
    | _ + 3 => rw [hrem] at hlt; omega
  · intro k
    rw [iterCrandall_period_mod 3 5 1 17 (by decide) hc17 k]
    have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
    match hrem : k % 3 with
    | 0 => decide
    | 1 => simp [iterCrandall, hs17]
    | 2 => simp [iterCrandall, hs17, hs43]
    | _ + 3 => rw [hrem] at hlt; omega

/-- **Crandall (1978) `181x + 1` Counterexamples:**
`27 ↔ 611` and `35 ↔ 99` are nontrivial `2`-cycles avoiding `1`. -/
theorem crandall_181_x_plus_one_cycles :
    crandallStep 181 1 27 = 611 ∧ crandallStep 181 1 611 = 27 ∧
    (∀ k : Nat, iterCrandall k 181 1 27 ≠ 1) ∧
    crandallStep 181 1 35 = 99 ∧ crandallStep 181 1 99 = 35 ∧
    (∀ k : Nat, iterCrandall k 181 1 35 ≠ 1) := by
  have hs27 : crandallStep 181 1 27 = 611 := by
    unfold crandallStep
    rw [show 181 * 27 + 1 = 2 ^ 3 * 611 by decide]
    exact oddPart_two_pow_mul_odd 3 611 (by decide)
  have hs611 : crandallStep 181 1 611 = 27 := by
    unfold crandallStep
    rw [show 181 * 611 + 1 = 2 ^ 12 * 27 by decide]
    exact oddPart_two_pow_mul_odd 12 27 (by decide)
  have hs35 : crandallStep 181 1 35 = 99 := by
    unfold crandallStep
    rw [show 181 * 35 + 1 = 2 ^ 6 * 99 by decide]
    exact oddPart_two_pow_mul_odd 6 99 (by decide)
  have hs99 : crandallStep 181 1 99 = 35 := by
    unfold crandallStep
    rw [show 181 * 99 + 1 = 2 ^ 9 * 35 by decide]
    exact oddPart_two_pow_mul_odd 9 35 (by decide)
  have hc27 : iterCrandall 2 181 1 27 = 27 := by
    simp only [iterCrandall, hs27, hs611]
  have hc35 : iterCrandall 2 181 1 35 = 35 := by
    simp only [iterCrandall, hs35, hs99]
  refine ⟨hs27, hs611, ?_, hs35, hs99, ?_⟩
  · intro k
    rw [iterCrandall_period_mod 2 181 1 27 (by decide) hc27 k]
    have hlt : k % 2 < 2 := Nat.mod_lt k (by decide)
    match hrem : k % 2 with
    | 0 => decide
    | 1 => simp [iterCrandall, hs27]
    | _ + 2 => rw [hrem] at hlt; omega
  · intro k
    rw [iterCrandall_period_mod 2 181 1 35 (by decide) hc35 k]
    have hlt : k % 2 < 2 := Nat.mod_lt k (by decide)
    match hrem : k % 2 with
    | 0 => decide
    | 1 => simp [iterCrandall, hs35]
    | _ + 2 => rw [hrem] at hlt; omega

/-! ## 4. General Wieferich Prime Obstruction & `q = 1093, 3511` -/

private theorem crandallStep_gt_one_of_mod_four {q m : Nat}
    (hmod4 : (q * m + 1) % 4 = 2) (hbig : 4 ≤ q * m + 1) :
    1 < crandallStep q 1 m := by
  unfold crandallStep
  have hev : 0 < q * m + 1 ∧ (q * m + 1) % 2 = 0 := by omega
  have hstep : oddPart (q * m + 1) = oddPart ((q * m + 1) / 2) := by
    rw [oddPart]
    split
    · rfl
    · rename_i hneg
      exfalso
      exact hneg hev
  have hfix : oddPart ((q * m + 1) / 2) = (q * m + 1) / 2 := by
    rw [oddPart]
    split
    · rename_i hpos
      omega
    · rfl
  rw [hstep, hfix]
  omega

private theorem dvd_sub_one_of_mod_eq_one {x d : Nat} (hx : 1 ≤ x) (hmod : x % d = 1) :
    d ∣ (x - 1) := by
  have hdiv := Nat.div_add_mod x d
  rw [hmod] at hdiv
  refine ⟨x / d, ?_⟩
  omega

private theorem mod_mul_eq_one_of_dvd_sub_one {x q : Nat} (hx : 1 ≤ x) (hq : 2 ≤ q)
    (hdvd : q ∣ (x - 1)) : x % q = 1 := by
  obtain ⟨u, hu⟩ := hdvd
  have hx_eq : x = q * u + 1 := by omega
  rw [hx_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- **Crandall (1978) Wieferich Height-2 Theorem:**
if `q ≥ 5` satisfies `2^a % q = 1 → 2^a % (q * q) = 1` for all `a ≥ 1`, then:
1. every `m > 1` with `crandallStep q 1 m = 1` satisfies `q ∣ m`,
2. no `m ≥ 1` has height `2` (`1 < crandallStep q 1 m ∧ crandallStep q 1 (crandallStep q 1 m) = 1`),
3. every `m > 1` with `1 < crandallStep q 1 m` never reaches `1` under `iterCrandall`. -/
theorem crandall_wieferich_height_two_empty (q : Nat) (hq : 5 ≤ q)
    (hwief : ∀ a : Nat, 1 ≤ a → 2 ^ a % q = 1 → 2 ^ a % (q * q) = 1) :
    (∀ m : Nat, 1 < m → crandallStep q 1 m = 1 → q ∣ m) ∧
    (∀ m : Nat, 1 ≤ m → 1 < crandallStep q 1 m → crandallStep q 1 (crandallStep q 1 m) ≠ 1) ∧
    (∀ m : Nat, 1 < m → 1 < crandallStep q 1 m → ∀ k : Nat, iterCrandall k q 1 m ≠ 1) := by
  have hheight1 : ∀ m : Nat, 1 < m → crandallStep q 1 m = 1 → q ∣ m := by
    intro m hm1 hstep
    obtain ⟨a, ha⟩ := crandallStep_pow_mul q 1 m (by omega) (by omega)
    rw [hstep, Nat.mul_one] at ha
    have ha_pos : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | hp
      · rw [Nat.pow_zero] at ha
        have hqm : 1 ≤ q * m := Nat.mul_pos (by omega) (by omega)
        omega
      · exact hp
    have hmod_q : 2 ^ a % q = 1 := by
      rw [ha, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hmod_qq : 2 ^ a % (q * q) = 1 := hwief a ha_pos hmod_q
    have hdvd_qq : q * q ∣ q * m := by
      have hpow_ge : 1 ≤ 2 ^ a := Nat.one_le_pow _ 2 (by decide)
      have hsub : 2 ^ a - 1 = q * m := by omega
      rw [← hsub]
      exact dvd_sub_one_of_mod_eq_one hpow_ge hmod_qq
    obtain ⟨t, ht⟩ := hdvd_qq
    have heq : m = q * t := by
      have : q * m = q * (q * t) := by rw [ht, Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    exact ⟨t, heq⟩
  have hheight2 : ∀ m : Nat, 1 ≤ m → 1 < crandallStep q 1 m →
      crandallStep q 1 (crandallStep q 1 m) ≠ 1 := by
    intro m hm1 hgt hback
    have hdvd : q ∣ crandallStep q 1 m := hheight1 (crandallStep q 1 m) hgt hback
    obtain ⟨b, hb⟩ := crandallStep_pow_mul q 1 m (by omega) hm1
    have hdvd_qm1 : q ∣ q * m + 1 := by
      rw [← hb]
      exact Nat.dvd_mul_left_of_dvd hdvd (2 ^ b)
    have hmod1 : (q * m + 1) % q = 1 := by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hmod0 : (q * m + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd_qm1
    omega
  refine ⟨hheight1, hheight2, ?_⟩
  intro m hm1 hstep k
  induction k generalizing m with
  | zero => exact Nat.ne_of_gt hm1
  | succ k ih =>
    cases k with
    | zero => exact Nat.ne_of_gt hstep
    | succ k' =>
      rw [iterCrandall_succ]
      have hnext_ne : crandallStep q 1 (crandallStep q 1 m) ≠ 1 :=
        hheight2 m (by omega) hstep
      have hpos2 : 1 ≤ crandallStep q 1 (crandallStep q 1 m) :=
        crandallStep_pos q 1 (crandallStep q 1 m) (by omega) (by omega)
      have hgt2 : 1 < crandallStep q 1 (crandallStep q 1 m) := by omega
      exact ih (crandallStep q 1 m) hstep hgt2

/-- Structurally recursive binary modular exponentiation `b ^ e % m`. -/
def powModFuel (b e m : Nat) : Nat → Nat
  | 0 => if m = 0 then 0 else 1 % m
  | fuel + 1 =>
    if m = 0 then 0
    else if e = 0 then 1 % m
    else
      let half := powModFuel b (e / 2) m fuel
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * b) % m

theorem powModFuel_spec (fuel b e m : Nat) (hm : 1 ≤ m) (he : e < 2 ^ fuel) :
    powModFuel b e m fuel = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    unfold powModFuel
    have hm0 : m ≠ 0 := by omega
    simp [hm0]
  | succ fuel ih =>
    unfold powModFuel
    have hm0 : m ≠ 0 := by omega
    simp only [hm0, ↓reduceIte]
    rcases Nat.eq_zero_or_pos e with rfl | hx
    · simp
    · have hx0 : e ≠ 0 := by omega
      simp only [hx0, ↓reduceIte]
      have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at he
        omega
      rw [ih (e / 2) hhalf_lt]
      by_cases hpar : e % 2 = 0
      · simp only [hpar, ↓reduceIte]
        have hpow : b ^ e = b ^ (e / 2) * b ^ (e / 2) := by
          rw [← Nat.pow_add, show e / 2 + e / 2 = e by omega]
        rw [hpow, ← Nat.mul_mod]
      · simp only [hpar, ↓reduceIte]
        have he1 : (e / 2 + e / 2).succ = e := by omega
        have hpow : b ^ (e / 2) * b ^ (e / 2) * b = b ^ e := by
          rw [← Nat.pow_add, ← Nat.pow_succ, he1]
        calc
          ((b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m * b) % m
              = ((b ^ (e / 2) * b ^ (e / 2)) % m * b) % m := by rw [← Nat.mul_mod]
          _ = ((b ^ (e / 2) * b ^ (e / 2)) * b) % m := Nat.mod_mul_mod _ _ _
          _ = b ^ e % m := by rw [hpow]

private theorem two_pow_mod_gcd {q : Nat} (hq : 2 ≤ q) :
    ∀ x y : Nat, 2 ^ x % q = 1 → 2 ^ y % q = 1 → 2 ^ Nat.gcd x y % q = 1 := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y hx hy
    rcases Nat.eq_zero_or_pos x with rfl | hx_pos
    · simpa [Nat.gcd_zero_left] using hy
    · have hyx_lt : y % x < x := Nat.mod_lt y hx_pos
      have hmod : 2 ^ (y % x) % q = 1 := by
        have hsplit : y = x * (y / x) + y % x := (Nat.div_add_mod y x).symm
        have hdiv_pow : (2 ^ x) ^ (y / x) % q = 1 := by
          rw [Nat.pow_mod, hx, Nat.one_pow, Nat.mod_eq_of_lt hq]
        have h1 : 2 ^ y % q = ((2 ^ x) ^ (y / x) % q * (2 ^ (y % x) % q)) % q := by
          rw [← Nat.mul_mod, ← Nat.pow_mul, ← Nat.pow_add, ← hsplit]
        rw [hy, hdiv_pow, Nat.one_mul, Nat.mod_mod] at h1
        exact h1.symm
      rw [Nat.gcd_rec x y]
      exact ih (y % x) hyx_lt x hmod hx

private def checkSmallPrime (p : Nat) : Bool :=
  2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)

private theorem checkSmallPrime_spec {p : Nat} (hp : checkSmallPrime p = true) :
    2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → ¬ d ∣ p := by
  unfold checkSmallPrime at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne] at hp
  refine ⟨hp.1, fun d hd2 hdp hdvd => ?_⟩
  rcases hp.2 d hdp with hlt | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hdvd)

private theorem dvd_prime_of_min_factor {k : Nat} (hk : 2 ≤ k) :
    ∃ p : Nat, p ∣ k ∧ 2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → ¬ d ∣ p := by
  refine Nat.strongRecOn (motive := fun n => 2 ≤ n →
      ∃ p : Nat, p ∣ n ∧ 2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → ¬ d ∣ p) k ?_ hk
  intro n ih hn
  by_cases hex : ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n
  · obtain ⟨d, hd2, hdn, hdvd⟩ := hex
    obtain ⟨p, hpd, hp2, hprime⟩ := ih d hdn hd2
    exact ⟨p, Nat.dvd_trans hpd hdvd, hp2, hprime⟩
  · exact ⟨n, Nat.dvd_refl n, hn, fun d hd2 hdn hdvd => hex ⟨d, hd2, hdn, hdvd⟩⟩

private theorem prime_dvd_prod_mem {p : Nat} (hp2 : 2 ≤ p)
    (hp_prime : ∀ d : Nat, 2 ≤ d → d < p → ¬ d ∣ p) (L : Nat) :
    ∀ ps : List Nat, (∀ r ∈ ps, checkSmallPrime r = true) →
      L = ps.foldr (· * ·) 1 → p ∣ L → p ∈ ps := by
  intro ps hall hL hdvd
  induction ps generalizing L with
  | nil =>
    simp at hL
    subst hL
    have : p ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    omega
  | cons a rest ih =>
    simp only [List.foldr_cons] at hL
    subst hL
    have ha := checkSmallPrime_spec (hall a (by simp))
    by_cases hpa : p = a
    · subst hpa; simp
    · have hcop : ¬ p ∣ a := by
        intro hd
        have hle : p ≤ a := Nat.le_of_dvd (by omega) hd
        have hlt : p < a := Nat.lt_of_le_of_ne hle hpa
        exact ha.2 p hp2 hlt hd
      have hdvd_rest : p ∣ rest.foldr (· * ·) 1 := by
        have hg : Nat.gcd p a = 1 := by
          have h1 : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
          have h2 : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
          rcases Nat.lt_trichotomy (Nat.gcd p a) 1 with h0 | h1eq | hgt1
          · have hgp : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left a (by omega)
            omega
          · exact h1eq
          · have hlt_p : Nat.gcd p a < p := by
              have hle : Nat.gcd p a ≤ p := Nat.le_of_dvd (by omega) h1
              refine Nat.lt_of_le_of_ne hle ?_
              intro heq
              rw [heq] at h2
              exact hcop h2
            exact absurd h1 (hp_prime _ hgt1 hlt_p)
        have hmul_dvd : p ∣ p * rest.foldr (· * ·) 1 := Nat.dvd_mul_right _ _
        have hcop_mul : p ∣ Nat.gcd p a * rest.foldr (· * ·) 1 := by
          have : Nat.gcd p a * rest.foldr (· * ·) 1 =
              Nat.gcd (p * rest.foldr (· * ·) 1) (a * rest.foldr (· * ·) 1) :=
            (Nat.gcd_mul_right p (rest.foldr (· * ·) 1) a).symm
          rw [this]
          exact Nat.dvd_gcd hmul_dvd hdvd
        simpa [hg] using hcop_mul
      exact List.mem_cons_of_mem a (ih _ (fun r hr => hall r (List.mem_cons_of_mem a hr)) rfl hdvd_rest)

private def isWieferichPrimeListCert (q L fuel : Nat) (ps : List Nat) : Bool :=
  (2 ≤ q) && (1 ≤ L) && (L < 2 ^ fuel) &&
  (powModFuel 2 L (q * q) fuel == 1) &&
  (ps.foldr (· * ·) 1 == L) &&
  ps.all (fun p => checkSmallPrime p && (powModFuel 2 (L / p) q fuel != 1))

private theorem isWieferichPrimeListCert_sound {q L fuel : Nat} {ps : List Nat}
    (hcert : isWieferichPrimeListCert q L fuel ps = true) :
    ∀ a : Nat, 1 ≤ a → 2 ^ a % q = 1 → 2 ^ a % (q * q) = 1 := by
  unfold isWieferichPrimeListCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨hq2, hL1⟩, hLpow⟩, hpow_mod⟩, hprod⟩, hall⟩
  have hqq1 : 1 < q * q := by
    have : 4 ≤ q * q := Nat.mul_le_mul hq2 hq2
    omega
  have hpowL : 2 ^ L % (q * q) = 1 := by
    rw [← powModFuel_spec fuel 2 L (q * q) (by omega) hLpow]
    exact hpow_mod
  have hpowL_q : 2 ^ L % q = 1 := by
    have hge1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    have hdvd_qq : q * q ∣ (2 ^ L - 1) := dvd_sub_one_of_mod_eq_one hge1 hpowL
    have hdvd_q : q ∣ (2 ^ L - 1) := Nat.dvd_trans ⟨q, rfl⟩ hdvd_qq
    exact mod_mul_eq_one_of_dvd_sub_one hge1 hq2 hdvd_q
  intro a ha hmod_a
  let d := Nat.gcd a L
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right a hL1
  have hd_dvd_L : d ∣ L := Nat.gcd_dvd_right a L
  have h2d_q : 2 ^ d % q = 1 := two_pow_mod_gcd hq2 a L hmod_a hpowL_q
  have hd_eq_L : d = L := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_dvd hL1 hd_dvd_L) with hd_lt_L | heqL
    · exfalso
      obtain ⟨k, hk⟩ := hd_dvd_L
      have hk2 : 2 ≤ k := by
        rcases Nat.lt_trichotomy k 1 with h0 | h1 | hgt1
        · have hk0 : k = 0 := by omega
          rw [hk0, Nat.mul_zero] at hk
          omega
        · rw [h1, Nat.mul_one] at hk
          omega
        · exact hgt1
      obtain ⟨p, hp_dvd_k, hp2, hp_prime⟩ := dvd_prime_of_min_factor hk2
      have hp_dvd_L : p ∣ L := Nat.dvd_trans hp_dvd_k ⟨d, by rw [Nat.mul_comm]; exact hk⟩
      have hp_mem : p ∈ ps :=
        prime_dvd_prod_mem hp2 hp_prime L ps (fun r hr => (hall r hr).1) hprod.symm hp_dvd_L
      have hnot_one : 2 ^ (L / p) % q ≠ 1 := by
        have hdiv_lt : L / p < 2 ^ fuel := Nat.lt_of_le_of_lt (Nat.div_le_self L p) hLpow
        have hp_chk := (hall p hp_mem).2
        rwa [powModFuel_spec fuel 2 (L / p) q (by omega) hdiv_lt] at hp_chk
      obtain ⟨t, ht⟩ := hp_dvd_k
      have hL_div_p : L / p = d * t := by
        have h1 : L = p * (d * t) := by
          calc
            L = d * k := hk
            _ = d * (p * t) := by rw [ht]
            _ = p * (d * t) := by rw [← Nat.mul_assoc, Nat.mul_comm d p, Nat.mul_assoc]
        rw [h1, Nat.mul_div_right _ (by omega)]
      have hpow_Lp : 2 ^ (L / p) % q = 1 := by
        rw [hL_div_p, Nat.pow_mul, Nat.pow_mod, h2d_q, Nat.one_pow, Nat.mod_eq_of_lt hq2]
      exact hnot_one hpow_Lp
    · exact heqL
  have hL_dvd_a : L ∣ a := hd_eq_L ▸ Nat.gcd_dvd_left a L
  obtain ⟨m, hm⟩ := hL_dvd_a
  have hpow_mul_qq : ∀ k : Nat, 2 ^ (L * k) % (q * q) = 1 := by
    intro k
    induction k with
    | zero => rw [Nat.mul_zero, Nat.pow_zero]; exact Nat.mod_eq_of_lt hqq1
    | succ k ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hpowL]
      simp [Nat.mod_eq_of_lt hqq1]
  rw [hm]
  exact hpow_mul_qq m

/-- **Crandall (1978) `q = 1093` Theorem:**
Because `1093` is a Wieferich prime (`ord_1093(2) = 364 = 2^2 * 7 * 13` and
`2^364 ≡ 1 [MOD 1093^2]`), no odd integer has height `≥ 2` above `1`. Both `1093` and the
above-`2^27` witness `1093 * (2^27 + 1)` never visit `1` under `1093x + 1` iteration. -/
theorem crandall_1093_diverges_from_one :
    (∀ m : Nat, 1 ≤ m → 1 < crandallStep 1093 1 m →
      crandallStep 1093 1 (crandallStep 1093 1 m) ≠ 1) ∧
    (∀ k : Nat, iterCrandall k 1093 1 1093 ≠ 1) ∧
    2 ^ 27 < 1093 * (2 ^ 27 + 1) ∧
    (∀ k : Nat, iterCrandall k 1093 1 (1093 * (2 ^ 27 + 1)) ≠ 1) := by
  have hcert : isWieferichPrimeListCert 1093 364 10 [2, 2, 7, 13] = true := by decide
  have hw := crandall_wieferich_height_two_empty 1093 (by decide)
    (isWieferichPrimeListCert_sound hcert)
  have h1093_step : 1 < crandallStep 1093 1 1093 :=
    crandallStep_gt_one_of_mod_four (by decide) (by decide)
  have hbig_step : 1 < crandallStep 1093 1 (1093 * (2 ^ 27 + 1)) :=
    crandallStep_gt_one_of_mod_four (by decide) (by decide)
  exact ⟨hw.2.1, hw.2.2 1093 (by decide) h1093_step, by decide,
    hw.2.2 (1093 * (2 ^ 27 + 1)) (by decide) hbig_step⟩

/-- **Crandall (1978) `q = 3511` Remark (Lagarias review of Crandall 1978):**
The second Wieferich prime `q = 3511` (`ord_3511(2) = 1755 = 3^3 * 5 * 13` and
`2^1755 ≡ 1 [MOD 3511^2]`) likewise has no height-`≥ 2` preimages of `1`, and both `3511`
and `3511 * (2^27 + 1) > 2^27` never reach `1`. -/
theorem crandall_3511_diverges_from_one :
    (∀ m : Nat, 1 ≤ m → 1 < crandallStep 3511 1 m →
      crandallStep 3511 1 (crandallStep 3511 1 m) ≠ 1) ∧
    (∀ k : Nat, iterCrandall k 3511 1 3511 ≠ 1) ∧
    2 ^ 27 < 3511 * (2 ^ 27 + 1) ∧
    (∀ k : Nat, iterCrandall k 3511 1 (3511 * (2 ^ 27 + 1)) ≠ 1) := by
  have hcert : isWieferichPrimeListCert 3511 1755 12 [3, 3, 3, 5, 13] = true := by decide
  have hw := crandall_wieferich_height_two_empty 3511 (by decide)
    (isWieferichPrimeListCert_sound hcert)
  have h3511_step : 1 < crandallStep 3511 1 3511 :=
    crandallStep_gt_one_of_mod_four (by decide) (by decide)
  have hbig_step : 1 < crandallStep 3511 1 (3511 * (2 ^ 27 + 1)) :=
    crandallStep_gt_one_of_mod_four (by decide) (by decide)
  exact ⟨hw.2.1, hw.2.2 3511 (by decide) h3511_step, by decide,
    hw.2.2 (3511 * (2 ^ 27 + 1)) (by decide) hbig_step⟩

end CollatzLean

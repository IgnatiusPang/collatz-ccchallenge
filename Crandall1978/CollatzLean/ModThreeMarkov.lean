import CollatzLean.Diophantine

namespace CollatzLean

/-- Strip all factors of `2` from `n`, leaving its odd part. -/
def oddPart (n : Nat) : Nat :=
  if h : 0 < n ∧ n % 2 = 0 then oddPart (n / 2) else n
termination_by n
decreasing_by omega

/-- True odd-to-odd Syracuse map: `Syrac(n) = oddPart(3n + 1)`. -/
def syracuseStep (n : Nat) : Nat :=
  oddPart (3 * n + 1)

theorem oddPart_pos (n : Nat) (hn : 1 ≤ n) : 1 ≤ oddPart n := by
  refine Nat.strongRecOn (motive := fun x => 1 ≤ x → 1 ≤ oddPart x) n ?_ hn
  intro x ih hx
  rw [oddPart]
  split
  · rename_i h
    exact ih (x / 2) (by omega) (by omega)
  · exact hx

theorem oddPart_odd (n : Nat) (hn : 1 ≤ n) : (oddPart n) % 2 = 1 := by
  refine Nat.strongRecOn (motive := fun x => 1 ≤ x → (oddPart x) % 2 = 1) n ?_ hn
  intro x ih hx
  rw [oddPart]
  split
  · rename_i h
    exact ih (x / 2) (by omega) (by omega)
  · rename_i h
    omega

theorem oddPart_pow_two_mul (n : Nat) (hn : 1 ≤ n) : ∃ a, 2 ^ a * oddPart n = n := by
  refine Nat.strongRecOn (motive := fun x => 1 ≤ x → ∃ a, 2 ^ a * oddPart x = x) n ?_ hn
  intro x ih hx
  rw [oddPart]
  split
  · rename_i h
    obtain ⟨a, ha⟩ := ih (x / 2) (by omega) (by omega)
    refine ⟨a + 1, ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc, ha]
    omega
  · exact ⟨0, by simp⟩

theorem oddPart_embeds_collatz (m : Nat) (hm : 1 ≤ m) :
    ∃ a, iterCollatz a m = oddPart m := by
  refine Nat.strongRecOn (motive := fun x => 1 ≤ x → ∃ a, iterCollatz a x = oddPart x) m ?_ hm
  intro x ih hx
  rw [oddPart]
  split
  · rename_i h
    obtain ⟨a, ha⟩ := ih (x / 2) (by omega) (by omega)
    refine ⟨a + 1, ?_⟩
    have hstep : collatzStep x = x / 2 := by
      unfold collatzStep
      simp [h.2]
    simp only [iterCollatz, hstep]
    exact ha
  · exact ⟨0, rfl⟩

theorem syracuseStep_odd (n : Nat) : (syracuseStep n) % 2 = 1 :=
  oddPart_odd (3 * n + 1) (by omega)

/-- Every Syracuse output is coprime to `3` (Syracuse steps annihilate `3ℤ`). -/
theorem syracuseStep_coprime_three (n : Nat) : (syracuseStep n) % 3 ≠ 0 := by
  intro hmod
  unfold syracuseStep at hmod
  obtain ⟨a, ha⟩ := oddPart_pow_two_mul (3 * n + 1) (by omega)
  have hq : oddPart (3 * n + 1) = 3 * (oddPart (3 * n + 1) / 3) := by omega
  rw [hq, Nat.mul_left_comm] at ha
  omega

theorem syracuseStep_embeds (n : Nat) (hodd : n % 2 = 1) :
    ∃ k, 2 ≤ k ∧ iterCollatz k n = syracuseStep n := by
  have h1 : collatzStep n = 3 * n + 1 := by
    unfold collatzStep; split <;> omega
  have h2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by
    unfold collatzStep; split <;> omega
  have heven : (3 * n + 1) % 2 = 0 := by omega
  have hfold : syracuseStep n = oddPart ((3 * n + 1) / 2) := by
    unfold syracuseStep
    rw [oddPart]
    have hcond : 0 < 3 * n + 1 ∧ (3 * n + 1) % 2 = 0 := ⟨by omega, heven⟩
    simp [hcond]
  have hm_pos : 1 ≤ (3 * n + 1) / 2 := by omega
  obtain ⟨a, ha⟩ := oddPart_embeds_collatz ((3 * n + 1) / 2) hm_pos
  refine ⟨2 + a, by omega, ?_⟩
  rw [iterCollatz_add 2 a n]
  have htwo : iterCollatz 2 n = (3 * n + 1) / 2 := by
    simp only [iterCollatz, h1, h2]
  rw [htwo, hfold]
  exact ha

private theorem collatzStep_mod_from_rem_aux (k x r q : Nat)
    (hdivmod : 2 ^ (k + 1) * q + r = x) :
    x % 2 = r % 2 ∧
    (collatzStep x) % 2 ^ k = (collatzStep r) % 2 ^ k := by
  let A := 2 ^ k * q
  have hx : x = A * 2 + r := by
    calc
      x = 2 ^ (k + 1) * q + r := hdivmod.symm
      _ = (2 ^ k * 2) * q + r := by rw [Nat.pow_succ]
      _ = (2 ^ k * q) * 2 + r := by rw [Nat.mul_right_comm]
      _ = A * 2 + r := rfl
  have hparity : x % 2 = r % 2 := by omega
  refine ⟨hparity, ?_⟩
  unfold collatzStep
  rcases Nat.mod_two_eq_zero_or_one r with hpar | hpar
  · have hxpar : x % 2 = 0 := by omega
    simp only [hpar, hxpar, ↓reduceIte]
    have hA : A = q * 2 ^ k := Nat.mul_comm (2 ^ k) q
    have hdiv : x / 2 = r / 2 + q * 2 ^ k := by omega
    rw [hdiv, Nat.add_mul_mod_self_right]
  · have hrne : r % 2 ≠ 0 := by omega
    have hxne : x % 2 ≠ 0 := by omega
    simp only [hrne, hxne, ↓reduceIte]
    have hA : 6 * A = (6 * q) * 2 ^ k := by
      dsimp [A]
      rw [Nat.mul_comm (2 ^ k) q, ← Nat.mul_assoc]
    have hdiv : 3 * x + 1 = (3 * r + 1) + (6 * q) * 2 ^ k := by omega
    rw [hdiv, Nat.add_mul_mod_self_right]

theorem collatzStep_congr_mod_pow (k x y : Nat)
    (h : x % 2 ^ (k + 1) = y % 2 ^ (k + 1)) :
    x % 2 = y % 2 ∧ (collatzStep x) % 2 ^ k = (collatzStep y) % 2 ^ k := by
  obtain ⟨hx1, hx2⟩ := collatzStep_mod_from_rem_aux k x (x % 2 ^ (k + 1)) (x / 2 ^ (k + 1))
    (Nat.div_add_mod x (2 ^ (k + 1)))
  obtain ⟨hy1, hy2⟩ := collatzStep_mod_from_rem_aux k y (y % 2 ^ (k + 1)) (y / 2 ^ (k + 1))
    (Nat.div_add_mod y (2 ^ (k + 1)))
  rw [h] at hx1 hx2
  exact ⟨hx1.trans hy1.symm, hx2.trans hy2.symm⟩

theorem iterCollatz_parity_congr (j k x y : Nat) (hj : j < k)
    (h : x % 2 ^ k = y % 2 ^ k) :
    (iterCollatz j x) % 2 = (iterCollatz j y) % 2 := by
  induction j generalizing k x y with
  | zero =>
    cases k with
    | zero => omega
    | succ k' =>
      have ⟨hpar, _⟩ := collatzStep_congr_mod_pow k' x y h
      exact hpar
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k' =>
      have ⟨_, hstep⟩ := collatzStep_congr_mod_pow k' x y h
      simp only [iterCollatz]
      exact ih k' (collatzStep x) (collatzStep y) (by omega) hstep

/-- All Bohm–Sontacchi orbit counters `(e_k, o_k, C_k)` depend solely on `n % 2 ^ k`. -/
theorem collatz_stats_periodic_two_pow (k x y : Nat) (h : x % 2 ^ k = y % 2 ^ k) :
    evenSteps k x = evenSteps k y ∧
    oddSteps k x = oddSteps k y ∧
    collatzDrift k x = collatzDrift k y := by
  suffices hgen : ∀ j, j ≤ k →
      evenSteps j x = evenSteps j y ∧
      oddSteps j x = oddSteps j y ∧
      collatzDrift j x = collatzDrift j y from
    hgen k (Nat.le_refl k)
  intro j hj
  induction j with
  | zero => simp [evenSteps, oddSteps, collatzDrift]
  | succ j ih =>
    obtain ⟨he, ho, hc⟩ := ih (by omega)
    have hpar := iterCollatz_parity_congr j k x y (by omega) h
    simp [evenSteps, oddSteps, collatzDrift, hpar, he, ho, hc]

/-- Tao's `3^m` Memory-Loss Theorem: once an orbit has taken at least `m` odd steps,
    `(2^{e_k} * T^k(n)) mod 3^m` equals `C_k(n) mod 3^m`, completely erasing dependence on `n mod 3^m`. -/
theorem tao_memory_loss_mod_three_pow (m k n : Nat) (hm : m ≤ oddSteps k n) :
    (2 ^ evenSteps k n * iterCollatz k n) % 3 ^ m = (collatzDrift k n) % 3 ^ m := by
  have hsplit : m + (oddSteps k n - m) = oddSteps k n := by omega
  have hpow3 : 3 ^ oddSteps k n = 3 ^ m * 3 ^ (oddSteps k n - m) :=
    (congrArg (3 ^ ·) hsplit).symm.trans (Nat.pow_add 3 m (oddSteps k n - m))
  calc
    (2 ^ evenSteps k n * iterCollatz k n) % 3 ^ m
        = (3 ^ oddSteps k n * n + collatzDrift k n) % 3 ^ m := by
            rw [bohm_sontacchi_identity k n]
    _ = (collatzDrift k n + (3 ^ (oddSteps k n - m) * n) * 3 ^ m) % 3 ^ m := by
            rw [hpow3, Nat.mul_assoc, Nat.mul_comm (3 ^ m) _, Nat.add_comm]
    _ = (collatzDrift k n) % 3 ^ m :=
            Nat.add_mul_mod_self_right (collatzDrift k n) (3 ^ (oddSteps k n - m) * n) (3 ^ m)

/-- Cylinder Stabilization Modulo `3^m`: shifting `n` by any multiple of `2^k` leaves
    `(2^{e_k} * T^k(n)) mod 3^m` invariant once `m ≤ o_k(n)`. -/
theorem tao_two_adic_cylinder_determines_mod_three_pow (m k n q : Nat) (hm : m ≤ oddSteps k n) :
    (2 ^ evenSteps k (n + q * 2 ^ k) * iterCollatz k (n + q * 2 ^ k)) % 3 ^ m =
      (2 ^ evenSteps k n * iterCollatz k n) % 3 ^ m := by
  have hmod : (n + q * 2 ^ k) % 2 ^ k = n % 2 ^ k := Nat.add_mul_mod_self_right n q (2 ^ k)
  obtain ⟨he, ho, hc⟩ := collatz_stats_periodic_two_pow k (n + q * 2 ^ k) n hmod
  have hm' : m ≤ oddSteps k (n + q * 2 ^ k) := by rw [ho]; exact hm
  rw [tao_memory_loss_mod_three_pow m k (n + q * 2 ^ k) hm',
      tao_memory_loss_mod_three_pow m k n hm, hc]

/-- Non-principal Dirichlet character `χ₃` modulo `3`. -/
def chi3 (n : Nat) : Int :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

theorem chi3_mul (a b : Nat) : chi3 (a * b) = chi3 a * chi3 b := by
  have hmod : (a * b) % 3 = ((a % 3) * (b % 3)) % 3 := Nat.mul_mod a b 3
  have ha : a % 3 < 3 := Nat.mod_lt a (by omega)
  have hb : b % 3 < 3 := Nat.mod_lt b (by omega)
  match ha_val : a % 3, hb_val : b % 3 with
  | 0, _ => simp [chi3, hmod, ha_val]
  | _, 0 => simp [chi3, hmod, hb_val]
  | 1, 1 => simp [chi3, hmod, ha_val, hb_val]
  | 1, 2 => simp [chi3, hmod, ha_val, hb_val]
  | 2, 1 => simp [chi3, hmod, ha_val, hb_val]
  | 2, 2 => simp [chi3, hmod, ha_val, hb_val]
  | _ + 3, _ => omega
  | _, _ + 3 => omega

/-- The multiplicative group `(ℤ/9ℤ)ˣ` of order `6`. -/
def unitsMod9 : List Nat := [1, 2, 4, 5, 7, 8]

/-- Unnormalized 6-valuation geometric Syracuse transition kernel on `(ℤ/9ℤ)ˣ`
    (total row weight `32 + 16 + 8 + 4 + 2 + 1 = 63`, since `2^6 ≡ 1 (mod 9)`). -/
def syracWeightMod9 (x y : Nat) : Nat :=
  [1, 2, 3, 4, 5, 6].foldl
    (fun acc a => acc + if ((3 * x + 1) * 2 ^ (6 - a)) % 9 = y then 2 ^ (6 - a) else 0) 0

def rowSumMod9 (x : Nat) : Nat :=
  unitsMod9.foldl (fun acc y => acc + syracWeightMod9 x y) 0

def l1DistMod9 (u v : Nat) : Nat :=
  unitsMod9.foldl
    (fun acc y =>
      let wu := syracWeightMod9 u y
      let wv := syracWeightMod9 v y
      acc + (if wu ≥ wv then wu - wv else wv - wu)) 0

/-- `2` is a primitive root modulo `9`, ensuring `2^a` hits every residue in `(ℤ/9ℤ)ˣ`. -/
theorem two_primitive_root_mod_nine :
    unitsMod9.all (fun c =>
      unitsMod9.all (fun u =>
        [1, 2, 3, 4, 5, 6].any (fun a => (c * 2 ^ a) % 9 == u))) = true := by
  decide

/-- Dobrushin Contraction Theorem on `(ℤ/9ℤ)ˣ`:
    Every row of the Syracuse transition kernel sums to `63`, and for every pair `u, v ∈ (ℤ/9ℤ)ˣ`
    the total-variation `ℓ¹` distance satisfies `‖W(u, ·) - W(v, ·)‖₁ ≤ 90 < 126 = 2 * 63`
    (exact contraction coefficient `90 / 126 = 5 / 7 < 1`). -/
theorem dobrushin_contraction_mod_nine :
    unitsMod9.all (fun x => rowSumMod9 x == 63) = true ∧
    unitsMod9.all (fun u =>
      unitsMod9.all (fun v => l1DistMod9 u v ≤ 90)) = true := by
  decide

end CollatzLean

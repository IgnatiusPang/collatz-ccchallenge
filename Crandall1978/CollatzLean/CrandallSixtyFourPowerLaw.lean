import CollatzLean.InverseTreeCore

namespace CollatzLean

/-!
# Phase 41: Crandall `X^(1/6)` Power-Law Count of Integers Reaching `1` (`crandall1978`)

Upgrades Phase 25D (`CollatzLean/InverseTreeQuantitativeDensity.lean`), which established equal-depth
disjointness of `invSyracusePath` and a `Θ((log X)²)` family reaching `1`, to an **unconditional
power-law lower bound** on the number of integers `1 ≤ n ≤ X` whose Collatz orbit reaches `1`:

1. **`cramBranchExp` & `cramBranchExp_step_valid`:**
   For every odd positive integer `m` not divisible by `3` (`m % 18 ∈ {1, 5, 7, 11, 13, 17}`),
   exhibits **two distinct exponents** `e₀, e₁ ∈ {1, 2, 3, 4, 5, 6}` such that
   `n' = (2^e * m - 1) / 3` is odd, not divisible by `3`, satisfies `1 ≤ n' ≤ 64 * m`, and
   verifies `invSyracuseStepChecked e m = some n'`.
2. **`cramNode` & `cramNode_injective_of_same_length`:**
   Constructs the full binary tree of depth `k` rooted at `1` (`2^k` `Bool` words), proving
   via `invSyracusePath_injective_of_same_length` that all `2^k` leaves are distinct odd positive
   integers bounded by `64^k` with `CollatzReachesOne`.
3. **`reaches_one_count_sixty_four_pow` & `power_law_reaches_one_count`:**
   Proves `2^k ≤ countReachingOne (64^k)` for every `k : ℕ`, and **`X ≤ 64 * (countReachingOne X)^6`**
   for every `X : ℕ` (`count(X) ≥ (X / 64)^(1/6)`), purely in standalone Mathlib-free Lean 4.
-/

/-- For `b : Bool` and odd `m` with `3 ∤ m`, picks two distinct inverse Syracuse exponents
    in `{1, 2, 3, 4, 5, 6}` producing odd preimages not divisible by `3`. -/
def cramBranchExp (b : Bool) (m : Nat) : Nat :=
  let r := m % 18
  if r = 1 then if b then 4 else 2
  else if r = 5 then if b then 5 else 3
  else if r = 7 then if b then 6 else 4
  else if r = 11 then if b then 3 else 1
  else if r = 13 then if b then 6 else 2
  else if b then 5 else 1

private theorem cramBranchExp_mod18_cases (b : Bool) (m : Nat)
    (hm : 1 ≤ m) (hodd : m % 2 = 1) (h3 : m % 3 ≠ 0) :
    1 ≤ cramBranchExp b m ∧
    cramBranchExp b m ≤ 6 ∧
    cramBranchExp false m ≠ cramBranchExp true m ∧
    (2 ^ cramBranchExp b m * m - 1) % 3 = 0 ∧
    1 ≤ (2 ^ cramBranchExp b m * m - 1) / 3 ∧
    ((2 ^ cramBranchExp b m * m - 1) / 3) % 2 = 1 ∧
    ((2 ^ cramBranchExp b m * m - 1) / 3) % 3 ≠ 0 ∧
    (2 ^ cramBranchExp b m * m - 1) / 3 ≤ 64 * m := by
  have hr_cases : m % 18 = 1 ∨ m % 18 = 5 ∨ m % 18 = 7 ∨ m % 18 = 11 ∨ m % 18 = 13 ∨ m % 18 = 17 := by
    omega
  rcases b with _ | _ <;>
    rcases hr_cases with h | h | h | h | h | h <;>
    simp [cramBranchExp, h] <;>
    omega

/-- Valid step invariant for `cramBranchExp`: produces a valid odd non-multiple-of-3 predecessor
    bounded by `64 * m` and accepted by `invSyracuseStepChecked`. -/
theorem cramBranchExp_step_valid (b : Bool) (m : Nat)
    (hm : 1 ≤ m) (hodd : m % 2 = 1) (h3 : m % 3 ≠ 0) :
    let e := cramBranchExp b m
    let n' := invSyracuse e m
    1 ≤ e ∧ e ≤ 6 ∧
    cramBranchExp false m ≠ cramBranchExp true m ∧
    (2 ^ e * m - 1) % 3 = 0 ∧
    1 ≤ n' ∧ n' % 2 = 1 ∧ n' % 3 ≠ 0 ∧ n' ≤ 64 * m ∧
    invSyracuseStepChecked e m = some n' := by
  obtain ⟨he1, he6, hne, hdiv3, hn1, hnodd, hn3, hn64⟩ :=
    cramBranchExp_mod18_cases b m hm hodd h3
  have hinv_eq : invSyracuse (cramBranchExp b m) m = (2 ^ cramBranchExp b m * m - 1) / 3 := rfl
  refine ⟨he1, he6, hne, hdiv3, hn1, hnodd, hn3, hn64, ?_⟩
  unfold invSyracuseStepChecked
  simp [he1, hdiv3, hnodd, hn1]
  rfl

/-- Inverse-tree node reached along binary choice word `bs : List Bool` starting from `1`. -/
def cramNode : List Bool → Nat
  | [] => 1
  | b :: bs => invSyracuse (cramBranchExp b (cramNode bs)) (cramNode bs)

/-- Exponent word `[e_k, ..., e_1]` feeding `invSyracusePath` along `bs : List Bool`. -/
def cramExpWord : List Bool → List Nat
  | [] => []
  | b :: bs => cramBranchExp b (cramNode bs) :: cramExpWord bs

theorem cramExpWord_length (bs : List Bool) : (cramExpWord bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [cramExpWord, ih]

/-- Every node `cramNode bs` is a positive odd non-multiple-of-3 integer `≤ 64 ^ bs.length`
    sitting in `invSyracusePath (cramExpWord bs)` and satisfying `CollatzReachesOne`. -/
theorem cramNode_invariants (bs : List Bool) :
    1 ≤ cramNode bs ∧
    (cramNode bs) % 2 = 1 ∧
    (cramNode bs) % 3 ≠ 0 ∧
    cramNode bs ≤ 64 ^ bs.length ∧
    invSyracusePath (cramExpWord bs) = some (cramNode bs) ∧
    CollatzReachesOne (cramNode bs) := by
  induction bs with
  | nil =>
    refine ⟨by decide, by decide, by decide, by decide, rfl, ⟨0, rfl⟩⟩
  | cons b bs ih =>
    obtain ⟨h1, hodd, h3, hle, hpath, hreach⟩ := ih
    obtain ⟨he1, _, _, hdiv3, hn1, hnodd, hn3, hn64, hchk⟩ :=
      cramBranchExp_step_valid b (cramNode bs) h1 hodd h3
    have hpow : 64 * cramNode bs ≤ 64 ^ (b :: bs).length := by
      simp only [List.length_cons, Nat.pow_succ']
      exact Nat.mul_le_mul_left 64 hle
    have hpath' : invSyracusePath (cramExpWord (b :: bs)) = some (cramNode (b :: bs)) := by
      change invSyracuseFrom (cramBranchExp b (cramNode bs) :: cramExpWord bs) 1 =
        some (invSyracuse (cramBranchExp b (cramNode bs)) (cramNode bs))
      simp only [invSyracuseFrom]
      have hfrom : invSyracuseFrom (cramExpWord bs) 1 = some (cramNode bs) := hpath
      rw [hfrom]
      exact hchk
    have hreach' : CollatzReachesOne (cramNode (b :: bs)) :=
      invSyracuse_reaches_one (cramBranchExp b (cramNode bs)) (cramNode bs) he1 h1 hodd hdiv3 hreach
    exact ⟨hn1, hnodd, hn3, Nat.le_trans hn64 hpow, hpath', hreach'⟩

/-- **Exact Equal-Depth Injectivity of the Crandall Binary Tree:**
    distinct `Bool` words of the same length produce strictly distinct integers reaching `1`. -/
theorem cramNode_injective_of_same_length (bs1 bs2 : List Bool)
    (hlen : bs1.length = bs2.length) (heq : cramNode bs1 = cramNode bs2) :
    bs1 = bs2 := by
  induction bs1 generalizing bs2 with
  | nil =>
    cases bs2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b1 t1 ih =>
    cases bs2 with
    | nil => simp at hlen
    | cons b2 t2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hlen_w : (cramExpWord (b1 :: t1)).length = (cramExpWord (b2 :: t2)).length := by
        rw [cramExpWord_length, cramExpWord_length, List.length_cons, List.length_cons, hlen]
      have hp1 := (cramNode_invariants (b1 :: t1)).2.2.2.2.1
      have hp2 := (cramNode_invariants (b2 :: t2)).2.2.2.2.1
      have hpath_eq : invSyracusePath (cramExpWord (b2 :: t2)) = some (cramNode (b1 :: t1)) := by
        rw [heq]; exact hp2
      have hw_eq := invSyracusePath_injective_of_same_length
        (cramExpWord (b1 :: t1)) (cramExpWord (b2 :: t2)) (cramNode (b1 :: t1))
        hlen_w hp1 hpath_eq
      simp only [cramExpWord, List.cons.injEq] at hw_eq
      obtain ⟨hb_exp, ht_exp⟩ := hw_eq
      have hpt1 := (cramNode_invariants t1).2.2.2.2.1
      have hpt2 := (cramNode_invariants t2).2.2.2.2.1
      have hsome_eq : some (cramNode t1) = some (cramNode t2) := by
        rw [← hpt1, ← hpt2, ht_exp]
      simp only [Option.some.injEq] at hsome_eq
      have ht_eq : t1 = t2 := ih t2 hlen hsome_eq
      subst ht_eq
      rw [hsome_eq] at *
      have hne_exp := (cramBranchExp_step_valid false (cramNode t1)
        (cramNode_invariants t1).1 (cramNode_invariants t1).2.1
        (cramNode_invariants t1).2.2.1).2.2.1
      have hb_eq : b1 = b2 := by
        cases b1 <;> cases b2
        · rfl
        · exact absurd hb_exp hne_exp
        · exact absurd hb_exp.symm hne_exp
        · rfl
      subst hb_eq
      rfl

/-- Pairwise distinctness predicate for `List Nat` without Mathlib `List.Nodup`. -/
def AllDistinct : List Nat → Prop
  | [] => True
  | x :: xs => ¬ x ∈ xs ∧ AllDistinct xs

/-- Enumerates all `2^k` binary `List Bool` words of length `k`. -/
def bitWords : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (bitWords k).map (false :: ·) ++ (bitWords k).map (true :: ·)

private theorem mem_bitWords_length (k : Nat) (bs : List Bool) (h : bs ∈ bitWords k) :
    bs.length = k := by
  induction k generalizing bs with
  | zero =>
    simp only [bitWords, List.mem_singleton] at h
    subst h
    rfl
  | succ k ih =>
    simp only [bitWords, List.mem_append, List.mem_map] at h
    rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · simp [ih t ht]
    · simp [ih t ht]

/-- Pairwise distinctness of a `Bool`-word list (`List (List Bool)`). -/
private def AllDistinctWords : List (List Bool) → Prop
  | [] => True
  | w :: ws => ¬ w ∈ ws ∧ AllDistinctWords ws

private theorem allDistinctWords_map_cons (b : Bool) :
    ∀ ws : List (List Bool), AllDistinctWords ws → AllDistinctWords (ws.map (b :: ·)) := by
  intro ws hws
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    obtain ⟨hmem, hrest⟩ := hws
    refine ⟨?_, ih hrest⟩
    intro hcontra
    simp only [List.mem_map, List.cons.injEq, true_and] at hcontra
    obtain ⟨u, hu, heq⟩ := hcontra
    rw [heq] at hu
    exact hmem hu

private theorem bitWords_spec (k : Nat) :
    (bitWords k).length = 2 ^ k ∧ AllDistinctWords (bitWords k) ∧
      ∀ bs ∈ bitWords k, bs.length = k := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_, fun bs h => mem_bitWords_length 0 bs h⟩
    exact And.intro (fun h => List.not_mem_nil h) trivial
  | succ k ih =>
    obtain ⟨hlen, hdist, hmem_len⟩ := ih
    have hlen' : (bitWords (k + 1)).length = 2 ^ (k + 1) := by
      simp only [bitWords, List.length_append, List.length_map, hlen, Nat.pow_succ']
      omega
    have happ :
        ∀ (l1 l2 : List (List Bool)),
          AllDistinctWords l1 → AllDistinctWords l2 →
          (∀ w ∈ l1, ¬ w ∈ l2) → AllDistinctWords (l1 ++ l2) := by
      intro l1 l2 h1 h2 hdisj
      induction l1 with
      | nil => exact h2
      | cons w ws ih1 =>
        obtain ⟨hw, hws⟩ := h1
        refine ⟨?_, ih1 hws fun u hu => hdisj u (List.mem_cons_of_mem w hu)⟩
        intro hmem
        change w ∈ ws ++ l2 at hmem
        rw [List.mem_append] at hmem
        rcases hmem with hm1 | hm2
        · exact hw hm1
        · exact hdisj w (List.mem_cons_self ..) hm2
    have hdist' : AllDistinctWords (bitWords (k + 1)) := by
      refine happ _ _ (allDistinctWords_map_cons false _ hdist)
        (allDistinctWords_map_cons true _ hdist) ?_
      intro w hw1 hw2
      simp only [List.mem_map] at hw1 hw2
      obtain ⟨u1, _, rfl⟩ := hw1
      obtain ⟨u2, _, hfalse⟩ := hw2
      cases hfalse
    exact ⟨hlen', hdist', fun bs h => mem_bitWords_length (k + 1) bs h⟩

private theorem map_cramNode_allDistinct (k : Nat) :
    ∀ ws : List (List Bool),
      AllDistinctWords ws → (∀ bs ∈ ws, bs.length = k) →
      AllDistinct (ws.map cramNode) := by
  intro ws hdist hlen
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    obtain ⟨hw_nmem, hrest⟩ := hdist
    have hw_len : w.length = k := hlen w (List.mem_cons_self ..)
    have hrest_len : ∀ bs ∈ ws, bs.length = k := fun bs hbs => hlen bs (List.mem_cons_of_mem w hbs)
    refine ⟨?_, ih hrest hrest_len⟩
    simp only [List.mem_map]
    rintro ⟨u, hu, heq⟩
    have hu_len : u.length = k := hrest_len u hu
    have hwu : u = w := cramNode_injective_of_same_length u w (hu_len.trans hw_len.symm) heq
    rw [hwu] at hu
    exact hw_nmem hu

/-- List of all `2^k` distinct depth-`k` Crandall nodes rooted at `1`. -/
def cramLevel (k : Nat) : List Nat :=
  (bitWords k).map cramNode

/-- **Constructive Zero-Axiom Power-Law List Theorem:**
    for every `k : ℕ`, `cramLevel k` lists `2^k` strictly distinct odd integers in `[1, 64^k]`,
    every single one verified to reach `1` under `iterCollatz`. -/
theorem cramLevel_power_law_list (k : Nat) :
    (cramLevel k).length = 2 ^ k ∧
    AllDistinct (cramLevel k) ∧
    ∀ n ∈ cramLevel k, 1 ≤ n ∧ n % 2 = 1 ∧ n ≤ 64 ^ k ∧ CollatzReachesOne n := by
  obtain ⟨hlen, hdist, hmlen⟩ := bitWords_spec k
  refine ⟨by simp [cramLevel, hlen], map_cramNode_allDistinct k (bitWords k) hdist hmlen, ?_⟩
  intro n hn
  simp only [cramLevel, List.mem_map] at hn
  obtain ⟨bs, hbs, rfl⟩ := hn
  have hinv := cramNode_invariants bs
  have hbs_len : bs.length = k := hmlen bs hbs
  rw [hbs_len] at hinv
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.2.1, hinv.2.2.2.2.2⟩

/-- Classical exact count of natural numbers `n < N` satisfying predicate `P n`. -/
noncomputable def countSetBelow (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => countSetBelow P n + @ite Nat (P n) (Classical.propDecidable (P n)) 1 0

/-- Exact count of positive integers `1 ≤ n ≤ X` whose Collatz trajectory reaches `1`. -/
noncomputable def countReachingOne (X : Nat) : Nat :=
  countSetBelow (fun n => 1 ≤ n ∧ CollatzReachesOne n) (X + 1)

private def eraseNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseNat x ys

private theorem mem_eraseNat_iff (x z : Nat) (xs : List Nat) (hdist : AllDistinct xs) :
    z ∈ eraseNat x xs ↔ z ∈ xs ∧ z ≠ x := by
  induction xs with
  | nil => simp [eraseNat]
  | cons y ys ih =>
    obtain ⟨hy_nmem, hys⟩ := hdist
    simp only [eraseNat]
    split
    · rename_i hyx
      subst hyx
      constructor
      · intro hz
        refine ⟨List.mem_cons_of_mem y hz, ?_⟩
        rintro rfl
        exact hy_nmem hz
      · rintro ⟨hz_mem, hzx⟩
        simp only [List.mem_cons] at hz_mem
        rcases hz_mem with rfl | hz_ys
        · exact absurd rfl hzx
        · exact hz_ys
    · rename_i hyx
      constructor
      · intro hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz_er
        · exact ⟨List.mem_cons_self .., fun h => hyx h⟩
        · have hrec := (ih hys).mp hz_er
          exact ⟨List.mem_cons_of_mem y hrec.1, hrec.2⟩
      · rintro ⟨hz_mem, hzx⟩
        simp only [List.mem_cons] at hz_mem ⊢
        rcases hz_mem with rfl | hz_ys
        · exact Or.inl rfl
        · exact Or.inr ((ih hys).mpr ⟨hz_ys, hzx⟩)

private theorem eraseNat_allDistinct (x : Nat) (xs : List Nat) (hdist : AllDistinct xs) :
    AllDistinct (eraseNat x xs) := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    obtain ⟨hy_nmem, hys⟩ := hdist
    simp only [eraseNat]
    split
    · exact hys
    · refine ⟨?_, ih hys⟩
      intro hmem
      exact hy_nmem ((mem_eraseNat_iff x y ys hys).mp hmem).1

private theorem eraseNat_length_of_mem (x : Nat) (xs : List Nat) (hmem : x ∈ xs) :
    (eraseNat x xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [eraseNat]
    split
    · simp
    · rename_i hyx
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hys
      · exact absurd rfl hyx
      · simp [ih hys]

private theorem allDistinct_lt_le_countSetBelow (P : Nat → Prop) :
    ∀ (N : Nat) (L : List Nat),
      AllDistinct L → (∀ x ∈ L, x < N ∧ P x) → L.length ≤ countSetBelow P N := by
  intro N
  induction N with
  | zero =>
    intro L _ hmem
    cases L with
    | nil => simp [countSetBelow]
    | cons x _ =>
      have hx := hmem x (List.mem_cons_self ..)
      omega
  | succ N ih =>
    intro L hdist hmem
    simp only [countSetBelow]
    by_cases hPN : P N
    · simp only [hPN, ↓reduceIte]
      by_cases hNL : N ∈ L
      · let L' := eraseNat N L
        have hdist' : AllDistinct L' := eraseNat_allDistinct N L hdist
        have hlen' : L'.length + 1 = L.length := eraseNat_length_of_mem N L hNL
        have hmem' : ∀ x ∈ L', x < N ∧ P x := by
          intro x hx
          have hzx := (mem_eraseNat_iff N x L hdist).mp hx
          have hx0 := hmem x hzx.1
          exact ⟨by omega, hx0.2⟩
        have hrec := ih L' hdist' hmem'
        omega
      · have hmem' : ∀ x ∈ L, x < N ∧ P x := by
          intro x hx
          have hx0 := hmem x hx
          have hne : x ≠ N := by
            rintro rfl
            exact hNL hx
          exact ⟨by omega, hx0.2⟩
        have hrec := ih L hdist hmem'
        omega
    · simp only [hPN, ↓reduceIte]
      have hmem' : ∀ x ∈ L, x < N ∧ P x := by
        intro x hx
        have hx0 := hmem x hx
        have hne : x ≠ N := by
          rintro rfl
          exact hPN hx0.2
        exact ⟨by omega, hx0.2⟩
      have hrec := ih L hdist hmem'
      omega

/-- **Crandall Exponential-Level Counting Theorem (`2^k` values ≤ `64^k`):**
    for every `k : ℕ`, at least `2^k` distinct positive integers `≤ 64^k` reach `1`. -/
theorem reaches_one_count_sixty_four_pow (k : Nat) :
    2 ^ k ≤ countReachingOne (64 ^ k) := by
  obtain ⟨hlen, hdist, hmem⟩ := cramLevel_power_law_list k
  have hle :
      (cramLevel k).length ≤ countSetBelow (fun n => 1 ≤ n ∧ CollatzReachesOne n) (64 ^ k + 1) := by
    refine allDistinct_lt_le_countSetBelow _ (64 ^ k + 1) (cramLevel k) hdist ?_
    intro n hn
    obtain ⟨h1, _, hn64, hreach⟩ := hmem n hn
    exact ⟨by omega, h1, hreach⟩
  rw [hlen] at hle
  exact hle

/-- Integer `⌊log₆₄ X⌋` via structural recursion (`X / 64`). -/
def base64Log : Nat → Nat
  | 0 => 0
  | n + 1 => if n + 1 < 64 then 0 else base64Log ((n + 1) / 64) + 1
termination_by n => n

theorem base64Log_bounds (X : Nat) (hX : 1 ≤ X) :
    64 ^ base64Log X ≤ X ∧ X < 64 * 64 ^ base64Log X := by
  refine Nat.strongRecOn (motive := fun n => 1 ≤ n → 64 ^ base64Log n ≤ n ∧ n < 64 * 64 ^ base64Log n)
    X ?_ hX
  intro n ih hn1
  cases n with
  | zero => omega
  | succ m =>
    rw [base64Log]
    split
    · rename_i hlt
      simp only [Nat.pow_zero, Nat.mul_one]
      exact ⟨hn1, hlt⟩
    · rename_i hge
      have hdiv_pos : 1 ≤ (m + 1) / 64 := by omega
      have hdiv_lt : (m + 1) / 64 < m + 1 := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨hlo, hhi⟩ := ih ((m + 1) / 64) hdiv_lt hdiv_pos
      rw [Nat.pow_succ']
      omega

/-- **Crandall–Applegate Power-Law Theorem (`crandall1978`, Pure Kernel Core Lean):**
    for every integer `X : ℕ`, `X ≤ 64 * (countReachingOne X) ^ 6` (equivalently,
    `countReachingOne X ≥ (X / 64)^(1/6)`). -/
theorem power_law_reaches_one_count (X : Nat) :
    X ≤ 64 * (countReachingOne X) ^ 6 := by
  rcases Nat.eq_zero_or_pos X with rfl | hX_pos
  · omega
  · let k := base64Log X
    obtain ⟨h64_le, hX_lt⟩ := base64Log_bounds X hX_pos
    have hk_cnt : 2 ^ k ≤ countReachingOne (64 ^ k) := reaches_one_count_sixty_four_pow k
    have hmono :
        ∀ A B : Nat, A ≤ B → countReachingOne A ≤ countReachingOne B := by
      intro A B hAB
      have hsub : ∀ N, countSetBelow (fun n => 1 ≤ n ∧ CollatzReachesOne n) N ≤
          countSetBelow (fun n => 1 ≤ n ∧ CollatzReachesOne n) (N + 1) := by
        intro N
        simp only [countSetBelow]
        omega
      have aux : ∀ d N, countSetBelow (fun n => 1 ≤ n ∧ CollatzReachesOne n) N ≤
          countSetBelow (fun n => 1 ≤ n ∧ CollatzReachesOne n) (N + d) := by
        intro d
        induction d with
        | zero => intro N; simp
        | succ d ihd =>
          intro N
          exact Nat.le_trans (ihd N) (by rw [← Nat.add_assoc]; exact hsub (N + d))
      have hdiff : B + 1 = (A + 1) + (B - A) := by omega
      dsimp [countReachingOne]
      rw [hdiff]
      exact aux (B - A) (A + 1)
    have hcnt_le : 2 ^ k ≤ countReachingOne X := Nat.le_trans hk_cnt (hmono (64 ^ k) X h64_le)
    have hpow6 : (2 ^ k) ^ 6 ≤ (countReachingOne X) ^ 6 := by
      have aux_pow : ∀ a b e : Nat, a ≤ b → a ^ e ≤ b ^ e := by
        intro a b e hab
        induction e with
        | zero => simp
        | succ e ihe =>
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.mul_le_mul ihe hab
      exact aux_pow _ _ 6 hcnt_le
    have h64_eq : 64 ^ k = (2 ^ k) ^ 6 := by
      have h64_2 : (64 : Nat) = 2 ^ 6 := rfl
      rw [h64_2, ← Nat.pow_mul, Nat.mul_comm 6 k, Nat.pow_mul]
    have hlt64 : X ≤ 64 * 64 ^ k := Nat.le_of_lt hX_lt
    rw [h64_eq] at hlt64
    exact Nat.le_trans hlt64 (Nat.mul_le_mul_left 64 hpow6)

end CollatzLean

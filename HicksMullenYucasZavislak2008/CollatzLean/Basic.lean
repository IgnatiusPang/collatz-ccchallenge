namespace CollatzLean

/-- One step of the Collatz map, using propositional equality so `split` feeds `omega`. -/
def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Iterate the Collatz map `k` times starting from `n`. -/
def iterCollatz : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterCollatz k (collatzStep n)

/-- Orbit starting at `n` reaches `1` in finitely many steps. -/
def CollatzReachesOne (n : Nat) : Prop :=
  ∃ k, iterCollatz k n = 1

/-- Global Collatz Conjecture (open problem in mathematics). -/
def CollatzConjecture : Prop :=
  ∀ n : Nat, 1 ≤ n → CollatzReachesOne n

/-- Terras stopping-time formulation: every `n ≥ 2` eventually drops strictly below `n`. -/
def StoppingTimeConjecture : Prop :=
  ∀ n : Nat, 2 ≤ n → ∃ k, iterCollatz k n < n

theorem collatzStep_pos (n : Nat) (hn : 1 ≤ n) : 1 ≤ collatzStep n := by
  unfold collatzStep
  split <;> omega

theorem iterCollatz_pos (k n : Nat) (hn : 1 ≤ n) : 1 ≤ iterCollatz k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    simp only [iterCollatz]
    exact ih (collatzStep n) (collatzStep_pos n hn)

theorem iterCollatz_add (a b n : Nat) :
    iterCollatz (a + b) n = iterCollatz b (iterCollatz a n) := by
  induction a generalizing n with
  | zero =>
    simp [iterCollatz]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterCollatz]
    exact ih (collatzStep n)

/-- If every `m ∈ [2, N]` eventually drops to a positive value `< m`, all `n ∈ [1, N]` reach `1`. -/
theorem stopping_time_implies_bounded (N : Nat)
    (h : ∀ m, 2 ≤ m → m ≤ N → ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m) :
    ∀ n, 1 ≤ n → n ≤ N → CollatzReachesOne n := by
  intro n
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → m ≤ N → CollatzReachesOne m) n ?_
  intro m ih hm1 hmN
  by_cases hm_eq : m = 1
  · rw [hm_eq]
    exact ⟨0, rfl⟩
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨k, hk1, hklt⟩ := h m hm2 hmN
    have hm_le : iterCollatz k m ≤ N := by omega
    obtain ⟨k', hk'⟩ := ih (iterCollatz k m) hklt hk1 hm_le
    refine ⟨k + k', ?_⟩
    rw [iterCollatz_add]
    exact hk'

/-- Global equivalence between the Collatz Conjecture and the Terras stopping-time formulation. -/
theorem collatz_iff_stopping_time : CollatzConjecture ↔ StoppingTimeConjecture := by
  constructor
  · intro h n hn2
    obtain ⟨k, hk⟩ := h n (by omega)
    exact ⟨k, by omega⟩
  · intro h n hn1
    refine stopping_time_implies_bounded n ?_ n hn1 (Nat.le_refl n)
    intro m hm2 _
    obtain ⟨k, hk⟩ := h m hm2
    exact ⟨k, iterCollatz_pos k m (by omega), hk⟩

end CollatzLean

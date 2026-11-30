import CollatzLean.StreamSieve268MF

namespace CollatzLean

/-- Kernel-verified computational convergence floor at `2^28 = 268,435,456`. -/
theorem sieveFloor_two_pow_28 :
    ∀ n, 1 ≤ n → n ≤ 2 ^ 28 → CollatzReachesOne n := by
  intro n hn1 hn_le
  have h228 : (2 : Nat) ^ 28 = 268435456 := rfl
  exact collatz_verified_up_to_268435456 n hn1 (by omega)

end CollatzLean

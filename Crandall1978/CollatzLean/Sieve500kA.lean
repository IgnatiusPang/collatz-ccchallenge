import CollatzLean.ResidueTree

namespace CollatzLean

/-!
# Phase 11B (Part 1): Reflected Mod-1024 Sieve for Quotients `q ∈ [97, 293)`
-/

set_option maxRecDepth 10000 in
private theorem chunk_97_25 : checkQRange 300 1024 97 surv1024 25 = true := by decide

set_option maxRecDepth 10000 in
private theorem chunk_122_25 : checkQRange 300 1024 122 surv1024 25 = true := by decide

set_option maxRecDepth 10000 in
private theorem chunk_147_25 : checkQRange 300 1024 147 surv1024 25 = true := by decide

set_option maxRecDepth 10000 in
private theorem chunk_172_25 : checkQRange 300 1024 172 surv1024 25 = true := by decide

set_option maxRecDepth 10000 in
private theorem chunk_197_25 : checkQRange 300 1024 197 surv1024 25 = true := by decide

set_option maxRecDepth 10000 in
private theorem chunk_222_25 : checkQRange 300 1024 222 surv1024 25 = true := by decide

set_option maxRecDepth 10000 in
private theorem chunk_247_25 : checkQRange 300 1024 247 surv1024 25 = true := by decide

set_option maxRecDepth 10000 in
private theorem chunk_272_21 : checkQRange 300 1024 272 surv1024 21 = true := by decide

/-- Verifies all `surv1024` residues for `97 ≤ q < 293`. -/
theorem sieve500k_low_quots (q r : Nat) (hq1 : 97 ≤ q) (hq2 : q < 293)
    (hr : surv1024.contains r = true) :
    ∃ k, 1 ≤ iterCollatz k (1024 * q + r) ∧ iterCollatz k (1024 * q + r) < 1024 * q + r := by
  by_cases h0 : q < 122
  · exact checkQRange_sound 300 1024 97 25 q r surv1024 chunk_97_25 hq1 h0 hr
  · by_cases h1 : q < 147
    · exact checkQRange_sound 300 1024 122 25 q r surv1024 chunk_122_25 (by omega) h1 hr
    · by_cases h2 : q < 172
      · exact checkQRange_sound 300 1024 147 25 q r surv1024 chunk_147_25 (by omega) h2 hr
      · by_cases h3 : q < 197
        · exact checkQRange_sound 300 1024 172 25 q r surv1024 chunk_172_25 (by omega) h3 hr
        · by_cases h4 : q < 222
          · exact checkQRange_sound 300 1024 197 25 q r surv1024 chunk_197_25 (by omega) h4 hr
          · by_cases h5 : q < 247
            · exact checkQRange_sound 300 1024 222 25 q r surv1024 chunk_222_25 (by omega) h5 hr
            · by_cases h6 : q < 272
              · exact checkQRange_sound 300 1024 247 25 q r surv1024 chunk_247_25 (by omega) h6 hr
              · exact checkQRange_sound 300 1024 272 21 q r surv1024 chunk_272_21 (by omega) (by omega) hr

end CollatzLean

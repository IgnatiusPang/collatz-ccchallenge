import CollatzLean.ResidueTree

namespace CollatzLean

/-!
# Phase 11B (Part 2): Reflected Mod-1024 Sieve for Quotients `q ∈ [293, 489)`
-/

set_option maxRecDepth 10000 in
private theorem chunk_293_25 : checkQRange 300 1024 293 surv1024 25 = true := by decide

set_option maxRecDepth 10000 in
private theorem chunk_318_25 : checkQRange 300 1024 318 surv1024 25 = true := by decide

set_option maxRecDepth 10000 in
private theorem chunk_343_25 : checkQRange 300 1024 343 surv1024 25 = true := by decide

set_option maxRecDepth 10000 in
private theorem chunk_368_25 : checkQRange 300 1024 368 surv1024 25 = true := by decide

set_option maxRecDepth 10000 in
private theorem chunk_393_25 : checkQRange 300 1024 393 surv1024 25 = true := by decide

set_option maxRecDepth 10000 in
private theorem chunk_418_25 : checkQRange 300 1024 418 surv1024 25 = true := by decide

set_option maxRecDepth 10000 in
private theorem chunk_443_25 : checkQRange 300 1024 443 surv1024 25 = true := by decide

set_option maxRecDepth 10000 in
private theorem chunk_468_21 : checkQRange 300 1024 468 surv1024 21 = true := by decide

/-- Verifies all `surv1024` residues for `293 ≤ q < 489`. -/
theorem sieve500k_high_quots (q r : Nat) (hq1 : 293 ≤ q) (hq2 : q < 489)
    (hr : surv1024.contains r = true) :
    ∃ k, 1 ≤ iterCollatz k (1024 * q + r) ∧ iterCollatz k (1024 * q + r) < 1024 * q + r := by
  by_cases h0 : q < 318
  · exact checkQRange_sound 300 1024 293 25 q r surv1024 chunk_293_25 hq1 h0 hr
  · by_cases h1 : q < 343
    · exact checkQRange_sound 300 1024 318 25 q r surv1024 chunk_318_25 (by omega) h1 hr
    · by_cases h2 : q < 368
      · exact checkQRange_sound 300 1024 343 25 q r surv1024 chunk_343_25 (by omega) h2 hr
      · by_cases h3 : q < 393
        · exact checkQRange_sound 300 1024 368 25 q r surv1024 chunk_368_25 (by omega) h3 hr
        · by_cases h4 : q < 418
          · exact checkQRange_sound 300 1024 393 25 q r surv1024 chunk_393_25 (by omega) h4 hr
          · by_cases h5 : q < 443
            · exact checkQRange_sound 300 1024 418 25 q r surv1024 chunk_418_25 (by omega) h5 hr
            · by_cases h6 : q < 468
              · exact checkQRange_sound 300 1024 443 25 q r surv1024 chunk_443_25 (by omega) h6 hr
              · exact checkQRange_sound 300 1024 468 21 q r surv1024 chunk_468_21 (by omega) (by omega) hr

end CollatzLean

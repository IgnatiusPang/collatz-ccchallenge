/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Korec1994
import CollatzSynthesis.Korec1994Bridge

-- Compile-time axiom audit: confirms zero `sorryAx`, zero `Lean.ofReduceBool`, and standard axioms only.
#print axioms CollatzAnalytic.Korec1994.korec_lemma1_iff
#print axioms CollatzAnalytic.Korec1994.korec_lemma1_shift_card
#print axioms CollatzAnalytic.Korec1994.korec_lemma1_binom
#print axioms CollatzAnalytic.Korec1994.korec_lemma2
#print axioms CollatzAnalytic.Korec1994.korec_theorem1
#print axioms CollatzAnalytic.Korec1994.korec_theorem1_collatz
#print axioms CollatzAnalytic.Korec1994.korec_example1
#print axioms CollatzAnalytic.Korec1994.korec_example2
#print axioms CollatzAnalytic.Korec1994.korec_above_sieve_witness
#print axioms CollatzSynthesis.Korec1994Bridge.korec_theorem1_hasNatAndLogDensityOne
#print axioms CollatzSynthesis.Korec1994Bridge.korec_theorem1_collatz_hasNatAndLogDensityOne
#print axioms CollatzSynthesis.Korec1994Bridge.korec_density_one_blind_to_cycles

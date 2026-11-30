# Korec (1994) — Lean 4 Formalization

Standalone Lean 4 (`v4.36.0` + Mathlib) formalization of:

- **Paper:** I. Korec, *"A density estimate for the 3x + 1 problem"*, *Mathematica Slovaca* **44**(1) (1994), 85–89 (key `korec1994` in [`../references.md`](../references.md)).

## Paper-to-Lean Theorem Mapping

| Paper Statement | Lean Theorem | Scope & Notes |
| :--- | :--- | :--- |
| **Notation** (`X_k`, `E_m`, `S_m`, `U(m, d)`) | `CollatzAnalytic.Korec1994.korecX`, `korecE`, `korecS`, `korecU` | Directly on `CollatzLean.shortcutStep` (`iterShortcut`) |
| **Lemma 1** (`mod 2^m` periodicity, shift invariance, binomial count) | `CollatzAnalytic.Korec1994.korec_lemma1_iff`, `korec_lemma1_bijection`, `korec_lemma1_shift_card`, `korec_lemma1_binom` | Exact bijection `[b, b + 2^m) ≃ (Fin m → Bool)` and `U(m, d) = ∑_{k < m d} binom(m, k)` |
| **Lemma 2** ($\lim_{m\to\infty} U(m, d)/2^m = 1$ for $d > 1/2$) | `CollatzAnalytic.Korec1994.korec_lemma2` | Proved unconditionally for all real `d > 1/2` via exact `Fin m → Bool` variance and Chebyshev |
| **Theorem 1** ($\forall c > \log_4 3$, $M_c$ has asymptotic density `1`) | `CollatzAnalytic.Korec1994.korec_theorem1`, `korec_theorem1_collatz`, `CollatzSynthesis.Korec1994Bridge.korec_theorem1_hasNatAndLogDensityOne`, `korec_theorem1_collatz_hasNatAndLogDensityOne` | Holds for all real `c > Real.log 3 / Real.log 4` on both `iterShortcut` and `iterCollatz` |
| **Example 1** (infinitely many fixed points under density-`1` contraction) | `CollatzAnalytic.Korec1994.korec_example1` | Square-number fixed points showing density-`1` contraction misses infinite fixed sets |
| **Example 2** ($2^{\lfloor d \log_2 y \rfloor}$ power-of-2 divergence) | `CollatzAnalytic.Korec1994.korec_example2` | Zero-density divergent outliers coexist with density-`1` contraction |
| Density-`1` exception blindness & witness (`> 2^27`) | `korec_density_one_blind_to_cycles`, `korec_above_sieve_witness` | Finite exception blindness and explicit witness above `2^27` |

## Audit Notes & Disclosures

- **Zero Custom Axioms / Zero `sorry`:** Confirmed via `#print axioms` in `Korec1994.lean` (`[propext, Classical.choice, Quot.sound]`; zero `sorryAx`, zero `Lean.ofReduceBool`).
- **AI Assistance Disclosure:** AI-assisted formalisation using Claude Opus 4.6 and Gemini (via Antigravity IDE), verified end-to-end by Lean `v4.36.0` kernel checking.

## Build & Verify

```bash
cd Korec1994
lake exe cache get
lake build
```

## License

Apache-2.0 ([LICENSE](LICENSE)); see [`NOTICE`](NOTICE) and [`CITATION.cff`](CITATION.cff).

<!-- APAF Bioinformatics | README.md | Approved | 2026-11-30 -->

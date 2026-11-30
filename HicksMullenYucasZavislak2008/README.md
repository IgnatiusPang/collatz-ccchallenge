# Hicks, Mullen, Yucas, & Zavislak (2008) — Lean 4 Formalization

Standalone Lean 4 (`v4.36.0` + Mathlib) formalization of:

- **Paper:** K. Hicks, G. L. Mullen, J. L. Yucas, R. Zavislak, *"A Polynomial Analogue of the 3n + 1 Problem?"*, *American Mathematical Monthly* **115**(7) (2008), 615–622 (key `hmyz2008` in [`../references.md`](../references.md)).

## Paper-to-Lean Theorem Mapping

| Paper Statement | Lean Theorem (`CollatzAnalytic` / `CollatzLean`) | Scope & Notes |
| :--- | :--- | :--- |
| Bitmask / polynomial isomorphism (`𝔽₂[X] ≃ ℕ`) | `polyOfMask_polyCollatzStep`, `FunctionField.lean` (`polyCollatzStep`, `iterPolyCollatz`, `poly_collatz_conjecture`) | Bridges `𝔽₂[X]` map `hmyzC1` with `CollatzLean.polyCollatzStep` (`C₁` and carryless `F[X]` equivalence) |
| General `C_F` agrees with `C₁` over `𝔽₂` | `hmyzCF_eq_hmyzC1` | For all `f : (ZMod 2)[X]` with `1 ≤ f.natDegree` |
| **Theorem 5.2** (General Field Bound) | `hmyz_theorem_5_2` | Over **any** field `F`, every monic `f ∈ F[X]` of degree `n` reaches `1` in `≤ n^2 + 2n` steps |
| Main Theorem over `𝔽₂[X]` | `hmyz_main_theorem_f2` | Every nonzero `f ∈ 𝔽₂[X]` reaches `1` in `≤ (deg f)^2 + 2 deg f` steps |
| **Lemma 3.4** (Chain Invariant on `X^n + 1`) | `hmyz_lemma_3_4` | Exact `2n`-step transition `C₁^[2n](X^n + 1) = (X + 1)^n + 1` via `X^(n-j)(X+1)^j + 1` |
| **Proposition 4.3** (`3n` Lower Bound & Powers of `2`) | `hmyz_proposition_4_3` | Every `n ≥ 1` requires `≥ 3n` steps on `X^n + 1`, with exact `3 * 2^m` steps when `n = 2^m` |
| Non-vacuity witness (`> 2^27`) | `hmyz_above_sieve_witness` | `P = 2^28 + 1` (`X^28 + 1`) bounded between `84` and `840` steps |

## Audit Notes & Disclosures

- **Source Verification Note:** Primary publisher PDF (`hmyz2008`) returned HTTP 403; exact statements and numbering were cross-verified from Lagarias's annotated bibliography (`lagarias2000-2009`, pp. 13–14, Entry #35 in [`../references.md`](../references.md)). Auditing against the publisher PDF is recommended prior to flipping status to `Ready to be audited`.
- **Zero Custom Axioms / Zero `sorry`:** Confirmed via `#print axioms` in `HicksMullenYucasZavislak2008.lean` (`[propext, Classical.choice, Quot.sound]`; zero `sorryAx`, zero `Lean.ofReduceBool`).
- **AI Assistance Disclosure:** AI-assisted formalisation using Claude Opus 4.6 and Gemini (via Antigravity IDE), verified end-to-end by Lean `v4.36.0` kernel checking.

## Build & Verify

```bash
cd HicksMullenYucasZavislak2008
lake exe cache get
lake build
```

## License

Apache-2.0 ([LICENSE](LICENSE)); see [`NOTICE`](NOTICE) and [`CITATION.cff`](CITATION.cff).

<!-- APAF Bioinformatics | README.md | Approved | 2026-11-30 -->

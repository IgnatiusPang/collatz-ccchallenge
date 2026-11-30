# Andaloro (2000) — Lean 4 Formalization

Standalone, **Mathlib-free** (`Init`/`Std` only) Lean 4 formalization of:

- **Paper:** P. Andaloro, *"On Total Stopping Times Under 3x + 1 Iteration"*, *The Fibonacci Quarterly* **38**(1) (2000), 73–78 (key `andaloro2000` in [`../references.md`](../references.md)).

## Paper-to-Lean Theorem Mapping

| Paper Statement | Lean Theorem (`CollatzLean`) | Scope & Notes |
| :--- | :--- | :--- |
| Section 2 Partition $\{S_1, S_2, S_3, S_4\}$ | `andaloro_S_partition_odd` | Exhaustive partition of positive odd `x` |
| **Lemma 1** | `andaloro_lemma1`, `andaloro_lemma1_sigma` | $\sigma(T^k(x)) = \sigma(x) - k$ for odd `x` and $k \le \sigma(x)$ |
| **Lemma 2** | `andaloro_lemma2` | $\sigma(x) = \sigma(4x + 1)$ for odd `x ≠ 1` |
| **Lemma 3** | `andaloro_lemma3` | $\sigma(x) = \sigma(2x + 1)$ for `x ∈ (S₁ ∪ S₂) \ {1}` |
| **Lemma 4** (published erratum + sharp statement) | `andaloro_lemma4_erratum_at_five`, `andaloro_lemma4` | Explicitly notes `5 ∈ S₃ \ {3}` has no odd $y < 5$ with $\sigma(y) = \sigma(5)$; holds for all `x ∈ (S₃ ∪ S₄) \ {3, 5}` |
| **Theorem 1** | `andaloro_theorem1` | Minimal odd integer of stopping level $k \ge 3$ satisfies $\sigma(x) = \sigma(2x + 1)$ |
| **Lemma 5** | `andaloro_lemma5` | Convergence on $8\mathbb{N} + 1$ implies convergence on all positive odd integers |
| **Theorem 2** + Collatz equivalence | `andaloro_theorem2`, `collatzConjecture_iff_mod16_one` | Convergence on $16\mathbb{N} + 1$ implies full `CollatzConjecture` |
| **Lemma 6** | `andaloro_lemma6` | Exceptional numbers $x_j > 3$ ($k > 2$) avoid $(16\mathbb{N}+3) \cup (8\mathbb{N}+5)$ |
| **Lemma 7** | `andaloro_lemma7` | Exceptional numbers $x_j > 3$ ($k > 2$) avoid $S_3 \cup S_4$ |
| **Theorem 3** | `andaloro_theorem3` | Exceptional numbers $x_j > 3$ ($k > 2$) satisfy $\sigma(x_j) = \sigma(2x_j + 1)$ |
| **Theorem 4** | `andaloro_theorem4` | $L_k \setminus \bigcup_{i < j} G_{x_i} \neq \emptyset$ for all $k > 2$, $j \ge 0$ (via $64x_{j-1} + 49$) |
| Non-vacuity witness & foil tests | `andaloro_above_sieve_witness`, `andaloro_five_foil_breaks` | Concrete witness `2^28 + 1 > 2^27` plus `3n-1`, `5n+1`, `3n+13`, `ℤ[1/6]`, and `x = 5` checks |

## Audit Notes & Disclosures

- **Boundary Erratum in Lemma 4:** Andaloro (2000) states Lemma 4 for `(S₃ ∪ S₄) \ {3}`, omitting `x = 5` ($5 \in S_3$, $\sigma(5) = 2$, whereas the only odd predecessors $< 5$ have $\sigma(1) = 0$ and $\sigma(3) = 4$). Both `andaloro_lemma4_erratum_at_five` (witnessing the gap at `x = 5`) and the corrected `andaloro_lemma4` (for `x ≠ 3, x ≠ 5`) are formalized. Theorem 1 ($k \ge 3$) is unaffected because $\sigma(5) = 2 < 3$.
- **Zero Custom Axioms / Zero `sorry`:** Confirmed via compile-time `#print axioms` in `Andaloro2000.lean` (`[propext, Classical.choice, Quot.sound]` or subsets; zero `sorryAx`, zero `Lean.ofReduceBool`).
- **AI Assistance Disclosure:** AI-assisted formalisation using Claude Opus 4.6 and Gemini (via Antigravity IDE), verified end-to-end by Lean `v4.36.0` kernel checking.

## Build & Verify

```bash
cd Andaloro2000
lake build
```

## License

Apache-2.0 ([LICENSE](LICENSE)); see [`NOTICE`](NOTICE) and [`CITATION.cff`](CITATION.cff).

<!-- APAF Bioinformatics | README.md | Approved | 2026-11-30 -->

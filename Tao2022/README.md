# Tao (2022) — *Almost all orbits of the Collatz map attain almost bounded values*

Standalone Lean 4 (`v4.36.0`) formalization of Terence Tao, *"Almost all orbits of the Collatz map attain almost bounded values"*, *Forum of Mathematics, Pi* **10** (2022), e12 (`tao2022` in [../references.md](../references.md), `arXiv:1909.03562`).

## Paper-to-Lean Theorem Index (`arXiv:1909.03562`)

| Paper Label | Paper Statement Summary | Lean Declaration & Location | Faithfulness |
| :--- | :--- | :--- | :--- |
| **Conjecture 1.1** | Every $N \ge 1$ reaches $1$ under $T$ | `CollatzSynthesis.tao_conjecture_1_1` (`Tao2022Paper.lean`) | Exact |
| **Definition 1.2** | Logarithmic density weights & $\Log$ shells | `logWeight`, `HasLogDensityZero`, `HasLogDensityOne` (`LogarithmicDensity.lean`) | Exact |
| **Theorem 1.3** | For every $f : \mathbb{N}+1 \to \mathbb{R}$ with $f \to +\infty$, $\Col_{\min}(N) < f(N)$ for log-a.e. $N$ | `CollatzSynthesis.tao_theorem_1_3`, `tao_theorem_1_3_compl`, `tao_almost_bounded_orbits` | Exact (`f : ℕ → ℝ`, strict `<`, `Real.log` & `harmonic` normalizations) |
| **Conjecture 1.5** | Every odd $N \ge 1$ reaches $1$ under $\Syr$ | `CollatzSynthesis.tao_conjecture_1_5` (`Tao2022Paper.lean`) | Exact |
| **Theorem 1.6** | For every $f \to +\infty$, $\Syr_{\min}(N) < f(N)$ for log-a.e. odd $N$ | `CollatzSynthesis.tao_theorem_1_6_odd` (`Tao2022Paper.lean`) | Exact (`f : ℕ → ℝ`, strict `<`) |
| **Definition 1.7** | Geometric variables $\Geom(2)^n$ | `geomExpect`, `geomTupleExpect`, `geomRealTupleExpect` | Exact |
| **Proposition 1.11** | Stabilisation of first passage (`optTvDist` & escape mass $\ll (\log x)^{-c}$) | `CollatzSynthesis.tao_proposition_1_11` / `syracuse_first_passage_stabilization` | Exact |
| **Lemma 1.12** | Recursive formula for $\Syr(\mathbb{Z}/3^{n+1}\mathbb{Z})$ | `CollatzSynthesis.tao_lemma_1_12_fourier_recurrence` (`syracCharAt_succ_eq_finset`) | Fourier-space equivalent |
| **Proposition 1.14** | Fine-scale oscillation decay $\Osc_{m,n} \ll_A m^{-A}$ | `CollatzSynthesis.tao_proposition_1_14` (`syracIterDist_fine_scale_osc_decay`) | Exact |
| **Proposition 1.17** | Superpolynomial Fourier decay $\ll_A n^{-A}$ for $3 \nmid \xi$ | `CollatzSynthesis.tao_proposition_1_17` (`syracIterChar_superpoly_decay`) | Exact |
| **Lemma 2.1** | Forward/backward Syracuse affine bijection & unique `2`-adic cylinders | `tao_lemma_2_1_forward`, `tao_lemma_2_1_backward`, `tao_lemma_2_1_cylinder` | Exact |
| **Lemma 2.2** | Chernoff exponential-tail bounds for $\Geom(2)^m$ sums | `tao_lemma_2_2_chernoff_lower`, `tao_lemma_2_2_chernoff_upper`, `tao_lemma_2_2_chernoff_dev` | Specialized to $\Geom(2)^m$ |
| **Section 3** | Reduction from first-passage stabilization to logarithmic tightness | `tao_section_3_odd_tightness`, `tao_section_3_collatz_tightness`, `tao_section_3_almost_bounded` | Qualitative tightness route to Thm 1.3 & 1.6 (see notes below) |
| **Lemma 4.1** | Exponential upper-tail bound on $\sum v_2(3 x_i + 1)$ over odd shells | `tao_lemma_4_1_tail_bound` (`oddShell_sumSyracuseVal_gt_le`) | Exact quantitative shell version |
| **Lemma 6.2** | Injectivity of Syracuse offset map on positive tuples | `tao_lemma_6_2_injectivity` (`syracIterScaledNat_injective`) | Rescaled fixed-sum form |
| **Proposition 7.1** | Paired geometric upper bound on character shift expectations | `tao_proposition_7_1` (`norm_syracIterChar_shift_le_pair_expect`) | Exact |
| **Lemma 7.2** | White-point attenuation bound ($\le \rho < 1$) | `tao_lemma_7_2` (`geomPairFactor_white_three_le`) | Exact |
| **Proposition 7.3** | Renewal process encounters many white points ($\ll_A n^{-A}$) | `tao_proposition_7_3` (`stage_whiteCount_prob_bound`) | Epoch-pigeonhole proof route |
| **Lemma 7.4** | Canonical black wall structure & white moat separation | `tao_lemma_7_4_wall`, `tao_lemma_7_4_moat` (`black_canonical_wall`, `white_moat_right_of_wall`) | Exact |

## Faithfulness & Proof-Route Notes

1. **Exact Main Theorems (`tao_theorem_1_3`, `tao_theorem_1_6_odd`, `tao_proposition_1_11`, `tao_proposition_1_14`, `tao_proposition_1_17`):**
   Every statement in this repository uses only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), zero `sorryAx`, and zero `Lean.ofReduceBool`. Both Theorem 1.3 (`Col_min(n) < f(n)`) and Theorem 1.6 (`Syr_min(n) < f(n)`) are proved for arbitrary real-valued functions `f : ℕ → ℝ` tending to `+∞`, with `Real.log` normalization matching Tao's paper.
2. **Streamlined Proof Routes vs. Original Paper Exposition:**
   - **Section 3:** Rather than tracking an explicit $(\log N_0)^{-c}$ rate at finite $x$ as in Theorem 3.1, [TaoLogAveragingReduction.lean](CollatzSynthesis/TaoLogAveragingReduction.lean) proves fixed-threshold tightness (`OddSyracuseTightness` and `TaoTightness`), which already yields the exact unconditional limits **Theorem 1.3** and **Theorem 1.6** via Proposition 1.11.
   - **Section 1 / 5 (Proposition 1.9, Proposition 5.2, Lemma 5.3):** [TaoAlmostBoundedProof.lean](CollatzSynthesis/TaoAlmostBoundedProof.lean) directly couples the `oddShell` logarithmic measure to the `K_coarse` pushforward distribution in six explicit $\ell^1$ triangle steps to establish **Proposition 1.11** (`syracuse_first_passage_stabilization`).
   - **Section 6:** [TaoEntropyDecrement.lean](CollatzAnalytic/TaoEntropyDecrement.lean) derives **Proposition 1.14** directly from **Proposition 1.17** via finite `ZMod` Fourier inversion and prefix-good rescaling (`syracIterScaledNat_injective`), without needing the rational $\mathbb{Z}[1/2]$ separation Corollary 6.3.
   - **Section 7 (Lemmas 7.6–7.10):** Instead of Tao's holding-time $\Hold$ renewal variable and monotonicity recursion $Q_m \le Q_{m-1}$, [TaoTriangleRenewal.lean](CollatzAnalytic/TaoTriangleRenewal.lean) and [SyracuseAllLevelFourierDecay.lean](CollatzAnalytic/SyracuseAllLevelFourierDecay.lean) derive **Proposition 7.3** via an elementary epoch-pigeonhole and canonical-wall white-moat decomposition (`white_moat_right_of_wall`).

## Build & Verification

```bash
lake build
```

All `#print axioms` checks at the bottom of [Tao2022Paper.lean](CollatzSynthesis/Tao2022Paper.lean) report only `[propext, Classical.choice, Quot.sound]`.

## AI Assistance Disclosure & License

- **AI-assisted formalization:** Authored using Claude / Gemini-class LLM tooling under human mathematical review; verified cleanly by the Lean 4 (`v4.36.0`) kernel without `sorry`, custom axioms, or `native_decide`.
- **License:** Apache-2.0 (see [LICENSE](LICENSE)).

<!-- APAF Bioinformatics | Tao2022/README.md | Approved | 2026-11-30 -->

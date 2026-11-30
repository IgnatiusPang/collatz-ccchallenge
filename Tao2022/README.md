# Tao (2022) — *Almost all orbits of the Collatz map attain almost bounded values*

Standalone Lean 4 (`v4.36.0`) formalization of Terence Tao, *"Almost all orbits of the Collatz map attain almost bounded values"*, *Forum of Mathematics, Pi* **10** (2022), e12 (`tao2022` in [../references.md](../references.md), `arXiv:1909.03562`).

## Paper-to-Lean Theorem Index (`arXiv:1909.03562`)

| Paper Label | Paper Statement Summary | Lean Declaration & Location | Faithfulness |
| :--- | :--- | :--- | :--- |
| **Conjecture 1.1** | Every $N \ge 1$ reaches $1$ under $T$ | `CollatzSynthesis.tao_conjecture_1_1` (`Tao2022Paper.lean`) | Exact |
| **Definition 1.2** | Logarithmic density weights & $\Log$ shells | `logWeight`, `HasLogDensityZero`, `HasLogDensityOne` (`LogarithmicDensity.lean`) | Exact |
| **Theorem 1.3** | For every $f : \mathbb{N}+1 \to \mathbb{R}$ with $f \to +\infty$, $\Col_{\min}(N) < f(N)$ for log-a.e. $N$ | `CollatzSynthesis.tao_theorem_1_3`, `tao_theorem_1_3_compl`, `tao_almost_bounded_orbits` (`TaoSection3Theorem31.lean`) | Exact (`f : ℕ → ℝ`, strict `<`, derived directly from **Theorem 3.1**) |
| **Conjecture 1.5** | Every odd $N \ge 1$ reaches $1$ under $\Syr$ | `CollatzSynthesis.tao_conjecture_1_5` (`Tao2022Paper.lean`) | Exact |
| **Theorem 1.6** | For every $f \to +\infty$, $\Syr_{\min}(N) < f(N)$ for log-a.e. odd $N$ | `CollatzSynthesis.tao_theorem_1_6_odd` (`TaoSection3Theorem31.lean`) | Exact (`f : ℕ → ℝ`, strict `<`, derived directly from **Theorem 3.1**) |
| **Definition 1.7** | Geometric variables $\Geom(2)^n$ | `geomExpect`, `geomTupleExpect`, `geomRealTupleExpect` | Exact |
| **Proposition 1.11** | Stabilisation of first passage (`optTvDist` & escape mass $\ll (\log x)^{-c}$) | `CollatzSynthesis.tao_proposition_1_11` / `syracuse_first_passage_stabilization` | Exact |
| **Lemma 1.12** | Recursive formula for $\Syr(\mathbb{Z}/3^{n+1}\mathbb{Z})$ | `CollatzSynthesis.tao_lemma_1_12_fourier_recurrence` (`syracCharAt_succ_eq_finset`) | Fourier-space equivalent |
| **Proposition 1.14** | Fine-scale oscillation decay $\Osc_{m,n} \ll_A m^{-A}$ | `CollatzSynthesis.tao_proposition_1_14` (`TaoSection6Reduction.lean`) | Exact (via Plancherel, Lemma 6.2 & Corollary 6.3) |
| **Proposition 1.17** | Superpolynomial Fourier decay $\ll_A n^{-A}$ for $3 \nmid \xi$ | `CollatzSynthesis.tao_proposition_1_17` (`TaoSection7Monotonicity.lean`) | Exact (via Prop 7.8 monotonicity & Prop 7.3) |
| **Lemma 2.1** | Forward/backward Syracuse affine bijection & unique `2`-adic cylinders | `tao_lemma_2_1_forward`, `tao_lemma_2_1_backward`, `tao_lemma_2_1_cylinder` | Exact |
| **Lemma 2.2** | Random-walk CLT local limit & Chernoff tails (`tao_lemma_2_2_tail`, `tao_lemma_2_2_pointwise`, plus `Geom(2)^m` forms) | `tao_lemma_2_2_tail`, `tao_lemma_2_2_pointwise` (`TaoLemma22Chernoff.lean`), `tao_lemma_2_2_chernoff_*` | Exact general `Fin d → ℤ` + `Geom(2)^m` |
| **Theorem 3.1** | Quantitative escape bound $\ll (\log N_0)^{-c}$ at finite $x, N_0 \ge 2$ & reduction to Thm 1.3/1.6 | `tao_theorem_3_1_syracuse`, `tao_theorem_3_1_collatz` (`TaoSection3Theorem31.lean`), `tao_section_3_*` | Exact quantitative $(\log N_0)^{-c}$ rate |
| **Lemma 4.1** | Exponential upper-tail bound on $\sum v_2(3 x_i + 1)$ over odd shells | `tao_lemma_4_1_tail_bound` (`oddShell_sumSyracuseVal_gt_le`) | Exact quantitative shell version |
| **Lemma 6.2** | Injectivity of Syracuse offset map & rational $\sum_{r<m} 3^r / 2^{A_{r+1}}$ | `tao_lemma_6_2_injectivity`, `tao_lemma_6_2_injectivity_rat` (`TaoSection6Reduction.lean`) | Exact ($\mathbb{N}$ & $\mathbb{Q}$ formulations) |
| **Corollary 6.3** | Fine-scale $\ell^1$ separation $\ll_A m^{-A}$ on $0.9n \le m \le n \le k$ | `tao_corollary_6_3_separation` (`TaoSection6Reduction.lean`) | Exact (via Parseval, Prop 1.17 & Lemma 6.2) |
| **Proposition 7.1** | Paired geometric upper bound on character shift expectations | `tao_proposition_7_1` (`TaoSection7Monotonicity.lean`) | Exact |
| **Lemma 7.2** | White-point attenuation bound ($\le \rho < 1$) | `tao_lemma_7_2` (`geomPairFactor_white_three_le`) | Exact |
| **Proposition 7.3** | Renewal process encounters many white points ($\ll_A n^{-A}$) | `tao_proposition_7_3` (`TaoSection7Monotonicity.lean`) | Exact (via Hold/Stop & Lemmas 7.9–7.10) |
| **Lemma 7.4** | Canonical black wall structure & white moat separation | `tao_lemma_7_4_wall`, `tao_lemma_7_4_moat` (`TaoSection7Triangles.lean`) | Exact |
| **Lemma 7.6** | Holding-time `holdPMF` convolution concentration around $(4m, 16m)$ | `tao_lemma_7_6_hold` (`TaoSection7HoldingTime.lean`) | Exact (via Lemma 2.2) |
| **Lemma 7.7** | Stopped holding-time `stopAt` local & Chernoff concentration around $(r, 4r)$ | `tao_lemma_7_7_stop` (`TaoSection7HoldingTime.lean`) | Exact (via Lemma 7.6) |
| **Proposition 7.8** | Monotonicity recursion `taoQMon n ξ J q m ≤ (1/2)^{32A+32} taoQMon ... (m-1)` | `tao_proposition_7_8_mono` (`TaoSection7Monotonicity.lean`) | Exact (`taoQ` / `taoQSup` / `taoQMon` at `n = 2J`) |
| **Lemma 7.9** | Many triangles force white points (supermartingale bound) | `tao_lemma_7_9_many_triangles_white` (`TaoSection7Monotonicity.lean`) | Exact |
| **Lemma 7.10** | Rare large triangles from stopped holding times | `tao_lemma_7_10_large_triangles` (`TaoSection7Monotonicity.lean`) | Exact (via Lemma 7.7) |

## Faithfulness & Proof Architecture

1. **Exact Main Theorems (`tao_theorem_1_3`, `tao_theorem_1_6_odd`, `tao_proposition_1_11`, `tao_proposition_1_14`, `tao_proposition_1_17`):**
   Every statement in this repository uses only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), zero `sorryAx`, and zero `Lean.ofReduceBool`. Both Theorem 1.3 (`Col_min(n) < f(n)`) and Theorem 1.6 (`Syr_min(n) < f(n)`) are proved for arbitrary real-valued functions `f : ℕ → ℝ` tending to `+∞`, with `Real.log` normalization matching Tao's paper.
2. **Faithful Section-by-Section Architecture (Sections 1–7):**
   - **Section 2 ([TaoLemma22Chernoff.lean](CollatzAnalytic/TaoLemma22Chernoff.lean)):** General `Fin d → ℤ` non-degenerate exponential-tail random-walk CLT/Chernoff concentration (`tao_lemma_2_2_tail`, `tao_lemma_2_2_pointwise`).
   - **Section 3 ([TaoSection3Theorem31.lean](CollatzSynthesis/TaoSection3Theorem31.lean)):** Quantitative **Theorem 3.1** (`O((log N₀)^{-c})` uniform escape bound at finite `N₀, x ≥ 2`) from **Proposition 1.11**, deriving **Theorem 1.3** and **Theorem 1.6** via Tao's monotone lower envelope $\tilde f(x) = \inf_{N \ge x} f(N)$.
   - **Section 5 ([TaoAlmostBoundedProof.lean](CollatzSynthesis/TaoAlmostBoundedProof.lean)):** Direct $6$-step $\ell^1$ coupling from `oddShell` logarithmic measure to `K_coarse` establishing **Proposition 1.11** (`syracuse_first_passage_stabilization`).
   - **Section 6 ([TaoSection6Reduction.lean](CollatzAnalytic/TaoSection6Reduction.lean)):** Discrete Fourier transform, Parseval (`parseval_zmodFT`), rational offset injectivity (**Lemma 6.2**, `tao_lemma_6_2_injectivity_rat`), **Corollary 6.3** (`tao_corollary_6_3_separation` on $0.9 n \le m \le n \le k$), and **Proposition 1.14** (`tao_proposition_1_14`) derived from **Proposition 1.17**.
   - **Section 7 ([TaoSection7Triangles.lean](CollatzAnalytic/TaoSection7Triangles.lean), [TaoSection7HoldingTime.lean](CollatzAnalytic/TaoSection7HoldingTime.lean), [TaoSection7Monotonicity.lean](CollatzAnalytic/TaoSection7Monotonicity.lean)):** Canonical black walls & white moats (**Lemma 7.4**), holding-time `holdPMF` & stopped `stopAt` concentration (**Lemmas 7.6–7.7** via Lemma 2.2), triangle-exit supermartingale & stopped-time rare large triangles (**Lemmas 7.9–7.10**), stagewise monotonicity recursion (**Proposition 7.8**, `taoQ` / `taoQMon`), **Proposition 7.3**, **Proposition 7.1**, and **Proposition 1.17**.

## Build & Verification

```bash
lake build
```

All `#print axioms` checks at the bottom of [Tao2022Paper.lean](CollatzSynthesis/Tao2022Paper.lean) report only `[propext, Classical.choice, Quot.sound]`.

## AI Assistance Disclosure & License

- **AI-assisted formalization:** Authored using Claude / Gemini-class LLM tooling under human mathematical review; verified cleanly by the Lean 4 (`v4.36.0`) kernel without `sorry`, custom axioms, or `native_decide`.
- **License:** Apache-2.0 (see [LICENSE](LICENSE)).

<!-- APAF Bioinformatics | Tao2022/README.md | Approved | 2026-12-01 -->

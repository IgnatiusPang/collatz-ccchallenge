# Monks (2006) — Standalone Lean 4 (`v4.36.0`) Formalisation

Standalone Lean 4 (`v4.36.0` + Mathlib) formalisation of:

- **Paper:** K. M. Monks, *"The sufficiency of arithmetic progressions for the 3x+1 conjecture"*, *Proceedings of the American Mathematical Society* **134**(10) (2006), 2861–2872 (key `monks2006` in [`../references.md`](../references.md)).

## Paper-to-Lean 4 Theorem Mapping

| Paper Statement (`monks2006`) | Lean 4 Symbol (`CollatzAnalytic.MonksAPSufficiency`) | Scope & Notes |
| :--- | :--- | :--- |
| Compressed map $T$ & standard Collatz map | `shortcutT`, `collatzStep`, `shortcutT_embeds_collatz` | Stepwise bridge between `shortcutStep` and `collatzStep` |
| Reverse reachability & merging | `BacktrackReach`, `ShortcutBacktrackReach`, `MergesWith`, `CollatzMergesWith` | Both ancestor reachability (`3 ∤ x`) and orbit merging (`∀ x ≥ 1`) |
| Elementary ancestor lifts | `even_pow_ancestor_lift`, `odd_branch_ancestor_lift` | $T^k(2^k y) = y$ and odd $(2^{k+1}y - 1)/3$ lift |
| **Lemma 2.1** (Wirsching Lemma 2.17) | `monks_lemma_2_1` | $s \in \mathcal{E}(x) \implies T^{\|s\|}(v_s(x)) = x$ |
| **Lemma 2.2** (Wirsching Lemma 2.13) | `monks_lemma_2_2` | Explicit rational formula $v_s(x) = c(s) x - r(s)$ |
| **Lemma 2.3** (Wirsching Corollary 2.10) | `monks_lemma_2_3` | Concatenation law $v_{s \cdot t} = v_s \circ v_t$ |
| **Lemma 2.4** (Wirsching Lemma 2.16) | `monks_lemma_2_4`, `isAdmissible_right_of_concat` | Terminal-part and suffix admissibility preservation |
| **Lemma 2.5** (Wirsching Lemma 3.4) | `monks_lemma_2_5` | $x \not\equiv 0 \pmod 3 \iff \exists s \in \mathcal{E}(x),\ 1 \le l(s)$ |
| **Lemma 2.6** (Misiurewicz–Rodrigues Thm. 5.1) | `monks_lemma_2_6` | Exact subgroup characterisation $G \le \mathrm{Perm}(\mathbb{R})$ |
| **Lemma 2.7** (Bernstein 1994) | `monks_lemma_2_7` | Strictly increasing $t_1 < \dots < t_h < n$ solving $\sum 2^{t_i} \tau^i \equiv a \pmod{2^n}$ |
| **Lemma 3.1** (Group $G_b$ on $\mathbb{Z}/b\mathbb{Z}$) | `monks_lemma_3_1` | Permutation group characterisation for $\gcd(b, 6) = 1$ |
| **Lemma 3.2** | `monks_lemma_3_2` | Every $x \ge 1$ has a forward iterate $T^k(x) \not\equiv 0 \pmod 3$ |
| **Lemma 3.3** | `monks_lemma_3_3` | $s \in \mathcal{E}(q) \iff q \equiv q_0 \pmod{3^{l(s)}}$ with $3 \nmid q_0$ |
| **Lemma 3.4** & LTE primitive root | `two_primitive_root_three_pow`, `monks_lemma_3_4` | $2$ is a primitive root mod $3^m$ for all $m \ge 1$; $s \cdot (k) \in \mathcal{E}(y)$ |
| **Lemma 3.5** | `monks_lemma_3_5_i`, `monks_lemma_3_5_ii` | Exponent-sequence realisation and surjectivity of $r(s)$ on $\mathbb{Z}/b\mathbb{Z}$ |
| **Lemma 3.6** | `monks_lemma_3_6`, `monks_lemma_3_6_of_not_dvd_three` | $2^n b \mid z$ and $3 \nmid z$ with $x$ merging with $z$ |
| **Lemma 3.7** | `monks_lemma_3_7` | Congruence $p \equiv p_0 \pmod{3^{l(s)+m}}$ gives $v_s(p) \equiv q_0 \pmod{3^m}$ (`1 ≤ l(s)`) |
| **Lemma 3.8** | `monks_lemma_3_8`, `monks_lemma_3_8_of_not_dvd_three` | Simultaneous congruences mod $2^n b$ and $3^m$ |
| **Theorem 1.1** | `monks_theorem_1_1`, `monks_theorem_1_1_coprime3_ancestor`, `monks_ap_sufficiency_iff`, `monks_ap_sufficiency_pos_iff` | Unconditional sufficiency of every $A + B\mathbb{N}$ ($B \ge 1$) |
| **Corollary 1.2** & **Corollary 1.3** | `monks_corollary_1_2`, `monks_corollary_1_3` | Divergent Orbits and Nontrivial Cycles sufficiency for all $A + B\mathbb{N}$ |
| Minimal AP & `> 2^27` witness | `monks_minimal_ap_9_14_sufficient`, `monks_above_sieve_witness`, `monks_ap_no_ancestor_when_three_dvd_B` | `9 + 14·ℕ` sufficiency, explicit ancestor `9 + 14 * 5681173` reaching `2^28 + 1`, and `1 + 3·ℕ` pure-ancestor obstruction at `3` |

## Audit Notes & Disclosures

- **Boundary Precision in Lemma 3.7 and Theorem 1.1:** In `monks_lemma_3_7`, the condition $3 \nmid p_0$ relies on $1 \le l(s)$ (as used in Lemma 3.8); when $l(s) = 0$ and $3 \mid q_0$ ($m \ge 1$), $v_s(p) = 2^{s_0} p \equiv q_0 \pmod{3^m}$ forces $3 \mid p$. Likewise, in Theorem 1.1, choosing target congruence $A + B$ with $r B > A + B$ guarantees $k \ge 1$ cleanly even when $A = 0$.
- **Zero Custom Axioms / Zero `sorry`:** Confirmed via compile-time `#print axioms` in [`Monks2006.lean`](Monks2006.lean) (`[propext, Classical.choice, Quot.sound]` or subsets; zero `sorryAx`, zero `Lean.ofReduceBool`).

## Build & Verify

```bash
cd Monks2006
lake build
```

## License

Apache-2.0 ([LICENSE](LICENSE)); see [`NOTICE`](NOTICE) and [`CITATION.cff`](CITATION.cff).

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-02 -->

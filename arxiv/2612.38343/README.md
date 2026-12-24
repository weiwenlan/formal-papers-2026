# Formalization of `arxiv:2612.38343`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Menghan Ma, Buze Guo, Qinghai Liu and Yanmei Hong, *Rainbow
pancyclicity in a graph collection under Ore's condition*, `arXiv:2612.38343v1`. For a
collection `G = {G₁, …, Gₙ}` of graphs on a common `n`-vertex set `V`, a subgraph is rainbow if
its edges can be coloured injectively by indices `i` with each edge lying in its `Gᵢ`. The paper
proves a rainbow version of Bondy's theorem (Theorem 1.2): if `σ₂(Gᵢ) ≥ n` for every `i`, then
`G` is rainbow pancyclic, or `n` is even and `G₁ = ⋯ = Gₙ = K_{n/2,n/2}`. The proof combines a
rainbow Ore theorem (Theorem 3.1, which answers Problem 1.1), proved by colour exchanges and
switches on Hamiltonian cycles, with a descent lemma (Lemma 4.1) that shortens a rainbow
`r`-cycle `C` to a rainbow `(r-1)`-cycle with at most two vertices outside `V(C)`. Every
numbered result, every numbered equation, the example in Section 1 and both remarks of
Section 5 are formalized, including Corollary 2.1, which the paper quotes from Li, Li and Li
and which is proved here.

## Source & Attribution

- **Title**: *Rainbow pancyclicity in a graph collection under Ore's condition*
- **Author(s)**: Menghan Ma, Buze Guo, Qinghai Liu, Yanmei Hong
- **Copyright**: Copyright © 2026 Menghan Ma, Buze Guo, Qinghai Liu and Yanmei Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2612.38343 (`arXiv:2612.38343v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean 4 formalization license:** Apache-2.0.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Theorem 1.2 (main theorem) | `Papers.arxiv_2612_38343.theorem_1_2` |
| Theorem 3.1 (rainbow Ore theorem) | `Papers.arxiv_2612_38343.theorem_3_1` |
| Problem 1.1 (answered by Theorem 3.1) | `Papers.arxiv_2612_38343.Problem_1_1`, `Papers.arxiv_2612_38343.problem_1_1_answer` |
| Lemma 4.1 (descent lemma) | `Papers.arxiv_2612_38343.lemma_4_1` |
| Theorem 1.1 (Bondy; cited) | `Papers.arxiv_2612_38343.theorem_1_1` |
| Corollary 2.1 (Li, Li and Li; cited) | `Papers.arxiv_2612_38343.corollary_2_1` |
| Remark 5.1 | `Papers.arxiv_2612_38343.remark_5_1`, `Papers.arxiv_2612_38343.remark_5_1_sharp`, `Papers.arxiv_2612_38343.remark_5_1_pancyclic` |
| Remark 5.2 | `Papers.arxiv_2612_38343.remark_5_2` |

## Section Map

| Module | Content |
| :--- | :--- |
| `Papers/arxiv_2612_38343/Basic.lean` | Section 1 and Section 2 definitions: rainbow edge sets, rainbow `k`-cycles, (rainbow) pancyclicity, `σ₂`, `K_{A,B}` |
| `Papers/arxiv_2612_38343/Seq.lean` | Proof infrastructure: rainbow cycles and paths as periodic vertex/colour sequences (`RCyc`, `RPath`) |
| `Papers/arxiv_2612_38343/Bridge.lean` | Proof infrastructure: `RCyc`/`RPath` versus Mathlib walks in the complete graph |
| `Papers/arxiv_2612_38343/Cor21.lean` | Corollary 2.1 (proved from scratch) |
| `Papers/arxiv_2612_38343/Switch.lean` | Section 2: `s_i(e)`, `χ_i(e)`, Eq. (1), the switch operation, Eqs. (2) and (3) |
| `Papers/arxiv_2612_38343/Triple.lean` | Definition 3.1 and the extension assertion that follows it |
| `Papers/arxiv_2612_38343/Thm31a.lean` | Proof of Theorem 3.1: triples on cycle sequences, the first triple, Claim 3.1 |
| `Papers/arxiv_2612_38343/Thm31b.lean` | Proof of Theorem 3.1: `B(q)`, Eq. (4), Claim 3.2, the final step, Theorem 3.1 |
| `Papers/arxiv_2612_38343/Lem41a.lean` | Proof of Lemma 4.1: the colours `bᵢ`, Eqs. (5)–(10) and the double count |
| `Papers/arxiv_2612_38343/Lem41b.lean` | Proof of Lemma 4.1: Eq. (11), Claims 4.1 and 4.2 |
| `Papers/arxiv_2612_38343/Lem41c.lean` | Proof of Lemma 4.1: Claim 4.3, the final step, Lemma 4.1 |
| `Papers/arxiv_2612_38343/Main.lean` | Theorem 1.2, Problem 1.1, Theorem 1.1 |
| `Papers/arxiv_2612_38343/Intro.lean` | The example of Section 1, and a non-vacuity witness for Theorem 1.2 |
| `Papers/arxiv_2612_38343/Remarks.lean` | Remarks 5.1 and 5.2 |

## Paper-to-Lean Correspondence

All declarations are in namespace `Papers.arxiv_2612_38343`. The colours `[n]` are `Fin n`;
`V` is a finite type with `Fintype.card V = n`. Indices of cycle vertices and colours start at
`0` (the paper's `v₁` is `v 0`).

| Paper item | Lean declaration | Faithful? / Notes |
| :--- | :--- | :--- |
| Section 1, rainbow subgraph (partial `G`-transversal / `G`-transversal) | `IsRainbow` | Yes, for edge sets of walks in the complete graph on `V`: an injection `φ` into the colours with `e ∈ E(G_{φ(e)})`. |
| Section 1, rainbow `k`-cycle; rainbow pancyclic; pancyclic | `HasRainbowCycle`, `IsRainbowPancyclic`, `IsPancyclic` | Yes; a `k`-cycle is a `Walk.IsCycle` of length `k`. |
| Section 1, `σ₂(G)` (`+∞` if `G` is complete) | `sigma2`, `le_sigma2_iff` | Yes: an `ℕ∞`-valued infimum, `⊤` when `G` is complete. |
| Section 1, `K_{A,B}` and "`G₁ = ⋯ = Gₙ = K_{n/2,n/2}`" | `completeBipartiteOn` | Yes: `∃ A, |A| = |V \ A| = n/2 ∧ ∀ i, Gᵢ = K_{A, V \ A}`, as the paper explains after Theorem 1.2. |
| Theorem 1.1 (Bondy; cited) | `theorem_1_1` | Yes; derived from Theorem 1.2 with `G₁ = ⋯ = Gₙ = G`. |
| Problem 1.1 | `Problem_1_1`, `problem_1_1_answer` | Yes: the affirmative answer, for vertex types in any universe `u`. |
| Section 1, the example (`V = [n]`, `n ≥ 5`, `Gᵢ` = `K_{V \ {i}}` plus `i(i+1)`, `i(i+2)`) | `exGraph`, `deltaG`, `intro_example` | Yes: `σ₂(Gᵢ) = n`, `δ_G(x) = 2`, the edge facts, `m_G(x, y) = 2`, `δ_G(x) + δ_G(y) = 4 < n` and `Σ δ_G(x) = 2n < ⌈n²/2⌉ - 1`. |
| Theorem 1.2 | `theorem_1_2` | Yes. Non-vacuity: `exGraph_rainbowPancyclic` (the example above satisfies the hypothesis and is rainbow pancyclic). |
| Corollary 2.1 (Li, Li and Li, Corollary 2.2; cited) | `corollary_2_1` | Yes (`n ≥ 1`); proved here. |
| Section 2, `col(e)`, `s_i(e)`, `χ_i(e)` | `sdeg`, `chi` (with `e ∈ (G i).edgeSet` for `i ∈ col(e)`) | Yes. |
| Eq. (1) | `le_sdeg` | Yes. |
| Section 2, the switch `xuC⁻yvCx` and `{X_q, Y_q} ∩ (E(C) \ {t, q}) = ∅` | `RCyc.exists_switch`, `RCyc.isSwitch`, `IsSwitch` | Yes; see Notes on the direction of `C`. |
| Eq. (2) | `IsSwitch.deg` (field), from `RCyc.isSwitch` | Yes. |
| Eq. (3) | `RCyc.count_switch` | Yes. |
| Definition 3.1 | `IsTripleWith`, `IsTriple`, `Chain` | Yes; the ordering `e₁, …, e_m` is `o 0, …, o (m-1)`. |
| Section 3, assertion after Definition 3.1 (the extensions `φ_j`) | `IsTripleWith.exists_ext` (core: `ext_aux`) | Yes. |
| Theorem 3.1 | `theorem_3_1` | Yes. |
| Proof of Theorem 3.1, first paragraph (a triple with `|R| = 1`) | `exists_tri` | Yes. |
| Claim 3.1 | `claim_3_1` | Yes. |
| Proof of Theorem 3.1, the choice of `(R, t, Q)` with `|R|`, then `|F|` maximal; `B(q)` | `Opt`, `exists_opt`, `Tri.F`, `Tri.B` | Yes. |
| Eq. (4) | `Tri.sum_B` | Yes. |
| Claim 3.2 | `Tri.claim_3_2` | Yes. |
| Proof of Theorem 3.1, final paragraph | `Tri.final_triple`, `Tri.opt_false` | Yes. |
| Lemma 4.1 | `lemma_4_1` | Yes, in contrapositive form (see Notes). |
| Proof of Lemma 4.1, the colours `aᵢ`, `bᵢ`, `b` | `BCond`, `RCyc.exists_bcond` | Yes. |
| Proof of Lemma 4.1, `vᵢvᵢ₊₂ ∉ E(G_{aᵢ}) ∪ E(G_{bᵢ})` | `RCyc.not_adj_skip` | Yes. |
| Eq. (5) | `RCyc.lower` | Yes. |
| Eq. (6) and the two inequalities before it | `RCyc.cross`, `RCyc.X_le` | Yes. |
| Eq. (7) | `RCyc.sum_D` | Yes. |
| Eqs. (8) and (9) | `RCyc.ext_one`, `RCyc.ext_two` | Yes. |
| Eq. (10) and the double count `2nr ≤ Σ Dᵢ(V) ≤ 2nr` | `RCyc.count` | Yes, including the resulting equalities. |
| Eq. (11) | `RCyc.recolor` | Yes. |
| Claim 4.1 | `RCyc.claim_4_1` (with `RCyc.shift`, `RCyc.all_shift`) | Yes. |
| Claim 4.2 | `RCyc.claim_4_2` | Yes: `r` is even and `vₓv_y ∈ E(G_c)` iff `x + y` is odd. |
| Claim 4.3 | `RCyc.claim_4_3` | Yes; the proof differs (see Notes). |
| Proof of Lemma 4.1, final paragraph | `RCyc.all_par`, `RCyc.par_adj`, `eq_completeBipartiteOn` | Yes. |
| Remark 5.1 | `pendantGraph`, `remark_5_1`, `remark_5_1_sharp`, `remark_5_1_pancyclic` | Yes, with `n = m + 2`; `remark_5_1_sharp` shows that neither conclusion of Theorem 1.2 holds for this example. |
| Remark 5.2 | `kPlusEdge`, `kz`, `kz'`, `remark_5_2`, `kPlusEdge_odd`, `kPlusEdge_ne` | Yes, with `r = 2t`, `n = 2t + 4`; `kPlusEdge_odd` is "every odd cycle in `G` contains `zz'`". |

## Formalization Notes

- **Cycles as walks.** A cycle or path "with `V(H) ⊆ V`" is a walk in the complete graph `⊤`
  on `V`, and "rainbow" is a property of its edge set (`IsRainbow`). Theorem 1.1 is about cycles
  in a single graph `G`; they are obtained by `Walk.transfer`.
- **Cyclic sequences.** Inside the proofs, a rainbow `r`-cycle is an `RCyc G r`: an
  `r`-periodic vertex sequence `v : ℕ → V` and colour sequence `a : ℕ → ι`, injective on
  `[0, r)`, with `v m v (m+1) ∈ E(G_{a m})`. Subscripts modulo `r` become plain natural-number
  indices. `Bridge.lean` proves that this notion agrees with `HasRainbowCycle`
  (`hasRainbowCycle_iff`), with the same vertex set.
- **Direction of `C` in switches.** The paper fixes a direction of `C` and sometimes reverses
  it. `RCyc.isSwitch` records the properties of a switch in a form symmetric in `X_q`, `Y_q`
  (`IsSwitch`), which replaces the reversal.
- **Bijections in Definition 3.1.** In the proof of Theorem 3.1 (`Tri`), the bijection
  `φ : E(C) \ {t} → [n] \ {i}` is replaced by an injection avoiding `i`, which is equivalent by
  counting; `IsTripleWith` itself uses `Set.BijOn` as in the paper.
- **Lemma 4.1.** The paper states: unless `G` consists of `n` copies of the same `K_{n/2,n/2}`,
  every rainbow `r`-cycle `C` (`r ∈ [4, n]`) admits a rainbow `(r-1)`-cycle `C'` with
  `|V(C') \ V(C)| ≤ 2`. `lemma_4_1` states the equivalent contrapositive: if no such `C'`
  exists, then `n` is even and `G₁ = ⋯ = Gₙ = K_{n/2,n/2}`. The standing assumptions of
  Sections 2–4 (`n ≥ 3`, `σ₂(Gᵢ) ≥ n`) are explicit hypotheses.
- **Claim 4.3.** The paper shows that a vertex `z ∉ V(C)` cannot have neighbours on `C` in both
  `A₀` and `B₀` by an `(r-2)`-path through `K_{A₀,B₀}`. The Lean proof uses the
  `(r-1)`-cycles `a z v_q v_{q+1} ⋯ v_{q+r-4} a` (`RCyc.cyc`) to show that `z` has no two
  consecutive neighbours on `C`, which yields the same conclusion.
- **Theorem 1.2.** The paper takes the largest `k ∈ [3, n-1]` without a rainbow `k`-cycle; the
  Lean proof runs the same argument as a downward induction from the rainbow Hamiltonian cycle
  of Theorem 3.1 (`hasRainbowCycle_pred`, `hasRainbowCycle_sub`).
- **Corollary 2.1.** It is quoted from Li, Li and Li without proof; it is proved here
  (`corollary_2_1`) by extending a longest rainbow path. The Hamiltonian path is a
  `Walk.IsHamiltonian` walk in `⊤`.
- **Remarks.** Remark 5.1 is stated for `V = Option (Fin (m + 1))` (`n = m + 2 ≥ 3`), `v = none`
  joined to `some 0`. Remark 5.2 is stated for `V = Fin 2 × Fin (t + 2)` (`r = 2t ≥ 4`), with
  `A = {0} × Fin (t + 2)`, `B = {1} × Fin (t + 2)`, `z = (0, 0)`, `z' = (0, 1)`. The "best possible"
  claims are the concrete facts listed in `remark_5_1_sharp` and `remark_5_2`;
  `kPlusEdge_ne` shows that the graph of Remark 5.2 is not `K_{n/2,n/2}`, so Lemma 4.1 applies
  to it.
- **The example of Section 1.** `m_G(x, y) = 2` is stated as: a rainbow path of order `2` joins
  `x` and `y`, and every walk joining distinct `x, y` has order at least `2`. `⌈n²/2⌉` is
  `(n² + 1) / 2`.
- **Not formalized (quoted from the literature).** The results of Dirac, Ore, Joos–Kim,
  Li–Luo, Li–Wang–Yan, Chen–Lin, Chen–Zhang and Li–Li that the introduction cites, and the
  observation about `P + xy` attributed to Li and Luo, are not used in the proofs and are not
  formalized.
- **Axioms.** No `sorry`, no `native_decide`; only the standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`).

# Formalization of `arxiv:2612.14138`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Status: partial.** The main result (Theorem 1) is **stated** in Lean but **not proved**. What is
proved (`sorry`-free, standard Lean axioms only) is the combinatorial reduction surrounding it and
the self-contained elementary steps of its proof; see [Formalization Notes](#formalization-notes)
for exactly what is and is not covered.

## Source & Attribution

- **Title**: *Slicing the hypercube requires n^{8/9} hyperplanes*
- **Author(s)**: Xinyuan Xie
- **Copyright**: Copyright © 2026 Xinyuan Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2612.14138 (`arXiv:2612.14138v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean license**: the Lean 4 formalization is licensed under Apache-2.0.

## Main Results

| Source Result | Lean Declaration | Status |
| :--- | :--- | :--- |
| Theorem 1 | `Papers.arxiv_2612_14138.Theorem1` (and the equivalent `Theorem1Family`) | statement only, **not proved** |

## Module Map

| Module | Paper section | Content |
| :--- | :--- | :--- |
| `Papers/arxiv_2612_14138/Defs.lean` | Section 1 | vertices, edges, hyperplanes, slicing, `S(n)`, `S(n) ≤ n`, statement of Theorem 1 |
| `Papers/arxiv_2612_14138/Reduction.lean` | Sections 2 and 5 | face equations, perturbation to nonzero coefficients, hyperplanes missing a face, the closing unsliced-edge argument |
| `Papers/arxiv_2612_14138/SignChoice.lean` | Lemma 2, Section 5 | coefficient bound `\|v_j\| ≤ W √h` of Lemma 2; the sign choice and Eq. (12) |
| `Papers/arxiv_2612_14138/Blocks.lean` | proof of Lemma 4 | reserved coordinates: at most one sign pattern meets the free cube |
| `Papers/arxiv_2612_14138/Iteration.lean` | proof of Lemma 3, Section 5 | uniqueness of the fixed point; the weights `q_t` and Eq. (11) |
| `Papers/arxiv_2612_14138/Parameters.lean` | Section 5 | parameter arithmetic, the right-hand side of Eq. (14), the exponent `8/9` |

## Paper-to-Lean Correspondence

Numbers are those of the compiled PDF (Theorem 1, Lemmas 2–4, Eqs. (1)–(14)).

| Paper | Lean declaration | Faithful? | Notes |
| :--- | :--- | :--- | :--- |
| Definition of *slices* and `S(n)` (Section 1) | `Hyperplane.Slices`, `SlicesAllEdges`, `sliceNumber` | yes | endpoints strictly on opposite sides; hyperplanes have nonzero normal |
| `S(n) ≤ n` via coordinate hyperplanes (Section 1) | `sliceNumber_le`, `slicesAllEdges_coord` | yes | proved |
| Theorem 1 | `Theorem1`, `Theorem1Family`, `theorem1_iff_family` | statement yes | `∃ c C > 0, ∃ n₀, ∀ n ≥ n₀, c n^{8/9} / (log n)^C ≤ S(n)`; **not proved**; the equivalence of the two phrasings is proved |
| Section 2: perturbing coefficients to be nonzero | `exists_normal_ne_zero_preserving` | yes | proved |
| Section 2: equation of `Hᵢ` on a face, `⟨vᵢ, x⟩ = λᵢ` | `Hyperplane.faceOffset`, `Hyperplane.eval_eq_face` | yes | proved |
| Lemma 2, last assertion `\|v_j\| ≤ W √hᵢ` | `abs_le_mul_sqrt_lev` | yes | proved |
| Lemma 2, rounding bound Eq. (1) | — | no | not formalized (needs Banaszczyk's theorem) |
| Lemma 3 (matrix decomposition), Eqs. (2)–(5) | `eq_of_isFixedPt_of_sqrt_subhomogeneous` | partial | only the uniqueness of the positive fixed point, for an abstract monotone map with `T(cD) ≤ √c T(D)`; existence, Eqs. (2)–(5) and the bound on fixed coordinates are not formalized |
| Lemma 4 (one Gaussian step), Eqs. (6)–(10) | `sign_pattern_unique`, `sign_pattern_unique_of_four_mul_lt` | partial | only the deterministic "at most one reserved sign pattern meets the free cube" step; the Gaussian, Kolmogorov and Chernoff estimates are not formalized |
| Section 5: weights `q_{t+1} = R √q_t`, Eq. (11) | `qSeq_eq_rpow`, `sum_div_qSeq_le`, `endpoint_bounds`, `two_pow_endpoint_le`, `pow_endpoint_le` | yes | proved for arbitrary `R > 1`, `0 < θ < 1` |
| Section 5: sign choice, Eq. (12) | `final_gap`, `abs_le_abs_dotProduct_correction` | yes | proved for an arbitrary sign vector `e⁰` and arbitrary `B ≻ 0` with `hᵢ > 0` |
| Section 5: Eqs. (13), (14) | `correction_bound_eq`, `correction_bound_le` | partial | only the parameter arithmetic of the right-hand side of Eq. (14) (where `8/9` enters); the probabilistic bounds (13)–(14) are not formalized |
| Section 5: displacement `16 σ R W √L = 1/16` | `displacement_eq` | yes | proved |
| Section 5: closing argument (an unsliced edge) | `not_slicesAllEdges_of_face`, `not_slices_of_missesFace`, `not_slices_of_gap` | yes | proved, with the gap, rounding and coefficient bounds as hypotheses |
| Kolmogorov appendix | — | no | not formalized |

## Formalization Notes

- **Theorem 1 is not proved.** `Theorem1` is a `Prop`-valued definition recording the statement
  faithfully (the exponent `8/9` is not weakened). No theorem in this package asserts
  `Theorem1`. The full proof depends on Banaszczyk's vector-balancing theorem (used for the
  rounding bound Eq. (1) of Lemma 2), the matrix optimization of Lemma 3, and the Gaussian
  perturbation, Kolmogorov and Chernoff estimates of Lemma 4 and Section 5; none of these are
  available in Mathlib and they are not formalized here.
- **What is proved.** The closing argument of Section 5 (`not_slicesAllEdges_of_face`) is
  proved in full, taking as hypotheses exactly the quantitative outputs of the unformalized
  steps: the gap `|⟨vᵢ, X⟩ - λᵢ| ≥ σ √hᵢ` (Eq. (12)), the rounding error
  `|⟨vᵢ, y - X⟩| ≤ C W √(hᵢ L)` (Eq. (1)), the coefficient bound `|vᵢⱼ| ≤ W √hᵢ`, and that
  the remaining hyperplanes miss the face. Eq. (12) itself is proved (`final_gap`) for the
  sign choice of Section 5, and the coefficient bound is proved (`abs_le_mul_sqrt_lev`).
- **Deviations.** `final_gap` is stated for an arbitrary reference sign vector `e⁰` (the paper
  takes `e⁰ᵢ = sgn(⟨vᵢ, X₀⟩ - λᵢ)`; the specialization is `abs_le_abs_dotProduct_correction`).
  The fixed-point step of Lemma 3 is stated for an abstract map with the two properties used in
  the paper. The parameter lemmas of `Parameters.lean` take `C_σ`, `C_W`, `c` as arbitrary positive reals and the exponents
  `α`, `d` as arbitrary reals.
- **Totalization.** In `Theorem1`, for `n ≤ 1` we have `log n = 0` and the left-hand side is
  `0` by Mathlib's conventions (`0 ^ C = 0` for `C > 0`, `x / 0 = 0`). For `n ≥ 2` the
  base `log n` is positive. This is harmless: the statement only concerns `n ≥ n₀` with
  `n₀` chosen existentially, as in "for all sufficiently large `n`".
- **Source discrepancies.** None found. We checked the exponent arithmetic of Section 5
  (`correction_bound_eq`, `correction_bound_le`), the identity `16 σ R W √L = 1/16`, and
  Eq. (12). The proof of Theorem 1 states that the first step succeeds with probability
  `2^{-h}` while Lemma 4 uses `(3/4)^h`; both are consistent in their contexts.
- **Non-vacuity.** `not_slicesAllEdges_of_face`, `final_gap` and
  `sign_pattern_unique_of_four_mul_lt` each have an `example` exhibiting their hypotheses
  jointly satisfied by concrete data.
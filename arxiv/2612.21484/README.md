# Formalization of `arxiv:2612.21484`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dinesh Khurana and Shubham Mittal, *Unit-central rings with stable range
one*, `arXiv:2612.21484v1`. A ring is unit-central if all its units are central, and it has
stable range one if for all `a, b` with `aR + bR = R` some `a + bc` is a unit. The paper
constructs a non-commutative unit-central ring with stable range one, which answers Question 3.4
of Khurana–Marks–Srivastava in the negative and, by Proposition 1.1, refutes a 1958 conjecture of
Herstein on `ξ`-rings. The construction (Construction 2.2) embeds a UFD `R` into a UFD
`R₁ = S⁻¹R[x_(a,b)]` in which every unimodular row of `R` becomes reducible, and iterates this to
a UFD `S(R) = ⋃ Rᵢ` with stable range one (using Lemma 2.1). For `S(F[x, y])` with field of
quotients `K` and partial derivatives `δ₁ = ∂/∂x`, `δ₂ = ∂/∂y`, which vanish on all units
(Corollary 2.3), the ring `T` of matrices `[[a, δ₁(a), m], [0, a, δ₂(a)], [0, 0, a]]` with
`a ∈ S(F[x, y])`, `m ∈ K` is the required ring (Theorem 2.4). Every numbered result and every
claim made in the text of the paper is formalized, except the facts the paper only quotes from
the literature (see Notes).

## Source & Attribution

- **Title**: *Unit-central rings with stable range one*
- **Author(s)**: Dinesh Khurana, Shubham Mittal
- **Copyright**: Copyright © 2026 Dinesh Khurana and Shubham Mittal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2612.21484 (`arXiv:2612.21484v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean 4 formalization license:** Apache-2.0.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Abstract (main result) | `Papers.arxiv_2612_21484.exists_nonCommutative_unitCentral_stableRangeOne` |
| Abstract: answer to [KMS, Question 3.4] | `Papers.arxiv_2612_21484.not_kmsQuestion` |
| Abstract: Herstein's conjecture is false | `Papers.arxiv_2612_21484.not_hersteinConjecture` |
| Proposition 1.1 | `Papers.arxiv_2612_21484.proposition_1_1`, `Papers.arxiv_2612_21484.kmsQuestion_of_hersteinConjecture` |
| Lemma 2.1 | `Papers.arxiv_2612_21484.lemma_2_1_prime`, `Papers.arxiv_2612_21484.lemma_2_1_ufd` |
| Construction 2.2 | `Papers.arxiv_2612_21484.hasStableRangeOne_SR`, `Papers.arxiv_2612_21484.uniqueFactorizationMonoid_SR`, `Papers.arxiv_2612_21484.closure_units_SR`, `Papers.arxiv_2612_21484.adjoin_srU_eq_top` |
| Corollary 2.3 | `Papers.arxiv_2612_21484.algebraicIndependent_corGen`, `Papers.arxiv_2612_21484.adjoin_corGen_eq_top`, `Papers.arxiv_2612_21484.closure_units_cor23`, `Papers.arxiv_2612_21484.IsPDeriv.map_units_eq_zero` |
| Theorem 2.4 | `Papers.arxiv_2612_21484.theorem_2_4` |

## Section Map

| Module | Content |
| :--- | :--- |
| `Papers/arxiv_2612_21484/Basic.lean` | Section 1: unit-central rings, stable range one, `ξ`-rings, Herstein's conjecture and [KMS, Question 3.4] as `Prop`s; homomorphic images; Proposition 1.1; the "tacit" fact used in Theorem 2.4 |
| `Papers/arxiv_2612_21484/Lemma21.lean` | Lemma 2.1 for a chain of subrings `R₁ ⊆ R₂ ⊆ ⋯` exhausting `R` |
| `Papers/arxiv_2612_21484/Step.lean` | Construction 2.2, one step: the rows `(a, b)` (`RowIdx`), `S`, `R₁ = S⁻¹R[x_(a,b)]` (`Step`), `u_(a,b)` (`stepU`), and the claims about `R₁` |
| `Papers/arxiv_2612_21484/Chain.lean` | Construction 2.2: the chain `R = R₀ ⊆ R₁ ⊆ ⋯` (`stage`), `S(R)` (`SR`), stable range one, UFD, unit group |
| `Papers/arxiv_2612_21484/Transcendence.lean` | Construction 2.2: algebraic independence of the `u`'s and the fields of quotients `F(x_(a,b)) = F(u_(a,b))`, `Frac S(R) = F(u's)` |
| `Papers/arxiv_2612_21484/Derivation.lean` | Partial derivatives with respect to a transcendence basis that generates the field (used in Corollary 2.3) |
| `Papers/arxiv_2612_21484/Corollary23.lean` | Corollary 2.3 for `S(F[x, y])` |
| `Papers/arxiv_2612_21484/Theorem24.lean` | The ring `T` (for any injective `ι : A → K` and derivations `δ₁, δ₂`), `π`, its kernel, and Theorem 2.4 |
| `Papers/arxiv_2612_21484/Main.lean` | `F = ℚ`: the main result, the answer to [KMS, Question 3.4], the refutation of Herstein's conjecture |

## Paper-to-Lean Correspondence

All declarations are in namespace `Papers.arxiv_2612_21484`. The paper has no numbered
equations. `R` is a commutative ring (a UFD where the paper assumes one) unless the paper's
statement is about arbitrary rings, in which case Lean's `Ring` (associative, unital, not
necessarily commutative) is used.

| Paper item | Lean declaration | Faithful? / Notes |
| :--- | :--- | :--- |
| Section 1, unit-central ring | `IsUnitCentral` | Yes: every unit lies in `Subring.center`. |
| Section 1, stable range one | `HasStableRangeOne` | Yes: `aR + bR = R` is written `∃ x y, a x + b y = 1` (right unimodular row). |
| Section 1, "a factor ring of a ring with stable range one has stable range one" | `HasStableRangeOne.of_surjective` | Yes, for any surjective ring homomorphism. |
| Section 1, "units lift modulo every ideal in a ring with stable range one" | `exists_isUnit_lift` | Yes, for any surjective ring homomorphism. |
| Section 1, "every homomorphic image of a unit-central ring with stable range one is unit-central with stable range one" | `IsUnitCentral.of_surjective`, `unitCentral_stableRangeOne_of_surjective` | Yes. |
| Section 1, `ξ`-ring (Utumi) | `IsXiRing` | Yes: `∀ x, ∃ c, x² c - x` central. |
| Section 1, Herstein's conjecture [M, p. 714] | `HersteinConjecture`, `IsSubdirectSum`, `IsHersteinComponent`, `IsDivRing` | Yes: every `ξ`-ring (in universe `u`) is a subdirect sum (`R ↪ ∏ R_α` with surjective coordinates) of rings that are division rings or have a central two-sided ideal `P_α` with `P_α = R_α` or `R_α/P_α` a field. |
| Section 1, [KMS, Question 3.4] | `KMSQuestion` | Yes: the positive answer "every unit-central ring with stable range one is commutative", as a `Prop`. |
| Section 1, "a unit-central ring with stable range one is a `ξ`-ring" | `IsUnitCentral.isXiRing` | Yes, by the paper's argument (`x²c + 1 - x` a unit). |
| Proposition 1.1 | `proposition_1_1`, `kmsQuestion_of_hersteinConjecture` | Yes: Herstein's conjecture (as a hypothesis) implies that every unit-central ring with stable range one is commutative. |
| Section 1, "a non-commutative unit-central ring with stable range one settles both in the negative" | `not_kmsQuestion`, `not_hersteinConjecture` | Yes. |
| Lemma 2.1, first part | `lemma_2_1_prime` | Yes: for a monotone chain `Rs : ℕ → Subring R` of UFDs exhausting the commutative ring `R`, irreducibles of `R` are prime. Only `UniqueFactorizationMonoid (Rs i)` is assumed; the proof does not use that the `Rᵢ` are domains. |
| Lemma 2.1, second part | `lemma_2_1_ufd` (with `isDomain_of_chain`) | Yes: if irreducibles of `Rᵢ` stay irreducible in `Rᵢ₊₁`, `R` is a UFD (a domain with unique factorization). |
| Construction 2.2, rows `(a, b)` with `a + br` never a unit, and "this implies `b ≠ 0`" | `RowIdx`, `RowIdx.snd_ne_zero` | Yes: `RowIdx A` records `a`, `b`, `IsCoprime a b` (unimodularity) and `∀ r, ¬IsUnit (a + b r)`. |
| Construction 2.2, `R[x_(a,b)]` is a UFD; `a + bx_(a,b)` irreducible | `StepPoly`, `gen`, `irreducible_gen`, `prime_gen` | Yes: `StepPoly A = MvPolynomial (RowIdx A) A` (one variable per row); UFD from Mathlib. |
| Construction 2.2, `S` and `R₁ = S⁻¹R[x_(a,b)]` | `stepSubmonoid`, `Step`, `stepU` | Yes: `S` is the submonoid generated by the constants `C v` (`v` a unit of `A`) and the `a + bx_(a,b)`; `Step A` is `Localization (stepSubmonoid A)`. |
| Construction 2.2, "`S` is saturated" | `mem_of_mul_mem_stepSubmonoid` | Yes: `f g ∈ S → f ∈ S`. |
| Construction 2.2, "`f/s` is a unit iff `f ∈ S`" | `isUnit_mk'_iff` | Yes. |
| Construction 2.2, "`U(R₁)` is generated by the units of `R` and the `u_(a,b)`" | `closure_units_step`, `stepUnit` | Yes, as an equality of subgroups of `(Step A)ˣ`. |
| Construction 2.2, "the `u_(a,b)` are algebraically independent over `F`" | `algebraicIndependent_stepU_frac` (with `algebraicIndependent_stepU`) | Yes, in any field of fractions `K` of `R₁`, `F` a field of fractions of `R`. |
| Construction 2.2, "the field of quotients of `R₁` is `F(x_(a,b)) = F(u_(a,b))`" | `adjoin_stepU_eq_top`, `adjoin_stepX_eq_top` | Yes: `F(u_(a,b)) = K` and `F(x_(a,b)) = K` as intermediate fields of `K/F`. |
| Construction 2.2, "any irreducible `p` of `R` stays irreducible in `R₁`" | `irreducible_algebraMap_step` | Yes. |
| Construction 2.2, "`R₁` is also a UFD" | `instUniqueFactorizationMonoidStep` | Yes (the paper uses this without proof; it is a localization of a UFD). |
| Construction 2.2, "every unimodular row of `Rᵢ` is reduced in `Rᵢ₊₁`" | `exists_isUnit_add_mul_step` | Yes, for every unimodular row of `A` (if `a + br` is a unit already, take `c = r`). |
| Construction 2.2, the chain `R = R₀ ⊆ R₁ ⊆ ⋯` and `S(R) = ⋃ Rᵢ` | `stage`, `stageMap`, `SR`, `ofStage`, `ofStage_injective`, `ofBase` | Yes, with `S(R)` the direct limit of the chain (see Notes). |
| Construction 2.2, "the union clearly has stable range one" | `hasStableRangeOne_SR` | Yes. |
| Construction 2.2, "`S(R)` is a UFD by Lemma 2.1" | `isDomain_SR`, `uniqueFactorizationMonoid_SR` | Yes, proved by applying `lemma_2_1_ufd` to the images of the `Rᵢ` in `S(R)`. |
| Construction 2.2, "any unit of `S(R)` is a unit of one of the `Rᵢ`" | `exists_units_map_ofStage` | Yes. |
| Construction 2.2, "and is thus generated by units of `R` and the elements `u_(α,β)`" | `closure_units_SR`, `unitGens`, `srUnit` | Yes: the units of `S(R)` are generated by the units of `R` and the `u_(α,β)` adjoined at every stage. |
| Construction 2.2, `R₂`: "`u_(α,β)`, `u_(a,b)` are algebraically independent over `F`" | `algebraicIndependent_srU_frac` (with `algebraicIndependent_srU`, `SRIdx`, `srU`) | Yes, generalized from `R₂` to all the `u`'s of all stages at once. |
| Construction 2.2, "the field of quotients of `S(R)` is `F(u_(α,β) : …)`" | `adjoin_srU_eq_top` | Yes. |
| Corollary 2.3, "the field of quotients of `S(F[x, y])` is `K = F(x, y, u_(α,β))`" | `adjoin_corGen_eq_top`, `corGen` | Yes: `K` is any field of fractions of `S(F[x, y])` (`Fxy F = MvPolynomial (Fin 2) F`). |
| Corollary 2.3, "`x, y, u_(α,β)` are algebraically independent over `F`" | `algebraicIndependent_corGen` | Yes. |
| Corollary 2.3, "the unit group of `S(F[x, y])` is generated by the nonzero elements of `F` and all `u_(α,β)`" | `closure_units_cor23` | Yes. |
| Corollary 2.3, the partial derivatives `δ₁`, `δ₂` on `K` | `IsPDeriv`, `existsUnique_isPDeriv` | Yes: `IsPDeriv F K i δ` says that the `F`-derivation `δ` of `K` maps `x, y` to `δ_{0i}, δ_{1i}` and every `u_(α,β)` to `0`; such a `δ` exists and is unique (built in `Derivation.lean`). |
| Corollary 2.3, "`δ₁(u) = 0` and `δ₂(u) = 0` for any unit `u` of `S(F[x, y])`" | `IsPDeriv.map_units_eq_zero` | Yes. |
| Section 2, "for any ring `R` and ideal `I ⊆ J(R)`, if `R/I` has stable range one so does `R`" | `HasStableRangeOne.of_surjective_of_isUnit_one_add` | Yes: stated for a surjective ring homomorphism `R → S` whose kernel elements `k` all have `1 + k` a unit (equivalent to `ker ⊆ J(R)`; see Notes). |
| Theorem 2.4, the ring `T` | `tMat`, `T`, `mem_T`, `tElem` | Yes: `T` is the subring of `3 × 3` matrices over `K` of the form `tMat a m = [[a, δ₁(a), m], [0, a, δ₂(a)], [0, 0, a]]`; defined for any injective `ι : A →+* K` and derivations `δ₁, δ₂`. |
| Theorem 2.4 (proof), `XY = [[xy, y, 1], [0, xy, x], [0, 0, xy]]`, `YX = [[xy, y, 0], …]`, `XY ≠ YX` | `tElem_x_mul_tElem_y`, `tElem_y_mul_tElem_x`, `tElem_x_mul_tElem_y_ne` | Yes: `X = tMat x 0`, `Y = tMat y 0`, `XY = tMat (xy) 1`, `YX = tMat (yx) 0`. |
| Theorem 2.4 (proof), "`A` is invertible in `T` iff `a` is invertible" | `isUnit_tElem_iff` | Yes. |
| Theorem 2.4 (proof), "then `δ₁(a) = δ₂(a) = 0` and `AB = BA`, so `T` is unit-central" | `isUnitCentral_T` | Yes, for derivations vanishing on the units of `A`; the product formula is `tElem_mul`. |
| Theorem 2.4 (proof), "`π : T → S(F[x, y])` is a ring epimorphism" | `piHom`, `piHom_tElem`, `piHom_surjective` | Yes. |
| Theorem 2.4 (proof), "`Ker(π) = {tMat 0 m}` is a nilpotent ideal" | `piHom_eq_zero_iff`, `tElem_zero_mul_self` | Yes: the kernel is `{tMat 0 m : m ∈ K}`, and its elements multiply to zero pairwise. |
| Theorem 2.4 (proof), "as `T/N ≅ S(F[x, y])` has stable range one, `T` has stable range one" | `hasStableRangeOne_T` | Yes, via the tacit fact above. |
| Theorem 2.4 | `theorem_2_4` | Yes: for `δ₁ = ∂/∂x`, `δ₂ = ∂/∂y` (`IsPDeriv`), `T` has two non-commuting elements, is unit-central and has stable range one. |
| Abstract, "a non-commutative unit-central ring with stable range one" | `exists_nonCommutative_unitCentral_stableRangeOne` | Yes: `T` for `F = ℚ`, lifted to any universe. |

## Formalization Notes

- **`S(R)` as a direct limit.** The paper's `S(R) = ⋃ Rᵢ` is the union of a chain of
  inclusions. In Lean the rings `Rᵢ` are separate types (`stage R n`, with
  `stage R (n + 1) = Step (stage R n)`), and `S(R)` is their direct limit `SR R` along the
  injective maps `Rₙ → Rₙ₊₁` (`ofStage_injective`). Lemma 2.1 is stated for a chain of
  subrings of one ring, and is applied to the images of the `Rᵢ` in `S(R)`.
- **All rows at once.** As in the paper, `R₁` adjoins one variable `x_(a,b)` for every row
  `(a, b)` of `R` that is unimodular but not reducible in `R` (`RowIdx R`), so `R[x_(a,b)]` is the
  multivariate polynomial ring `MvPolynomial (RowIdx R) R`.
- **Fields of fractions.** Fields of quotients are arbitrary fields `K` with
  `IsFractionRing _ K`, and `F` with `IsFractionRing R F` and compatible scalar towers; the
  claims `F(u) = Frac R₁` etc. are equalities `IntermediateField.adjoin F (range u) = ⊤`.
- **Partial derivatives.** The paper takes the partial derivatives of `K = F(x, y, u's)` with
  respect to `x` and `y` for granted. `IsPDeriv F K i δ` characterizes them by their values on
  the transcendence basis `x, y, u's` that generates `K`; `existsUnique_isPDeriv` proves that
  such a derivation exists and is unique (`Derivation.lean`, through the dual numbers over `K`).
  `theorem_2_4` takes any such `δ₁, δ₂` as hypotheses; `existsUnique_isPDeriv` and
  `Main.lean` show these hypotheses are satisfiable.
- **`T` in general.** `T ι δ₁ δ₂` is defined for any injective ring homomorphism `ι : A → K` into
  a field and any derivations `δ₁, δ₂` of `K`; unit-centrality needs `δ₁, δ₂` to vanish on the
  units of `A` (`isUnitCentral_T`) and stable range one needs it for `A`
  (`hasStableRangeOne_T`). `theorem_2_4` is the paper's case `A = S(F[x, y])`, `ι` the inclusion
  into `K`.
- **The tacit fact.** The paper uses "if `I ⊆ J(R)` and `R/I` has stable range one, then so does
  `R`". `HasStableRangeOne.of_surjective_of_isUnit_one_add` states it for a surjective
  homomorphism `f : R → S` such that `1 + k` is a unit for every `k ∈ ker f`; for a two-sided
  ideal `I` this condition is equivalent to `I ⊆ J(R)`. It is applied to `π`, whose kernel is
  square-zero.
- **Herstein's conjecture and [KMS, Question 3.4].** Both are stated as `Prop`s about rings in a
  fixed universe `u` (`HersteinConjecture.{u}`, `KMSQuestion.{u}`), and both are refuted for
  every universe (`not_hersteinConjecture`, `not_kmsQuestion`). Consequently the hypothesis of
  `proposition_1_1` is false; the proposition is used, as in the paper, in the contrapositive.
- **Main result.** `exists_nonCommutative_unitCentral_stableRangeOne` instantiates Theorem 2.4
  with `F = ℚ` and `K = FractionRing (S(ℚ[x, y]))` and transports the ring to universe `u` with
  `ULift`; any field would do.
- **Not formalized (quoted from the literature).** The left-right symmetry of stable range one
  [KL], [KMS, Theorem 2.3], [CLM, Theorem 4.1], Herstein's commutativity theorem [H], and the
  partial results on Herstein's conjecture in [M] are only cited in the introduction and are not
  used in the proofs; they are not formalized. Nagata rings are mentioned only as motivation.
- **Source text.** In the proof of Proposition 1.1, "`x` lifts to an unit in `R`" means a unit
  of `R_α`. In the proof of Theorem 2.4, `N` in "`T/N ≅ S(F[x, y])`" is `Ker(π)`, which is not
  named `N` before. Neither affects any statement.
- **Axioms.** No `sorry`, no `native_decide`; only the standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`).

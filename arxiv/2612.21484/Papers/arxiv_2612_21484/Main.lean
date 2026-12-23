/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Khurana, Shubham Mittal,
   "Unit-central rings with stable range one", arXiv:2612.21484 (v1),
   https://arxiv.org/abs/2612.21484. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2612_21484.Basic
import Mathlib.Algebra.Ring.ULift
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Papers.arxiv_2612_21484.Theorem24

/-!
# The answer to the question of Khurana, Marks and Srivastava

Taking `F = ℚ` in Theorem 2.4 (and lifting the ring to an arbitrary universe) gives a
non-commutative unit-central ring with stable range one
(`exists_nonCommutative_unitCentral_stableRangeOne`). Hence the question of Khurana, Marks and
Srivastava has a negative answer (`not_kmsQuestion`) and, by Proposition 1.1, Herstein's
conjecture is false (`not_hersteinConjecture`).
-/

public section

noncomputable section

open MvPolynomial

namespace Papers.arxiv_2612_21484

universe u

/-- `K`, the field of quotients of `S(ℚ[x, y])`. -/
private abbrev KQ : Type := FractionRing (SR (Fxy ℚ))

/-- `K` as an algebra over `ℚ` through `ℚ → ℚ[x, y] → K`. -/
private abbrev algQK : Algebra ℚ KQ :=
  ((algebraMap (Fxy ℚ) KQ).comp (algebraMap ℚ (Fxy ℚ))).toAlgebra

attribute [local instance] algQK

private theorem isScalarTower_QK : IsScalarTower ℚ (Fxy ℚ) KQ :=
  IsScalarTower.of_algebraMap_eq' rfl

attribute [local instance] isScalarTower_QK

/-- The ring `T` of Theorem 2.4 for `F = ℚ`. -/
private theorem exists_T : ∃ (R : Type) (_ : Ring R), (∃ a b : R, a * b ≠ b * a) ∧
    IsUnitCentral R ∧ HasStableRangeOne R := by
  obtain ⟨δ₁, hδ₁, -⟩ := existsUnique_isPDeriv ℚ KQ 0
  obtain ⟨δ₂, hδ₂, -⟩ := existsUnique_isPDeriv ℚ KQ 1
  obtain ⟨hnc, huc, hsr⟩ := theorem_2_4 hδ₁ hδ₂
  exact ⟨_, inferInstance, hnc, huc, hsr⟩

/-- **Main result.** There is a non-commutative unit-central ring with stable range one (in any
universe): the ring `T` of Theorem 2.4 for `F = ℚ`. -/
theorem exists_nonCommutative_unitCentral_stableRangeOne :
    ∃ (R : Type u) (_ : Ring R), (∃ a b : R, a * b ≠ b * a) ∧ IsUnitCentral R ∧
      HasStableRangeOne R := by
  obtain ⟨R, _, ⟨a, b, hab⟩, huc, hsr⟩ := exists_T
  have hf : Function.Surjective (ULift.ringEquiv.{0, u} (R := R)).symm.toRingHom :=
    ULift.ringEquiv.symm.surjective
  refine ⟨ULift.{u} R, inferInstance, ⟨ULift.up a, ULift.up b, fun h => hab ?_⟩,
    huc.of_surjective hsr _ hf, hsr.of_surjective _ hf⟩
  exact congrArg ULift.down h

/-- The question of Khurana, Marks and Srivastava (whether every unit-central ring with stable
range one is commutative) has a negative answer. -/
theorem not_kmsQuestion : ¬KMSQuestion.{u} := by
  intro h
  obtain ⟨R, _, ⟨a, b, hab⟩, huc, hsr⟩ := exists_nonCommutative_unitCentral_stableRangeOne.{u}
  exact hab (h R huc hsr a b)

/-- Herstein's conjecture is false: by Proposition 1.1 it would give a positive answer to the
question of Khurana, Marks and Srivastava. -/
theorem not_hersteinConjecture : ¬HersteinConjecture.{u} := fun h =>
  not_kmsQuestion (kmsQuestion_of_hersteinConjecture h)

end Papers.arxiv_2612_21484

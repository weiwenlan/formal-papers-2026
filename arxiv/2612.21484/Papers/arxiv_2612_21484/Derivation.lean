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


public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Partial derivatives with respect to a transcendence basis

Corollary 2.3 uses the partial derivatives `δ₁ = ∂/∂x` and `δ₂ = ∂/∂y` on the field
`K = F(x, y, u's)`, in which `x, y` and the `u`'s are algebraically independent over `F`. In
general, if `v : ι → K` is algebraically independent over `F` and `K = F(v)`, then `K` is a
fraction field of the polynomial ring `F[tᵢ : i ∈ ι]` via `tᵢ ↦ vᵢ`, and the partial derivative
`∂/∂tᵢ` extends to `K` (by lifting `a ↦ a + (∂a/∂tᵢ) ε` into the dual numbers `K[ε]`).

* `exists_derivation_of_algebraicIndependent`: for each `i` there is an `F`-derivation `D` of
  `K` with `D vⱼ = δᵢⱼ`;
* `derivation_ext_of_adjoin_eq_top`: an `F`-derivation of `K = F(v)` is determined by its values
  on the `vⱼ`.
-/

public section

noncomputable section

open TrivSqZeroExt Function Set

namespace Papers.arxiv_2612_21484

section Lift

variable {k A L : Type*} [CommRing k] [CommRing A] [Field L] [Algebra k A] [Algebra A L]
variable [Algebra k L] [IsScalarTower k A L] [Nontrivial A]

/-- A ring homomorphism `φ₀ : A → L[ε]` whose first component is the structure map, and which
vanishes on the second component of constants, induces a derivation of `L`. -/
private theorem exists_derivation_of_ringHom [IsFractionRing A L] (φ₀ : A →+* TrivSqZeroExt L L)
    (hfst : ∀ a, (φ₀ a).fst = algebraMap A L a) (hk : ∀ c : k, (φ₀ (algebraMap k A c)).snd = 0) :
    ∃ D : Derivation k L L, ∀ a, D (algebraMap A L a) = (φ₀ a).snd := by
  have hunit : ∀ y : nonZeroDivisors A, IsUnit (φ₀ y) := fun y => by
    rw [isUnit_iff_isUnit_fst, hfst]
    exact isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.property)
  set φ : L →+* TrivSqZeroExt L L := IsLocalization.lift hunit
  have hφ : ∀ a, φ (algebraMap A L a) = φ₀ a := IsLocalization.lift_eq hunit
  have hfstφ : ∀ x, (φ x).fst = x := fun x => by
    obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
    have hx' : IsLocalization.mk' L a s = x := hx
    subst hx'
    have h1 := IsLocalization.mk'_spec L a s
    have h2 : (φ (IsLocalization.mk' L a s * algebraMap A L s)).fst =
        (φ (algebraMap A L a)).fst := congrArg (fun y => (φ y).fst) h1
    rw [map_mul, fst_mul, hφ, hφ, hfst, hfst] at h2
    exact mul_right_cancel₀
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.property) (h2.trans h1.symm)
  have hc : ∀ c : k, (φ (algebraMap k L c)).snd = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply k A L, hφ, hk]
  refine ⟨Derivation.mk'
    { toFun := fun x => (φ x).snd
      map_add' := fun x y => by rw [map_add, snd_add]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, snd_mul, hc, hfstφ, smul_zero,
          add_zero, smul_eq_mul, ← Algebra.smul_def] } fun a b => ?_, fun a => ?_⟩
  · rw [LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul, hfstφ, hfstφ, op_smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_comm (φ a).snd]
  · rw [Derivation.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hφ]

end Lift

section Coordinates

variable {k σ L : Type*} [Field k] [Field L] [Algebra (MvPolynomial σ k) L] [Algebra k L]
variable [IsScalarTower k (MvPolynomial σ k) L]

/-- The ring homomorphism `a ↦ a + (∂a/∂tᵢ) ε` from `k[t]` to the dual numbers over `L`. -/
private def dualHom [DecidableEq σ] (i : σ) : MvPolynomial σ k →+* TrivSqZeroExt L L :=
  MvPolynomial.eval₂Hom ((inlHom L L).comp (algebraMap k L)) fun j =>
    inl (algebraMap (MvPolynomial σ k) L (MvPolynomial.X j)) + inr (if j = i then 1 else 0)

private theorem fst_dualHom [DecidableEq σ] (i : σ) (a : MvPolynomial σ k) :
    (dualHom (L := L) i a).fst = algebraMap (MvPolynomial σ k) L a := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [dualHom, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
    exact fst_inl L _
  | add a b ha hb => rw [map_add, fst_add, ha, hb, map_add]
  | mul_X a j ha =>
    rw [map_mul, fst_mul, ha, map_mul, dualHom, MvPolynomial.eval₂Hom_X', fst_add, fst_inl,
      fst_inr, add_zero]

/-- For every `i` there is a `k`-derivation `∂ᵢ` of a fraction field `L` of `k[t]` with
`∂ᵢ tⱼ = δᵢⱼ`. -/
private theorem exists_derivation_X [IsFractionRing (MvPolynomial σ k) L] [DecidableEq σ]
    (i : σ) :
    ∃ D : Derivation k L L, ∀ j,
      D (algebraMap (MvPolynomial σ k) L (MvPolynomial.X j)) = if j = i then 1 else 0 := by
  obtain ⟨D, hD⟩ := exists_derivation_of_ringHom (k := k) (dualHom (L := L) i)
    (fst_dualHom i) fun c => by
      rw [MvPolynomial.algebraMap_eq, dualHom, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      exact snd_inl L _
  refine ⟨D, fun j => ?_⟩
  rw [hD, dualHom, MvPolynomial.eval₂Hom_X', snd_add, snd_inl, snd_inr, zero_add]

end Coordinates

variable {F K ι : Type*} [Field F] [Field K] [Algebra F K] {v : ι → K}

/-- If `v` is algebraically independent over `F` and `K = F(v)`, then for every `i` there is an
`F`-derivation `D = ∂/∂vᵢ` of `K` with `D vⱼ = δᵢⱼ`. -/
theorem exists_derivation_of_algebraicIndependent (hv : AlgebraicIndependent F v)
    (htop : IntermediateField.adjoin F (range v) = ⊤) [DecidableEq ι] (i : ι) :
    ∃ D : Derivation F K K, ∀ j, D (v j) = if j = i then 1 else 0 := by
  let _ : Algebra (MvPolynomial ι F) K := (MvPolynomial.aeval v).toRingHom.toAlgebra
  have : IsScalarTower F (MvPolynomial ι F) K :=
    IsScalarTower.of_algebraMap_eq fun c => ((MvPolynomial.aeval v).commutes c).symm
  have : FaithfulSMul (MvPolynomial ι F) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraicIndependent_iff_injective_aeval.mp hv)
  have : IsFractionRing (MvPolynomial ι F) K := IsFractionRing.of_field _ _ fun z => by
    have hz : z ∈ IntermediateField.adjoin F (range v) := by
      rw [htop]
      exact IntermediateField.mem_top
    obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_range_iff F v z).mp hz
    exact ⟨r, s, h⟩
  obtain ⟨D, hD⟩ := exists_derivation_X (k := F) (L := K) i
  refine ⟨D, fun j => ?_⟩
  have hX : algebraMap (MvPolynomial ι F) K (MvPolynomial.X j) = v j :=
    MvPolynomial.aeval_X v j
  rw [← hX, hD]

/-- An `F`-derivation of `K = F(v)` is determined by its values on the `vⱼ`. -/
theorem derivation_ext_of_adjoin_eq_top (htop : IntermediateField.adjoin F (range v) = ⊤)
    {D₁ D₂ : Derivation F K K} (h : ∀ j, D₁ (v j) = D₂ (v j)) : D₁ = D₂ := by
  refine Derivation.ext fun z => ?_
  have hz : z ∈ IntermediateField.adjoin F (range v) := by
    rw [htop]
    exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  have he : EqOn D₁ D₂ (Algebra.adjoin F (range v)) :=
    Derivation.eqOn_adjoin fun _ ⟨j, hj⟩ => hj ▸ h j
  rw [Derivation.leibniz_div, Derivation.leibniz_div, he hr, he hs]

end Papers.arxiv_2612_21484

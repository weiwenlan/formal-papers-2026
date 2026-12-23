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
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2612_21484.Chain
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Construction 2.2: transcendence and generation of the fraction fields

For one step `A ↦ A₁ = Step A` of Construction 2.2 (with `A` a domain and `F = Frac A`):

* `algebraicIndependent_stepU`: the elements `u_(a,b)` are algebraically independent over `A`;
* `algebraicIndependent_stepU_frac`: they are algebraically independent over `F` in
  `Frac A₁`;
* `adjoin_stepU_eq_top`, `adjoin_stepX_eq_top`: `Frac A₁ = F(u_(a,b)) = F(x_(a,b))`.

For the union `S(R)` of the chain `R = R₀ ⊆ R₁ ⊆ ⋯` (with `R` a domain and `F = Frac R`),
indexing all the elements `u` adjoined at all stages by `SRIdx R`:

* `algebraicIndependent_srU`: they are algebraically independent over `R` in `S(R)`;
* `algebraicIndependent_srU_frac`: they are algebraically independent over `F` in
  `Frac S(R)`;
* `adjoin_srU_eq_top`: `Frac S(R) = F(u's)`.

The membership criteria `mem_of_step` and `mem_of_SR` are reused for Corollary 2.3.
-/

public section

noncomputable section

open MvPolynomial Function Set

namespace Papers.arxiv_2612_21484

universe u

section Step

variable (A : Type u) [CommRing A] [IsDomain A]

/-- Over the fraction field `K` of `A`, the substitution `x_(a,b) ↦ a + b x_(a,b)`. -/
private def affine (K : Type u) [Field K] [Algebra A K] :
    MvPolynomial (RowIdx A) K →ₐ[K] MvPolynomial (RowIdx A) K :=
  aeval fun i => C (algebraMap A K i.a) + C (algebraMap A K i.b) * X i

/-- The inverse substitution `x_(a,b) ↦ b⁻¹ (x_(a,b) - a)`. -/
private def affineInv (K : Type u) [Field K] [Algebra A K] :
    MvPolynomial (RowIdx A) K →ₐ[K] MvPolynomial (RowIdx A) K :=
  aeval fun i => C (algebraMap A K i.b)⁻¹ * (X i - C (algebraMap A K i.a))

private theorem affineInv_affine (x : MvPolynomial (RowIdx A) (FractionRing A)) :
    affineInv A (FractionRing A) (affine A (FractionRing A) x) = x := by
  have h : (affineInv A (FractionRing A)).comp (affine A (FractionRing A)) = AlgHom.id _ _ := by
    refine algHom_ext fun i => ?_
    have hb : algebraMap A (FractionRing A) i.b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr i.snd_ne_zero
    rw [AlgHom.comp_apply, affine, aeval_X, map_add, map_mul, affineInv, aeval_C, aeval_C,
      aeval_X, AlgHom.id_apply, MvPolynomial.algebraMap_eq, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hb, C_1, one_mul, add_sub_cancel]
  rw [← AlgHom.comp_apply, h, AlgHom.id_apply]

private theorem map_aeval_gen (p : StepPoly A) :
    MvPolynomial.map (algebraMap A (FractionRing A)) (aeval (gen A) p) =
      affine A (FractionRing A) (MvPolynomial.map (algebraMap A (FractionRing A)) p) := by
  have h : (MvPolynomial.map (algebraMap A (FractionRing A))).comp (aeval (gen A)).toRingHom =
      (affine A (FractionRing A)).toRingHom.comp
        (MvPolynomial.map (algebraMap A (FractionRing A))) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp [affine, MvPolynomial.algebraMap_eq]
    · simp [affine, gen]
  exact RingHom.congr_fun h p

/-- The polynomials `a + b x_(a,b)` are algebraically independent over the domain `A`. -/
theorem algebraicIndependent_gen : AlgebraicIndependent A (gen A) := by
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q hpq
  apply map_injective _ (IsFractionRing.injective A (FractionRing A))
  have h := congrArg (MvPolynomial.map (algebraMap A (FractionRing A))) hpq
  rw [map_aeval_gen, map_aeval_gen] at h
  rw [← affineInv_affine A (MvPolynomial.map _ p), h, affineInv_affine]

/-- Construction 2.2: the elements `u_(a,b)` of `A₁` are algebraically independent over `A`. -/
theorem algebraicIndependent_stepU : AlgebraicIndependent A (stepU A) := by
  have h := (algebraicIndependent_gen A).map'
    (f := IsScalarTower.toAlgHom A (StepPoly A) (Step A)) algebraMap_stepPoly_injective
  have e : stepU A = fun i => algebraMap (StepPoly A) (Step A) (gen A i) := funext fun _ => rfl
  rw [e]
  simpa [Function.comp_def] using h

omit [IsDomain A] in
theorem algebraMap_C_step (a : A) :
    algebraMap (StepPoly A) (Step A) (C a) = algebraMap A (Step A) a := by
  rw [IsScalarTower.algebraMap_apply A (StepPoly A) (Step A), MvPolynomial.algebraMap_eq]

variable {A} (K : Type*) [Field K]

private theorem mem_of_stepPoly (g : Step A →+* K) (hg : Injective g) (L : Subfield K)
    (hA : ∀ a : A, g (algebraMap A (Step A) a) ∈ L) (hu : ∀ i, g (stepU A i) ∈ L)
    (f : StepPoly A) : g (algebraMap (StepPoly A) (Step A) f) ∈ L := by
  have hX : ∀ i, g (algebraMap (StepPoly A) (Step A) (X i)) ∈ L := by
    intro i
    have hb : g (algebraMap A (Step A) i.b) ≠ 0 :=
      (map_ne_zero_iff g hg).mpr ((map_ne_zero_iff _ algebraMap_step_injective).mpr i.snd_ne_zero)
    have hu' : g (stepU A i) = g (algebraMap A (Step A) i.a) +
        g (algebraMap A (Step A) i.b) * g (algebraMap (StepPoly A) (Step A) (X i)) := by
      rw [stepU, gen, map_add, map_mul, map_add, map_mul, algebraMap_C_step, algebraMap_C_step]
    have he : g (algebraMap (StepPoly A) (Step A) (X i)) =
        (g (stepU A i) - g (algebraMap A (Step A) i.a)) / g (algebraMap A (Step A) i.b) :=
      eq_div_of_mul_eq hb (by rw [hu']; ring)
    rw [he]
    exact L.div_mem (L.sub_mem (hu i) (hA _)) (hA _)
  induction f using MvPolynomial.induction_on with
  | C a => rw [algebraMap_C_step]; exact hA a
  | add p q hp hq => rw [map_add, map_add]; exact L.add_mem hp hq
  | mul_X p i hp => rw [map_mul, map_mul]; exact L.mul_mem hp (hX i)

/-- If a subfield `L` of a field `K` contains the images of `A` and of the `u_(a,b)` under an
embedding `g : A₁ → K`, then it contains the whole image of `A₁`. -/
theorem mem_of_step (g : Step A →+* K) (hg : Injective g) (L : Subfield K)
    (hA : ∀ a : A, g (algebraMap A (Step A) a) ∈ L) (hu : ∀ i, g (stepU A i) ∈ L)
    (y : Step A) : g y ∈ L := by
  obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.mk'_surjective (stepSubmonoid A) y
  have hy : IsLocalization.mk' (Step A) f s = y := hfs
  subst hy
  have hs : g (algebraMap (StepPoly A) (Step A) (s : StepPoly A)) ≠ 0 :=
    (map_ne_zero_iff g hg).mpr ((map_ne_zero_iff _ algebraMap_stepPoly_injective).mpr
      fun h => zero_notMem_stepSubmonoid (h ▸ s.prop))
  have he : g (IsLocalization.mk' (Step A) f s) =
      g (algebraMap (StepPoly A) (Step A) f) / g (algebraMap (StepPoly A) (Step A) s) :=
    eq_div_of_mul_eq hs (by rw [← map_mul, IsLocalization.mk'_spec])
  rw [he]
  exact L.div_mem (mem_of_stepPoly K g hg L hA hu f) (mem_of_stepPoly K g hg L hA hu s)

variable (A) (F : Type*) [Field F] [Algebra (Step A) K] [IsFractionRing (Step A) K]
  [Algebra A F] [IsFractionRing A F] [Algebra F K] [Algebra A K] [IsScalarTower A F K]
  [IsScalarTower A (Step A) K]

/-- Construction 2.2: the `u_(a,b)` are algebraically independent over `F = Frac A` in
`Frac A₁`. -/
theorem algebraicIndependent_stepU_frac :
    AlgebraicIndependent F fun i => algebraMap (Step A) K (stepU A i) := by
  have h := (algebraicIndependent_stepU A).map'
    (f := IsScalarTower.toAlgHom A (Step A) K) (IsFractionRing.injective (Step A) K)
  have : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
  simpa [Function.comp_def] using h.extendScalars F

omit [IsFractionRing A F] in
/-- Construction 2.2: `Frac A₁ = F(u_(a,b))` where `F = Frac A`. -/
theorem adjoin_stepU_eq_top :
    IntermediateField.adjoin F (range fun i => algebraMap (Step A) K (stepU A i)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := Step A) z
  set L := IntermediateField.adjoin F (range fun i => algebraMap (Step A) K (stepU A i))
  have hmem : ∀ w : Step A, algebraMap (Step A) K w ∈ L.toSubfield := by
    refine mem_of_step K _ (IsFractionRing.injective (Step A) K) _ (fun a => ?_) fun i => ?_
    · rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A F K]
      exact L.algebraMap_mem _
    · exact IntermediateField.subset_adjoin F _ ⟨i, rfl⟩
  exact L.div_mem (hmem x) (hmem y)

omit [IsFractionRing A F] in
/-- Construction 2.2: also `Frac A₁ = F(x_(a,b))`, since `u_(a,b) = a + b x_(a,b)`. -/
theorem adjoin_stepX_eq_top :
    IntermediateField.adjoin F
      (range fun i => algebraMap (Step A) K (algebraMap (StepPoly A) (Step A) (X i))) = ⊤ := by
  rw [eq_top_iff, ← adjoin_stepU_eq_top A K F, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  beta_reduce
  have e : algebraMap (Step A) K (stepU A i) = algebraMap A K i.a +
      algebraMap A K i.b * algebraMap (Step A) K (algebraMap (StepPoly A) (Step A) (X i)) := by
    rw [stepU, gen, map_add, map_add, map_mul, map_mul, algebraMap_C_step, algebraMap_C_step,
      ← IsScalarTower.algebraMap_apply A (Step A) K, ← IsScalarTower.algebraMap_apply A (Step A) K]
  have hA : ∀ c : A, algebraMap A K c ∈ IntermediateField.adjoin F
      (range fun i => algebraMap (Step A) K (algebraMap (StepPoly A) (Step A) (X i))) := by
    intro c
    rw [IsScalarTower.algebraMap_apply A F K]
    exact IntermediateField.algebraMap_mem _ _
  rw [SetLike.mem_coe, e]
  exact add_mem (hA _) (mul_mem (hA _) (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩))

end Step

section Chain

variable {R : Type u} [CommRing R]

/-- `S(R)` is an `R`-algebra through `R = R₀ → S(R)`. -/
instance instAlgebraSR : Algebra R (SR R) := (ofBase R).toAlgebra

theorem algebraMap_SR_apply (r : R) : algebraMap R (SR R) r = ofBase R r := rfl

variable (R) in
/-- Indices of all the elements `u_(a,b)` adjoined in the chain: a stage `n` and a row of
`Rₙ`. -/
abbrev SRIdx : Type u := Σ n, RowIdx (stage R n)

/-- The element `u_(a,b)` of `S(R)` adjoined at stage `n` for the row `(a, b)` of `Rₙ`. -/
@[expose] def srU (p : SRIdx R) : SR R := (srUnit R p.fst p.snd : SR R)

theorem srU_eq (p : SRIdx R) : srU p = ofStep R p.fst (stepU _ p.snd) := rfl

variable (R) in
/-- The rows of the stages `R₀, …, R_(N-1)`. -/
private def Idx : ℕ → Type u
  | 0 => PEmpty
  | N + 1 => RowIdx (stage R N) ⊕ Idx N

variable (R) in
private def incl : (N : ℕ) → Idx R N → SRIdx R
  | 0, e => nomatch e
  | N + 1, Sum.inl i => ⟨N, i⟩
  | N + 1, Sum.inr q => incl N q

private theorem incl_fst_lt : ∀ (N : ℕ) (q : Idx R N), (incl R N q).fst < N
  | 0, e => nomatch e
  | N + 1, Sum.inl _ => Nat.lt_succ_self N
  | N + 1, Sum.inr q => Nat.lt_succ_of_lt (incl_fst_lt N q)

private theorem exists_incl : ∀ (N : ℕ) (p : SRIdx R), p.fst < N → ∃ q, incl R N q = p
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, ⟨n, i⟩, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · obtain ⟨q, hq⟩ := exists_incl N ⟨n, i⟩ h
      exact ⟨Sum.inr q, hq⟩
    · subst h
      exact ⟨Sum.inl i, rfl⟩

private theorem srU_mem_range {N : ℕ} {p : SRIdx R} (h : p.fst < N) :
    srU p ∈ range (ofStage R N) :=
  ⟨trans R (p.fst + 1) N h (stepU _ p.snd), ofStage_trans h _⟩

section Domain

variable [IsDomain R]

theorem ofStep_injective (n : ℕ) : Injective (ofStep R n) :=
  ofStage_injective (n + 1)

/-- The `u`'s of stage `N` are algebraically independent over `R_N` in `S(R)`. -/
private theorem algebraicIndependent_srU_stage (N : ℕ) :
    let : Algebra (stage R N) (SR R) := (ofStage R N).toAlgebra
    AlgebraicIndependent (stage R N) fun i : RowIdx (stage R N) => srU (R := R) ⟨N, i⟩ := by
  let : Algebra (stage R N) (SR R) := (ofStage R N).toAlgebra
  let f : Step (stage R N) →ₐ[stage R N] SR R :=
    { ofStep R N with commutes' := ofStep_algebraMap N }
  exact (algebraicIndependent_stepU (stage R N)).map' (f := f) (ofStep_injective N)

private theorem algebraicIndependent_incl (N : ℕ) : AlgebraicIndependent R (srU ∘ incl R N) := by
  induction N with
  | zero =>
    have : IsEmpty (Idx R 0) := inferInstanceAs (IsEmpty PEmpty)
    rw [algebraicIndependent_empty_type_iff]
    exact ofBase_injective
  | succ N ih =>
    let : Algebra (stage R N) (SR R) := (ofStage R N).toAlgebra
    let : Algebra R (stage R N) := (trans R 0 N (Nat.zero_le N)).toAlgebra
    have : IsScalarTower R (stage R N) (SR R) :=
      IsScalarTower.of_algebraMap_eq fun r => (ofStage_trans (Nat.zero_le N) r).symm
    have hxS : range (srU ∘ incl R N) ⊆ range (algebraMap (stage R N) (SR R)) := by
      rintro _ ⟨q, rfl⟩
      exact srU_mem_range (incl_fst_lt N q)
    have h := ih.sumElim_of_tower hxS (algebraicIndependent_srU_stage N)
    have e : srU ∘ incl R (N + 1) =
        Sum.elim (fun i : RowIdx (stage R N) => srU (R := R) ⟨N, i⟩) (srU ∘ incl R N) := by
      funext q
      rcases q with i | q <;> rfl
    rw [e]
    exact h

/-- Construction 2.2: all the elements `u` adjoined in the chain are algebraically independent
over `R` in `S(R)`. -/
theorem algebraicIndependent_srU : AlgebraicIndependent R (srU (R := R)) := by
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  obtain ⟨M, hM⟩ := (ht.image Sigma.fst).bddAbove
  have hN : ∀ p : t, (p : SRIdx R).fst < M + 1 :=
    fun p => Nat.lt_succ_of_le (hM (mem_image_of_mem _ p.prop))
  choose g hg using fun p : t => exists_incl (M + 1) (p : SRIdx R) (hN p)
  have hinj : Injective g := fun p q h =>
    Subtype.ext ((hg p).symm.trans ((congrArg (incl R (M + 1)) h).trans (hg q)))
  have e : (fun p : t => srU (p : SRIdx R)) = (srU ∘ incl R (M + 1)) ∘ g := by
    funext p
    rw [comp_apply, comp_apply, hg]
  rw [e]
  exact (algebraicIndependent_incl (M + 1)).comp g hinj

/-- The `u`'s stay algebraically independent over `R` under an embedding of `S(R)`. -/
theorem algebraicIndependent_srU_map (K : Type*) [CommRing K] [Algebra (SR R) K] [Algebra R K]
    [IsScalarTower R (SR R) K] (hK : Injective (algebraMap (SR R) K)) :
    AlgebraicIndependent R fun p : SRIdx R => algebraMap (SR R) K (srU p) := by
  have h := algebraicIndependent_srU (R := R)
  simpa [Function.comp_def] using h.map' (f := IsScalarTower.toAlgHom R (SR R) K) hK

variable (K : Type*) [Field K]

/-- If a subfield `L` of a field `K` contains the images of `R` and of all the `u`'s under an
embedding `g : S(R) → K`, then it contains the whole image of `S(R)`. -/
theorem mem_of_SR (g : SR R →+* K) (hg : Injective g) (L : Subfield K)
    (hR : ∀ r : R, g (ofBase R r) ∈ L) (hu : ∀ p, g (srU p) ∈ L) (z : SR R) : g z ∈ L := by
  obtain ⟨n, x, rfl⟩ := exists_ofStage z
  induction n with
  | zero => exact hR x
  | succ n ih =>
    refine mem_of_step K (g.comp (ofStep R n)) (hg.comp (ofStep_injective n)) L
      (fun a => ?_) (fun i => hu ⟨n, i⟩) x
    rw [RingHom.comp_apply, ofStep_algebraMap]
    exact ih a

variable (F : Type*) [Field F] [Algebra (SR R) K] [IsFractionRing (SR R) K]
  [Algebra R F] [IsFractionRing R F] [Algebra F K] [Algebra R K] [IsScalarTower R F K]
  [IsScalarTower R (SR R) K]

/-- Construction 2.2: the `u`'s adjoined in the chain are algebraically independent over
`F = Frac R` in `Frac S(R)`. -/
theorem algebraicIndependent_srU_frac :
    AlgebraicIndependent F fun p : SRIdx R => algebraMap (SR R) K (srU p) := by
  have : Algebra.IsAlgebraic R F := IsLocalization.isAlgebraic F (nonZeroDivisors R)
  exact (algebraicIndependent_srU_map K (IsFractionRing.injective (SR R) K)).extendScalars F

omit [IsFractionRing R F] in
/-- Construction 2.2: `Frac S(R) = F(u's)` where `F = Frac R`. -/
theorem adjoin_srU_eq_top :
    IntermediateField.adjoin F (range fun p : SRIdx R => algebraMap (SR R) K (srU p)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := SR R) z
  set L := IntermediateField.adjoin F (range fun p : SRIdx R => algebraMap (SR R) K (srU p))
  have hmem : ∀ w : SR R, algebraMap (SR R) K w ∈ L.toSubfield := by
    refine mem_of_SR K _ (IsFractionRing.injective (SR R) K) _ (fun r => ?_) fun p => ?_
    · rw [← algebraMap_SR_apply, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply R F K]
      exact L.algebraMap_mem _
    · exact IntermediateField.subset_adjoin F _ ⟨p, rfl⟩
  exact L.div_mem (hmem x) (hmem y)

end Domain

end Chain

end Papers.arxiv_2612_21484

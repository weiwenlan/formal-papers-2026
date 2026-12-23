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

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic.NoncommRing

/-!
# Unit-central rings, stable range one, `ξ`-rings and Herstein's conjecture

Section 1 of the paper. All rings are associative and unital (Mathlib's `Ring`); they need not
be commutative.

* `IsUnitCentral`, `HasStableRangeOne`, `IsXiRing`: the three ring-theoretic notions of the
  introduction.
* `HersteinConjecture`: Herstein's 1958 conjecture (Martindale, p. 714), as an explicit `Prop`.
* `KMSQuestion`: Question 3.4 of Khurana–Marks–Srivastava, as an explicit `Prop`.
* `HasStableRangeOne.of_surjective`, `exists_isUnit_lift`, `IsUnitCentral.of_surjective`: the
  facts on homomorphic images quoted in the introduction.
* `IsUnitCentral.isXiRing`: a unit-central ring with stable range one is a `ξ`-ring.
* `proposition_1_1`: **Proposition 1.1**.
* `HasStableRangeOne.of_surjective_of_isUnit_one_add`: the "tacit" fact used in Theorem 2.4.
-/

public section

namespace Papers.arxiv_2612_21484

universe u

/-- A ring is **unit-central** if all its units are contained in the center. -/
@[expose] def IsUnitCentral (R : Type*) [Ring R] : Prop :=
  ∀ u : Rˣ, (u : R) ∈ Subring.center R

/-- A ring `R` has **stable range one** if for any `a b : R` with `aR + bR = R` (that is,
`a x + b y = 1` for some `x y : R`) there is `c : R` with `a + b c` a unit. -/
@[expose] def HasStableRangeOne (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, (∃ x y : R, a * x + b * y = 1) → ∃ c : R, IsUnit (a + b * c)

/-- Utumi's **`ξ`-rings**: for every `x` there is `c` with `x ^ 2 * c - x` central. -/
def IsXiRing (R : Type*) [Ring R] : Prop :=
  ∀ x : R, ∃ c : R, x ^ 2 * c - x ∈ Subring.center R

/-- The ring `A` is a division ring: it is nontrivial and every nonzero element is a unit. -/
def IsDivRing (A : Type*) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ x : A, x ≠ 0 → IsUnit x

/-- The alternatives allowed for the components `R_α` in Herstein's conjecture: either (1) `R_α`
is a division ring, or (2) there is a central (two-sided) ideal `P_α` of `R_α` with
`P_α = R_α` or `R_α / P_α` a field. -/
def IsHersteinComponent (A : Type*) [Ring A] : Prop :=
  IsDivRing A ∨ ∃ (P : Ideal A) (_ : P.IsTwoSided), (P : Set A) ⊆ Subring.center A ∧
    (P = ⊤ ∨ IsField (A ⧸ P))

/-- `f : R → ∏ᵢ Aᵢ` exhibits `R` as a **subdirect sum** of the rings `Aᵢ`: `f` is injective and
each coordinate `R → Aᵢ` is surjective. -/
def IsSubdirectSum {R ι : Type*} {A : ι → Type*} [Ring R] [∀ i, Ring (A i)]
    (f : R →+* ∀ i, A i) : Prop :=
  Function.Injective f ∧ ∀ i, Function.Surjective fun r => f r i

/-- **Herstein's conjecture** (1958, see Martindale, p. 714), stated for rings in universe `u`:
every `ξ`-ring is a subdirect sum of rings `R_α` each of which is either a division ring or has a
central ideal `P_α` with `P_α = R_α` or `R_α / P_α` a field. This open conjecture is only ever
used as an explicit hypothesis (Proposition 1.1) or refuted (`not_hersteinConjecture`). -/
@[expose] def HersteinConjecture : Prop :=
  ∀ (R : Type u) [Ring R], IsXiRing R →
    ∃ (ι : Type u) (A : ι → Type u) (_ : ∀ i, Ring (A i)) (f : R →+* ∀ i, A i),
      IsSubdirectSum f ∧ ∀ i, IsHersteinComponent (A i)

/-- **Question 3.4 of Khurana–Marks–Srivastava** (2010), with a positive answer: is every
unit-central ring with stable range one commutative? -/
@[expose] def KMSQuestion : Prop :=
  ∀ (R : Type u) [Ring R], IsUnitCentral R → HasStableRangeOne R → ∀ a b : R, a * b = b * a

section Images

variable {R S : Type*} [Ring R] [Ring S]

/-- An element with a left and a right inverse is a unit. -/
private theorem isUnit_of_mul_eq_one_of_mul_eq_one {M : Type*} [Monoid M] {x r l : M}
    (hr : x * r = 1) (hl : l * x = 1) : IsUnit x := by
  have hlr : l = r := by rw [← mul_one l, ← hr, ← mul_assoc, hl, one_mul]
  exact isUnit_iff_exists.mpr ⟨r, hr, hlr ▸ hl⟩

/-- A factor ring of a ring with stable range one has stable range one. -/
theorem HasStableRangeOne.of_surjective (h : HasStableRangeOne R) (f : R →+* S)
    (hf : Function.Surjective f) : HasStableRangeOne S := by
  intro a' b' ⟨x', y', hxy⟩
  obtain ⟨a, rfl⟩ := hf a'
  obtain ⟨b, rfl⟩ := hf b'
  obtain ⟨x, rfl⟩ := hf x'
  obtain ⟨y, rfl⟩ := hf y'
  obtain ⟨c, hc⟩ := h a (b * y + (1 - (a * x + b * y))) ⟨x, 1, by noncomm_ring⟩
  refine ⟨f (y * c), ?_⟩
  have hk : f (1 - (a * x + b * y)) = 0 := by
    rw [map_sub, map_one, map_add, map_mul, map_mul, hxy, sub_self]
  have := hc.map f
  rwa [map_add, map_mul, map_add, hk, add_zero, map_mul, mul_assoc, ← map_mul] at this

/-- In a ring with stable range one, units lift modulo every ideal: a unit of a factor ring is
the image of a unit. -/
theorem exists_isUnit_lift (h : HasStableRangeOne R) (f : R →+* S)
    (hf : Function.Surjective f) (v : Sˣ) : ∃ u : Rˣ, f u = v := by
  obtain ⟨x, hx⟩ := hf v
  obtain ⟨y, hy⟩ := hf ↑v⁻¹
  obtain ⟨c, hc⟩ := h x (1 - x * y) ⟨y, 1, by noncomm_ring⟩
  refine ⟨hc.unit, ?_⟩
  rw [IsUnit.unit_spec, map_add, map_mul, map_sub, map_one, map_mul, hx, hy, Units.mul_inv,
    sub_self, zero_mul, add_zero]

/-- A homomorphic image of a unit-central ring with stable range one is unit-central. -/
theorem IsUnitCentral.of_surjective (hc : IsUnitCentral R) (h : HasStableRangeOne R)
    (f : R →+* S) (hf : Function.Surjective f) : IsUnitCentral S := by
  intro v
  obtain ⟨u, hu⟩ := exists_isUnit_lift h f hf v
  rw [Subring.mem_center_iff]
  intro s
  obtain ⟨r, rfl⟩ := hf s
  rw [← hu, ← map_mul, ← map_mul, Subring.mem_center_iff.mp (hc u) r]

/-- If `R` is unit-central with stable range one, then so is every homomorphic image of `R`. -/
theorem unitCentral_stableRangeOne_of_surjective (hc : IsUnitCentral R)
    (h : HasStableRangeOne R) (f : R →+* S) (hf : Function.Surjective f) :
    IsUnitCentral S ∧ HasStableRangeOne S :=
  ⟨hc.of_surjective h f hf, h.of_surjective f hf⟩

/-- The fact used tacitly in Theorem 2.4: if `f : R → S` is surjective, `S` has stable range one
and `1 + k` is a unit for every `k` in the kernel (i.e. `ker f` lies in the Jacobson radical),
then `R` has stable range one. -/
theorem HasStableRangeOne.of_surjective_of_isUnit_one_add (f : R →+* S)
    (hf : Function.Surjective f) (hker : ∀ k, f k = 0 → IsUnit (1 + k))
    (h : HasStableRangeOne S) : HasStableRangeOne R := by
  intro a b ⟨x, y, hxy⟩
  obtain ⟨c', hc'⟩ := h (f a) (f b) ⟨f x, f y, by rw [← map_mul, ← map_mul, ← map_add, hxy,
    map_one]⟩
  obtain ⟨c, rfl⟩ := hf c'
  refine ⟨c, ?_⟩
  obtain ⟨w, hw⟩ := hf ↑hc'.unit⁻¹
  have hspec : f (a + b * c) = hc'.unit := by rw [IsUnit.unit_spec, map_add, map_mul]
  have hr : IsUnit ((a + b * c) * w) := by
    have := hker ((a + b * c) * w - 1) (by rw [map_sub, map_mul, hspec, hw, Units.mul_inv,
      map_one, sub_self])
    rwa [add_sub_cancel] at this
  have hl : IsUnit (w * (a + b * c)) := by
    have := hker (w * (a + b * c) - 1) (by rw [map_sub, map_mul, hspec, hw, Units.inv_mul,
      map_one, sub_self])
    rwa [add_sub_cancel] at this
  obtain ⟨r, hr'⟩ := hr.exists_right_inv
  obtain ⟨l, hl'⟩ := hl.exists_left_inv
  rw [mul_assoc] at hr'
  rw [← mul_assoc] at hl'
  exact isUnit_of_mul_eq_one_of_mul_eq_one hr' hl'

end Images

section XiRing

variable {R : Type*} [Ring R]

/-- A unit-central ring with stable range one is a `ξ`-ring. -/
theorem IsUnitCentral.isXiRing (hc : IsUnitCentral R) (h : HasStableRangeOne R) :
    IsXiRing R := by
  intro x
  obtain ⟨c, hu⟩ := h (1 - x) (x ^ 2) ⟨1 + x, 1, by noncomm_ring⟩
  refine ⟨c, ?_⟩
  have h1 : x ^ 2 * c - x = (1 - x + x ^ 2 * c) - 1 := by noncomm_ring
  rw [h1]
  exact Subring.sub_mem _ (hc hu.unit) (Subring.one_mem _)

end XiRing

section Proposition11

variable {A : Type*} [Ring A]

private theorem commutes_of_forall_mem_center (h : ∀ x : A, x ∈ Subring.center A) (a b : A) :
    a * b = b * a :=
  (Subring.mem_center_iff.mp (h a) b).symm

/-- A unit-central ring with stable range one in which some central ideal has a field as
quotient is commutative. -/
private theorem forall_mem_center_of_isField (hc : IsUnitCentral A) (h : HasStableRangeOne A)
    (P : Ideal A) [P.IsTwoSided] (hP : (P : Set A) ⊆ Subring.center A)
    (hF : IsField (A ⧸ P)) (x : A) : x ∈ Subring.center A := by
  by_cases hx : x ∈ P
  · exact hP hx
  · have hne : Ideal.Quotient.mk P x ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨y, hy⟩ := hF.mul_inv_cancel hne
    have hunit : IsUnit (Ideal.Quotient.mk P x) :=
      isUnit_iff_exists.mpr ⟨y, hy, by rw [hF.mul_comm]; exact hy⟩
    obtain ⟨u, hu⟩ := exists_isUnit_lift h (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
      hunit.unit
    have hdiff : x - u ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hu, IsUnit.unit_spec, sub_self]
    have := Subring.add_mem _ (hP hdiff) (hc u)
    rwa [sub_add_cancel] at this

/-- A unit-central ring with stable range one satisfying one of the alternatives of Herstein's
conjecture is commutative. -/
private theorem commutes_of_isHersteinComponent (hc : IsUnitCentral A)
    (h : HasStableRangeOne A) (hA : IsHersteinComponent A) (a b : A) : a * b = b * a := by
  refine commutes_of_forall_mem_center (fun x => ?_) a b
  rcases hA with ⟨_, hdiv⟩ | ⟨P, _, hP, hPtop | hF⟩
  · by_cases hx : x = 0
    · rw [hx]
      exact Subring.zero_mem _
    · exact hc (hdiv x hx).unit
  · exact hP (by rw [hPtop]; exact Submodule.mem_top)
  · exact forall_mem_center_of_isField hc h P hP hF x

/-- **Proposition 1.1.** If Herstein's conjecture is true, then any unit-central ring with stable
range one is commutative. -/
theorem proposition_1_1 (hH : HersteinConjecture.{u}) (R : Type u) [Ring R]
    (hc : IsUnitCentral R) (h : HasStableRangeOne R) (a b : R) : a * b = b * a := by
  obtain ⟨ι, A, _, f, ⟨hinj, hsurj⟩, hA⟩ := hH R (hc.isXiRing h)
  refine hinj (funext fun i => ?_)
  let g : R →+* A i := (Pi.evalRingHom A i).comp f
  have hg : Function.Surjective g := hsurj i
  have hcomm := commutes_of_isHersteinComponent (hc.of_surjective h g hg) (h.of_surjective g hg)
    (hA i) (f a i) (f b i)
  rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, hcomm]

/-- Proposition 1.1, restated: Herstein's conjecture gives a positive answer to Question 3.4 of
Khurana–Marks–Srivastava. -/
theorem kmsQuestion_of_hersteinConjecture (hH : HersteinConjecture.{u}) : KMSQuestion.{u} :=
  fun R _ hc h a b => proposition_1_1 hH R hc h a b

end Proposition11

end Papers.arxiv_2612_21484

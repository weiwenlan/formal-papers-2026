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


public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2612_21484.Corollary23
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Theorem 2.4: a non-commutative unit-central ring with stable range one

Let `ι : A →+* K` be an injective ring homomorphism into a field and `δ₁, δ₂` derivations of `K`.
`T ι δ₁ δ₂` is the ring of the matrices
`tMat ι δ₁ δ₂ a m = [[a, δ₁ a, m], [0, a, δ₂ a], [0, 0, a]]` with `a ∈ A`, `m ∈ K`. The general
facts used in the proof of Theorem 2.4 are proved for this `T`:

* `isUnit_tElem_iff`: `tMat a m` is a unit of `T` if and only if `a` is a unit of `A`;
* `isUnitCentral_T`: if `δ₁, δ₂` vanish on the units of `A`, then `T` is unit-central;
* `piHom`: the ring epimorphism `π : T → A`, `tMat a m ↦ a`; its kernel consists of the matrices
  `tMat 0 m`, which square to zero (`tElem_zero_mul_self`);
* `hasStableRangeOne_T`: if `A` has stable range one, so does `T`.

`theorem_2_4` specializes to `A = S(F[x, y])`, `K` its field of quotients and `δ₁ = ∂/∂x`,
`δ₂ = ∂/∂y` (Corollary 2.3): `T` is non-commutative (`XY ≠ YX`), unit-central and has stable
range one.
-/

public section

noncomputable section

open MvPolynomial Function

namespace Papers.arxiv_2612_21484

section General

variable {R A K : Type*} [CommRing R] [CommRing A] [CommRing K] [Algebra R K]
  (ι : A →+* K) (δ₁ δ₂ : Derivation R K K)

/-- The matrix `[[a, δ₁ a, m], [0, a, δ₂ a], [0, 0, a]]` (with `a` read in `K` via `ι`). -/
@[expose] def tMat (a : A) (m : K) : Matrix (Fin 3) (Fin 3) K :=
  !![ι a, δ₁ (ι a), m; 0, ι a, δ₂ (ι a); 0, 0, ι a]

private theorem mat3_eq {α : Type*}
    {a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ b₁₁ b₁₂ b₁₃ b₂₁ b₂₂ b₂₃ b₃₁ b₃₂ b₃₃ : α}
    (h₁₁ : a₁₁ = b₁₁) (h₁₂ : a₁₂ = b₁₂) (h₁₃ : a₁₃ = b₁₃) (h₂₁ : a₂₁ = b₂₁) (h₂₂ : a₂₂ = b₂₂)
    (h₂₃ : a₂₃ = b₂₃) (h₃₁ : a₃₁ = b₃₁) (h₃₂ : a₃₂ = b₃₂) (h₃₃ : a₃₃ = b₃₃) :
    !![a₁₁, a₁₂, a₁₃; a₂₁, a₂₂, a₂₃; a₃₁, a₃₂, a₃₃] =
      !![b₁₁, b₁₂, b₁₃; b₂₁, b₂₂, b₂₃; b₃₁, b₃₂, b₃₃] := by
  subst_vars
  rfl

/-- The multiplication rule of `T`:
`tMat a m * tMat b n = tMat (a b) (a n + δ₁(a) δ₂(b) + m b)`. -/
theorem tMat_mul (a b : A) (m n : K) : tMat ι δ₁ δ₂ a m * tMat ι δ₁ δ₂ b n =
    tMat ι δ₁ δ₂ (a * b) (ι a * n + δ₁ (ι a) * δ₂ (ι b) + m * ι b) := by
  unfold tMat
  rw [Matrix.mul_fin_three]
  refine mat3_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first
    | ring1
    | (rw [map_mul]; ring1)
    | (rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring1)

theorem tMat_one : tMat ι δ₁ δ₂ 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tMat]

theorem tMat_zero : tMat ι δ₁ δ₂ 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tMat]

theorem tMat_add (a b : A) (m n : K) :
    tMat ι δ₁ δ₂ a m + tMat ι δ₁ δ₂ b n = tMat ι δ₁ δ₂ (a + b) (m + n) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tMat]

theorem tMat_neg (a : A) (m : K) : -tMat ι δ₁ δ₂ a m = tMat ι δ₁ δ₂ (-a) (-m) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tMat]

/-- The ring `T = {[[a, δ₁ a, m], [0, a, δ₂ a], [0, 0, a]] : a ∈ A, m ∈ K}` of Theorem 2.4, a
subring of the `3 × 3` matrices over `K`. -/
@[expose] def T : Subring (Matrix (Fin 3) (Fin 3) K) where
  carrier := {M | ∃ a m, tMat ι δ₁ δ₂ a m = M}
  mul_mem' := by
    rintro _ _ ⟨a, m, rfl⟩ ⟨b, n, rfl⟩
    exact ⟨a * b, _, (tMat_mul ι δ₁ δ₂ a b m n).symm⟩
  one_mem' := ⟨1, 0, tMat_one ι δ₁ δ₂⟩
  add_mem' := by
    rintro _ _ ⟨a, m, rfl⟩ ⟨b, n, rfl⟩
    exact ⟨a + b, m + n, (tMat_add ι δ₁ δ₂ a b m n).symm⟩
  zero_mem' := ⟨0, 0, tMat_zero ι δ₁ δ₂⟩
  neg_mem' := by
    rintro _ ⟨a, m, rfl⟩
    exact ⟨-a, -m, (tMat_neg ι δ₁ δ₂ a m).symm⟩

theorem mem_T {M : Matrix (Fin 3) (Fin 3) K} : M ∈ T ι δ₁ δ₂ ↔ ∃ a m, tMat ι δ₁ δ₂ a m = M :=
  Iff.rfl

/-- The element `tMat a m` of `T`. -/
@[expose] def tElem (a : A) (m : K) : T ι δ₁ δ₂ :=
  ⟨tMat ι δ₁ δ₂ a m, (mem_T ι δ₁ δ₂).mpr ⟨a, m, rfl⟩⟩

theorem coe_tElem (a : A) (m : K) : (tElem ι δ₁ δ₂ a m : Matrix (Fin 3) (Fin 3) K) =
    tMat ι δ₁ δ₂ a m := rfl

theorem exists_tElem (M : T ι δ₁ δ₂) : ∃ a m, tElem ι δ₁ δ₂ a m = M := by
  obtain ⟨a, m, h⟩ := (mem_T ι δ₁ δ₂).mp M.prop
  exact ⟨a, m, Subtype.ext h⟩

theorem tElem_mul (a b : A) (m n : K) : tElem ι δ₁ δ₂ a m * tElem ι δ₁ δ₂ b n =
    tElem ι δ₁ δ₂ (a * b) (ι a * n + δ₁ (ι a) * δ₂ (ι b) + m * ι b) :=
  Subtype.ext (tMat_mul ι δ₁ δ₂ a b m n)

theorem tElem_one : tElem ι δ₁ δ₂ 1 0 = 1 := Subtype.ext (tMat_one ι δ₁ δ₂)

theorem tElem_zero : tElem ι δ₁ δ₂ 0 0 = 0 := Subtype.ext (tMat_zero ι δ₁ δ₂)

theorem tElem_add (a b : A) (m n : K) :
    tElem ι δ₁ δ₂ a m + tElem ι δ₁ δ₂ b n = tElem ι δ₁ δ₂ (a + b) (m + n) :=
  Subtype.ext (tMat_add ι δ₁ δ₂ a b m n)

variable {ι}

theorem tElem_injective (hι : Injective ι) {a b : A} {m n : K}
    (h : tElem ι δ₁ δ₂ a m = tElem ι δ₁ δ₂ b n) : a = b ∧ m = n := by
  have h' : tMat ι δ₁ δ₂ a m = tMat ι δ₁ δ₂ b n := congrArg Subtype.val h
  have h00 : ι a = ι b := congrFun (congrFun h' 0) 0
  exact ⟨hι h00, congrFun (congrFun h' 0) 2⟩

variable (ι) in
/-- The `A`-entry of an element of `T` (chosen; it is unique when `ι` is injective). -/
def piFun (M : T ι δ₁ δ₂) : A := (exists_tElem ι δ₁ δ₂ M).choose

theorem piFun_tElem (hι : Injective ι) (a : A) (m : K) : piFun ι δ₁ δ₂ (tElem ι δ₁ δ₂ a m) = a := by
  obtain ⟨m', h⟩ := (exists_tElem ι δ₁ δ₂ (tElem ι δ₁ δ₂ a m)).choose_spec
  obtain ⟨ha, -⟩ := tElem_injective δ₁ δ₂ hι h
  exact ha

/-- The ring epimorphism `π : T → A`, `tMat a m ↦ a`. -/
def piHom (hι : Injective ι) : T ι δ₁ δ₂ →+* A where
  toFun := piFun ι δ₁ δ₂
  map_one' := by rw [← tElem_one, piFun_tElem δ₁ δ₂ hι]
  map_mul' x y := by
    obtain ⟨a, m, rfl⟩ := exists_tElem ι δ₁ δ₂ x
    obtain ⟨b, n, rfl⟩ := exists_tElem ι δ₁ δ₂ y
    rw [tElem_mul, piFun_tElem δ₁ δ₂ hι, piFun_tElem δ₁ δ₂ hι, piFun_tElem δ₁ δ₂ hι]
  map_zero' := by rw [← tElem_zero, piFun_tElem δ₁ δ₂ hι]
  map_add' x y := by
    obtain ⟨a, m, rfl⟩ := exists_tElem ι δ₁ δ₂ x
    obtain ⟨b, n, rfl⟩ := exists_tElem ι δ₁ δ₂ y
    rw [tElem_add, piFun_tElem δ₁ δ₂ hι, piFun_tElem δ₁ δ₂ hι, piFun_tElem δ₁ δ₂ hι]

theorem piHom_tElem (hι : Injective ι) (a : A) (m : K) :
    piHom δ₁ δ₂ hι (tElem ι δ₁ δ₂ a m) = a :=
  piFun_tElem δ₁ δ₂ hι a m

theorem piHom_surjective (hι : Injective ι) : Surjective (piHom δ₁ δ₂ hι) :=
  fun a => ⟨tElem ι δ₁ δ₂ a 0, piHom_tElem δ₁ δ₂ hι a 0⟩

/-- The kernel of `π` consists of the elements `tMat 0 m`. -/
theorem piHom_eq_zero_iff (hι : Injective ι) (M : T ι δ₁ δ₂) :
    piHom δ₁ δ₂ hι M = 0 ↔ ∃ m, tElem ι δ₁ δ₂ 0 m = M := by
  obtain ⟨a, m, rfl⟩ := exists_tElem ι δ₁ δ₂ M
  rw [piHom_tElem]
  constructor
  · rintro rfl
    exact ⟨m, rfl⟩
  · rintro ⟨m', h⟩
    obtain ⟨ha, -⟩ := tElem_injective δ₁ δ₂ hι h
    exact ha.symm

/-- The kernel of `π` is a nilpotent ideal: `(tMat 0 m) ^ 2 = 0`. -/
theorem tElem_zero_mul_self (m : K) : tElem ι δ₁ δ₂ 0 m * tElem ι δ₁ δ₂ 0 m = 0 := by
  simp only [tElem_mul, map_zero, zero_mul, mul_zero, add_zero, tElem_zero]

/-- `1 + k` is a unit of `T` for every `k` in the kernel of `π`. -/
theorem isUnit_one_add_of_piHom_eq_zero (hι : Injective ι) (k : T ι δ₁ δ₂)
    (hk : piHom δ₁ δ₂ hι k = 0) : IsUnit (1 + k) := by
  obtain ⟨m, rfl⟩ := (piHom_eq_zero_iff δ₁ δ₂ hι k).mp hk
  have hkk := tElem_zero_mul_self (ι := ι) δ₁ δ₂ m
  set k := tElem ι δ₁ δ₂ 0 m
  have h₁ : (1 + k) * (1 - k) = 1 := by
    calc (1 + k) * (1 - k) = 1 - k * k := by noncomm_ring
      _ = 1 := by rw [hkk, sub_zero]
  have h₂ : (1 - k) * (1 + k) = 1 := by
    calc (1 - k) * (1 + k) = 1 - k * k := by noncomm_ring
      _ = 1 := by rw [hkk, sub_zero]
  exact ⟨⟨1 + k, 1 - k, h₁, h₂⟩, rfl⟩

private theorem isUnit_of_isUnit_mul {M : Type*} [Monoid M] {x y : M} (hxy : IsUnit (x * y))
    (hyx : IsUnit (y * x)) : IsUnit x := by
  obtain ⟨u, hu⟩ := hxy
  obtain ⟨v, hv⟩ := hyx
  have hr : x * (y * ↑u⁻¹) = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
  have hl : (↑v⁻¹ * y) * x = 1 := by rw [mul_assoc, ← hv, Units.inv_mul]
  have e : (↑v⁻¹ * y : M) = y * ↑u⁻¹ := by
    calc (↑v⁻¹ * y : M) = (↑v⁻¹ * y) * (x * (y * ↑u⁻¹)) := by rw [hr, mul_one]
      _ = ((↑v⁻¹ * y) * x) * (y * ↑u⁻¹) := (mul_assoc _ _ _).symm
      _ = y * ↑u⁻¹ := by rw [hl, one_mul]
  refine isUnit_iff_exists.mpr ⟨y * ↑u⁻¹, hr, ?_⟩
  rw [← e]
  exact hl

private theorem isUnit_mul_of_piHom (hι : Injective ι) {x y : T ι δ₁ δ₂}
    (h : piHom δ₁ δ₂ hι x * piHom δ₁ δ₂ hι y = 1) : IsUnit (x * y) := by
  have h' := isUnit_one_add_of_piHom_eq_zero δ₁ δ₂ hι (x * y - 1)
    (by rw [map_sub, map_mul, h, map_one, sub_self])
  have e : 1 + (x * y - 1) = x * y := by abel
  rw [e] at h'
  exact h'

/-- An element of `T` is a unit as soon as its image under `π` is a unit. -/
theorem isUnit_of_isUnit_piHom (hι : Injective ι) (x : T ι δ₁ δ₂)
    (hx : IsUnit (piHom δ₁ δ₂ hι x)) : IsUnit x := by
  obtain ⟨y, hy⟩ := piHom_surjective δ₁ δ₂ hι (↑hx.unit⁻¹ : A)
  refine isUnit_of_isUnit_mul (y := y) (isUnit_mul_of_piHom δ₁ δ₂ hι ?_)
    (isUnit_mul_of_piHom δ₁ δ₂ hι ?_)
  · rw [hy, IsUnit.mul_val_inv]
  · rw [hy, IsUnit.val_inv_mul]

/-- Theorem 2.4 (proof): `tMat a m` is invertible in `T` if and only if `a` is invertible. -/
theorem isUnit_tElem_iff (hι : Injective ι) (a : A) (m : K) :
    IsUnit (tElem ι δ₁ δ₂ a m) ↔ IsUnit a := by
  constructor
  · intro h
    have h' := h.map (piHom δ₁ δ₂ hι)
    rw [piHom_tElem] at h'
    exact h'
  · intro h
    refine isUnit_of_isUnit_piHom δ₁ δ₂ hι _ ?_
    rw [piHom_tElem]
    exact h

/-- Theorem 2.4 (proof): if `δ₁` and `δ₂` vanish on the units of `A`, then `T` is
unit-central. -/
theorem isUnitCentral_T (hι : Injective ι) (hδ : ∀ u : Aˣ, δ₁ (ι u) = 0 ∧ δ₂ (ι u) = 0) :
    IsUnitCentral (T ι δ₁ δ₂) := by
  intro U
  obtain ⟨a, m, hU⟩ := exists_tElem ι δ₁ δ₂ U
  have hu : IsUnit a := by
    rw [← isUnit_tElem_iff δ₁ δ₂ hι a m, hU]
    exact U.isUnit
  obtain ⟨d₁, d₂⟩ := hδ hu.unit
  rw [IsUnit.unit_spec] at d₁ d₂
  refine Subring.mem_center_iff.mpr fun g => ?_
  obtain ⟨b, n, rfl⟩ := exists_tElem ι δ₁ δ₂ g
  rw [← hU, tElem_mul, tElem_mul, d₁, d₂, mul_comm b a]
  exact congrArg (tElem ι δ₁ δ₂ (a * b)) (by ring)

/-- Theorem 2.4 (proof): `T / ker π ≅ A`, `ker π` is nilpotent, so `T` has stable range one when
`A` does. -/
theorem hasStableRangeOne_T (hι : Injective ι) (h : HasStableRangeOne A) :
    HasStableRangeOne (T ι δ₁ δ₂) :=
  HasStableRangeOne.of_surjective_of_isUnit_one_add (piHom δ₁ δ₂ hι) (piHom_surjective δ₁ δ₂ hι)
    (isUnit_one_add_of_piHom_eq_zero δ₁ δ₂ hι) h

end General

section Main

universe u

variable {F : Type u} [Field F] {K : Type*} [Field K] [Algebra (Fxy F) K]
  [Algebra (SR (Fxy F)) K] [IsScalarTower (Fxy F) (SR (Fxy F)) K] [IsFractionRing (SR (Fxy F)) K]
  [Algebra F K] [IsScalarTower F (Fxy F) K]

omit [IsScalarTower F (Fxy F) K] [IsFractionRing (SR (Fxy F)) K] in
/-- Theorem 2.4 (proof): for `X = tMat x 0` and `Y = tMat y 0`,
`XY = [[xy, y, 1], [0, xy, x], [0, 0, xy]]`, i.e. `XY = tMat (xy) 1`. -/
theorem tElem_x_mul_tElem_y {δ₁ δ₂ : Derivation F K K} (hδ₁ : IsPDeriv F K 0 δ₁)
    (hδ₂ : IsPDeriv F K 1 δ₂) :
    tElem (algebraMap (SR (Fxy F)) K) δ₁ δ₂ (ofBase (Fxy F) (X 0)) 0 *
        tElem (algebraMap (SR (Fxy F)) K) δ₁ δ₂ (ofBase (Fxy F) (X 1)) 0 =
      tElem (algebraMap (SR (Fxy F)) K) δ₁ δ₂ (ofBase (Fxy F) (X 0) * ofBase (Fxy F) (X 1)) 1 := by
  rw [tElem_mul]
  obtain ⟨hX₁, -⟩ := hδ₁
  obtain ⟨hX₂, -⟩ := hδ₂
  refine congrArg (tElem _ δ₁ δ₂ _) ?_
  norm_num [algebraMap_ofBase, hX₁, hX₂]

omit [IsScalarTower F (Fxy F) K] [IsFractionRing (SR (Fxy F)) K] in
/-- Theorem 2.4 (proof): `YX = [[xy, y, 0], [0, xy, x], [0, 0, xy]]`, i.e. `YX = tMat (yx) 0`. -/
theorem tElem_y_mul_tElem_x {δ₁ δ₂ : Derivation F K K} (hδ₁ : IsPDeriv F K 0 δ₁)
    (hδ₂ : IsPDeriv F K 1 δ₂) :
    tElem (algebraMap (SR (Fxy F)) K) δ₁ δ₂ (ofBase (Fxy F) (X 1)) 0 *
        tElem (algebraMap (SR (Fxy F)) K) δ₁ δ₂ (ofBase (Fxy F) (X 0)) 0 =
      tElem (algebraMap (SR (Fxy F)) K) δ₁ δ₂ (ofBase (Fxy F) (X 1) * ofBase (Fxy F) (X 0)) 0 := by
  rw [tElem_mul]
  obtain ⟨hX₁, -⟩ := hδ₁
  obtain ⟨hX₂, -⟩ := hδ₂
  refine congrArg (tElem _ δ₁ δ₂ _) ?_
  norm_num [algebraMap_ofBase, hX₁, hX₂]

omit [IsScalarTower F (Fxy F) K] in
/-- Theorem 2.4 (proof): `XY ≠ YX`, so `T` is non-commutative. -/
theorem tElem_x_mul_tElem_y_ne {δ₁ δ₂ : Derivation F K K} (hδ₁ : IsPDeriv F K 0 δ₁)
    (hδ₂ : IsPDeriv F K 1 δ₂) :
    tElem (algebraMap (SR (Fxy F)) K) δ₁ δ₂ (ofBase (Fxy F) (X 0)) 0 *
        tElem (algebraMap (SR (Fxy F)) K) δ₁ δ₂ (ofBase (Fxy F) (X 1)) 0 ≠
      tElem (algebraMap (SR (Fxy F)) K) δ₁ δ₂ (ofBase (Fxy F) (X 1)) 0 *
        tElem (algebraMap (SR (Fxy F)) K) δ₁ δ₂ (ofBase (Fxy F) (X 0)) 0 := by
  rw [tElem_x_mul_tElem_y hδ₁ hδ₂, tElem_y_mul_tElem_x hδ₁ hδ₂]
  intro h
  obtain ⟨-, h₁⟩ := tElem_injective δ₁ δ₂ (IsFractionRing.injective (SR (Fxy F)) K) h
  exact one_ne_zero h₁

/-- **Theorem 2.4.** Let `F` be a field, `K` the field of quotients of `S(F[x, y])` and
`δ₁ = ∂/∂x`, `δ₂ = ∂/∂y` the partial derivatives of Corollary 2.3. Then the ring
`T = {[[a, δ₁ a, m], [0, a, δ₂ a], [0, 0, a]] : a ∈ S(F[x, y]), m ∈ K}` is non-commutative,
unit-central and has stable range one. -/
theorem theorem_2_4 {δ₁ δ₂ : Derivation F K K} (hδ₁ : IsPDeriv F K 0 δ₁)
    (hδ₂ : IsPDeriv F K 1 δ₂) :
    (∃ A B : T (algebraMap (SR (Fxy F)) K) δ₁ δ₂, A * B ≠ B * A) ∧
      IsUnitCentral (T (algebraMap (SR (Fxy F)) K) δ₁ δ₂) ∧
      HasStableRangeOne (T (algebraMap (SR (Fxy F)) K) δ₁ δ₂) := by
  have hι := IsFractionRing.injective (SR (Fxy F)) K
  refine ⟨⟨_, _, tElem_x_mul_tElem_y_ne hδ₁ hδ₂⟩, isUnitCentral_T δ₁ δ₂ hι fun v => ?_,
    hasStableRangeOne_T δ₁ δ₂ hι hasStableRangeOne_SR⟩
  exact ⟨hδ₁.map_units_eq_zero v, hδ₂.map_units_eq_zero v⟩

end Main

end Papers.arxiv_2612_21484

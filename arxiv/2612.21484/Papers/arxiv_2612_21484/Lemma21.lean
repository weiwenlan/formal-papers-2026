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

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Lemma 2.1: unions of chains of UFDs

A countable chain `R₁ ⊆ R₂ ⊆ ⋯` of UFDs with union `R` is modelled as a monotone family
`Rs : ℕ → Subring R` of subrings of a commutative ring `R` that exhausts `R`.

* `isDomain_of_chain`: the union of a chain of domains is a domain.
* `lemma_2_1_prime`: **Lemma 2.1**, first part: every irreducible element of `R` is prime.
* `lemma_2_1_ufd`: **Lemma 2.1**, second part: if irreducibles of `Rᵢ` stay irreducible in
  `Rᵢ₊₁`, then `R` is a UFD.
-/

public section

namespace Papers.arxiv_2612_21484

variable {R : Type*} [CommRing R] (Rs : ℕ → Subring R)

section Stage

variable {Rs}

private theorem exists_stage₂ (hmono : Monotone Rs) (hunion : ∀ x, ∃ i, x ∈ Rs i) (x y : R) :
    ∃ i, x ∈ Rs i ∧ y ∈ Rs i := by
  obtain ⟨i, hi⟩ := hunion x
  obtain ⟨j, hj⟩ := hunion y
  exact ⟨max i j, hmono (le_max_left i j) hi, hmono (le_max_right i j) hj⟩

private theorem exists_stage₄ (hmono : Monotone Rs) (hunion : ∀ x, ∃ i, x ∈ Rs i)
    (x y z w : R) : ∃ i, x ∈ Rs i ∧ y ∈ Rs i ∧ z ∈ Rs i ∧ w ∈ Rs i := by
  obtain ⟨i, hx, hy⟩ := exists_stage₂ hmono hunion x y
  obtain ⟨j, hz, hw⟩ := exists_stage₂ hmono hunion z w
  exact ⟨max i j, hmono (le_max_left i j) hx, hmono (le_max_left i j) hy,
    hmono (le_max_right i j) hz, hmono (le_max_right i j) hw⟩

end Stage

/-- The union of a chain of domains is a domain. -/
theorem isDomain_of_chain (hmono : Monotone Rs) (hunion : ∀ x, ∃ i, x ∈ Rs i)
    [∀ i, IsDomain (Rs i)] : IsDomain R := by
  have : Nontrivial R := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h' : (0 : Rs 0) = 1 := Subtype.ext h
    exact zero_ne_one h'
  have : NoZeroDivisors R := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨i, ha, hb⟩ := exists_stage₂ hmono hunion a b
    have h0 : (⟨a, ha⟩ : Rs i) * ⟨b, hb⟩ = 0 := Subtype.ext hab
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  exact NoZeroDivisors.to_isDomain R

/-- An irreducible element associated to a finite product is associated to one of the
factors. -/
private theorem exists_mem_associated_of_irreducible {M : Type*} [CommMonoid M] {p : M}
    (hp : Irreducible p) (m : Multiset M) (h : Associated p m.prod) :
    ∃ q ∈ m, Associated p q := by
  induction m using Multiset.induction_on generalizing p with
  | empty =>
    rw [Multiset.prod_zero] at h
    exact absurd (associated_one_iff_isUnit.mp h) hp.not_isUnit
  | cons q m ih =>
    rw [Multiset.prod_cons] at h
    rcases (h.irreducible hp).isUnit_or_isUnit rfl with hq | hm
    · obtain ⟨q', hq', hpq'⟩ := ih hp (h.trans (associated_unit_mul_left _ _ hq))
      exact ⟨q', Multiset.mem_cons_of_mem hq', hpq'⟩
    · exact ⟨q, Multiset.mem_cons_self q m, h.trans (associated_mul_unit_left _ _ hm)⟩

/-- **Lemma 2.1** (first part). Let `R₁ ⊆ R₂ ⊆ ⋯` be a countable chain of UFDs and
`R = ⋃ Rᵢ`. Then every irreducible element of `R` is prime in `R`. -/
theorem lemma_2_1_prime (hmono : Monotone Rs) (hunion : ∀ x, ∃ i, x ∈ Rs i)
    [∀ i, UniqueFactorizationMonoid (Rs i)] (p : R)
    (hp : Irreducible p) : Prime p := by
  refine ⟨hp.ne_zero, hp.not_isUnit, fun a b ⟨c, hc⟩ => ?_⟩
  obtain ⟨i, hpi, hai, hbi, hci⟩ := exists_stage₄ hmono hunion p a b c
  have hp0 : (⟨p, hpi⟩ : Rs i) ≠ 0 := fun h => hp.ne_zero (congrArg Subtype.val h)
  have hassoc := (UniqueFactorizationMonoid.factors_prod hp0).map (Rs i).subtype
  rw [map_multiset_prod] at hassoc
  obtain ⟨q', hq'm, hpq⟩ := exists_mem_associated_of_irreducible hp _ hassoc.symm
  obtain ⟨q, hqm, rfl⟩ := Multiset.mem_map.mp hq'm
  have hqprime := UniqueFactorizationMonoid.prime_of_factor q hqm
  have hqdvd : q ∣ ⟨a, hai⟩ * ⟨b, hbi⟩ := by
    refine (UniqueFactorizationMonoid.dvd_of_mem_factors hqm).trans ⟨⟨c, hci⟩, ?_⟩
    exact Subtype.ext hc
  rcases hqprime.dvd_or_dvd hqdvd with h | h
  · exact Or.inl (hpq.dvd.trans (map_dvd (Rs i).subtype h))
  · exact Or.inr (hpq.dvd.trans (map_dvd (Rs i).subtype h))

variable {Rs} in
/-- If irreducibles of each `Rᵢ` stay irreducible in `Rᵢ₊₁`, an irreducible element of `Rᵢ` is
irreducible in every later `Rⱼ`. -/
private theorem irreducible_inclusion_of_le (hmono : Monotone Rs)
    (hirr : ∀ i (p : Rs i), Irreducible p → Irreducible (Subring.inclusion (hmono i.le_succ) p))
    {i j : ℕ} (hij : i ≤ j) (p : Rs i) (hp : Irreducible p) :
    Irreducible (Subring.inclusion (hmono hij) p) := by
  induction j, hij using Nat.le_induction with
  | base => exact hp
  | succ j hij ih => exact hirr j _ ih

variable {Rs} in
/-- If irreducibles of each `Rᵢ` stay irreducible in `Rᵢ₊₁`, then an irreducible element of
any `Rᵢ` is irreducible in the union `R`. -/
private theorem irreducible_of_irreducible_stage (hmono : Monotone Rs)
    (hunion : ∀ x, ∃ i, x ∈ Rs i)
    (hirr : ∀ i (p : Rs i), Irreducible p → Irreducible (Subring.inclusion (hmono i.le_succ) p))
    {i : ℕ} (p : Rs i) (hp : Irreducible p) : Irreducible (p : R) := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨j, hvj⟩ := hunion v
    have hj := irreducible_inclusion_of_le hmono hirr (le_max_left i j) p hp
    refine hj.not_isUnit (isUnit_iff_exists_inv.mpr ⟨⟨v, hmono (le_max_right i j) hvj⟩, ?_⟩)
    exact Subtype.ext hv
  · obtain ⟨j, ha, hb⟩ := exists_stage₂ hmono hunion a b
    have hj := irreducible_inclusion_of_le hmono hirr (le_max_left i j) p hp
    rcases hj.isUnit_or_isUnit (a := ⟨a, hmono (le_max_right i j) ha⟩)
      (b := ⟨b, hmono (le_max_right i j) hb⟩) (Subtype.ext hab) with h | h
    · exact Or.inl (h.map (Rs (max i j)).subtype)
    · exact Or.inr (h.map (Rs (max i j)).subtype)

/-- **Lemma 2.1** (second part). Let `R₁ ⊆ R₂ ⊆ ⋯` be a countable chain of UFDs with union `R`.
If every irreducible element of `Rᵢ` is irreducible in `Rᵢ₊₁`, then `R` is also a UFD. -/
theorem lemma_2_1_ufd (hmono : Monotone Rs) (hunion : ∀ x, ∃ i, x ∈ Rs i)
    [∀ i, IsDomain (Rs i)] [∀ i, UniqueFactorizationMonoid (Rs i)]
    (hirr : ∀ i (p : Rs i), Irreducible p → Irreducible (Subring.inclusion (hmono i.le_succ) p)) :
    IsDomain R ∧ UniqueFactorizationMonoid R := by
  have hdom := isDomain_of_chain Rs hmono hunion
  refine ⟨hdom, UniqueFactorizationMonoid.of_exists_prime_factors fun a ha => ?_⟩
  obtain ⟨i, hai⟩ := hunion a
  have ha0 : (⟨a, hai⟩ : Rs i) ≠ 0 := fun h => ha (congrArg Subtype.val h)
  refine ⟨(UniqueFactorizationMonoid.factors (⟨a, hai⟩ : Rs i)).map (Rs i).subtype,
    fun b hb => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hb
    exact lemma_2_1_prime Rs hmono hunion _ (irreducible_of_irreducible_stage hmono hunion hirr q
      (UniqueFactorizationMonoid.irreducible_of_factor q hq))
  · rw [← map_multiset_prod]
    exact (UniqueFactorizationMonoid.factors_prod ha0).map (Rs i).subtype

end Papers.arxiv_2612_21484

/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Menghan Ma, Buze Guo, Qinghai Liu,
   Yanmei Hong, "Rainbow pancyclicity in a graph collection under Ore's condition",
   arXiv:2612.38343 (v1), https://arxiv.org/abs/2612.38343. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2612_38343.Switch

/-!
# Section 3: triples (Definition 3.1) and the extension assertion

An ordering `e₁, …, e_m` of a set `R` of edges is encoded by `o : ℕ → Sym2 V` with
`o j = e_{j+1}` (`j < m`), so the paper's index `j ∈ [m]` is `j - 1` here and `e₁ = o 0`.
Condition (ii) of Definition 3.1 is `Chain G φ m o`.

* `IsTripleWith`, `IsTriple`: **Definition 3.1**.
* `IsTripleWith.exists_ext`: the assertion following Definition 3.1 (for each `j ∈ [m]`, `φ|_Q`
  extends to a bijection `φ_j : E(C) \ {t, e_j} → [n] \ {a, i}` with `φ_j(e) ∈ col(e)` and
  `φ_j(e_k) = φ(e_k)` for `j < k ≤ m`). Its combinatorial core is `ext_aux`, which is what the
  proof of Theorem 3.1 uses.
-/

public section

namespace Papers.arxiv_2612_38343

open SimpleGraph Finset

variable {V ι : Type*}

/-- Condition (ii) of Definition 3.1 for the ordering `o 0, …, o (m-1)`: every edge after the
first has its colour `φ(e_j)` in `col(e_h)` for an earlier edge `e_h`. -/
@[expose] def Chain (G : ι → SimpleGraph V) (φ : Sym2 V → ι) (m : ℕ) (o : ℕ → Sym2 V) :
    Prop :=
  ∀ j < m, 0 < j → ∃ h < j, o h ∈ (G (φ (o j))).edgeSet

/-- Prepend an edge `x` to the ordering `o`. -/
@[expose] def ocons (x : Sym2 V) (o : ℕ → Sym2 V) : ℕ → Sym2 V
  | 0 => x
  | j + 1 => o j

@[simp] theorem ocons_zero (x : Sym2 V) (o : ℕ → Sym2 V) : ocons x o 0 = x := rfl

@[simp] theorem ocons_succ (x : Sym2 V) (o : ℕ → Sym2 V) (j : ℕ) : ocons x o (j + 1) = o j :=
  rfl

theorem chain_one (G : ι → SimpleGraph V) (φ : Sym2 V → ι) (o : ℕ → Sym2 V) : Chain G φ 1 o :=
  fun _ hj h0 => absurd hj (by omega)

theorem chain_congr {G : ι → SimpleGraph V} {φ φ' : Sym2 V → ι} {m : ℕ} {o : ℕ → Sym2 V}
    (hc : Chain G φ m o) (h : ∀ j < m, φ' (o j) = φ (o j)) : Chain G φ' m o := by
  intro j hj h0
  rw [h j hj]
  exact hc j hj h0

/-- Prepending `x` keeps condition (ii) when `φ(e₁) ∈ col(x)`. -/
theorem chain_cons {G : ι → SimpleGraph V} {φ : Sym2 V → ι} {m : ℕ} {o : ℕ → Sym2 V}
    (hc : Chain G φ m o) {x : Sym2 V} (hx : x ∈ (G (φ (o 0))).edgeSet) :
    Chain G φ (m + 1) (ocons x o) := by
  intro j hj h0
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact ⟨0, by omega, hx⟩
  · obtain ⟨h, hh, hm⟩ := hc j (by omega) hj0
    exact ⟨h + 1, by omega, hm⟩

theorem ocons_inj {m : ℕ} {o : ℕ → Sym2 V} (ho : ∀ j k, j < m → k < m → o j = o k → j = k)
    {x : Sym2 V} (hx : ∀ j < m, o j ≠ x) :
    ∀ j k, j < m + 1 → k < m + 1 → ocons x o j = ocons x o k → j = k := by
  intro j k hj hk h
  rcases j with _ | j <;> rcases k with _ | k
  · rfl
  · exact absurd h.symm (hx k (by omega))
  · exact absurd h (hx j (by omega))
  · simp only [ocons_succ] at h
    rw [ho j k (by omega) (by omega) h]

section Ext

variable [DecidableEq V] {G : ι → SimpleGraph V} {S : Finset (Sym2 V)} {φ : Sym2 V → ι}
  {i : ι} {m : ℕ} {o : ℕ → Sym2 V}

/-- The data `φ_j` of the assertion following Definition 3.1, for the edge `x = e_j` with index
`j`: a colouring of `S \ {x}` (`S = E(C) \ {t}`) that is injective, avoids `a, i`, respects
`col`, agrees with `φ` on `Q = S \ R` and on `e_k`, `k > j`. -/
@[expose] def ExtData (G : ι → SimpleGraph V) (S : Finset (Sym2 V)) (φ : Sym2 V → ι) (i : ι) (m : ℕ)
    (o : ℕ → Sym2 V) (j : ℕ) (ψ : Sym2 V → ι) : Prop :=
  Set.InjOn ψ ↑(S.erase (o j)) ∧ (∀ e ∈ S.erase (o j), ψ e ≠ φ (o 0) ∧ ψ e ≠ i) ∧
    (∀ e ∈ S.erase (o j), e ∈ (G (ψ e)).edgeSet) ∧ (∀ e ∈ S, (∀ k < m, o k ≠ e) → ψ e = φ e) ∧
    ∀ k, j < k → k < m → ψ (o k) = φ (o k)

theorem extData_zero (hinj : Set.InjOn φ S) (hi : ∀ e ∈ S, φ e ≠ i)
    (hcol : ∀ e ∈ S, e ∈ (G (φ e)).edgeSet) (h0 : o 0 ∈ S) : ExtData G S φ i m o 0 φ := by
  refine ⟨hinj.mono (coe_subset.mpr (erase_subset _ _)), fun e he => ?_,
    fun e he => hcol e (mem_of_mem_erase he), fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨hne, heS⟩ := mem_erase.mp he
  exact ⟨fun h => hne (hinj heS h0 h), hi e heS⟩

theorem extData_step (ho : ∀ j < m, o j ∈ S) (hoinj : ∀ j k, j < m → k < m → o j = o k → j = k)
    {h j : ℕ} (hhj : h < j) (hj : j < m) (hcol : o h ∈ (G (φ (o j))).edgeSet) {ψ : Sym2 V → ι}
    (hψ : ExtData G S φ i m o h ψ) :
    ExtData G S φ i m o j (Function.update ψ (o h) (ψ (o j))) := by
  obtain ⟨hinj, hav, hc, hQ, hlate⟩ := hψ
  have hxy : o h ≠ o j := fun e => absurd (hoinj h j (by omega) hj e) (by omega)
  have hyS : o j ∈ S.erase (o h) := mem_erase.mpr ⟨hxy.symm, ho j hj⟩
  have hS : ∀ e ∈ S.erase (o j), e ≠ o h → e ∈ S.erase (o h) := fun e he hne =>
    mem_erase.mpr ⟨hne, mem_of_mem_erase he⟩
  refine ⟨fun e₁ he₁ e₂ he₂ heq => ?_, fun e he => ?_, fun e he => ?_, fun e he hR => ?_,
    fun k hk hkm => ?_⟩
  · simp only [Function.update_apply] at heq
    have h₁ := mem_erase.mp he₁
    have h₂ := mem_erase.mp he₂
    split_ifs at heq with k₁ k₂ k₂
    · rw [k₁, k₂]
    · exact absurd (hinj hyS (hS e₂ he₂ k₂) heq) (Ne.symm h₂.1)
    · exact absurd (hinj (hS e₁ he₁ k₁) hyS heq) h₁.1
    · exact hinj (hS e₁ he₁ k₁) (hS e₂ he₂ k₂) heq
  · rw [Function.update_apply]
    split_ifs with hk
    · exact hav _ hyS
    · exact hav e (hS e he hk)
  · rw [Function.update_apply]
    split_ifs with hk
    · rw [hk, hlate j hhj hj]
      exact hcol
    · exact hc e (hS e he hk)
  · have hne : e ≠ o h := fun hk => hR h (by omega) hk.symm
    rw [Function.update_of_ne hne]
    exact hQ e he hR
  · have hne : o k ≠ o h := fun e => absurd (hoinj k h hkm (by omega) e) (by omega)
    rw [Function.update_of_ne hne]
    exact hlate k (by omega) hkm

/-- The combinatorial core of the assertion following Definition 3.1, proved (as in the paper)
by strong induction on `j`. -/
theorem ext_aux (hinj : Set.InjOn φ S) (hi : ∀ e ∈ S, φ e ≠ i)
    (hcol : ∀ e ∈ S, e ∈ (G (φ e)).edgeSet) (ho : ∀ j < m, o j ∈ S)
    (hoinj : ∀ j k, j < m → k < m → o j = o k → j = k) (hch : Chain G φ m o) {j : ℕ}
    (hj : j < m) : ∃ ψ, ExtData G S φ i m o j ψ := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨φ, extData_zero hinj hi hcol (ho 0 hj)⟩
    · obtain ⟨h, hhj, hcolh⟩ := hch j hj hj0
      obtain ⟨ψ, hψ⟩ := ih h hhj (by omega)
      exact ⟨_, extData_step ho hoinj hhj hj hcolh hψ⟩

end Ext

/-- A colouring that is injective on `S` and maps `S` into `{a, i}ᶜ` is a bijection onto
`{a, i}ᶜ` when `|S| = |{i}ᶜ| - 1`. -/
theorem bijOn_of_card [Finite ι] {S : Finset (Sym2 V)} {ψ : Sym2 V → ι} {a i : ι} (hai : a ≠ i)
    (hinj : Set.InjOn ψ ↑S) (hmaps : ∀ e ∈ S, ψ e ≠ a ∧ ψ e ≠ i)
    (hcard : S.card + 1 = ({i}ᶜ : Set ι).ncard) : Set.BijOn ψ ↑S ({a, i}ᶜ : Set ι) := by
  have hmaps' : Set.MapsTo ψ ↑S ({a, i}ᶜ : Set ι) := fun e he => by
    obtain ⟨h1, h2⟩ := hmaps e he
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h1, h2⟩
  refine ⟨hmaps', hinj, ?_⟩
  have hsub : ψ '' ↑S ⊆ ({a, i}ᶜ : Set ι) := Set.image_subset_iff.mpr hmaps'
  have hai' : ({a, i}ᶜ : Set ι) = {i}ᶜ \ {a} := by
    ext c
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
      not_or]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  have hc : ({a, i}ᶜ : Set ι).ncard ≤ (ψ '' ↑S).ncard := by
    rw [hinj.ncard_image, Set.ncard_coe_finset, hai',
      Set.ncard_sdiff_singleton_of_mem (by simpa using hai)]
    omega
  exact (Set.eq_of_subset_of_ncard_le hsub hc).symm.subset

section Def

variable [DecidableEq V]

/-- **Definition 3.1** (with the ordering `o`, the colour `i` and the bijection `φ` fixed).
`E` is the edge set of a Hamiltonian cycle `C` of the complete graph on `V`,
`E = R ∪ {t} ∪ Q` with `R, {t}, Q` pairwise disjoint and `R ≠ ∅`; `o 0, …, o (|R| - 1)` is an
ordering `e₁, …, e_m` of `R`; `φ : E \ {t} → ι \ {i}` is a bijection with
(i) `φ(e) ∈ col(e)` for `e ∈ E \ {t}` and (ii) `Chain G φ |R| o`. -/
structure IsTripleWith (G : ι → SimpleGraph V) (E R Q : Finset (Sym2 V)) (t : Sym2 V)
    (o : ℕ → Sym2 V) (i : ι) (φ : Sym2 V → ι) : Prop where
  ham : ∃ (u : V) (C : (⊤ : SimpleGraph V).Walk u u), C.IsHamiltonianCycle ∧
    C.edges.toFinset = E
  partition : E = R ∪ {t} ∪ Q
  disj : Disjoint R Q
  t_R : t ∉ R
  t_Q : t ∉ Q
  R_ne : R.Nonempty
  ord : Set.BijOn o (Set.Iio R.card) ↑R
  bij : Set.BijOn φ ↑(E.erase t) {i}ᶜ
  col : ∀ e ∈ E.erase t, e ∈ (G (φ e)).edgeSet
  chain : Chain G φ R.card o

/-- **Definition 3.1**: `(R, t, Q)` is a triple (on the Hamiltonian cycle with edge set `E`) if
some ordering of `R`, colour `i` and bijection `φ` satisfy (i) and (ii). -/
def IsTriple (G : ι → SimpleGraph V) (E R Q : Finset (Sym2 V)) (t : Sym2 V) : Prop :=
  ∃ (o : ℕ → Sym2 V) (i : ι) (φ : Sym2 V → ι), IsTripleWith G E R Q t o i φ

theorem IsTripleWith.mem_erase {G : ι → SimpleGraph V} {E R Q : Finset (Sym2 V)}
    {t : Sym2 V} {o : ℕ → Sym2 V} {i : ι} {φ : Sym2 V → ι} (h : IsTripleWith G E R Q t o i φ)
    {e : Sym2 V} : e ∈ E.erase t ↔ e ∈ R ∨ e ∈ Q := by
  rw [Finset.mem_erase, h.partition, mem_union, mem_union, mem_singleton]
  constructor
  · rintro ⟨hne, (h1 | h1) | h1⟩
    exacts [Or.inl h1, absurd h1 hne, Or.inr h1]
  · rintro (h1 | h1)
    · exact ⟨fun ht => h.t_R (ht ▸ h1), Or.inl (Or.inl h1)⟩
    · exact ⟨fun ht => h.t_Q (ht ▸ h1), Or.inr h1⟩

/-- **The assertion following Definition 3.1.** For a triple `(R, t, Q)` with ordering
`e₁, …, e_m` and bijection `φ`, and `a = φ(e₁)`, for each `j ∈ [m]` the map `φ|_Q` extends to
a bijection `φ_j : E(C) \ {t, e_j} → [n] \ {a, i}` with `φ_j(e) ∈ col(e)` for each
`e ∈ E(C) \ {t, e_j}` and `φ_j(e_k) = φ(e_k)` for `j < k ≤ m`. -/
theorem IsTripleWith.exists_ext [Finite ι] {G : ι → SimpleGraph V}
    {E R Q : Finset (Sym2 V)} {t : Sym2 V} {o : ℕ → Sym2 V} {i : ι} {φ : Sym2 V → ι}
    (h : IsTripleWith G E R Q t o i φ) {j : ℕ} (hj : j < R.card) :
    ∃ φj : Sym2 V → ι, Set.BijOn φj ↑((E.erase t).erase (o j)) ({φ (o 0), i}ᶜ : Set ι) ∧
      (∀ e ∈ (E.erase t).erase (o j), e ∈ (G (φj e)).edgeSet) ∧ (∀ e ∈ Q, φj e = φ e) ∧
      ∀ k, j < k → k < R.card → φj (o k) = φ (o k) := by
  have hoR : ∀ k < R.card, o k ∈ R := fun k hk => h.ord.mapsTo (Set.mem_Iio.mpr hk)
  have ho : ∀ k < R.card, o k ∈ E.erase t := fun k hk => h.mem_erase.mpr (Or.inl (hoR k hk))
  have hoinj : ∀ k l, k < R.card → l < R.card → o k = o l → k = l := fun k l hk hl e =>
    h.ord.injOn (Set.mem_Iio.mpr hk) (Set.mem_Iio.mpr hl) e
  have hi : ∀ e ∈ E.erase t, φ e ≠ i := fun e he => h.bij.mapsTo (mem_coe.mpr he)
  obtain ⟨ψ, hinj, hav, hcol, hQ, hlate⟩ :=
    ext_aux h.bij.injOn hi h.col ho hoinj h.chain hj
  refine ⟨ψ, bijOn_of_card (hi _ (ho 0 (by omega))) hinj hav ?_, hcol, fun e he => ?_, hlate⟩
  · rw [← h.bij.image_eq, h.bij.injOn.ncard_image, Set.ncard_coe_finset,
      card_erase_of_mem (ho j hj)]
    have : 0 < (E.erase t).card := card_pos.mpr ⟨_, ho j hj⟩
    omega
  · refine hQ e (h.mem_erase.mpr (Or.inr he)) fun k hk hke => ?_
    exact Finset.disjoint_left.mp h.disj (hke ▸ hoR k hk) he

end Def

end Papers.arxiv_2612_38343

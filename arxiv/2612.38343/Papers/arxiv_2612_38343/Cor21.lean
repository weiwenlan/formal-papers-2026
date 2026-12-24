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
public import Papers.arxiv_2612_38343.Bridge

/-!
# Corollary 2.1 (Li, Li and Li): rainbow Hamiltonian paths

The paper quotes this result from Li, Li and Li (*Rainbow structures in a collection of graphs
with degree conditions*, Corollary 2.2) without proof; it is proved here from scratch.

**Corollary 2.1.** If `G₁, …, Gₙ` are `n`-vertex graphs on a common vertex set with
`σ₂(Gᵢ) ≥ n - 1` for each `i`, then `{G₁, …, Gₙ}` contains a rainbow Hamiltonian path.

Proof sketch: take a rainbow path `P = v₀ ⋯ v_{ℓ-1}` of maximal order `ℓ < n`. Its ends have
all their neighbours in `P` in every unused colour; using two unused colours and `σ₂ ≥ n - 1`
one closes `P` into a rainbow `ℓ`-cycle on `V(P)`, and an unused colour then attaches an
outside vertex to this cycle, giving a longer rainbow path.
-/

public section

namespace Papers.arxiv_2612_38343

open SimpleGraph Finset

variable {V ι : Type*}

theorem exists_max_nat {p : ℕ → Prop} (n : ℕ) {m : ℕ} (hm : p m) (hb : ∀ k, p k → k ≤ n) :
    ∃ k, p k ∧ ∀ k', p k' → k' ≤ k := by
  classical
  exact ⟨Nat.findGreatest p n, Nat.findGreatest_spec (hb m hm) hm,
    fun k hk => Nat.le_findGreatest (hb k hk) hk⟩

namespace RPath

variable {G : ι → SimpleGraph V} {l : ℕ}

/-- The reversed path `v_{l-1} ⋯ v₀`. -/
@[expose] def reverse (P : RPath G l) : RPath G l where
  v m := P.v (l - 1 - m)
  a m := P.a (l - 2 - m)
  v_inj i j hi hj h := by
    have := P.v_inj _ _ (by omega) (by omega) h
    omega
  a_inj i j hi hj h := by
    have := P.a_inj _ _ (by omega) (by omega) h
    omega
  adj m hm := by
    have h := P.adj (l - 2 - m) (by omega)
    rw [show l - 2 - m + 1 = l - 1 - m by omega] at h
    rw [show l - 1 - (m + 1) = l - 2 - m by omega]
    exact h.symm

theorem reverse_v (P : RPath G l) (m : ℕ) : P.reverse.v m = P.v (l - 1 - m) := rfl

theorem reverse_a (P : RPath G l) (m : ℕ) : P.reverse.a m = P.a (l - 2 - m) := rfl

/-- Prepend a new vertex `u` joined to `v₀` in a new colour `c`. -/
@[expose] def cons (P : RPath G l) (u : V) (c : ι) (hu : ∀ m < l, P.v m ≠ u)
    (hc : ∀ m, m + 1 < l → P.a m ≠ c) (hadj : (G c).Adj u (P.v 0)) : RPath G (l + 1) where
  v m := if m = 0 then u else P.v (m - 1)
  a m := if m = 0 then c else P.a (m - 1)
  v_inj i j hi hj h := by
    split_ifs at h with h1 h2 h2
    · omega
    · exact absurd h.symm (hu _ (by omega))
    · exact absurd h (hu _ (by omega))
    · have := P.v_inj _ _ (by omega) (by omega) h
      omega
  a_inj i j hi hj h := by
    split_ifs at h with h1 h2 h2
    · omega
    · exact absurd h.symm (hc _ (by omega))
    · exact absurd h (hc _ (by omega))
    · have := P.a_inj _ _ (by omega) (by omega) h
      omega
  adj m hm := by
    rcases m with _ | m
    · simpa using hadj
    · simpa using P.adj m (by omega)

/-- A rainbow path of order `2` on an edge `zw` of `G c`. -/
@[expose] def two {c : ι} {z w : V} (h : (G c).Adj z w) : RPath G 2 where
  v m := if m = 0 then z else w
  a _ := c
  v_inj i j hi hj h' := by
    split_ifs at h' <;> first | omega | exact absurd h' h.ne | exact absurd h'.symm h.ne
  a_inj i j hi hj _ := by omega
  adj m hm := by
    obtain rfl : m = 0 := by omega
    simpa using h

theorem card_le [Fintype V] (P : RPath G l) : l ≤ Fintype.card V := by
  classical
  have h : ((range l).image P.v).card = l := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj h
    exact P.v_inj i j (mem_range.mp hi) (mem_range.mp hj) h
  rw [← h]
  exact card_le_univ _

end RPath

/-- Forget the closing edge of a rainbow cycle. -/
@[expose] def RCyc.toPath {G : ι → SimpleGraph V} {l : ℕ} (C : RCyc G l) : RPath G l where
  v := C.v
  a := C.a
  v_inj := C.v_inj
  a_inj i j hi hj h := C.a_inj i j (by omega) (by omega) h
  adj m _ := C.adj m

section Degree

variable {G : ι → SimpleGraph V} {l : ℕ}

/-- A rainbow `l`-cycle (`l < n`) and a colour unused by it give a rainbow path of order
`l + 1`, provided `σ₂ ≥ n - 1` in that colour. -/
theorem RCyc.extend [Fintype V] [∀ i, DecidableRel (G i).Adj] (C : RCyc G l) (hl : 0 < l)
    (hlV : l < Fintype.card V) {c : ι} (hc : ∀ m, C.a m ≠ c)
    (hσ : ∀ x y, x ≠ y → ¬ (G c).Adj x y →
      Fintype.card V - 1 ≤ (G c).degree x + (G c).degree y) :
    Nonempty (RPath G (l + 1)) := by
  classical
  by_contra hne
  have hno : ∀ m u, u ∉ C.vset → ¬ (G c).Adj u (C.v m) := by
    intro m u hu h
    have h' : (G c).Adj u ((C.rot m).toPath.v 0) := by
      rw [show m = 0 + m from (Nat.zero_add m).symm] at h
      exact h
    exact hne ⟨(C.rot m).toPath.cons u c
      (fun k _ hk => hu (by rw [← hk]; exact C.v_mem_vset hl _)) (fun k _ => hc (k + m)) h'⟩
  obtain ⟨u, hu⟩ : ∃ u, u ∉ C.vset := by
    by_contra! hall
    have h := C.card_vset
    rw [eq_univ_of_forall hall, card_univ] at h
    omega
  have hz := C.v_mem_vset hl 0
  have hzu : C.v 0 ≠ u := fun h => hu (h ▸ hz)
  have h1 : (G c).degree (C.v 0) ≤ l - 1 := by
    rw [← card_neighborFinset_eq_degree]
    calc _ ≤ (C.vset.erase (C.v 0)).card := by
          refine card_le_card fun w hw => ?_
          rw [mem_neighborFinset] at hw
          rw [mem_erase]
          refine ⟨hw.ne.symm, ?_⟩
          by_contra hw'
          exact hno 0 w hw' hw.symm
      _ = l - 1 := by rw [card_erase_of_mem hz, C.card_vset]
  have h2 : (G c).degree u ≤ Fintype.card V - l - 1 := by
    rw [← card_neighborFinset_eq_degree]
    calc _ ≤ (C.vsetᶜ.erase u).card := by
          refine card_le_card fun w hw => ?_
          rw [mem_neighborFinset] at hw
          rw [mem_erase, mem_compl]
          refine ⟨hw.ne.symm, fun hw' => ?_⟩
          obtain ⟨m, rfl⟩ := (C.mem_vset hl).mp hw'
          exact hno m u hu hw
      _ = Fintype.card V - l - 1 := by
          rw [card_erase_of_mem (mem_compl.mpr hu), card_compl, C.card_vset]
  have := hσ _ _ hzu fun h => hno 0 u hu h.symm
  omega

/-- The vertex-index map of the cycle `v₀ v_{j+1} ⋯ v_{l-1} v_j ⋯ v₁ v₀`. -/
def crossIdx (l j m : ℕ) : ℕ := if m = 0 then 0 else if m ≤ l - 1 - j then j + m else l - m

theorem crossIdx_inj {l j i k : ℕ} (hj : j + 2 ≤ l) (hi : i < l) (hk : k < l)
    (h : crossIdx l j i = crossIdx l j k) : i = k := by
  unfold crossIdx at h
  split_ifs at h <;> omega

theorem crossIdx_lt {l j m : ℕ} (hj : j + 2 ≤ l) (hm : m < l) : crossIdx l j m < l := by
  unfold crossIdx
  split_ifs <;> omega

theorem crossIdx_eq {l j m k : ℕ} (hj : j + 2 ≤ l)
    (h : (m = 0 ∧ k = 0) ∨ (0 < m ∧ m ≤ l - 1 - j ∧ k = j + m) ∨
      (l - 1 - j < m ∧ k = l - m)) :
    crossIdx l j m = k := by
  unfold crossIdx
  split_ifs <;> omega

/-- The colour map of the cycle `v₀ v_{j+1} ⋯ v_{l-1} v_j ⋯ v₁ v₀`. -/
def crossCol (a : ℕ → ι) (s t : ι) (l j m : ℕ) : ι :=
  if m = 0 then s else if m < l - 1 - j then a (j + m) else if m = l - 1 - j then t
  else a (l - m - 1)

namespace RPath

theorem adj_cross (P : RPath G l) {j : ℕ} {s t : ι} {m : ℕ} (hj : j + 2 ≤ l)
    (hA : (G s).Adj (P.v 0) (P.v (j + 1)))
    (hB : (G t).Adj (P.v j) (P.v (l - 1))) (hm : m < l) :
    (G (crossCol P.a s t l j m)).Adj (P.v (crossIdx l j m)) (P.v (crossIdx l j (m + 1))) := by
  rcases (by omega : m = 0 ∨ (0 < m ∧ m < l - 1 - j) ∨ m = l - 1 - j ∨ l - 1 - j < m) with
    h | h | h | h
  · have hc : crossCol P.a s t l j m = s := by simp [crossCol, h]
    rw [hc, crossIdx_eq hj (k := 0) (by omega), crossIdx_eq hj (k := j + 1) (by omega)]
    exact hA
  · have hc : crossCol P.a s t l j m = P.a (j + m) := by
      unfold crossCol; split_ifs <;> first | rfl | omega
    rw [hc, crossIdx_eq hj (k := j + m) (by omega), crossIdx_eq hj (k := j + m + 1) (by omega)]
    exact P.adj _ (by omega)
  · have hc : crossCol P.a s t l j m = t := by unfold crossCol; split_ifs <;> first | rfl | omega
    rw [hc, crossIdx_eq hj (k := l - 1) (by omega), crossIdx_eq hj (k := j) (by omega)]
    exact hB.symm
  · have hc : crossCol P.a s t l j m = P.a (l - m - 1) := by
      unfold crossCol; split_ifs <;> first | rfl | omega
    rw [hc, crossIdx_eq hj (k := l - m) (by omega), crossIdx_eq hj (k := l - m - 1) (by omega)]
    have h' := P.adj (l - m - 1) (by omega)
    rw [show l - m - 1 + 1 = l - m by omega] at h'
    exact h'.symm

/-- Crossing edges `v₀ v_{j+1} ∈ G_s` and `v_j v_{l-1} ∈ G_t` with new colours `s ≠ t` close
the path into the rainbow `l`-cycle `v₀ v_{j+1} ⋯ v_{l-1} v_j ⋯ v₁ v₀`. -/
theorem cycle_of_cross (P : RPath G l) {j : ℕ} (hj : j + 2 ≤ l) {s t : ι} (hst : s ≠ t)
    (hs : ∀ m, m + 1 < l → P.a m ≠ s) (ht : ∀ m, m + 1 < l → P.a m ≠ t)
    (hA : (G s).Adj (P.v 0) (P.v (j + 1))) (hB : (G t).Adj (P.v j) (P.v (l - 1))) :
    ∃ C : RCyc G l, ∀ m < l, ∃ k < l, C.v m = P.v k := by
  have hw : ∀ i k, i < l → k < l → P.v (crossIdx l j i) = P.v (crossIdx l j k) → i = k :=
    fun i k hi hk h => crossIdx_inj hj hi hk
      (P.v_inj _ _ (crossIdx_lt hj hi) (crossIdx_lt hj hk) h)
  have hc : ∀ i k, i < l → k < l → crossCol P.a s t l j i = crossCol P.a s t l j k → i = k := by
    intro i k hi hk h
    unfold crossCol at h
    split_ifs at h <;> first
      | omega
      | exact absurd h hst
      | exact absurd h hst.symm
      | exact absurd h (hs _ (by omega))
      | exact absurd h.symm (hs _ (by omega))
      | exact absurd h (ht _ (by omega))
      | exact absurd h.symm (ht _ (by omega))
      | (have := P.a_inj _ _ (by omega) (by omega) h; omega)
  have hwk : P.v (crossIdx l j l) = P.v (crossIdx l j 0) := by
    rw [crossIdx_eq hj (k := 0) (by omega), crossIdx_eq hj (k := 0) (by omega)]
  obtain ⟨C, hCv, -⟩ := RCyc.exists_ofFn (G := G) (by omega) (fun m => P.v (crossIdx l j m))
    (crossCol P.a s t l j) hw hc hwk (fun m hm => P.adj_cross hj hA hB hm)
  exact ⟨C, fun m hm => ⟨_, crossIdx_lt hj hm, hCv m hm⟩⟩

/-- Case A: a new colour on the edge `v₀ v_{l-1}` closes the path into a rainbow `l`-cycle. -/
theorem close (P : RPath G l) (hl : 2 ≤ l) {c : ι} (hc : ∀ m, m + 1 < l → P.a m ≠ c)
    (hadj : (G c).Adj (P.v 0) (P.v (l - 1))) :
    ∃ C : RCyc G l, ∀ m < l, ∃ k < l, C.v m = P.v k := by
  have hw : ∀ i j, i < l → j < l →
      (if i < l then P.v i else P.v 0) = (if j < l then P.v j else P.v 0) → i = j := by
    intro i j hi hj h
    rw [ite_eq_left hi, ite_eq_left hj] at h
    exact P.v_inj i j hi hj h
  have hcol : ∀ i j, i < l → j < l →
      (if i + 1 < l then P.a i else c) = (if j + 1 < l then P.a j else c) → i = j := by
    intro i j hi hj h
    split_ifs at h with h1 h2 h2
    · exact P.a_inj i j h1 h2 h
    · exact absurd h (hc i h1)
    · exact absurd h.symm (hc j h2)
    · omega
  have hwk : (if l < l then P.v l else P.v 0) = (if 0 < l then P.v 0 else P.v 0) := by
    rw [ite_eq_right (Nat.lt_irrefl l), ite_eq_left (by omega)]
  have hadj' : ∀ m < l, (G (if m + 1 < l then P.a m else c)).Adj
      (if m < l then P.v m else P.v 0) (if m + 1 < l then P.v (m + 1) else P.v 0) := by
    intro m hm
    by_cases h : m + 1 < l
    · rw [ite_eq_left h, ite_eq_left hm, ite_eq_left h]
      exact P.adj m h
    · rw [ite_eq_right h, ite_eq_left hm, ite_eq_right h, show m = l - 1 by omega]
      exact hadj.symm
  obtain ⟨C, hCv, -⟩ := RCyc.exists_ofFn (G := G) (by omega)
    (fun m => if m < l then P.v m else P.v 0) (fun m => if m + 1 < l then P.a m else c)
    hw hcol hwk hadj'
  exact ⟨C, fun m hm => ⟨m, hm, by rw [hCv m hm, ite_eq_left hm]⟩⟩

/-- Case B: two new colours `s ≠ t` with `d_s(v₀) + d_t(v_{l-1}) ≥ n - 1`, all of whose
neighbours lie on the path, give crossing edges and hence a rainbow `l`-cycle. -/
theorem cycle_of_sum [Fintype V] [∀ i, DecidableRel (G i).Adj] (P : RPath G l) (hl : 2 ≤ l)
    (hlV : l < Fintype.card V) {s t : ι} (hst : s ≠ t)
    (hs : ∀ m, m + 1 < l → P.a m ≠ s) (ht : ∀ m, m + 1 < l → P.a m ≠ t)
    (hx : ∀ w, (G s).Adj (P.v 0) w → ∃ m < l, P.v m = w)
    (hy : ∀ w, (G t).Adj (P.v (l - 1)) w → ∃ m < l, P.v m = w)
    (hsum : Fintype.card V - 1 ≤ (G s).degree (P.v 0) + (G t).degree (P.v (l - 1))) :
    Nonempty (RCyc G l) := by
  classical
  set A0 := (range (l - 1)).filter fun k => (G s).Adj (P.v 0) (P.v (k + 1))
  set B0 := (range (l - 1)).filter fun k => (G t).Adj (P.v k) (P.v (l - 1))
  have hA : (G s).degree (P.v 0) ≤ A0.card := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card fun w hw => ?_).trans (card_image_le (f := fun k => P.v (k + 1)))
    rw [mem_neighborFinset] at hw
    obtain ⟨m, hm, rfl⟩ := hx w hw
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hw.ne rfl
    rw [mem_image]
    refine ⟨m - 1, ?_, by rw [Nat.sub_add_cancel (by omega)]⟩
    rw [mem_filter, mem_range, Nat.sub_add_cancel (by omega)]
    exact ⟨by omega, hw⟩
  have hB : (G t).degree (P.v (l - 1)) ≤ B0.card := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card fun w hw => ?_).trans (card_image_le (f := P.v))
    rw [mem_neighborFinset] at hw
    obtain ⟨m, hm, rfl⟩ := hy w hw
    have hm1 : m ≠ l - 1 := by
      rintro rfl
      exact hw.ne rfl
    rw [mem_image]
    refine ⟨m, ?_, rfl⟩
    rw [mem_filter, mem_range]
    exact ⟨by omega, hw.symm⟩
  have hU : (A0 ∪ B0).card ≤ l - 1 := by
    calc (A0 ∪ B0).card ≤ (range (l - 1)).card :=
          card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      _ = l - 1 := card_range _
  have hI := card_union_add_card_inter A0 B0
  obtain ⟨j, hj⟩ : (A0 ∩ B0).Nonempty := by
    rw [← card_pos]
    omega
  rw [mem_inter, mem_filter, mem_filter, mem_range] at hj
  obtain ⟨⟨hj1, hjA⟩, -, hjB⟩ := hj
  obtain ⟨C, -⟩ := P.cycle_of_cross (by omega) hst hs ht hjA hjB
  exact ⟨C⟩

/-- A maximal rainbow path of order `2 ≤ l < n` either extends or closes into a rainbow
`l`-cycle. -/
theorem step [Fintype V] [Fintype ι] [∀ i, DecidableRel (G i).Adj]
    (hσ : ∀ i x y, x ≠ y → ¬ (G i).Adj x y →
      Fintype.card V - 1 ≤ (G i).degree x + (G i).degree y)
    (P : RPath G l) (hl : 2 ≤ l) (hlV : l < Fintype.card V) (hlι : l < Fintype.card ι) :
    Nonempty (RPath G (l + 1)) ∨ Nonempty (RCyc G l) := by
  classical
  by_cases hext : Nonempty (RPath G (l + 1))
  · exact Or.inl hext
  right
  set U := univ \ (range (l - 1)).image P.a
  have hUmem : ∀ c ∈ U, ∀ m, m + 1 < l → P.a m ≠ c := by
    intro c hc m hm h
    obtain ⟨-, hc⟩ := mem_sdiff.mp hc
    exact hc (mem_image.mpr ⟨m, mem_range.mpr (by omega), h⟩)
  have hUcard : 1 < U.card := by
    rw [card_univ_sdiff, card_image_of_injOn, card_range]
    · omega
    · intro i hi j hj h
      exact P.a_inj i j (by have := mem_range.mp hi; omega) (by have := mem_range.mp hj; omega) h
  obtain ⟨s, hs, t, ht, hst⟩ := one_lt_card.mp hUcard
  have hx : ∀ c ∈ U, ∀ w, (G c).Adj (P.v 0) w → ∃ m < l, P.v m = w := by
    intro c hc w hw
    by_contra! hw'
    exact hext ⟨P.cons w c hw' (hUmem c hc) hw.symm⟩
  have hy : ∀ c ∈ U, ∀ w, (G c).Adj (P.v (l - 1)) w → ∃ m < l, P.v m = w := by
    intro c hc w hw
    by_contra! hw'
    exact hext ⟨P.reverse.cons w c (fun m _ => hw' _ (by omega))
      (fun m _ => hUmem c hc _ (by omega)) hw.symm⟩
  by_cases hA : ∃ c ∈ U, (G c).Adj (P.v 0) (P.v (l - 1))
  · obtain ⟨c, hc, hadj⟩ := hA
    obtain ⟨C, -⟩ := P.close hl (hUmem c hc) hadj
    exact ⟨C⟩
  push Not at hA
  have hxy : P.v 0 ≠ P.v (l - 1) := fun h => by
    have := P.v_inj _ _ (by omega) (by omega) h
    omega
  have h1 := hσ s _ _ hxy (hA s hs)
  have h2 := hσ t _ _ hxy (hA t ht)
  rcases (by omega : Fintype.card V - 1 ≤ (G s).degree (P.v 0) + (G t).degree (P.v (l - 1)) ∨
      Fintype.card V - 1 ≤ (G t).degree (P.v 0) + (G s).degree (P.v (l - 1))) with h | h
  · exact P.cycle_of_sum hl hlV hst (hUmem s hs) (hUmem t ht) (hx s hs) (hy t ht) h
  · exact P.cycle_of_sum hl hlV hst.symm (hUmem t ht) (hUmem s hs) (hx t ht) (hy s hs) h

end RPath

theorem exists_rpath_two [Fintype V] [Nonempty ι] [∀ i, DecidableRel (G i).Adj]
    (hσ : ∀ i x y, x ≠ y → ¬ (G i).Adj x y →
      Fintype.card V - 1 ≤ (G i).degree x + (G i).degree y)
    (hV : 2 ≤ Fintype.card V) : Nonempty (RPath G 2) := by
  obtain ⟨c⟩ : Nonempty ι := inferInstance
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
  by_cases h : (G c).Adj x u
  · exact ⟨RPath.two h⟩
  have := hσ c x u hu.symm h
  rcases (by omega : 0 < (G c).degree x ∨ 0 < (G c).degree u) with h' | h'
  · obtain ⟨w, hw⟩ := ((G c).degree_pos_iff_exists_adj x).mp h'
    exact ⟨RPath.two hw⟩
  · obtain ⟨w, hw⟩ := ((G c).degree_pos_iff_exists_adj u).mp h'
    exact ⟨RPath.two hw⟩

/-- Under `σ₂ ≥ n - 1` in every one of the `n` colours there is a rainbow path of order `n`. -/
theorem exists_rpath_card [Fintype V] [Fintype ι] [∀ i, DecidableRel (G i).Adj]
    (hι : Fintype.card ι = Fintype.card V) (hV : 0 < Fintype.card V)
    (hσ : ∀ i x y, x ≠ y → ¬ (G i).Adj x y →
      Fintype.card V - 1 ≤ (G i).degree x + (G i).degree y) :
    Nonempty (RPath G (Fintype.card V)) := by
  classical
  have hι' : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.mp hV
  obtain ⟨c⟩ := id hι'
  have h1 : Nonempty (RPath G 1) :=
    ⟨{ v := fun _ => x, a := fun _ => c, v_inj := fun _ _ _ _ _ => by omega,
       a_inj := fun _ _ _ _ _ => by omega, adj := fun _ _ => by omega }⟩
  obtain ⟨l, ⟨P⟩, hmax⟩ := exists_max_nat (p := fun l => Nonempty (RPath G l))
    (Fintype.card V) h1 fun k ⟨Q⟩ => Q.card_le
  have hl1 : 1 ≤ l := hmax 1 h1
  rcases P.card_le.lt_or_eq with hlt | heq
  · exfalso
    have hnext : Nonempty (RPath G (l + 1)) := by
      rcases (by omega : l = 1 ∨ 2 ≤ l) with rfl | hl2
      · exact exists_rpath_two hσ (by omega)
      · rcases P.step hσ hl2 hlt (by omega) with h | hC
        · exact h
        · obtain ⟨C⟩ := hC
          obtain ⟨c', hc'⟩ : ∃ c', c' ∉ C.aset := by
            by_contra! hall
            have h := C.card_aset
            rw [eq_univ_of_forall hall, card_univ] at h
            omega
          exact C.extend (c := c') (by omega) hlt (fun m h => hc' (h ▸ C.a_mem_aset (by omega) m))
            (hσ c')
    have := hmax _ hnext
    omega
  · rw [← heq]
    exact ⟨P⟩

/-- **Corollary 2.1** (Li, Li and Li, Corollary 2.2). Let `G₁, …, Gₙ` be (not necessarily
distinct) graphs on a common vertex set `V` with `|V| = n ≥ 1` and `σ₂(Gᵢ) ≥ n - 1` for each
`i ∈ [n]`. Then the collection `{G₁, …, Gₙ}` contains a rainbow Hamiltonian path. -/
theorem corollary_2_1 [Fintype V] [DecidableEq V] {n : ℕ} (hn : 0 < n)
    (hV : Fintype.card V = n) (G : Fin n → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hσ : ∀ i, ((n - 1 : ℕ) : ℕ∞) ≤ sigma2 (G i)) :
    ∃ (u v : V) (P : (⊤ : SimpleGraph V).Walk u v),
      P.IsHamiltonian ∧ IsRainbow G P.edges.toFinset := by
  subst hV
  obtain ⟨P⟩ := exists_rpath_card (G := G) (by rw [Fintype.card_fin]) hn
    fun i => (le_sigma2_iff (G i) _).mp (hσ i)
  exact P.exists_hamiltonian hn

end Degree

end Papers.arxiv_2612_38343

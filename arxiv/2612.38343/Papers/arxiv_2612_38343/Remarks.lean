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

public import Papers.arxiv_2612_38343.Main
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Section 5: concluding remarks

* Remark 5.1: the bound `σ₂(Gᵢ) ≥ n` in Theorem 1.2 is sharp. The graph `pendantGraph m` on
  `Option (Fin (m + 1))` (order `n = m + 2`) is `K_{n-1}` on the vertices `some i` plus a
  pendant vertex `none` joined only to `some 0`; with `G₁ = ⋯ = Gₙ` equal to it,
  `σ₂ = n - 1` and there is no rainbow Hamiltonian cycle (`remark_5_1`), so neither
  alternative of Theorem 1.2 holds (`remark_5_1_sharp`). Conversely, `σ₂(Gᵢ) ≥ n + 1` forces
  rainbow pancyclicity (`remark_5_1_pancyclic`).
* Remark 5.2: the bound `|V(C') \ V(C)| ≤ 2` in Lemma 4.1 is sharp. For even `r = 2t ≥ 4` and
  `n = r + 4`, the graph `kPlusEdge t` on `Fin 2 × Fin (t + 2)` is `K_{n/2,n/2}` with parts
  `{0} × Fin (t + 2)` and `{1} × Fin (t + 2)` plus the edge `zz'`, `z = (0, 0)`, `z' = (0, 1)`
  (`remark_5_2`, `kPlusEdge_ne`).
-/

public section

namespace Papers.arxiv_2612_38343

open SimpleGraph Finset

/-! ### Remark 5.1 -/

/-- The graph of Remark 5.1 on `Option (Fin (m + 1))`, of order `n = m + 2`: the complete graph
`K_{n-1}` on the vertices `some i`, plus the vertex `v = none` joined only to `some 0`. -/
@[expose] def pendantGraph (m : ℕ) : SimpleGraph (Option (Fin (m + 1))) where
  Adj x y := x ≠ y ∧ (x = none → y = some 0) ∧ (y = none → x = some 0)
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (m : ℕ) : DecidableRel (pendantGraph m).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (x = none → y = some 0) ∧ (y = none → x = some 0)))

section Pendant

variable {m : ℕ}

theorem pendant_adj_some {i j : Fin (m + 1)} (h : i ≠ j) :
    (pendantGraph m).Adj (some i) (some j) :=
  ⟨fun h' => h (Option.some_inj.mp h'), fun h' => absurd h' (Option.some_ne_none i),
    fun h' => absurd h' (Option.some_ne_none j)⟩

theorem pendant_adj_none {i : Fin (m + 1)} : (pendantGraph m).Adj none (some i) ↔ i = 0 := by
  simp [pendantGraph]

theorem pendant_nbr_none : (pendantGraph m).neighborFinset none = {some 0} := by
  ext w
  rw [mem_neighborFinset]
  cases w <;> simp [pendantGraph]

theorem pendant_degree_none : (pendantGraph m).degree none = 1 := by
  rw [← card_neighborFinset_eq_degree, pendant_nbr_none, card_singleton]

theorem pendant_nbr_some {i : Fin (m + 1)} (hi : i ≠ 0) :
    (pendantGraph m).neighborFinset (some i) = (univ.erase i).map Function.Embedding.some := by
  ext w
  rw [mem_neighborFinset]
  cases w with
  | none => simp [pendantGraph, hi]
  | some j => simp [pendantGraph, eq_comm]

theorem pendant_degree_some {i : Fin (m + 1)} (hi : i ≠ 0) :
    (pendantGraph m).degree (some i) = m := by
  rw [← card_neighborFinset_eq_degree, pendant_nbr_some hi, card_map,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.add_sub_cancel]

theorem pendant_sigma2_ge : ((m + 1 : ℕ) : ℕ∞) ≤ sigma2 (pendantGraph m) := by
  rw [le_sigma2_iff]
  rintro (_ | i) (_ | j) hxy hna
  · exact absurd rfl hxy
  · have hj : j ≠ 0 := fun h => hna (pendant_adj_none.mpr h)
    have h1 := pendant_degree_none (m := m)
    have h2 := pendant_degree_some hj
    omega
  · have hi : i ≠ 0 := fun h => hna (pendant_adj_none.mpr h).symm
    have h1 := pendant_degree_none (m := m)
    have h2 := pendant_degree_some hi
    omega
  · exact absurd (pendant_adj_some fun h => hxy (congrArg some h)) hna

theorem pendant_sigma2_le (hm : 1 ≤ m) : sigma2 (pendantGraph m) ≤ ((m + 1 : ℕ) : ℕ∞) := by
  have h1 : (1 : Fin (m + 1)) ≠ 0 := by
    rw [Ne, Fin.one_eq_zero_iff]
    omega
  have hna : ¬ (pendantGraph m).Adj none (some 1) := fun h => h1 (pendant_adj_none.mp h)
  refine iInf_le_of_le none (iInf_le_of_le (some 1) (iInf_le_of_le (Option.some_ne_none 1).symm
    (iInf_le_of_le hna (le_of_eq ?_))))
  rw [pendant_degree_none, pendant_degree_some h1, Nat.add_comm]

/-- In a rainbow Hamiltonian cycle of `G₁ = ⋯ = Gₙ = pendantGraph m`, the vertex `none` would
need two distinct cycle neighbours, but its only neighbour is `some 0`. -/
theorem pendant_no_ham :
    ¬ ∃ (u : Option (Fin (m + 1))) (C : (⊤ : SimpleGraph (Option (Fin (m + 1)))).Walk u u),
      C.IsHamiltonianCycle ∧
        IsRainbow (fun _ : Fin (m + 2) => pendantGraph m) C.edges.toFinset := by
  rintro ⟨u, C, hC, φ, -, hφ⟩
  have hsub : C.toSubgraph.neighborSet none ⊆ {some 0} := fun w hw => by
    have h := hφ _ (List.mem_toFinset.mpr (Walk.adj_toSubgraph_iff_mem_edges.mp hw))
    obtain ⟨-, h2, -⟩ := (mem_edgeSet _).mp h
    exact Set.mem_singleton_iff.mpr (h2 rfl)
  have h2 := hC.isCycle.ncard_neighborSet_toSubgraph_eq_two (hC.mem_support none)
  have h1 := Set.ncard_le_ncard hsub
  rw [Set.ncard_singleton] at h1
  omega

theorem pendant_ne (hm : 2 ≤ m) (A : Finset (Option (Fin (m + 1)))) :
    pendantGraph m ≠ completeBipartiteOn A := by
  intro h
  have h01 := pendant_adj_some (m := m) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (Fin.ne_of_val_ne (by simp))
  have h02 := pendant_adj_some (m := m) (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩)
    (Fin.ne_of_val_ne (by simp))
  have h12 := pendant_adj_some (m := m) (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩)
    (Fin.ne_of_val_ne (by simp))
  rw [h, completeBipartiteOn_adj] at h01 h02 h12
  tauto

end Pendant

/-- **Remark 5.1** (first part). Let `n = m + 2 ≥ 3` and let `G` be `K_{n-1}` plus a vertex
`v` joined to exactly one vertex of `K_{n-1}`; let `G₁ = ⋯ = Gₙ = G`. Then
`σ₂(Gᵢ) = 1 + (n - 2) = n - 1` for each `i`, and `G` contains no rainbow Hamiltonian
cycle. -/
theorem remark_5_1 {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (Option (Fin (m + 1))) = m + 2 ∧
    sigma2 (pendantGraph m) = ((m + 2 - 1 : ℕ) : ℕ∞) ∧
    ¬ ∃ (u : Option (Fin (m + 1))) (C : (⊤ : SimpleGraph (Option (Fin (m + 1)))).Walk u u),
      C.IsHamiltonianCycle ∧ IsRainbow (fun _ : Fin (m + 2) => pendantGraph m) C.edges.toFinset :=
  ⟨by rw [Fintype.card_option, Fintype.card_fin],
    le_antisymm (pendant_sigma2_le hm) pendant_sigma2_ge, pendant_no_ham⟩

/-- Remark 5.1 shows that the bound in Theorem 1.2 is best possible: for the collection above,
with `σ₂(Gᵢ) = n - 1`, neither conclusion of Theorem 1.2 holds. -/
theorem remark_5_1_sharp {m : ℕ} (hm : 1 ≤ m) :
    ¬ (IsRainbowPancyclic (fun _ : Fin (m + 2) => pendantGraph m) ∨
      (Even (m + 2) ∧ ∃ A : Finset (Option (Fin (m + 1))), A.card = (m + 2) / 2 ∧
        Aᶜ.card = (m + 2) / 2 ∧
        ∀ i, (fun _ : Fin (m + 2) => pendantGraph m) i = completeBipartiteOn A)) := by
  have hc : Fintype.card (Option (Fin (m + 1))) = m + 2 := by
    rw [Fintype.card_option, Fintype.card_fin]
  rintro (h | ⟨he, A, -, -, hA⟩)
  · obtain ⟨u, C, hC, hl, hR⟩ := h (m + 2) (by omega) hc.ge
    exact pendant_no_ham ⟨u, C, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨hC, by rw [hl, hc]⟩, hR⟩
  · have hm2 : 2 ≤ m := by
      obtain ⟨k, hk⟩ := he
      omega
    exact pendant_ne hm2 A (hA 0)

/-- **Remark 5.1** (second part). If `σ₂(Gᵢ) ≥ n + 1` for each `i ∈ [n]`, then `G` is rainbow
pancyclic, since `σ₂(K_{n/2,n/2}) = n` for even `n ≥ 4`. -/
theorem remark_5_1_pancyclic {V : Type*} [DecidableEq V] [Fintype V] {n : ℕ} (hn : 3 ≤ n)
    (hV : Fintype.card V = n) (G : Fin n → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hσ : ∀ i, ((n + 1 : ℕ) : ℕ∞) ≤ sigma2 (G i)) : IsRainbowPancyclic G := by
  have hσ' : ∀ i, (n : ℕ∞) ≤ sigma2 (G i) := fun i =>
    le_trans (by exact_mod_cast Nat.le_succ n) (hσ i)
  rcases theorem_1_2 hn hV G hσ' with h | ⟨⟨k, hk⟩, A, hA, hB, hG⟩
  · exact h
  · exfalso
    let c0 : Fin n := ⟨0, by omega⟩
    have hdeg : ∀ z ∈ A, (G c0).degree z = n / 2 := fun z hz => by
      have hN : (G c0).neighborFinset z = Aᶜ := by
        ext w
        rw [mem_neighborFinset, hG c0, completeBipartiteOn_adj, mem_compl]
        exact ⟨fun h => h.mp hz, fun h => ⟨fun _ => h, fun _ => hz⟩⟩
      rw [← card_neighborFinset_eq_degree, hN, hB]
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < A.card by omega)
    have hna : ¬ (G c0).Adj x y := by
      rw [hG c0, completeBipartiteOn_adj]
      tauto
    have h := (le_sigma2_iff (G c0) (n + 1)).mp (hσ c0) x y hxy hna
    rw [hdeg x hx, hdeg y hy] at h
    omega

/-! ### Remark 5.2 -/

/-- The vertex `z = (0, 0)` of Remark 5.2. -/
@[expose] def kz (t : ℕ) : Fin 2 × Fin (t + 2) := (0, 0)

/-- The vertex `z' = (0, 1)` of Remark 5.2. -/
@[expose] def kz' (t : ℕ) : Fin 2 × Fin (t + 2) := (0, 1)

theorem kz_ne_kz' (t : ℕ) : kz t ≠ kz' t := by
  simp [kz, kz', Prod.ext_iff]

theorem not_diag_kz (t : ℕ) (x : Fin 2 × Fin (t + 2)) : s(x, x) ≠ s(kz t, kz' t) := fun h =>
  kz_ne_kz' t (Sym2.mk_isDiag_iff.mp (h ▸ Sym2.mk_isDiag_iff.mpr rfl))

/-- The graph `G` of Remark 5.2 on `Fin 2 × Fin (t + 2)` (order `n = 2t + 4`): the complete
bipartite graph `K_{n/2,n/2}` with parts `A = {0} × Fin (t + 2)` and `B = {1} × Fin (t + 2)`,
plus the edge `zz'` with `z = (0, 0)`, `z' = (0, 1) ∈ A`. -/
@[expose] def kPlusEdge (t : ℕ) : SimpleGraph (Fin 2 × Fin (t + 2)) where
  Adj x y := x.1 ≠ y.1 ∨ s(x, y) = s(kz t, kz' t)
  symm := ⟨fun _ _ h => h.imp Ne.symm fun h' => Sym2.eq_swap.trans h'⟩
  loopless := ⟨fun x h => h.elim (fun h' => h' rfl) (not_diag_kz t x)⟩

instance (t : ℕ) : DecidableRel (kPlusEdge t).Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 ≠ y.1 ∨ s(x, y) = s(kz t, kz' t)))

section KPlusEdge

variable {t : ℕ}

theorem kPlusEdge_adj {x y : Fin 2 × Fin (t + 2)} :
    (kPlusEdge t).Adj x y ↔ x.1 ≠ y.1 ∨ s(x, y) = s(kz t, kz' t) := Iff.rfl

theorem fin2_ne_add_one : ∀ b : Fin 2, b ≠ b + 1 := by decide

theorem kPlusEdge_degree (x : Fin 2 × Fin (t + 2)) : t + 2 ≤ (kPlusEdge t).degree x := by
  rw [← card_neighborFinset_eq_degree]
  have h := card_le_card_of_injOn (s := univ) (t := (kPlusEdge t).neighborFinset x)
    (fun j : Fin (t + 2) => (x.1 + 1, j))
    (fun j _ => mem_coe.mpr ((mem_neighborFinset _ _ _).mpr (Or.inl (fin2_ne_add_one x.1))))
    (fun _ _ _ _ h => congrArg Prod.snd h)
  rwa [card_univ, Fintype.card_fin] at h

theorem kPlusEdge_sigma2 : ((2 * t + 4 : ℕ) : ℕ∞) ≤ sigma2 (kPlusEdge t) := by
  rw [le_sigma2_iff]
  intro x y _ _
  have hx := kPlusEdge_degree (t := t) x
  have hy := kPlusEdge_degree (t := t) y
  omega

/-- A walk in `G` avoiding the edge `zz'` alternates between the parts `A` and `B`. -/
theorem kPlusEdge_parity {u w : Fin 2 × Fin (t + 2)} (W : (⊤ : SimpleGraph _).Walk u w)
    (hW : ∀ e ∈ W.edges, e ∈ (kPlusEdge t).edgeSet) (hz : s(kz t, kz' t) ∉ W.edges) :
    (W.length % 2 = 0 ↔ u.1 = w.1) := by
  induction W with
  | nil => simp
  | @cons a b c _ p ih =>
    rw [Walk.edges_cons] at hW hz
    have hab := (mem_edgeSet _).mp (hW _ List.mem_cons_self)
    have hih := ih (fun e he => hW e (List.mem_cons_of_mem _ he))
      (fun h => hz (List.mem_cons_of_mem _ h))
    rcases kPlusEdge_adj.mp hab with h1 | h1
    · rw [Walk.length_cons]
      rw [Fin.ext_iff] at hih ⊢
      rw [Ne, Fin.ext_iff] at h1
      have := a.1.isLt
      have := b.1.isLt
      have := c.1.isLt
      omega
    · exact absurd (h1 ▸ List.mem_cons_self) hz

/-- Every odd cycle of `G` contains the edge `zz'`. -/
theorem kPlusEdge_odd {u : Fin 2 × Fin (t + 2)} (C : (⊤ : SimpleGraph _).Walk u u)
    (hW : ∀ e ∈ C.edges, e ∈ (kPlusEdge t).edgeSet) (hodd : C.length % 2 = 1) :
    s(kz t, kz' t) ∈ C.edges := by
  by_contra hz
  have := (kPlusEdge_parity C hW hz).mpr rfl
  omega

/-- The vertex sequence of the rainbow `2t`-cycle of Remark 5.2: it alternates between
`A \ {z, z'} = {0} × [2, t + 1]` and `{1} × [0, t - 1] ⊆ B`. -/
@[expose] def kSeq (t : ℕ) (ht : 0 < t) (j : ℕ) : Fin 2 × Fin (t + 2) :=
  if j % 2 = 0 then (0, ⟨j / 2 % t + 2, by have := Nat.mod_lt (j / 2) ht; omega⟩)
  else (1, ⟨j / 2 % t, by have := Nat.mod_lt (j / 2) ht; omega⟩)

theorem kSeq_inj (ht : 0 < t) {i j : ℕ} (hi : i < 2 * t) (hj : j < 2 * t)
    (h : kSeq t ht i = kSeq t ht j) : i = j := by
  unfold kSeq at h
  have hi' := Nat.mod_eq_of_lt (show i / 2 < t by omega)
  have hj' := Nat.mod_eq_of_lt (show j / 2 < t by omega)
  split_ifs at h with h1 h2 h2
  · have := Fin.mk.inj_iff.mp (Prod.mk.inj h).2
    omega
  · exact absurd (Prod.mk.inj h).1 (by decide)
  · exact absurd (Prod.mk.inj h).1 (by decide)
  · have := Fin.mk.inj_iff.mp (Prod.mk.inj h).2
    omega

theorem kSeq_fst_ne (ht : 0 < t) (j : ℕ) : (kSeq t ht j).1 ≠ (kSeq t ht (j + 1)).1 := by
  unfold kSeq
  split_ifs <;> first | omega | simp

theorem kSeq_period (ht : 0 < t) : kSeq t ht (2 * t) = kSeq t ht 0 := by
  simp [kSeq]

theorem kSeq_ne (ht : 0 < t) (j : ℕ) : kSeq t ht j ≠ kz t ∧ kSeq t ht j ≠ kz' t := by
  unfold kSeq kz kz'
  split_ifs <;> simp [Prod.ext_iff, Fin.ext_iff]

/-- The rainbow `2t`-cycle of Remark 5.2 avoiding `z` and `z'`. -/
theorem kPlusEdge_cycle (ht : 2 ≤ t) :
    ∃ (u : Fin 2 × Fin (t + 2)) (C : (⊤ : SimpleGraph _).Walk u u), C.IsCycle ∧
      C.length = 2 * t ∧ IsRainbow (fun _ : Fin (2 * t + 4) => kPlusEdge t) C.edges.toFinset ∧
      kz t ∉ C.support ∧ kz' t ∉ C.support := by
  have ht0 : 0 < t := by omega
  obtain ⟨C0, hv, -⟩ := RCyc.exists_ofFn (G := fun _ : Fin (2 * t + 4) => kPlusEdge t)
    (by omega : 0 < 2 * t) (kSeq t ht0)
    (fun j => (⟨j % (2 * t + 4), Nat.mod_lt _ (by omega)⟩ : Fin (2 * t + 4)))
    (fun i j hi hj h => kSeq_inj ht0 hi hj h)
    (fun i j hi hj h => by
      have := Fin.mk.inj_iff.mp h
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this)
    (kSeq_period ht0) (fun m _ => kPlusEdge_adj.mpr (Or.inl (kSeq_fst_ne ht0 m)))
  obtain ⟨W, hW, hl, hR, hs⟩ := C0.exists_walk (by omega)
  have hnot : ∀ x, (x = kz t ∨ x = kz' t) → x ∉ W.support := fun x hx hxW => by
    have h := List.mem_toFinset.mpr hxW
    rw [hs, C0.vset_eq_of hv, mem_image] at h
    obtain ⟨j, -, hj⟩ := h
    obtain ⟨h1, h2⟩ := kSeq_ne ht0 j
    rcases hx with rfl | rfl
    · exact h1 hj
    · exact h2 hj
  exact ⟨_, W, hW, hl, hR, hnot _ (Or.inl rfl), hnot _ (Or.inr rfl)⟩

/-- Every rainbow `(2t - 1)`-cycle of the collection contains `z` and `z'`. -/
theorem kPlusEdge_odd_cycle (ht : 2 ≤ t) {u : Fin 2 × Fin (t + 2)}
    (C : (⊤ : SimpleGraph _).Walk u u) (hl : C.length = 2 * t - 1)
    (hR : IsRainbow (fun _ : Fin (2 * t + 4) => kPlusEdge t) C.edges.toFinset) :
    kz t ∈ C.support ∧ kz' t ∈ C.support := by
  obtain ⟨φ, -, hφ⟩ := hR
  have he := kPlusEdge_odd C (fun e he => hφ e (List.mem_toFinset.mpr he)) (by omega)
  exact ⟨C.fst_mem_support_of_mem_edges he, C.snd_mem_support_of_mem_edges he⟩

/-- The graph `G` of Remark 5.2 is not a complete bipartite graph `K_{A,B}`: it has the
triangle `z z' (1, 0)`. -/
theorem kPlusEdge_ne (A : Finset (Fin 2 × Fin (t + 2))) : kPlusEdge t ≠ completeBipartiteOn A := by
  intro h
  have h1 : (kPlusEdge t).Adj (kz t) (kz' t) := kPlusEdge_adj.mpr (Or.inr rfl)
  have h2 : (kPlusEdge t).Adj (kz t) (1, 0) := kPlusEdge_adj.mpr (Or.inl (by simp [kz]))
  have h3 : (kPlusEdge t).Adj (kz' t) (1, 0) := kPlusEdge_adj.mpr (Or.inl (by simp [kz']))
  rw [h, completeBipartiteOn_adj] at h1 h2 h3
  tauto

end KPlusEdge

/-- **Remark 5.2.** Let `r = 2t ≥ 4` be even and `n = r + 4`. Let `G` be obtained from
`K_{n/2,n/2}` with bipartition `(A, B)` by adding an edge `zz'` with `z, z' ∈ A`, and let
`G₁ = ⋯ = Gₙ = G`. Then `σ₂(Gᵢ) ≥ n` for each `i`, there is a rainbow `r`-cycle `C` with
`z, z' ∉ V(C)`, and every rainbow `(r-1)`-cycle `C'` satisfies
`{z, z'} ⊆ V(C') \ V(C)`, hence `|V(C') \ V(C)| ≥ 2`. Since `G` is not of the form
`K_{n/2,n/2}` (`kPlusEdge_ne`), the bound `|V(C') \ V(C)| ≤ 2` in Lemma 4.1 cannot be
replaced by `|V(C') \ V(C)| ≤ 1`. -/
theorem remark_5_2 {t : ℕ} (ht : 2 ≤ t) :
    Fintype.card (Fin 2 × Fin (t + 2)) = 2 * t + 4 ∧
    ((2 * t + 4 : ℕ) : ℕ∞) ≤ sigma2 (kPlusEdge t) ∧
    ∃ (u : Fin 2 × Fin (t + 2)) (C : (⊤ : SimpleGraph _).Walk u u), C.IsCycle ∧
      C.length = 2 * t ∧ IsRainbow (fun _ : Fin (2 * t + 4) => kPlusEdge t) C.edges.toFinset ∧
      kz t ∉ C.support ∧ kz' t ∉ C.support ∧
      ∀ (u' : Fin 2 × Fin (t + 2)) (C' : (⊤ : SimpleGraph _).Walk u' u'), C'.IsCycle →
        C'.length = 2 * t - 1 →
        IsRainbow (fun _ : Fin (2 * t + 4) => kPlusEdge t) C'.edges.toFinset →
        {kz t, kz' t} ⊆ C'.support.toFinset \ C.support.toFinset ∧
        2 ≤ (C'.support.toFinset \ C.support.toFinset).card := by
  refine ⟨by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega,
    kPlusEdge_sigma2, ?_⟩
  obtain ⟨u, C, hC, hl, hR, hz, hz'⟩ := kPlusEdge_cycle ht
  refine ⟨u, C, hC, hl, hR, hz, hz', fun u' C' _ hl' hR' => ?_⟩
  obtain ⟨h1, h2⟩ := kPlusEdge_odd_cycle ht C' hl' hR'
  have hsub : {kz t, kz' t} ⊆ C'.support.toFinset \ C.support.toFinset := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rw [mem_sdiff, List.mem_toFinset, List.mem_toFinset]
    rcases hx with rfl | rfl
    · exact ⟨h1, hz⟩
    · exact ⟨h2, hz'⟩
  refine ⟨hsub, ?_⟩
  have h := card_le_card hsub
  rwa [card_pair (kz_ne_kz' t)] at h

end Papers.arxiv_2612_38343

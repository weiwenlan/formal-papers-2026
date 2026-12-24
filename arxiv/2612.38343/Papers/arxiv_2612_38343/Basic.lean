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

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.ENat.Lattice

/-!
# Rainbow cycles in graph collections: basic definitions

Section 1 and the preliminaries of Section 2 of the paper.

A *graph collection* is a family `G : ι → SimpleGraph V` of graphs on a common vertex set `V`;
the colours are the indices `i : ι` (in the paper `ι = [n]`). Cycles and paths "with
`V(C) ⊆ V`" are walks in the complete graph `⊤` on `V`.

* `IsRainbow G s`: the edge set `s` admits an injection `φ` into the colours with
  `e ∈ E(G (φ e))` for each `e ∈ s`.
* `HasRainbowCycle G k`: there is a rainbow `k`-cycle in `G`.
* `IsRainbowPancyclic G`: there is a rainbow `k`-cycle for every `k ∈ [3, n]`.
* `IsPancyclic G`: a single graph has a `k`-cycle for every `k ∈ [3, n]`.
* `sigma2 G`: the minimum degree sum `σ₂(G)` of two distinct nonadjacent vertices
  (`⊤ = +∞` when `G` is complete).
* `completeBipartiteOn A`: the complete bipartite graph `K_{A,B}` with bipartition
  `(A, Aᶜ)`.
-/

public section

namespace Papers.arxiv_2612_38343

open SimpleGraph

variable {V ι : Type*}

/-- A finite set of edges `s` (in the complete graph on `V`) is *rainbow* in the collection
`G` if there is an injection `φ` from `s` to the colours such that `e ∈ E(G (φ e))` for each
`e ∈ s`. -/
@[expose] def IsRainbow (G : ι → SimpleGraph V) (s : Finset (Sym2 V)) : Prop :=
  ∃ φ : Sym2 V → ι, Set.InjOn φ s ∧ ∀ e ∈ s, e ∈ (G (φ e)).edgeSet

/-- There is a *rainbow `k`-cycle* in `G`: a cycle of length (equivalently, order) `k` in the
complete graph on `V` whose edge set is rainbow in `G`. -/
@[expose] def HasRainbowCycle [DecidableEq V] (G : ι → SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (u : V) (C : (⊤ : SimpleGraph V).Walk u u),
    C.IsCycle ∧ C.length = k ∧ IsRainbow G C.edges.toFinset

/-- The collection `G` on an `n`-vertex set is *rainbow pancyclic* if it contains a rainbow
`k`-cycle for every integer `k ∈ [3, n]`. -/
@[expose] def IsRainbowPancyclic [Fintype V] [DecidableEq V] (G : ι → SimpleGraph V) : Prop :=
  ∀ k, 3 ≤ k → k ≤ Fintype.card V → HasRainbowCycle G k

/-- A graph `G` of order `n` is *pancyclic* if it has a `k`-cycle for every `k ∈ [3, n]`. -/
@[expose] def IsPancyclic [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ k, 3 ≤ k → k ≤ Fintype.card V → ∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ C.length = k

/-- `σ₂(G)`: the minimum of `d(x) + d(y)` over distinct nonadjacent vertices `x, y`; it is
`⊤` (that is, `+∞`) when `G` is complete. -/
@[expose] noncomputable def sigma2 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ∞ :=
  ⨅ (x : V) (y : V) (_ : x ≠ y) (_ : ¬ G.Adj x y), ((G.degree x + G.degree y : ℕ) : ℕ∞)

/-- The complete bipartite graph `K_{A,B}` on `V` with vertex bipartition `(A, B)`,
`B = V \ A`. -/
@[expose] def completeBipartiteOn (A : Finset V) : SimpleGraph V where
  Adj x y := (x ∈ A ↔ y ∉ A)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun _ h => by tauto⟩

theorem completeBipartiteOn_adj (A : Finset V) (x y : V) :
    (completeBipartiteOn A).Adj x y ↔ (x ∈ A ↔ y ∉ A) := Iff.rfl

theorem le_sigma2_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (m : ℕ∞) ≤ sigma2 G ↔ ∀ x y, x ≠ y → ¬ G.Adj x y → m ≤ G.degree x + G.degree y := by
  simp only [sigma2, le_iInf_iff, Nat.cast_le]

end Papers.arxiv_2612_38343

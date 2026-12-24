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
public import Papers.arxiv_2612_38343.Seq

/-!
# Bridge between Mathlib walks and rainbow cyclic sequences

Proof infrastructure (no statement of the paper is proved here): a rainbow `k`-cycle in the
sense of `HasRainbowCycle` (a cycle walk in the complete graph whose edge set is rainbow) is
the same thing as a rainbow cyclic sequence `RCyc G k`, with the same vertex set; a rainbow
path of order `card V` (`RPath`) gives a rainbow Hamiltonian path walk.
-/

public section

namespace Papers.arxiv_2612_38343

open SimpleGraph Finset

variable {V ι α : Type*}

/-- The walk `w 0, w 1, …, w k` in the complete graph. -/
def seqWalk (w : ℕ → V) : (k : ℕ) → (∀ m < k, w m ≠ w (m + 1)) →
    (⊤ : SimpleGraph V).Walk (w 0) (w k)
  | 0, _ => Walk.nil
  | k + 1, h =>
    (seqWalk w k fun m hm => h m (by omega)).concat ((top_adj _ _).mpr (h k (by omega)))

theorem seqWalk_length (w : ℕ → V) (k : ℕ) (h : ∀ m < k, w m ≠ w (m + 1)) :
    (seqWalk w k h).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [seqWalk, Walk.length_concat, ih]

theorem seqWalk_support (w : ℕ → V) (k : ℕ) (h : ∀ m < k, w m ≠ w (m + 1)) :
    (seqWalk w k h).support = (List.range (k + 1)).map w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [seqWalk, Walk.support_concat, ih, List.range_succ (n := k + 1), List.map_append,
      List.map_cons, List.map_nil]

theorem seqWalk_edges (w : ℕ → V) (k : ℕ) (h : ∀ m < k, w m ≠ w (m + 1)) :
    (seqWalk w k h).edges = (List.range k).map fun m => s(w m, w (m + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [seqWalk, Walk.edges_concat, ih, List.concat_eq_append, List.range_succ,
      List.map_append, List.map_cons, List.map_nil]

/-- An injective-on-positions edge sequence admits a colouring agreeing with `a`. -/
theorem exists_colouring {p : ℕ → α} (a : ℕ → ι) {k : ℕ}
    (hp : ∀ i j, i < k → j < k → p i = p j → i = j) :
    ∃ φ : α → ι, ∀ m < k, φ (p m) = a m := by
  refine ⟨fun e => a (Function.invFunOn p (Set.Iio k) e), fun m hm => ?_⟩
  have h : ∃ x ∈ Set.Iio k, p x = p m := ⟨m, hm, rfl⟩
  exact congrArg a (hp _ _ (Function.invFunOn_mem h) hm (Function.invFunOn_eq h))

/-- A rainbow colouring of a list of position edges. -/
theorem isRainbow_of_seq {G : ι → SimpleGraph V} [DecidableEq V] {k : ℕ} (w : ℕ → V)
    (c : ℕ → ι) (hpe : ∀ i j, i < k → j < k → s(w i, w (i + 1)) = s(w j, w (j + 1)) → i = j)
    (hc : ∀ i j, i < k → j < k → c i = c j → i = j)
    (hadj : ∀ m < k, (G (c m)).Adj (w m) (w (m + 1))) :
    IsRainbow G ((List.range k).map fun m => s(w m, w (m + 1))).toFinset := by
  obtain ⟨φ, hφ⟩ := exists_colouring c hpe
  refine ⟨φ, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    rw [List.mem_range] at hi hj
    rw [hφ i hi, hφ j hj] at hxy
    rw [hc i j hi hj hxy]
  · intro e he
    simp only [List.mem_toFinset, List.mem_map, List.mem_range] at he
    obtain ⟨m, hm, rfl⟩ := he
    rw [hφ m hm]
    exact hadj m hm

namespace RCyc

variable {G : ι → SimpleGraph V} {r : ℕ}

theorem v_r (C : RCyc G r) : C.v r = C.v 0 := by
  have := C.v_per 0
  rwa [Nat.zero_add] at this

theorem tail_nodup (C : RCyc G r) :
    ((List.range (r + 1)).map C.v).tail.Nodup := by
  rw [List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj h
  rw [List.mem_range] at hi hj
  have := (C.v_eq_iff_lt (x := i + 1) (y := j + 1) (by omega) (by omega)).mp h
  omega

/-- A rainbow cyclic sequence of length `r ≥ 3` is a rainbow `r`-cycle walk with the same
vertex set. -/
theorem exists_walk [DecidableEq V] (C : RCyc G r) (hr : 3 ≤ r) :
    ∃ W : (⊤ : SimpleGraph V).Walk (C.v 0) (C.v 0), W.IsCycle ∧ W.length = r ∧
      IsRainbow G W.edges.toFinset ∧ W.support.toFinset = C.vset := by
  let W := (seqWalk C.v r fun m _ => C.ne_succ m).copy rfl C.v_r
  have hl : W.length = r := by rw [Walk.length_copy, seqWalk_length]
  have hs : W.support = (List.range (r + 1)).map C.v := by
    rw [Walk.support_copy, seqWalk_support]
  have he : W.edges = (List.range r).map fun m => s(C.v m, C.v (m + 1)) := by
    rw [Walk.edges_copy, seqWalk_edges]
  refine ⟨W, ?_, hl, ?_, ?_⟩
  · rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, fun h => ?_, ?_⟩
    · rw [he]
      exact List.Nodup.map_on (fun i hi j hj h => C.pe_inj hr (List.mem_range.mp hi)
        (List.mem_range.mp hj) h) List.nodup_range
    · rw [h, Walk.length_nil] at hl
      omega
    · rw [hs]
      exact C.tail_nodup
  · rw [he]
    exact isRainbow_of_seq C.v C.a (fun i j hi hj h => C.pe_inj hr hi hj h)
      (fun i j hi hj h => C.a_inj i j hi hj h) fun m _ => C.adj m
  · ext x
    rw [hs, List.mem_toFinset, List.mem_map, C.mem_vset (by omega)]
    constructor
    · rintro ⟨m, -, rfl⟩
      exact ⟨m, rfl⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m % r, List.mem_range.mpr (by have := Nat.mod_lt m (by omega : 0 < r); omega),
        (per_mod C.v_per m).symm⟩

theorem hasRainbowCycle [DecidableEq V] (C : RCyc G r) (hr : 3 ≤ r) : HasRainbowCycle G r := by
  obtain ⟨W, h1, h2, h3, -⟩ := C.exists_walk hr
  exact ⟨_, W, h1, h2, h3⟩

end RCyc

section OfWalk

variable {u : V} (W : (⊤ : SimpleGraph V).Walk u u)

/-- The vertex sequence of a closed walk, read cyclically. -/
def walkV (m : ℕ) : V := W.getVert (m % W.length)

/-- The cyclic colour sequence of a closed walk under a colouring `φ` of its edges. -/
def walkA (φ : Sym2 V → ι) (m : ℕ) : ι := φ s(walkV W m, walkV W (m + 1))

variable {W}

theorem walkV_succ (hW : W.IsCycle) (m : ℕ) :
    walkV W (m + 1) = W.getVert (m % W.length + 1) := by
  have hr := hW.three_le_length
  rcases succ_mod_cases (by omega : 0 < W.length) m with h | ⟨h1, h2⟩
  · rw [walkV, h]
  · rw [walkV, h2, h1, Walk.getVert_zero, Walk.getVert_length]

theorem edge_mem_of_lt {i : ℕ} (hi : i < W.length) :
    s(W.getVert i, W.getVert (i + 1)) ∈ W.edges := by
  have hi' : i < W.edges.length := by rwa [Walk.length_edges]
  rw [← Walk.getElem_edges hi']
  exact List.getElem_mem hi'

theorem walk_edge_mem (hW : W.IsCycle) (m : ℕ) :
    s(walkV W m, walkV W (m + 1)) ∈ W.edges := by
  rw [walkV_succ hW, walkV]
  exact edge_mem_of_lt (Nat.mod_lt _ (by have := hW.three_le_length; omega))

theorem walkA_inj (hW : W.IsCycle) {φ : Sym2 V → ι} (hφ : Set.InjOn φ {e | e ∈ W.edges})
    {i j : ℕ} (hi : i < W.length) (hj : j < W.length) (h : walkA W φ i = walkA W φ j) :
    i = j := by
  have he := hφ (walk_edge_mem hW i) (walk_edge_mem hW j) h
  rw [walkV_succ hW, walkV_succ hW, walkV, walkV, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he
  have hi' : i < W.edges.length := by rwa [Walk.length_edges]
  have hj' : j < W.edges.length := by rwa [Walk.length_edges]
  rw [← Walk.getElem_edges hi', ← Walk.getElem_edges hj'] at he
  exact hW.edges_nodup.getElem_inj_iff.mp he

/-- A rainbow cycle walk gives a rainbow cyclic sequence with the same vertex set. -/
theorem RCyc.exists_of_walk [DecidableEq V] {G : ι → SimpleGraph V} (hW : W.IsCycle)
    (hR : IsRainbow G W.edges.toFinset) :
    ∃ C : RCyc G W.length, C.v 0 = u ∧ C.vset = W.support.toFinset := by
  obtain ⟨φ, hinj, hmem⟩ := hR
  have hr := hW.three_le_length
  have hinj' : Set.InjOn φ {e | e ∈ W.edges} := fun x hx y hy h =>
    hinj (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) h
  let C : RCyc G W.length :=
    { v := walkV W
      a := walkA W φ
      v_per := fun m => congrArg W.getVert (Nat.add_mod_right m _)
      a_per := fun m => by
        rw [walkA, walkA, walkV, walkV, walkV, walkV, Nat.add_right_comm, Nat.add_mod_right,
          Nat.add_mod_right]
      v_inj := fun i j hi hj h => by
        rw [walkV, walkV, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
        exact hW.getVert_injOn' hi hj h
      a_inj := fun i j hi hj h => walkA_inj hW hinj' hi hj h
      adj := fun m => hmem _ (List.mem_toFinset.mpr (walk_edge_mem hW m)) }
  refine ⟨C, Walk.getVert_zero W, ?_⟩
  ext x
  rw [C.mem_vset (by omega), List.mem_toFinset, Walk.mem_support_iff_exists_getVert]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m % W.length, rfl, (Nat.mod_lt _ (by omega)).le⟩
  · rintro ⟨k, rfl, hk⟩
    rcases hk.lt_or_eq with hk | rfl
    · exact ⟨k, congrArg W.getVert (Nat.mod_eq_of_lt hk)⟩
    · refine ⟨0, ?_⟩
      rw [Walk.getVert_length]
      exact Walk.getVert_zero W

end OfWalk

theorem hasRainbowCycle_iff [DecidableEq V] {G : ι → SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) :
    HasRainbowCycle G k ↔ Nonempty (RCyc G k) := by
  constructor
  · rintro ⟨u, W, hW, rfl, hR⟩
    obtain ⟨C, -⟩ := RCyc.exists_of_walk hW hR
    exact ⟨C⟩
  · rintro ⟨C⟩
    exact C.hasRainbowCycle hk

namespace RPath

variable {G : ι → SimpleGraph V} {l : ℕ}

theorem pe_inj (P : RPath G l) {i j : ℕ} (hi : i + 1 < l) (hj : j + 1 < l)
    (h : s(P.v i, P.v (i + 1)) = s(P.v j, P.v (j + 1))) : i = j := by
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact P.v_inj i j (by omega) (by omega) h1
  · have := P.v_inj _ _ (by omega) (by omega) h1
    have := P.v_inj _ _ (by omega) (by omega) h2
    omega

/-- A rainbow path of order `card V` is a rainbow Hamiltonian path. -/
theorem exists_hamiltonian [Fintype V] [DecidableEq V] (P : RPath G (Fintype.card V))
    (hV : 0 < Fintype.card V) :
    ∃ (u v : V) (W : (⊤ : SimpleGraph V).Walk u v),
      W.IsHamiltonian ∧ IsRainbow G W.edges.toFinset := by
  set n := Fintype.card V with hn
  have hne : ∀ m < n - 1, P.v m ≠ P.v (m + 1) := fun m hm h => by
    have := P.v_inj _ _ (by omega) (by omega) h
    omega
  refine ⟨_, _, seqWalk P.v (n - 1) hne, ?_, ?_⟩
  · rw [Walk.isHamiltonian_iff_isPath_and_length_eq, seqWalk_length, Walk.isPath_def,
      seqWalk_support]
    refine ⟨List.Nodup.map_on (fun i hi j hj h => P.v_inj i j ?_ ?_ h) List.nodup_range, rfl⟩
    · have := List.mem_range.mp hi
      omega
    · have := List.mem_range.mp hj
      omega
  · rw [seqWalk_edges]
    exact isRainbow_of_seq P.v P.a (fun i j hi hj h => P.pe_inj (by omega) (by omega) h)
      (fun i j hi hj h => P.a_inj i j (by omega) (by omega) h)
      fun m hm => P.adj m (by omega)

end RPath

end Papers.arxiv_2612_38343

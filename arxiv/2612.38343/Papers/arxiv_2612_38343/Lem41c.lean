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
public import Papers.arxiv_2612_38343.Lem41b

/-!
# Section 4: Claim 4.3 and Lemma 4.1

* `RCyc.claim_4_3`: **Claim 4.3**, every `z ∉ V(C)` has, in every `G_c`, exactly the
  even-indexed or exactly the odd-indexed vertices of `C` as neighbours on `C`.
* `RCyc.par_adj`: the final step of the proof of Lemma 4.1: the classes `A` and `B` are
  independent in every `G_c`.
* `eq_completeBipartiteOn`: Ore's condition together with an independent bipartition `(A, B)`
  forces `|A| = |B| = n/2` and `G = K_{A,B}`.
* `lemma_4_1`: **Lemma 4.1**.

The `(r-1)`-cycles used in the contradictions are all of the form `a z v_q v_{q+1} ⋯ v_{q+r-4} a`
(`RCyc.cyc`, `RCyc.desc_false`). In the proof of Claim 4.3 we use it with `a = vᵢ`,
`q = i + 1` to show that `z` has no two consecutive neighbours on `C` (instead of the paper's
`(r-2)`-path through `K_{A₀,B₀}` joining a neighbour in `A₀` to one in `B₀`); see README.
-/

public section

namespace Papers.arxiv_2612_38343

open SimpleGraph Finset

section Cyc

variable {V ι : Type*} {G : ι → SimpleGraph V} {r : ℕ} (C : RCyc G r)

/-- The closed sequence `a z v_q v_{q+1} ⋯ v_{q+r-4} a` (positions `0, …, r - 1`). -/
def RCyc.cyc (a z : V) (q m : ℕ) : V :=
  if m = 0 ∨ m = r - 1 then a else if m = 1 then z else C.v (q + (m - 2))

namespace RCyc

theorem cyc_zero (a z : V) (q : ℕ) : C.cyc a z q 0 = a := by
  unfold cyc
  split_ifs <;> first | rfl | omega

theorem cyc_last (a z : V) (q : ℕ) : C.cyc a z q (r - 1) = a := by
  unfold cyc
  split_ifs <;> first | rfl | omega

theorem cyc_one (hr : 3 ≤ r) (a z : V) (q : ℕ) : C.cyc a z q 1 = z := by
  have h1 : ¬ 1 = r - 1 := by omega
  simp [cyc, h1]

theorem cyc_mid (a z : V) (q : ℕ) {m : ℕ} (h2 : 2 ≤ m) (hm : m ≤ r - 2) :
    C.cyc a z q m = C.v (q + (m - 2)) := by
  unfold cyc
  split_ifs <;> first | rfl | omega

theorem cyc_inj [DecidableEq V] (hr : 4 ≤ r) {a z : V} {q : ℕ} (hz : z ∉ C.vset) (haz : a ≠ z)
    (ha : ∀ m, 2 ≤ m → m ≤ r - 2 → C.v (q + (m - 2)) ≠ a) {x y : ℕ} (hx : x < r - 1)
    (hy : y < r - 1) (h : C.cyc a z q x = C.cyc a z q y) : x = y := by
  have hzv : ∀ m, C.v m ≠ z := fun m h' => hz (h' ▸ C.v_mem_vset (by omega) m)
  unfold cyc at h
  split_ifs at h <;> first
    | omega
    | exact absurd h haz
    | exact absurd h.symm haz
    | exact absurd h (hzv _)
    | exact absurd h.symm (hzv _)
    | exact absurd h (ha _ (by omega) (by omega))
    | exact absurd h.symm (ha _ (by omega) (by omega))
    | (have := C.v_add_inj (by omega) (by omega) h; omega)

theorem cyc_mem [DecidableEq V] (hr : 0 < r) {a z : V} {q : ℕ} {T : Finset V}
    (ha : a ∈ C.vset ∪ T) (hzT : z ∈ T) (m : ℕ) : C.cyc a z q m ∈ C.vset ∪ T := by
  unfold cyc
  split_ifs
  · exact ha
  · exact mem_union_right _ hzT
  · exact mem_union_left _ (C.v_mem_vset hr _)

end RCyc

end Cyc

section Build

variable {V : Type*} {n : ℕ} {G : Fin n → SimpleGraph V}

/-- A closed sequence `w₀ w₁ ⋯ w_{k-1} w₀` of distinct vertices (`3 ≤ k ≤ n`) whose first edge
lies in `G_{c₀}` and whose other edges lie in every `G_c` is a rainbow `k`-cycle. -/
theorem RCyc.exists_cyc {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) (w : ℕ → V)
    (hw : ∀ i j, i < k → j < k → w i = w j → i = j) (hwk : w k = w 0) (c0 : Fin n)
    (h0 : (G c0).Adj (w 0) (w 1))
    (hadj : ∀ m, 1 ≤ m → m < k → ∀ c, (G c).Adj (w m) (w (m + 1))) :
    ∃ C : RCyc G k, ∀ m < k, C.v m = w m := by
  have hn : 0 < n := by omega
  obtain ⟨C, hv, -⟩ := RCyc.exists_ofFn (G := G) (by omega) w
    (fun m => finMod hn (m + c0.val)) hw
    (fun x y hx hy h => eq_of_add_mod_eq (by omega) (by omega) (congrArg Fin.val h)) hwk
    (fun m hm => by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simpa only [Nat.zero_add, finMod_val] using h0
      · exact hadj m hm0 hm _)
  exact ⟨C, hv⟩

end Build

variable {V : Type*} [DecidableEq V] [Fintype V] {n r : ℕ} {G : Fin n → SimpleGraph V}
  [∀ c, DecidableRel (G c).Adj]

namespace RCyc

omit [Fintype V] [∀ c, DecidableRel (G c).Adj] in
theorem vset_of_add {C C' : RCyc G r} {i : ℕ} (hv : ∀ m, C'.v m = C.v (m + i)) :
    C'.vset = C.vset := by
  rw [C'.vset_eq_of (w := fun m => C.v (m + i)) fun m _ => hv m, ← C.rot_vset i]
  rfl

theorem lt_of_not_mem (C : RCyc G r) (hL : L41 G n r C.vset) {z : V} (hz : z ∉ C.vset) :
    r < n := by
  have h := card_lt_univ_of_notMem hz
  rwa [C.card_vset, hL.card_V] at h

/-- The rainbow `(r-1)`-cycle `a z v_q v_{q+1} ⋯ v_{q+r-4} a` (edge `az` in `G_{c₀}`, all other
edges in every `G_c`) has at most two vertices outside `V(C)`; this contradicts the
hypothesis of Lemma 4.1. -/
theorem desc_false (C : RCyc G r) (hL : L41 G n r C.vset) {a z : V} {q : ℕ}
    (hz : z ∉ C.vset) (haz : a ≠ z) (ha : ∀ m, 2 ≤ m → m ≤ r - 2 → C.v (q + (m - 2)) ≠ a)
    {c0 : Fin n} (h0 : (G c0).Adj a z) (h1 : ∀ c, (G c).Adj z (C.v q))
    (h2 : ∀ c, (G c).Adj (C.v (q + (r - 4))) a) (T : Finset V) (hT : T.card ≤ 2)
    (haT : a ∈ C.vset ∪ T) (hzT : z ∈ T) : False := by
  have hr := hL.r4
  have hn := hL.rn
  have hadj : ∀ m, 1 ≤ m → m < r - 1 → ∀ c, (G c).Adj (C.cyc a z q m) (C.cyc a z q (m + 1)) := by
    intro m h1m hm c
    rcases (show m = 1 ∨ (2 ≤ m ∧ m + 1 ≤ r - 2) ∨ m = r - 2 by omega) with
      rfl | ⟨h2m, h3m⟩ | rfl
    · rw [C.cyc_one (by omega), C.cyc_mid a z q (m := 1 + 1) (by omega) (by omega)]
      exact h1 c
    · rw [C.cyc_mid a z q h2m (by omega), C.cyc_mid a z q (m := m + 1) (by omega) h3m,
        show q + (m + 1 - 2) = q + (m - 2) + 1 by omega]
      exact C.claim_4_1 hL c _
    · rw [C.cyc_mid a z q (m := r - 2) (by omega) le_rfl, show r - 2 + 1 = r - 1 by omega,
        cyc_last, show r - 2 - 2 = r - 4 by omega]
      exact h2 c
  obtain ⟨C', hC'⟩ := RCyc.exists_cyc (G := G) (k := r - 1) (by omega) (by omega)
    (C.cyc a z q) (fun x y hx hy h => C.cyc_inj hr hz haz ha hx hy h)
    (by rw [cyc_last, cyc_zero]) c0 (by rw [cyc_zero, C.cyc_one (by omega)]; exact h0) hadj
  refine hL.noDesc.false (k := r - 1) (by omega) C' T hT fun m hm => ?_
  rw [hC' m hm]
  exact C.cyc_mem (by omega) haT hzT m

/-- For `z ∉ V(C)` and distinct colours `α, β`: `χ_α(z vᵢ) + χ_β(z v_{i+3}) = 1` (equality in
Eq. (8) for an injection `φᵢ` with `φᵢ(eᵢ) = α`, `β ∉ im(φᵢ)`). -/
theorem ext_eq (C : RCyc G r) (hL : L41 G n r C.vset) {z : V} (hz : z ∉ C.vset)
    {α β : Fin n} (hαβ : α ≠ β) (i : ℕ) :
    chi (G α) s(C.v i, z) + chi (G β) s(C.v (i + 3), z) = 1 := by
  have hr := hL.r4
  have hrn := C.lt_of_not_mem hL hz
  have hn := hL.rn
  have h0l : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by
    have := Fin.mk.inj_iff.mp h
    omega
  obtain ⟨c, hc, hc0, -, hcβ⟩ := exists_col hn h0l hαβ
  obtain ⟨C', hv, ha, hL'⟩ := C.exists_recol hL i c hc
  have hβ := C'.a_ne_of (by omega) ha (β := β) fun m hm h => by
    have := hcβ m (by omega) h
    rw [Fin.val_mk] at this
    omega
  have hz' : z ∉ C'.vset := by rwa [vset_of_add hv]
  obtain ⟨-, hE⟩ := C'.count hL' (C'.bcond_const hβ)
  obtain ⟨h, -⟩ := hE z hz' 0 (by omega)
  rw [E1, ha 0 (by omega), hc0, hv, hv] at h
  simpa only [Nat.zero_add, Nat.add_comm 3 i] using h

/-- From the proof of Claim 4.3: `N_{G_α}(z, C) = N_{G_β}(z, C)` for all colours. -/
theorem ext_chi_eq (C : RCyc G r) (hL : L41 G n r C.vset) {z : V} (hz : z ∉ C.vset)
    (c c' : Fin n) (i : ℕ) : chi (G c) s(C.v i, z) = chi (G c') s(C.v i, z) := by
  have hn : 3 ≤ n := by have := hL.r4; have := hL.rn; omega
  obtain ⟨β, hβc, hβc'⟩ := exists_third hn c c'
  have h1 := C.ext_eq hL hz hβc.symm i
  have h2 := C.ext_eq hL hz hβc'.symm i
  omega

/-- From the proof of Claim 4.3: `z ∉ V(C)` has no two consecutive neighbours `vᵢ, v_{i+1}`
(otherwise `vᵢ z v_{i+1} C v_{i+r-3} vᵢ` is a rainbow `(r-1)`-cycle, the chord
`v_{i+r-3} vᵢ` being an edge of every `G_c` by Claim 4.2). -/
theorem not_both (C : RCyc G r) (hL : L41 G n r C.vset) {z : V} (hz : z ∉ C.vset) (c : Fin n)
    (i : ℕ) : chi (G c) s(C.v i, z) + chi (G c) s(C.v (i + 1), z) ≤ 1 := by
  by_contra hcon
  have hr := hL.r4
  obtain ⟨he, hbip⟩ := C.claim_4_2 hL
  have he' := Nat.even_iff.mp he
  have hle1 := chi_le_one (H := G c) s(C.v i, z)
  have hle2 := chi_le_one (H := G c) s(C.v (i + 1), z)
  have h0 : ∀ c', (G c').Adj (C.v i) z := fun c' =>
    adj_of_chi (by rw [← C.ext_chi_eq hL hz c c' i]; omega)
  have h1 : ∀ c', (G c').Adj (C.v (i + 1)) z := fun c' =>
    adj_of_chi (by rw [← C.ext_chi_eq hL hz c c' (i + 1)]; omega)
  refine C.desc_false hL (a := C.v i) (q := i + 1) hz (fun h => hz (h ▸ C.v_mem_vset
    (by omega) i)) (fun m _ _ h => ?_) (h0 c) (fun c' => (h1 c').symm)
    (fun c' => (hbip c' _ _).mpr (by omega)) {z} (by rw [card_singleton]; omega)
    (mem_union_left _ (C.v_mem_vset (by omega) i)) (mem_singleton_self z)
  have := C.v_add_inj (i := i) (m := 1 + (m - 2)) (m' := 0) (by omega) (by omega)
    (by rw [Nat.add_zero, ← Nat.add_assoc]; exact h)
  omega

/-- From the proof of Claim 4.3: for `z ∉ V(C)` there is `p` such that, for every colour `c`,
`vᵢ z ∈ E(G_c)` iff `p + i` is odd. -/
theorem ext_par (C : RCyc G r) (hL : L41 G n r C.vset) {z : V} (hz : z ∉ C.vset) :
    ∃ p, ∀ (c : Fin n) (i : ℕ), (G c).Adj (C.v i) z ↔ (p + i) % 2 = 1 := by
  have hn : 3 ≤ n := by have := hL.r4; have := hL.rn; omega
  obtain ⟨c0⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨β, hβ, -⟩ := exists_third hn c0 c0
  have h3 : ∀ i, chi (G c0) s(C.v i, z) + chi (G c0) s(C.v (i + 3), z) = 1 := fun i => by
    rw [C.ext_chi_eq hL hz c0 β (i + 3)]
    exact C.ext_eq hL hz hβ.symm i
  have alt : ∀ i, chi (G c0) s(C.v i, z) + chi (G c0) s(C.v (i + 1), z) = 1 := fun i => by
    have e0 := h3 i
    have e1 := h3 (i + 1)
    have n0 := C.not_both hL hz c0 i
    have n3 := C.not_both hL hz c0 (i + 3)
    rw [show i + 3 + 1 = i + 1 + 3 by omega] at n3
    omega
  have par : ∀ i, chi (G c0) s(C.v i, z) = (chi (G c0) s(C.v 0, z) + i) % 2 := fun i => by
    induction i with
    | zero =>
      have := chi_le_one (H := G c0) s(C.v 0, z)
      omega
    | succ i ih =>
      have := alt i
      omega
  refine ⟨chi (G c0) s(C.v 0, z), fun c i => ?_⟩
  have hp := par i
  have hcc := C.ext_chi_eq hL hz c c0 i
  constructor
  · intro h
    have := chi_of_adj h
    omega
  · intro h
    exact adj_of_chi (by omega)

/-- **Claim 4.3**: for each `z ∈ V \ V(C)`, either `N_{G_c}(z, C) = A₀` for all `c` or
`N_{G_c}(z, C) = B₀` for all `c`, where `A₀` (resp. `B₀`) is the set of even-indexed (resp.
odd-indexed) vertices of `C` (indices from `0`). -/
theorem claim_4_3 (C : RCyc G r) (hL : L41 G n r C.vset) {z : V} (hz : z ∉ C.vset) :
    (∀ (c : Fin n) (i : ℕ), (G c).Adj z (C.v i) ↔ i % 2 = 0) ∨
      ∀ (c : Fin n) (i : ℕ), (G c).Adj z (C.v i) ↔ i % 2 = 1 := by
  obtain ⟨p, hp⟩ := C.ext_par hL hz
  by_cases h : p % 2 = 0
  · right
    intro c i
    rw [adj_comm, hp]
    omega
  · left
    intro c i
    rw [adj_comm, hp]
    omega

/-- Every vertex `x` has a parity `p` with `x vᵢ ∈ E(G_c)` iff `p + i` is odd, for all `c`
(Claims 4.2 and 4.3). -/
theorem all_par (C : RCyc G r) (hL : L41 G n r C.vset) (x : V) :
    ∃ p, ∀ (c : Fin n) (i : ℕ), (G c).Adj x (C.v i) ↔ (p + i) % 2 = 1 := by
  by_cases hx : x ∈ C.vset
  · obtain ⟨m, rfl⟩ := (C.mem_vset (by have := hL.r4; omega)).mp hx
    obtain ⟨-, hbip⟩ := C.claim_4_2 hL
    exact ⟨m, fun c i => hbip c m i⟩
  · obtain ⟨p, hp⟩ := C.ext_par hL hx
    exact ⟨p, fun c i => by rw [adj_comm]; exact hp c i⟩

/-- The final step of the proof of Lemma 4.1: with `A` (resp. `B`) the vertices of even
(resp. odd) parity, every edge of every `G_c` joins `A` and `B`. For two outside vertices
`z, z'` of the same parity with `zz' ∈ E(G_c)`, the cycle `z' z v_q C v_{q+r-4} z'` is a
rainbow `(r-1)`-cycle with `V(C') \ V(C) = {z, z'}`. -/
theorem par_adj (C : RCyc G r) (hL : L41 G n r C.vset) {π : V → ℕ}
    (hπ : ∀ x (c : Fin n) i, (G c).Adj x (C.v i) ↔ (π x + i) % 2 = 1) (c : Fin n) {x y : V}
    (h : (G c).Adj x y) : (π x + π y) % 2 = 1 := by
  have hr := hL.r4
  have hn := hL.rn
  have pi_v : ∀ j, π (C.v j) % 2 = j % 2 := fun j => by
    have := (hπ (C.v j) c (j + 1)).mp (C.claim_4_1 hL c j)
    omega
  by_cases hy : y ∈ C.vset
  · obtain ⟨j, rfl⟩ := (C.mem_vset (by omega)).mp hy
    have := (hπ x c j).mp h
    have := pi_v j
    omega
  by_cases hx : x ∈ C.vset
  · obtain ⟨j, rfl⟩ := (C.mem_vset (by omega)).mp hx
    have := (hπ y c j).mp h.symm
    have := pi_v j
    omega
  by_contra hpar
  obtain ⟨he, -⟩ := C.claim_4_2 hL
  have he' := Nat.even_iff.mp he
  have hT : ({x, y} : Finset V).card ≤ 2 := by
    have := card_insert_le x ({y} : Finset V)
    rw [card_singleton] at this
    exact this
  exact C.desc_false hL (a := y) (q := π x + 1) hx h.ne.symm
    (fun m _ _ h' => hy (h' ▸ C.v_mem_vset (by omega) _)) h.symm
    (fun c' => (hπ x c' _).mpr (by omega)) (fun c' => ((hπ y c' _).mpr (by omega)).symm)
    {x, y} hT (mem_union_right _ (mem_insert_of_mem (mem_singleton_self y)))
    (mem_insert_self x {y})

end RCyc

section Bip

variable {V : Type*} [DecidableEq V] [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {n : ℕ}

theorem side_bound (hore : ∀ x y, x ≠ y → ¬ H.Adj x y → n ≤ H.degree x + H.degree y)
    {S : Finset V} (hS : ∀ x ∈ S, H.neighborFinset x ⊆ Sᶜ) {x y : V} (hx : x ∈ S)
    (hy : y ∈ S) (hxy : x ≠ y) :
    n ≤ H.degree x + H.degree y ∧ H.degree x ≤ Sᶜ.card ∧ H.degree y ≤ Sᶜ.card := by
  have hna : ¬ H.Adj x y := fun h =>
    mem_compl.mp (hS x hx ((mem_neighborFinset _ _ _).mpr h)) hy
  refine ⟨hore x y hxy hna, ?_, ?_⟩
  · rw [← card_neighborFinset_eq_degree]
    exact card_le_card (hS x hx)
  · rw [← card_neighborFinset_eq_degree]
    exact card_le_card (hS y hy)

theorem nbr_eq (hore : ∀ x y, x ≠ y → ¬ H.Adj x y → n ≤ H.degree x + H.degree y)
    {S : Finset V} (hS : ∀ x ∈ S, H.neighborFinset x ⊆ Sᶜ) (h2 : 2 ≤ S.card)
    (hc : 2 * Sᶜ.card ≤ n) {x : V} (hx : x ∈ S) : H.neighborFinset x = Sᶜ := by
  classical
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (S.erase x).card by rw [card_erase_of_mem hx]; omega)
  obtain ⟨hyx, hyS⟩ := mem_erase.mp hy
  obtain ⟨h1, h2, h3⟩ := side_bound hore hS hx hyS hyx.symm
  refine eq_of_subset_of_card_le (hS x hx) ?_
  rw [card_neighborFinset_eq_degree]
  omega

theorem two_le_side (hV : Fintype.card V = n) (hn : 3 ≤ n)
    (hore : ∀ x y, x ≠ y → ¬ H.Adj x y → n ≤ H.degree x + H.degree y)
    {S : Finset V} (hS' : ∀ x ∈ Sᶜ, H.neighborFinset x ⊆ Sᶜᶜ) : 2 ≤ S.card := by
  by_contra hlt
  have hc := card_compl S
  rw [hV] at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < Sᶜ.card by omega)
  obtain ⟨h1, h2, h3⟩ := side_bound hore hS' hx hy hxy
  rw [compl_compl] at h2 h3
  omega

/-- The last paragraph of the proof of Lemma 4.1: if `n = |V| ≥ 3`, `σ₂(H) ≥ n` and `A`, `B = V \ A`
are independent in `H`, then `|A| = |B| = n/2` and `H = K_{A,B}`. -/
theorem eq_completeBipartiteOn (hV : Fintype.card V = n) (hn : 3 ≤ n)
    (hore : ∀ x y, x ≠ y → ¬ H.Adj x y → n ≤ H.degree x + H.degree y) (A : Finset V)
    (hA : ∀ x y, H.Adj x y → (x ∈ A ↔ y ∉ A)) :
    Even n ∧ A.card = n / 2 ∧ Aᶜ.card = n / 2 ∧ H = completeBipartiteOn A := by
  have hS : ∀ x ∈ A, H.neighborFinset x ⊆ Aᶜ := fun x hx y hy =>
    mem_compl.mpr ((hA x y ((mem_neighborFinset _ _ _).mp hy)).mp hx)
  have hS' : ∀ x ∈ Aᶜ, H.neighborFinset x ⊆ Aᶜᶜ := fun x hx y hy => by
    rw [compl_compl]
    by_contra hyA
    exact mem_compl.mp hx ((hA x y ((mem_neighborFinset _ _ _).mp hy)).mpr hyA)
  have hS'' : ∀ x ∈ Aᶜ, H.neighborFinset x ⊆ A := fun x hx => by
    simpa only [compl_compl] using hS' x hx
  have h2A := two_le_side hV hn hore hS'
  have h2B : 2 ≤ Aᶜ.card := two_le_side hV hn hore (by rwa [compl_compl])
  have hc := card_compl A
  rw [hV] at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < A.card by omega)
  obtain ⟨b1, b2, b3⟩ := side_bound hore hS hx hy hxy
  obtain ⟨x', hx', y', hy', hxy'⟩ := one_lt_card.mp (show 1 < Aᶜ.card by omega)
  obtain ⟨b1', b2', b3'⟩ := side_bound hore hS' hx' hy' hxy'
  rw [compl_compl] at b2' b3'
  refine ⟨Nat.even_iff.mpr (by omega), by omega, by omega, ?_⟩
  have hN : ∀ x ∈ A, H.neighborFinset x = Aᶜ := fun x hx =>
    nbr_eq hore hS h2A (by omega) hx
  have hN' : ∀ x ∈ Aᶜ, H.neighborFinset x = A := fun x hx => by
    rw [nbr_eq hore hS' h2B (by rw [compl_compl]; omega) hx, compl_compl]
  ext u w
  rw [completeBipartiteOn_adj]
  refine ⟨hA u w, fun h => ?_⟩
  rw [← mem_neighborFinset]
  by_cases hu : u ∈ A
  · rw [hN u hu, mem_compl]
    exact h.mp hu
  · rw [hN' u (mem_compl.mpr hu)]
    by_contra hw
    exact hu (h.mpr hw)

end Bip

/-- Lemma 4.1 for a rainbow cyclic sequence `C` satisfying the standing hypotheses `L41`. -/
theorem RCyc.bipartite (C : RCyc G r) (hL : L41 G n r C.vset) :
    Even n ∧ ∃ A : Finset V, A.card = n / 2 ∧ Aᶜ.card = n / 2 ∧
      ∀ c, G c = completeBipartiteOn A := by
  have hn : 3 ≤ n := by have := hL.r4; have := hL.rn; omega
  choose π hπ using C.all_par hL
  let A : Finset V := univ.filter fun x => π x % 2 = 0
  have hA : ∀ c x y, (G c).Adj x y → (x ∈ A ↔ y ∉ A) := fun c x y h => by
    have := C.par_adj hL hπ c h
    rw [mem_filter_univ, mem_filter_univ]
    omega
  obtain ⟨c0⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨he, hA1, hA2, -⟩ :=
    eq_completeBipartiteOn hL.card_V hn (hL.ore c0) A (hA c0)
  refine ⟨he, A, hA1, hA2, fun c => ?_⟩
  obtain ⟨-, -, -, hc⟩ := eq_completeBipartiteOn hL.card_V hn (hL.ore c) A (hA c)
  exact hc

/-- **Lemma 4.1**. Let `G = {G₁, …, Gₙ}` be a collection of graphs on an `n`-set `V` with
`σ₂(Gᵢ) ≥ n` for all `i`, and let `C` be a rainbow `r`-cycle with `r ∈ [4, n]`. If there is
no rainbow `(r-1)`-cycle `C'` with `|V(C') \ V(C)| ≤ 2`, then `n` is even and
`G₁ = ⋯ = Gₙ = K_{n/2,n/2}`. -/
theorem lemma_4_1 {n : ℕ} (hV : Fintype.card V = n) (G : Fin n → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj] (hσ : ∀ i, (n : ℕ∞) ≤ sigma2 (G i)) {r : ℕ} (hr4 : 4 ≤ r)
    (hrn : r ≤ n) {u : V} (C : (⊤ : SimpleGraph V).Walk u u) (hC : C.IsCycle)
    (hCr : C.length = r) (hCR : IsRainbow G C.edges.toFinset)
    (hno : ∀ (u' : V) (C' : (⊤ : SimpleGraph V).Walk u' u'), C'.IsCycle →
      C'.length = r - 1 → IsRainbow G C'.edges.toFinset →
      ¬ (C'.support.toFinset \ C.support.toFinset).card ≤ 2) :
    Even n ∧ ∃ A : Finset V, A.card = n / 2 ∧ Aᶜ.card = n / 2 ∧
      ∀ i, G i = completeBipartiteOn A := by
  subst hCr
  obtain ⟨C0, -, hset⟩ := RCyc.exists_of_walk hC hCR
  refine C0.bipartite
    { card_V := hV
      r4 := hr4
      rn := hrn
      ore := fun c => (le_sigma2_iff (G c) n).mp (hσ c)
      noDesc := fun k hk C' hC' => ?_ }
  obtain ⟨W, hW, hWl, hWR, hWs⟩ := C'.exists_walk (by omega)
  exact hno _ W hW (by omega) hWR (by rwa [hWs, ← hset])

end Papers.arxiv_2612_38343

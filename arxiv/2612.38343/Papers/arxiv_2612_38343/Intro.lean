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

public import Papers.arxiv_2612_38343.Basic
import Papers.arxiv_2612_38343.Main

/-!
# Section 1: the example comparing `σ₂(Gᵢ) ≥ n` with `δ_G(x) + δ_G(y) ≥ n`

Let `V = [n]` with `n ≥ 5` (here `Fin n`, indices taken modulo `n`). For each `i`, `Gᵢ`
(`exGraph n i`) is the complete graph on `V \ {i}` with `i` joined to `i + 1` and `i + 2`.
Then `σ₂(Gᵢ) = 2 + (n - 2) = n` for each `i` and `δ_G(x) = minᵢ d_{Gᵢ}(x) = 2` for each `x`; for
distinct `x, y`, `xy ∈ E(Gᵢ)` for every `i ∉ {x, y}` but `xy` lies in at most one of `E(G_x)`,
`E(G_y)`, so no edge is shared by all the graphs, and `m_G(x, y) = 2`; finally
`δ_G(x) + δ_G(y) = 4 < n` and `Σₓ δ_G(x) = 2n < ⌈n²/2⌉ - 1` (`intro_example`).

Since `G_{i+1} ≠ Gᵢ`, Theorem 1.2 shows that this collection is rainbow pancyclic
(`exGraph_rainbowPancyclic`); this is a non-vacuity witness for Theorem 1.2.
-/

public section

namespace Papers.arxiv_2612_38343

open SimpleGraph Finset

/-- `δ_G(x) = minᵢ d_{Gᵢ}(x)` for a collection `G` (Section 1). -/
@[expose] noncomputable def deltaG {V ι : Type*} [Fintype V] (G : ι → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj] (x : V) : ℕ :=
  ⨅ i, (G i).degree x

/-- `x + k` modulo `n` on `Fin n`. -/
@[expose] def shiftFin {n : ℕ} (x : Fin n) (k : ℕ) : Fin n :=
  ⟨(x.val + k) % n, Nat.mod_lt _ x.pos⟩

theorem shiftFin_val {n : ℕ} (x : Fin n) {k : ℕ} (hk : k ≤ n) :
    (shiftFin x k).val = x.val + k ∨ (shiftFin x k).val + n = x.val + k := by
  have hx := x.isLt
  have hv : (shiftFin x k).val = (x.val + k) % n := rfl
  rw [hv]
  by_cases h : x.val + k < n
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · refine Or.inr ?_
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The graph `Gᵢ` of the example in Section 1: the complete graph on `Fin n \ {i}`, with `i`
joined to `i + 1` and `i + 2` (modulo `n`). -/
@[expose] def exGraph (n : ℕ) (i : Fin n) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (x = i → y = shiftFin i 1 ∨ y = shiftFin i 2) ∧
    (y = i → x = shiftFin i 1 ∨ x = shiftFin i 2)
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (i : Fin n) : DecidableRel (exGraph n i).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (x = i → y = shiftFin i 1 ∨ y = shiftFin i 2) ∧
    (y = i → x = shiftFin i 1 ∨ x = shiftFin i 2)))

section Example

variable {n : ℕ}

theorem exGraph_adj {i x y : Fin n} : (exGraph n i).Adj x y ↔ x ≠ y ∧
    (x = i → y = shiftFin i 1 ∨ y = shiftFin i 2) ∧
    (y = i → x = shiftFin i 1 ∨ x = shiftFin i 2) := Iff.rfl

theorem shift_ne (hn : 5 ≤ n) (i : Fin n) {k l : ℕ} (hk : k ≤ 4) (hl : l ≤ 4) (hkl : k ≠ l) :
    shiftFin i k ≠ shiftFin i l := fun h => by
  have h' := congrArg Fin.val h
  rcases shiftFin_val i (show k ≤ n by omega) with h1 | h1 <;>
    rcases shiftFin_val i (show l ≤ n by omega) with h2 | h2 <;> omega

theorem shift_ne_self (hn : 5 ≤ n) (i : Fin n) {k : ℕ} (hk : 1 ≤ k) (hk4 : k ≤ 4) :
    shiftFin i k ≠ i := fun h => by
  have h' := congrArg Fin.val h
  rcases shiftFin_val i (show k ≤ n by omega) with h1 | h1 <;> omega

/-- `N_{Gᵢ}(i) = {i + 1, i + 2}`. -/
theorem exGraph_nbr_self (hn : 5 ≤ n) (i : Fin n) :
    (exGraph n i).neighborFinset i = {shiftFin i 1, shiftFin i 2} := by
  ext y
  rw [mem_neighborFinset, mem_insert, mem_singleton, exGraph_adj]
  constructor
  · rintro ⟨-, h, -⟩
    exact h rfl
  · intro h
    refine ⟨fun hy => ?_, fun _ => h, fun hy => ?_⟩
    · rcases h with rfl | rfl
      · exact shift_ne_self hn i le_rfl (by omega) hy.symm
      · exact shift_ne_self hn i (by omega) (by omega) hy.symm
    · rcases h with rfl | rfl
      · exact absurd hy (shift_ne_self hn i le_rfl (by omega))
      · exact absurd hy (shift_ne_self hn i (by omega) (by omega))

theorem exGraph_degree_self (hn : 5 ≤ n) (i : Fin n) : (exGraph n i).degree i = 2 := by
  rw [← card_neighborFinset_eq_degree, exGraph_nbr_self hn i,
    card_pair (shift_ne hn i (by omega) (by omega) (by omega))]

/-- For `x ≠ i`, `N_{Gᵢ}(x) ⊇ V \ {x, i}`. -/
theorem exGraph_sub_nbr {i x : Fin n} (hx : x ≠ i) :
    (univ.erase x).erase i ⊆ (exGraph n i).neighborFinset x := fun y hy => by
  obtain ⟨hyi, hy'⟩ := mem_erase.mp hy
  obtain ⟨hyx, -⟩ := mem_erase.mp hy'
  exact (mem_neighborFinset _ _ _).mpr ⟨fun h => hyx h.symm, fun h => absurd h hx,
    fun h => absurd h hyi⟩

theorem card_erase_erase {i x : Fin n} (hx : x ≠ i) : ((univ.erase x).erase i).card = n - 2 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨hx.symm, mem_univ i⟩), card_erase_of_mem (mem_univ x),
    card_univ, Fintype.card_fin]
  omega

theorem exGraph_degree_ge {i x : Fin n} (hx : x ≠ i) : n - 2 ≤ (exGraph n i).degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_erase_erase hx]
  exact card_le_card (exGraph_sub_nbr hx)

/-- For `x ∉ {i, i + 1, i + 2}`, `d_{Gᵢ}(x) = n - 2`. -/
theorem exGraph_degree_eq {i x : Fin n} (hx : x ≠ i) (h1 : x ≠ shiftFin i 1)
    (h2 : x ≠ shiftFin i 2) : (exGraph n i).degree x = n - 2 := by
  rw [← card_neighborFinset_eq_degree, ← card_erase_erase hx]
  congr 1
  refine (eq_of_subset_of_card_le (exGraph_sub_nbr hx) (card_le_card fun y hy => ?_)).symm
  obtain ⟨hxy, -, hyi⟩ := (mem_neighborFinset _ _ _).mp hy
  refine mem_erase.mpr ⟨fun h => ?_, mem_erase.mpr ⟨hxy.symm, mem_univ y⟩⟩
  rcases hyi h with h' | h'
  · exact h1 h'
  · exact h2 h'

theorem exGraph_sigma2 (hn : 5 ≤ n) (i : Fin n) : sigma2 (exGraph n i) = n := by
  refine le_antisymm ?_ ((le_sigma2_iff _ n).mpr fun x y hxy hna => ?_)
  · have h3 := shift_ne_self hn i (k := 3) (by omega) (by omega)
    have hna : ¬ (exGraph n i).Adj i (shiftFin i 3) := fun h => by
      obtain ⟨-, h', -⟩ := h
      rcases h' rfl with h' | h'
      · exact shift_ne hn i (by omega) (by omega) (by omega) h'
      · exact shift_ne hn i (by omega) (by omega) (by omega) h'
    refine iInf_le_of_le i (iInf_le_of_le (shiftFin i 3) (iInf_le_of_le h3.symm
      (iInf_le_of_le hna (le_of_eq ?_))))
    rw [exGraph_degree_self hn i, exGraph_degree_eq h3
      (shift_ne hn i (by omega) (by omega) (by omega))
      (shift_ne hn i (by omega) (by omega) (by omega))]
    exact congrArg _ (by omega)
  · by_cases hx : x = i
    · subst hx
      have hy : y ≠ x := fun h => hxy h.symm
      have hd := exGraph_degree_ge hy
      rw [exGraph_degree_self hn x]
      omega
    · by_cases hy : y = i
      · subst hy
        have hd := exGraph_degree_ge hx
        rw [exGraph_degree_self hn y]
        omega
      · exact (hna ⟨hxy, fun h => absurd h hx, fun h => absurd h hy⟩).elim

theorem deltaG_ex (hn : 5 ≤ n) (x : Fin n) : deltaG (exGraph n) x = 2 := by
  have : Nonempty (Fin n) := ⟨x⟩
  refine le_antisymm ?_ (le_ciInf fun i => ?_)
  · exact (ciInf_le (OrderBot.bddBelow _) x).trans (exGraph_degree_self hn x).le
  · by_cases hx : x = i
    · subst hx
      exact (exGraph_degree_self hn x).ge
    · have := exGraph_degree_ge hx
      omega

/-- An edge `xy` lies in at most one of `E(G_x)` and `E(G_y)` (since `n ≥ 5`). -/
theorem not_adj_both (hn : 5 ≤ n) {x y : Fin n} :
    ¬ ((exGraph n x).Adj x y ∧ (exGraph n y).Adj x y) := by
  rintro ⟨⟨-, hx, -⟩, ⟨-, -, hy⟩⟩
  have h1 := shiftFin_val x (k := 1) (by omega)
  have h2 := shiftFin_val x (k := 2) (by omega)
  have h3 := shiftFin_val y (k := 1) (by omega)
  have h4 := shiftFin_val y (k := 2) (by omega)
  have hxl := x.isLt
  have hyl := y.isLt
  rcases hx rfl with rfl | rfl <;> rcases hy rfl with h | h <;>
    (have h' := congrArg Fin.val h; omega)

theorem exGraph_not_adj3 (hn : 5 ≤ n) (i : Fin n) : ¬ (exGraph n i).Adj i (shiftFin i 3) :=
  fun h => by
    obtain ⟨-, h', -⟩ := h
    rcases h' rfl with h' | h'
    · exact shift_ne hn i (by omega) (by omega) (by omega) h'
    · exact shift_ne hn i (by omega) (by omega) (by omega) h'

theorem exGraph_adj3 (hn : 5 ≤ n) (i : Fin n) :
    (exGraph n (shiftFin i 1)).Adj i (shiftFin i 3) :=
  ⟨(shift_ne_self hn i (k := 3) (by omega) (by omega)).symm,
    fun h => absurd h.symm (shift_ne_self hn i le_rfl (by omega)),
    fun h => absurd h (shift_ne hn i (by omega) (by omega) (by omega))⟩

end Example
/-- **The example of Section 1.** Let `n ≥ 5` and `V = [n]`; for each `i`, let `Gᵢ` be the
complete graph on `V \ {i}` with `i` joined to `i + 1` and `i + 2` (indices modulo `n`). Then:
`σ₂(Gᵢ) = n` for each `i`; `δ_G(x) = 2` for each `x`; for distinct `x, y`, `xy ∈ E(Gᵢ)` for every
`i ∉ {x, y}` and `xy` lies in at most one of `E(G_x)`, `E(G_y)`, so no edge is shared by all the
graphs; `m_G(x, y) = 2` (there is a rainbow path of order `2` joining `x` and `y`, and none of
smaller order); and `δ_G(x) + δ_G(y) = 4 < n`, `Σₓ δ_G(x) = 2n < ⌈n²/2⌉ - 1`. -/
theorem intro_example {n : ℕ} (hn : 5 ≤ n) :
    (∀ i, sigma2 (exGraph n i) = n) ∧ (∀ x, deltaG (exGraph n) x = 2) ∧
    (∀ x y : Fin n, x ≠ y → ∀ i, i ≠ x → i ≠ y → (exGraph n i).Adj x y) ∧
    (∀ x y : Fin n, ¬ ((exGraph n x).Adj x y ∧ (exGraph n y).Adj x y)) ∧
    (∀ x y : Fin n, x ≠ y → ¬ ∀ i, (exGraph n i).Adj x y) ∧
    (∀ x y : Fin n, x ≠ y → ∃ P : (⊤ : SimpleGraph (Fin n)).Walk x y, P.IsPath ∧
      P.length + 1 = 2 ∧ IsRainbow (exGraph n) P.edges.toFinset) ∧
    (∀ x y : Fin n, ∀ P : (⊤ : SimpleGraph (Fin n)).Walk x y, x ≠ y → 2 ≤ P.length + 1) ∧
    (∀ x y : Fin n, deltaG (exGraph n) x + deltaG (exGraph n) y = 4 ∧ 4 < n) ∧
    (∑ x, deltaG (exGraph n) x = 2 * n ∧ 2 * n < (n * n + 1) / 2 - 1) := by
  have hadj : ∀ x y : Fin n, x ≠ y → ∀ i, i ≠ x → i ≠ y → (exGraph n i).Adj x y :=
    fun x y hxy i hx hy => ⟨hxy, fun h => absurd h.symm hx, fun h => absurd h.symm hy⟩
  refine ⟨exGraph_sigma2 hn, deltaG_ex hn, hadj, fun _ _ => not_adj_both hn,
    fun x y _ h => not_adj_both hn ⟨h x, h y⟩, fun x y hxy => ?_, fun x y P hxy => ?_,
    fun x y => ⟨by rw [deltaG_ex hn, deltaG_ex hn], by omega⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨i, hix, hiy⟩ : ∃ i : Fin n, i ≠ x ∧ i ≠ y := by
      by_contra! h
      have := card_le_card (show (univ : Finset (Fin n)) ⊆ {x, y} from fun i _ => by
        rw [mem_insert, mem_singleton]
        by_cases hi : i = x
        · exact Or.inl hi
        · exact Or.inr (h i hi))
      rw [card_univ, Fintype.card_fin] at this
      have := card_le_two (a := x) (b := y)
      omega
    refine ⟨Walk.cons ((top_adj x y).mpr hxy) Walk.nil, ?_, rfl, fun _ => i, ?_, fun e he => ?_⟩
    · rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.nil, by simpa using hxy⟩
    · have he : (Walk.cons ((top_adj x y).mpr hxy) Walk.nil).edges.toFinset = {s(x, y)} := by simp
      rw [he, coe_singleton]
      exact Set.injOn_singleton _ _
    · rw [Walk.edges_cons, Walk.edges_nil, List.toFinset_cons, List.toFinset_nil,
        insert_empty, mem_singleton] at he
      subst he
      exact hadj x y hxy i hix hiy
  · cases P with
    | nil => exact absurd rfl hxy
    | cons _ _ => rw [Walk.length_cons]; omega
  · rw [sum_congr rfl fun x _ => deltaG_ex hn x, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  · have h5 := Nat.mul_le_mul_right n hn
    generalize n * n = m at h5 ⊢
    omega

/-- The collection of the example in Section 1 (`n ≥ 5`) is rainbow pancyclic: it satisfies the
hypothesis of Theorem 1.2, and its graphs are not all equal (`G_{i+1} ≠ Gᵢ`). A non-vacuity
witness for Theorem 1.2. -/
theorem exGraph_rainbowPancyclic {n : ℕ} (hn : 5 ≤ n) : IsRainbowPancyclic (exGraph n) := by
  rcases theorem_1_2 (by omega) (Fintype.card_fin n) (exGraph n)
    (fun i => (exGraph_sigma2 hn i).ge) with h | ⟨-, A, -, -, hA⟩
  · exact h
  · have hna := exGraph_not_adj3 hn ⟨0, by omega⟩
    have hadj := exGraph_adj3 hn ⟨0, by omega⟩
    rw [hA] at hna hadj
    exact absurd hadj hna

end Papers.arxiv_2612_38343

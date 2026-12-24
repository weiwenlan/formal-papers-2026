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
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Section 2: degree sums, Eq. (1), and the switch operation (Eqs. (2) and (3))

For an edge `e = xy` and a graph `H`, `sdeg H e = d_H(x) + d_H(y)` is the paper's `s_i(e)` (for
`H = Gᵢ`) and `chi H e ∈ {0, 1}` is `χ_i(e)`; `e ∈ E(Gᵢ)` is the paper's `i ∈ col(e)`.

A Hamiltonian cycle `C` in the complete graph on `V` (`|V| = r`) is encoded as an `HCyc V r`: a
cyclic sequence `v₀, v₁, …` of period `r` that is injective on `[0, r)`. Its edges are
`pe m = v_m v_{m+1}`, and we fix the direction and the edge `t = tE = v_{r-1} v₀`, so
`x = v_{r-1}` and `y = v₀`. For `q = pe p = v_p v_{p+1}` (`p < r - 1`, so `u = v_p`,
`v = v_{p+1}`) the paper's `X_q = xu` and `Y_q = yv` are `sX p` and `sY p`.

* `le_sdeg`: Eq. (1), if `i ∉ col(e)` then `s_i(e) ≥ n`.
* `RCyc.exists_switch`: the switch `x u C⁻ y v C x` is again a Hamiltonian cycle, with edge set
  `(E(C) \ {t, q}) ∪ {X_q, Y_q}`.
* `RCyc.isSwitch`: the properties of a switch used later (in a form symmetric in `X_q, Y_q`,
  which replaces the paper's "reversing the direction of `C`"), including Eq. (2) and the
  facts that `{X_q, Y_q} = {t, q}` when `t, q` have a common end and `X_q, Y_q ∉ E(C)`
  otherwise.
* `RCyc.count_switch`: Eq. (3).
-/

public section

namespace Papers.arxiv_2612_38343

open SimpleGraph Finset

variable {V : Type*}

/-- A Hamiltonian cycle in the complete graph on `V` (when `|V| = r`), as a cyclic sequence of
`r` distinct vertices. -/
abbrev HCyc (V : Type*) (r : ℕ) := RCyc (fun _ : ℕ => (⊤ : SimpleGraph V)) r

/-- The degree sum `s_H(e) = d_H(x) + d_H(y)` of `e = xy` (the paper's `s_i(e)` for
`H = Gᵢ`). -/
@[expose] def sdeg [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun x y => H.degree x + H.degree y, fun _ _ => Nat.add_comm _ _⟩ e

/-- The indicator `χ_H(e)` of `e ∈ E(H)` (the paper's `χ_i(e)` for `H = Gᵢ`). -/
@[expose] def chi (H : SimpleGraph V) [DecidableRel H.Adj] (e : Sym2 V) : ℕ :=
  if e ∈ H.edgeSet then 1 else 0

theorem sdeg_mk [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V) :
    sdeg H s(x, y) = H.degree x + H.degree y := by
  simp only [sdeg, Sym2.lift_mk]

/-- **Eq. (1)**: if `e = xy` (`x ≠ y`) is not an edge of `H` and `σ₂(H) ≥ m`, then
`s_H(e) ≥ m`. -/
theorem le_sdeg [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj] {m : ℕ}
    (hσ : ∀ x y, x ≠ y → ¬ H.Adj x y → m ≤ H.degree x + H.degree y) {e : Sym2 V}
    (he : ¬ e.IsDiag) (hH : e ∉ H.edgeSet) : m ≤ sdeg H e := by
  induction e using Sym2.ind with
  | mk x y =>
    rw [Sym2.mk_isDiag_iff] at he
    rw [mem_edgeSet] at hH
    rw [sdeg_mk]
    exact hσ x y he hH

theorem sum_chi_eq_degree [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (x : V) {s : Finset V} (hs : s = univ.erase x) : ∑ y ∈ s, chi H s(x, y) = H.degree x := by
  subst hs
  simp only [chi, mem_edgeSet]
  rw [sum_boole, Nat.cast_id, filter_erase, ← neighborFinset_eq_filter,
    erase_eq_of_notMem (fun h => (mem_neighborFinset H x x).mp h |>.ne rfl),
    card_neighborFinset_eq_degree]

namespace RCyc

variable {ι : Type*} {G : ι → SimpleGraph V} {r : ℕ} (C : RCyc G r)

/-- The edge `v_m v_{m+1}` of the cycle. -/
@[expose] def pe (m : ℕ) : Sym2 V := s(C.v m, C.v (m + 1))

theorem pe_per (m : ℕ) : C.pe (m + r) = C.pe m := by
  simp only [pe, Nat.add_right_comm m r 1, C.v_per]

theorem pe_not_diag (m : ℕ) : ¬ (C.pe m).IsDiag := by
  rw [pe, Sym2.mk_isDiag_iff]
  exact C.ne_succ m

theorem rot_pe (k m : ℕ) : (C.rot k).pe m = C.pe (m + k) := by
  simp only [pe, rot_v, Nat.add_right_comm m 1 k]

section Edges

variable [DecidableEq V]

/-- The edge set `E(C)`. -/
@[expose] def edges : Finset (Sym2 V) := (range r).image C.pe

/-- The fixed edge `t = v_{r-1} v₀` of the cycle. -/
@[expose] def tE : Sym2 V := C.pe (r - 1)

theorem mem_edges {e : Sym2 V} : e ∈ C.edges ↔ ∃ m < r, C.pe m = e := by
  simp only [edges, mem_image, mem_range]

theorem pe_mem (hr : 0 < r) (m : ℕ) : C.pe m ∈ C.edges := by
  rw [per_mod C.pe_per m]
  exact C.mem_edges.mpr ⟨_, Nat.mod_lt _ hr, rfl⟩

theorem tE_mem (hr : 0 < r) : C.tE ∈ C.edges := C.pe_mem hr _

theorem card_edges (hr : 3 ≤ r) : C.edges.card = r := by
  rw [edges, card_image_of_injOn, card_range]
  intro i hi j hj h
  exact C.pe_inj hr (mem_range.mp hi) (mem_range.mp hj) h

theorem mem_erase_tE (hr : 3 ≤ r) {e : Sym2 V} :
    e ∈ C.edges.erase C.tE ↔ ∃ m < r - 1, C.pe m = e := by
  rw [mem_erase, mem_edges]
  constructor
  · rintro ⟨hne, m, hm, rfl⟩
    refine ⟨m, ?_, rfl⟩
    by_contra h
    exact hne (by rw [tE, show m = r - 1 by omega])
  · rintro ⟨m, hm, rfl⟩
    exact ⟨fun h => absurd (C.pe_inj hr (by omega) (by omega) h) (by omega), m, by omega, rfl⟩

theorem mem_S (hr : 3 ≤ r) {p : ℕ} (hp : p < r - 1) {e : Sym2 V} :
    e ∈ (C.edges.erase C.tE).erase (C.pe p) ↔ ∃ m < r - 1, m ≠ p ∧ C.pe m = e := by
  rw [mem_erase, C.mem_erase_tE hr]
  constructor
  · rintro ⟨hne, m, hm, rfl⟩
    exact ⟨m, hm, fun h => hne (by rw [h]), rfl⟩
  · rintro ⟨m, hm, hmp, rfl⟩
    exact ⟨fun h => hmp (C.pe_inj hr (by omega) (by omega) h), m, hm, rfl⟩

theorem rot_edges (k : ℕ) : (C.rot k).edges = C.edges := by
  rw [edges, edges, ← per_image_add C.pe_per k]
  congr 1
  funext m
  exact C.rot_pe k m

/-- Any edge of `C` can be made the fixed edge `t` by a rotation. -/
theorem exists_rot (hr : 3 ≤ r) {e : Sym2 V} (he : e ∈ C.edges) :
    ∃ C' : RCyc G r, C'.edges = C.edges ∧ C'.tE = e := by
  obtain ⟨m, hm, rfl⟩ := C.mem_edges.mp he
  refine ⟨C.rot (m + 1), C.rot_edges _, ?_⟩
  rw [tE, rot_pe, show r - 1 + (m + 1) = m + r by omega, C.pe_per]

/-- A chord `v_i v_j` lies on `C` only if `i, j` are cyclically consecutive. -/
theorem mk_mem_edges (hr : 3 ≤ r) {i j : ℕ} (hi : i < r) (hj : j < r)
    (h : s(C.v i, C.v j) ∈ C.edges) :
    j = i + 1 ∨ i = j + 1 ∨ (i = r - 1 ∧ j = 0) ∨ (j = r - 1 ∧ i = 0) := by
  obtain ⟨m, hm, he⟩ := C.mem_edges.mp h
  rw [pe, Sym2.eq_iff, C.v_eq_iff_lt (by omega) (by omega), C.v_eq_iff_lt (by omega) (by omega),
    C.v_eq_iff_lt (by omega) (by omega), C.v_eq_iff_lt (by omega) (by omega)] at he
  omega

/-- If `|V| = r`, then `v_{f(0)}, …, v_{f(r-2)}` enumerate `V \ {v_k}` when `f` is injective on
`[0, r-1)` with values in `[0, r) \ {k}`. -/
theorem image_eq_erase [Fintype V] (hV : Fintype.card V = r) {k : ℕ} (hk : k < r)
    (f : ℕ → ℕ) (hf : ∀ i < r - 1, f i < r ∧ f i ≠ k)
    (hinj : ∀ i j, i < r - 1 → j < r - 1 → f i = f j → i = j) :
    (range (r - 1)).image (fun i => C.v (f i)) = univ.erase (C.v k) := by
  have hinj' : Set.InjOn (fun i => C.v (f i)) ↑(range (r - 1)) := by
    intro i hi j hj h
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    exact hinj i j hi' hj' (C.v_inj _ _ (hf i hi').1 (hf j hj').1 h)
  refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    have hi' := mem_range.mp hi
    exact mem_erase.mpr ⟨fun h => (hf i hi').2 (C.v_inj _ _ (hf i hi').1 hk h), mem_univ _⟩
  · rw [card_image_of_injOn hinj', card_range, card_erase_of_mem (mem_univ _), card_univ, hV]

end Edges

/-- Every vertex lies on a Hamiltonian cycle. -/
theorem exists_v [Fintype V] (hV : Fintype.card V = r) (x : V) : ∃ m < r, C.v m = x := by
  classical
  have h : C.vset = univ := eq_univ_of_card _ (by rw [card_vset, hV])
  have hx : x ∈ C.vset := h ▸ mem_univ x
  simpa only [vset, mem_image, mem_range] using hx

/-- `X_q = xu = v_{r-1} v_p` for `q = v_p v_{p+1}`. -/
@[expose] def sX (p : ℕ) : Sym2 V := s(C.v (r - 1), C.v p)

/-- `Y_q = yv = v₀ v_{p+1}` for `q = v_p v_{p+1}`. -/
@[expose] def sY (p : ℕ) : Sym2 V := s(C.v 0, C.v (p + 1))

end RCyc

section Switch

variable [DecidableEq V]

/-- The switch of `t = v_{r-1} v₀` and `q = v_p v_{p+1}` on `C`: the Hamiltonian cycle
`x u C⁻ y v C x`, whose edge set is `(E(C) \ {t, q}) ∪ {X_q, Y_q}`. -/
theorem RCyc.exists_switch {r : ℕ} (C : HCyc V r) (hr : 3 ≤ r) {p : ℕ} (hp : p < r - 1) :
    ∃ C' : HCyc V r, C'.edges =
      insert (C.sX p) (insert (C.sY p) ((C.edges.erase C.tE).erase (C.pe p))) := by
  set w : ℕ → V := fun m => if m ≤ p then C.v (p - m) else if m < r then C.v m else C.v p
    with hw_def
  have hw1 : ∀ m ≤ p, w m = C.v (p - m) := fun m hm => by simp [hw_def, hm]
  have hw2 : ∀ m, p < m → m < r → w m = C.v m := fun m h1 h2 => by
    simp [hw_def, show ¬ m ≤ p by omega, h2]
  have hw3 : w r = C.v p := by simp [hw_def, show ¬ r ≤ p by omega]
  have hw : ∀ i j, i < r → j < r → w i = w j → i = j := by
    intro i j hi hj h
    simp only [hw_def] at h
    split_ifs at h <;> first | omega | (have := C.v_inj _ _ (by omega) (by omega) h; omega)
  have hwr : w r = w 0 := by rw [hw3, hw1 0 (Nat.zero_le _), Nat.sub_zero]
  have hadj : ∀ m < r, ((fun _ : ℕ => (⊤ : SimpleGraph V)) (id m)).Adj (w m) (w (m + 1)) := by
    intro m hm
    refine (top_adj _ _).mpr fun h => ?_
    rcases (by omega : m + 1 < r ∨ m + 1 = r) with h1 | h1
    · exact absurd (hw m (m + 1) hm h1 h) (by omega)
    · rw [h1, hwr] at h
      exact absurd (hw m 0 hm (by omega) h) (by omega)
  obtain ⟨C', hC', -⟩ := RCyc.exists_ofFn (G := fun _ : ℕ => (⊤ : SimpleGraph V)) (by omega) w id
    hw (fun _ _ _ _ h => h) hwr hadj
  refine ⟨C', ?_⟩
  have hpe : ∀ m < r, C'.pe m = s(w m, w (m + 1)) := by
    intro m hm
    rw [RCyc.pe, hC' m hm]
    rcases (by omega : m + 1 < r ∨ m + 1 = r) with h1 | h1
    · rw [hC' _ h1]
    · rw [h1, C'.v_r, hC' 0 (by omega), hwr]
  ext e
  rw [RCyc.edges, mem_image, mem_insert, mem_insert, C.mem_S hr hp]
  simp only [mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [hpe m hm]
    rcases (by omega : m < p ∨ m = p ∨ (p < m ∧ m < r - 1) ∨ m = r - 1) with h | rfl | h | rfl
    · refine Or.inr (Or.inr ⟨p - m - 1, by omega, by omega, ?_⟩)
      rw [hw1 m (by omega), hw1 (m + 1) (by omega), RCyc.pe, show p - m - 1 + 1 = p - m by omega,
        show p - (m + 1) = p - m - 1 by omega, Sym2.eq_swap]
    · refine Or.inr (Or.inl ?_)
      rw [hw1 m le_rfl, Nat.sub_self, hw2 (m + 1) (by omega) (by omega)]
      rfl
    · refine Or.inr (Or.inr ⟨m, h.2, by omega, ?_⟩)
      rw [hw2 m h.1 (by omega), hw2 (m + 1) (by omega) (by omega)]
      rfl
    · refine Or.inl ?_
      rw [hw2 (r - 1) (by omega) (by omega), show r - 1 + 1 = r by omega, hw3]
      rfl
  · rintro (rfl | rfl | ⟨j, hj, hjp, rfl⟩)
    · refine ⟨r - 1, by omega, ?_⟩
      rw [hpe _ (by omega), hw2 (r - 1) (by omega) (by omega), show r - 1 + 1 = r by omega, hw3]
      rfl
    · refine ⟨p, by omega, ?_⟩
      rw [hpe p (by omega), hw1 p le_rfl, Nat.sub_self, hw2 (p + 1) (by omega) (by omega)]
      rfl
    · rcases (by omega : j < p ∨ p < j) with h | h
      · refine ⟨p - 1 - j, by omega, ?_⟩
        rw [hpe _ (by omega), hw1 _ (by omega), hw1 _ (by omega),
          show p - (p - 1 - j) = j + 1 by omega, show p - (p - 1 - j + 1) = j by omega, RCyc.pe,
          Sym2.eq_swap]
      · refine ⟨j, by omega, ?_⟩
        rw [hpe j (by omega), hw2 j h (by omega), hw2 (j + 1) (by omega) (by omega)]
        rfl

/-- The properties of a switch of `t` and `q` on a Hamiltonian cycle with edge set `E`,
producing the edges `Z, D` (in either order, `{Z, D} = {X_q, Y_q}`). -/
structure IsSwitch [Fintype V] (r : ℕ) (E : Finset (Sym2 V)) (t q Z D : Sym2 V) : Prop where
  /-- The switched cycle is Hamiltonian, with edge set `(E \ {t, q}) ∪ {Z, D}`. -/
  ham : ∃ C : HCyc V r, C.edges = insert Z (insert D ((E.erase t).erase q))
  ne : Z ≠ D
  Z_nd : ¬ Z.IsDiag
  D_nd : ¬ D.IsDiag
  /-- **Eq. (2)**: `s_b(X_q) + s_b(Y_q) = s_b(t) + s_b(q)`. -/
  deg : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], sdeg H Z + sdeg H D = sdeg H t + sdeg H q
  /-- Either `X_q, Y_q ∉ E(C)`, or `t, q` have a common end and `{X_q, Y_q} = {t, q}`. -/
  common : (Z ∉ E ∧ D ∉ E) ∨ (Z = t ∧ D = q) ∨ (Z = q ∧ D = t)

namespace IsSwitch

variable [Fintype V] {r : ℕ} {E : Finset (Sym2 V)} {t q Z D : Sym2 V}

theorem symm (h : IsSwitch r E t q Z D) : IsSwitch r E t q D Z where
  ham := by
    obtain ⟨C, hC⟩ := h.ham
    exact ⟨C, by rw [hC, insert_comm]⟩
  ne := h.ne.symm
  Z_nd := h.D_nd
  D_nd := h.Z_nd
  deg H _ := by rw [Nat.add_comm]; exact h.deg H
  common := by
    rcases h.common with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)

theorem Z_not_mem (h : IsSwitch r E t q Z D) : Z ∉ (E.erase t).erase q := by
  rcases h.common with ⟨h1, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact fun hm => h1 (mem_of_mem_erase (mem_of_mem_erase hm))
  · exact fun hm => ne_of_mem_erase (mem_of_mem_erase hm) rfl
  · exact fun hm => ne_of_mem_erase hm rfl

theorem D_not_mem (h : IsSwitch r E t q Z D) : D ∉ (E.erase t).erase q := h.symm.Z_not_mem

end IsSwitch

/-- The switch of `t` and `q = v_p v_{p+1}` (`p < r - 1`) has the properties `IsSwitch` with
`(Z, D) = (X_q, Y_q)`. -/
theorem RCyc.isSwitch [Fintype V] {r : ℕ} (C : HCyc V r) (hr : 3 ≤ r) {p : ℕ}
    (hp : p < r - 1) : IsSwitch r C.edges C.tE (C.pe p) (C.sX p) (C.sY p) where
  ham := C.exists_switch hr hp
  ne := by
    intro h
    rw [RCyc.sX, RCyc.sY, Sym2.eq_iff, C.v_eq_iff_lt (by omega) (by omega),
      C.v_eq_iff_lt (by omega) (by omega), C.v_eq_iff_lt (by omega) (by omega),
      C.v_eq_iff_lt (by omega) (by omega)] at h
    omega
  Z_nd := by
    rw [RCyc.sX, Sym2.mk_isDiag_iff]
    exact fun h => absurd (C.v_inj _ _ (by omega) (by omega) h) (by omega)
  D_nd := by
    rw [RCyc.sY, Sym2.mk_isDiag_iff]
    exact fun h => absurd (C.v_inj _ _ (by omega) (by omega) h) (by omega)
  deg H _ := by
    simp only [RCyc.sX, RCyc.sY, RCyc.tE, RCyc.pe, sdeg_mk]
    rw [show r - 1 + 1 = r by omega, C.v_r]
    omega
  common := by
    rcases (by omega : p = 0 ∨ p = r - 2 ∨ (0 < p ∧ p < r - 2)) with rfl | rfl | ⟨h1, h2⟩
    · refine Or.inr (Or.inl ⟨?_, rfl⟩)
      rw [RCyc.sX, RCyc.tE, RCyc.pe, show r - 1 + 1 = r by omega, C.v_r]
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rw [RCyc.sX, RCyc.pe, show r - 2 + 1 = r - 1 by omega, Sym2.eq_swap]
      · rw [RCyc.sY, RCyc.tE, RCyc.pe, show r - 2 + 1 = r - 1 by omega,
          show r - 1 + 1 = r by omega, C.v_r, Sym2.eq_swap]
    · refine Or.inl ⟨fun h => ?_, fun h => ?_⟩
      · have := C.mk_mem_edges (i := r - 1) (j := p) hr (by omega) (by omega) h
        omega
      · have := C.mk_mem_edges (i := 0) (j := p + 1) hr (by omega) (by omega) h
        omega

end Switch

/-- **Eq. (3)**: `∑_{q ∈ E(C) \ {t}} (χ_b(X_q) + χ_b(Y_q)) = s_b(t)`, where `q = v_p v_{p+1}`
runs over `p < r - 1`. -/
theorem RCyc.count_switch [Fintype V] {r : ℕ} (C : HCyc V r) (hV : Fintype.card V = r)
    (hr : 3 ≤ r) (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ p ∈ range (r - 1), (chi H (C.sX p) + chi H (C.sY p)) = sdeg H C.tE := by
  classical
  have e1 : ∑ p ∈ range (r - 1), chi H (C.sX p) = H.degree (C.v (r - 1)) := by
    rw [← sum_chi_eq_degree H _ (C.image_eq_erase hV (k := r - 1) (by omega) (fun i => i)
      (fun i hi => ⟨(by omega : i < r), (by omega : i ≠ r - 1)⟩) (fun _ _ _ _ h => h)),
      sum_image]
    · rfl
    · intro i hi j hj h
      exact C.v_inj i j (by have := mem_range.mp hi; omega) (by have := mem_range.mp hj; omega) h
  have e2 : ∑ p ∈ range (r - 1), chi H (C.sY p) = H.degree (C.v 0) := by
    rw [← sum_chi_eq_degree H _ (C.image_eq_erase hV (k := 0) (by omega) (fun i => i + 1)
      (fun i hi => ⟨(by omega : i + 1 < r), (by omega : i + 1 ≠ 0)⟩)
      (fun _ _ _ _ h => Nat.succ_injective h)), sum_image]
    · rfl
    · intro i hi j hj h
      have := C.v_inj (i + 1) (j + 1) (by have := mem_range.mp hi; omega)
        (by have := mem_range.mp hj; omega) h
      omega
  rw [sum_add_distrib, e1, e2, RCyc.tE, RCyc.pe, show r - 1 + 1 = r by omega, C.v_r, sdeg_mk]

end Papers.arxiv_2612_38343

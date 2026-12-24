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
public import Papers.arxiv_2612_38343.Triple
public import Papers.arxiv_2612_38343.Cor21
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Section 3, proof of Theorem 3.1: triples on cycle sequences and Claim 3.1

The proof of Theorem 3.1 runs by contradiction under the standing hypotheses `Hyp G n`
(`|V| = n ≥ 3`, `σ₂(Gᵢ) ≥ n` for every colour, and no rainbow Hamiltonian cycle `RHam G n`).

A triple `(R, t, Q)` on a Hamiltonian cycle `C` together with its fixed ordering, colour `i` and
bijection `φ` (Definition 3.1) is encoded as a `Tri G n`: `C` is an `HCyc` whose fixed edge
`C.tE` is `t`, the ordering is `o 0, …, o (m - 1)` and `Q = (E(C) \ {t}) \ R`. Bijectivity of
`φ : E(C) \ {t} → [n] \ {i}` is replaced by injectivity together with `φ(e) ≠ i`, which is all
the proof uses (and which is equivalent by counting, since `|E(C) \ {t}| = n - 1`).

* `exists_tri`: the first paragraph of the proof (a rainbow Hamiltonian path `P` from
  Corollary 2.1, `C = P + t`, and a triple with `|R| = 1`).
* `claim_3_1`: **Claim 3.1** (the triple maximising `s_a(t)` among triples with `|R| = 1` is
  good).
-/

public section

namespace Papers.arxiv_2612_38343

open SimpleGraph Finset

variable {V ι : Type*} [DecidableEq V]

/-- `G` has a rainbow Hamiltonian cycle (as a cycle sequence `C` of the complete graph with an
injective colouring `ψ` of `E(C)` such that `ψ(e) ∈ col(e)`). -/
@[expose] def RHam (G : ι → SimpleGraph V) (n : ℕ) : Prop :=
  ∃ (C : HCyc V n) (ψ : Sym2 V → ι), Set.InjOn ψ ↑C.edges ∧
    ∀ e ∈ C.edges, e ∈ (G (ψ e)).edgeSet

/-- The standing hypotheses of the proof of Theorem 3.1 (including the hypothesis, to be
contradicted, that there is no rainbow Hamiltonian cycle). -/
structure Hyp [Fintype V] (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj] (n : ℕ) :
    Prop where
  card_V : Fintype.card V = n
  three : 3 ≤ n
  ore : ∀ c x y, x ≠ y → ¬ (G c).Adj x y → n ≤ (G c).degree x + (G c).degree y
  noRH : ¬ RHam G n

/-- A triple `(R, t, Q)` on the Hamiltonian cycle `C` (Definition 3.1), with `t = C.tE`, the
ordering `e₁, …, e_m` of `R` given by `o 0, …, o (m - 1)`, the missing colour `i` and the
colouring `φ` of `E(C) \ {t}`. -/
structure Tri (G : ι → SimpleGraph V) (n : ℕ) where
  /-- The Hamiltonian cycle; `t = C.tE`. -/
  C : HCyc V n
  /-- `m = |R|`. -/
  m : ℕ
  /-- The ordering of `R`. -/
  o : ℕ → Sym2 V
  /-- The colour not used by `φ`. -/
  i : ι
  /-- The colouring of `E(C) \ {t}`. -/
  φ : Sym2 V → ι
  m_pos : 0 < m
  o_inj : ∀ j k, j < m → k < m → o j = o k → j = k
  o_mem : ∀ j < m, o j ∈ C.edges.erase C.tE
  inj : Set.InjOn φ ↑(C.edges.erase C.tE)
  ne_i : ∀ e ∈ C.edges.erase C.tE, φ e ≠ i
  /-- Condition (i) of Definition 3.1. -/
  col : ∀ e ∈ C.edges.erase C.tE, e ∈ (G (φ e)).edgeSet
  /-- Condition (ii) of Definition 3.1. -/
  chain : Chain G φ m o

section Helpers

variable {G : ι → SimpleGraph V} {n : ℕ}

theorem upd_injOn {S0 : Finset (Sym2 V)} {ψ : Sym2 V → ι} {Z : Sym2 V} {c : ι}
    (hinj : Set.InjOn ψ ↑S0) (hc : ∀ e ∈ S0, ψ e ≠ c) :
    Set.InjOn (Function.update ψ Z c) ↑(insert Z S0) := by
  intro e₁ he₁ e₂ he₂ h
  have h₁ := mem_insert.mp (mem_coe.mp he₁)
  have h₂ := mem_insert.mp (mem_coe.mp he₂)
  by_cases k₁ : e₁ = Z <;> by_cases k₂ : e₂ = Z
  · rw [k₁, k₂]
  · rw [k₁, Function.update_self, Function.update_of_ne k₂] at h
    exact absurd h.symm (hc e₂ (h₂.resolve_left k₂))
  · rw [k₂, Function.update_self, Function.update_of_ne k₁] at h
    exact absurd h (hc e₁ (h₁.resolve_left k₁))
  · rw [Function.update_of_ne k₁, Function.update_of_ne k₂] at h
    exact hinj (h₁.resolve_left k₁) (h₂.resolve_left k₂) h

theorem upd_ne {S0 : Finset (Sym2 V)} {ψ : Sym2 V → ι} {Z : Sym2 V} {c d : ι}
    (hd : ∀ e ∈ S0, ψ e ≠ d) (hcd : c ≠ d) : ∀ e ∈ insert Z S0, Function.update ψ Z c e ≠ d := by
  intro e he
  by_cases k : e = Z
  · rw [k, Function.update_self]
    exact hcd
  · rw [Function.update_of_ne k]
    exact hd e ((mem_insert.mp he).resolve_left k)

theorem upd_col {S0 : Finset (Sym2 V)} {ψ : Sym2 V → ι} {Z : Sym2 V} {c : ι}
    (hcol : ∀ e ∈ S0, e ∈ (G (ψ e)).edgeSet) (hZ : Z ∈ (G c).edgeSet) :
    ∀ e ∈ insert Z S0, e ∈ (G (Function.update ψ Z c e)).edgeSet := by
  intro e he
  by_cases k : e = Z
  · rw [k, Function.update_self]
    exact hZ
  · rw [Function.update_of_ne k]
    exact hcol e ((mem_insert.mp he).resolve_left k)

/-- Colouring the remaining edge `D` of a Hamiltonian cycle with an unused colour `c ∈ col(D)`
gives a rainbow Hamiltonian cycle. -/
theorem rham_of (C : HCyc V n) {D : Sym2 V} (hD : D ∈ C.edges) {ψ : Sym2 V → ι} {c : ι}
    (hinj : Set.InjOn ψ ↑(C.edges.erase D)) (hc : ∀ e ∈ C.edges.erase D, ψ e ≠ c)
    (hcol : ∀ e ∈ C.edges.erase D, e ∈ (G (ψ e)).edgeSet) (hDc : D ∈ (G c).edgeSet) :
    RHam G n := by
  have hE : insert D (C.edges.erase D) = C.edges := insert_erase hD
  refine ⟨C, Function.update ψ D c, ?_, ?_⟩
  · rw [← hE]
    exact upd_injOn hinj hc
  · rw [← hE]
    exact upd_col hcol hDc

/-- The switch, as a Hamiltonian cycle containing `D` with `E(C') \ {D} = (E \ {t, q}) ∪ {Z}`. -/
theorem switch_erase [Fintype V] {E : Finset (Sym2 V)} {t q Z D : Sym2 V}
    (sw : IsSwitch n E t q Z D) :
    ∃ C' : HCyc V n, D ∈ C'.edges ∧ C'.edges.erase D = insert Z ((E.erase t).erase q) := by
  obtain ⟨C', hC'⟩ := sw.ham
  refine ⟨C', by rw [hC']; exact mem_insert_of_mem (mem_insert_self _ _), ?_⟩
  rw [hC', erase_insert_of_ne sw.ne, erase_insert sw.D_not_mem]

/-- If `E \ {t, q}` has an injective colouring avoiding `c ≠ d`, `Z ∈ E(G_c)` and
`D ∈ E(G_d)`, then the switch gives a rainbow Hamiltonian cycle. -/
theorem rh_switch [Fintype V] {E : Finset (Sym2 V)} {t q Z D : Sym2 V}
    (sw : IsSwitch n E t q Z D) {ψ : Sym2 V → ι} {c d : ι} (hcd : c ≠ d)
    (hinj : Set.InjOn ψ ↑((E.erase t).erase q)) (hc : ∀ e ∈ (E.erase t).erase q, ψ e ≠ c ∧ ψ e ≠ d)
    (hcol : ∀ e ∈ (E.erase t).erase q, e ∈ (G (ψ e)).edgeSet) (hZ : Z ∈ (G c).edgeSet)
    (hD : D ∈ (G d).edgeSet) : RHam G n := by
  obtain ⟨C', hD', hE⟩ := switch_erase sw
  refine rham_of C' hD' (ψ := Function.update ψ Z c) (c := d) ?_ ?_ ?_ hD <;> rw [hE]
  · exact upd_injOn hinj fun e he => (hc e he).1
  · exact upd_ne (fun e he => (hc e he).2) hcd
  · exact upd_col hcol hZ

omit [DecidableEq V] in
theorem chi_cases (H : SimpleGraph V) [DecidableRel H.Adj] (e : Sym2 V) :
    (e ∈ H.edgeSet ∧ chi H e = 1) ∨ (e ∉ H.edgeSet ∧ chi H e = 0) := by
  by_cases h : e ∈ H.edgeSet
  · exact Or.inl ⟨h, by simp [chi, h]⟩
  · exact Or.inr ⟨h, by simp [chi, h]⟩

/-- Pigeonhole: if `k` values in `{0, 1, 2}` sum to more than `k`, one of them is `2`. -/
theorem exists_eq_two {k : ℕ} (f : ℕ → ℕ) (hf : ∀ p < k, f p ≤ 2)
    (hs : k < ∑ p ∈ range k, f p) : ∃ p < k, f p = 2 := by
  by_contra h
  push Not at h
  have hle : ∑ p ∈ range k, f p ≤ ∑ p ∈ range k, 1 := sum_le_sum fun p hp => by
    have h1 := hf p (mem_range.mp hp)
    have h2 := h p (mem_range.mp hp)
    omega
  rw [sum_const, card_range, smul_eq_mul, mul_one] at hle
  omega

/-- A map `g` on `[0, k)` factors through a map `f` that is injective on `[0, k)`. -/
theorem exists_lift {α β : Type*} (f : ℕ → α) (g : ℕ → β) {k : ℕ}
    (hf : ∀ i j, i < k → j < k → f i = f j → i = j) : ∃ φ : α → β, ∀ m < k, φ (f m) = g m := by
  refine ⟨fun x => g (Function.invFunOn f (Set.Iio k) x), fun m hm => ?_⟩
  have hex : ∃ a ∈ Set.Iio k, f a = f m := ⟨m, hm, rfl⟩
  dsimp only
  rw [hf _ m (Function.invFunOn_mem hex) hm (Function.invFunOn_eq hex)]

end Helpers

namespace Tri

variable {G : ι → SimpleGraph V} {n : ℕ} (T : Tri G n)

theorem n_pos (T : Tri G n) : 0 < n := by
  obtain ⟨m, hm, -⟩ := T.C.mem_edges.mp (mem_of_mem_erase (T.o_mem 0 T.m_pos))
  omega

theorem tE_mem : T.C.tE ∈ T.C.edges := T.C.tE_mem T.n_pos

theorem tE_nd : ¬ T.C.tE.IsDiag := T.C.pe_not_diag _

theorem nd {e : Sym2 V} (he : e ∈ T.C.edges.erase T.C.tE) : ¬ e.IsDiag := by
  obtain ⟨m, -, rfl⟩ := T.C.mem_edges.mp (mem_of_mem_erase he)
  exact T.C.pe_not_diag m

/-- Build a triple on a Hamiltonian cycle `C` with prescribed `t = D ∈ E(C)` (after a
rotation of the cycle sequence). -/
theorem build (C : HCyc V n) (hn : 3 ≤ n) {D : Sym2 V} (hD : D ∈ C.edges) (φ : Sym2 V → ι)
    (i : ι) (hinj : Set.InjOn φ ↑(C.edges.erase D)) (hi : ∀ e ∈ C.edges.erase D, φ e ≠ i)
    (hcol : ∀ e ∈ C.edges.erase D, e ∈ (G (φ e)).edgeSet) {m : ℕ} {o : ℕ → Sym2 V}
    (hm : 0 < m) (ho : ∀ j < m, o j ∈ C.edges.erase D)
    (hoinj : ∀ j k, j < m → k < m → o j = o k → j = k) (hch : Chain G φ m o) :
    ∃ T : Tri G n, T.C.tE = D ∧ T.C.edges = C.edges ∧ T.φ = φ ∧ T.i = i ∧ T.m = m ∧
      T.o = o := by
  obtain ⟨C', hE, ht⟩ := C.exists_rot hn hD
  have hS : C'.edges.erase C'.tE = C.edges.erase D := by rw [hE, ht]
  refine ⟨Tri.mk C' m o i φ hm hoinj (by rw [hS]; exact ho) (by rw [hS]; exact hinj)
    (by rw [hS]; exact hi) (by rw [hS]; exact hcol) hch, ht, hE, rfl, rfl, rfl, rfl⟩

/-- A triple on the switched cycle: `t' = D`, `φ' = φ` on `E(C) \ {t, q}`, `φ'(Z) = i` and the
new missing colour is `φ(q)`. -/
theorem switch [Fintype V] (hn : 3 ≤ n) {q Z D : Sym2 V}
    (sw : IsSwitch n T.C.edges T.C.tE q Z D) (hq : q ∈ T.C.edges.erase T.C.tE)
    (hZ : Z ∈ (G T.i).edgeSet) {m : ℕ} {o : ℕ → Sym2 V} (hm : 0 < m)
    (ho : ∀ j < m, o j ∈ insert Z ((T.C.edges.erase T.C.tE).erase q))
    (hoinj : ∀ j k, j < m → k < m → o j = o k → j = k)
    (hch : Chain G (Function.update T.φ Z T.i) m o) :
    ∃ T' : Tri G n, T'.C.tE = D ∧
      T'.C.edges.erase T'.C.tE = insert Z ((T.C.edges.erase T.C.tE).erase q) ∧
      T'.φ = Function.update T.φ Z T.i ∧ T'.i = T.φ q ∧ T'.m = m ∧ T'.o = o := by
  obtain ⟨C', hD', hE⟩ := switch_erase sw
  have hS0 : ∀ e ∈ (T.C.edges.erase T.C.tE).erase q, e ∈ T.C.edges.erase T.C.tE :=
    fun e he => mem_of_mem_erase he
  have hne : ∀ e ∈ (T.C.edges.erase T.C.tE).erase q, T.φ e ≠ T.i ∧ T.φ e ≠ T.φ q :=
    fun e he => ⟨T.ne_i e (hS0 e he), fun h => ne_of_mem_erase he (T.inj (hS0 e he) hq h)⟩
  obtain ⟨T', h1, h2, h3, h4, h5, h6⟩ := build C' hn hD' (Function.update T.φ Z T.i) (T.φ q)
    (by rw [hE]; exact upd_injOn (T.inj.mono (coe_subset.mpr (erase_subset _ _)))
          fun e he => (hne e he).1)
    (by rw [hE]; exact upd_ne (fun e he => (hne e he).2) (T.ne_i q hq).symm)
    (by rw [hE]; exact upd_col (fun e he => T.col e (hS0 e he)) hZ)
    hm (by rw [hE]; exact ho) hoinj hch
  exact ⟨T', h1, by rw [h1, h2, hE], h3, h4, h5, h6⟩

/-- If `i ∈ col(t)`, the cycle is rainbow. -/
theorem rh_direct (h : T.C.tE ∈ (G T.i).edgeSet) : RHam G n :=
  rham_of T.C T.tE_mem T.inj T.ne_i T.col h

/-- If `i ∈ col(q)` and `φ(q) ∈ col(t)`, recolouring `q` by `i` and `t` by `φ(q)` gives a
rainbow Hamiltonian cycle. -/
theorem rh_swap {q : Sym2 V} (hq : q ∈ T.C.edges.erase T.C.tE) (hiq : q ∈ (G T.i).edgeSet)
    (htq : T.C.tE ∈ (G (T.φ q)).edgeSet) : RHam G n := by
  have hE : insert q ((T.C.edges.erase T.C.tE).erase q) = T.C.edges.erase T.C.tE :=
    insert_erase hq
  refine rham_of T.C T.tE_mem (ψ := Function.update T.φ q T.i) (c := T.φ q) ?_ ?_ ?_ htq <;>
    rw [← hE]
  · exact upd_injOn (T.inj.mono (coe_subset.mpr (erase_subset _ _)))
      fun e he => T.ne_i e (mem_of_mem_erase he)
  · exact upd_ne (fun e he h => ne_of_mem_erase he (T.inj (mem_of_mem_erase he) hq h))
      (T.ne_i q hq).symm
  · exact upd_col (fun e he => T.col e (mem_of_mem_erase he)) hiq

variable [Fintype V] [∀ c, DecidableRel (G c).Adj]

theorem i_not_t (hG : Hyp G n) : T.C.tE ∉ (G T.i).edgeSet := fun h => hG.noRH (T.rh_direct h)

theorem si_t (hG : Hyp G n) : n ≤ sdeg (G T.i) T.C.tE :=
  le_sdeg (hG.ore _) T.tE_nd (T.i_not_t hG)

end Tri

section Claims

variable [Fintype V] {G : ι → SimpleGraph V} [∀ c, DecidableRel (G c).Adj] {n : ℕ}

theorem col_of_lt (hG : Hyp G n) {c : ι} {e : Sym2 V} (he : ¬ e.IsDiag)
    (h : sdeg (G c) e < n) : e ∈ (G c).edgeSet := by
  by_contra hc
  exact absurd (le_sdeg (hG.ore c) he hc) (by omega)

omit [DecidableEq V] in
theorem sdeg_le (H : SimpleGraph V) [DecidableRel H.Adj] (e : Sym2 V) :
    sdeg H e ≤ 2 * Fintype.card V := by
  induction e using Sym2.ind with
  | mk x y =>
    rw [sdeg_mk]
    have := H.degree_lt_card_verts x
    have := H.degree_lt_card_verts y
    omega

omit [∀ c, DecidableRel (G c).Adj] in
/-- The first paragraph of the proof of Theorem 3.1: Corollary 2.1 gives a rainbow Hamiltonian
path `P`; with `t` joining its ends, `C = P + t` carries a triple with `|R| = 1`. -/
theorem exists_tri [Fintype ι] (hn : 3 ≤ n) (hV : Fintype.card V = n)
    (hι : Fintype.card ι = n) (P : RPath G n) : ∃ T : Tri G n, T.m = 1 := by
  classical
  set w : ℕ → V := fun m => if m < n then P.v m else P.v 0 with hw_def
  have hw1 : ∀ m < n, w m = P.v m := fun m hm => by simp [hw_def, hm]
  have hwn : w n = w 0 := by rw [hw1 0 (by omega)]; simp [hw_def]
  have hw : ∀ i j, i < n → j < n → w i = w j → i = j := fun i j hi hj h => by
    rw [hw1 i hi, hw1 j hj] at h
    exact P.v_inj i j hi hj h
  obtain ⟨C, hC, -⟩ := RCyc.exists_ofFn (G := fun _ : ℕ => (⊤ : SimpleGraph V)) (by omega) w id
    hw (fun _ _ _ _ h => h) hwn fun m hm => (top_adj _ _).mpr fun h => by
      rcases (by omega : m + 1 < n ∨ m + 1 = n) with h1 | h1
      · exact absurd (hw m (m + 1) hm h1 h) (by omega)
      · rw [h1, hwn] at h
        exact absurd (hw m 0 hm (by omega) h) (by omega)
  have hpe : ∀ m < n - 1, C.pe m = s(P.v m, P.v (m + 1)) := fun m hm => by
    rw [RCyc.pe, hC m (by omega), hC (m + 1) (by omega), hw1 m (by omega), hw1 (m + 1) (by omega)]
  obtain ⟨φ, hφ⟩ := exists_lift C.pe P.a (k := n - 1)
    fun i j hi hj h => C.pe_inj hn (by omega) (by omega) h
  have hcard : ((range (n - 1)).image P.a).card < (univ : Finset ι).card := by
    have := card_image_le (s := range (n - 1)) (f := P.a)
    rw [card_range] at this
    rw [card_univ, hι]
    omega
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hi' : ∀ m < n - 1, P.a m ≠ i := fun m hm h =>
    hi (mem_image.mpr ⟨m, mem_range.mpr hm, h⟩)
  have hS := fun e => C.mem_erase_tE (e := e) hn
  obtain ⟨T, -, -, -, -, hm, -⟩ := Tri.build C hn (C.tE_mem (by omega)) φ i
    (fun e₁ he₁ e₂ he₂ h => by
      obtain ⟨m₁, hm₁, rfl⟩ := (hS e₁).mp he₁
      obtain ⟨m₂, hm₂, rfl⟩ := (hS e₂).mp he₂
      rw [hφ m₁ hm₁, hφ m₂ hm₂] at h
      rw [P.a_inj m₁ m₂ (by omega) (by omega) h])
    (fun e he => by
      obtain ⟨m, hm, rfl⟩ := (hS e).mp he
      rw [hφ m hm]
      exact hi' m hm)
    (fun e he => by
      obtain ⟨m, hm, rfl⟩ := (hS e).mp he
      rw [hφ m hm, hpe m hm, mem_edgeSet]
      exact P.adj m (by omega))
    (m := 1) (o := fun _ => C.pe 0) one_pos (fun _ _ => (hS _).mpr ⟨0, by omega, rfl⟩)
    (fun _ _ _ _ _ => by omega) (chain_one _ _ _)
  exact ⟨T, hm⟩

/-- In Claim 3.1: by the maximality of `s_a(t)`, `s_{φ(q)}(t) ≤ s_a(t) < n` and hence
`φ(q) ∈ col(t)` for each `q ∈ E(P)`. -/
theorem claim31_colt (hG : Hyp G n) (T : Tri G n)
    (hmax : ∀ T' : Tri G n, T'.m = 1 →
      sdeg (G (T'.φ (T'.o 0))) T'.C.tE ≤ sdeg (G (T.φ (T.o 0))) T.C.tE)
    (hlt : sdeg (G (T.φ (T.o 0))) T.C.tE < n) {q : Sym2 V}
    (hq : q ∈ T.C.edges.erase T.C.tE) : T.C.tE ∈ (G (T.φ q)).edgeSet := by
  obtain ⟨T', ht', -, hφ', -, hm', ho'⟩ := Tri.build T.C hG.three T.tE_mem T.φ T.i T.inj
    T.ne_i T.col (m := 1) (o := fun _ => q) one_pos (fun _ _ => hq) (fun _ _ _ _ _ => by omega)
    (chain_one _ _ _)
  have ha : T'.φ (T'.o 0) = T.φ q := by rw [hφ', ho']
  have := hmax T' hm'
  rw [ha, ht'] at this
  exact col_of_lt hG T.tE_nd (by omega)

/-- In Claim 3.1: by Eq. (3) and `s_i(t) ≥ n > n - 1 = |E(P)|`, some `q ∈ E(P)` has
`i ∈ col(X_q) ∩ col(Y_q)`. -/
theorem claim31_pair (hG : Hyp G n) (T : Tri G n) :
    ∃ p < n - 1, T.C.sX p ∈ (G T.i).edgeSet ∧ T.C.sY p ∈ (G T.i).edgeSet := by
  have hsum := T.C.count_switch hG.card_V hG.three (G T.i)
  have hsi := T.si_t hG
  have h3 := hG.three
  obtain ⟨p, hp, h2⟩ := exists_eq_two (k := n - 1)
    (fun p => chi (G T.i) (T.C.sX p) + chi (G T.i) (T.C.sY p))
    (fun p _ => by
      rcases chi_cases (G T.i) (T.C.sX p) with ⟨-, h1⟩ | ⟨-, h1⟩ <;>
        rcases chi_cases (G T.i) (T.C.sY p) with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega)
    (by rw [hsum]; omega)
  refine ⟨p, hp, ?_⟩
  rcases chi_cases (G T.i) (T.C.sX p) with ⟨hX, h1⟩ | ⟨-, h1⟩ <;>
    rcases chi_cases (G T.i) (T.C.sY p) with ⟨hY, h3⟩ | ⟨-, h3⟩
  · exact ⟨hX, hY⟩
  all_goals omega

/-- In Claim 3.1: the switch of `t` and `q` (with `i ∈ col(X_q) ∩ col(Y_q)`, `i ∉ col(q)`)
yields a triple with `|R| = 1` and `s_i(Y_q) ≥ n > s_a(t)` (after possibly interchanging
`X_q, Y_q`), contradicting the maximality of `s_a(t)`. -/
theorem claim31_switch (hG : Hyp G n) (T : Tri G n)
    (hmax : ∀ T' : Tri G n, T'.m = 1 →
      sdeg (G (T'.φ (T'.o 0))) T'.C.tE ≤ sdeg (G (T.φ (T.o 0))) T.C.tE)
    (hlt : sdeg (G (T.φ (T.o 0))) T.C.tE < n) {p : ℕ} (hp : p < n - 1)
    (hX : T.C.sX p ∈ (G T.i).edgeSet) (hY : T.C.sY p ∈ (G T.i).edgeSet)
    (hiq : T.C.pe p ∉ (G T.i).edgeSet) : False := by
  have hq : T.C.pe p ∈ T.C.edges.erase T.C.tE := (T.C.mem_erase_tE hG.three).mpr ⟨p, hp, rfl⟩
  have sw := T.C.isSwitch hG.three hp
  have hsq : n ≤ sdeg (G T.i) (T.C.pe p) := le_sdeg (hG.ore _) (T.nd hq) hiq
  have hdeg := sw.deg (G T.i)
  have hst := T.si_t hG
  have key : ∀ {Z D : Sym2 V}, IsSwitch n T.C.edges T.C.tE (T.C.pe p) Z D →
      Z ∈ (G T.i).edgeSet → n ≤ sdeg (G T.i) D → False := by
    intro Z D sw' hZ hD
    obtain ⟨T', ht', -, hφ', -, hm', ho'⟩ := T.switch hG.three sw' hq hZ (m := 1)
      (o := fun _ => Z) one_pos (fun _ _ => mem_insert_self _ _) (fun _ _ _ _ _ => by omega)
      (chain_one _ _ _)
    have ha : T'.φ (T'.o 0) = T.i := by simp only [hφ', ho', Function.update_self]
    have := hmax T' hm'
    rw [ha, ht'] at this
    omega
  rcases (by omega : n ≤ sdeg (G T.i) (T.C.sY p) ∨ n ≤ sdeg (G T.i) (T.C.sX p)) with h | h
  · exact key sw hX h
  · exact key sw.symm hY h

/-- **Claim 3.1.** A triple with `|R| = 1` that maximises `s_a(t)` (over all Hamiltonian cycles,
colourings and choices of `e₁`) is good: `s_a(t) ≥ n`. -/
theorem claim_3_1 (hG : Hyp G n) (T : Tri G n)
    (hmax : ∀ T' : Tri G n, T'.m = 1 →
      sdeg (G (T'.φ (T'.o 0))) T'.C.tE ≤ sdeg (G (T.φ (T.o 0))) T.C.tE) :
    n ≤ sdeg (G (T.φ (T.o 0))) T.C.tE := by
  by_contra hlt
  push Not at hlt
  have hiq : ∀ q ∈ T.C.edges.erase T.C.tE, q ∉ (G T.i).edgeSet := fun q hq h =>
    hG.noRH (T.rh_swap hq h (claim31_colt hG T hmax hlt hq))
  obtain ⟨p, hp, hX, hY⟩ := claim31_pair hG T
  exact claim31_switch hG T hmax hlt hp hX hY
    (hiq _ ((T.C.mem_erase_tE hG.three).mpr ⟨p, hp, rfl⟩))

end Claims

end Papers.arxiv_2612_38343

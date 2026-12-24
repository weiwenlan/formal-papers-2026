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
public import Papers.arxiv_2612_38343.Thm31a
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Section 3, proof of Theorem 3.1: Claim 3.2 and the conclusion

Among good triples (`s_a(t) ≥ n`, `a = φ(e₁)`) we take one with `|R|` maximal and then
`|F|` maximal, `F = {q ∈ Q : a ∈ col(q)}` (`Opt`). For `q = v_p v_{p+1} ∈ E(C) \ {t}` let
`B(q) = Σ_{b ∈ {a, i}} (χ_b(X_q) + χ_b(Y_q))` (`Tri.B`).

* `Tri.sum_B`: **Eq. (4)**, `Σ_q B(q) = s_a(t) + s_i(t)`.
* `Tri.claim_3_2`: **Claim 3.2**.
* `Tri.opt_false`: the final paragraph of the proof (two edges `q, r` with `B = 3` give a good
  triple with `|R| + 2` edges).
* `theorem_3_1`: **Theorem 3.1**.
-/

public section

namespace Papers.arxiv_2612_38343

open SimpleGraph Finset

variable {V ι : Type*}

/-- `{e ∈ S : e ∉ {o 0, …, o (m-1)}, e ∈ E(H)}`; for a triple this is `F = {q ∈ Q : a ∈ col(q)}`
with `S = E(C) \ {t}` and `H = G_a`. -/
@[expose] def fset (S : Finset (Sym2 V)) (m : ℕ) (o : ℕ → Sym2 V) (H : SimpleGraph V) :
    Set (Sym2 V) :=
  {e | e ∈ S ∧ (∀ j < m, o j ≠ e) ∧ e ∈ H.edgeSet}

section Aux

theorem fset_finite (S : Finset (Sym2 V)) (m : ℕ) (o : ℕ → Sym2 V) (H : SimpleGraph V) :
    (fset S m o H).Finite :=
  S.finite_toSet.subset fun _ ⟨he, _, _⟩ => he

/-- Replacing `q ∉ F` by a new edge `Z ∈ F'` increases `|F|` (end of Case 1/2 of Claim 3.2). -/
theorem ncard_fset_lt [DecidableEq V] {S : Finset (Sym2 V)} {m : ℕ} {o : ℕ → Sym2 V}
    {H : SimpleGraph V} {q Z : Sym2 V} (hZS : Z ∉ S) (hZo : ∀ j < m, o j ≠ Z)
    (hZ : Z ∈ H.edgeSet) (hq : q ∉ H.edgeSet) :
    (fset S m o H).ncard < (fset (insert Z (S.erase q)) m o H).ncard := by
  have hsub : insert Z (fset S m o H) ⊆ fset (insert Z (S.erase q)) m o H := by
    rintro e (rfl | ⟨heS, heo, heH⟩)
    · exact ⟨mem_insert_self _ _, hZo, hZ⟩
    · refine ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun h => hq ?_, heS⟩), heo, heH⟩
      rw [← h]
      exact heH
  have hZ' : Z ∉ fset S m o H := fun ⟨h, _, _⟩ => hZS h
  have hle := Set.ncard_le_ncard hsub (fset_finite _ _ _ _)
  rw [Set.ncard_insert_of_notMem hZ' (fset_finite _ _ _ _)] at hle
  omega

theorem chi_one {H : SimpleGraph V} [DecidableRel H.Adj] {e : Sym2 V} (h : e ∈ H.edgeSet) :
    chi H e = 1 := by
  simp [chi, h]

theorem chi_zero {H : SimpleGraph V} [DecidableRel H.Adj] {e : Sym2 V} (h : e ∉ H.edgeSet) :
    chi H e = 0 := by
  simp [chi, h]

/-- `B(q) ≥ 3` forces one of `X_q, Y_q` into both `G_a` and `G_i` and the other into at least
one of them (first sentence of the proof of Claim 3.2). -/
theorem orient {H K : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel K.Adj] {X Y : Sym2 V}
    (h : 3 ≤ chi H X + chi H Y + (chi K X + chi K Y)) :
    (X ∈ H.edgeSet ∧ X ∈ K.edgeSet ∧ (Y ∈ H.edgeSet ∨ Y ∈ K.edgeSet)) ∨
      (Y ∈ H.edgeSet ∧ Y ∈ K.edgeSet ∧ (X ∈ H.edgeSet ∨ X ∈ K.edgeSet)) := by
  rcases chi_cases H X with ⟨h1, c1⟩ | ⟨h1, c1⟩ <;>
    rcases chi_cases H Y with ⟨h2, c2⟩ | ⟨h2, c2⟩ <;>
    rcases chi_cases K X with ⟨h3, c3⟩ | ⟨h3, c3⟩ <;>
    rcases chi_cases K Y with ⟨h4, c4⟩ | ⟨h4, c4⟩ <;>
    first | omega | tauto

/-- `k` values in `[0, 3]`, at most one of which equals `3`, sum to at most `2k + 1`. -/
theorem sum_le_of_unique (f : ℕ → ℕ) (k : ℕ) (hf : ∀ p < k, f p ≤ 3)
    (hu : ∀ p₁ p₂, p₁ < k → p₂ < k → 3 ≤ f p₁ → 3 ≤ f p₂ → p₁ = p₂) :
    ∑ p ∈ range k, f p ≤ 2 * k + 1 := by
  by_cases h : ∃ p₀ < k, 3 ≤ f p₀
  · obtain ⟨p₀, hp₀, h3⟩ := h
    have hmem : p₀ ∈ range k := mem_range.mpr hp₀
    rw [← add_sum_erase (range k) f hmem]
    have hle : ∑ p ∈ (range k).erase p₀, f p ≤ ∑ p ∈ (range k).erase p₀, 2 :=
      sum_le_sum fun p hp => by
        obtain ⟨hne, hpk⟩ := mem_erase.mp hp
        have hpk' := mem_range.mp hpk
        by_contra hc
        exact hne (hu p p₀ hpk' hp₀ (by omega) h3)
    rw [sum_const, card_erase_of_mem hmem, card_range, smul_eq_mul] at hle
    have := hf p₀ hp₀
    omega
  · push Not at h
    have hle : ∑ p ∈ range k, f p ≤ ∑ p ∈ range k, 2 := sum_le_sum fun p hp => by
      have := h p (mem_range.mp hp)
      omega
    rw [sum_const, card_range, smul_eq_mul] at hle
    omega

end Aux

section Defs

variable [DecidableEq V] [Fintype V] {G : ι → SimpleGraph V} [∀ c, DecidableRel (G c).Adj]
  {n : ℕ}

/-- `F = {q ∈ Q : a ∈ col(q)}` with `a = φ(e₁)`. -/
@[expose] def Tri.F (T : Tri G n) : Set (Sym2 V) :=
  fset (T.C.edges.erase T.C.tE) T.m T.o (G (T.φ (T.o 0)))

/-- The triple is *good*: `s_a(t) ≥ n` with `a = φ(e₁)`. -/
@[expose] def Tri.Good (T : Tri G n) : Prop := n ≤ sdeg (G (T.φ (T.o 0))) T.C.tE

/-- `B(q) = Σ_{b ∈ {a, i}} (χ_b(X_q) + χ_b(Y_q))` for `q = v_p v_{p+1}`. -/
@[expose] def Tri.B (T : Tri G n) (p : ℕ) : ℕ :=
  chi (G (T.φ (T.o 0))) (T.C.sX p) + chi (G (T.φ (T.o 0))) (T.C.sY p) +
    (chi (G T.i) (T.C.sX p) + chi (G T.i) (T.C.sY p))

/-- The choice made after Claim 3.1: a good triple with `|R|` maximal and, subject to this,
`|F|` maximal (over all Hamiltonian cycles, triples, orderings and bijections). -/
structure Opt (T : Tri G n) : Prop where
  good : T.Good
  max_m : ∀ T' : Tri G n, T'.Good → T'.m ≤ T.m
  max_F : ∀ T' : Tri G n, T'.Good → T'.m = T.m → T'.F.ncard ≤ T.F.ncard

end Defs

namespace Tri

variable [DecidableEq V] {G : ι → SimpleGraph V} {n : ℕ} (T : Tri G n)

theorem a_ne_i : T.φ (T.o 0) ≠ T.i := T.ne_i _ (T.o_mem 0 T.m_pos)

theorem upd_o {Z : Sym2 V} {c : ι} (h : ∀ j < T.m, T.o j ≠ Z) :
    ∀ j < T.m, Function.update T.φ Z c (T.o j) = T.φ (T.o j) :=
  fun j hj => Function.update_of_ne (h j hj) _ _

theorem ne_of_switch [Fintype V] {q Z D : Sym2 V} (sw : IsSwitch n T.C.edges T.C.tE q Z D)
    (hqR : ∀ j < T.m, T.o j ≠ q) : ∀ j < T.m, T.o j ≠ Z := fun j hj h =>
  sw.Z_not_mem (by rw [← h]; exact mem_erase.mpr ⟨hqR j hj, T.o_mem j hj⟩)

theorem m_le (hn : 3 ≤ n) : T.m ≤ n := by
  have h := card_le_card_of_injOn T.o (s := range T.m) (t := T.C.edges.erase T.C.tE)
    (fun j hj => T.o_mem j (mem_range.mp hj))
    (fun j hj k hk h => T.o_inj j k (mem_range.mp hj) (mem_range.mp hk) h)
  rw [card_range] at h
  have h' := card_erase_le (s := T.C.edges) (a := T.C.tE)
  rw [T.C.card_edges hn] at h'
  omega

variable [Fintype V] [∀ c, DecidableRel (G c).Adj]

omit [Fintype V] [∀ c, DecidableRel (G c).Adj] in
theorem F_ncard_le (hn : 3 ≤ n) : T.F.ncard ≤ n := by
  have h1 : T.F ⊆ ↑(T.C.edges.erase T.C.tE) := fun _ ⟨he, _, _⟩ => he
  have h2 := Set.ncard_le_ncard h1 (T.C.edges.erase T.C.tE).finite_toSet
  rw [Set.ncard_coe_finset] at h2
  have h3 := card_erase_le (s := T.C.edges) (a := T.C.tE)
  rw [T.C.card_edges hn] at h3
  omega

/-- In Claim 3.2: `q ∈ Q`, since for `q = e_j` the bijection `φ_j` of the assertion following
Definition 3.1 together with `X_q ∈ E(G_c)`, `Y_q ∈ E(G_b)` gives a rainbow Hamiltonian cycle. -/
theorem s1 (hG : Hyp G n) {q Z D : Sym2 V} (sw : IsSwitch n T.C.edges T.C.tE q Z D)
    (hZa : Z ∈ (G (T.φ (T.o 0))).edgeSet) (hZi : Z ∈ (G T.i).edgeSet)
    (hD : D ∈ (G (T.φ (T.o 0))).edgeSet ∨ D ∈ (G T.i).edgeSet) : ∀ j < T.m, T.o j ≠ q := by
  intro j hj hjq
  obtain ⟨ψ, hinj, hav, hcol, -, -⟩ := ext_aux (S := T.C.edges.erase T.C.tE) T.inj T.ne_i
    T.col T.o_mem T.o_inj T.chain hj
  rw [hjq] at hinj hav hcol
  rcases hD with hD | hD
  · exact hG.noRH (rh_switch sw T.a_ne_i.symm hinj
      (fun e he => ⟨(hav e he).2, (hav e he).1⟩) hcol hZi hD)
  · exact hG.noRH (rh_switch sw T.a_ne_i hinj hav hcol hZa hD)

/-- In Claim 3.2: `(R ∪ {X_q}, Y_q, Q \ {q})` is a triple on `C'` with `|R| + 1` edges, so by
the maximality of `|R|` it is not good: `s_i(Y_q) < n`. -/
theorem s2 (hG : Hyp G n) (hO : Opt T) {q Z D : Sym2 V}
    (sw : IsSwitch n T.C.edges T.C.tE q Z D) (hq : q ∈ T.C.edges.erase T.C.tE)
    (hqR : ∀ j < T.m, T.o j ≠ q) (hZa : Z ∈ (G (T.φ (T.o 0))).edgeSet)
    (hZi : Z ∈ (G T.i).edgeSet) : sdeg (G T.i) D < n := by
  have hZo := T.ne_of_switch sw hqR
  have ho : ∀ j < T.m + 1, ocons Z T.o j ∈ insert Z ((T.C.edges.erase T.C.tE).erase q) := by
    intro j hj
    rcases j with _ | j
    · rw [ocons_zero]
      exact mem_insert_self _ _
    · rw [ocons_succ]
      exact mem_insert_of_mem (mem_erase.mpr ⟨hqR j (by omega), T.o_mem j (by omega)⟩)
  have hch : Chain G (Function.update T.φ Z T.i) (T.m + 1) (ocons Z T.o) :=
    chain_cons (chain_congr T.chain (T.upd_o hZo)) (by rw [T.upd_o hZo 0 T.m_pos]; exact hZa)
  obtain ⟨T', ht', -, hφ', -, hm', ho'⟩ := T.switch hG.three sw hq hZi (Nat.succ_pos _) ho
    (ocons_inj T.o_inj hZo) hch
  have hng : ¬ T'.Good := fun hg => absurd (hO.max_m T' hg) (by omega)
  rw [Tri.Good, hφ', ho', ocons_zero, Function.update_self, ht'] at hng
  omega

/-- Cases 1 and 2 of Claim 3.2: if `a ∉ col(q)`, a switch with `s_a(D) ≥ n` and
`{a, i} ⊆ col(Z)`, `Z ∉ E(C)`, gives a good triple `(R, D, Q')` with `|F'| = |F| + 1`. -/
theorem s3_core (hG : Hyp G n) (hO : Opt T) {q Z D : Sym2 V}
    (sw : IsSwitch n T.C.edges T.C.tE q Z D) (hZE : Z ∉ T.C.edges)
    (hq : q ∈ T.C.edges.erase T.C.tE) (hqR : ∀ j < T.m, T.o j ≠ q)
    (haq : q ∉ (G (T.φ (T.o 0))).edgeSet) (hZa : Z ∈ (G (T.φ (T.o 0))).edgeSet)
    (hZi : Z ∈ (G T.i).edgeSet) (hD : n ≤ sdeg (G (T.φ (T.o 0))) D) : False := by
  have hZo := T.ne_of_switch sw hqR
  have ho : ∀ j < T.m, T.o j ∈ insert Z ((T.C.edges.erase T.C.tE).erase q) := fun j hj =>
    mem_insert_of_mem (mem_erase.mpr ⟨hqR j hj, T.o_mem j hj⟩)
  obtain ⟨T', ht', hS', hφ', -, hm', ho'⟩ := T.switch hG.three sw hq hZi T.m_pos ho T.o_inj
    (chain_congr T.chain (T.upd_o hZo))
  have ha : T'.φ (T'.o 0) = T.φ (T.o 0) := by rw [hφ', ho', T.upd_o hZo 0 T.m_pos]
  have hg : T'.Good := by
    rw [Tri.Good, ha, ht']
    exact hD
  have hF : T'.F = fset (insert Z ((T.C.edges.erase T.C.tE).erase q)) T.m T.o
      (G (T.φ (T.o 0))) := by
    rw [Tri.F, ha, hS', hm', ho']
  have hle := hO.max_F T' hg hm'
  rw [hF] at hle
  have hlt := ncard_fset_lt (S := T.C.edges.erase T.C.tE)
    (fun h => hZE (mem_of_mem_erase h)) hZo hZa haq
  rw [Tri.F] at hle
  omega

/-- In Claim 3.2: `a ∈ col(q)` (by Cases 1 and 2). -/
theorem s3 (hG : Hyp G n) (hO : Opt T) {q Z D : Sym2 V}
    (sw : IsSwitch n T.C.edges T.C.tE q Z D) (hq : q ∈ T.C.edges.erase T.C.tE)
    (hqR : ∀ j < T.m, T.o j ≠ q) (hZa : Z ∈ (G (T.φ (T.o 0))).edgeSet)
    (hZi : Z ∈ (G T.i).edgeSet) (hDi : D ∈ (G T.i).edgeSet) :
    q ∈ (G (T.φ (T.o 0))).edgeSet := by
  by_contra haq
  have hit := T.i_not_t hG
  obtain ⟨hZE, hDE⟩ : Z ∉ T.C.edges ∧ D ∉ T.C.edges := by
    rcases sw.common with h | ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact h
    · exact absurd hZi hit
    · exact absurd hDi hit
  have hsq : n ≤ sdeg (G (T.φ (T.o 0))) q := le_sdeg (hG.ore _) (T.nd hq) haq
  by_cases hDa : D ∈ (G (T.φ (T.o 0))).edgeSet
  · have hdeg := sw.deg (G (T.φ (T.o 0)))
    have hgood : T.Good := hO.good
    rw [Tri.Good] at hgood
    rcases (by omega : n ≤ sdeg (G (T.φ (T.o 0))) D ∨ n ≤ sdeg (G (T.φ (T.o 0))) Z) with h | h
    · exact T.s3_core hG hO sw hZE hq hqR haq hZa hZi h
    · exact T.s3_core hG hO sw.symm hDE hq hqR haq hDa hDi h
  · exact T.s3_core hG hO sw hZE hq hqR haq hZa hZi (le_sdeg (hG.ore _) sw.D_nd hDa)

/-- In Claim 3.2: `(R ∪ {q}, t, Q \ {q})` is a triple with `|R| + 1` edges and first colour
`k = φ(q)`, so `s_k(t) < n`. -/
theorem s4 (hG : Hyp G n) (hO : Opt T) {q : Sym2 V} (hq : q ∈ T.C.edges.erase T.C.tE)
    (hqR : ∀ j < T.m, T.o j ≠ q) (haq : q ∈ (G (T.φ (T.o 0))).edgeSet) :
    sdeg (G (T.φ q)) T.C.tE < n := by
  have ho : ∀ j < T.m + 1, ocons q T.o j ∈ T.C.edges.erase T.C.tE := by
    intro j hj
    rcases j with _ | j
    · rw [ocons_zero]
      exact hq
    · rw [ocons_succ]
      exact T.o_mem j (by omega)
  obtain ⟨T', ht', -, hφ', -, hm', ho'⟩ := Tri.build T.C hG.three T.tE_mem T.φ T.i T.inj
    T.ne_i T.col (Nat.succ_pos _) ho (ocons_inj T.o_inj hqR) (chain_cons T.chain haq)
  have hng : ¬ T'.Good := fun hg => absurd (hO.max_m T' hg) (by omega)
  rw [Tri.Good, hφ', ho', ocons_zero, ht'] at hng
  omega

/-- In Claim 3.2: `k ∉ col(Z)` when `i ∈ col(D)` (else the switch is rainbow). -/
theorem not_k (hG : Hyp G n) {q Z D : Sym2 V} (sw : IsSwitch n T.C.edges T.C.tE q Z D)
    (hq : q ∈ T.C.edges.erase T.C.tE) (hDi : D ∈ (G T.i).edgeSet) :
    Z ∉ (G (T.φ q)).edgeSet := fun hZ =>
  hG.noRH (rh_switch sw (T.ne_i q hq) (T.inj.mono (coe_subset.mpr (erase_subset _ _)))
    (fun e he => ⟨fun h => ne_of_mem_erase he (T.inj (mem_of_mem_erase he) hq h),
      T.ne_i e (mem_of_mem_erase he)⟩)
    (fun e he => T.col e (mem_of_mem_erase he)) hZ hDi)

/-- The proof of Claim 3.2 for a fixed orientation `{a, i} ⊆ col(Z)`, `{Z, D} = {X_q, Y_q}`. -/
theorem core (hG : Hyp G n) (hO : Opt T) {q Z D : Sym2 V}
    (sw : IsSwitch n T.C.edges T.C.tE q Z D) (hq : q ∈ T.C.edges.erase T.C.tE)
    (hZa : Z ∈ (G (T.φ (T.o 0))).edgeSet) (hZi : Z ∈ (G T.i).edgeSet)
    (hD : D ∈ (G (T.φ (T.o 0))).edgeSet ∨ D ∈ (G T.i).edgeSet) :
    (∀ j < T.m, T.o j ≠ q) ∧ q ∈ (G (T.φ (T.o 0))).edgeSet ∧
      D ∉ (G (T.φ (T.o 0))).edgeSet ∧ D ∈ (G T.i).edgeSet ∧
      sdeg (G (T.φ q)) T.C.tE < n ∧ n < sdeg (G (T.φ q)) q := by
  have hqR := T.s1 hG sw hZa hZi hD
  have hDi : D ∈ (G T.i).edgeSet := col_of_lt hG sw.D_nd (T.s2 hG hO sw hq hqR hZa hZi)
  have haq := T.s3 hG hO sw hq hqR hZa hZi hDi
  have hk := T.s4 hG hO hq hqR haq
  have hkt : T.C.tE ∈ (G (T.φ q)).edgeSet := col_of_lt hG T.tE_nd hk
  have hiq : q ∉ (G T.i).edgeSet := fun h => hG.noRH (T.rh_swap hq h hkt)
  have hDa : D ∉ (G (T.φ (T.o 0))).edgeSet := fun hDa => by
    have h1 := T.s2 hG hO sw hq hqR hZa hZi
    have h2 := T.s2 hG hO sw.symm hq hqR hDa hDi
    have h3 := sw.deg (G T.i)
    have h4 := T.si_t hG
    have h5 : n ≤ sdeg (G T.i) q := le_sdeg (hG.ore _) (T.nd hq) hiq
    omega
  have h1 : n ≤ sdeg (G (T.φ q)) Z := le_sdeg (hG.ore _) sw.Z_nd (T.not_k hG sw hq hDi)
  have h2 : n ≤ sdeg (G (T.φ q)) D := le_sdeg (hG.ore _) sw.D_nd (T.not_k hG sw.symm hq hZi)
  have h3 := sw.deg (G (T.φ q))
  exact ⟨hqR, haq, hDa, hDi, hk, by omega⟩

/-- **Claim 3.2.** Let `q = v_p v_{p+1} ∈ E(C) \ {t}` and `k = φ(q)`. If `B(q) ≥ 3`, then
`q ∈ F` (that is, `q ∈ Q` and `a ∈ col(q)`), `B(q) = 3` and `s_k(t) < n < s_k(q)`. -/
theorem claim_3_2 (hG : Hyp G n) (hO : Opt T) {p : ℕ} (hp : p < n - 1) (hB : 3 ≤ T.B p) :
    (∀ j < T.m, T.o j ≠ T.C.pe p) ∧ T.C.pe p ∈ (G (T.φ (T.o 0))).edgeSet ∧ T.B p = 3 ∧
      sdeg (G (T.φ (T.C.pe p))) T.C.tE < n ∧
      n < sdeg (G (T.φ (T.C.pe p))) (T.C.pe p) := by
  have hq : T.C.pe p ∈ T.C.edges.erase T.C.tE := (T.C.mem_erase_tE hG.three).mpr ⟨p, hp, rfl⟩
  have sw := T.C.isSwitch hG.three hp
  rw [Tri.B] at hB
  rcases orient hB with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨hqR, haq, hDa, hDi, hk, hk'⟩ := T.core hG hO sw hq h1 h2 h3
    refine ⟨hqR, haq, ?_, hk, hk'⟩
    rw [Tri.B, chi_one h1, chi_one h2, chi_zero hDa, chi_one hDi]
  · obtain ⟨hqR, haq, hDa, hDi, hk, hk'⟩ := T.core hG hO sw.symm hq h1 h2 h3
    refine ⟨hqR, haq, ?_, hk, hk'⟩
    rw [Tri.B, chi_one h1, chi_one h2, chi_zero hDa, chi_one hDi]

/-- **Eq. (4)** (as an identity): `Σ_{q ∈ E(C) \ {t}} B(q) = s_a(t) + s_i(t)`. -/
theorem sum_B (hG : Hyp G n) :
    ∑ p ∈ range (n - 1), T.B p = sdeg (G (T.φ (T.o 0))) T.C.tE + sdeg (G T.i) T.C.tE := by
  simp only [Tri.B]
  rw [sum_add_distrib, T.C.count_switch hG.card_V hG.three (G (T.φ (T.o 0))),
    T.C.count_switch hG.card_V hG.three (G T.i)]

/-- After Claim 3.2: by Eq. (4) there are two distinct edges `q, r` with `B(q) = B(r) = 3`. -/
theorem exists_two (hG : Hyp G n) (hO : Opt T) :
    ∃ p₁ p₂, p₁ < n - 1 ∧ p₂ < n - 1 ∧ p₁ ≠ p₂ ∧ 3 ≤ T.B p₁ ∧ 3 ≤ T.B p₂ := by
  by_contra h
  have hle : ∑ p ∈ range (n - 1), T.B p ≤ 2 * (n - 1) + 1 := by
    refine sum_le_of_unique T.B (n - 1) (fun p hp => ?_) fun p₁ p₂ h₁ h₂ b₁ b₂ => ?_
    · by_contra hc
      obtain ⟨-, -, h3, -, -⟩ := T.claim_3_2 hG hO hp (by omega)
      omega
    · by_contra hne
      exact h ⟨p₁, p₂, h₁, h₂, hne, b₁, b₂⟩
  have hs := T.sum_B hG
  have h1 : T.Good := hO.good
  rw [Tri.Good] at h1
  have h2 := T.si_t hG
  have h3 := hG.three
  omega

omit [Fintype V] [∀ c, DecidableRel (G c).Adj] in
theorem erase_eq_insert {r : Sym2 V} (hr : r ∈ T.C.edges.erase T.C.tE) :
    T.C.edges.erase r = insert T.C.tE ((T.C.edges.erase T.C.tE).erase r) := by
  obtain ⟨hrt, -⟩ := mem_erase.mp hr
  rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨hrt.symm, T.tE_mem⟩)]

omit [Fintype V] [∀ c, DecidableRel (G c).Adj] in
/-- The ordering `t, q, e₁, …, e_m` of `R* = R ∪ {q, t}` lies in `E(C) \ {r}`. -/
theorem final_ho {q r : Sym2 V} (hq : q ∈ T.C.edges.erase T.C.tE)
    (hr : r ∈ T.C.edges.erase T.C.tE) (hqr : q ≠ r) (hrR : ∀ j < T.m, T.o j ≠ r) :
    ∀ j < T.m + 1 + 1, ocons T.C.tE (ocons q T.o) j ∈ T.C.edges.erase r := by
  intro j hj
  rw [T.erase_eq_insert hr]
  rcases j with _ | _ | j
  · rw [ocons_zero]
    exact mem_insert_self _ _
  · rw [ocons_succ, ocons_zero]
    exact mem_insert_of_mem (mem_erase.mpr ⟨hqr, hq⟩)
  · rw [ocons_succ, ocons_succ]
    exact mem_insert_of_mem (mem_erase.mpr ⟨hrR j (by omega), T.o_mem j (by omega)⟩)

omit [Fintype V] [∀ c, DecidableRel (G c).Adj] in
theorem final_xt {q : Sym2 V} (hq : q ∈ T.C.edges.erase T.C.tE) :
    ∀ j < T.m + 1, ocons q T.o j ≠ T.C.tE := by
  intro j hj
  rcases j with _ | j
  · rw [ocons_zero]
    exact ne_of_mem_erase hq
  · rw [ocons_succ]
    exact ne_of_mem_erase (T.o_mem j (by omega))

/-- The last paragraph of the proof of Theorem 3.1: with `φ*(t) = ℓ = φ(r)`, the ordering
`t, q, e₁, …, e_m` makes `(R ∪ {q, t}, r, Q \ {q, r})` a good triple, contradicting the
maximality of `|R|`. -/
theorem final_triple (hG : Hyp G n) (hO : Opt T) {q r : Sym2 V}
    (hq : q ∈ T.C.edges.erase T.C.tE) (hr : r ∈ T.C.edges.erase T.C.tE) (hqr : q ≠ r)
    (hqR : ∀ j < T.m, T.o j ≠ q) (haq : q ∈ (G (T.φ (T.o 0))).edgeSet)
    (hk : sdeg (G (T.φ q)) T.C.tE < n) (hrR : ∀ j < T.m, T.o j ≠ r)
    (hl : sdeg (G (T.φ r)) T.C.tE < n) (hl' : n < sdeg (G (T.φ r)) r) : False := by
  have hkt : T.C.tE ∈ (G (T.φ q)).edgeSet := col_of_lt hG T.tE_nd hk
  have hlt : T.C.tE ∈ (G (T.φ r)).edgeSet := col_of_lt hG T.tE_nd hl
  have hE := T.erase_eq_insert hr
  have hS0 : ∀ e ∈ (T.C.edges.erase T.C.tE).erase r, e ∈ T.C.edges.erase T.C.tE :=
    fun e he => mem_of_mem_erase he
  have hxt := T.final_xt hq
  have hφo : ∀ j < T.m + 1, Function.update T.φ T.C.tE (T.φ r) (ocons q T.o j) =
      T.φ (ocons q T.o j) := fun j hj => Function.update_of_ne (hxt j hj) _ _
  have hch : Chain G (Function.update T.φ T.C.tE (T.φ r)) (T.m + 1 + 1)
      (ocons T.C.tE (ocons q T.o)) :=
    chain_cons (chain_congr (chain_cons T.chain haq) hφo)
      (by rw [hφo 0 (by omega), ocons_zero]; exact hkt)
  obtain ⟨T', ht', -, hφ', -, hm', ho'⟩ := Tri.build T.C hG.three (mem_of_mem_erase hr)
    (Function.update T.φ T.C.tE (T.φ r)) T.i
    (by rw [hE]; exact upd_injOn (T.inj.mono (coe_subset.mpr (erase_subset _ _)))
          fun e he h => ne_of_mem_erase he (T.inj (hS0 e he) hr h))
    (by rw [hE]; exact upd_ne (fun e he => T.ne_i e (hS0 e he)) (T.ne_i r hr))
    (by rw [hE]; exact upd_col (fun e he => T.col e (hS0 e he)) hlt)
    (Nat.succ_pos _) (T.final_ho hq hr hqr hrR) (ocons_inj (ocons_inj T.o_inj hqR) hxt) hch
  have hg : T'.Good := by
    rw [Tri.Good, hφ', ho', ht', ocons_zero, Function.update_self]
    omega
  have := hO.max_m T' hg
  omega

/-- An optimal triple (`Opt`) cannot exist under the hypotheses `Hyp G n`. -/
theorem opt_false (hG : Hyp G n) (hO : Opt T) : False := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, hb₁, hb₂⟩ := T.exists_two hG hO
  obtain ⟨hqR, haq, -, hk, -⟩ := T.claim_3_2 hG hO hp₁ hb₁
  obtain ⟨hrR, -, -, hl, hl'⟩ := T.claim_3_2 hG hO hp₂ hb₂
  have hm₁ : T.C.pe p₁ ∈ T.C.edges.erase T.C.tE :=
    (T.C.mem_erase_tE hG.three).mpr ⟨p₁, hp₁, rfl⟩
  have hm₂ : T.C.pe p₂ ∈ T.C.edges.erase T.C.tE :=
    (T.C.mem_erase_tE hG.three).mpr ⟨p₂, hp₂, rfl⟩
  exact T.final_triple hG hO hm₁ hm₂
    (fun h => hne (T.C.pe_inj hG.three (by omega) (by omega) h)) hqR haq hk hrR hl hl'

end Tri

section Exist

variable [DecidableEq V] [Fintype V] {G : ι → SimpleGraph V} [∀ c, DecidableRel (G c).Adj]
  {n : ℕ}

/-- The first paragraph of the proof and Claim 3.1: a good triple exists. -/
theorem exists_good [Fintype ι] (hG : Hyp G n) (hι : Fintype.card ι = n) :
    ∃ T : Tri G n, T.Good := by
  have h3 := hG.three
  obtain ⟨P⟩ := exists_rpath_card (G := G) (by rw [hι, hG.card_V]) (by rw [hG.card_V]; omega)
    fun c x y hxy hadj => by
      have := hG.ore c x y hxy hadj
      rw [hG.card_V]
      omega
  rw [hG.card_V] at P
  obtain ⟨T₀, hT₀⟩ := exists_tri hG.three hG.card_V hι P
  obtain ⟨k, ⟨T₁, -, hk₁⟩, hmax⟩ := exists_max_nat
    (p := fun k => ∃ T : Tri G n, T.m = 1 ∧ sdeg (G (T.φ (T.o 0))) T.C.tE = k) (2 * n)
    ⟨T₀, hT₀, rfl⟩ fun k ⟨T, _, hk⟩ => by
      rw [← hk]
      exact (sdeg_le _ _).trans_eq (by rw [hG.card_V])
  refine ⟨T₁, ?_⟩
  rw [Tri.Good]
  exact claim_3_1 hG T₁ fun T' hm' => by
    rw [hk₁]
    exact hmax _ ⟨T', hm', rfl⟩

/-- The choice after Claim 3.1: an optimal triple exists. -/
theorem exists_opt [Fintype ι] (hG : Hyp G n) (hι : Fintype.card ι = n) :
    ∃ T : Tri G n, Opt T := by
  obtain ⟨T₁, hg₁⟩ := exists_good hG hι
  obtain ⟨M, ⟨T₂, hg₂, hm₂⟩, hM⟩ := exists_max_nat
    (p := fun k => ∃ T : Tri G n, T.Good ∧ T.m = k) n ⟨T₁, hg₁, rfl⟩ fun k ⟨T, _, hk⟩ => by
      rw [← hk]
      exact T.m_le hG.three
  obtain ⟨K, ⟨T₃, hg₃, hm₃, hK₃⟩, hK⟩ := exists_max_nat
    (p := fun k => ∃ T : Tri G n, T.Good ∧ T.m = M ∧ T.F.ncard = k) n ⟨T₂, hg₂, hm₂, rfl⟩
    fun k ⟨T, _, _, hk⟩ => by
      rw [← hk]
      exact T.F_ncard_le hG.three
  refine ⟨T₃, hg₃, fun T' hg' => ?_, fun T' hg' hm' => ?_⟩
  · rw [hm₃]
    exact hM _ ⟨T', hg', rfl⟩
  · rw [hK₃]
    exact hK _ ⟨T', hg', hm'.trans hm₃, rfl⟩

/-- The hypotheses `Hyp G n` (with `n` colours) are contradictory: `G` has a rainbow
Hamiltonian cycle. -/
theorem not_hyp [Fintype ι] (hG : Hyp G n) (hι : Fintype.card ι = n) : False := by
  obtain ⟨T, hO⟩ := exists_opt hG hι
  exact T.opt_false hG hO

end Exist

/-- A rainbow Hamiltonian cycle sequence yields a rainbow `n`-cycle sequence `RCyc G n`. -/
theorem rcyc_of_rham [DecidableEq V] {G : ι → SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (h : RHam G n) : Nonempty (RCyc G n) := by
  obtain ⟨C, ψ, hinj, hcol⟩ := h
  obtain ⟨C', -, -⟩ := RCyc.exists_ofFn (G := G) (by omega : 0 < n) C.v (fun m => ψ (C.pe m))
    C.v_inj (fun i j hi hj h => C.pe_inj hn hi hj
      (hinj (C.pe_mem (by omega) i) (C.pe_mem (by omega) j) h))
    C.v_r fun m _ => by
      have := hcol _ (C.pe_mem (by omega) m)
      rwa [RCyc.pe, mem_edgeSet] at this
  exact ⟨C'⟩

/-- **Theorem 3.1.** Let `n ≥ 3` and let `G = {G₁, …, Gₙ}` be a collection of `n`-vertex graphs
on the same vertex set `V`. If `σ₂(Gᵢ) ≥ n` for each `i ∈ [n]`, then `G` contains a rainbow
Hamiltonian cycle. -/
theorem theorem_3_1 [DecidableEq V] [Fintype V] {n : ℕ} (hn : 3 ≤ n)
    (hV : Fintype.card V = n) (G : Fin n → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hσ : ∀ i, (n : ℕ∞) ≤ sigma2 (G i)) :
    ∃ (u : V) (C : (⊤ : SimpleGraph V).Walk u u),
      C.IsHamiltonianCycle ∧ IsRainbow G C.edges.toFinset := by
  have hR : RHam G n := by
    by_contra hno
    exact not_hyp (G := G) ⟨hV, hn, fun c => (le_sigma2_iff (G c) n).mp (hσ c), hno⟩
      (Fintype.card_fin n)
  obtain ⟨C⟩ := rcyc_of_rham hn hR
  obtain ⟨W, hW, hl, hrb, -⟩ := C.exists_walk hn
  exact ⟨_, W, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hW, by rw [hl, hV]⟩,
    hrb⟩

end Papers.arxiv_2612_38343

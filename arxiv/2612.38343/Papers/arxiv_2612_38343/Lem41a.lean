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
public import Papers.arxiv_2612_38343.Thm31b
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Section 4, proof of Lemma 4.1: the counting argument of Claim 4.1

Let `C = v₀ v₁ ⋯ v_{r-1} v₀` be a rainbow `r`-cycle (`4 ≤ r ≤ n`) with colours `aᵢ = φ(vᵢvᵢ₊₁)`
such that no rainbow `(r-1)`-cycle has at most two vertices outside `V(C)` (`NoDesc`). For
colours `bᵢ` as in the paper (`BCond`: `bᵢ ∉ {aᵢ} ∪ φ(E(Pᵢ))`, and `bᵢ = b ∉ im(φ)` when
`r < n`) we prove:

* `RCyc.not_adj_skip`: `vᵢvᵢ₊₂ ∉ E(G_{aᵢ}) ∪ E(G_{bᵢ})`; with Ore's condition this gives
  **Eq. (5)**, `Dᵢ(V) ≥ 2n` (`RCyc.lower`).
* `RCyc.cross`: the two inequalities behind **Eq. (6)**.
* `RCyc.ext_one`, `RCyc.ext_two`: **Eqs. (8)** and **(9)**.
* `RCyc.count`: the double count `2nr ≤ Σᵢ Dᵢ(V) ≤ 2r² + 2r(n-r)` with **Eqs. (7)** and **(10)**,
  and the resulting equalities in (6), (8) and (9).

Vertices are indexed from `0` (the paper's `v₁` is `v₀`); `Dᵢ` is split as
`Σ_{j<r} (X1 + X2) + Σ_{z ∉ V(C)} Q`, where `X1 i j`, `X2 i j` are the two sides of (6) for
the pair `(vᵢv_{i+j}, v_{i+2}v_{i+j+1})`.
-/

public section

namespace Papers.arxiv_2612_38343

open SimpleGraph Finset

variable {V ι : Type*}

section Chi

variable {H K : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel K.Adj]

theorem chi_le_one (e : Sym2 V) : chi H e ≤ 1 := by
  rcases chi_cases H e with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

theorem chi_diag (x : V) : chi H s(x, x) = 0 := chi_zero (by simp)

theorem chi_add_le {x y x' y' : V} (h : ¬ (H.Adj x y ∧ K.Adj x' y')) :
    chi H s(x, y) + chi K s(x', y') ≤ 1 := by
  rcases chi_cases H s(x, y) with ⟨h1, c1⟩ | ⟨-, c1⟩ <;>
    rcases chi_cases K s(x', y') with ⟨h2, c2⟩ | ⟨-, c2⟩
  · exact absurd ⟨(mem_edgeSet _).mp h1, (mem_edgeSet _).mp h2⟩ h
  all_goals omega

theorem adj_of_chi {x y : V} (h : chi H s(x, y) = 1) : H.Adj x y := by
  rcases chi_cases H s(x, y) with ⟨h1, -⟩ | ⟨-, c⟩
  · exact (mem_edgeSet _).mp h1
  · omega

theorem chi_of_adj {x y : V} (h : H.Adj x y) : chi H s(x, y) = 1 :=
  chi_one ((mem_edgeSet _).mpr h)

theorem chi_of_not_adj {x y : V} (h : ¬ H.Adj x y) : chi H s(x, y) = 0 :=
  chi_zero fun h' => h ((mem_edgeSet _).mp h')

theorem chi_swap (x y : V) : chi H s(x, y) = chi H s(y, x) := by rw [Sym2.eq_swap]

theorem deg_sum [Fintype V] (x : V) : H.degree x = ∑ y, chi H s(x, y) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
  exact sum_congr rfl fun y _ => by
    by_cases h : H.Adj x y
    · simp [chi_of_adj h, h]
    · simp [chi_of_not_adj h, h]

end Chi

theorem add_mod_inj {r i m m' : ℕ} (hm : m < r) (hm' : m' < r)
    (h : (i + m) % r = (i + m') % r) : m = m' :=
  eq_of_add_mod_eq hm hm' (by rwa [Nat.add_comm m i, Nat.add_comm m' i])

/-- If `f x ≤ c` on `s` and `|s| c ≤ Σ_s f`, then `f = c` on `s`. -/
theorem eq_of_sum_ge {α : Type*} {s : Finset α} {f : α → ℕ} {c : ℕ} (h : ∀ x ∈ s, f x ≤ c)
    (hs : s.card * c ≤ ∑ x ∈ s, f x) : ∀ x ∈ s, f x = c := by
  have hle := sum_le_sum h
  rw [sum_const, smul_eq_mul] at hle
  have heq : ∑ x ∈ s, f x = ∑ _x ∈ s, c := by
    rw [sum_const, smul_eq_mul]
    omega
  exact (sum_eq_sum_iff_of_le h).mp heq

namespace RCyc

variable {G : ι → SimpleGraph V} {r : ℕ} (C : RCyc G r)

theorem v_add_inj {i m m' : ℕ} (hm : m < r) (hm' : m' < r) (h : C.v (i + m) = C.v (i + m')) :
    m = m' :=
  add_mod_inj hm hm' ((C.v_eq_iff (by omega)).mp h)

theorem a_add_inj {i m m' : ℕ} (hm : m < r) (hm' : m' < r) (h : C.a (i + m) = C.a (i + m')) :
    m = m' :=
  add_mod_inj hm hm' ((C.a_eq_iff (by omega)).mp h)

theorem a_add_ne {i m : ℕ} (h0 : 0 < m) (hm : m < r) : C.a (i + m) ≠ C.a i := fun h => by
  have := C.a_add_inj (m' := 0) hm (by omega) (by rwa [Nat.add_zero])
  omega

/-- The rainbow path `v_k v_{k+1} ⋯ v_{k+l-1}` along `C` (`l ≤ r`). -/
@[expose] def sub (k l : ℕ) (hl : l ≤ r) : RPath G l where
  v m := C.v (k + m)
  a m := C.a (k + m)
  v_inj i j hi hj h := C.v_add_inj (by omega) (by omega) h
  a_inj i j hi hj h := C.a_add_inj (by omega) (by omega) h
  adj m _ := C.adj (k + m)

@[simp] theorem sub_v (k l : ℕ) (hl : l ≤ r) (m : ℕ) : (C.sub k l hl).v m = C.v (k + m) := rfl

@[simp] theorem sub_a (k l : ℕ) (hl : l ≤ r) (m : ℕ) : (C.sub k l hl).a m = C.a (k + m) := rfl

theorem sum_vset [DecidableEq V] {M : Type*} [AddCommMonoid M] (f : V → M) (k : ℕ) :
    ∑ y ∈ C.vset, f y = ∑ j ∈ range r, f (C.v (j + k)) := by
  rw [← C.rot_vset k, vset, sum_image]
  · rfl
  · intro i hi j hj h
    exact (C.rot k).v_inj i j (mem_range.mp hi) (mem_range.mp hj) h

end RCyc

/-- Close a rainbow path `P` through a vertex `z ∉ P` with two new colours `s ≠ t`
(`z ~_s v₀`, `v_{l-1} ~_t z`). -/
theorem RPath.close_via {G : ι → SimpleGraph V} {l : ℕ} (P : RPath G l) (hl : 1 ≤ l) {z : V}
    (hz : ∀ m < l, P.v m ≠ z) {s t : ι} (hst : s ≠ t) (hs : ∀ m, m + 1 < l → P.a m ≠ s)
    (ht : ∀ m, m + 1 < l → P.a m ≠ t) (hzs : (G s).Adj z (P.v 0))
    (hzt : (G t).Adj (P.v (l - 1)) z) :
    ∃ C : RCyc G (l + 1), ∀ m < l + 1, C.v m = z ∨ ∃ k < l, C.v m = P.v k := by
  have hl0 : l ≠ 0 := by omega
  obtain ⟨C, hC⟩ := (P.cons z s hz hs hzs).close (by omega) (c := t)
    (fun m hm => by
      rcases m with _ | m
      · simpa [RPath.cons] using hst
      · simpa [RPath.cons] using ht m (by omega))
    (by simpa [RPath.cons, hl0] using hzt.symm)
  refine ⟨C, fun m hm => ?_⟩
  obtain ⟨k, hk, hCk⟩ := hC m hm
  rcases k with _ | k
  · left
    simpa [RPath.cons] using hCk
  · right
    exact ⟨k, by omega, by simpa [RPath.cons] using hCk⟩

/-- There is no rainbow `(r-1)`-cycle `C'` with `|V(C') \ S| ≤ 2` (the hypothesis of
Lemma 4.1 with `S = V(C)`). -/
@[expose] def NoDesc [DecidableEq V] (G : ι → SimpleGraph V) (r : ℕ) (S : Finset V) : Prop :=
  ∀ k, k + 1 = r → ∀ C' : RCyc G k, (C'.vset \ S).card ≤ 2 → False

theorem NoDesc.false [DecidableEq V] {G : ι → SimpleGraph V} {r : ℕ} {S : Finset V}
    (h : NoDesc G r S) {k : ℕ} (hk : k + 1 = r) (C' : RCyc G k) (T : Finset V)
    (hT : T.card ≤ 2) (hv : ∀ m < k, C'.v m ∈ S ∪ T) : False := by
  refine h k hk C' ((card_le_card fun x hx => ?_).trans hT)
  obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
  rw [RCyc.vset] at hx1
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hx1
  rcases mem_union.mp (hv m (mem_range.mp hm)) with h' | h'
  · exact absurd h' hx2
  · exact h'

/-- The standing hypotheses of Lemma 4.1 (with `S = V(C)`). -/
structure L41 [DecidableEq V] [Fintype V] (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj]
    (n r : ℕ) (S : Finset V) : Prop where
  card_V : Fintype.card V = n
  r4 : 4 ≤ r
  rn : r ≤ n
  ore : ∀ c x y, x ≠ y → ¬ (G c).Adj x y → n ≤ (G c).degree x + (G c).degree y
  noDesc : NoDesc G r S

/-- The colours `bᵢ` of the proof of Lemma 4.1: `bᵢ ≠ aᵢ`, `bᵢ` is not used on
`Pᵢ = v_{i+2} C vᵢ`, and when some vertex lies outside `V(C)` (`r < n`), `bᵢ = β ∉ im(φ)`. -/
structure BCond [DecidableEq V] {G : ι → SimpleGraph V} {r : ℕ} (C : RCyc G r) (b : ℕ → ι)
    (β : ι) : Prop where
  ne : ∀ i, C.a i ≠ b i
  off : ∀ i m, 2 ≤ m → m < r → C.a (i + m) ≠ b i
  ext : ∀ z, z ∉ C.vset → (∀ i, b i = β) ∧ ∀ m, C.a m ≠ β

namespace RCyc

variable [DecidableEq V] {G : ι → SimpleGraph V} {r : ℕ} (C : RCyc G r)

omit [DecidableEq V] in
theorem off_self (i m : ℕ) (h2 : 2 ≤ m) (hm : m < r) : C.a (i + m) ≠ C.a i :=
  C.a_add_ne (by omega) hm

/-- `bᵢ = β` for a colour `β ∉ im(φ)` (the case `r < n`). -/
theorem bcond_const {β : ι} (hβ : ∀ m, C.a m ≠ β) : BCond C (fun _ => β) β :=
  ⟨fun i => hβ i, fun _ _ _ _ => hβ _, fun _ _ => ⟨fun _ => rfl, hβ⟩⟩

/-- `bᵢ = a_{i+1}` (the case `r = n`, where `V(C) = V`). -/
theorem bcond_succ [Fintype V] (hr : 3 ≤ r) (hS : C.vset = univ) (β : ι) :
    BCond C (fun i => C.a (i + 1)) β := by
  refine ⟨fun i h => ?_, fun i m h2 hm h => ?_, fun z hz => absurd (hS ▸ mem_univ z) hz⟩
  · have := C.a_add_inj (i := i) (m := 0) (m' := 1) (by omega) (by omega) (by rwa [Nat.add_zero])
    omega
  · have := C.a_add_inj hm (by omega) h
    omega

/-- The edge `vᵢ v_{i+2}` is in no colour `c` unused on `Pᵢ` (else `v_{i+2} C vᵢ v_{i+2}` is a
rainbow `(r-1)`-cycle with vertex set `V(C) \ {v_{i+1}}`). -/
theorem not_adj_skip {S : Finset V} (hS : NoDesc G r S) (hCS : C.vset = S) (hr : 4 ≤ r)
    {i : ℕ} {c : ι} (hc : ∀ m, 2 ≤ m → m < r → C.a (i + m) ≠ c) :
    ¬ (G c).Adj (C.v i) (C.v (i + 2)) := fun h => by
  obtain ⟨C', hC'⟩ := (C.sub (i + 2) (r - 1) (by omega)).close (by omega) (c := c)
    (fun m hm => by rw [sub_a, Nat.add_assoc]; exact hc _ (by omega) (by omega))
    (by
      rw [sub_v, sub_v, Nat.add_zero, show i + 2 + (r - 1 - 1) = i + r by omega, C.v_per]
      exact h.symm)
  refine hS.false (by omega) C' ∅ (by simp) fun m hm => ?_
  obtain ⟨k, -, hk⟩ := hC' m hm
  rw [hk, sub_v, ← hCS]
  exact mem_union_left _ (C.v_mem_vset (by omega) _)

/-- The two crossing edges `vᵢ v_{i+j} ∈ E(G_t)`, `v_{i+2} v_{i+j+1} ∈ E(G_s)` (`2 ≤ j < r`,
`s ≠ t` unused on `Pᵢ`) would give the rainbow `(r-1)`-cycle
`v_{i+2} C v_{i+j} vᵢ C⁻ v_{i+j+1} v_{i+2}` (the inequalities before Eq. (6)). -/
theorem cross {S : Finset V} (hS : NoDesc G r S) (hCS : C.vset = S) (hr : 4 ≤ r) {i j : ℕ}
    (hj2 : 2 ≤ j) (hjr : j < r) {s t : ι} (hst : s ≠ t)
    (hs : ∀ m, 2 ≤ m → m < r → C.a (i + m) ≠ s) (ht : ∀ m, 2 ≤ m → m < r → C.a (i + m) ≠ t) :
    ¬ ((G t).Adj (C.v i) (C.v (j + i)) ∧ (G s).Adj (C.v (i + 2)) (C.v (j + (i + 1)))) := by
  rintro ⟨hB, hA⟩
  obtain ⟨C', hC'⟩ := (C.sub (i + 2) (r - 1) (by omega)).cycle_of_cross (j := j - 2) (by omega)
    hst (fun m hm => by rw [sub_a, Nat.add_assoc]; exact hs _ (by omega) (by omega))
    (fun m hm => by rw [sub_a, Nat.add_assoc]; exact ht _ (by omega) (by omega))
    (by rw [sub_v, sub_v, Nat.add_zero, show i + 2 + (j - 2 + 1) = j + (i + 1) by omega]; exact hA)
    (by
      rw [sub_v, sub_v, show i + 2 + (j - 2) = j + i by omega,
        show i + 2 + (r - 1 - 1) = i + r by omega, C.v_per]
      exact hB.symm)
  refine hS.false (by omega) C' ∅ (by simp) fun m hm => ?_
  obtain ⟨k, -, hk⟩ := hC' m hm
  rw [hk, sub_v, ← hCS]
  exact mem_union_left _ (C.v_mem_vset (by omega) _)

theorem mem_of_via {S : Finset V} (hCS : C.vset = S) (hr : 0 < r) {k l : ℕ} {z : V}
    {C' : RCyc G k} {P : RPath G l} (hP : ∀ m, ∃ x, P.v m = C.v x)
    (h : ∀ m < k, C'.v m = z ∨ ∃ k' < l, C'.v m = P.v k') : ∀ m < k, C'.v m ∈ S ∪ {z} := by
  intro m hm
  rcases h m hm with h' | ⟨k', -, h'⟩
  · rw [h']
    exact mem_union_right _ (mem_singleton_self _)
  · obtain ⟨x, hx⟩ := hP k'
    rw [h', hx, ← hCS]
    exact mem_union_left _ (C.v_mem_vset hr _)

/-- **Eq. (8)**: for `z ∉ V(C)` and `β ∉ im(φ)`, not both `zvᵢ ∈ E(G_{aᵢ})` and
`z v_{i+3} ∈ E(G_β)` (else `vᵢ z v_{i+3} C vᵢ` is a rainbow `(r-1)`-cycle). -/
theorem ext_one {S : Finset V} (hS : NoDesc G r S) (hCS : C.vset = S) (hr : 4 ≤ r) {z : V}
    (hz : z ∉ C.vset) (i : ℕ) {β : ι} (hβ : ∀ m, C.a m ≠ β) :
    ¬ ((G (C.a i)).Adj (C.v i) z ∧ (G β).Adj (C.v (i + 3)) z) := by
  rintro ⟨h1, h2⟩
  obtain ⟨C', hC'⟩ := (C.sub (i + 3) (r - 2) (by omega)).close_via (by omega) (z := z)
    (fun m _ h => hz (by rw [← h, sub_v]; exact C.v_mem_vset (by omega) _)) (hβ i).symm
    (fun m _ => hβ _)
    (fun m hm => by
      rw [sub_a, Nat.add_assoc]
      exact C.a_add_ne (by omega) (by omega))
    (by rw [sub_v, Nat.add_zero]; exact h2.symm)
    (by rw [sub_v, show i + 3 + (r - 2 - 1) = i + r by omega, C.v_per]; exact h1)
  exact hS.false (by omega) C' {z} (by simp)
    (C.mem_of_via hCS (by omega) (fun m => ⟨_, sub_v C _ _ _ m⟩) hC')

/-- **Eq. (9)**: for `z ∉ V(C)` and `β ∉ im(φ)`, not both `z v_{i+2} ∈ E(G_{aᵢ})` and
`z v_{i-1} ∈ E(G_β)` (else `v_{i-1} z v_{i+2} C v_{i-1}` is a rainbow `(r-1)`-cycle). -/
theorem ext_two {S : Finset V} (hS : NoDesc G r S) (hCS : C.vset = S) (hr : 4 ≤ r) {z : V}
    (hz : z ∉ C.vset) (i : ℕ) {β : ι} (hβ : ∀ m, C.a m ≠ β) :
    ¬ ((G (C.a i)).Adj (C.v (i + 2)) z ∧ (G β).Adj (C.v (i + (r - 1))) z) := by
  rintro ⟨h1, h2⟩
  obtain ⟨C', hC'⟩ := (C.sub (i + 2) (r - 2) (by omega)).close_via (by omega) (z := z)
    (fun m _ h => hz (by rw [← h, sub_v]; exact C.v_mem_vset (by omega) _)) (hβ i)
    (fun m hm => by
      rw [sub_a, Nat.add_assoc]
      exact C.a_add_ne (by omega) (by omega))
    (fun m _ => hβ _)
    (by rw [sub_v, Nat.add_zero]; exact h1.symm)
    (by rw [sub_v, show i + 2 + (r - 2 - 1) = i + (r - 1) by omega]; exact h2)
  exact hS.false (by omega) C' {z} (by simp)
    (C.mem_of_via hCS (by omega) (fun m => ⟨_, sub_v C _ _ _ m⟩) hC')

section Count

variable [Fintype V] [∀ c, DecidableRel (G c).Adj]

/-- `χ_{aᵢ}(vᵢ v_{i+j}) + χ_{bᵢ}(v_{i+2} v_{i+j+1})`. -/
@[expose] def X1 (b : ℕ → ι) (i j : ℕ) : ℕ :=
  chi (G (C.a i)) s(C.v i, C.v (j + i)) + chi (G (b i)) s(C.v (i + 2), C.v (j + (i + 1)))

/-- `χ_{bᵢ}(vᵢ v_{i+j}) + χ_{aᵢ}(v_{i+2} v_{i+j+1})`. -/
@[expose] def X2 (b : ℕ → ι) (i j : ℕ) : ℕ :=
  chi (G (b i)) s(C.v i, C.v (j + i)) + chi (G (C.a i)) s(C.v (i + 2), C.v (j + (i + 1)))

/-- `Dᵢ({y}) = Σ_{c ∈ {aᵢ, bᵢ}} (χ_c(vᵢ y) + χ_c(v_{i+2} y))`. -/
@[expose] def Q (b : ℕ → ι) (i : ℕ) (y : V) : ℕ :=
  chi (G (C.a i)) s(C.v i, y) + chi (G (C.a i)) s(C.v (i + 2), y) +
    chi (G (b i)) s(C.v i, y) + chi (G (b i)) s(C.v (i + 2), y)

/-- The left-hand side of Eq. (8). -/
@[expose] def E1 (β : ι) (z : V) (i : ℕ) : ℕ :=
  chi (G (C.a i)) s(C.v i, z) + chi (G β) s(C.v (i + 3), z)

/-- The left-hand side of Eq. (9). -/
@[expose] def E2 (β : ι) (z : V) (i : ℕ) : ℕ :=
  chi (G (C.a i)) s(C.v (i + 2), z) + chi (G β) s(C.v (i + (r - 1)), z)

variable {n : ℕ} {b : ℕ → ι} {β : ι}

/-- **Eq. (5)**: `Dᵢ(V) = s_{aᵢ}(vᵢv_{i+2}) + s_{bᵢ}(vᵢv_{i+2}) ≥ 2n`. -/
theorem lower (hL : L41 G n r C.vset) (hb : BCond C b β) (i : ℕ) :
    2 * n ≤ sdeg (G (C.a i)) s(C.v i, C.v (i + 2)) + sdeg (G (b i)) s(C.v i, C.v (i + 2)) := by
  have hr := hL.r4
  have hne : C.v i ≠ C.v (i + 2) := fun h => by
    have := C.v_add_inj (i := i) (m := 0) (m' := 2) (by omega) (by omega)
      (by rwa [Nat.add_zero])
    omega
  have hnd : ¬ s(C.v i, C.v (i + 2)).IsDiag := by rwa [Sym2.mk_isDiag_iff]
  have h1 := le_sdeg (hL.ore (C.a i)) hnd (fun h => C.not_adj_skip hL.noDesc rfl hr
    (C.off_self i) ((mem_edgeSet _).mp h))
  have h2 := le_sdeg (hL.ore (b i)) hnd (fun h => C.not_adj_skip hL.noDesc rfl hr
    (hb.off i) ((mem_edgeSet _).mp h))
  omega

/-- `X1, X2 ≤ 1`: for `j ≥ 2` these are the inequalities before Eq. (6); for `j ∈ {0, 1}` one
term is a loop. -/
theorem X_le (hL : L41 G n r C.vset) (hb : BCond C b β) (i : ℕ) {j : ℕ} (hj : j < r) :
    C.X1 b i j ≤ 1 ∧ C.X2 b i j ≤ 1 := by
  have hr := hL.r4
  rw [X1, X2]
  rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
  · rw [Nat.zero_add, chi_diag, chi_diag]
    exact ⟨by have := chi_le_one (H := G (b i)) s(C.v (i + 2), C.v (0 + (i + 1))); omega,
      by have := chi_le_one (H := G (C.a i)) s(C.v (i + 2), C.v (0 + (i + 1))); omega⟩
  · rw [show 1 + (i + 1) = i + 2 by omega, chi_diag, chi_diag]
    exact ⟨by have := chi_le_one (H := G (C.a i)) s(C.v i, C.v (1 + i)); omega,
      by have := chi_le_one (H := G (b i)) s(C.v i, C.v (1 + i)); omega⟩
  · exact ⟨chi_add_le (C.cross hL.noDesc rfl hr hj2 hj (hb.ne i).symm (hb.off i)
      (C.off_self i)), chi_add_le (C.cross hL.noDesc rfl hr hj2 hj (hb.ne i) (C.off_self i)
      (hb.off i))⟩

/-- `Dᵢ(V) = Dᵢ(V(C)) + Σ_{z ∉ V(C)} Dᵢ({z})`, with `Dᵢ(V(C)) = Σ_{j<r} (X1 + X2)`
(Eq. (7) and the display before (10)). -/
theorem sum_D (i : ℕ) :
    sdeg (G (C.a i)) s(C.v i, C.v (i + 2)) + sdeg (G (b i)) s(C.v i, C.v (i + 2)) =
      ∑ j ∈ range r, (C.X1 b i j + C.X2 b i j) + ∑ z ∈ C.vsetᶜ, C.Q b i z := by
  have e1 : sdeg (G (C.a i)) s(C.v i, C.v (i + 2)) + sdeg (G (b i)) s(C.v i, C.v (i + 2)) =
      ∑ y, C.Q b i y := by
    simp only [sdeg_mk, deg_sum (H := G (C.a i)), deg_sum (H := G (b i)), Q, sum_add_distrib]
    omega
  have h1 := C.sum_vset (fun y => chi (G (C.a i)) s(C.v i, y) + chi (G (b i)) s(C.v i, y)) i
  have h2 := C.sum_vset
    (fun y => chi (G (b i)) s(C.v (i + 2), y) + chi (G (C.a i)) s(C.v (i + 2), y)) (i + 1)
  have e2 : ∑ y ∈ C.vset, C.Q b i y = ∑ j ∈ range r, (C.X1 b i j + C.X2 b i j) := by
    simp only [Q, X1, X2, sum_add_distrib] at h1 h2 ⊢
    omega
  rw [e1, ← sum_add_sum_compl C.vset, e2]

omit [Fintype V] in
/-- For `z ∉ V(C)`: `Σᵢ Dᵢ({z}) = Σᵢ (E1 + E2)`, using `bᵢ = β` and
`Σᵢ χ_β(z vᵢ) = Σᵢ χ_β(z v_{i+3})`, `Σᵢ χ_β(z v_{i+2}) = Σᵢ χ_β(z v_{i-1})`. -/
theorem sum_Q (hb : BCond C b β) {z : V} (hz : z ∉ C.vset) :
    ∑ i ∈ range r, C.Q b i z = ∑ i ∈ range r, (C.E1 β z i + C.E2 β z i) := by
  obtain ⟨hbβ, -⟩ := hb.ext z hz
  have hg : ∀ m, (fun m => chi (G β) s(C.v m, z)) (m + r) = (fun m => chi (G β) s(C.v m, z)) m :=
    fun m => by simp only [C.v_per]
  have h3 : ∑ i ∈ range r, chi (G β) s(C.v (i + 3), z) = ∑ i ∈ range r, chi (G β) s(C.v i, z) :=
    per_sum_add (g := fun m => chi (G β) s(C.v m, z)) hg 3
  have h2 : ∑ i ∈ range r, chi (G β) s(C.v (i + 2), z) = ∑ i ∈ range r, chi (G β) s(C.v i, z) :=
    per_sum_add (g := fun m => chi (G β) s(C.v m, z)) hg 2
  have h1 : ∑ i ∈ range r, chi (G β) s(C.v (i + (r - 1)), z) =
      ∑ i ∈ range r, chi (G β) s(C.v i, z) :=
    per_sum_add (g := fun m => chi (G β) s(C.v m, z)) hg (r - 1)
  simp only [Q, E1, E2, hbβ, sum_add_distrib]
  omega

/-- The double count after Eq. (9): `2nr ≤ Σᵢ Dᵢ(V) ≤ 2r² + 2r(n-r) = 2nr`, hence equality
holds in (6) for all `i, j` and in (8), (9) for all `i` and all `z ∉ V(C)`. -/
theorem count (hL : L41 G n r C.vset) (hb : BCond C b β) :
    (∀ i < r, ∀ j < r, C.X1 b i j = 1 ∧ C.X2 b i j = 1) ∧
      ∀ z, z ∉ C.vset → ∀ i < r, C.E1 β z i = 1 ∧ C.E2 β z i = 1 := by
  have hr := hL.r4
  have hT : ∀ i, ∀ j < r, C.X1 b i j + C.X2 b i j ≤ 2 := fun i j hj => by
    have := C.X_le hL hb i hj
    omega
  have hE : ∀ z, z ∉ C.vset → ∀ i, C.E1 β z i ≤ 1 ∧ C.E2 β z i ≤ 1 := fun z hz i => by
    obtain ⟨-, hβ⟩ := hb.ext z hz
    exact ⟨chi_add_le (C.ext_one hL.noDesc rfl hr hz i hβ),
      chi_add_le (C.ext_two hL.noDesc rfl hr hz i hβ)⟩
  have hA : ∀ i ∈ range r, ∑ j ∈ range r, (C.X1 b i j + C.X2 b i j) ≤ 2 * r := fun i _ => by
    have := sum_le_sum fun j hj => hT i j (mem_range.mp hj)
    rwa [sum_const, card_range, smul_eq_mul, Nat.mul_comm] at this
  have hB : ∀ z ∈ C.vsetᶜ, ∑ i ∈ range r, C.Q b i z ≤ 2 * r := fun z hz => by
    rw [C.sum_Q hb (mem_compl.mp hz)]
    have := sum_le_sum fun i (_ : i ∈ range r) => by
      have := hE z (mem_compl.mp hz) i
      exact (by omega : C.E1 β z i + C.E2 β z i ≤ 2)
    rwa [sum_const, card_range, smul_eq_mul, Nat.mul_comm] at this
  have hlow : ∑ _i ∈ range r, 2 * n ≤
      ∑ i ∈ range r, (∑ j ∈ range r, (C.X1 b i j + C.X2 b i j) + ∑ z ∈ C.vsetᶜ, C.Q b i z) :=
    sum_le_sum fun i _ => (C.lower hL hb i).trans_eq (C.sum_D i)
  rw [sum_add_distrib, sum_comm (s := range r) (t := C.vsetᶜ), sum_const, card_range,
    smul_eq_mul] at hlow
  have hcard : C.vsetᶜ.card = n - r := by rw [card_compl, C.card_vset, hL.card_V]
  have hA' := sum_le_sum hA
  have hB' := sum_le_sum hB
  rw [sum_const, card_range, smul_eq_mul] at hA'
  rw [sum_const, hcard, smul_eq_mul] at hB'
  have hid : r * (2 * n) = r * (2 * r) + (n - r) * (2 * r) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL.rn
    rw [Nat.add_sub_cancel_left]
    ring
  have hAeq := eq_of_sum_ge hA (by rw [card_range]; omega)
  have hBeq := eq_of_sum_ge hB (by rw [hcard]; omega)
  refine ⟨fun i hi j hj => ?_, fun z hz i hi => ?_⟩
  · have h := eq_of_sum_ge (s := range r) (c := 2) (fun j hj => hT i j (mem_range.mp hj))
      (by rw [card_range, hAeq i (mem_range.mpr hi)]; omega) j (mem_range.mpr hj)
    have := C.X_le hL hb i hj
    omega
  · have h1 := hBeq z (mem_compl.mpr hz)
    rw [C.sum_Q hb hz] at h1
    have h := eq_of_sum_ge (s := range r) (c := 2) (f := fun i => C.E1 β z i + C.E2 β z i)
      (fun i _ => by have := hE z hz i; omega) (by rw [card_range, h1]; omega) i
      (mem_range.mpr hi)
    have := hE z hz i
    omega

end Count

end RCyc

end Papers.arxiv_2612_38343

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
public import Papers.arxiv_2612_38343.Lem41a

/-!
# Section 4, proof of Lemma 4.1: Claims 4.1 and 4.2

Colours are `Fin n`. Under the hypotheses `L41` of Lemma 4.1:

* `RCyc.recolor`: **Eq. (11)**, `aᵢ ∈ col(e_{i+1})` and `bᵢ ∈ col(eᵢ)`;
* `RCyc.claim_4_1`: **Claim 4.1**, every edge of `C` lies in every `G_c`;
* `RCyc.claim_4_2`: **Claim 4.2**, `r` is even and `vₓ v_y ∈ E(G_c)` iff `x + y` is odd, i.e.
  `G_c[V(C)]` is the complete bipartite graph between the even- and odd-indexed vertices.

The recolouring `φ'(e_{i+1}) = φ(eᵢ)` of the proof of Claim 4.1 is `RCyc.shift`; the
injections with prescribed values used in Claims 4.2 and 4.3 come from `RCyc.exists_recol`.
-/

public section

namespace Papers.arxiv_2612_38343

open SimpleGraph Finset

theorem per_reduce {α : Type*} {f : ℕ → α} {r : ℕ} (hf : ∀ m, f (m + r) = f m) (i k : ℕ) :
    f (i + k) = f (i % r + k) := by
  conv_lhs => rw [← Nat.mod_add_div i r]
  rw [Nat.add_right_comm, per_add_mul hf]

theorem per_ext {α : Type*} {f g : ℕ → α} {r : ℕ} (hr : 0 < r) (hf : ∀ m, f (m + r) = f m)
    (hg : ∀ m, g (m + r) = g m) (h : ∀ m < r, f m = g m) (m : ℕ) : f m = g m := by
  rw [per_mod hf m, per_mod hg m]
  exact h _ (Nat.mod_lt m hr)

/-- `m mod n` as an element of `Fin n`. -/
@[expose] def finMod {n : ℕ} (hn : 0 < n) (m : ℕ) : Fin n := ⟨m % n, Nat.mod_lt m hn⟩

theorem finMod_val {n : ℕ} (hn : 0 < n) (i : Fin n) : finMod hn i = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem finMod_inj {n x y : ℕ} (hn : 0 < n) (hx : x < n) (hy : y < n)
    (h : finMod hn x = finMod hn y) : x = y := by
  have h' := congrArg Fin.val h
  rw [finMod, finMod, Fin.val_mk, Fin.val_mk, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'
  exact h'

theorem exists_perm {n : ℕ} {i j α β : Fin n} (hij : i ≠ j) (hαβ : α ≠ β) :
    ∃ σ : Equiv.Perm (Fin n), σ i = α ∧ σ j = β := by
  refine ⟨(Equiv.swap i α).trans (Equiv.swap (Equiv.swap i α j) β), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne (fun h => hij ((Equiv.swap i α).injective ?_)) hαβ
    rw [Equiv.swap_apply_left]
    exact h
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- An injection `[0, k) → Fin n` (`k ≤ n`) with prescribed values `α ≠ β` at two given
positions `i ≠ j`, taking the value `β` only at `j` on `[0, n)`. -/
theorem exists_col {n k : ℕ} (hk : k ≤ n) {i j α β : Fin n} (hij : i ≠ j) (hαβ : α ≠ β) :
    ∃ c : ℕ → Fin n, (∀ x y, x < k → y < k → c x = c y → x = y) ∧ c i = α ∧ c j = β ∧
      ∀ m < n, c m = β → m = j := by
  obtain ⟨σ, hi, hj⟩ := exists_perm hij hαβ
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  refine ⟨fun m => σ (finMod hn m), fun x y hx hy h => finMod_inj hn (by omega) (by omega)
    (σ.injective h), by simp only [finMod_val, hi], by simp only [finMod_val, hj],
    fun m hm h => finMod_inj hn hm j.isLt ((σ.injective (h.trans hj.symm)).trans
      (finMod_val hn j).symm)⟩

theorem exists_third {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) : ∃ z, z ≠ x ∧ z ≠ y := by
  have hc := card_insert_le x ({y} : Finset (Fin n))
  rw [card_singleton] at hc
  have h : 0 < ({x, y}ᶜ : Finset (Fin n)).card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨z, hz⟩ := card_pos.mp h
  rw [mem_compl, mem_insert, mem_singleton, not_or] at hz
  exact ⟨z, hz⟩

section Basic

variable {V : Type*} {n r : ℕ} {G : Fin n → SimpleGraph V}

theorem RCyc.le_of_surj (C : RCyc G r) (hr : 0 < r) (h : ∀ β, ∃ m, C.a m = β) : n ≤ r := by
  have hsub : (univ : Finset (Fin n)) ⊆ C.aset := fun β _ => (C.mem_aset hr).mpr (h β)
  have hc := card_le_card hsub
  rwa [card_univ, Fintype.card_fin, card_aset] at hc

/-- The recolouring `φ'(e_{i+1}) = φ(eᵢ)` from the proof of Claim 4.1 (colours shifted one
step forward along `C`), valid when `aᵢ ∈ col(e_{i+1})` for all `i`. -/
@[expose] def RCyc.shift (C : RCyc G r) (hr : 0 < r)
    (h : ∀ i, (G (C.a i)).Adj (C.v (i + 1)) (C.v (i + 2))) : RCyc G r where
  v := C.v
  a m := C.a (m + (r - 1))
  v_per := C.v_per
  a_per m := by rw [Nat.add_right_comm, C.a_per]
  v_inj := C.v_inj
  a_inj i j hi hj h' := eq_of_add_mod_eq hi hj ((C.a_eq_iff hr).mp h')
  adj m := by
    have h' := h (m + (r - 1))
    rwa [show m + (r - 1) + 1 = m + r by omega, show m + (r - 1) + 2 = m + 1 + r by omega,
      C.v_per, C.v_per] at h'

@[simp] theorem RCyc.shift_v (C : RCyc G r) (hr : 0 < r)
    (h : ∀ i, (G (C.a i)).Adj (C.v (i + 1)) (C.v (i + 2))) : (C.shift hr h).v = C.v := rfl

@[simp] theorem RCyc.shift_a (C : RCyc G r) (hr : 0 < r)
    (h : ∀ i, (G (C.a i)).Adj (C.v (i + 1)) (C.v (i + 2))) (m : ℕ) :
    (C.shift hr h).a m = C.a (m + (r - 1)) := rfl

end Basic

variable {V : Type*} [DecidableEq V] [Fintype V] {n r : ℕ} {G : Fin n → SimpleGraph V}
  [∀ c, DecidableRel (G c).Adj]

namespace RCyc

omit [∀ c, DecidableRel (G c).Adj] in
theorem vset_univ (C : RCyc G r) (hV : Fintype.card V = n) (hr : r = n) : C.vset = univ :=
  C.vset.eq_univ_of_card (by rw [C.card_vset, hV, hr])

omit [Fintype V] [∀ c, DecidableRel (G c).Adj] in
theorem vset_of_v {C C' : RCyc G r} (h : C'.v = C.v) : C'.vset = C.vset := by
  rw [vset, vset, h]

/-- The colours `bᵢ` of the proof of Lemma 4.1 exist: `bᵢ = b ∉ im(φ)` if some colour is
unused, and otherwise (`r = n`) `bᵢ = a_{i+1}`. -/
theorem exists_bcond (C : RCyc G r) (hL : L41 G n r C.vset) : ∃ b β, BCond C b β := by
  have hr := hL.r4
  by_cases h : ∀ β, ∃ m, C.a m = β
  · have hrn := C.le_of_surj (by omega) h
    have hn := hL.rn
    exact ⟨_, ⟨0, by omega⟩, C.bcond_succ (by omega) (C.vset_univ hL.card_V (by omega)) _⟩
  · push Not at h
    obtain ⟨β, hβ⟩ := h
    exact ⟨_, β, C.bcond_const hβ⟩

/-- **Eq. (11)** (for `i < r`): `aᵢ ∈ col(e_{i+1})` and `bᵢ ∈ col(eᵢ)`. -/
theorem recolor (C : RCyc G r) (hL : L41 G n r C.vset) {b : ℕ → Fin n} {β : Fin n}
    (hb : BCond C b β) {i : ℕ} (hi : i < r) :
    (G (C.a i)).Adj (C.v (i + 1)) (C.v (i + 2)) ∧ (G (b i)).Adj (C.v i) (C.v (i + 1)) := by
  obtain ⟨hX, -⟩ := C.count hL hb
  have hr := hL.r4
  obtain ⟨-, h0⟩ := hX i hi 0 (by omega)
  obtain ⟨-, h1⟩ := hX i hi 1 (by omega)
  rw [X2, Nat.zero_add, Nat.zero_add, chi_diag, Nat.zero_add] at h0
  rw [X2, show 1 + (i + 1) = i + 2 by omega, chi_diag, Nat.add_zero, Nat.add_comm 1 i] at h1
  exact ⟨(adj_of_chi h0).symm, adj_of_chi h1⟩

theorem recolor_a (C : RCyc G r) (hL : L41 G n r C.vset) {b : ℕ → Fin n} {β : Fin n}
    (hb : BCond C b β) (i : ℕ) : (G (C.a i)).Adj (C.v (i + 1)) (C.v (i + 2)) := by
  have hr := hL.r4
  obtain ⟨h, -⟩ := C.recolor hL hb (Nat.mod_lt i (by omega : 0 < r))
  rwa [← per_mod C.a_per, ← per_reduce C.v_per, ← per_reduce C.v_per] at h

/-- The iterated recolouring in the proof of Claim 4.1: after `k` shifts, the colour of
`e_{i+k}` is `φ(eᵢ)`. -/
theorem all_shift (C : RCyc G r) (hL : L41 G n r C.vset) (k : ℕ) :
    ∀ C' : RCyc G r, C'.v = C.v → ∀ i, (G (C'.a i)).Adj (C.v (i + k)) (C.v (i + k + 1)) := by
  have hr := hL.r4
  induction k with
  | zero =>
    intro C' hC' i
    rw [Nat.add_zero, ← hC']
    exact C'.adj i
  | succ k ih =>
    intro C' hC' i
    have hL' : L41 G n r C'.vset := by rwa [vset_of_v hC']
    obtain ⟨b, β, hb⟩ := C'.exists_bcond hL'
    have h := ih (C'.shift (by omega) (C'.recolor_a hL' hb)) (by rw [shift_v, hC']) (i + 1)
    rwa [shift_a, show i + 1 + (r - 1) = i + r by omega, C'.a_per,
      show i + 1 + k = i + (k + 1) by omega] at h

/-- **Claim 4.1**: `col(e) = [n]` for every edge `e` of `C`. -/
theorem claim_4_1 (C : RCyc G r) (hL : L41 G n r C.vset) (c : Fin n) (m : ℕ) :
    (G c).Adj (C.v m) (C.v (m + 1)) := by
  have hr := hL.r4
  by_cases h : ∃ i, C.a i = c
  · obtain ⟨i, rfl⟩ := h
    have hi : i ≤ r * i := Nat.le_mul_of_pos_left i (by omega)
    have h' := C.all_shift hL (m + r * i - i) C rfl i
    rwa [show i + (m + r * i - i) = m + r * i by omega, per_add_mul C.v_per,
      show m + r * i + 1 = m + 1 + r * i by omega, per_add_mul C.v_per] at h'
  · push Not at h
    obtain ⟨-, h'⟩ := C.recolor hL (C.bcond_const h) (Nat.mod_lt m (by omega : 0 < r))
    rwa [← per_mod C.v_per, ← per_reduce C.v_per] at h'

/-- A rotation `v_{m+i}` of `C`, recoloured by any injection `c` on `[0, r)` (possible by
Claim 4.1), is again a rainbow `r`-cycle satisfying the hypotheses of Lemma 4.1. -/
theorem exists_recol (C : RCyc G r) (hL : L41 G n r C.vset) (i : ℕ) (c : ℕ → Fin n)
    (hc : ∀ x y, x < r → y < r → c x = c y → x = y) :
    ∃ C' : RCyc G r, (∀ m, C'.v m = C.v (m + i)) ∧ (∀ m < r, C'.a m = c m) ∧
      L41 G n r C'.vset := by
  have hr := hL.r4
  obtain ⟨C', hv, ha⟩ := RCyc.exists_ofFn (G := G) (by omega) (fun m => C.v (m + i)) c
    (fun x y hx hy h => (C.rot i).v_inj x y hx hy h) hc
    (by simp only [Nat.zero_add]; rw [Nat.add_comm, C.v_per])
    (fun m _ => by rw [Nat.add_right_comm m 1 i]; exact C.claim_4_1 hL (c m) (m + i))
  have hv' : ∀ m, C'.v m = C.v (m + i) :=
    per_ext (by omega) C'.v_per (fun m => by rw [Nat.add_right_comm, C.v_per]) hv
  refine ⟨C', hv', ha, ?_⟩
  have hS : C'.vset = C.vset := by
    rw [C'.vset_eq_of hv, ← C.rot_vset i]
    rfl
  rwa [hS]

omit [DecidableEq V] [Fintype V] [∀ c, DecidableRel (G c).Adj] in
theorem a_ne_of (C : RCyc G r) (hr : 0 < r) {c : ℕ → Fin n} (ha : ∀ m < r, C.a m = c m)
    {β : Fin n} (hβ : ∀ m < r, c m ≠ β) (m : ℕ) : C.a m ≠ β := by
  rw [per_mod C.a_per, ha _ (Nat.mod_lt m hr)]
  exact hβ _ (Nat.mod_lt m hr)

/-- From the proof of Claim 4.2: equality in Eq. (6) for any injection with `φ(eᵢ) = α`,
`bᵢ = β`: `χ_α(vᵢ v_{i+j}) + χ_β(v_{i+2} v_{i+j+1}) = 1`. -/
theorem pair_eq (C : RCyc G r) (hL : L41 G n r C.vset) {α β : Fin n} (hαβ : α ≠ β) (i : ℕ)
    {j : ℕ} (hj : j < r) :
    chi (G α) s(C.v i, C.v (i + j)) + chi (G β) s(C.v (i + 2), C.v (i + j + 1)) = 1 := by
  have hr := hL.r4
  have hn := hL.rn
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
    have := Fin.mk.inj_iff.mp h
    omega
  have h0l : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by
    have := Fin.mk.inj_iff.mp h
    omega
  rcases Nat.lt_or_ge r n with hlt | hge
  · obtain ⟨c, hc, hc0, -, hcβ⟩ := exists_col hn h0l hαβ
    obtain ⟨C', hv, ha, hL'⟩ := C.exists_recol hL i c hc
    have hβ := C'.a_ne_of (by omega) ha (β := β) fun m hm h => by
      have := hcβ m (by omega) h
      rw [Fin.val_mk] at this
      omega
    obtain ⟨hX, -⟩ := C'.count hL' (C'.bcond_const hβ)
    obtain ⟨h, -⟩ := hX 0 (by omega) j hj
    rw [X1, ha 0 (by omega), hc0, hv, hv, hv, hv] at h
    simp only [Nat.zero_add, Nat.add_zero] at h
    rwa [Nat.add_comm j i, Nat.add_comm 2 i, show j + 1 + i = i + j + 1 by omega] at h
  · obtain ⟨c, hc, hc0, hc1, -⟩ := exists_col hn h01 hαβ
    obtain ⟨C', hv, ha, hL'⟩ := C.exists_recol hL i c hc
    obtain ⟨hX, -⟩ := C'.count hL'
      (C'.bcond_succ (by omega) (C'.vset_univ hL'.card_V (by omega)) β)
    obtain ⟨h, -⟩ := hX 0 (by omega) j hj
    rw [X1, ha 0 (by omega), hc0, hv, hv, hv, hv] at h
    simp only [Nat.zero_add, Nat.add_zero] at h
    rw [ha 1 (by omega), hc1] at h
    rwa [Nat.add_comm j i, Nat.add_comm 2 i, show j + 1 + i = i + j + 1 by omega] at h

/-- From the proof of Claim 4.2: `h_c = 1` for every colour `c`. -/
theorem pair_one (C : RCyc G r) (hL : L41 G n r C.vset) (c : Fin n) (i : ℕ) {j : ℕ}
    (hj : j < r) :
    chi (G c) s(C.v i, C.v (i + j)) + chi (G c) s(C.v (i + 2), C.v (i + j + 1)) = 1 := by
  have hn : 3 ≤ n := by have := hL.r4; have := hL.rn; omega
  obtain ⟨β, hβ, -⟩ := exists_third hn c c
  obtain ⟨γ, hγc, hγβ⟩ := exists_third hn c β
  have h1 := C.pair_eq hL hβ.symm i hj
  have h2 := C.pair_eq hL hγβ i hj
  have h3 := C.pair_eq hL hγc i hj
  omega

/-- The induction in the proof of Claim 4.2: `vᵢ v_{i+d} ∈ E(G_c)` iff `d` is odd
(`1 ≤ d < r`). -/
theorem adj_dist (C : RCyc G r) (hL : L41 G n r C.vset) (c : Fin n) (d : ℕ) :
    1 ≤ d → d < r → ∀ i, ((G c).Adj (C.v i) (C.v (i + d)) ↔ d % 2 = 1) := by
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro _ hd i
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [Nat.zero_add]
      exact iff_of_true (C.claim_4_1 hL c i) rfl
    · have h1 := C.pair_one hL c i hd
      have h2 := ih hd0 (by omega) (i + 2)
      rw [show i + 2 + d = i + (d + 1) + 1 by omega] at h2
      constructor
      · intro ha
        have e1 := chi_of_adj ha
        have hb : ¬ (G c).Adj (C.v (i + 2)) (C.v (i + (d + 1) + 1)) := fun hb => by
          have := chi_of_adj hb
          omega
        have := mt h2.mpr hb
        omega
      · intro hpar
        by_contra ha
        have e1 := chi_of_not_adj ha
        have := h2.mp (adj_of_chi (by omega))
        omega

theorem even_r (C : RCyc G r) (hL : L41 G n r C.vset) : r % 2 = 0 := by
  have hr := hL.r4
  have hc : 0 < n := by have := hL.rn; omega
  have h := C.claim_4_1 hL ⟨0, hc⟩ (0 + (r - 1))
  rw [show 0 + (r - 1) + 1 = 0 + r by omega, C.v_per] at h
  have := (C.adj_dist hL ⟨0, hc⟩ (r - 1) (by omega) (by omega) 0).mp h.symm
  omega

theorem adj_lt (C : RCyc G r) (hL : L41 G n r C.vset) (c : Fin n) {x y : ℕ} (hx : x < r)
    (hy : y < r) : (G c).Adj (C.v x) (C.v y) ↔ (x + y) % 2 = 1 := by
  rcases Nat.lt_trichotomy x y with h | rfl | h
  · have := C.adj_dist hL c (y - x) (by omega) (by omega) x
    rw [show x + (y - x) = y by omega] at this
    rw [this]
    omega
  · exact iff_of_false ((G c).irrefl) (by omega)
  · have := C.adj_dist hL c (x - y) (by omega) (by omega) y
    rw [show y + (x - y) = x by omega] at this
    rw [adj_comm, this]
    omega

/-- **Claim 4.2**: `r` is even, and for every colour `c`, `vₓ v_y ∈ E(G_c)` iff `x + y` is odd;
that is, `G_c[V(C)] = K_{A₀,B₀}` for the even- and odd-indexed vertex classes. -/
theorem claim_4_2 (C : RCyc G r) (hL : L41 G n r C.vset) :
    Even r ∧ ∀ c x y, (G c).Adj (C.v x) (C.v y) ↔ (x + y) % 2 = 1 := by
  have hr := hL.r4
  have he := C.even_r hL
  refine ⟨Nat.even_iff.mpr he, fun c x y => ?_⟩
  have hd : 2 ∣ r := Nat.dvd_of_mod_eq_zero he
  rw [per_mod C.v_per x, per_mod C.v_per y,
    C.adj_lt hL c (Nat.mod_lt x (by omega)) (Nat.mod_lt y (by omega))]
  have h1 := Nat.mod_mod_of_dvd x hd
  have h2 := Nat.mod_mod_of_dvd y hd
  omega

end RCyc

end Papers.arxiv_2612_38343

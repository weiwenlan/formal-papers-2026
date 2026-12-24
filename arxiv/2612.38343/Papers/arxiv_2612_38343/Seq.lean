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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Periodic sequences and rainbow cyclic sequences

Proof infrastructure (no statement of the paper is proved here).

A rainbow `r`-cycle `v₀ v₁ ⋯ v_{r-1} v₀` with colours `a₀, …, a_{r-1}` (edge `vₘ vₘ₊₁` has
colour `aₘ`) is encoded as a pair of `r`-periodic sequences `v : ℕ → V`, `a : ℕ → ι`
(`RCyc G r`); subscripts "modulo `r`" in the paper become plain natural-number indices. The
bridge to Mathlib walks is in `Bridge.lean`.
-/

public section

namespace Papers.arxiv_2612_38343

open Finset

variable {V ι α β : Type*}

section Periodic

variable {f : ℕ → α} {r : ℕ}

theorem per_add_mul (hf : ∀ m, f (m + r) = f m) (m q : ℕ) : f (m + r * q) = f m := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hf, ih]

theorem per_mod (hf : ∀ m, f (m + r) = f m) (m : ℕ) : f m = f (m % r) := by
  conv_lhs => rw [← Nat.mod_add_div m r]
  exact per_add_mul hf _ _

theorem per_eq_of_mod_eq (hf : ∀ m, f (m + r) = f m) {x y : ℕ} (h : x % r = y % r) :
    f x = f y := by
  rw [per_mod hf x, per_mod hf y, h]

theorem per_image_succ [DecidableEq α] (hf : ∀ m, f (m + r) = f m) (k : ℕ) :
    (range r).image (fun m => f (m + (k + 1))) = (range r).image (fun m => f (m + k)) := by
  ext x
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩
    by_cases h : m + 1 < r
    · exact ⟨m + 1, h, congrArg f (by omega)⟩
    · refine ⟨0, by omega, ?_⟩
      rw [show m + (k + 1) = 0 + k + r by omega, hf]
  · rintro ⟨m, hm, rfl⟩
    rcases m with _ | m
    · refine ⟨r - 1, by omega, ?_⟩
      rw [show r - 1 + (k + 1) = 0 + k + r by omega, hf]
    · exact ⟨m, by omega, congrArg f (by omega)⟩

theorem per_image_add [DecidableEq α] (hf : ∀ m, f (m + r) = f m) (k : ℕ) :
    (range r).image (fun m => f (m + k)) = (range r).image f := by
  induction k with
  | zero => simp
  | succ k ih => rw [per_image_succ hf, ih]

theorem per_sum_succ [AddCommMonoid β] {g : ℕ → β} (hg : ∀ m, g (m + r) = g m) (k : ℕ) :
    ∑ m ∈ range r, g (m + (k + 1)) = ∑ m ∈ range r, g (m + k) := by
  rcases r with _ | r
  · simp
  · rw [sum_range_succ, sum_range_succ']
    have h : g (r + (k + 1)) = g (0 + k) := by
      rw [show r + (k + 1) = 0 + k + (r + 1) by omega, hg]
    rw [h]
    congr 1
    exact sum_congr rfl fun m _ => congrArg g (by omega)

theorem per_sum_add [AddCommMonoid β] {g : ℕ → β} (hg : ∀ m, g (m + r) = g m) (k : ℕ) :
    ∑ m ∈ range r, g (m + k) = ∑ m ∈ range r, g m := by
  induction k with
  | zero => simp
  | succ k ih => rw [per_sum_succ hg, ih]

end Periodic

theorem mod_eq_of_lt_two_mul {x r : ℕ} (h : x < 2 * r) :
    x % r = if x < r then x else x - r := by
  split_ifs with h'
  · exact Nat.mod_eq_of_lt h'
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem eq_of_add_mod_eq {i j k r : ℕ} (hi : i < r) (hj : j < r)
    (h : (i + k) % r = (j + k) % r) : i = j := by
  have h' : i ≡ j [MOD r] := Nat.ModEq.add_right_cancel' k h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h'

theorem succ_mod_cases {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (m + 1) % k = m % k + 1 ∨ (m % k + 1 = k ∧ (m + 1) % k = 0) := by
  rw [← Nat.mod_add_mod]
  have := Nat.mod_lt m hk
  by_cases h : m % k + 1 < k
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · have h' : m % k + 1 = k := by omega
    rw [h', Nat.mod_self]
    exact Or.inr ⟨rfl, rfl⟩

/-- A rainbow `r`-cycle in the collection `G`, as `r`-periodic vertex and colour sequences:
the edge `v m v (m+1)` lies in `G (a m)`; `v` and `a` are injective on `[0, r)`. -/
structure RCyc (G : ι → SimpleGraph V) (r : ℕ) where
  /-- The vertices `v₀, v₁, …` (period `r`). -/
  v : ℕ → V
  /-- The colours `a₀, a₁, …` (period `r`); `aₘ` is the colour of `vₘ vₘ₊₁`. -/
  a : ℕ → ι
  v_per : ∀ m, v (m + r) = v m
  a_per : ∀ m, a (m + r) = a m
  v_inj : ∀ i j, i < r → j < r → v i = v j → i = j
  a_inj : ∀ i j, i < r → j < r → a i = a j → i = j
  adj : ∀ m, (G (a m)).Adj (v m) (v (m + 1))

/-- A rainbow path of order `l`: `v` injective on `[0, l)`, colours injective on `[0, l - 1)`,
and the edge `v m v (m+1)` lies in `G (a m)` for `m + 1 < l`. -/
structure RPath (G : ι → SimpleGraph V) (l : ℕ) where
  /-- The vertices `v₀, …, v_{l-1}`. -/
  v : ℕ → V
  /-- The colours; `aₘ` is the colour of `vₘ vₘ₊₁`. -/
  a : ℕ → ι
  v_inj : ∀ i j, i < l → j < l → v i = v j → i = j
  a_inj : ∀ i j, i + 1 < l → j + 1 < l → a i = a j → i = j
  adj : ∀ m, m + 1 < l → (G (a m)).Adj (v m) (v (m + 1))

namespace RCyc

variable {G : ι → SimpleGraph V} {r : ℕ} (C : RCyc G r)

theorem v_eq_iff (hr : 0 < r) {x y : ℕ} : C.v x = C.v y ↔ x % r = y % r := by
  constructor
  · intro h
    rw [per_mod C.v_per x, per_mod C.v_per y] at h
    exact C.v_inj _ _ (Nat.mod_lt _ hr) (Nat.mod_lt _ hr) h
  · exact per_eq_of_mod_eq C.v_per

theorem a_eq_iff (hr : 0 < r) {x y : ℕ} : C.a x = C.a y ↔ x % r = y % r := by
  constructor
  · intro h
    rw [per_mod C.a_per x, per_mod C.a_per y] at h
    exact C.a_inj _ _ (Nat.mod_lt _ hr) (Nat.mod_lt _ hr) h
  · exact per_eq_of_mod_eq C.a_per

theorem v_eq_iff_lt {x y : ℕ} (hx : x < 2 * r) (hy : y < 2 * r) :
    C.v x = C.v y ↔ x = y ∨ x = y + r ∨ y = x + r := by
  rw [C.v_eq_iff (by omega), mod_eq_of_lt_two_mul hx, mod_eq_of_lt_two_mul hy]
  split_ifs <;> omega

theorem a_eq_iff_lt {x y : ℕ} (hx : x < 2 * r) (hy : y < 2 * r) :
    C.a x = C.a y ↔ x = y ∨ x = y + r ∨ y = x + r := by
  rw [C.a_eq_iff (by omega), mod_eq_of_lt_two_mul hx, mod_eq_of_lt_two_mul hy]
  split_ifs <;> omega

theorem ne_succ (m : ℕ) : C.v m ≠ C.v (m + 1) := (C.adj m).ne

/-- Rotation: start the cycle at `v k`. -/
@[expose] def rot (k : ℕ) : RCyc G r where
  v m := C.v (m + k)
  a m := C.a (m + k)
  v_per m := by rw [Nat.add_right_comm, C.v_per]
  a_per m := by rw [Nat.add_right_comm, C.a_per]
  v_inj i j hi hj h := eq_of_add_mod_eq hi hj ((C.v_eq_iff (by omega)).mp h)
  a_inj i j hi hj h := eq_of_add_mod_eq hi hj ((C.a_eq_iff (by omega)).mp h)
  adj m := by
    rw [Nat.add_right_comm m 1 k]
    exact C.adj (m + k)

@[simp] theorem rot_v (k m : ℕ) : (C.rot k).v m = C.v (m + k) := rfl

@[simp] theorem rot_a (k m : ℕ) : (C.rot k).a m = C.a (m + k) := rfl

section VSets

variable [DecidableEq V]

/-- The vertex set `V(C)`. -/
@[expose] def vset : Finset V := (range r).image C.v

theorem rot_vset (k : ℕ) : (C.rot k).vset = C.vset := per_image_add C.v_per k

theorem mem_vset (hr : 0 < r) {x : V} : x ∈ C.vset ↔ ∃ m, C.v m = x := by
  simp only [vset, mem_image, mem_range]
  constructor
  · rintro ⟨m, -, rfl⟩
    exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m % r, Nat.mod_lt _ hr, (per_mod C.v_per m).symm⟩

theorem v_mem_vset (hr : 0 < r) (m : ℕ) : C.v m ∈ C.vset := (C.mem_vset hr).mpr ⟨m, rfl⟩

theorem card_vset : C.vset.card = r := by
  rw [vset, card_image_of_injOn, card_range]
  intro i hi j hj h
  exact C.v_inj i j (mem_range.mp hi) (mem_range.mp hj) h

theorem vset_eq_of {w : ℕ → V} (h : ∀ m < r, C.v m = w m) : C.vset = (range r).image w :=
  image_congr fun m hm => h m (mem_range.mp hm)

end VSets

section ASets

variable [DecidableEq ι]

/-- The set of colours used by `C`. -/
@[expose] def aset : Finset ι := (range r).image C.a

theorem rot_aset (k : ℕ) : (C.rot k).aset = C.aset := per_image_add C.a_per k

theorem mem_aset (hr : 0 < r) {x : ι} : x ∈ C.aset ↔ ∃ m, C.a m = x := by
  simp only [aset, mem_image, mem_range]
  constructor
  · rintro ⟨m, -, rfl⟩
    exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m % r, Nat.mod_lt _ hr, (per_mod C.a_per m).symm⟩

theorem a_mem_aset (hr : 0 < r) (m : ℕ) : C.a m ∈ C.aset := (C.mem_aset hr).mpr ⟨m, rfl⟩

theorem card_aset : C.aset.card = r := by
  rw [aset, card_image_of_injOn, card_range]
  intro i hi j hj h
  exact C.a_inj i j (mem_range.mp hi) (mem_range.mp hj) h

theorem aset_eq_of {c : ℕ → ι} (h : ∀ m < r, C.a m = c m) : C.aset = (range r).image c :=
  image_congr fun m hm => h m (mem_range.mp hm)

end ASets

/-- Distinct positions of an `r`-cycle (`r ≥ 3`) carry distinct edges. -/
theorem pe_inj (hr : 3 ≤ r) {i j : ℕ} (hi : i < r) (hj : j < r)
    (h : s(C.v i, C.v (i + 1)) = s(C.v j, C.v (j + 1))) : i = j := by
  rw [Sym2.eq_iff, C.v_eq_iff_lt (by omega) (by omega), C.v_eq_iff_lt (by omega) (by omega),
    C.v_eq_iff_lt (by omega) (by omega), C.v_eq_iff_lt (by omega) (by omega)] at h
  omega

end RCyc

theorem ofFn_adj_aux {G : ι → SimpleGraph V} {k : ℕ} (hk : 0 < k) {w : ℕ → V} {c : ℕ → ι}
    (hwk : w k = w 0) (hadj : ∀ m < k, (G (c m)).Adj (w m) (w (m + 1))) (m : ℕ) :
    (G (c (m % k))).Adj (w (m % k)) (w ((m + 1) % k)) := by
  rcases succ_mod_cases hk m with h | ⟨h1, h2⟩
  · rw [h]
    exact hadj _ (Nat.mod_lt _ hk)
  · rw [h2, ← hwk]
    have := hadj _ (Nat.mod_lt m hk)
    rwa [h1] at this

/-- Build a rainbow `k`-cycle from its first `k` vertices and colours. -/
theorem RCyc.exists_ofFn {G : ι → SimpleGraph V} {k : ℕ} (hk : 0 < k) (w : ℕ → V) (c : ℕ → ι)
    (hw : ∀ i j, i < k → j < k → w i = w j → i = j)
    (hc : ∀ i j, i < k → j < k → c i = c j → i = j) (hwk : w k = w 0)
    (hadj : ∀ m < k, (G (c m)).Adj (w m) (w (m + 1))) :
    ∃ C : RCyc G k, (∀ m < k, C.v m = w m) ∧ ∀ m < k, C.a m = c m := by
  refine ⟨⟨fun m => w (m % k), fun m => c (m % k), fun m => by rw [Nat.add_mod_right],
    fun m => by rw [Nat.add_mod_right], fun i j hi hj h => ?_, fun i j hi hj h => ?_,
    ofFn_adj_aux hk hwk hadj⟩, fun m hm => congrArg w (Nat.mod_eq_of_lt hm),
    fun m hm => congrArg c (Nat.mod_eq_of_lt hm)⟩
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    exact hw i j hi hj h
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    exact hc i j hi hj h

end Papers.arxiv_2612_38343

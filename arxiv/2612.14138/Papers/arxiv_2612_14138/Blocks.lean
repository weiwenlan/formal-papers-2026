module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyuan Xie, "Slicing the hypercube
   requires n^{8/9} hyperplanes", arXiv:2612.14138 (v1), https://arxiv.org/abs/2612.14138.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reserved coordinates: at most one sign pattern meets the free cube

The penultimate paragraphs of the proof of Lemma 4 of Xie (`arXiv:2612.14138v1`): for a row
moved to `K₂`, the reserved coefficients `c₀, …, c_{h-1}` decrease in absolute value by factors
greater than four, and the last one exceeds four times the `ℓ¹` norm `U` of the coefficients on
the remaining free coordinates. After conditioning on all other signs, at most one pattern of the
`h` reserved signs permits the hyperplane to meet the free cube.

## Main declarations

- `sum_Ico_abs_add_lt_of_four_mul_lt`: the factor-four decrease implies the superincreasing
  bound `∑_{l < l' < h} |c_{l'}| + U < |c_l|`.
- `sign_pattern_unique`: under the superincreasing bound, two sign patterns `w, w' ∈ {±1}^h`
  that both reach the same value with free coordinates in `[-1, 1]` coincide.
- `sign_pattern_unique_of_four_mul_lt`: the combination of the two.
-/

namespace Papers.arxiv_2612_14138

public section

open Finset

/-- Auxiliary bound: with a factor-four decrease, `∑_{l ≤ l' < h} |c_{l'}| + U ≤ (4/3) |c_l|`. -/
theorem sum_Ico_abs_add_le {c : ℕ → ℝ} {h : ℕ} {U : ℝ}
    (hdec : ∀ l, l + 1 < h → 4 * |c (l + 1)| < |c l|) (hlast : 4 * U < |c (h - 1)|) :
    ∀ m, ∀ l, l + m + 1 = h → ∑ l' ∈ Ico l h, |c l'| + U ≤ 4 / 3 * |c l| := by
  intro m
  induction m with
  | zero =>
    intro l hl
    have hlh : l = h - 1 := by omega
    have hIco : Ico l h = {l} := by
      rw [show h = l + 1 by omega, Nat.Ico_succ_singleton]
    rw [hIco, sum_singleton]
    rw [← hlh] at hlast
    linarith [abs_nonneg (c l)]
  | succ m ih =>
    intro l hl
    have hlt : l < h := by omega
    rw [sum_eq_sum_Ico_succ_bot hlt]
    have := ih (l + 1) (by omega)
    have := hdec l (by omega)
    linarith

/-- The factor-four decrease of the reserved coefficients, together with `4 U < |c_{h-1}|`,
gives the superincreasing bound `∑_{l < l' < h} |c_{l'}| + U < |c_l|` for every `l < h`. -/
theorem sum_Ico_abs_add_lt_of_four_mul_lt {c : ℕ → ℝ} {h : ℕ} {U : ℝ}
    (hdec : ∀ l, l + 1 < h → 4 * |c (l + 1)| < |c l|) (hlast : 4 * U < |c (h - 1)|) :
    ∀ l < h, ∑ l' ∈ Ico (l + 1) h, |c l'| + U < |c l| := by
  intro l hl
  rcases Nat.lt_or_ge (l + 1) h with hlt | hge
  · have h1 := sum_Ico_abs_add_le hdec hlast (h - (l + 1) - 1) (l + 1) (by omega)
    have h2 := hdec l hlt
    have h3 : 0 ≤ |c (l + 1)| := abs_nonneg _
    linarith
  · have hlh : l = h - 1 := by omega
    rw [Ico_eq_empty (by omega), sum_empty, zero_add]
    rw [← hlh] at hlast
    have : 0 ≤ U ∨ U < 0 := le_or_gt 0 U
    rcases this with hU | hU
    · linarith
    · linarith [abs_nonneg (c l)]

theorem abs_sub_le_two {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    |a - b| ≤ 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem abs_sub_eq_two {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hab : a ≠ b) :
    |a - b| = 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | (exact absurd rfl hab) |
    norm_num

/-- Bound on the free part: `|∑ uⱼ (yⱼ - y'ⱼ)| ≤ 2 ∑ |uⱼ|` for `y, y' ∈ [-1, 1]^φ`. -/
theorem abs_sum_mul_sub_le {φ : Type*} [Fintype φ] (u y y' : φ → ℝ) (hy : ∀ j, |y j| ≤ 1)
    (hy' : ∀ j, |y' j| ≤ 1) : |∑ j, u j * (y j - y' j)| ≤ 2 * ∑ j, |u j| := by
  calc |∑ j, u j * (y j - y' j)| ≤ ∑ j, |u j * (y j - y' j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, 2 * |u j| := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have : |y j - y' j| ≤ 2 := by
          have := abs_sub (y j) (y' j)
          linarith [hy j, hy' j]
        nlinarith [abs_nonneg (u j)]
    _ = 2 * ∑ j, |u j| := by rw [mul_sum]

/-- Bound on the tail of the reserved part: `|∑_{l ∈ s} c_l (w_l - w'_l)| ≤ 2 ∑_{l ∈ s} |c_l|`
for sign vectors `w, w'`. -/
theorem abs_sum_mul_sign_sub_le (s : Finset ℕ) (c w w' : ℕ → ℝ)
    (hw : ∀ l, w l = 1 ∨ w l = -1) (hw' : ∀ l, w' l = 1 ∨ w' l = -1) :
    |∑ l ∈ s, c l * (w l - w' l)| ≤ 2 * ∑ l ∈ s, |c l| := by
  calc |∑ l ∈ s, c l * (w l - w' l)| ≤ ∑ l ∈ s, |c l * (w l - w' l)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ s, 2 * |c l| := by
        refine sum_le_sum fun l _ => ?_
        rw [abs_mul]
        nlinarith [abs_nonneg (c l), abs_sub_le_two (hw l) (hw' l)]
    _ = 2 * ∑ l ∈ s, |c l| := by rw [mul_sum]

/-- If `a + ∑_{l ∈ s} c_l (w_l - w'_l) + ∑ⱼ uⱼ (yⱼ - y'ⱼ) = 0` for sign patterns `w, w'` and
`y, y' ∈ [-1, 1]^φ`, then `|a| ≤ 2 ∑_{l ∈ s} |c_l| + 2 ∑ⱼ |uⱼ|`. -/
theorem abs_le_of_add_sum_eq_zero {φ : Type*} [Fintype φ] (s : Finset ℕ) (c : ℕ → ℝ)
    (u : φ → ℝ) {w w' : ℕ → ℝ} (hw : ∀ l, w l = 1 ∨ w l = -1)
    (hw' : ∀ l, w' l = 1 ∨ w' l = -1) {y y' : φ → ℝ} (hy : ∀ j, |y j| ≤ 1)
    (hy' : ∀ j, |y' j| ≤ 1) {a : ℝ}
    (h0 : a + ∑ l ∈ s, c l * (w l - w' l) + ∑ j, u j * (y j - y' j) = 0) :
    |a| ≤ 2 * ∑ l ∈ s, |c l| + 2 * ∑ j, |u j| := by
  have hsplit : a = -(∑ l ∈ s, c l * (w l - w' l) + ∑ j, u j * (y j - y' j)) := by
    linarith
  rw [hsplit, abs_neg]
  exact (abs_add_le _ _).trans (add_le_add (abs_sum_mul_sign_sub_le s c w w' hw hw')
    (abs_sum_mul_sub_le u y y' hy hy'))

/-- **At most one sign pattern.** Let the reserved coefficients `c₀, …, c_{h-1}` satisfy the
superincreasing bound `∑_{l < l' < h} |c_{l'}| + ∑ⱼ |uⱼ| < |c_l|`. If two sign patterns
`w, w' ∈ {±1}^h`, completed by free coordinates `y, y' ∈ [-1, 1]^φ`, give the same value of
`∑_{l < h} c_l w_l + ∑ⱼ uⱼ yⱼ`, then `w_l = w'_l` for every `l < h`. -/
theorem sign_pattern_unique {φ : Type*} [Fintype φ] {c : ℕ → ℝ} {h : ℕ} (u : φ → ℝ)
    (hc : ∀ l < h, ∑ l' ∈ Ico (l + 1) h, |c l'| + ∑ j, |u j| < |c l|)
    {w w' : ℕ → ℝ} (hw : ∀ l, w l = 1 ∨ w l = -1) (hw' : ∀ l, w' l = 1 ∨ w' l = -1)
    {y y' : φ → ℝ} (hy : ∀ j, |y j| ≤ 1) (hy' : ∀ j, |y' j| ≤ 1)
    (heq : ∑ l ∈ range h, c l * w l + ∑ j, u j * y j =
      ∑ l ∈ range h, c l * w' l + ∑ j, u j * y' j) :
    ∀ l < h, w l = w' l := by
  by_contra hne
  push Not at hne
  classical
  let l₀ := Nat.find hne
  obtain ⟨hl₀h, hl₀ne⟩ : l₀ < h ∧ w l₀ ≠ w' l₀ := Nat.find_spec hne
  have hmin : ∀ l < l₀, w l = w' l := by
    intro l hl
    by_contra hwl
    exact Nat.find_min hne hl ⟨by omega, hwl⟩
  have hdiff : ∑ l ∈ range h, c l * (w l - w' l) + ∑ j, u j * (y j - y' j) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    linarith
  have hhead : ∑ l ∈ range l₀, c l * (w l - w' l) = 0 :=
    sum_eq_zero fun l hl => by rw [hmin l (mem_range.mp hl), sub_self, mul_zero]
  rw [← sum_range_add_sum_Ico _ hl₀h.le, hhead, zero_add, sum_eq_sum_Ico_succ_bot hl₀h]
    at hdiff
  have hkey := abs_le_of_add_sum_eq_zero (Ico (l₀ + 1) h) c u hw hw' hy hy' hdiff
  rw [abs_mul, abs_sub_eq_two (hw l₀) (hw' l₀) hl₀ne] at hkey
  linarith [hc l₀ hl₀h]

/-- The combination used in the proof of Lemma 4: if the reserved coefficients decrease by
factors greater than four and the last exceeds four times `∑ⱼ |uⱼ|`, then at most one sign
pattern on the reserved coordinates lets the hyperplane meet the free cube. -/
theorem sign_pattern_unique_of_four_mul_lt {φ : Type*} [Fintype φ] {c : ℕ → ℝ} {h : ℕ}
    (u : φ → ℝ) (hdec : ∀ l, l + 1 < h → 4 * |c (l + 1)| < |c l|)
    (hlast : 4 * ∑ j, |u j| < |c (h - 1)|)
    {w w' : ℕ → ℝ} (hw : ∀ l, w l = 1 ∨ w l = -1) (hw' : ∀ l, w' l = 1 ∨ w' l = -1)
    {y y' : φ → ℝ} (hy : ∀ j, |y j| ≤ 1) (hy' : ∀ j, |y' j| ≤ 1)
    (heq : ∑ l ∈ range h, c l * w l + ∑ j, u j * y j =
      ∑ l ∈ range h, c l * w' l + ∑ j, u j * y' j) :
    ∀ l < h, w l = w' l :=
  sign_pattern_unique u (sum_Ico_abs_add_lt_of_four_mul_lt hdec hlast) hw hw' hy hy' heq

/-- Non-vacuity of `sign_pattern_unique_of_four_mul_lt`: its hypotheses hold jointly for
`h = 2`, `c = (20, 4)`, one free coordinate with `u = 1/2`, and two equal patterns. -/
example : ∀ l < 2, (fun _ : ℕ => (1 : ℝ)) l = (fun _ : ℕ => (1 : ℝ)) l := by
  refine sign_pattern_unique_of_four_mul_lt (c := fun l => if l = 0 then 20 else 4)
    (fun _ : Fin 1 => (1 / 2 : ℝ)) ?_ ?_ (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)
    (y := fun _ => 0) (y' := fun _ => 0) ?_ ?_ rfl
  · intro l hl
    obtain rfl : l = 0 := by omega
    norm_num
  · norm_num
  · intro j
    norm_num
  · intro j
    norm_num

end

end Papers.arxiv_2612_14138

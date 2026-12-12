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

public import Papers.arxiv_2612_14138.Defs

/-!
# Faces of the cube and the final unsliced-edge argument

Section 2 and the last paragraph of Section 5 of Xie (`arXiv:2612.14138v1`).

## Main declarations

- `Hyperplane.faceOffset`, `Hyperplane.eval_eq_face`: fixing the coordinates in `N₂ = [n] \ N₁`
  to `w`, the equation of `H` on the face becomes `⟨v, x⟩ = λ` with `v = a|_{N₁}` and
  `λ = b - ⟨a|_{N₂}, w⟩` (Section 2).
- `exists_normal_ne_zero_preserving`: the coefficients of a hyperplane can be perturbed to be
  nonzero while preserving every strict cut of an edge (Section 2).
- `MissesFace`, `not_slices_of_missesFace`: a hyperplane missing a face slices no edge of it.
- `not_slicesAllEdges_of_face`: the closing argument of Section 5. If the hyperplanes outside
  `K₁` miss a face, and every row `i ∈ K₁` has a gap `σ √hᵢ` at a point `X` of the face, a
  rounding error at most `C W √(hᵢ L)` at a vertex `y` of the face, coefficients
  `|vᵢⱼ| ≤ W √hᵢ`, and `C W √L + 2 W < σ`, then the edge of the face at `y` in any free
  direction is unsliced.
-/

namespace Papers.arxiv_2612_14138

public section

open Finset

namespace Hyperplane

variable {n : ℕ}

/-- The offset `λ = b - ⟨a|_{N₂}, w⟩` of `H` on the face where the coordinates outside `N₁` are
fixed to `w` (Section 2). -/
def faceOffset (H : Hyperplane n) (N₁ : Finset (Fin n)) (w : Fin n → ℝ) : ℝ :=
  H.offset - ∑ j ∈ N₁ᶜ, H.normal j * w j

/-- On the face where the coordinates outside `N₁` are fixed to `w`, the equation of `H` is
`⟨a|_{N₁}, x⟩ = λ` (Section 2). -/
theorem eval_eq_face (H : Hyperplane n) (N₁ : Finset (Fin n)) (w x : Fin n → ℝ)
    (hx : ∀ j ∉ N₁, x j = w j) :
    H.eval x = (∑ j ∈ N₁, H.normal j * x j) - H.faceOffset N₁ w := by
  have hsplit := Finset.sum_add_sum_compl N₁ (fun j => H.normal j * x j)
  have hc : ∑ j ∈ N₁ᶜ, H.normal j * x j = ∑ j ∈ N₁ᶜ, H.normal j * w j :=
    Finset.sum_congr rfl fun j hj => by rw [hx j (Finset.mem_compl.mp hj)]
  rw [eval, faceOffset, ← hsplit, hc]
  ring

theorem eval_update (H : Hyperplane n) (x : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    H.eval (Function.update x j t) = H.eval x + H.normal j * (t - x j) := by
  have key : ∀ i, H.normal i * Function.update x j t i =
      H.normal i * x i + (Pi.single j (H.normal j * (t - x j)) : Fin n → ℝ) i := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, Pi.single_eq_same]
      ring
    · simp [Function.update_of_ne hij, Pi.single_eq_of_ne hij]
  rw [eval, eval, Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib,
    Finset.sum_pi_single', ite_eq_left (Finset.mem_univ _)]
  ring

theorem eval_flip (H : Hyperplane n) (x : Fin n → ℝ) (j : Fin n) :
    H.eval (flip x j) = H.eval x - 2 * (H.normal j * x j) := by
  rw [flip, eval_update]
  ring

end Hyperplane

/-! ### Perturbing the coefficients to be nonzero -/

/-- The vertex of `{-1, 1}^n` with sign pattern `s`. -/
def signVertex {n : ℕ} (s : Fin n → Bool) : Fin n → ℝ := fun i => if s i then 1 else -1

theorem exists_signVertex {n : ℕ} {x : Fin n → ℝ} (hx : IsVertex x) :
    ∃ s, x = signVertex s := by
  refine ⟨fun i => decide (x i = 1), funext fun i => ?_⟩
  rcases hx i with h | h <;> simp [signVertex, h]

theorem abs_le_one_of_isVertex {n : ℕ} {x : Fin n → ℝ} (hx : IsVertex x) (i : Fin n) :
    |x i| ≤ 1 := by
  rcases hx i with h | h <;> simp [h]

/-- A uniform positive lower bound for the nonzero values of an affine form at the vertices. -/
theorem exists_pos_le_abs_eval {n : ℕ} (H : Hyperplane n) :
    ∃ δ > 0, ∀ x, IsVertex x → H.eval x ≠ 0 → δ ≤ |H.eval x| := by
  classical
  set S : Finset ℝ := ((Finset.univ : Finset (Fin n → Bool)).image
    fun s => |H.eval (signVertex s)|).filter (0 < ·) with hS
  by_cases hne : S.Nonempty
  · have hSpos : ∀ m ∈ S, 0 < m := by
      intro m hm
      rw [hS, Finset.mem_filter] at hm
      obtain ⟨-, hpos⟩ := hm
      exact hpos
    refine ⟨S.min' hne, hSpos _ (S.min'_mem hne), ?_⟩
    · intro x hx hx0
      obtain ⟨s, rfl⟩ := exists_signVertex hx
      apply S.min'_le
      rw [hS, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨s, Finset.mem_univ _, rfl⟩, abs_pos.mpr hx0⟩
  · refine ⟨1, one_pos, fun x hx hx0 => absurd ?_ hne⟩
    obtain ⟨s, rfl⟩ := exists_signVertex hx
    refine ⟨|H.eval (signVertex s)|, ?_⟩
    rw [hS, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨s, Finset.mem_univ _, rfl⟩, abs_pos.mpr hx0⟩

/-- The perturbed hyperplane: zero coefficients of `H` are replaced by `η`. -/
noncomputable def perturbNormal {n : ℕ} (H : Hyperplane n) (η : ℝ) : Hyperplane n where
  normal j := if H.normal j = 0 then η else H.normal j
  offset := H.offset
  normal_ne_zero := by
    intro h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp H.normal_ne_zero
    have := congr_fun h j
    rw [Pi.zero_apply] at hj this
    rw [ite_eq_right hj] at this
    exact hj this

theorem perturbNormal_normal {n : ℕ} (H : Hyperplane n) (η : ℝ) (j : Fin n) :
    (perturbNormal H η).normal j = if H.normal j = 0 then η else H.normal j := by
  rw [perturbNormal]

theorem perturbNormal_offset {n : ℕ} (H : Hyperplane n) (η : ℝ) :
    (perturbNormal H η).offset = H.offset := by
  rw [perturbNormal]

theorem perturbNormal_normal_ne_zero {n : ℕ} (H : Hyperplane n) {η : ℝ} (hη : η ≠ 0)
    (j : Fin n) : (perturbNormal H η).normal j ≠ 0 := by
  rw [perturbNormal_normal]
  split_ifs with h
  · exact hη
  · exact h

theorem abs_eval_perturbNormal_sub_le {n : ℕ} (H : Hyperplane n) {η : ℝ}
    {x : Fin n → ℝ} (hx : IsVertex x) :
    |(perturbNormal H η).eval x - H.eval x| ≤ n * |η| := by
  have hdiff : (perturbNormal H η).eval x - H.eval x =
      ∑ j, (if H.normal j = 0 then η else 0) * x j := by
    rw [Hyperplane.eval, Hyperplane.eval, perturbNormal_offset, sub_sub_sub_cancel_right,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [perturbNormal_normal]
    split_ifs with h
    · rw [h]; ring
    · ring
  rw [hdiff]
  calc |∑ j, (if H.normal j = 0 then η else 0) * x j|
      ≤ ∑ j, |(if H.normal j = 0 then η else 0) * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, |η| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have h1 := abs_le_one_of_isVertex hx j
        have h2 : |(if H.normal j = 0 then η else 0)| ≤ |η| := by
          split_ifs <;> simp
        calc |(if H.normal j = 0 then η else 0)| * |x j| ≤ |η| * 1 :=
              mul_le_mul h2 h1 (abs_nonneg _) (abs_nonneg _)
          _ = |η| := mul_one _
    _ = n * |η| := by simp

theorem isVertex_flip {n : ℕ} {x : Fin n → ℝ} (hx : IsVertex x) (j : Fin n) :
    IsVertex (flip x j) := by
  intro i
  by_cases hij : i = j
  · subst hij
    rw [flip_apply_self]
    rcases hx i with h | h <;> rw [h] <;> norm_num
  · rw [flip_apply_of_ne x hij]
    exact hx i

/-- If `a b < 0`, `δ ≤ |a|`, `δ ≤ |b|` and `a', b'` are within `δ` of `a, b`, then
`a' b' < 0`. -/
theorem mul_neg_of_close {a b a' b' δ : ℝ} (hab : a * b < 0) (h1 : |a' - a| < δ)
    (h2 : |b' - b| < δ) (h3 : δ ≤ |a|) (h4 : δ ≤ |b|) : a' * b' < 0 := by
  rw [abs_lt] at h1 h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  rcases mul_neg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_pos ha] at h3
    rw [abs_of_neg hb] at h4
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · rw [abs_of_neg ha] at h3
    rw [abs_of_pos hb] at h4
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-- Section 2: "we can perturb the coefficients to make them nonzero while preserving every
strict cut". Every hyperplane can be replaced by one whose normal vector has only nonzero
entries and which still slices every edge sliced by the original one. -/
theorem exists_normal_ne_zero_preserving {n : ℕ} (H : Hyperplane n) :
    ∃ H' : Hyperplane n, (∀ j, H'.normal j ≠ 0) ∧
      ∀ x y, IsEdge x y → H.Slices x y → H'.Slices x y := by
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_abs_eval H
  set η : ℝ := δ / (2 * (n + 1)) with hη_def
  have hηpos : 0 < η := by positivity
  have hclose : ∀ x, IsVertex x → |(perturbNormal H η).eval x - H.eval x| < δ := by
    intro x hx
    refine (abs_eval_perturbNormal_sub_le H hx).trans_lt ?_
    rw [abs_of_pos hηpos, hη_def]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨perturbNormal H η, perturbNormal_normal_ne_zero H hηpos.ne', ?_⟩
  rintro x y ⟨hx, j, rfl⟩ hs
  have hy := isVertex_flip hx j
  rw [Hyperplane.slices_iff_mul_neg] at hs ⊢
  have hx0 : H.eval x ≠ 0 := fun h => by rw [h, zero_mul] at hs; exact lt_irrefl 0 hs
  have hy0 : H.eval (flip x j) ≠ 0 := fun h => by rw [h, mul_zero] at hs; exact lt_irrefl 0 hs
  exact mul_neg_of_close hs (hclose x hx) (hclose _ hy) (hδle x hx hx0) (hδle _ hy hy0)


/-! ### Hyperplanes missing a face -/

/-- `H` misses the face of `[-1, 1]^n` on which the coordinates outside `N₁` equal `w`. -/
def MissesFace {n : ℕ} (H : Hyperplane n) (N₁ : Finset (Fin n)) (w : Fin n → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ j ∈ N₁, |x j| ≤ 1) → (∀ j ∉ N₁, x j = w j) → H.eval x ≠ 0

theorem div_mem_Ioo_of_mul_neg {e d : ℝ} (hs : e * (e - 2 * d) < 0) (hd0 : d ≠ 0) :
    0 < e / (2 * d) ∧ e / (2 * d) < 1 := by
  constructor
  · refine div_pos_iff.mpr ?_
    rcases lt_or_gt_of_ne hd0 with h | h
    · exact Or.inr ⟨by nlinarith, by linarith⟩
    · exact Or.inl ⟨by nlinarith, by linarith⟩
  · rw [div_lt_one_iff]
    rcases lt_or_gt_of_ne hd0 with h | h
    · exact Or.inr (Or.inr ⟨by linarith, by nlinarith⟩)
    · exact Or.inl ⟨by linarith, by nlinarith⟩

/-- A hyperplane missing a face slices no edge of that face. -/
theorem not_slices_of_missesFace {n : ℕ} {H : Hyperplane n} {N₁ : Finset (Fin n)}
    {w y : Fin n → ℝ} (hH : MissesFace H N₁ w) (hy : IsVertex y) (hyw : ∀ j ∉ N₁, y j = w j)
    {j₀ : Fin n} (hj₀ : j₀ ∈ N₁) : ¬ H.Slices y (flip y j₀) := by
  intro hs
  rw [Hyperplane.slices_iff_mul_neg, Hyperplane.eval_flip] at hs
  set e₀ := H.eval y
  set d := H.normal j₀ * y j₀
  have hd : 0 < e₀ * (2 * d) := by nlinarith [mul_self_nonneg e₀]
  have hd0 : d ≠ 0 := by rintro h; rw [h] at hd; simp at hd
  set t : ℝ := e₀ / (2 * d) with ht
  obtain ⟨ht0, ht1⟩ := div_mem_Ioo_of_mul_neg hs hd0
  have hyj : |y j₀| ≤ 1 := abs_le_one_of_isVertex hy j₀
  refine hH (Function.update y j₀ ((1 - 2 * t) * y j₀)) ?_ ?_ ?_
  · intro j _
    by_cases hj : j = j₀
    · subst hj
      rw [Function.update_self, abs_mul]
      have : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |1 - 2 * t| * |y j| ≤ 1 * 1 := mul_le_mul this hyj (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [Function.update_of_ne hj]
      exact abs_le_one_of_isVertex hy j
  · intro j hj
    have hne : j ≠ j₀ := by
      rintro rfl
      exact hj hj₀
    rw [Function.update_of_ne hne, hyw j hj]
  · rw [Hyperplane.eval_update]
    have : H.normal j₀ * ((1 - 2 * t) * y j₀ - y j₀) = -(t * (2 * d)) := by
      simp only [d]; ring
    rw [this, ht, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hd0)]
    ring

/-! ### The final unsliced edge (Section 5) -/

theorem mul_pos_of_abs_sub_lt {a g : ℝ} (h : |a - g| < |g|) : 0 < a * g := by
  rcases lt_trichotomy g 0 with hg | hg | hg
  · rw [abs_of_neg hg, abs_lt] at h
    obtain ⟨h1, h2⟩ := h
    exact mul_pos_of_neg_of_neg (by linarith) hg
  · rw [hg, abs_zero] at h
    exact absurd h (not_lt.mpr (abs_nonneg _))
  · rw [abs_of_pos hg, abs_lt] at h
    obtain ⟨h1, h2⟩ := h
    exact mul_pos (by linarith) hg

/-- One row of the closing argument of Section 5: if the affine form has gap `σ √h` at `X`, the
vertex `y` is within `C W √(h L)` of `X` in this row, and the coefficient in direction `j₀` is
at most `W √h`, then the form has the same nonzero sign at both endpoints of the edge
`{y, flip y j₀}` provided `(C W √L + 2 W) √h < σ √h`. -/
theorem not_slices_of_gap {n : ℕ} {H : Hyperplane n} {X y : Fin n → ℝ} {j₀ : Fin n}
    {σ W C L h : ℝ} (hh : 0 < h)
    (hgap : σ * √h ≤ |H.eval X|)
    (hround : |H.eval y - H.eval X| ≤ C * W * √(h * L))
    (hcoef : |H.normal j₀| ≤ W * √h) (hy : |y j₀| ≤ 1)
    (hparam : C * W * √L + 2 * W < σ) : ¬ H.Slices y (flip y j₀) := by
  rw [Hyperplane.slices_iff_mul_neg, Hyperplane.eval_flip, not_lt]
  have hsh : 0 < √h := Real.sqrt_pos.mpr hh
  rw [Real.sqrt_mul hh.le] at hround
  have hflip : |2 * (H.normal j₀ * y j₀)| ≤ 2 * (W * √h) := by
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul hcoef hy (abs_nonneg _) ((abs_nonneg _).trans hcoef)
    linarith
  have hW : 0 ≤ W * √h := (abs_nonneg _).trans hcoef
  have hkey : C * W * (√h * √L) + 2 * (W * √h) < |H.eval X| := by
    have : (C * W * √L + 2 * W) * √h < σ * √h := mul_lt_mul_of_pos_right hparam hsh
    nlinarith
  have h1 : |H.eval y - H.eval X| < |H.eval X| := by linarith
  have h2 : |H.eval y - 2 * (H.normal j₀ * y j₀) - H.eval X| < |H.eval X| := by
    have := abs_sub (H.eval y - H.eval X) (2 * (H.normal j₀ * y j₀))
    rw [show H.eval y - 2 * (H.normal j₀ * y j₀) - H.eval X =
      H.eval y - H.eval X - 2 * (H.normal j₀ * y j₀) by ring]
    linarith
  have p1 := mul_pos_of_abs_sub_lt h1
  have p2 := mul_pos_of_abs_sub_lt h2
  have := mul_pos p1 p2
  nlinarith [mul_self_nonneg (H.eval X)]

/-- **The closing argument of Section 5.** Fix a face of the cube (coordinates outside `N₁`
fixed to `w`), a vertex `y` of this face, and a free coordinate `j₀ ∈ N₁`. Suppose every
hyperplane `Hᵢ` with `i ∉ K₁` misses the face, and every `i ∈ K₁` satisfies
`|⟨vᵢ, X⟩ - λᵢ| ≥ σ √hᵢ` at a point `X` of the face, the rounding bound
`|⟨vᵢ|_{N₁}, y - X⟩| ≤ C W √(hᵢ L)` of Lemma 2, and `|vᵢⱼ| ≤ W √hᵢ`. If
`C W √L + 2 W < σ`, then the family does not slice every edge: the edge `{y, flip y j₀}` is
unsliced. -/
theorem not_slicesAllEdges_of_face {n k : ℕ} (H : Fin k → Hyperplane n)
    (N₁ : Finset (Fin n)) (w X y : Fin n → ℝ) (hy : IsVertex y) (hyw : ∀ j ∉ N₁, y j = w j)
    (hXw : ∀ j ∉ N₁, X j = w j) {j₀ : Fin n} (hj₀ : j₀ ∈ N₁) (K₁ : Finset (Fin k))
    (hK₂ : ∀ i ∉ K₁, MissesFace (H i) N₁ w) (σ W C L : ℝ) (h : Fin k → ℝ)
    (hh : ∀ i ∈ K₁, 0 < h i)
    (hgap : ∀ i ∈ K₁, σ * √(h i) ≤ |∑ j ∈ N₁, (H i).normal j * X j - (H i).faceOffset N₁ w|)
    (hround : ∀ i ∈ K₁, |∑ j ∈ N₁, (H i).normal j * (y j - X j)| ≤ C * W * √(h i * L))
    (hcoef : ∀ i ∈ K₁, ∀ j ∈ N₁, |(H i).normal j| ≤ W * √(h i))
    (hparam : C * W * √L + 2 * W < σ) : ¬ SlicesAllEdges H := by
  intro hall
  obtain ⟨i, hi⟩ := hall y (flip y j₀) ⟨hy, j₀, rfl⟩
  by_cases hiK : i ∈ K₁
  · refine not_slices_of_gap (X := X) (hh i hiK) ?_ ?_ (hcoef i hiK j₀ hj₀)
      (abs_le_one_of_isVertex hy j₀) hparam hi
    · rw [Hyperplane.eval_eq_face _ N₁ w X hXw]
      exact hgap i hiK
    · rw [Hyperplane.eval_eq_face _ N₁ w X hXw, Hyperplane.eval_eq_face _ N₁ w y hyw]
      have : ∑ j ∈ N₁, (H i).normal j * y j - (H i).faceOffset N₁ w -
          (∑ j ∈ N₁, (H i).normal j * X j - (H i).faceOffset N₁ w) =
          ∑ j ∈ N₁, (H i).normal j * (y j - X j) := by
        rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact hround i hiK
  · exact not_slices_of_missesFace (hK₂ i hiK) hy hyw hj₀ hi

/-- Non-vacuity of `not_slicesAllEdges_of_face`: its hypotheses hold jointly with `K₁` nonempty,
for the hyperplane `x₀ = 5` in dimension one, `σ = 4` and `W = C = L = hᵢ = 1`. -/
example : ¬ SlicesAllEdges (fun _ : Fin 1 =>
    (⟨fun _ => 1, 5, fun h => one_ne_zero (congr_fun h 0)⟩ : Hyperplane 1)) := by
  refine not_slicesAllEdges_of_face _ univ 0 0 (fun _ => 1) (fun _ => Or.inl rfl)
    (fun j hj => absurd (mem_univ j) hj) (fun j hj => absurd (mem_univ j) hj) (j₀ := 0)
    (mem_univ _) univ (fun i hi => absurd (mem_univ i) hi) 4 1 1 1 (fun _ => 1)
    (fun _ _ => one_pos) ?_ ?_ ?_ ?_
  · intro i _
    norm_num [Hyperplane.faceOffset]
  · intro i _
    norm_num
  · intro i _ j _
    norm_num
  · norm_num

end

end Papers.arxiv_2612_14138

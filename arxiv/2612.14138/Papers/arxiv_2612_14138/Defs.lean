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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hypercube edges, hyperplanes, slicing, and the statement of Theorem 1

Section 1 of Xie (`arXiv:2612.14138v1`). A hyperplane `⟨a, x⟩ = b` (with `a ≠ 0`) *slices*
an edge of the cube `{-1, 1}^n` if the two endpoints lie strictly on opposite sides of it.
`S(n)` (`sliceNumber n`) is the least number of hyperplanes slicing every edge.

## Main declarations

- `IsVertex`, `flip`, `IsEdge`: vertices and edges of `{-1, 1}^n ⊆ ℝ^n`.
- `Hyperplane`, `Hyperplane.Slices`: affine hyperplanes and the slicing relation.
- `SlicesAllEdges`, `sliceNumber`: slicing families and `S(n)`.
- `sliceNumber_le`: the coordinate hyperplanes give `S(n) ≤ n` (Section 1).
- `Theorem1`, `Theorem1Family`, `theorem1_iff_family`: the statement of Theorem 1, in terms of
  `S(n)` and in terms of slicing families. **Theorem 1 itself is not proved here.**
-/

namespace Papers.arxiv_2612_14138

public section

/-- `x ∈ ℝ^n` is a vertex of the hypercube `{-1, 1}^n`. -/
@[expose] def IsVertex {n : ℕ} (x : Fin n → ℝ) : Prop := ∀ i, x i = 1 ∨ x i = -1

/-- The point obtained from `x` by changing the sign of coordinate `j`. -/
@[expose] def flip {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : Fin n → ℝ :=
  Function.update x j (-x j)

/-- `{x, y}` is an edge of the hypercube: `x` is a vertex and `y` differs from `x` in exactly
one coordinate (so `y` is `x` with that coordinate's sign changed). -/
@[expose] def IsEdge {n : ℕ} (x y : Fin n → ℝ) : Prop := IsVertex x ∧ ∃ j, y = flip x j

/-- An affine hyperplane `{x | ⟨a, x⟩ = b}` in `ℝ^n`, with nonzero normal vector `a`. -/
structure Hyperplane (n : ℕ) where
  /-- The normal vector `a`. -/
  normal : Fin n → ℝ
  /-- The offset `b`. -/
  offset : ℝ
  normal_ne_zero : normal ≠ 0

namespace Hyperplane

variable {n : ℕ}

/-- The affine form `x ↦ ⟨a, x⟩ - b` of a hyperplane. -/
@[expose] def eval (H : Hyperplane n) (x : Fin n → ℝ) : ℝ := (∑ i, H.normal i * x i) - H.offset

/-- `H` slices the segment `{x, y}`: the endpoints lie strictly on opposite sides of `H`. -/
@[expose] def Slices (H : Hyperplane n) (x y : Fin n → ℝ) : Prop :=
  (H.eval x < 0 ∧ 0 < H.eval y) ∨ (0 < H.eval x ∧ H.eval y < 0)

theorem slices_iff_mul_neg (H : Hyperplane n) (x y : Fin n → ℝ) :
    H.Slices x y ↔ H.eval x * H.eval y < 0 := by
  unfold Slices
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact mul_neg_of_neg_of_pos h1 h2
    · exact mul_neg_of_pos_of_neg h1 h2
  · intro h
    rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩

end Hyperplane

/-- The family `H₁, …, H_k` slices every edge of the `n`-dimensional hypercube. -/
@[expose] def SlicesAllEdges {n k : ℕ} (H : Fin k → Hyperplane n) : Prop :=
  ∀ x y, IsEdge x y → ∃ i, (H i).Slices x y

/-- `S(n)`: the minimum number of hyperplanes needed to slice every edge of `{-1, 1}^n`. -/
noncomputable def sliceNumber (n : ℕ) : ℕ :=
  sInf {k | ∃ H : Fin k → Hyperplane n, SlicesAllEdges H}

/-- The `j`-th coordinate hyperplane `x_j = 0`. -/
def coordHyperplane {n : ℕ} (j : Fin n) : Hyperplane n where
  normal := Pi.single j 1
  offset := 0
  normal_ne_zero := by
    intro h
    have := congr_fun h j
    simp at this

theorem coordHyperplane_eval {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    (coordHyperplane j).eval x = x j := by
  simp [Hyperplane.eval, coordHyperplane, Pi.single_apply]

theorem flip_apply_self {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : flip x j j = -x j := by
  simp [flip]

theorem flip_apply_of_ne {n : ℕ} (x : Fin n → ℝ) {j i : Fin n} (h : i ≠ j) :
    flip x j i = x i := by
  simp [flip, Function.update_of_ne h]

/-- The `n` coordinate hyperplanes slice every edge of the hypercube (Section 1). -/
theorem slicesAllEdges_coord (n : ℕ) : SlicesAllEdges (coordHyperplane (n := n)) := by
  rintro x y ⟨hx, j, rfl⟩
  refine ⟨j, ?_⟩
  rw [Hyperplane.Slices, coordHyperplane_eval, coordHyperplane_eval, flip_apply_self]
  rcases hx j with h | h <;> rw [h] <;> norm_num

theorem sliceNumber_mem (n : ℕ) :
    ∃ H : Fin (sliceNumber n) → Hyperplane n, SlicesAllEdges H :=
  Nat.sInf_mem (s := {k | ∃ H : Fin k → Hyperplane n, SlicesAllEdges H})
    ⟨n, coordHyperplane, slicesAllEdges_coord n⟩

theorem sliceNumber_le_of_slicesAllEdges {n k : ℕ} {H : Fin k → Hyperplane n}
    (hH : SlicesAllEdges H) : sliceNumber n ≤ k :=
  Nat.sInf_le ⟨H, hH⟩

/-- `S(n) ≤ n` (Section 1: "the `n` coordinate hyperplanes give `S(n) ≤ n`"). -/
theorem sliceNumber_le (n : ℕ) : sliceNumber n ≤ n :=
  sliceNumber_le_of_slicesAllEdges (slicesAllEdges_coord n)

/-- **Theorem 1** (statement only). There are absolute constants `c, C > 0` such that for all
sufficiently large `n`, `S(n) ≥ c n^{8/9} / (log n)^C`. -/
def Theorem1 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    c * (n : ℝ) ^ ((8 : ℝ) / 9) / Real.log n ^ C ≤ sliceNumber n

/-- Theorem 1 phrased via slicing families, as in its proof (Section 5): every family of `k`
hyperplanes slicing all edges of the `n`-cube has `k ≥ c n^{8/9} / (log n)^C`. -/
def Theorem1Family : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (k : ℕ) (H : Fin k → Hyperplane n),
    SlicesAllEdges H → c * (n : ℝ) ^ ((8 : ℝ) / 9) / Real.log n ^ C ≤ k

/-- The two phrasings of Theorem 1 are equivalent. -/
theorem theorem1_iff_family : Theorem1 ↔ Theorem1Family := by
  constructor
  · rintro ⟨c, C, hc, hC, n₀, hn₀⟩
    refine ⟨c, C, hc, hC, n₀, fun n hn k H hH => ?_⟩
    exact (hn₀ n hn).trans (by exact_mod_cast sliceNumber_le_of_slicesAllEdges hH)
  · rintro ⟨c, C, hc, hC, n₀, hn₀⟩
    refine ⟨c, C, hc, hC, n₀, fun n hn => ?_⟩
    obtain ⟨H, hH⟩ := sliceNumber_mem n
    exact hn₀ n hn _ H hH

end

end Papers.arxiv_2612_14138

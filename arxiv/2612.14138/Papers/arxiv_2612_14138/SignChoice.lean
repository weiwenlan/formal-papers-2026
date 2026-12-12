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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Star.Real

/-!
# Matrix inequalities: the coefficient bound of Lemma 2 and the sign choice of Eq. (12)

Lemma 2 and the paragraph "The final point" of Section 5 of Xie (`arXiv:2612.14138v1`).

## Main declarations

- `sq_dotProduct_le_of_posSemidef`: Cauchy–Schwarz for a positive semidefinite form.
- `abs_le_mul_sqrt_lev`: the last assertion of Lemma 2: if `B ≻ 0`, `B_jj ≤ W²` and
  `h = ⟨B⁻¹ v, v⟩`, then `|v_j| ≤ W √h`.
- `signObjective`, `signCorrection`: the quadratic expression maximized over signs `e` and the
  correction `X₁ = σ B⁻¹ ∑ (eᵢ - e⁰ᵢ) vᵢ / √hᵢ` (Section 5).
- `exists_isMax_signObjective`: a maximizing sign vector exists.
- `final_gap`: Eq. (12): at a maximizer, `eᵢ (⟨vᵢ, X₀ + X₁⟩ - λᵢ) ≥ σ √hᵢ` for every row.
- `abs_le_abs_dotProduct_correction`: for a flipped sign `eᵢ ≠ e⁰ᵢ = sgn(⟨vᵢ, X₀⟩ - λᵢ)`,
  `|⟨vᵢ, X₁⟩| ≥ |⟨vᵢ, X₀⟩ - λᵢ|`.
-/

namespace Papers.arxiv_2612_14138

public section

open Matrix Finset

/-- Cauchy–Schwarz for a positive semidefinite real matrix:
`⟨B x, y⟩² ≤ ⟨B x, x⟩ ⟨B y, y⟩`. -/
theorem sq_dotProduct_le_of_posSemidef {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ}
    (hB : B.PosSemidef)
    (x y : ι → ℝ) : ((B *ᵥ x) ⬝ᵥ y) ^ 2 ≤ ((B *ᵥ x) ⬝ᵥ x) * ((B *ᵥ y) ⬝ᵥ y) := by
  have hsymm : (B *ᵥ y) ⬝ᵥ x = (B *ᵥ x) ⬝ᵥ y := by
    have hT : Bᵀ = B := by
      have := hB.isHermitian
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hT]
  have hq : ∀ t : ℝ, 0 ≤ ((B *ᵥ y) ⬝ᵥ y) * (t * t) + 2 * ((B *ᵥ x) ⬝ᵥ y) * t +
      (B *ᵥ x) ⬝ᵥ x := by
    intro t
    have h0 := hB.dotProduct_mulVec_nonneg (x + t • y)
    simp only [star_trivial] at h0
    have hexp : (x + t • y) ⬝ᵥ (B *ᵥ (x + t • y)) = ((B *ᵥ y) ⬝ᵥ y) * (t * t) +
        2 * ((B *ᵥ x) ⬝ᵥ y) * t + (B *ᵥ x) ⬝ᵥ x := by
      have e1 : x ⬝ᵥ (B *ᵥ x) = (B *ᵥ x) ⬝ᵥ x := dotProduct_comm _ _
      have e2 : x ⬝ᵥ (B *ᵥ y) = (B *ᵥ x) ⬝ᵥ y := by rw [dotProduct_comm, hsymm]
      have e3 : y ⬝ᵥ (B *ᵥ x) = (B *ᵥ x) ⬝ᵥ y := dotProduct_comm _ _
      have e4 : y ⬝ᵥ (B *ᵥ y) = (B *ᵥ y) ⬝ᵥ y := dotProduct_comm _ _
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [e1, e2, e3, e4]
      ring
    rw [hexp] at h0
    exact h0
  have := discrim_le_zero hq
  rw [discrim] at this
  nlinarith

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `hᵢ = ⟨B⁻¹ vᵢ, vᵢ⟩`. -/
noncomputable def lev (B : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := (B⁻¹ *ᵥ v) ⬝ᵥ v

/-- The last assertion of Lemma 2: if `B` is positive definite, `B_jj ≤ W²` and
`h = ⟨B⁻¹ v, v⟩`, then `|v_j| ≤ W √h`. -/
theorem abs_le_mul_sqrt_lev {B : Matrix ι ι ℝ} (hB : B.PosDef) {W : ℝ} (hW : 0 ≤ W)
    (hdiag : ∀ j, B j j ≤ W ^ 2) (v : ι → ℝ) (j : ι) : |v j| ≤ W * √(lev B v) := by
  have hdet : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  set x := B⁻¹ *ᵥ v with hx
  have hBx : B *ᵥ x = v := by rw [hx, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hcs := sq_dotProduct_le_of_posSemidef hB.posSemidef x (Pi.single j 1)
  rw [hBx, dotProduct_single, mul_one] at hcs
  have hxx : v ⬝ᵥ x = lev B v := by rw [lev, dotProduct_comm]
  have hjj : (B *ᵥ Pi.single j 1) ⬝ᵥ Pi.single j 1 = B j j := by
    rw [dotProduct_single, mul_one, mulVec_single_one]
    rfl
  rw [hxx, hjj] at hcs
  have hlev : 0 ≤ lev B v := by
    have := hB.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at this
    rw [hBx, dotProduct_comm] at this
    rwa [← hxx]
  have : v j ^ 2 ≤ (W * √(lev B v)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlev]
    nlinarith [hdiag j]
  exact abs_le.mpr (abs_le_of_sq_le_sq' this (by positivity))

/-! ### The sign choice of Section 5 -/

/-- The quadratic form `‖u‖²_{B⁻¹} = ⟨B⁻¹ u, u⟩`. -/
noncomputable def invNormSq (B : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ := (B⁻¹ *ᵥ u) ⬝ᵥ u

/-- `∑ᵢ (eᵢ - e⁰ᵢ) vᵢ / √hᵢ`. -/
noncomputable def signDir (B : Matrix ι ι ℝ) (v : κ → ι → ℝ) (e₀ e : κ → ℝ) : ι → ℝ :=
  ∑ i, ((e i - e₀ i) / √(lev B (v i))) • v i

/-- The expression maximized over the signs `e` in Section 5:
`∑ᵢ (eᵢ - e⁰ᵢ)(⟨vᵢ, X₀⟩ - λᵢ)/√hᵢ + (σ/2) ‖∑ᵢ (eᵢ - e⁰ᵢ) vᵢ / √hᵢ‖²_{B⁻¹}`, where
`gᵢ = ⟨vᵢ, X₀⟩ - λᵢ`. -/
noncomputable def signObjective (B : Matrix ι ι ℝ) (v : κ → ι → ℝ) (g e₀ : κ → ℝ) (σ : ℝ)
    (e : κ → ℝ) : ℝ :=
  (∑ i, (e i - e₀ i) * g i / √(lev B (v i))) + σ / 2 * invNormSq B (signDir B v e₀ e)

/-- The correction `X₁ = σ B⁻¹ ∑ᵢ (eᵢ - e⁰ᵢ) vᵢ / √hᵢ` (Section 5). -/
noncomputable def signCorrection (B : Matrix ι ι ℝ) (v : κ → ι → ℝ) (e₀ : κ → ℝ) (σ : ℝ)
    (e : κ → ℝ) : ι → ℝ :=
  σ • (B⁻¹ *ᵥ signDir B v e₀ e)

/-- The sign vectors `e ∈ {±1}^κ`. -/
noncomputable def signVectors (κ : Type*) [Fintype κ] [DecidableEq κ] : Finset (κ → ℝ) :=
  Fintype.piFinset fun _ => {1, -1}

theorem mem_signVectors {e : κ → ℝ} : e ∈ signVectors κ ↔ ∀ i, e i = 1 ∨ e i = -1 := by
  simp [signVectors, Fintype.mem_piFinset]

/-- A maximizing choice of signs exists (finitely many sign vectors). -/
theorem exists_isMax_signObjective (B : Matrix ι ι ℝ) (v : κ → ι → ℝ) (g e₀ : κ → ℝ)
    (σ : ℝ) : ∃ e ∈ signVectors κ, ∀ e' ∈ signVectors κ,
      signObjective B v g e₀ σ e' ≤ signObjective B v g e₀ σ e := by
  have hne : (signVectors κ).Nonempty := ⟨fun _ => 1, mem_signVectors.mpr fun _ => Or.inl rfl⟩
  exact Finset.exists_max_image _ _ hne

theorem inv_transpose_of_posDef {B : Matrix ι ι ℝ} (hB : B.PosDef) : (B⁻¹)ᵀ = B⁻¹ := by
  have hT : Bᵀ = B := by
    have := hB.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  rw [transpose_nonsing_inv, hT]

theorem dotProduct_inv_mulVec_comm {B : Matrix ι ι ℝ} (hB : B.PosDef) (p q : ι → ℝ) :
    (B⁻¹ *ᵥ p) ⬝ᵥ q = (B⁻¹ *ᵥ q) ⬝ᵥ p := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, inv_transpose_of_posDef hB]

theorem signDir_update (B : Matrix ι ι ℝ) (v : κ → ι → ℝ) (e₀ e : κ → ℝ) (i : κ) :
    signDir B v e₀ (Function.update e i (-e i)) =
      signDir B v e₀ e + (-2 * e i / √(lev B (v i))) • v i := by
  rw [signDir, signDir, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self, add_assoc,
    ← add_smul]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · congr 1
    ring

theorem invNormSq_add_smul {B : Matrix ι ι ℝ} (hB : B.PosDef) (z u : ι → ℝ) (t : ℝ) :
    invNormSq B (z + t • u) =
      invNormSq B z + 2 * t * ((B⁻¹ *ᵥ z) ⬝ᵥ u) + t ^ 2 * invNormSq B u := by
  rw [invNormSq, invNormSq, invNormSq, mulVec_add, mulVec_smul, add_dotProduct,
    dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, dotProduct_inv_mulVec_comm hB u z]
  simp only [smul_eq_mul]
  ring

theorem update_neg_mem_signVectors {e : κ → ℝ} (he : e ∈ signVectors κ) (i : κ) :
    Function.update e i (-e i) ∈ signVectors κ := by
  rw [mem_signVectors]
  intro j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    rcases mem_signVectors.mp he j with h | h <;> rw [h] <;> norm_num
  · rw [Function.update_of_ne hj]
    exact mem_signVectors.mp he j

theorem sum_update_neg_div (g e₀ e d : κ → ℝ) (i : κ) :
    ∑ j, (Function.update e i (-e i) j - e₀ j) * g j / d j =
      ∑ j, (e j - e₀ j) * g j / d j + (-2 * e i) * g i / d i := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · ring

/-- **Eq. (12).** Let `B ≻ 0`, `hᵢ = ⟨B⁻¹ vᵢ, vᵢ⟩ > 0`, `gᵢ = ⟨vᵢ, X₀⟩ - λᵢ`, and let `e` be a
sign vector maximizing `signObjective`. Then with `X₁ = signCorrection`,
`eᵢ (gᵢ + ⟨vᵢ, X₁⟩) ≥ σ √hᵢ` for every `i`. -/
theorem final_gap {B : Matrix ι ι ℝ} (hB : B.PosDef) (v : κ → ι → ℝ) (g e₀ : κ → ℝ) (σ : ℝ)
    (hh : ∀ i, 0 < lev B (v i)) {e : κ → ℝ} (he : e ∈ signVectors κ)
    (hmax : ∀ e' ∈ signVectors κ, signObjective B v g e₀ σ e' ≤ signObjective B v g e₀ σ e)
    (i : κ) : σ * √(lev B (v i)) ≤ e i * (g i + v i ⬝ᵥ signCorrection B v e₀ σ e) := by
  have he2 : e i * e i = 1 := by
    rcases mem_signVectors.mp he i with h | h <;> rw [h] <;> norm_num
  set e' := Function.update e i (-e i) with he'
  have hle := hmax e' (update_neg_mem_signVectors he i)
  set s := √(lev B (v i)) with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr (hh i)
  have hss : invNormSq B (v i) = s * s := by
    rw [hs, Real.mul_self_sqrt (hh i).le, invNormSq, lev]
  set z := signDir B v e₀ e with hz
  set a := (B⁻¹ *ᵥ z) ⬝ᵥ v i with ha
  have hlin : ∑ j, (e' j - e₀ j) * g j / √(lev B (v j)) =
      ∑ j, (e j - e₀ j) * g j / √(lev B (v j)) + (-2 * e i) * g i / s :=
    sum_update_neg_div g e₀ e (fun j => √(lev B (v j))) i
  have hobj : signObjective B v g e₀ σ e' = signObjective B v g e₀ σ e +
      (-2 * e i) * g i / s + σ / 2 * (2 * (-2 * e i / s) * a + (-2 * e i / s) ^ 2 * (s * s)) := by
    rw [signObjective, signObjective, hlin, he', signDir_update, ← hs, ← hz,
      invNormSq_add_smul hB, hss, ← ha]
    ring
  rw [hobj] at hle
  have hcorr : v i ⬝ᵥ signCorrection B v e₀ σ e = σ * a := by
    rw [signCorrection, dotProduct_smul, smul_eq_mul, dotProduct_comm, ← hz, ← ha]
  rw [hcorr]
  have key : (-2 * e i) * g i / s + σ / 2 * (2 * (-2 * e i / s) * a +
      (-2 * e i / s) ^ 2 * (s * s)) = 2 / s * (σ * s - e i * (g i + σ * a)) := by
    field_simp
    linear_combination (σ * s) * he2
  have h2s : 0 < 2 / s := by positivity
  have hX : σ * s - e i * (g i + σ * a) ≤ 0 := by
    by_contra hX
    push Not at hX
    have := mul_pos h2s hX
    linarith
  linarith

/-- Section 5: if `eᵢ ≠ e⁰ᵢ` where `e⁰ᵢ` is a sign of `gᵢ = ⟨vᵢ, X₀⟩ - λᵢ`, the corrected affine
form has the sign opposite to `e⁰ᵢ`, so `|⟨vᵢ, X₁⟩| ≥ |gᵢ|`. -/
theorem abs_le_abs_dotProduct_correction {B : Matrix ι ι ℝ} (hB : B.PosDef) (v : κ → ι → ℝ)
    (g e₀ : κ → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (hh : ∀ i, 0 < lev B (v i))
    (he₀ : ∀ i, e₀ i * g i = |g i|) {e : κ → ℝ} (he : e ∈ signVectors κ)
    (hmax : ∀ e' ∈ signVectors κ, signObjective B v g e₀ σ e' ≤ signObjective B v g e₀ σ e)
    {i : κ} (hi : e i = -e₀ i) : |g i| ≤ |v i ⬝ᵥ signCorrection B v e₀ σ e| := by
  have hgap := final_gap hB v g e₀ σ hh he hmax i
  have hnn : 0 ≤ σ * √(lev B (v i)) := by positivity
  rw [hi] at hgap
  have hei := mem_signVectors.mp he i
  have habs : |e₀ i| = 1 := by
    rw [hi] at hei
    rcases hei with h | h
    · rw [show e₀ i = -1 by linarith]; norm_num
    · rw [show e₀ i = 1 by linarith]; norm_num
  calc |g i| = e₀ i * g i := (he₀ i).symm
    _ ≤ -e₀ i * (v i ⬝ᵥ signCorrection B v e₀ σ e) := by nlinarith
    _ ≤ |-e₀ i * (v i ⬝ᵥ signCorrection B v e₀ σ e)| := le_abs_self _
    _ = |v i ⬝ᵥ signCorrection B v e₀ σ e| := by rw [abs_mul, abs_neg, habs, one_mul]

/-- Non-vacuity of `final_gap`: its hypotheses hold jointly for `B = 1` and `v = 1` in
dimension one, with a maximizing sign vector. -/
example : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
    (∀ i : Fin 1,
      0 < lev (1 : Matrix (Fin 1) (Fin 1) ℝ) ((fun _ _ => 1 : Fin 1 → Fin 1 → ℝ) i)) ∧
    ∃ e ∈ signVectors (Fin 1), ∀ e' ∈ signVectors (Fin 1),
      signObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ _ => 1) 0 (fun _ => 1) 1 e' ≤
        signObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ _ => 1) 0 (fun _ => 1) 1 e := by
  refine ⟨Matrix.PosDef.one, fun i => ?_, exists_isMax_signObjective _ _ _ _ _⟩
  rw [lev, inv_one, one_mulVec]
  norm_num [dotProduct]

end

end Papers.arxiv_2612_14138

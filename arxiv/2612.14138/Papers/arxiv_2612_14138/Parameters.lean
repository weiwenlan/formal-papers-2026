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
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The parameter choices of Section 5 and the exponent `8/9`

The paragraph "Parameters and an unsliced edge" of Section 5 of Xie (`arXiv:2612.14138v1`).
With `L = log n`, the paper takes
`W² = C_W k L^d / n`, `σ = C_σ W L` and `R = (256 σ W √L)⁻¹`.

## Main declarations

- `displacement_eq`: the total Gaussian displacement bound `16 σ R W √L = 1/16`.
- `correction_bound_eq`: the right-hand side of Eq. (14) becomes
  `σ k L^{α+9/2} / (√n R³) = 256³ C_σ⁴ C_W^{7/2} k^{9/2} L^{α+(7/2)d+10} / n⁴`.
- `correction_bound_le`: if `k ≤ c n^{8/9} / L^d`, this is at most
  `256³ C_σ⁴ C_W^{7/2} c^{9/2} L^{α+10-d}`; this is where the exponent `8/9` enters.
-/

namespace Papers.arxiv_2612_14138

public section

open Real

/-- The total Gaussian displacement in Section 5: with `R = (256 σ W √L)⁻¹`,
`16 σ R W √L = 1/16`. -/
theorem displacement_eq {σ W L : ℝ} (hσ : 0 < σ) (hW : 0 < W) (hL : 0 < L) :
    16 * σ * (256 * σ * W * √L)⁻¹ * W * √L = 1 / 16 := by
  have hs : 0 < √L := Real.sqrt_pos.mpr hL
  field_simp
  ring

theorem rpow_seven_halves_of_sq {W x : ℝ} (hW : 0 < W) (hx : W ^ 2 = x) :
    W ^ 7 = x ^ ((7 : ℝ) / 2) := by
  rw [← hx, ← Real.rpow_natCast W 2, ← Real.rpow_mul hW.le, ← Real.rpow_natCast]
  norm_num

theorem log_power_combine {L α : ℝ} (hL : 0 < L) :
    L ^ (α + 9 / 2) * L ^ 4 * √L ^ 3 = L ^ (α + 10) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL.le,
    ← Real.rpow_natCast L 4, ← Real.rpow_add hL, ← Real.rpow_add hL]
  norm_num
  ring_nf

/-- The right-hand side of Eq. (14) under the parameter choices of Section 5:
`σ k L^{α+9/2} / (√n R³) = 256³ C_σ⁴ C_W^{7/2} k^{9/2} L^{α+(7/2)d+10} / n⁴`. -/
theorem correction_bound_eq {n k L α d Cσ CW W σ R : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hL : 0 < L) (hCσ : 0 < Cσ) (hCW : 0 < CW) (hW : 0 < W)
    (hW2 : W ^ 2 = CW * k * L ^ d / n) (hσ : σ = Cσ * W * L) (hR : R = (256 * σ * W * √L)⁻¹) :
    σ * k * L ^ (α + 9 / 2) / (√n * R ^ 3) =
      256 ^ 3 * Cσ ^ 4 * CW ^ ((7 : ℝ) / 2) * k ^ ((9 : ℝ) / 2) * L ^ (α + 7 / 2 * d + 10) /
        n ^ (4 : ℝ) := by
  have hW7 := rpow_seven_halves_of_sq hW hW2
  rw [Real.div_rpow (by positivity) hn.le, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hCW.le hk.le, ← Real.rpow_mul hL.le] at hW7
  have hsL : 0 < √L := Real.sqrt_pos.mpr hL
  have hsn : 0 < √n := Real.sqrt_pos.mpr hn
  have hLc := log_power_combine (α := α) hL
  have hkk : k * k ^ ((7 : ℝ) / 2) = k ^ ((9 : ℝ) / 2) := by
    rw [← Real.rpow_one_add' hk.le (by norm_num)]
    norm_num
  have hnn : n ^ ((7 : ℝ) / 2) * √n = n ^ (4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]
    norm_num
  have hLL : L ^ (α + 10) * L ^ (d * (7 / 2)) = L ^ (α + 7 / 2 * d + 10) := by
    rw [← Real.rpow_add hL]
    ring_nf
  have hlhs : σ * k * L ^ (α + 9 / 2) / (√n * R ^ 3) =
      256 ^ 3 * Cσ ^ 4 * W ^ 7 * k * (L ^ (α + 9 / 2) * L ^ 4 * √L ^ 3) / √n := by
    rw [hR, hσ]
    field_simp
  rw [hlhs, hLc, hW7, ← hkk, ← hnn, ← hLL]
  have : 0 < n ^ ((7 : ℝ) / 2) := by positivity
  field_simp

/-- **The exponent `8/9`.** If `k ≤ c n^{8/9} / L^d`, then
`256³ C_σ⁴ C_W^{7/2} k^{9/2} L^{α+(7/2)d+10} / n⁴ ≤ 256³ C_σ⁴ C_W^{7/2} c^{9/2} L^{α+10-d}`
(Section 5). -/
theorem correction_bound_le {n k L α d Cσ CW c : ℝ} (hn : 0 < n) (hk : 0 ≤ k) (hL : 0 < L)
    (hCσ : 0 < Cσ) (hCW : 0 < CW) (hc : 0 < c) (hkn : k ≤ c * n ^ ((8 : ℝ) / 9) / L ^ d) :
    256 ^ 3 * Cσ ^ 4 * CW ^ ((7 : ℝ) / 2) * k ^ ((9 : ℝ) / 2) * L ^ (α + 7 / 2 * d + 10) /
        n ^ (4 : ℝ) ≤
      256 ^ 3 * Cσ ^ 4 * CW ^ ((7 : ℝ) / 2) * c ^ ((9 : ℝ) / 2) * L ^ (α + 10 - d) := by
  have hk92 : k ^ ((9 : ℝ) / 2) ≤ c ^ ((9 : ℝ) / 2) * n ^ (4 : ℝ) / L ^ (9 / 2 * d) := by
    calc k ^ ((9 : ℝ) / 2) ≤ (c * n ^ ((8 : ℝ) / 9) / L ^ d) ^ ((9 : ℝ) / 2) :=
          Real.rpow_le_rpow hk hkn (by norm_num)
      _ = c ^ ((9 : ℝ) / 2) * n ^ (4 : ℝ) / L ^ (9 / 2 * d) := by
          rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hc.le (by positivity),
            ← Real.rpow_mul hn.le, ← Real.rpow_mul hL.le]
          norm_num
          ring_nf
  have hpos : 0 ≤ 256 ^ 3 * Cσ ^ 4 * CW ^ ((7 : ℝ) / 2) * L ^ (α + 7 / 2 * d + 10) /
      n ^ (4 : ℝ) := by positivity
  have hLL : L ^ (α + 7 / 2 * d + 10) / L ^ (9 / 2 * d) = L ^ (α + 10 - d) := by
    rw [← Real.rpow_sub hL]
    ring_nf
  calc 256 ^ 3 * Cσ ^ 4 * CW ^ ((7 : ℝ) / 2) * k ^ ((9 : ℝ) / 2) * L ^ (α + 7 / 2 * d + 10) /
        n ^ (4 : ℝ)
      = 256 ^ 3 * Cσ ^ 4 * CW ^ ((7 : ℝ) / 2) * L ^ (α + 7 / 2 * d + 10) / n ^ (4 : ℝ) *
          k ^ ((9 : ℝ) / 2) := by ring
    _ ≤ 256 ^ 3 * Cσ ^ 4 * CW ^ ((7 : ℝ) / 2) * L ^ (α + 7 / 2 * d + 10) / n ^ (4 : ℝ) *
          (c ^ ((9 : ℝ) / 2) * n ^ (4 : ℝ) / L ^ (9 / 2 * d)) :=
        mul_le_mul_of_nonneg_left hk92 hpos
    _ = 256 ^ 3 * Cσ ^ 4 * CW ^ ((7 : ℝ) / 2) * c ^ ((9 : ℝ) / 2) *
          (L ^ (α + 7 / 2 * d + 10) / L ^ (9 / 2 * d)) := by
        have : 0 < n ^ (4 : ℝ) := by positivity
        field_simp
    _ = _ := by rw [hLL]

end

end Papers.arxiv_2612_14138

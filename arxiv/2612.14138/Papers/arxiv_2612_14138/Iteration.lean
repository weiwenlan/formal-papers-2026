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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The weight recursion `q_{t+1} = R √q_t` and the endpoint (11)

Section 5 of Xie (`arXiv:2612.14138v1`), together with the fixed-point uniqueness step in the
proof of Lemma 3.

## Main declarations

- `qSeq`, `qSeq_eq_rpow`: `q₀ = 1`, `q_{t+1} = R √q_t`, hence `q_t = R^{2 - 2^{1-t}}`.
- `le_qSeq`, `sum_div_qSeq_le`: `q_t ≥ R` for `t ≥ 1`, and `∑_{t<T} R / q_t ≤ R + T`.
- `exists_endpoint`, `endpoint_bounds`, `two_pow_endpoint_le`, `pow_endpoint_le`: the last
  index `T` with `q_T ≤ θ R²` satisfies Eq. (11): `θ² R² < q_T ≤ θ R²`, `2^T ≤ 2 log R / log θ⁻¹`
  (so `T = O(log log R)`) and `C₀^T ≤ (2 log R / log θ⁻¹)^{log₂ C₀}`.
- `eq_of_isFixedPt_of_sqrt_subhomogeneous`: a monotone map `T` on positive vectors with
  `T(c D) ≤ √c T(D)` for `c ≥ 1` has at most one positive fixed point (proof of Lemma 3).
-/

namespace Papers.arxiv_2612_14138

public section

open Real Finset

/-- The weights `q₀ = 1`, `q_{t+1} = R √q_t` of the bad rows (Section 5). -/
noncomputable def qSeq (R : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => R * √(qSeq R t)

theorem qSeq_zero (R : ℝ) : qSeq R 0 = 1 := by rw [qSeq]

theorem qSeq_succ (R : ℝ) (t : ℕ) : qSeq R (t + 1) = R * √(qSeq R t) := by rw [qSeq]

/-- Section 5: `q_t = R^{2 - 2^{1-t}}`. -/
theorem qSeq_eq_rpow {R : ℝ} (hR : 0 < R) (t : ℕ) :
    qSeq R t = R ^ (2 - 2 / 2 ^ t : ℝ) := by
  induction t with
  | zero => simp [qSeq_zero]
  | succ t ih =>
    have h2t : (2 : ℝ) / 2 ^ t ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    rw [qSeq_succ, ih, Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le,
      ← Real.rpow_one_add' hR.le (ne_of_gt (by linarith))]
    congr 1
    rw [pow_succ]
    field_simp
    ring

theorem qSeq_pos {R : ℝ} (hR : 0 < R) (t : ℕ) : 0 < qSeq R t := by
  rw [qSeq_eq_rpow hR]
  exact Real.rpow_pos_of_pos hR _

/-- `q_t ≥ R` for `t ≥ 1` (Section 5). -/
theorem le_qSeq {R : ℝ} (hR : 1 ≤ R) {t : ℕ} (ht : 1 ≤ t) : R ≤ qSeq R t := by
  rw [qSeq_eq_rpow (by linarith)]
  conv_lhs => rw [← Real.rpow_one R]
  refine Real.rpow_le_rpow_of_exponent_le hR ?_
  have h2 : (2 : ℝ) ≤ 2 ^ t := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

/-- `q_t ≤ R²` for every `t`. -/
theorem qSeq_le_sq {R : ℝ} (hR : 1 ≤ R) (t : ℕ) : qSeq R t ≤ R ^ 2 := by
  rw [qSeq_eq_rpow (by linarith)]
  rw [show R ^ 2 = R ^ (2 : ℝ) by norm_cast]
  refine Real.rpow_le_rpow_of_exponent_le hR ?_
  have : (0 : ℝ) ≤ 2 / 2 ^ t := by positivity
  linarith

/-- Section 5: `∑_{t<T} R / q_t ≤ R + T`. -/
theorem sum_div_qSeq_le {R : ℝ} (hR : 1 ≤ R) (T : ℕ) :
    ∑ t ∈ range T, R / qSeq R t ≤ R + T := by
  induction T with
  | zero =>
    rw [range_zero, sum_empty, Nat.cast_zero, add_zero]
    linarith
  | succ T ih =>
    rw [Finset.sum_range_succ]
    push_cast
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp [qSeq_zero]
    · have hq := le_qSeq hR hT
      have : R / qSeq R T ≤ 1 := by
        rw [div_le_one (qSeq_pos (by linarith) T)]
        exact hq
      linarith

theorem qSeq_tendsto_gt {R θ : ℝ} (hR : 1 < R) (hθ : θ < 1) :
    ∃ t, θ * R ^ 2 < qSeq R t := by
  have hR0 : 0 < R := by linarith
  -- `q_t = R² · R^{-2/2^t}` and `R^{-2/2^t} → 1 > θ`.
  have hlog : 0 < Real.log R := Real.log_pos hR
  obtain ⟨t, ht⟩ : ∃ t : ℕ, 2 * Real.log R / 2 ^ t < -Real.log (max θ (1 / 2)) := by
    have hpos : 0 < -Real.log (max θ (1 / 2)) := by
      rw [neg_pos]
      exact Real.log_neg (lt_max_of_lt_right (by norm_num)) (max_lt hθ (by norm_num))
    obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (2 * Real.log R / -Real.log (max θ (1 / 2)))
      (by norm_num : (1 : ℝ) < 2)
    refine ⟨t, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hpos] at ht
    linarith
  refine ⟨t, ?_⟩
  rw [qSeq_eq_rpow hR0, sub_eq_add_neg, Real.rpow_add hR0, show R ^ (2 : ℝ) = R ^ 2 by
    norm_cast]
  have hm : θ ≤ max θ (1 / 2) := le_max_left _ _
  have hmpos : 0 < max θ (1 / 2) := lt_max_of_lt_right (by norm_num)
  have key : max θ (1 / 2) < R ^ (-(2 / 2 ^ t) : ℝ) := by
    rw [← Real.log_lt_log_iff hmpos (Real.rpow_pos_of_pos hR0 _), Real.log_rpow hR0]
    have : -(2 / 2 ^ t) * Real.log R = -(2 * Real.log R / 2 ^ t) := by ring
    rw [this]
    linarith
  have hR2 : 0 < R ^ 2 := by positivity
  nlinarith

/-- The last index `T` with `q_T ≤ θ R²` exists when `1 ≤ θ R²` and `θ < 1` (Section 5). -/
theorem exists_endpoint {R θ : ℝ} (hθ : θ < 1) (h1 : 1 ≤ θ * R ^ 2) (hR : 0 < R) :
    ∃ T, qSeq R T ≤ θ * R ^ 2 ∧ θ * R ^ 2 < qSeq R (T + 1) := by
  classical
  have hR1 : 1 < R := by
    by_contra h
    push Not at h
    have : R ^ 2 ≤ 1 := by nlinarith
    have : θ * R ^ 2 < R ^ 2 := by nlinarith [pow_pos hR 2]
    linarith
  have hex : ∃ t, θ * R ^ 2 < qSeq R t := qSeq_tendsto_gt hR1 hθ
  set t₀ := Nat.find hex with ht₀
  have ht₀pos : t₀ ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [← ht₀, h, qSeq_zero] at this
    linarith
  obtain ⟨T, hT⟩ := Nat.exists_eq_succ_of_ne_zero ht₀pos
  refine ⟨T, ?_, ?_⟩
  · have := Nat.find_min hex (show T < t₀ by omega)
    exact not_lt.mp this
  · have := Nat.find_spec hex
    rwa [← ht₀, hT] at this

/-- Eq. (11), first part: if `q_T ≤ θ R² < q_{T+1}` then `θ² R² < q_T ≤ θ R²`. -/
theorem endpoint_bounds {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) {T : ℕ}
    (hT : qSeq R T ≤ θ * R ^ 2) (hT1 : θ * R ^ 2 < qSeq R (T + 1)) :
    θ ^ 2 * R ^ 2 < qSeq R T ∧ qSeq R T ≤ θ * R ^ 2 := by
  refine ⟨?_, hT⟩
  rw [qSeq_succ] at hT1
  have hq := qSeq_pos hR T
  have hs : θ * R < √(qSeq R T) := by
    by_contra h
    push Not at h
    have : R * √(qSeq R T) ≤ R * (θ * R) := mul_le_mul_of_nonneg_left h hR.le
    nlinarith
  have hθR : 0 ≤ θ * R := by positivity
  have := mul_self_lt_mul_self hθR hs
  rw [Real.mul_self_sqrt hq.le] at this
  nlinarith

/-- Eq. (11), second part: `q_T ≤ θ R²` forces `2^T ≤ 2 log R / log θ⁻¹`, so
`T = O(log log R)`. -/
theorem two_pow_endpoint_le {R θ : ℝ} (hR : 1 < R) (hθ0 : 0 < θ) (hθ1 : θ < 1) {T : ℕ}
    (hT : qSeq R T ≤ θ * R ^ 2) :
    (2 : ℝ) ^ T ≤ 2 * Real.log R / Real.log θ⁻¹ := by
  have hR0 : 0 < R := by linarith
  have hlθ : 0 < Real.log θ⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hθ0, hθ1⟩)
  have hlog := Real.log_le_log (qSeq_pos hR0 T) hT
  rw [qSeq_eq_rpow hR0, Real.log_rpow hR0, Real.log_mul hθ0.ne' (by positivity),
    Real.log_pow] at hlog
  rw [le_div_iff₀ hlθ, Real.log_inv]
  have h2T : (0 : ℝ) < 2 ^ T := by positivity
  push_cast at hlog
  have key : -Real.log θ ≤ 2 / 2 ^ T * Real.log R := by linarith
  calc (2 : ℝ) ^ T * -Real.log θ ≤ 2 ^ T * (2 / 2 ^ T * Real.log R) :=
        mul_le_mul_of_nonneg_left key h2T.le
    _ = 2 * Real.log R := by field_simp

/-- Eq. (11), third part: `C₀^T ≤ (2 log R / log θ⁻¹)^{log₂ C₀}`; with `R ≤ n` this is
`C (log n)^α` for `α = log₂ C₀`. -/
theorem pow_endpoint_le {R θ C₀ : ℝ} (hR : 1 < R) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC₀ : 1 ≤ C₀)
    {T : ℕ} (hT : qSeq R T ≤ θ * R ^ 2) :
    C₀ ^ T ≤ (2 * Real.log R / Real.log θ⁻¹) ^ Real.logb 2 C₀ := by
  have hC₀' : C₀ = (2 : ℝ) ^ Real.logb 2 C₀ :=
    (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
  have hα : 0 ≤ Real.logb 2 C₀ := Real.logb_nonneg (by norm_num) hC₀
  calc C₀ ^ T = ((2 : ℝ) ^ T) ^ Real.logb 2 C₀ := by
        conv_lhs => rw [hC₀']
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (two_pow_endpoint_le hR hθ0 hθ1 hT) hα

/-! ### Uniqueness of the fixed point (proof of Lemma 3) -/

theorem sqrt_lt_self_of_one_lt {c : ℝ} (hc : 1 < c) : √c < c := by
  have hsc : 1 < √c := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hc
  calc √c = √c * 1 := (mul_one _).symm
    _ < √c * √c := mul_lt_mul_of_pos_left hsc (by linarith)
    _ = c := Real.mul_self_sqrt (by linarith)

theorem le_of_isFixedPt_of_sqrt_subhomogeneous {ι : Type*} [Finite ι]
    (T : (ι → ℝ) → ι → ℝ)
    (hmono : ∀ D D' : ι → ℝ, (∀ i, 0 < D i) → (∀ i, D i ≤ D' i) → ∀ i, T D i ≤ T D' i)
    (hsub : ∀ D : ι → ℝ, (∀ i, 0 < D i) → ∀ c : ℝ, 1 ≤ c → ∀ i, T (c • D) i ≤ √c * T D i)
    {D D' : ι → ℝ} (hD : ∀ i, 0 < D i) (hD' : ∀ i, 0 < D' i) (hfD : T D = D)
    (hfD' : T D' = D') : ∀ i, D i ≤ D' i := by
  intro i
  have : Nonempty ι := ⟨i⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => D i / D' i
  set c := D i₀ / D' i₀ with hc
  by_cases hc1 : c ≤ 1
  · have := (hi₀ i).trans hc1
    rwa [div_le_one (hD' i)] at this
  · push Not at hc1
    exfalso
    have hle : ∀ j, D j ≤ (c • D') j := by
      intro j
      have := hi₀ j
      rw [div_le_iff₀ (hD' j)] at this
      simpa [Pi.smul_apply, mul_comm] using this
    have hcD' : ∀ j, 0 < (c • D') j := fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos (by linarith) (hD' j)
    have h1 : D i₀ ≤ √c * D' i₀ := by
      calc D i₀ = T D i₀ := by rw [hfD]
        _ ≤ T (c • D') i₀ := hmono D (c • D') hD hle i₀
        _ ≤ √c * T D' i₀ := hsub D' hD' c hc1.le i₀
        _ = √c * D' i₀ := by rw [hfD']
    have h2 : c ≤ √c := by
      rw [hc, div_le_iff₀ (hD' i₀)]
      exact h1
    linarith [sqrt_lt_self_of_one_lt hc1]

/-- Proof of Lemma 3: the fixed-point map `T_i(D) = ωᵢ / (ε + hᵢ(D))` is increasing and obeys
`T(c D) ≤ √c T(D)` for `c ≥ 1`; hence it has at most one positive fixed point. Stated for an
arbitrary map with these two properties. -/
theorem eq_of_isFixedPt_of_sqrt_subhomogeneous {ι : Type*} [Finite ι]
    (T : (ι → ℝ) → ι → ℝ)
    (hmono : ∀ D D' : ι → ℝ, (∀ i, 0 < D i) → (∀ i, D i ≤ D' i) → ∀ i, T D i ≤ T D' i)
    (hsub : ∀ D : ι → ℝ, (∀ i, 0 < D i) → ∀ c : ℝ, 1 ≤ c → ∀ i, T (c • D) i ≤ √c * T D i)
    {D D' : ι → ℝ} (hD : ∀ i, 0 < D i) (hD' : ∀ i, 0 < D' i) (hfD : T D = D)
    (hfD' : T D' = D') : D = D' := by
  funext i
  exact le_antisymm
    (le_of_isFixedPt_of_sqrt_subhomogeneous T hmono hsub hD hD' hfD hfD' i)
    (le_of_isFixedPt_of_sqrt_subhomogeneous T hmono hsub hD' hD hfD' hfD i)

end

end Papers.arxiv_2612_14138

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A dyadic layer-cake inequality for the actual finite probability spaces in
Proposition 2. A uniform power saving in the tail gives all smaller moments. -/
open Finset MeasureTheory
namespace Erdos394.CRTFourthMoment
noncomputable section

private theorem dyadic_pointwise (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) (y : ℝ)
    (hy : 0 ≤ y) (hyN : y ≤ (2:ℝ)^N) :
    y^β ≤ 1 + ∑ j ∈ range N, (2:ℝ)^β * ((2:ℝ)^β)^j *
      (if (2:ℝ)^j < y then (1:ℝ) else 0) := by
  induction N generalizing y with
  | zero =>
    simp only [sum_range_zero,add_zero]
    simpa using Real.rpow_le_rpow hy (by simpa using hyN : y ≤ 1) hβ
  | succ N ih =>
    rw [sum_range_succ,← add_assoc]
    by_cases h : (2:ℝ)^N < y
    · rw [if_pos h,mul_one]
      have hp : y^β ≤ (2:ℝ)^β * ((2:ℝ)^β)^N := by
        calc
          _ ≤ ((2:ℝ)^(N+1))^β := Real.rpow_le_rpow hy hyN hβ
          _ = ((2:ℝ)^β)^(N+1) := by
            rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
          _ = _ := by ring
      apply hp.trans
      apply le_add_of_nonneg_left
      apply add_nonneg zero_le_one
      exact sum_nonneg fun j _ => mul_nonneg (by positivity) (by split <;> norm_num)
    · rw [if_neg h,mul_zero,add_zero]
      exact ih y hy (le_of_not_gt h)

theorem dyadic_moment_of_power_tail {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (N : ℕ) (hY : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ (2:ℝ)^N)
    {β a C : ℝ} (hβ : 0 ≤ β) (hβa : β < a) (hC : 0 ≤ C)
    (hT : ∀ j ∈ range N, (∫ ω, (if (2:ℝ)^j < Y ω then (1:ℝ) else 0) ∂μ)
      ≤ C * ((2:ℝ)^(-a))^j) :
    (∫ ω, (Y ω)^β ∂μ) ≤ 1 + (2:ℝ)^β*C / (1 - (2:ℝ)^(β-a)) := by
  have h := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite
    (fun ω => dyadic_pointwise β hβ N (Y ω) (hY ω).1 (hY ω).2)
  rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
    measureReal_univ_eq_one,one_smul,integral_finset_sum _ (fun _ _ => Integrable.of_finite)] at h
  simp_rw [integral_const_mul] at h
  refine h.trans (add_le_add_left ?_ _)
  have hq : (2:ℝ)^(β-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hβa)
  have hq0 : 0 ≤ (2:ℝ)^(β-a) := by positivity
  have S := summable_geometric_of_lt_one hq0 hq
  calc
    _ ≤ ∑ j ∈ range N, (2:ℝ)^β * ((2:ℝ)^β)^j * (C * ((2:ℝ)^(-a))^j) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hT j hj) (by positivity)
    _ = ∑ j ∈ range N, ((2:ℝ)^β*C)*((2:ℝ)^(β-a))^j := by
      apply sum_congr rfl
      intro j _
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0:ℝ)<2),mul_pow]
      ring
    _ = ((2:ℝ)^β*C) * ∑ j ∈ range N, ((2:ℝ)^(β-a))^j := by rw [mul_sum]
    _ ≤ ((2:ℝ)^β*C) * ∑' j : ℕ, ((2:ℝ)^(β-a))^j :=
      mul_le_mul_of_nonneg_left (S.sum_le_tsum _ (fun _ _ => pow_nonneg hq0 _)) (by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one hq0 hq,div_eq_mul_inv]

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.dyadic_moment_of_power_tail

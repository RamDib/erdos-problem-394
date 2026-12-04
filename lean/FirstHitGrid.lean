import CRTFourthMoment
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Finset
open scoped BigOperators
namespace Erdos394.CRTFourthMoment

/-- Integer thresholds suffice to control the mean of the first positive hit.
At equality with the minimum, the open count is still zero. -/
theorem firstHit_pointwise_grid {B : Type*} [Fintype B] [Nonempty B] (x : B → ℝ)
    (hx : ∀ b, 0 < x b) (hx1 : ∀ b, x b ≤ 1) {L : ℕ} (hL : 0 < L) :
    let H := (univ : Finset B).inf' univ_nonempty x
    let N (i : ℕ) := ∑ b, if 0 < x b ∧ x b < (i:ℝ) / L then (1:ℝ) else 0
    (L : ℝ)*H ≤ 1 + ∑ i ∈ Icc 1 L, (N i-i)^4 / (i:ℝ)^4 := by
  classical
  dsimp only
  let H := (univ : Finset B).inf' univ_nonempty x
  let y := (L:ℝ)*H
  let n := ⌊y⌋₊
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hH (b : B) : H ≤ x b := inf'_le _ (mem_univ b)
  have hy : 0 ≤ y := mul_nonneg hL'.le (le_inf' _ _ fun b _ => (hx b).le)
  have hn : n ≤ L := (Nat.floor_le_of_le (by
    have h : H ≤ 1 := (hH (Classical.arbitrary B)).trans (hx1 _)
    exact (mul_le_mul_of_nonneg_left h hL'.le).trans_eq (mul_one _)))
  let f (i : ℕ) := ((∑ b, if 0 < x b ∧ x b < (i:ℝ) / L then (1:ℝ) else 0)-i)^4 / (i:ℝ)^4
  have hf (i : ℕ) (hi : i ∈ Icc 1 n) : f i = 1 := by
    have hip : (0:ℝ) < i := by exact_mod_cast (mem_Icc.mp hi).1
    have hid : (i:ℝ) / L ≤ H := (div_le_iff₀ hL').mpr (by
      rw [mul_comm]
      exact (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le hy))
    have hnul (b : B) : ¬(0 < x b ∧ x b < (i:ℝ)/L) := fun h => (not_lt_of_ge (hid.trans (hH b))) h.2
    simp only [f,if_neg (hnul _),sum_const_zero,zero_sub]
    rw [show (-(i:ℝ))^4 = (i:ℝ)^4 by ring, div_self (pow_ne_zero _ hip.ne')]
  calc
    y ≤ 1 + (n:ℝ) := by have := Nat.lt_floor_add_one y; dsimp [n]; linarith
    _ = 1 + ∑ i ∈ Icc 1 n, f i := by rw [sum_congr rfl hf]; simp
    _ ≤ 1 + ∑ i ∈ Icc 1 L, f i := by
      apply add_le_add_left
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn) (fun _ _ _ => by dsimp [f]; positivity)

/-- A fourth-moment envelope A/i²+B/i+E gives a finite bound on the original
first hit over any finite probability space. -/
theorem firstHit_mean_of_moments {B Ω : Type*} [Fintype B] [Nonempty B]
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → B → ℝ)
    (hx : ∀ ω b, 0 < x ω b) (hx1 : ∀ ω b, x ω b ≤ 1) {L : ℕ} (hL : 0 < L)
    {A C E : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hm : ∀ i ∈ Icc 1 L, let N (ω : Ω) := ∑ b, if 0 < x ω b ∧ x ω b < (i:ℝ)/L then (1:ℝ) else 0
      (∫ ω, (N ω - i)^4 ∂μ)/(i:ℝ)^4 ≤ A/(i:ℝ)^2 + C/i + E) :
    (∫ ω, (L:ℝ) * univ.inf' univ_nonempty (x ω) ∂μ) ≤
      1 + 2*A + C*(1 + Real.log L) + L*E := by
  classical
  let f (i : ℕ) (ω : Ω) := ((∑ b, if 0 < x ω b ∧ x ω b < (i:ℝ)/L then (1:ℝ) else 0)-i)^4 / (i:ℝ)^4
  have hb := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite
    (fun ω => firstHit_pointwise_grid (x ω) (hx ω) (hx1 ω) hL)
  change (∫ ω, _ ∂μ) ≤ ∫ ω, (1:ℝ) + ∑ i ∈ Icc 1 L, f i ω ∂μ at hb
  rw [integral_add (integrable_const _) Integrable.of_finite,integral_const,measureReal_univ_eq_one,
    one_smul,integral_finset_sum _ (fun _ _ => Integrable.of_finite)] at hb
  have hi (i : ℕ) (h : i ∈ Icc 1 L) : (∫ ω, f i ω ∂μ) ≤ A/(i:ℝ)^2+C/i+E := by
    dsimp [f]
    rw [integral_div]
    exact hm i h
  have hs : (∑ i ∈ Icc 1 L, ((i:ℝ)^2)⁻¹) ≤ 2 := by
    have he : Icc 1 L = Ioo 0 (L+1) := by ext i; simp; omega
    rw [he]
    simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (L+1))
  have hh : (∑ i ∈ Icc 1 L, (i:ℝ)⁻¹) ≤ 1+Real.log L := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log L
  apply hb.trans
  apply (add_le_add_left (sum_le_sum hi) 1).trans
  simp only [sum_add_distrib,div_eq_mul_inv,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  linarith [mul_le_mul_of_nonneg_left hs hA,mul_le_mul_of_nonneg_left hh hC]

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.firstHit_pointwise_grid
#print axioms Erdos394.CRTFourthMoment.firstHit_mean_of_moments

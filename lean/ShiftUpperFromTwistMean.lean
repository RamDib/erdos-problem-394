import ShiftArithmetic
import ShiftUpperCutoffAssembly

open Finset Filter
namespace Erdos394.ShiftUpperShell

/-- The upper half of the sharp order follows from the uniform finite
CRT mean alone. The smooth and band sums are proved Euler estimates. -/
theorem upper_from_twist_mean (k T : ℕ) {digits : Finset ℕ} (hk : 1 ≤ k) (h0 : 0 ∈ digits)
    (hm : ∃ D : ℝ, 0 < D ∧ ∀ s : ℕ, 0 < s →
      shellMean digits s ≤ D/(k:ℝ)^((s.primeFactors.filter (T ≤ ·)).card)) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, shiftSumNat digits X ≤ C * scale k X := by
  obtain ⟨D,hD,hm⟩ := hm
  have hc := ArithmeticMean.shiftedSmoothConstant_pos k T hk
  apply upper_from_local_sums k h0 (mul_pos hD hc) (Real.exp_pos 24).le
  · intro z θ hz hθ hθz S hs
    have hz0 := (Real.sqrt_nonneg 2).trans hz
    have he := ArithmeticMean.smooth_tilted_sum_upper_independent k T hk S hz hθ hθz (by
      intro s hs'
      obtain ⟨hp,hd⟩ := hs s hs'
      exact ⟨hp,fun p h => (Nat.le_floor_iff hz0).mp (hd p h)⟩)
    calc
      _ ≤ ∑ s ∈ S, D * ((1/(k:ℝ)^((s.primeFactors.filter (T ≤ ·)).card) / s) * (s:ℝ)^θ) := by
        apply sum_le_sum
        intro s hs'
        have h := div_le_div_of_nonneg_right (hm s (hs s hs').1) (by positivity : 0 ≤ (s:ℝ))
        exact (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by positivity) θ)).trans_eq (by ring)
      _ = _ := (mul_sum ..).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left he hD.le).trans_eq (mul_assoc _ _ _).symm
  · intro z hz S hs
    have hz0 := (Real.sqrt_nonneg 2).trans hz
    have hz1 : 1 < z := (show (1:ℝ) < Real.sqrt 2 by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]).trans_le hz
    have hh := Real.log_pos (one_lt_pow₀ hz1 (by decide : 2 ≠ 0))
    exact ArithmeticMean.band_tilted_sum_upper S hz (by positivity) le_rfl (by
      intro s hs'
      obtain ⟨hp,hd⟩ := hs s hs'
      exact ⟨hp, fun p h => ⟨(Nat.floor_lt hz0).mp (hd p h).1,(Nat.le_floor_iff (sq_nonneg z)).mp (hd p h).2⟩⟩)

end Erdos394.ShiftUpperShell
#print axioms Erdos394.ShiftUpperShell.upper_from_twist_mean

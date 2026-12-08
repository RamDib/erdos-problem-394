import Prop2DyadicMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Finset Filter Topology
namespace Erdos394.CRTFourthMoment
noncomputable section

/-- Exponent gain: the factor (m+1)ρ^m in the arithmetic fourth moment
buys a fixed positive power of the observable x throughout x ≤ k^m. -/
theorem uniform_envelope_power_saving {k ρ : ℝ} (hk : 1 < k)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    ∃ s B : ℝ, 0 < s ∧ s < 1 ∧ 0 ≤ B ∧ ∀ (m : ℕ) (x : ℝ),
      1 ≤ x → x ≤ k^m → ((m:ℝ)+1)*ρ^m*x^s ≤ B := by
  have he : ∀ᶠ z : ℝ in 𝓝 0, ρ*k^z < 1 :=
    (continuous_const.mul (Real.continuous_const_rpow (ne_of_gt (lt_trans zero_lt_one hk)))).continuousAt.eventually_lt
      continuousAt_const (by simpa using hρ')
  have h1 : ∀ᶠ z : ℝ in 𝓝 (0:ℝ), z < 1 := Iio_mem_nhds zero_lt_one
  have h0 : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  obtain ⟨s,⟨hs,hs'⟩,hsρ⟩ := ((h0.and (h1.filter_mono nhdsWithin_le_nhds)).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  let r := ρ*k^s
  have hr₀ : 0 ≤ r := mul_nonneg hρ (Real.rpow_nonneg (by linarith) _)
  have hr₁ : r < 1 := hsρ
  let B := ∑' n : ℕ, (n:ℝ)*r^n
  have hsumm : Summable (fun n : ℕ => (n:ℝ)*r^n) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa [Real.norm_eq_abs,abs_of_nonneg hr₀] using hr₁ : ‖r‖ < 1))
  have hB : 0 ≤ B := tsum_nonneg (fun n => by positivity)
  refine ⟨s,B+1,hs,hs',by positivity,?_⟩
  intro m x hx hx'
  have hp : x^s ≤ (k^s)^m := by
    calc
      _ ≤ (k^m)^s := Real.rpow_le_rpow (by linarith) hx' hs.le
      _ = _ := by
        rw [← Real.rpow_natCast_mul (le_trans zero_le_one hk.le),mul_comm,
          Real.rpow_mul_natCast (le_trans zero_le_one hk.le)]
  have hb : (m:ℝ)*r^m ≤ B := by
    simpa using hsumm.sum_le_tsum ({m} : Finset ℕ) (fun n _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr₀ _))
  have hrm : r^m ≤ 1 := pow_le_one₀ hr₀ hr₁.le
  calc
    _ ≤ ((m:ℝ)+1)*ρ^m*(k^s)^m := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ((m:ℝ)+1)*r^m := by rw [show r^m=ρ^m*(k^s)^m from mul_pow _ _ _]; ring
    _ ≤ B+1 := by linarith

theorem apply_uniform_envelope {x A E s B : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A)
    (hs : s ≤ 1) (hb : E*x^s ≤ B) :
    (2*A/x^2 + A*E/x) * x^(1+s) ≤ 2*A+A*B := by
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hxS : x^s ≤ x := (Real.rpow_le_rpow_of_exponent_le hx hs).trans_eq (Real.rpow_one x)
  calc
    _ = 2*A*(x^s/x) + A*(E*x^s) := by
      rw [Real.rpow_add hxp,Real.rpow_one]
      field_simp
      ring
    _ ≤ 2*A*1+A*B := add_le_add
      (mul_le_mul_of_nonneg_left ((div_le_one hxp).mpr hxS) (by positivity))
      (mul_le_mul_of_nonneg_left hb hA)
    _ = _ := by ring

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.uniform_envelope_power_saving

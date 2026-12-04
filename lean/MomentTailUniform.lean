import FirstHitGrid
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory Finset
namespace Erdos394.CRTFourthMoment

/-- Absorption of the small-rank error after the integer tail sum.
The bound is uniform in m and uses the manuscript's actual L=k^m-1. -/
theorem moment_tail_uniform_constant (k : ℕ) (hk : 2 ≤ k) {A ρ : ℝ}
    (hA : 0 ≤ A) (hr₀ : 0 ≤ ρ) (hr₁ : ρ < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ m : ℕ, 0 < m →
      1 + 2*(2*A) + (A*((m:ℝ)+1)*ρ^m)*(1+Real.log ((k^m-1 : ℕ):ℝ)) ≤ D := by
  let T := ∑' n : ℕ, (n:ℝ)^2 * ρ^n
  have hs := summable_pow_mul_geometric_of_norm_lt_one (r := ρ) 2 (by simpa [Real.norm_eq_abs,abs_of_nonneg hr₀] using hr₁)
  have hT : 0 ≤ T := tsum_nonneg (fun n => by positivity)
  have hlk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  refine ⟨1+4*A+2*A*(1+Real.log k)*T,by positivity,?_⟩
  intro m hm
  have hK : 1 < k^m := one_lt_pow₀ (by omega) hm.ne'
  have hL : 0 < ((k^m-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < k^m-1)
  have hln := Real.log_le_log hL (Nat.cast_le.mpr (Nat.sub_le (k^m) 1))
  push_cast at hln
  rw [Real.log_pow] at hln
  have hsum : (m:ℝ)^2*ρ^m ≤ T := by
    simpa only [sum_singleton] using hs.sum_le_tsum ({m} : Finset ℕ)
      (fun n _ => by exact mul_nonneg (sq_nonneg (n:ℝ)) (pow_nonneg hr₀ n))
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hlog' : 1+Real.log ((k^m-1:ℕ):ℝ) ≤ (m:ℝ)*(1+Real.log k) := by linarith
  have hf : (m:ℝ)+1 ≤ 2*(m:ℝ) := by linarith
  have hp : 0 ≤ ρ^m := pow_nonneg hr₀ _
  calc
    _ ≤ 1+2*(2*A)+(A*(2*(m:ℝ))*ρ^m)*((m:ℝ)*(1+Real.log k)) := by
      apply add_le_add_left
      exact mul_le_mul (by gcongr) hlog' (by
        have := Real.log_nonneg (show 1 ≤ ((k^m-1:ℕ):ℝ) by exact_mod_cast (by omega : 1 ≤ k^m-1))
        linarith) (by positivity)
    _ = 1+4*A+2*A*(1+Real.log k)*((m:ℝ)^2*ρ^m) := by ring
    _ ≤ _ := by gcongr

/-- Divide the genuine fourth moment by the fourth power of the threshold.
An absolute O(1) replacement error is summable in the integer grid. -/
theorem divide_moment_envelope {M A C i : ℝ} (hi : 1 ≤ i) (hA : 0 ≤ A)
    (hb : M ≤ A*i^2 + C*i^3 + A) :
    M/i^4 ≤ (2*A)/i^2 + C/i + 0 := by
  have hip : 0 < i := zero_lt_one.trans_le hi
  apply (div_le_iff₀ (pow_pos hip _)).mpr
  have hsq : 1 ≤ i^2 := one_le_pow₀ hi
  calc
    _ ≤ A*i^2+C*i^3+A := hb
    _ ≤ A*i^2+C*i^3+A*i^2 := by gcongr; exact le_mul_of_one_le_right hA hsq
    _ = _ := by field_simp; ring

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.moment_tail_uniform_constant
#print axioms Erdos394.CRTFourthMoment.divide_moment_envelope

import ShiftOrder
import ShiftEndpointChecks
import ShiftPatternChecks

open Finset Filter
namespace Erdos394

/-- Identify the summand with the least positive root of the polynomial modulo n. -/
theorem shiftLeast_isLeast (D : Finset ℕ) (h0 : 0 ∈ D) (n : ℕ) (hn : 0 < n) :
    IsLeast {m : ℕ | 0 < m ∧ n ∣ (shiftPolynomial D).eval m} (shiftLeast D n) := by
  simp only [shiftPolynomial_eval]
  exact ⟨shiftLeast_spec h0 hn, fun _ hm => shiftLeast_le_of_dvd hm.1 hm.2⟩

#check shiftLeast_isLeast
#check consecutive_order_literal
#check fixed_shifts_order
#check sparse025_order
#print axioms shiftPolynomial_eval
#print axioms shiftLeast_isLeast
#print axioms shiftLeast_range
#print axioms shiftSumNat_range
#print axioms sharp_order_explicit
#print axioms consecutive_order_literal
#print axioms optimal_half
#print axioms CRTFourthMoment.sparse_column_minor
#print axioms CRTFourthMoment.shift_original_count_fourth_moment
#print axioms shift_prime_power_first_mean
#print axioms shift_sharp_lower_nat
#print axioms shift_sharp_lower_real
#print axioms shift_strong_upper_nat
#print axioms shift_strong_upper_real
#print axioms fixed_shifts_order
#print axioms sparse025_order
#print axioms sparse025_at_seven

end Erdos394

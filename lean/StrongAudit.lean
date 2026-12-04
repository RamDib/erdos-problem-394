import StrongOrder

/-! Terminal declarations and the literal target of the manuscript.
Run from this project with `lake env lean -DwarningAsError=true StrongAudit.lean`. -/

open Filter Finset
open scoped Asymptotics

namespace Erdos394

/-- Audit the endpoints and centering conventions against the literal sum
over 1 ≤ n ≤ X and the exact logarithmic exponent. -/
example (k : ℕ) (hk : 2 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      c*X^2/(Real.log X)^(1-1/(k:ℝ)) ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, (t k n : ℝ) ∧
      (∑ n ∈ Icc 1 ⌊X⌋₊, (t k n : ℝ)) ≤ C*X^2/(Real.log X)^(1-1/(k:ℝ)) := by
  have he (M : ℕ) : sumT k M = ∑ n ∈ Icc 1 M, (t k n : ℝ) := by
    unfold sumT
    apply sum_bij (fun i _ => i+1)
    · intro i hi
      exact mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩
    · intro i _ j _ h; omega
    · intro n hn
      obtain ⟨h1,h2⟩ := mem_Icc.mp hn
      exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
    · intro _ _; rfl
  simpa only [he] using sharp_order_explicit k hk

#print sharp_order_explicit
#print axioms t_spec
#print axioms t_smoke_moduli
#print axioms sumT_small_values
#print axioms CRTFourthMoment.original_count_fourth_moment
#print axioms prime_power_first_mean
#print axioms dyadicPrimesReal_eventually_many
#print axioms sharpOrder_lower
#print axioms sharpOrder_upper
#print axioms sharp_order
#print axioms sharp_order_explicit
#print axioms optimal_half
#print axioms no_upper_above_sharp_exponent
#print axioms quantitative_ratio
#print axioms erdos_hall_questions

end Erdos394

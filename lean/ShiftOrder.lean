import ShiftStrongUpper
import ShiftLowerStrong

open Filter Finset
namespace Erdos394

/-- Corollary 5. Constants and the threshold may depend on the finite set of shifts. -/
theorem fixed_shifts_order (D : Finset ℕ) (h0 : 0 ∈ D) (hk : 2 ≤ D.card) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      c*X^2/(Real.log X)^(1-1/(D.card:ℝ)) ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, (shiftLeast D n : ℝ) ∧
      (∑ n ∈ Icc 1 ⌊X⌋₊, (shiftLeast D n : ℝ)) ≤ C*X^2/(Real.log X)^(1-1/(D.card:ℝ)) := by
  obtain ⟨c,hc,hlo⟩ := shift_sharp_lower_real D h0
  obtain ⟨C,hC,hhi⟩ := shift_strong_upper_real D h0 hk
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hlo,hhi] with X h₁ h₂
  exact ⟨h₁,by simpa only [a,one_div,mul_div_assoc] using h₂⟩

/-- An explicit nonconsecutive instance whose exponent is determined by its three shifts. -/
theorem sparse025_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      c*X^2/(Real.log X)^(2/3 : ℝ) ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, (shiftLeast {0,2,5} n : ℝ) ∧
      (∑ n ∈ Icc 1 ⌊X⌋₊, (shiftLeast {0,2,5} n : ℝ)) ≤ C*X^2/(Real.log X)^(2/3 : ℝ) := by
  have hc : ({0,2,5} : Finset ℕ).card = 3 := by decide
  have he : 1-1/((({0,2,5}:Finset ℕ).card:ℕ):ℝ) = (2/3:ℝ) := by rw [hc]; norm_num
  simpa only [he] using fixed_shifts_order {0,2,5} (by decide) (by decide)

end Erdos394

import ShiftDefs
import StrongOrder

open Finset Filter
namespace Erdos394

/-- On a consecutive shift set, the same literal sum recovers the original one. -/
theorem shiftSumNat_range (k N : ℕ) : shiftSumNat (range k) N = sumT k N := by
  symm
  unfold sumT shiftSumNat
  simp only [shiftLeast_range]
  apply sum_bij (fun i _ => i+1)
  · intro i hi
    exact mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩
  · intro i _ j _ h; omega
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
  · intro _ _; rfl

/-- The original sharp theorem in the literal 1-to-floor summation convention. -/
theorem consecutive_order_literal (k : ℕ) (hk : 2 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      c*X^2/(Real.log X)^(1-1/(k:ℝ)) ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, (t k n : ℝ) ∧
      (∑ n ∈ Icc 1 ⌊X⌋₊, (t k n : ℝ)) ≤ C*X^2/(Real.log X)^(1-1/(k:ℝ)) := by
  have he (N : ℕ) : sumT k N = ∑ n ∈ Icc 1 N, (t k n : ℝ) := by
    simpa [shiftSumNat] using (shiftSumNat_range k N).symm
  simpa only [he] using sharp_order_explicit k hk

/-- The sparse three-shift polynomial has a different first root from its consecutive counterpart. -/
theorem sparse025_at_seven : shiftLeast {0,2,5} 7 = 2 ∧ t 3 7 = 5 := by
  have hD : (0:ℕ) ∈ ({0,2,5}:Finset ℕ) := by decide
  have hs := shiftLeast_spec hD (by decide : 0 < 7)
  have hu : shiftLeast {0,2,5} 7 ≤ 2 := shiftLeast_le_of_dvd (by decide)
    (by decide : 7 ∣ shiftWindow {0,2,5} 2)
  have hbad (m : ℕ) (hm : 0<m) (hn : m<2) : ¬7 ∣ shiftWindow {0,2,5} m := by
    interval_cases m; decide
  have hc := t_spec (by decide : 0<3) (by decide : 0<7)
  have hv : t 3 7 ≤ 5 := t_le_of_dvd (by decide) (by decide : 7 ∣ window 3 5)
  have hbad' (m : ℕ) (hm : 0<m) (hn : m<5) : ¬7 ∣ window 3 m := by
    interval_cases m <;> decide
  exact ⟨le_antisymm hu (le_of_not_gt (fun h => hbad _ hs.1 h hs.2)),
    le_antisymm hv (le_of_not_gt (fun h => hbad' _ hc.1 h hc.2))⟩

end Erdos394
#print axioms Erdos394.consecutive_order_literal
#print axioms Erdos394.sparse025_at_seven

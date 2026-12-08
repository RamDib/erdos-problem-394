import WeightedMomentAssembly
import WeightedShellSummation
import WeightedFiberBridge

/-! Unconditional local weighted upper bound in (3.1), in terms of the
arithmetic minimum, with precisely the log-u window of the manuscript. -/
open Filter Finset
open scoped Topology BigOperators
namespace Erdos394.Weighted
open Erdos394.WeightedUpper

theorem local_weighted_upper (k : ℕ) (hk : 2 ≤ k) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ localWeightedUpper k δ (1/1000) := by
  obtain ⟨δ,hδ,hf⟩ := uniform_fiber_moments k hk
  refine ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _, ?_⟩
  intro β u hβ hb hu hul
  have hb' : β ≤ 1+δ := hb.trans (add_le_add_left (min_le_left _ _) _)
  obtain ⟨C,hC,h⟩ := weighted_shell_estimates (by omega : 0<k) hβ hu hul (hf β hβ hb')
  apply weighted_upper_bound_of_shell_estimates k β u C ((5/6:ℝ)-1/10) hu.le hC.le (by norm_num)
  filter_upwards [h] with X hX
  obtain ⟨J,A,hJA,hA⟩ := hX
  refine ⟨J,A,hJA,fun j hj => (hA j hj).trans_eq ?_⟩
  ring

#print axioms local_weighted_upper
end Erdos394.Weighted

import WeightedOrderEndpoints
import WeightedOrderLower

/-! Consequences on the precise paper window and joint convergence in probability
once the local upper estimate is supplied. The arithmetic lower estimate is
unconditional. -/
open Filter Finset
open scoped Topology
noncomputable section
namespace Erdos394.Weighted

theorem lower_paper_window {k : ℕ} (hk : 0<k) {δ β u : ℝ}
    (hδ : δ≤1) (hβ : 0≤β) (hβδ : β≤1+δ) (hu : 0<u) (hlog : |Real.log u|≤1/1000) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, c*wscale k X β u ≤ wsum k X β u := by
  apply weighted_lower_rectangle hk hβ (by linarith) hu
  have hL := (le_abs_self (Real.log u)).trans hlog
  have hh := Real.log_inv (2:ℝ)
  have ht := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
  have hL2 : (1:ℝ)/1000 ≤ Real.log 2 := by rw [hh] at ht; norm_num at ht; linarith
  exact (Real.log_le_log_iff hu (by norm_num)).mp (hL.trans hL2)

theorem weighted_order_of_local_upper {k : ℕ} (hk : 0<k) {δ : ℝ}
    (hδ : δ≤1) (hUpper : localWeightedUpper k δ (1/1000))
    {β u : ℝ} (hβ : 0≤β) (hβδ : β≤1+δ) (hu : 0<u) (hlog : |Real.log u|≤1/1000) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      c*wscale k X β u ≤ wsum k X β u ∧ wsum k X β u ≤ C*wscale k X β u := by
  obtain ⟨c,hc,hl⟩ := lower_paper_window hk hδ hβ hβδ hu hlog
  obtain ⟨C,hC,hu'⟩ := hUpper β u hβ hβδ hu hlog
  exact ⟨c,C,hc,hC,hl.and hu'⟩

/-- Convergence in probability, with varying finite sample spaces, stated
as convergence of their deviation masses to zero. -/
theorem convergence_of_weighted_upper {k : ℕ} (hk : 2≤k) {δ τ : ℝ}
    (hδ : 0<δ) (hτ : 0<τ) (hU : localWeightedUpper k δ τ) (u v ε : ℝ) (hε : 0<ε) :
    Tendsto (fun X : ℕ => ∑ i ∈ (Icc 1 X).filter (fun i =>
      ε ≤ |obs k X i u v / Real.log (Real.log X) - (u-v*Real.log (k:ℝ))/(k:ℝ)|),
      probWeight k X i) atTop (𝓝 0) := by
  obtain ⟨c,C,hc,_,hb⟩ := quantitative_tails_of_weighted_upper k hk δ τ hδ hτ hU u v ε hε
  have ht := ((tendsto_rpow_neg_atTop hc).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
  apply squeeze_zero' _ hb (by simpa only [mul_zero,Function.comp_apply] using ht)
  exact Eventually.of_forall fun X => sum_nonneg fun i _ =>
    div_nonneg (Nat.cast_nonneg _) (by rw [wsum_one_one]; positivity)

#print axioms weighted_order_of_local_upper
#print axioms convergence_of_weighted_upper
end Erdos394.Weighted

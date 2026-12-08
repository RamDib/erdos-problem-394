import StrongOrder
import WeightedWindow

noncomputable section
open Filter Finset
namespace Erdos394.Weighted

theorem wsum_base_eq_sumT (k X : ℕ) : wsum k X 1 1 = sumT k X := by
  rw [wsum_one_one, sumT]
  symm
  apply sum_bij (fun i _ => i+1)
  · intro i hi
    exact mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩
  · intro i _ j _ h; omega
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
  · intro _ _; rfl

theorem wscale_at_origin (k : ℕ) {X : ℕ} (hX : 1 < (X:ℝ)) :
    wscale k X 1 1 = scale k X := by
  unfold wscale scale a
  have hl := Real.log_pos hX
  rw [Real.rpow_one, show 1/(k:ℝ)-1 = -(1-(k:ℝ)⁻¹) by rw [one_div];ring,
    Real.rpow_neg hl.le]
  norm_num [div_eq_mul_inv]

/-- The normalization in the moment transfer is already a theorem, unconditionally. -/
theorem base_order (k : ℕ) (hk : 2 ≤ k) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      c*wscale k X 1 1 ≤ wsum k X 1 1 ∧ wsum k X 1 1 ≤ C*wscale k X 1 1 := by
  obtain ⟨c,C,hc,hC,hX⟩ := sharp_order k hk
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hX, tendsto_natCast_atTop_atTop.eventually_gt_atTop (1:ℝ)] with X hx hx'
  simpa [wsum_base_eq_sumT,wscale_at_origin k hx'] using hx

/-- Quantified logarithmic tails for every linear combination, conditional
only on the presently separate weighted upper bound (3.1). -/
theorem quantitative_tails_of_weighted_upper (k : ℕ) (hk : 2 ≤ k)
    (δ τ : ℝ) (hδ : 0<δ) (hτ : 0<τ) (hU : localWeightedUpper k δ τ)
    (u v ε : ℝ) (hε : 0<ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ i ∈ (Icc 1 X).filter (fun i =>
        ε ≤ |obs k X i u v / Real.log (Real.log X) - (u-v*Real.log (k:ℝ))/(k:ℝ)|),
          probWeight k X i) ≤ C * (Real.log X)^(-c) := by
  obtain ⟨c,_,hc,_,hx⟩ := base_order k hk
  exact corollary4_of_local_weighted_upper k (by omega) δ τ hδ hτ hU
    ⟨c,hc,hx.mono fun _ H => H.1⟩ u v ε hε

#print axioms quantitative_tails_of_weighted_upper
end Erdos394.Weighted

import LowerPrimeBlock
import ArithmeticMeanBlock

open scoped BigOperators Topology
open Filter Finset

namespace Erdos394
open ArithmeticMean

/-- Unconditional lower half of the strong Erdős--Hall order. -/
theorem sharpOrder_lower {k : ℕ} (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * scale k X ≤ sumT k X := by
  obtain ⟨c,hc,hred⟩ := Lower.sumT_ge_truncated_mass hk
  let K := (16:ℝ)^((k:ℝ)⁻¹) * (Real.exp (3*(k:ℝ)⁻¹) * (2:ℝ)^(k+1) * 2)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨c/K,div_pos hc hK,?_⟩
  filter_upwards [hred,eventually_ge_atTop (2^16 : ℕ)] with X h hX
  have hx : (2:ℝ)^16 ≤ X := by exact_mod_cast hX
  have hl : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  let T := lowerModuli k ⌊(X:ℝ)^(1/4:ℝ)⌋₊
  have he := lower_weight_sum_log_cutoff k hk (X:ℝ) hx
  change (Real.log (X:ℝ))^((k:ℝ)⁻¹) ≤ K * ∑ s ∈ T, lowerWeight k s at he
  have hs := h T (by
    intro s hs
    obtain ⟨hb,hsf,hpr⟩ := mem_filter.mp hs
    exact ⟨hsf,(Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)).1 (mem_Icc.mp hb).2,hpr⟩)
  apply le_trans _ hs
  change c/K * scale k X ≤ c*(X:ℝ)^2/Real.log X * ∑ s ∈ T, lowerWeight k s
  have hpos := Real.rpow_pos_of_pos hl (k:ℝ)⁻¹
  calc
    _ = (c*(X:ℝ)^2/Real.log X) * ((Real.log (X:ℝ))^((k:ℝ)⁻¹) / K) := by
      rw [scale,a,Real.rpow_sub hl,Real.rpow_one]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hK).2 (by simpa only [mul_comm K] using he))
      (by positivity)

/-- The lower half alone excludes every strictly larger logarithmic exponent. -/
theorem no_upper_above_sharp_exponent {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : a k < b) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      sumT k X ≤ C * ((X : ℝ)^2 / Real.log (X : ℝ)^b) := by
  rintro ⟨C,hC,hu⟩
  obtain ⟨c,hc,hl⟩ := sharpOrder_lower hk
  let d := b-a k
  have hd : 0 < d := sub_pos.mpr hb
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ)^(-d)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hd).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have he := ht.eventually (gt_mem_nhds (div_pos hc hC))
  have hfalse : ∀ᶠ X : ℕ in atTop, False := by
    filter_upwards [hu,hl,he,eventually_ge_atTop (2 : ℕ)] with X hU hL hs hX
    have hp : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
    have hscale : 0 < scale k X := div_pos (pow_pos (by exact_mod_cast (by omega : 0 < X)) _) (Real.rpow_pos_of_pos hp _)
    have heq : (X : ℝ)^2 / Real.log (X : ℝ)^b = Real.log (X : ℝ)^(-d)*scale k X := by
      have hsum : -d + -a k = -b := by dsimp [d]; ring
      simp only [scale,div_eq_mul_inv,← Real.rpow_neg hp.le]
      rw [mul_left_comm,← Real.rpow_add hp,hsum]
    have hmult : C * Real.log (X : ℝ)^(-d) < c := by
      simpa only [mul_comm] using (lt_div_iff₀ hC).mp hs
    rw [heq,← mul_assoc] at hU
    exact (not_lt_of_ge (hL.trans hU)) (mul_lt_mul_of_pos_right hmult hscale)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hfalse
  exact hN N le_rfl

theorem no_upper_above_half {b : ℝ} (hb : 1/2 < b) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      sumT 2 X ≤ C * ((X : ℝ)^2 / Real.log (X : ℝ)^b) :=
  no_upper_above_sharp_exponent (k := 2) (by decide) (by rw [show a 2 = 1/2 by norm_num [a]]; exact hb)

end Erdos394
#print axioms Erdos394.sharpOrder_lower
#print axioms Erdos394.no_upper_above_sharp_exponent
#print axioms Erdos394.no_upper_above_half

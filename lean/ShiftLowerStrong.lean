import ShiftLowerTickets
import ShiftArithmetic

open scoped BigOperators Topology
open Filter Finset

namespace Erdos394
open ArithmeticMean

/-- The lower half of the sharp shift-set order with the actual cardinality
of D in the logarithmic exponent. -/
theorem shift_sharp_lower_nat (D : Finset ℕ) (h0 : 0 ∈ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * scale D.card X ≤ shiftSumNat D X := by
  let k := D.card
  let H := max k (D.sup id + 1)
  have hD : ∀ d ∈ D, d < H := fun d hd => (Nat.lt_succ_of_le (le_sup (f := id) hd)).trans_le (le_max_right _ _)
  have hk : 0 < k := card_pos.mpr ⟨0,h0⟩
  obtain ⟨c,hc,hred⟩ := ShiftLower.shiftSum_ge_truncated_mass h0 hD rfl hk (le_max_left k (D.sup id + 1))
  let K := (16:ℝ)^((k:ℝ)⁻¹) * (Real.exp (3*(k:ℝ)⁻¹) * (2:ℝ)^(k+1) * 2) * 2^H
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨c/K,div_pos hc hK,?_⟩
  filter_upwards [hred,eventually_ge_atTop (2^16 : ℕ)] with X h hX
  have hx : (2:ℝ)^16 ≤ X := by exact_mod_cast hX
  have hl : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  let T := lowerModuli H ⌊(X:ℝ)^(1/4:ℝ)⌋₊
  have he := lower_weight_sum_log_cutoff_independent k H hk (X:ℝ) hx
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


/-- The same lower bound at every sufficiently large real cutoff. -/
theorem shift_sharp_lower_real (D : Finset ℕ) (h0 : 0 ∈ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c*X^2/(Real.log X)^(1-1/(D.card:ℝ)) ≤ shiftSum D X := by
  obtain ⟨c,hc,h⟩ := shift_sharp_lower_nat D h0
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max (N:ℝ) 4)] with X hx
  let n := ⌊X⌋₊
  have hN' : N ≤ n := Nat.le_floor ((le_max_left _ _).trans hx)
  have hx4 : 4 ≤ X := (le_max_right _ _).trans hx
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (Nat.le_floor (by norm_num; linarith : ((2:ℕ):ℝ) ≤ X))
  have hnX : (n:ℝ) ≤ X := Nat.floor_le (by linarith)
  have hXn : X ≤ 2*n := by have := Nat.lt_floor_add_one X; dsimp [n] at *; linarith
  have hnl := Real.log_pos (by linarith : (1:ℝ)<n)
  have hkn : (1:ℝ) ≤ D.card := by exact_mod_cast (card_pos.mpr (show D.Nonempty from ⟨0,h0⟩))
  have ha : 0 ≤ a D.card := by unfold a; have := inv_le_one_of_one_le₀ hkn; linarith
  have hlow := Real.rpow_le_rpow hnl.le (Real.log_le_log (by linarith) hnX) ha
  apply le_trans _ (hN n hN')
  have hrat : X^2 / (Real.log X)^a D.card ≤ (4*(n:ℝ)^2)/(Real.log n)^a D.card :=
    div_le_div₀ (by positivity) (by nlinarith) (Real.rpow_pos_of_pos hnl _) hlow
  calc
    _ = (c/4)*(X^2/(Real.log X)^a D.card) := by rw [a,one_div]; ring
    _ ≤ c/4*((4*(n:ℝ)^2)/(Real.log n)^a D.card) := mul_le_mul_of_nonneg_left hrat (by positivity)
    _ = _ := by unfold scale; ring

end Erdos394
#print axioms Erdos394.shift_sharp_lower_nat
#print axioms Erdos394.shift_sharp_lower_real

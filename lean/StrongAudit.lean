import StrongOrder

/-! Terminal declarations and the literal target of the manuscript.
Run from this project with `lake env lean -DwarningAsError=true StrongAudit.lean`. -/

open Filter Finset
open scoped Asymptotics

namespace Erdos394

/-- Agreement with the infimum definition of the least positive start. -/
theorem t_eq_catalogue_inf (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    t k n = sInf {m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ range k, (m+i)} := by
  have hspec : t k n ∈ {m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ range k, (m+i)} :=
    t_spec hk hn
  have hne : {m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ range k, (m+i)}.Nonempty :=
    ⟨t k n, hspec⟩
  have hmin := Nat.sInf_mem hne
  exact le_antisymm (t_le_of_dvd hmin.1 hmin.2) (Nat.sInf_le hspec)

#print axioms t_eq_catalogue_inf

private theorem sumT_eq_Icc (k M : ℕ) :
    sumT k M = ∑ n ∈ Icc 1 M, (t k n : ℝ) := by
  unfold sumT
  apply sum_bij (fun i _ => i+1)
  · intro i hi
    exact mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩
  · intro i _ j _ h
    omega
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
  · intro _ _
    rfl

/-- The literal sum, with a real cutoff and the exact logarithmic exponent. -/
theorem strong_order_literal (k : ℕ) (hk : 2 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      c*X^2/(Real.log X)^(1-1/(k:ℝ)) ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, (t k n : ℝ) ∧
      (∑ n ∈ Icc 1 ⌊X⌋₊, (t k n : ℝ)) ≤ C*X^2/(Real.log X)^(1-1/(k:ℝ)) := by
  simpa only [sumT_eq_Icc] using sharp_order_explicit k hk

/-- The first Erdős--Hall question, stated with real cutoffs and exponent one-half. -/
theorem erdos394_i_literal :
    (fun X : ℝ => ∑ n ∈ Icc 1 ⌊X⌋₊, (t 2 n : ℝ)) =O[atTop]
      (fun X : ℝ => X^2/(Real.log X)^(1/2 : ℝ)) := by
  obtain ⟨_,C,_,hC,h⟩ := strong_order_literal 2 (by decide)
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with X hX hX1
  have hsum : 0 ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, (t 2 n : ℝ) := by positivity
  have hscale : 0 ≤ X^2/(Real.log X)^(1/2 : ℝ) :=
    div_nonneg (sq_nonneg X) (Real.rpow_nonneg (Real.log_pos hX1).le _)
  have a2 : 1 - 1 / (↑(2 : ℕ) : ℝ) = (1/2 : ℝ) := by norm_num
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsum, abs_of_nonneg hscale]
  simpa only [a2, mul_div_assoc] using hX.2

/-- The second Erdős--Hall question, stated with the literal sums over real cutoffs. -/
theorem erdos394_ii_literal (k : ℕ) (hk : 2 ≤ k) :
    (fun X : ℝ => ∑ n ∈ Icc 1 ⌊X⌋₊, (t (k+1) n : ℝ)) =o[atTop]
      (fun X : ℝ => ∑ n ∈ Icc 1 ⌊X⌋₊, (t k n : ℝ)) := by
  exact ((erdos_hall_questions.2 k hk).comp_tendsto
    (tendsto_nat_floor_atTop (α := ℝ))).congr'
      (Filter.Eventually.of_forall fun _ => sumT_eq_Icc _ _)
      (Filter.Eventually.of_forall fun _ => sumT_eq_Icc _ _)

/-- The sharp order excludes a little-o estimate with an exponent above one-half,
with the same real-cutoff convention as the published questions. -/
theorem not_little_o_above_half_literal {b : ℝ} (hb : 1/2 < b) :
    ¬ ((fun X : ℝ => ∑ n ∈ Icc 1 ⌊X⌋₊, (t 2 n : ℝ)) =o[atTop]
      (fun X : ℝ => X^2/(Real.log X)^b)) := by
  intro h
  have hNat := h.comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have h₁ := Asymptotics.isLittleO_iff.mp hNat (c := 1) (by norm_num)
  refine optimal_half.2 b hb ⟨1, by norm_num, ?_⟩
  filter_upwards [h₁, eventually_gt_atTop (1 : ℕ)] with N hN hN1
  have hR : 1 < (N:ℝ) := by exact_mod_cast hN1
  rw [Function.comp_apply, Function.comp_apply, Nat.floor_natCast,
    ← sumT_eq_Icc, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sumT_nonneg _ _),
    abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (Real.log_pos hR).le _))]
    at hN
  exact hN

/-- The stronger exponent assertion below `log 2` is false. -/
theorem hall_strong_statement_false_literal :
    ¬ (∀ b < Real.log 2,
      (fun X : ℝ => ∑ n ∈ Icc 1 ⌊X⌋₊, (t 2 n : ℝ)) =o[atTop]
        (fun X : ℝ => X^2/(Real.log X)^b)) := by
  intro h
  have hhalf := Real.log_lt_sub_one_of_pos (x := (1/2 : ℝ)) (by norm_num) (by norm_num)
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one, zero_sub] at hhalf
  let b : ℝ := (1/2 + Real.log 2)/2
  have hbl : (1/2 : ℝ) < b := by dsimp [b]; linarith
  have hbr : b < Real.log 2 := by dsimp [b]; linarith
  exact not_little_o_above_half_literal hbl (h b hbr)

#print axioms not_little_o_above_half_literal
#print axioms hall_strong_statement_false_literal
#print axioms strong_order_literal
#print axioms erdos394_i_literal
#print axioms erdos394_ii_literal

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

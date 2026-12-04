import OpenTransfer
import OriginalFrequency

open Finset MeasureTheory
open scoped BigOperators
namespace Erdos394.CRTFourthMoment

/-- Triangle inequality for the actual multiplicity-weighted rank strata. -/
theorem fourth_strata_weighted_error (k m : ℕ) [NeZero k]
    (F G W : ∀ j, Occurrences j → ValidColumnWords k j m → ℝ)
    (hb : ∀ j ∈ Icc 1 4, ∀ σ w, |F j σ w - G j σ w| ≤ W j σ w) :
    |fourthStratumSum k m F - fourthStratumSum k m G| ≤ fourthStratumSum k m W := by
  classical
  unfold fourthStratumSum
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg j.factorial : (0:ℝ) ≤ j.factorial)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro σ _
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => hb j hj σ w)

set_option maxHeartbeats 1500000 in
/-- Global transfer with no phase-error hypothesis. The geometric base is
prescribed before the dimension, the prime powers, and the interval length. -/
theorem original_fourth_open_geometric (k b : ℕ) [NeZero k] (hk : 2 ≤ k) (hb : 1 ≤ b)
    (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ), 0 < m → ∀ (p e : Fin m → ℕ), (∀ i, (p i).Prime) → (∀ i, 0 < e i) →
    Pairwise (fun i j => (p i ^ e i).Coprime (p j ^ e j)) → ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
    let L := k^m-1
    let q (i) := p i ^ e i
    let F := (openInterval h).indicator (fun _ => (1 : ℝ))
    |(∫ u, ((∑ d : NonzeroWord (Fin m) k, F (∑ i, (d.val i).val • originalUnitPhase q u i)) - (L : ℝ)*h)^4
      ∂Measure.pi (fun i => uniformUnitMeasure (q i))) -
      fourthStratumSum k m (fun _ σ w => haarColumnCorr q h σ.val w.val (frequentDigitColumns w.val δ))| ≤ C/(b:ℝ)^m := by
  classical
  obtain ⟨C,hC,hbound⟩ := total_four_word_weight_geometric k b (by omega) hb δ hδ
  refine ⟨C,hC,?_⟩
  intro m hm p e hp he hcop h hh h1
  let q (i) := p i ^ e i
  have hq (i) : 1 < q i := one_lt_pow₀ (hp i).one_lt (he i).ne'
  dsimp only
  unfold openInterval
  rw [original_fourth_by_distinct_columns k m q (fun i => (hq i).le) hcop h
    (fun _ w => frequentDigitColumns w δ)]
  refine (fourth_strata_weighted_error k m
    (fun _ σ w => groupedColumnCorr q h σ.val w.val (frequentDigitColumns w.val δ))
    (fun _ σ w => haarColumnCorr q h σ.val w.val (frequentDigitColumns w.val δ))
    (fun _ σ w => fourWordWeight p e δ σ.val w.val) ?_).trans (hbound m p e hp he hcop)
  intro j _ σ w
  exact groupedColumnCorr_open_replacement q (fun i => (hq i).le) hh h1 σ.val w.val _
    (fun v => frequent_coupling_modulus_gt_one (by omega) hm δ hδ w.val v q hq)

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.fourth_strata_weighted_error
#print axioms Erdos394.CRTFourthMoment.original_fourth_open_geometric

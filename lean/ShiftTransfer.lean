import ShiftGrouped
import GeometricTransfer
import SaturatedCRTRecovery

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment

private theorem shiftRow_bounded {J : Type*} [Fintype J] (d : Fin 4 → J → ℕ)
    (off : Fin 4 → UnitAddCircle) {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1)
    (y : J → UnitAddCircle) : |openRowProduct d off h y| ≤ 1 := by
  classical
  unfold openRowProduct
  rw [abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro a _
  by_cases hmem : (∑ j, d a j • y j) + off a ∈ openInterval h
  · rw [Set.indicator_of_mem hmem,abs_le]; constructor <;> linarith
  · rw [Set.indicator_of_not_mem hmem,zero_sub,abs_neg,abs_of_nonneg hh]; exact h1

theorem shift_grouped_open_replacement {k j m : ℕ} [NeZero k] (A : ShiftAlphabet k) (q : Fin m → ℕ) (hq : ∀ i, 0 < q i)
    {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1)
    (σ : Fin 4 → Fin j) (w : Fin m → DigitColumn k j) (S : Finset (DigitColumn k j))
    (hQ : ∀ v : ↥S, 1 < fiberModulus (selectedWordGroup w S) q v) :
    |shiftGroupedColumnCorr A q h σ w S - shiftHaarColumnCorr A q h σ w S| ≤
      8 * ∑ a, ∑ v : ↥S, (A.digit (v.val (σ a)) : ℝ) * unitPhaseError (fiberModulus (selectedWordGroup w S) q v) := by
  classical
  let g := selectedWordGroup w S
  let Q (v : ↥S) := fiberModulus g q v
  let μ := Measure.pi (fun i : groupFiber g none => uniformUnitMeasure (q i.val))
  let ν := Measure.pi (fun v => unitPhaseMeasure (Q v))
  let d (a : Fin 4) (v : ↥S) := A.digit (v.val (σ a))
  let off := shiftGroupOutside A w S q σ
  letI (i : groupFiber g none) : IsProbabilityMeasure (uniformUnitMeasure (q i.val)) :=
    SaturatedRecovery.unit_probability _ (hq _)
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  letI (v : ↥S) : IsFiniteMeasure (unitPhaseMeasure (Q v)) :=
    unitPhaseMeasure_isFinite _ (by have := hQ v; change 1 < Q v at this; omega)
  letI : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (Measure.pi _))
  let f (z : (∀ i : groupFiber g none, ↥(unitResidues (q i.val))) × (↥S → UnitAddCircle)) :=
    openRowProduct d (off z.1) h z.2
  have hm : Measurable f := by
    apply Finset.measurable_prod
    intro a _
    apply Measurable.sub _ measurable_const
    apply (measurable_const.indicator (measurableSet_projected_Ioo h)).comp
    apply Measurable.add _ ((measurable_of_countable (fun u => off u a)).comp measurable_fst)
    exact (continuous_finset_sum _ fun v _ => (continuous_const_smul (d a v)).comp (continuous_apply v)).measurable.comp measurable_snd
  have hi : Integrable f (μ.prod ν) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun z => shiftRow_bounded d (off z.1) hh h1 z.2)
  change |(∫ z, f z ∂μ.prod ν) - (∫ u, ∫ y, f (u,y) ∂volume ∂μ)| ≤ _
  rw [integral_prod f hi, ← integral_sub Integrable.of_finite Integrable.of_finite]
  have hb (u) : ‖(∫ y, f (u,y) ∂ν) - (∫ y, f (u,y))‖ ≤
      8 * ∑ a, ∑ v, (d a v : ℝ) * unitPhaseError (Q v) :=
    open_row_product_replacement Q hQ d (off u) hh h1
  simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hb)

/-- A bounded alphabet fixing zero multiplies each ordinary replacement budget
by at most cap + 1. This holds for repeated and zero digits as well. -/
theorem shift_error_le_word_weight {k j m : ℕ} [NeZero k] (A : ShiftAlphabet k) (p e : Fin m → ℕ)
    (δ : ℝ) (row : Fin 4 → Fin j) (w : Fin m → DigitColumn k j) :
    8 * ∑ a, ∑ v : ↥(frequentDigitColumns w δ), (A.digit (v.val (row a)) : ℝ) *
      unitPhaseError (fiberModulus (selectedWordGroup w (frequentDigitColumns w δ)) (fun i => p i^e i) v)
    ≤ ((A.cap:ℝ)+1)*fourWordWeight p e δ row w := by
  classical
  have hd (b : Fin k) : A.digit b ≤ (A.cap+1)*b.val := by
    by_cases hb : b = 0
    · simp [hb,A.digit_zero]
    · have h1 : 1 ≤ b.val := Nat.one_le_iff_ne_zero.mpr (fun h => hb (Fin.ext (by simpa using h)))
      exact (A.le_cap b).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ h1))
  unfold fourWordWeight
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold unitPhaseError; positivity)
  exact_mod_cast hd (v.val (row a))

/-- Uniform geometric replacement error for the original shifted-digit
open-interval count, across every ordered quadruple at once. -/
theorem shift_original_fourth_open_geometric {k : ℕ} [NeZero k] (A : ShiftAlphabet k)
    (b : ℕ) (hk : 2 ≤ k) (hb : 1 ≤ b) (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ), 0 < m → ∀ (p e : Fin m → ℕ), (∀ i, (p i).Prime) → (∀ i, 0 < e i) →
    Pairwise (fun i j => (p i^e i).Coprime (p j^e j)) → ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
    let L := k^m-1
    let q (i) := p i^e i
    |(∫ u, (shiftOriginalCount A q h u - (L:ℝ)*h)^4 ∂Measure.pi (fun i => uniformUnitMeasure (q i))) -
      fourthStratumSum k m (fun _ σ w => shiftHaarColumnCorr A q h σ.val w.val (frequentDigitColumns w.val δ))| ≤
      C/(b:ℝ)^m := by
  classical
  obtain ⟨C,hC,hbound⟩ := total_four_word_weight_geometric k b (by omega) hb δ hδ
  let c := (A.cap:ℝ)+1
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c*C,by positivity,?_⟩
  intro m hm p e hp he hcop h hh h1
  let q (i) := p i^e i
  have hq (i) : 1 < q i := one_lt_pow₀ (hp i).one_lt (he i).ne'
  dsimp only
  rw [shift_original_fourth_by_distinct_columns A q (fun i => (hq i).le) hcop h
    (fun _ w => frequentDigitColumns w δ)]
  apply (fourth_strata_weighted_error k m _ _ (fun _ σ w => c * fourWordWeight p e δ σ.val w.val) ?_).trans
  · have heq : fourthStratumSum k m (fun _ σ w => c * fourWordWeight p e δ σ.val w.val) =
        c*fourthStratumSum k m (fun _ σ w => fourWordWeight p e δ σ.val w.val) := by
      unfold fourthStratumSum
      simp_rw [← mul_sum,mul_div_assoc,← mul_sum]
    rw [heq,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hbound m p e hp he hcop) hc.le
  · intro j _ σ w
    exact (shift_grouped_open_replacement A q (fun i => (hq i).le) hh h1 σ.val w.val _
      (fun v => frequent_coupling_modulus_gt_one (by omega) hm δ hδ w.val v q hq)).trans
      (shift_error_le_word_weight A p e δ σ.val w.val)

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.shift_grouped_open_replacement
#print axioms Erdos394.CRTFourthMoment.shift_error_le_word_weight
#print axioms Erdos394.CRTFourthMoment.shift_original_fourth_open_geometric

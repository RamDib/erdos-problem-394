import CRTFourthMoment
import CRTUnitQuantileRows
import Mathlib.MeasureTheory.Integral.Pi

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment

def rowMultiplicity {I K : Type*} [Fintype K] [DecidableEq I] (t : K → I) (i : I) : ℕ :=
  (univ.filter fun k => t k = i).card

def oneBitMoment (h : ℝ) (m : ℕ) : ℝ := h * (1-h)^m + (1-h)*(-h)^m

def diagonalCoefficient {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (h : ℝ) (t : K → I) : ℝ := ∏ i, oneBitMoment h (rowMultiplicity t i)

private theorem factor_by_label {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (t : K → I) (f : I → ℝ) : ∏ k, f (t k) = ∏ i, (f i)^(rowMultiplicity t i) := by
  simpa [rowMultiplicity] using (prod_fiberwise' univ t f).symm

theorem diagonalCoefficient_singleton {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (h : ℝ) (t : K → I) {i : I} (hs : rowMultiplicity t i = 1) :
    diagonalCoefficient h t = 0 := by
  apply prod_eq_zero (mem_univ i)
  rw [hs]
  simp [oneBitMoment]
  ring

private theorem multiplicities_sum {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (t : K → I) : ∑ i, rowMultiplicity t i = Fintype.card K := by
  simpa [rowMultiplicity] using (sum_fiberwise' univ t (fun _ => (1 : ℕ)))

theorem diagonalCoefficient_four_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (t : Fin 4 → I) :
    0 ≤ diagonalCoefficient h t := by
  classical
  by_cases hs : ∃ i, rowMultiplicity t i = 1
  · obtain ⟨_,hi⟩ := hs
    rw [diagonalCoefficient_singleton h t hi]
  apply prod_nonneg
  intro i _
  have htot : ∑ j, rowMultiplicity t j = 4 := multiplicities_sum t
  have he := sum_erase_add (univ : Finset I) (rowMultiplicity t) (mem_univ i)
  have hthree : rowMultiplicity t i ≠ 3 := by
    intro hi
    have hrem : ∑ j ∈ (univ.erase i), rowMultiplicity t j = 1 := by omega
    have hpos : 0 < ∑ j ∈ (univ.erase i), rowMultiplicity t j := by omega
    obtain ⟨j,hj,hv⟩ : ∃ j ∈ univ.erase i, 0 < rowMultiplicity t j := by
      by_contra! ha
      have hz := sum_eq_zero (s := univ.erase i) (f := rowMultiplicity t) (fun j hj => Nat.eq_zero_of_le_zero (ha j hj))
      omega
    have hle := single_le_sum (fun j _ => Nat.zero_le (rowMultiplicity t j)) hj
    exact hs ⟨j,by omega⟩
  have h_one : rowMultiplicity t i ≠ 1 := fun hi => hs ⟨i,hi⟩
  have hc : rowMultiplicity t i = 0 ∨ rowMultiplicity t i = 2 ∨ rowMultiplicity t i = 4 := by omega
  have hc0 : 0 ≤ 1 - h := sub_nonneg.mpr h1
  rcases hc with h | h | h <;> rw [h,oneBitMoment] <;> positivity

theorem diagonalCoefficient_bernoulli {n : ℕ} (h : ℝ) (t : Fin 4 → Fin n) :
    diagonalCoefficient h t =
      bernoulliExpect h (fun b => ∏ k, ((if b (t k) then (1:ℝ) else 0)-h)) := by
  unfold bernoulliExpect diagonalCoefficient
  have he (b : Fin n → Bool) := factor_by_label t (fun i => (if b i then (1:ℝ) else 0)-h)
  simp_rw [he]
  simp_rw [← prod_mul_distrib]
  let g (i : Fin n) (b : Bool) := bitWeight h b * ((if b then (1:ℝ) else 0) - h) ^ rowMultiplicity t i
  change _ = ∑ x : Fin n → Bool, ∏ i, g i (x i)
  rw [← Fintype.prod_sum g]
  dsimp only [g]
  apply prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [oneBitMoment,bitWeight,ite_true,ite_false,Bool.false_eq_true,zero_sub]

/-- Any subcollection of full-rank tuples has total at most the complete
independent fourth moment, because every mixed four-occurrence coefficient
is nonnegative (and a singleton coefficient vanishes). -/
theorem sum_diagonalCoefficient_le {n : ℕ} (C : Finset (Fin 4 → Fin n))
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∑ t ∈ C, diagonalCoefficient h t ≤ (n:ℝ)*h + 3*((n:ℝ)*h)^2 := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun t _ _ => diagonalCoefficient_four_nonneg h0 h1 t))
  refine le_trans ?_ (bernoulliExpect_centered_fourth_le h0 h1 n)
  apply le_of_eq
  simp_rw [diagonalCoefficient_bernoulli]
  unfold bernoulliExpect bernoulliCentered
  rw [sum_comm]
  simp_rw [fourthPower_sum,mul_sum]


theorem diagonalCoefficient_injective {I R K : Type*} [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] [Fintype K] (h : ℝ) (t : K → R)
    (g : R → I) (hg : Function.Injective g) :
    diagonalCoefficient h t = diagonalCoefficient h (g ∘ t) := by
  unfold diagonalCoefficient
  apply Fintype.prod_of_injective g hg
  · intro i hi
    have hz : (univ.filter fun k => g (t k) = i) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro k _ he
      exact hi ⟨t k,he⟩
    simp [rowMultiplicity,Function.comp_def,hz,oneBitMoment]
  · intro i
    simp [rowMultiplicity,Function.comp_def,hg.eq_iff]

private theorem centered_indicator_power_integral {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (B : Set Z) (hB : MeasurableSet B)
    {h : ℝ} (hm : μ.real B = h) (m : ℕ) :
    (∫ z, (B.indicator (fun _ => (1:ℝ)) z - h)^m ∂μ) = oneBitMoment h m := by
  classical
  have he : (fun z => (B.indicator (fun _ => (1:ℝ)) z - h)^m) =
      B.piecewise (fun _ => (1-h)^m) (fun _ => (-h)^m) := by
    funext z
    by_cases hz : z ∈ B <;> simp [hz,Set.piecewise,Set.indicator]
  rw [he, integral_piecewise hB (integrable_const _).integrableOn (integrable_const _).integrableOn]
  simp [oneBitMoment,measureReal_compl hB,hm,smul_eq_mul]

/-- Full rank makes the repeated tests on all selected Haar phases exactly the
appropriate mixed coefficient. Arbitrary fixed offsets are allowed per row. -/
theorem fullRank_haar_coefficient {I J K : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype K] (t : K → I) (A : I → J → ℤ)
    (hA : Function.Surjective (fun (x : J → ℝ) i => ∑ j, (A i j : ℝ)*x j))
    (off : I → UnitAddCircle) (B : I → Set UnitAddCircle) (hB : ∀ i, MeasurableSet (B i))
    {h : ℝ} (hm : ∀ i, volume.real (B i) = h) :
    (∫ y : J → UnitAddCircle, ∏ k,
      ((B (t k)).indicator (fun _ => (1:ℝ)) (circleMatrix A y (t k) + off (t k)) - h)) =
      diagonalCoefficient h t := by
  classical
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let m := rowMultiplicity t
  let F (i : I) (z : UnitAddCircle) := ((B i).indicator (fun _ => (1:ℝ)) z - h) ^ m i
  have hF : Measurable (fun y : I → UnitAddCircle => ∏ i, F i (y i)) :=
    Finset.measurable_prod _ (fun i _ => ((((measurable_const.indicator (hB i)).comp (measurable_pi_apply i)).sub measurable_const).pow_const _))
  have hp : MeasurePreserving (fun y : J → UnitAddCircle => circleMatrix A y + off) volume volume := by
    apply (measurePreserving_add_right volume off).comp
    simpa only [volume_pi] using circleMatrix_preserves_haar A hA
  have he (y : J → UnitAddCircle) := factor_by_label t
    (fun i => (B i).indicator (fun _ => (1:ℝ)) (circleMatrix A y i + off i) - h)
  simp_rw [he]
  change (∫ y : J → UnitAddCircle, (fun z : I → UnitAddCircle => ∏ i, F i (z i)) (circleMatrix A y + off)) = _
  rw [← integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable,hp.map_eq]
  rw [integral_fintype_prod_eq_prod]
  exact prod_congr rfl (fun i _ => centered_indicator_power_integral volume (B i) (hB i) (hm i) (m i))


/-- Distinct original labels used in a specific ordered tuple. -/
abbrev activeRows {n : ℕ} (t : Fin 4 → Fin n) := ↥(univ.image t)

def activeOccurrence {n : ℕ} (t : Fin 4 → Fin n) (k : Fin 4) : activeRows t :=
  ⟨t k,mem_image.mpr ⟨k,mem_univ _,rfl⟩⟩

/-- Sum over any collection of full-rank ordered tuples. The selected matrix,
the outside distribution, and its offsets may all depend on the tuple. -/
theorem fullRank_haar_sum_le {n : ℕ} (C : Finset (Fin 4 → Fin n))
    (J Ω : (Fin 4 → Fin n) → Type*) [∀ t, Fintype (J t)] [∀ t, Fintype (Ω t)]
    (A : ∀ t, activeRows t → J t → ℤ)
    (hA : ∀ t ∈ C, Function.Surjective
      (fun (x : J t → ℝ) i => ∑ j, (A t i j : ℝ) * x j))
    (off : ∀ t, Ω t → activeRows t → UnitAddCircle)
    (w : ∀ t, Ω t → ℝ) (hw : ∀ t ∈ C, ∑ x, w t x = 1)
    (B : Set UnitAddCircle) (hB : MeasurableSet B) {h : ℝ} (hm : volume.real B = h)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    |∑ t ∈ C, ∑ x, w t x *
      ∫ y : J t → UnitAddCircle, ∏ k, (B.indicator (fun _ => (1:ℝ))
        (circleMatrix (A t) y (activeOccurrence t k) + off t x (activeOccurrence t k)) - h)| ≤
        (n : ℝ)*h + 3*((n:ℝ)*h)^2 := by
  have ge (t : Fin 4 → Fin n) (ht : t ∈ C) (x : Ω t) :
      (∫ y : J t → UnitAddCircle, ∏ k, (B.indicator (fun _ => (1:ℝ))
        (circleMatrix (A t) y (activeOccurrence t k) + off t x (activeOccurrence t k)) - h)) =
        diagonalCoefficient h t := by
    rw [fullRank_haar_coefficient (activeOccurrence t) (A t) (hA t ht) (off t x) (fun _ => B)
      (fun _ => hB) (fun _ => hm)]
    exact diagonalCoefficient_injective h (activeOccurrence t) Subtype.val Subtype.val_injective
  have he : (∑ t ∈ C, ∑ x, w t x *
      ∫ y : J t → UnitAddCircle, ∏ k, (B.indicator (fun _ => (1:ℝ))
        (circleMatrix (A t) y (activeOccurrence t k) + off t x (activeOccurrence t k)) - h)) =
      ∑ t ∈ C, diagonalCoefficient h t := by
    apply sum_congr rfl
    intro t ht
    simp_rw [ge t ht]
    rw [← sum_mul,hw t ht,one_mul]
  rw [he,abs_of_nonneg (sum_nonneg (fun t _ => diagonalCoefficient_four_nonneg h0 h1 t))]
  exact sum_diagonalCoefficient_le C h0 h1


/-- Haar mass for the literal open interval of the manuscript. -/
theorem diagonal_open_arc_volume {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    MeasurableSet (((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h) ∧
    volume.real (((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h) = h := by
  let π : ℝ → UnitAddCircle := (↑)
  have hmeas : MeasurableSet (π '' Set.Ioo 0 h) :=
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet
  refine ⟨hmeas,?_⟩
  have hinj : Set.InjOn π (Set.Ioc 0 1) := by
    intro x hx y hy he
    let x' : Set.Ioc (0 : ℝ) (0+1) := ⟨x, by simpa using hx⟩
    let y' : Set.Ioc (0 : ℝ) (0+1) := ⟨y, by simpa using hy⟩
    have hxy : x' = y' := by apply (AddCircle.equivIoc (1 : ℝ) 0).symm.injective; exact he
    exact congrArg Subtype.val hxy
  have he : π ⁻¹' (π '' Set.Ioo 0 h) ∩ Set.Ioc 0 1 = Set.Ioo 0 h := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,hyx⟩,hx⟩
      exact hinj ⟨hy.1,hy.2.le.trans h1⟩ hx hyx ▸ hy
    · intro hx
      exact ⟨⟨x,hx,rfl⟩,hx.1,hx.2.le.trans h1⟩
  change (volume (π '' Set.Ioo 0 h)).toReal = h
  rw [← quantile_to_circle_preserves.measure_preimage hmeas.nullMeasurableSet,
    uniformQuantileMeasure,Measure.restrict_apply (AddCircle.measurable_mk' hmeas)]
  change (volume (π ⁻¹' (π '' Set.Ioo 0 h) ∩ Set.Ioc 0 1)).toReal = h
  rw [he,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal h0]

end Erdos394.CRTFourthMoment

#print axioms Erdos394.CRTFourthMoment.diagonalCoefficient_singleton
#print axioms Erdos394.CRTFourthMoment.diagonalCoefficient_four_nonneg
#print axioms Erdos394.CRTFourthMoment.diagonalCoefficient_bernoulli
#print axioms Erdos394.CRTFourthMoment.sum_diagonalCoefficient_le
#print axioms Erdos394.CRTFourthMoment.diagonalCoefficient_injective
#print axioms Erdos394.CRTFourthMoment.fullRank_haar_coefficient
#print axioms Erdos394.CRTFourthMoment.fullRank_haar_sum_le
#print axioms Erdos394.CRTFourthMoment.diagonal_open_arc_volume

import Prop2CountExpansion
import Prop2CountWords
import Prop2LocalConfigurations

/-! All-rank transfer from the discrete CRT law to the grouped Haar law. -/
open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment
open SaturatedRecovery
noncomputable section
theorem count_joint_arc_unit_replacement {I R : Type*} [Fintype I] [Fintype R]
    (Q : I → ℕ) (hQ : ∀ i, 1 < Q i) (d : R → I → ℕ)
    (off : R → UnitAddCircle) (a b : R → ℝ)
    :
    |(Measure.pi (fun i => unitPhaseMeasure (Q i))).real {z | ∀ r,
       (∑ i, d r i • z i) + off r ∈ circleArc (a r) (b r)} - volume.real {z : I → UnitAddCircle | ∀ r,
       (∑ i, d r i • z i) + off r ∈ circleArc (a r) (b r)}|
       ≤ 4 * ∑ r, ∑ i, (d r i : ℝ) * unitPhaseError (Q i) := by
  classical
  let U := Measure.pi (fun _ : I => uniformQuantileMeasure)
  letI (i : I) : IsFiniteMeasure (unitPhaseMeasure (Q i)) := unitPhaseMeasure_isFinite _ (Nat.zero_lt_of_lt (hQ i))
  let A (r : R) (i : I) : ℤ := d r i
  let box := Set.pi Set.univ (fun r => circleArc (a r) (b r))
  have hbox : MeasurableSet box := MeasurableSet.pi Set.countable_univ (fun r _ => measurableSet_circleArc _ _)
  let row (z : I → UnitAddCircle) (r : R) := (∑ i, d r i • z i) + off r
  let ok (z : I → UnitAddCircle) := ∀ r, row z r ∈ circleArc (a r) (b r)
  have hok : MeasurableSet {z | ok z} := by
    have he : {z | ok z} = ((fun z => circleMatrix A z + off) ⁻¹' box) := by
      ext z
      simp [ok,row,box,A,circleMatrix,Set.mem_pi]
    rw [he]
    exact ((circleMatrix_continuous A).add continuous_const).measurable hbox
  let ref := fun u : I → ℝ => (fun i => (u i : UnitAddCircle))
  let dis := fun u : I → ℝ => (fun i => (unitQuantile (Q i) (Nat.zero_lt_of_lt (hQ i)) (u i) : UnitAddCircle))
  let H := {u | ok (ref u)}
  let D := {u | ok (dis u)}
  let B := {u | ∃ r, ¬ (row (ref u) r ∈ circleArc (a r) (b r) ↔ row (dis u) r ∈ circleArc (a r) (b r))}
  have hd : U.real D = (Measure.pi (fun i => unitPhaseMeasure (Q i))).real {z | ok z} :=
    congrArg ENNReal.toReal ((unitQuantile_product_coupling Q hQ).2.1.measure_preimage hok.nullMeasurableSet)
  have hh : U.real H = volume.real {z | ok z} := by
    simpa only [volume_pi] using congrArg ENNReal.toReal
      ((unitQuantile_product_coupling Q hQ).1.measure_preimage hok.nullMeasurableSet)
  have hB : U.real B ≤ 4 * ∑ r, ∑ i, (d r i : ℝ) * unitPhaseError (Q i) := by
    have h := unitQuantile_rows_arc_disagreement_le Q hQ d off a b
    have h0 (r : R) : 0 ≤ 4 * ∑ i, (d r i : ℝ) * unitPhaseError (Q i) := by unfold unitPhaseError; positivity
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => h0 r), ← Finset.mul_sum] at h
    exact (ENNReal.toReal_le_toReal (measure_ne_top U B) ENNReal.ofReal_ne_top).mpr h |>.trans_eq
      (ENNReal.toReal_ofReal (by unfold unitPhaseError; positivity))
  have sub₁ : D ⊆ H ∪ B := by
    intro u hu
    by_cases hv : u ∈ H
    · exact Or.inl hv
    · obtain ⟨r,hr⟩ := not_forall.mp hv
      exact Or.inr ⟨r,fun he => hr (he.2 (hu r))⟩
  have sub₂ : H ⊆ D ∪ B := by
    intro u hu
    by_cases hv : u ∈ D
    · exact Or.inl hv
    · obtain ⟨r,hr⟩ := not_forall.mp hv
      exact Or.inr ⟨r,fun he => hr (he.1 (hu r))⟩
  have h₁ := (measureReal_mono (μ:=U) sub₁).trans (measureReal_union_le _ _)
  have h₂ := (measureReal_mono (μ:=U) sub₂).trans (measureReal_union_le _ _)
  change |(Measure.pi (fun i => unitPhaseMeasure (Q i))).real {z | ok z} - _| ≤ _
  rw [← hd,← hh,abs_le]
  exact ⟨by linarith,by linarith⟩

private def jointArcHit {I R : Type*} [Fintype I] [Fintype R] (d : R → I → ℕ)
    (off : R → UnitAddCircle) (a b : R → ℝ) (z : I → UnitAddCircle) : ℝ :=
  ∏ r, (circleArc (a r) (b r)).indicator (fun _ => (1:ℝ)) ((∑ i, d r i • z i) + off r)

private theorem jointArcHit_integral {I R : Type*} [Fintype I] [Fintype R] (d : R → I → ℕ)
    (off : R → UnitAddCircle) (a b : R → ℝ) (μ : Measure (I → UnitAddCircle)) :
    (∫ z, jointArcHit d off a b z ∂μ) = μ.real {z | ∀ r, (∑ i, d r i • z i) + off r ∈ circleArc (a r) (b r)} := by
  classical
  let E (r : R) := {z : I → UnitAddCircle | (∑ i, d r i • z i) + off r ∈ circleArc (a r) (b r)}
  have hmeas (r : R) : MeasurableSet (E r) :=
    ((continuous_finset_sum _ (fun i _ => (continuous_const_smul (d r i)).comp (continuous_apply i))).add
      continuous_const).measurable (measurableSet_circleArc _ _)
  have he : {z | ∀ r, (∑ i, d r i • z i) + off r ∈ circleArc (a r) (b r)} = ⋂ r, E r := by
    ext z; simp [E]
  rw [he,← integral_indicator_one (MeasurableSet.iInter hmeas)]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  unfold jointArcHit
  by_cases hx : ∀ r, z ∈ E r
  · rw [Set.indicator_of_mem (Set.mem_iInter.mpr hx)]
    exact prod_eq_one (fun r _ => Set.indicator_of_mem (s:=circleArc (a r) (b r)) (hx r) _)
  · obtain ⟨r,hr⟩ := not_forall.mp hx
    rw [Set.indicator_of_not_mem (fun hh => hr (Set.mem_iInter.mp hh r))]
    exact prod_eq_zero (mem_univ r) (Set.indicator_of_not_mem (s:=circleArc (a r) (b r)) hr _)

/-- Conditional arbitrary-rank transfer for the actual product indicators. -/
theorem count_row_product_replacement {I R : Type*} [Fintype I] [Fintype R]
    (Q : I → ℕ) (hQ : ∀ i, 1 < Q i) (d : R → I → ℕ) (off : R → UnitAddCircle) (a b : R → ℝ) :
    |(∫ z, ∏ r, (circleArc (a r) (b r)).indicator (fun _ => (1:ℝ)) ((∑ i, d r i • z i) + off r)
       ∂Measure.pi (fun i => unitPhaseMeasure (Q i))) -
      (∫ z : I → UnitAddCircle, ∏ r, (circleArc (a r) (b r)).indicator (fun _ => (1:ℝ))
        ((∑ i, d r i • z i) + off r))| ≤
      4 * ∑ r, ∑ i, (d r i : ℝ) * unitPhaseError (Q i) := by
  change |(∫ z, jointArcHit d off a b z ∂_) - ∫ z, jointArcHit d off a b z| ≤ _
  rw [jointArcHit_integral,jointArcHit_integral]
  exact count_joint_arc_unit_replacement Q hQ d off a b

def countEmbWord {k j m : ℕ} [NeZero k] (w : ValidColumnWords k j m) :
    Fin j ↪ NonzeroWord (Fin m) k :=
  ⟨validRow w, fun _ _ h => w.property.2 (congrArg Subtype.val h)⟩

def countWordEquiv (k j m : ℕ) [NeZero k] :
    ValidColumnWords k j m ≃ (Fin j ↪ NonzeroWord (Fin m) k) where
  toFun := countEmbWord
  invFun row := ⟨fun i r => (row r).val i, fun r => (row r).property,
    fun _ _ h => row.injective (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unselected CRT phases are kept exactly, not changed to Haar. -/
theorem count_tuple_haar_transfer {k j m : ℕ} [NeZero k] (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i l => (p i^e i).Coprime (p l^e l))
    (δ : ℝ) (w : ValidColumnWords k j m) (a b : Fin j → ℝ)
    (hQ : ∀ v : ↥(frequentDigitColumns w.val δ), 1 < fiberModulus
      (selectedWordGroup w.val (frequentDigitColumns w.val δ)) (fun i => p i^e i) v) :
    |crtTupleHit k (fun i => p i^e i) (validRow w) (fun r => circleArc (a r) (b r)) -
      countHaarHit p e δ w.val (fun r => circleArc (a r) (b r))| ≤
      4 * ∑ r, ∑ v : ↥(frequentDigitColumns w.val δ), ((v.val r).val : ℝ) *
        unitPhaseError (fiberModulus (selectedWordGroup w.val (frequentDigitColumns w.val δ)) (fun i => p i^e i) v) := by
  classical
  let S := frequentDigitColumns w.val δ
  let g := selectedWordGroup w.val S
  let q (i : Fin m) := p i ^ e i
  let Q (v : ↥S) := fiberModulus g q v
  let d (r : Fin j) (v : ↥S) := (v.val r).val
  let off (u : ∀ i : outside w.val δ, ↥(unitResidues (q i.val))) (r : Fin j) :=
    ∑ i : outside w.val δ, (w.val i.val r).val • originalUnitPhase (fun t : outside w.val δ => q t.val) u i
  let μ := Measure.pi (fun i : outside w.val δ => uniformUnitMeasure (q i.val))
  let ν := Measure.pi (fun v => unitPhaseMeasure (Q v))
  letI (i : outside w.val δ) : IsProbabilityMeasure (uniformUnitMeasure (q i.val)) :=
    unit_probability _ (pow_pos (hp _).pos _)
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  letI (v : ↥S) : IsFiniteMeasure (unitPhaseMeasure (Q v)) :=
    unitPhaseMeasure_isFinite _ (Nat.zero_lt_of_lt (hQ v))
  letI : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (Measure.pi _))
  have he := crtTupleHit_eq_grouped k q (fun i => pow_pos (hp i).pos _) hpair (validRow w)
    (fun r => circleArc (a r) (b r)) (fun r => measurableSet_circleArc _ _) g d
    (fun r v i => congrArg (fun t : DigitColumn k j => (t r).val) (selectedWordGroup_digit w.val S v i))
  let f (z : (∀ i : outside w.val δ, ↥(unitResidues (q i.val))) × (↥S → UnitAddCircle)) :=
    jointArcHit d (off z.1) a b z.2
  have hmeas : Measurable f := by
    apply Finset.measurable_prod
    intro r _
    apply (measurable_const.indicator (measurableSet_circleArc _ _)).comp
    apply Measurable.add _ ((measurable_of_countable (fun u => off u r)).comp measurable_fst)
    exact (continuous_finset_sum _ fun v _ => (continuous_const_smul (d r v)).comp (continuous_apply v)).measurable.comp measurable_snd
  have hi : Integrable f (μ.prod ν) :=
    (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z => by
      change |∏ r, _| ≤ 1
      rw [abs_prod]
      apply prod_le_one (fun _ _ => abs_nonneg _)
      intro r _
      change |(circleArc (a r) (b r)).indicator (fun _ => (1:ℝ)) _| ≤ 1
      simp only [Set.indicator_apply]
      split <;> norm_num)
  have hoff (r : Fin j) (u : ∀ i : outside w.val δ, ↥(unitResidues (q i.val))) :
      signedPhase (fun i : outside w.val δ => q i.val) (outsideDigit w.val δ r) u = off u r := by
    unfold signedPhase off
    apply sum_congr rfl
    intro i _
    unfold outsideDigit originalUnitPhase
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
    push_cast
    rw [mul_div_assoc]
  have hH : countHaarHit p e δ w.val (fun r => circleArc (a r) (b r)) =
      ∫ u, ∫ y, f (u,y) ∂volume ∂μ := by
    apply integral_congr_ae
    apply ae_of_all
    intro u
    apply integral_congr_ae
    apply ae_of_all
    intro y
    apply prod_congr rfl
    intro r _
    rw [hoff]
    simp only [circleMatrix,frequentDigitMatrix,AddMonoidHom.coe_mk,ZeroHom.coe_mk,natCast_zsmul]
    rfl
  rw [he,hH]
  change |(∫ z, f z ∂μ.prod ν) - (∫ u, ∫ y, f (u,y) ∂volume ∂μ)| ≤ _
  rw [integral_prod f hi,← integral_sub Integrable.of_finite Integrable.of_finite]
  have hb (u) : ‖(∫ y, f (u,y) ∂ν) - (∫ y, f (u,y))‖ ≤
      4 * ∑ r, ∑ v, (d r v : ℝ) * unitPhaseError (Q v) :=
    count_row_product_replacement Q hQ d (off u) a b
  simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ hb)

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.count_row_product_replacement

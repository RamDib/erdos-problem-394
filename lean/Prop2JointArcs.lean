import Prop2LocalConfigurations

/-! Joint interval probabilities of arbitrary arity. Conditional on outside
phases, a full-rank frequent matrix has exactly product Haar interval masses
up to the explicit quantile replacement error. -/
open Finset Filter Topology MeasureTheory Set
open scoped ENNReal
namespace Erdos394.CRTFourthMoment
noncomputable section

theorem measurableSet_circleArc (a b : ℝ) : MeasurableSet (circleArc a b) := by
  by_cases h : a < b
  · have he : Set.Ioc a b = Set.Ioo a b ∪ {b} := by
      ext y
      simp only [Set.mem_Ioc,Set.mem_union,Set.mem_Ioo,Set.mem_singleton_iff]
      constructor
      · rintro ⟨hy,hy'⟩
        exact hy'.lt_or_eq.elim (fun hh => Or.inl ⟨hy,hh⟩) Or.inr
      · rintro (⟨hy,hy'⟩|rfl)
        · exact ⟨hy,hy'.le⟩
        · exact ⟨h,le_rfl⟩
    rw [circleArc,he,Set.image_union,Set.image_singleton]
    exact ((QuotientAddGroup.isOpenMap_coe (N:=AddSubgroup.zmultiples (1:ℝ)) _ isOpen_Ioo).measurableSet).union (measurableSet_singleton _)
  · simp [circleArc,Set.Ioc_eq_empty h]

theorem circleArc_mass {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (volume (circleArc a b)) = ENNReal.ofReal (b-a) := by
  let π : ℝ → UnitAddCircle := (↑)
  have hinj : Set.InjOn π (Set.Ioc 0 1) := by
    intro x hx y hy he
    let x' : Set.Ioc (0:ℝ) (0+1) := ⟨x,by simpa using hx⟩
    let y' : Set.Ioc (0:ℝ) (0+1) := ⟨y,by simpa using hy⟩
    have hxy : x' = y' := (AddCircle.equivIoc (1:ℝ) 0).symm.injective he
    exact congrArg Subtype.val hxy
  have he : π ⁻¹' circleArc a b ∩ Set.Ioc 0 1 = Set.Ioc a b := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,hyx⟩,hx⟩
      exact hinj ⟨ha.trans_lt hy.1,hy.2.trans hb⟩ hx hyx ▸ hy
    · intro hx
      exact ⟨⟨x,hx,rfl⟩,ha.trans_lt hx.1,hx.2.trans hb⟩
  rw [← quantile_to_circle_preserves.measure_preimage (measurableSet_circleArc a b).nullMeasurableSet,
    uniformQuantileMeasure,Measure.restrict_apply (AddCircle.measurable_mk' (measurableSet_circleArc a b))]
  change volume (π ⁻¹' circleArc a b ∩ Set.Ioc 0 1) = _
  rw [he,Real.volume_Ioc]

/-- A direct probability statement for any number of possibly different
intervals, using the *actual* independent discrete units modulo Q on the left.
There is no fourth-order restriction. -/
theorem full_rank_joint_arcs {I R : Type*} [Fintype I] [Fintype R]
    (Q : I → ℕ) (hQ : ∀ i, 1 < Q i) (d : R → I → ℕ)
    (hr : Function.Surjective (fun (x : I → ℝ) r => ∑ i, (d r i : ℝ)*x i))
    (off : R → UnitAddCircle) (a b : R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (hab : ∀ r, a r ≤ b r) (hb : ∀ r, b r ≤ 1) :
    |(Measure.pi (fun i => unitPhaseMeasure (Q i))).real {z | ∀ r,
       (∑ i, d r i • z i) + off r ∈ circleArc (a r) (b r)} - ∏ r, (b r-a r)|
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
  have hh : U.real H = ∏ r, (b r-a r) := by
    have hpres := unitQuantile_matrix_haar_preserves Q hQ A (by simpa [A] using hr) off
    have he : H = (fun u => circleMatrix A (ref u) + off) ⁻¹' box := by
      ext u
      simp [H,ok,row,box,A,circleMatrix,Set.mem_pi,ref]
    rw [he,measureReal_def,hpres.measure_preimage hbox.nullMeasurableSet,Measure.pi_pi]
    simp only [circleArc_mass (ha _) (hb _),ENNReal.toReal_prod,ENNReal.toReal_ofReal (sub_nonneg.mpr (hab _))]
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

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.full_rank_joint_arcs

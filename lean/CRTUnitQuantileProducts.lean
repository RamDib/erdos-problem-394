import CRTUnitQuantile
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Products of CRT unit couplings and circular interval tests

This module transports the original unit-tuple law through CRT, takes products
of the one-dimensional Haar coupling, and bounds row and interval-test errors.
-/

open Finset MeasureTheory
open scoped BigOperators Nat ENNReal

namespace Erdos394.CRTFourthMoment

/-- For a nontrivial modulus the positive representatives are the original CRT units. -/
theorem positiveUnitsUpTo_self_eq_unitResidues (Q : ℕ) (hQ : 1 < Q) :
    positiveUnitsUpTo Q Q = unitResidues Q := by
  ext a
  simp only [positiveUnitsUpTo, unitResidues, mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨_, ha⟩, hc⟩
    have hne : a ≠ Q := by
      rintro rfl
      simp [Nat.coprime_self, ne_of_gt hQ] at hc
    exact ⟨lt_of_le_of_ne ha hne, hc⟩
  · rintro ⟨ha, hc⟩
    have hpos : 1 ≤ a := by
      by_contra! hn
      have haz : a = 0 := Nat.lt_one_iff.mp hn
      rw [haz, Nat.coprime_zero_right] at hc
      omega
    exact ⟨⟨hpos, ha.le⟩, hc⟩

private theorem ordered_prime_values_ge_index (n : ℕ) (p : Fin n → ℕ)
    (hp : StrictMono p) (hprime : ∀ i, (p i).Prime) (i : Fin n) :
    (i : ℕ) + 2 ≤ p i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact (hprime _).two_le
    | succ i ih =>
      have hi := hp (Fin.castSucc_lt_succ i)
      change (i : ℕ) + 2 ≤ p i.castSucc at ih
      change (i : ℕ) + 1 + 2 ≤ p i.succ
      omega

theorem factorial_primeFactors_card_le_totient (Q : ℕ) (hQ : 0 < Q) :
    Q.primeFactors.card ! ≤ Q.totient := by
  let S := Q.primeFactors
  let e : Fin S.card ≃o ↥S := S.orderIsoOfFin rfl
  have hprime (i : Fin S.card) : ((e i : ℕ)).Prime :=
    (Nat.mem_primeFactors.mp (e i).property).1
  have hbound := ordered_prime_values_ge_index S.card (fun i => (e i : ℕ))
    (fun _ _ hij => e.strictMono hij) hprime
  have hcompare (i : Fin S.card) : (i : ℕ) + 1 ≤ (e i : ℕ) - 1 := by
    have hb : (i : ℕ) + 2 ≤ (e i : ℕ) := hbound i
    omega
  have hprod : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hquot : 0 < Q / ∏ p ∈ S, p :=
    Nat.div_pos (Nat.le_of_dvd hQ (Nat.prod_primeFactors_dvd Q)) hprod
  calc
    Q.primeFactors.card ! = ∏ i : Fin S.card, ((i : ℕ) + 1) := by
      rw [Fin.prod_univ_eq_prod_range (fun i => i + 1), prod_range_add_one_eq_factorial]
    _ ≤ ∏ i : Fin S.card, ((e i : ℕ) - 1) :=
      Finset.prod_le_prod' fun i _ => hcompare i
    _ = ∏ p ∈ S, (p - 1) :=
      (Fintype.prod_equiv e.toEquiv _ (fun p => (p : ℕ) - 1) fun _ => rfl).trans
        (Finset.prod_coe_sort S (fun p : ℕ => p - 1))
    _ ≤ Q.totient := by
      rw [Nat.totient_eq_div_primeFactors_mul]
      exact Nat.le_mul_of_pos_left _ hquot

noncomputable def unitPhaseError (Q : ℕ) : ℝ :=
  ((2 : ℝ) ^ Q.primeFactors.card + 1) / Q.totient

theorem unitPhaseError_le_factorial (Q : ℕ) (hQ : 0 < Q) :
    unitPhaseError Q ≤ ((2 : ℝ) ^ Q.primeFactors.card + 1) / (Q.primeFactors.card ! : ℝ) :=
  div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast factorial_primeFactors_card_le_totient Q hQ)

instance uniformQuantileMeasure_isFinite : IsFiniteMeasure uniformQuantileMeasure where
  measure_univ_lt_top := by
    rw [uniformQuantileMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top

theorem unitPhaseMeasure_isFinite (Q : ℕ) (hQ : 0 < Q) :
    IsFiniteMeasure (unitPhaseMeasure Q) := by
  rw [← (unitQuantile_circle_preserves Q hQ).map_eq]
  exact Measure.isFiniteMeasure_map _ _

/-- Products retain both laws and the coordinatewise error under the common source. -/
theorem unitQuantile_product_coupling {ι : Type*} [Fintype ι] (Q : ι → ℕ)
    (hQ : ∀ i, 1 < Q i) :
    let source := Measure.pi (fun _ : ι => uniformQuantileMeasure)
    let continuous (u : ι → ℝ) (i : ι) := (u i : UnitAddCircle)
    let discrete (u : ι → ℝ) (i : ι) :=
      (unitQuantile (Q i) (by have := hQ i; omega) (u i) : UnitAddCircle)
    MeasurePreserving continuous source (Measure.pi (fun _ => (volume : Measure UnitAddCircle))) ∧
      MeasurePreserving discrete source (Measure.pi (fun i => unitPhaseMeasure (Q i))) ∧
      ∀ᵐ u ∂source, ∀ i, dist (discrete u i) (continuous u i) ≤ unitPhaseError (Q i) := by
  haveI : ∀ i, IsFiniteMeasure (unitPhaseMeasure (Q i)) :=
    fun i => unitPhaseMeasure_isFinite (Q i) (by have := hQ i; omega)
  refine ⟨measurePreserving_pi _ _ (fun _ => quantile_to_circle_preserves),
    measurePreserving_pi _ _ (fun i => (unitQuantile_haar_coupling (Q i) (hQ i)).2.1), ?_⟩
  exact Filter.eventually_all.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => uniformQuantileMeasure) (i := i)).eventually
    (unitQuantile_haar_coupling (Q i) (hQ i)).2.2

/-- A row with natural digit weights accumulates at most the weighted errors. -/
theorem circle_row_dist_le {ι : Type*} [Fintype ι] (digit : ι → ℕ)
    (a b : ι → UnitAddCircle) (offset : UnitAddCircle) :
    dist ((∑ i, digit i • a i) + offset) ((∑ i, digit i • b i) + offset) ≤
      ∑ i, (digit i : ℝ) * dist (a i) (b i) := by
  rw [dist_add_right, dist_eq_norm, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← nsmul_sub, dist_eq_norm]
  exact norm_nsmul_le

theorem unitQuantile_row_dist_le {ι : Type*} [Fintype ι] (Q : ι → ℕ)
    (hQ : ∀ i, 1 < Q i) (digit : ι → ℕ) (offset : UnitAddCircle) :
    ∀ᵐ u ∂Measure.pi (fun _ : ι => uniformQuantileMeasure),
      dist ((∑ i, digit i • (unitQuantile (Q i) (by have := hQ i; omega) (u i) :
        UnitAddCircle)) + offset) ((∑ i, digit i • (u i : UnitAddCircle)) + offset) ≤
      ∑ i, (digit i : ℝ) * unitPhaseError (Q i) := by
  filter_upwards [(unitQuantile_product_coupling Q hQ).2.2] with u hu
  refine (circle_row_dist_le digit _ _ offset).trans (Finset.sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (hu i) (Nat.cast_nonneg _)

/-- The Haar mass of the radius-ε neighborhoods of two endpoints. -/
theorem haar_two_endpoint_bound (a b : UnitAddCircle) {ε : ℝ} (hε : 0 ≤ ε) :
    volume (Metric.closedBall a ε ∪ Metric.closedBall b ε) ≤ ENNReal.ofReal (4 * ε) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine (measure_union_le _ _).trans ?_
  rw [AddCircle.volume_closedBall, AddCircle.volume_closedBall]
  calc
    _ ≤ ENNReal.ofReal (2 * ε) + ENNReal.ofReal (2 * ε) :=
      add_le_add (ENNReal.ofReal_le_ofReal (min_le_right _ _))
        (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    _ = ENNReal.ofReal (4 * ε) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

section GroupedPhases

/-- Uniform counting measure on the finite type of unit representatives. -/
noncomputable def uniformUnitMeasure (Q : ℕ) : Measure ↥(unitResidues Q) :=
  ENNReal.ofReal (1 / (Q.totient : ℝ)) • Measure.count

private theorem measurePreserving_smul_count_equiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [Countable α] [Countable β]
    (e : α ≃ β) (c : ℝ≥0∞) :
    MeasurePreserving e (c • Measure.count) (c • Measure.count) := by
  have hm : Measurable e := measurable_of_countable e
  refine ⟨hm, Measure.ext_of_singleton fun b => ?_⟩
  have hb : e ⁻¹' ({b} : Set β) = {e.symm b} := by
    ext a
    simp [Equiv.eq_symm_apply]
  rw [Measure.map_apply hm (measurableSet_singleton b), hb]
  simp [Measure.smul_apply, Measure.count_singleton]

/-- The discrete marginal is the circle image of the original CRT unit space. -/
theorem unitPhaseMeasure_eq_map_uniformUnitMeasure (Q : ℕ) :
    unitPhaseMeasure Q =
      (uniformUnitMeasure Q).map (fun a : ↥(unitResidues Q) => ((((a : ℕ) : ℝ) / (Q : ℝ) : ℝ) : UnitAddCircle)) := by
  let e := ((unitResidues Q).orderIsoOfFin (k := Q.totient) rfl).toEquiv
  let f : ↥(unitResidues Q) → UnitAddCircle := fun a => ((((a : ℕ) : ℝ) / (Q : ℝ) : ℝ) : UnitAddCircle)
  have he := measurePreserving_smul_count_equiv e (ENNReal.ofReal (1 / (Q.totient : ℝ)))
  have hf : Measurable f := measurable_of_countable _
  change (ENNReal.ofReal (1 / (Q.totient : ℝ)) • Measure.count).map (f ∘ e) =
    (uniformUnitMeasure Q).map f
  rw [← Measure.map_map hf he.measurable, he.map_eq]
  rfl

theorem uniformUnitMeasure_isFinite (Q : ℕ) : IsFiniteMeasure (uniformUnitMeasure Q) := by
  constructor
  rw [uniformUnitMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Measure.count _)

/-- CRT transports the product of uniform unit measures to uniform units modulo the product. -/
theorem groupedUnitsEquiv_preserving {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    (hpos : ∀ i, 0 < q i) (hq : Pairwise (fun i j => (q i).Coprime (q j))) :
    MeasurePreserving (groupedUnitsEquiv q hpos hq)
      (Measure.pi (fun i => uniformUnitMeasure (q i))) (uniformUnitMeasure (∏ i, q i)) := by
  let e := groupedUnitsEquiv q hpos hq
  let c := ENNReal.ofReal (1 / ((∏ i, q i : ℕ).totient : ℝ))
  have he := measurePreserving_smul_count_equiv e c
  haveI : ∀ i, IsFiniteMeasure (uniformUnitMeasure (q i)) :=
    fun i => uniformUnitMeasure_isFinite (q i)
  have hprod : Measure.pi (fun i => uniformUnitMeasure (q i)) = c • Measure.count := by
    apply Measure.ext_of_singleton
    intro x
    have hx : ({x} : Set (∀ i, ↥(unitResidues (q i)))) =
        Set.univ.pi (fun i => {x i}) := by
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h i => congrFun h i, funext⟩
    rw [hx, Measure.pi_pi, ← hx]
    simp only [uniformUnitMeasure, Measure.smul_apply, Measure.count_singleton, smul_eq_mul,
      mul_one, c]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
    congr 1
    have htot : (∏ i, q i : ℕ).totient = ∏ i, (q i).totient := by
      simpa only [Fintype.card_pi, Fintype.card_coe, unitResidues,
        Nat.totient_eq_card_coprime] using (Fintype.card_congr e).symm
    rw [htot, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    simp only [one_div]
  rw [hprod]
  exact he

/-- The sum of the original independent CRT fractions has the discrete
marginal consumed by the Haar coupling. -/
theorem groupedFractionSum_preserving {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    (hpos : ∀ i, 0 < q i) (hq : Pairwise (fun i j => (q i).Coprime (q j))) :
    MeasurePreserving (fun u : ∀ i, ↥(unitResidues (q i)) =>
      (((∑ i, ((u i : ℕ) : ℝ) / q i) : ℝ) : UnitAddCircle))
      (Measure.pi (fun i => uniformUnitMeasure (q i))) (unitPhaseMeasure (∏ i, q i)) := by
  let Q := ∏ i, q i
  let f : ↥(unitResidues Q) → UnitAddCircle := fun a => ((((a : ℕ) : ℝ) / (Q : ℝ) : ℝ) : UnitAddCircle)
  have hf : MeasurePreserving f (uniformUnitMeasure Q) (unitPhaseMeasure Q) :=
    ⟨measurable_of_countable _, (unitPhaseMeasure_eq_map_uniformUnitMeasure Q).symm⟩
  have h := hf.comp (groupedUnitsEquiv_preserving q hpos hq)
  convert h using 1
  funext u
  rw [sum_fractions_eq_grouped_add_quotient q hpos, AddCircle.coe_add]
  have hz : ((((numeratorSum q u / Q : ℕ) : ℝ)) : UnitAddCircle) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).2
    exact ⟨Int.ofNat (Nat.div (numeratorSum q u) Q), by simp [zsmul_eq_mul]; rfl⟩
  change (_ : UnitAddCircle) + (((numeratorSum q u / Q : ℕ) : ℝ) : UnitAddCircle) = _
  rw [hz, add_zero]
  rfl

end GroupedPhases


section ArcTests

/-- The image of a real half-open interval in the circle. -/
def circleArc (a b : ℝ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Set.Ioc a b

private theorem unitCircle_close_lift {x ε : ℝ} {y : UnitAddCircle}
    (h : dist y (x : UnitAddCircle) ≤ ε) :
    ∃ z : ℝ, (z : UnitAddCircle) = y ∧ |z - x| ≤ ε := by
  obtain ⟨y⟩ := y
  change y ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall (x : UnitAddCircle) ε at h
  rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion] at h
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
  refine ⟨y - (n : ℝ), ?_, ?_⟩
  · rw [AddCircle.coe_sub (1 : ℝ)]
    have hz : ((n : ℝ) : UnitAddCircle) = 0 := by
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp [zsmul_eq_mul]⟩
    rw [hz, sub_zero]
    rfl
  · change dist y (x + n • (1 : ℝ)) ≤ ε at hn
    rw [Real.dist_eq, zsmul_eq_mul, mul_one] at hn
    rw [show y - (n : ℝ) - x = y - (x + n) by ring]
    exact hn

/-- If the two circle phases disagree about an interval test, the reference
phase is within the error radius of one of the two endpoints. -/
theorem circleArc_disagreement_near_endpoint {a b ε : ℝ} {reference other : UnitAddCircle}
    (hd : dist other reference ≤ ε)
    (h : ¬ (reference ∈ circleArc a b ↔ other ∈ circleArc a b)) :
    reference ∈ Metric.closedBall (a : UnitAddCircle) ε ∪ Metric.closedBall (b : UnitAddCircle) ε := by
  have near {x z : ℝ} (hz : |x - z| ≤ ε) :
      (x : UnitAddCircle) ∈ Metric.closedBall (z : UnitAddCircle) ε := by
    change dist (x : UnitAddCircle) (z : UnitAddCircle) ≤ ε
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    exact (QuotientAddGroup.norm_mk_le_norm (m := x - z)).trans
      (by simpa only [Real.norm_eq_abs] using hz)
  by_cases hr : reference ∈ circleArc a b
  · have ho : other ∉ circleArc a b := fun ho => h ⟨fun _ => ho, fun _ => hr⟩
    obtain ⟨x, hx, rfl⟩ := hr
    obtain ⟨y, hy, hyx⟩ := unitCircle_close_lift hd
    have hyout : y ∉ Set.Ioc a b := fun hm => ho ⟨y, hm, hy⟩
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hyout
    have hx' := Set.mem_Ioc.mp hx
    rcases hyout with hya | hyb
    · exact Or.inl (near (abs_le.mpr ⟨by linarith [(abs_le.mp hyx).1], by
        linarith [(abs_le.mp hyx).1]⟩))
    · exact Or.inr (near (abs_le.mpr ⟨by linarith [(abs_le.mp hyx).2], by
        linarith [(abs_le.mp hyx).2]⟩))
  · have ho : other ∈ circleArc a b := by
      by_contra hn
      exact h ⟨fun hm => (hr hm).elim, fun hm => (hn hm).elim⟩
    obtain ⟨y, hy, rfl⟩ := ho
    rw [dist_comm] at hd
    obtain ⟨x, hx, hxy⟩ := unitCircle_close_lift hd
    have hxout : x ∉ Set.Ioc a b := fun hm => hr ⟨x, hm, hx⟩
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hxout
    have hy' := Set.mem_Ioc.mp hy
    rw [← hx]
    rcases hxout with hxa | hxb
    · exact Or.inl (near (abs_le.mpr ⟨by linarith [(abs_le.mp hxy).1], by
        linarith [(abs_le.mp hxy).1]⟩))
    · exact Or.inr (near (abs_le.mpr ⟨by linarith [(abs_le.mp hxy).2], by
        linarith [(abs_le.mp hxy).2]⟩))

/-- A Haar reference with an almost-sure error bound changes a given arc
test on a set of mass at most four times the error. -/
theorem circleArc_disagreement_measure_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {reference other : α → UnitAddCircle} {a b ε : ℝ}
    (hε : 0 ≤ ε) (hhaar : MeasurePreserving reference μ volume)
    (hd : ∀ᵐ u ∂μ, dist (other u) (reference u) ≤ ε) :
    μ {u | ¬ (reference u ∈ circleArc a b ↔ other u ∈ circleArc a b)} ≤ ENNReal.ofReal (4 * ε) := by
  let ends := Metric.closedBall (a : UnitAddCircle) ε ∪ Metric.closedBall (b : UnitAddCircle) ε
  have hends : MeasurableSet ends := Metric.isClosed_closedBall.measurableSet.union
    Metric.isClosed_closedBall.measurableSet
  calc
    _ ≤ μ (reference ⁻¹' ends) := by
      apply measure_mono_ae
      filter_upwards [hd] with u hu ht
      exact circleArc_disagreement_near_endpoint hu ht
    _ = volume ends := hhaar.measure_preimage hends.nullMeasurableSet
    _ ≤ _ := haar_two_endpoint_bound _ _ hε

/-- Simultaneous tests lose at most the sum of their individual bounds.
Rows that agree almost surely may be left out of the tests in this bound. -/
theorem circleArc_disagreement_family_measure_le {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] {μ : Measure α} (reference other : ι → α → UnitAddCircle)
    (a b ε : ι → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (hhaar : ∀ i, MeasurePreserving (reference i) μ volume)
    (hd : ∀ i, ∀ᵐ u ∂μ, dist (other i u) (reference i u) ≤ ε i) :
    μ {u | ∃ i, ¬ (reference i u ∈ circleArc (a i) (b i) ↔
      other i u ∈ circleArc (a i) (b i))} ≤ ∑ i, ENNReal.ofReal (4 * ε i) := by
  classical
  rw [Set.setOf_exists]
  exact (measure_iUnion_le _).trans <| by
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun i _ =>
      circleArc_disagreement_measure_le (hε i) (hhaar i) (hd i)

/-- Check the interface between the scalar coupling and the arc-test estimate. -/
example (a b : ℝ) :
    uniformQuantileMeasure {u |
      ¬ ((u : UnitAddCircle) ∈ circleArc a b ↔
        (unitQuantile 12 (by decide) u : UnitAddCircle) ∈ circleArc a b)} ≤
      ENNReal.ofReal (4 * unitPhaseError 12) := by
  apply circleArc_disagreement_measure_le (by unfold unitPhaseError; positivity)
    quantile_to_circle_preserves
  exact (unitQuantile_haar_coupling 12 (by decide)).2.2

end ArcTests

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.factorial_primeFactors_card_le_totient
#print axioms Erdos394.CRTFourthMoment.unitQuantile_product_coupling
#print axioms Erdos394.CRTFourthMoment.unitQuantile_row_dist_le
#print axioms Erdos394.CRTFourthMoment.groupedFractionSum_preserving
#print axioms Erdos394.CRTFourthMoment.circleArc_disagreement_family_measure_le

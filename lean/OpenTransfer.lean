import GroupedDistinct
import Mathlib.MeasureTheory.Integral.Prod

open Finset MeasureTheory Filter
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment

def openInterval (h : ℝ) : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h

/-- The closed right endpoint cannot invalidate the coupling for a genuinely
open interval: in the exceptional case the reference is itself within ε
of that endpoint. This includes atoms of the discrete marginal. -/
theorem open_disagreement_near_endpoint {x y : UnitAddCircle} {h ε : ℝ}
    (hd : dist y x ≤ ε) (hdiff : ¬ (x ∈ openInterval h ↔ y ∈ openInterval h)) :
    x ∈ Metric.closedBall (0 : UnitAddCircle) ε ∪ Metric.closedBall (h : UnitAddCircle) ε := by
  have he {z : UnitAddCircle} (hz : z ≠ (h : UnitAddCircle)) :
      z ∈ circleArc 0 h ↔ z ∈ openInterval h := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v,⟨hv.1, lt_of_le_of_ne hv.2 (fun e => hz (congrArg _ e))⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v,⟨hv.1,hv.2.le⟩,rfl⟩
  by_cases hx : x = (h : UnitAddCircle)
  · exact Or.inr (by rw [hx]; exact Metric.mem_closedBall_self (dist_nonneg.trans hd))
  by_cases hy : y = (h : UnitAddCircle)
  · exact Or.inr (by simpa only [hy,dist_comm] using hd)
  simpa only [AddCircle.coe_zero] using circleArc_disagreement_near_endpoint (a := 0) (b := h) hd
    (fun e => hdiff ((he hx).symm.trans (e.trans (he hy))))

private theorem abs_integral_diff_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ 2 * μ.real {x | f x ≠ g x} := by
  classical
  let E := {x | f x ≠ g x}
  have hE : MeasurableSet E := (measurableSet_eq_fun hf hg).compl
  have hi : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hf1)
  have hj : Integrable g μ := (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ hg1)
  rw [← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((integrable_const (2 : ℝ)).indicator hE) ?_).trans_eq ?_)
  · apply ae_of_all
    intro x
    by_cases he : x ∈ E
    · rw [Set.indicator_of_mem he]
      exact (abs_sub _ _).trans (by linarith [hf1 x,hg1 x])
    · rw [Set.indicator_of_not_mem he]
      have heq : f x = g x := not_not.mp he
      change |f x - g x| ≤ 0
      simp [heq]
  · rw [integral_indicator_const _ hE, smul_eq_mul,mul_comm]

noncomputable def openRowProduct {J : Type*} [Fintype J] (d : Fin 4 → J → ℕ)
    (off : Fin 4 → UnitAddCircle) (h : ℝ) (y : J → UnitAddCircle) : ℝ :=
  ∏ a, ((openInterval h).indicator (fun _ => (1 : ℝ)) ((∑ j, d a j • y j) + off a) - h)

private theorem rowProduct_measurable {J : Type*} [Fintype J] (d : Fin 4 → J → ℕ)
    (off : Fin 4 → UnitAddCircle) (h : ℝ) : Measurable (openRowProduct d off h) := by
  apply Finset.measurable_prod
  intro k _
  apply Measurable.sub _ measurable_const
  exact (measurable_const.indicator (measurableSet_projected_Ioo h)).comp
    (((continuous_finset_sum _ fun j _ => (continuous_const_smul (d k j)).comp
      (continuous_apply j)).add continuous_const).measurable)

private theorem rowProduct_bounded {J : Type*} [Fintype J] (d : Fin 4 → J → ℕ)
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

/-- Actual grouped discrete and continuous laws differ by at most eight times
the per-occurrence, per-group digit-weighted discrepancies on the open arc. -/
theorem open_row_product_replacement {J : Type*} [Fintype J] (Q : J → ℕ) (hQ : ∀ j, 1 < Q j)
    (d : Fin 4 → J → ℕ) (off : Fin 4 → UnitAddCircle) {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) :
    |(∫ y, openRowProduct d off h y ∂Measure.pi (fun j => unitPhaseMeasure (Q j))) -
      ∫ y, openRowProduct d off h y| ≤ 8 * ∑ a, ∑ j, (d a j : ℝ) * unitPhaseError (Q j) := by
  classical
  let μ := Measure.pi (fun _ : J => uniformQuantileMeasure)
  let H (u : J → ℝ) (j : J) := (u j : UnitAddCircle)
  let V (u : J → ℝ) (j : J) := (unitQuantile (Q j) (by have := hQ j; omega) (u j) : UnitAddCircle)
  let z (y : J → UnitAddCircle) (a : Fin 4) := (∑ j, d a j • y j) + off a
  let ε (a : Fin 4) := ∑ j, (d a j : ℝ) * unitPhaseError (Q j)
  have he0 (a) : 0 ≤ ε a := sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (by unfold unitPhaseError; positivity)
  let B (a : Fin 4) := {u | ¬ (z (H u) a ∈ openInterval h ↔ z (V u) a ∈ openInterval h)}
  obtain ⟨hH,hV,_⟩ := unitQuantile_product_coupling Q hQ
  have hb (a) : μ (B a) ≤ ENNReal.ofReal (4*ε a) := by
    by_cases hn : ∃ j, d a j ≠ 0
    · let P := Metric.closedBall (0 : UnitAddCircle) (ε a) ∪ Metric.closedBall (h : UnitAddCircle) (ε a)
      have hpres := (circleRow_preserves_haar (d a) hn (off a)).comp hH
      apply (show μ (B a) ≤ μ ((fun u => z (H u) a) ⁻¹' P) from ?_).trans
        ((hpres.measure_preimage (s := P)
          (Metric.isClosed_closedBall.measurableSet.union Metric.isClosed_closedBall.measurableSet).nullMeasurableSet).le.trans
          (haar_two_endpoint_bound _ _ (he0 a)))
      apply measure_mono_ae
      filter_upwards [unitQuantile_row_dist_le Q hQ (d a) (off a)] with u hu ht
      exact open_disagreement_near_endpoint hu ht
    · have hz : ∀ j, d a j = 0 := by simpa using hn
      have hem : B a = ∅ := by ext u; simp [B,z,hz]
      rw [hem,measure_empty]
      exact zero_le _
  let f := openRowProduct d off h
  have hfm := rowProduct_measurable d off h
  have hmass : μ {u | f (V u) ≠ f (H u)} ≤ ENNReal.ofReal (4 * ∑ a, ε a) := by
    calc
      _ ≤ μ (⋃ a, B a) := by
        apply measure_mono
        intro u hu
        by_contra hbad
        apply hu
        apply prod_congr rfl
        intro a _
        have he : z (H u) a ∈ openInterval h ↔ z (V u) a ∈ openInterval h :=
          not_not.mp (show u ∉ B a from fun hb' => hbad (Set.mem_iUnion.mpr ⟨a,hb'⟩))
        change (openInterval h).indicator (fun _ => (1 : ℝ)) (z (V u) a) - h = (openInterval h).indicator (fun _ => (1 : ℝ)) (z (H u) a) - h
        by_cases hz : z (H u) a ∈ openInterval h
        · rw [Set.indicator_of_mem (he.mp hz),Set.indicator_of_mem hz]
        · rw [Set.indicator_of_not_mem (he.not.mp hz),Set.indicator_of_not_mem hz]
      _ ≤ _ := (measure_iUnion_le _).trans (by
        rw [tsum_fintype,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (by norm_num) (he0 a))]
        exact sum_le_sum fun a _ => hb a)
  letI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (Measure.pi (fun _ : J => uniformQuantileMeasure)))
  have hf (u : J → UnitAddCircle) : |f u| ≤ 1 := rowProduct_bounded d off hh h1 u
  have hcmp := abs_integral_diff_le μ (f ∘ V) (f ∘ H) (hfm.comp hV.measurable) (hfm.comp hH.measurable)
    (fun u => hf _) (fun u => hf _)
  have ht : μ.real {u | f (V u) ≠ f (H u)} ≤ 4 * ∑ a, ε a := by
    rw [measureReal_def,← ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sum_nonneg fun a _ => he0 a))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  change |(∫ y, f y ∂_) - ∫ y, f y| ≤ _
  rw [MeasureTheory.volume_pi,← hV.map_eq,← hH.map_eq,integral_map hV.measurable.aemeasurable hfm.aestronglyMeasurable,
    integral_map hH.measurable.aemeasurable hfm.aestronglyMeasurable]
  exact hcmp.trans ((mul_le_mul_of_nonneg_left ht (by norm_num)).trans_eq (by dsimp [ε]; ring))


private theorem normalized_outside_unit (q : ℕ) (hq : 0 < q) : IsProbabilityMeasure (uniformUnitMeasure q) := by
  constructor
  rw [uniformUnitMeasure,Measure.smul_apply,smul_eq_mul,Measure.count_apply_finite _ (Set.toFinite _)]
  have he : (Set.toFinite (Set.univ : Set ↥(unitResidues q))).toFinset = univ := by ext; simp
  rw [he,card_univ,Fintype.card_coe]
  change ENNReal.ofReal (1 / (q.totient : ℝ)) * (q.totient : ℝ≥0∞) = 1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have hn : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  simp [hn]

/-- The outside term in the actual groupedRow definition. -/
noncomputable def groupOutside {k j m : ℕ} (w : Fin m → DigitColumn k j) (S : Finset (DigitColumn k j))
    (q : Fin m → ℕ) (σ : Fin 4 → Fin j)
    (u : ∀ i : groupFiber (selectedWordGroup w S) none, ↥(unitResidues (q i.val))) (a : Fin 4) : UnitAddCircle :=
  ∑ i, (w i.val (σ a)).val • originalUnitPhase (fun t : groupFiber (selectedWordGroup w S) none => q t.val) u i

/-- Conditioning on the unselected units, use independent Haar variables for
all selected groups. This iterated integral is directly usable in rank bounds. -/
noncomputable def haarColumnCorr {k j m : ℕ} (q : Fin m → ℕ) (h : ℝ)
    (σ : Fin 4 → Fin j) (w : Fin m → DigitColumn k j) (S : Finset (DigitColumn k j)) : ℝ :=
  ∫ u, (∫ y, openRowProduct (fun a (v : ↥S) => (v.val (σ a)).val) (groupOutside w S q σ u) h y)
    ∂Measure.pi (fun i : groupFiber (selectedWordGroup w S) none => uniformUnitMeasure (q i.val))

theorem groupedColumnCorr_open_replacement {k j m : ℕ} (q : Fin m → ℕ) (hq : ∀ i, 0 < q i)
    {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1)
    (σ : Fin 4 → Fin j) (w : Fin m → DigitColumn k j) (S : Finset (DigitColumn k j))
    (hQ : ∀ v : ↥S, 1 < fiberModulus (selectedWordGroup w S) q v) :
    |groupedColumnCorr q h σ w S - haarColumnCorr q h σ w S| ≤
      8 * ∑ a, ∑ v : ↥S, ((v.val (σ a)).val : ℝ) * unitPhaseError (fiberModulus (selectedWordGroup w S) q v) := by
  classical
  let g := selectedWordGroup w S
  let Q (v : ↥S) := fiberModulus g q v
  let μ := Measure.pi (fun i : groupFiber g none => uniformUnitMeasure (q i.val))
  let ν := Measure.pi (fun v => unitPhaseMeasure (Q v))
  let d (a : Fin 4) (v : ↥S) := (v.val (σ a)).val
  let off := groupOutside w S q σ
  letI (i : groupFiber g none) : IsProbabilityMeasure (uniformUnitMeasure (q i.val)) :=
    normalized_outside_unit _ (hq _)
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
      (ae_of_all _ fun z => rowProduct_bounded d (off z.1) hh h1 z.2)
  change |(∫ z, f z ∂μ.prod ν) - (∫ u, ∫ y, f (u,y) ∂volume ∂μ)| ≤ _
  rw [integral_prod f hi, ← integral_sub Integrable.of_finite Integrable.of_finite]
  have hb (u) : ‖(∫ y, f (u,y) ∂ν) - (∫ y, f (u,y))‖ ≤
      8 * ∑ a, ∑ v, (d a v : ℝ) * unitPhaseError (Q v) :=
    open_row_product_replacement Q hQ d (off u) hh h1
  simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hb)

/-- Normalized sum over the j-row strata, with the precise multiplicities
needed to recover the L^4 total number of original tuples. -/
noncomputable def fourthStratumSum (k m : ℕ) [NeZero k]
    (F : ∀ j, Occurrences j → ValidColumnWords k j m → ℝ) : ℝ := by
  classical
  exact ∑ j ∈ Icc 1 4, (∑ σ, ∑ w, F j σ w) / (j.factorial : ℝ)

private theorem stratum_mono (k m : ℕ) [NeZero k] (F G : ∀ j, Occurrences j → ValidColumnWords k j m → ℝ)
    (H : ∀ j ∈ Icc 1 4, ∀ σ w, F j σ w ≤ G j σ w) : fourthStratumSum k m F ≤ fourthStratumSum k m G := by
  classical
  apply sum_le_sum
  intro j hj
  exact div_le_div_of_nonneg_right (sum_le_sum fun σ _ => sum_le_sum fun w _ => H j hj σ w) (by positivity)

private theorem stratum_const (k m : ℕ) [NeZero k] (c : ℝ) :
    fourthStratumSum k m (fun _ _ _ => c) = ((k^m-1 : ℕ):ℝ)^4*c := by
  classical
  have he := (sum_four_nonzero_by_columns k m (fun _ => c)).symm
  change fourthStratumSum k m _ = ∑ _t : Fin 4 → NonzeroWord (Fin m) k, c at he
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,card_nonzeroWord,Nat.cast_pow] using he

/-- Simultaneous perturbation for the normalized strata. No invariance under
row relabeling is needed even for the approximating summands. -/
theorem fourthStratumSum_perturbation (k m : ℕ) [NeZero k]
    (F G : ∀ j, Occurrences j → ValidColumnWords k j m → ℝ) {ε : ℝ}
    (hb : ∀ j ∈ Icc 1 4, ∀ σ w, |F j σ w - G j σ w| ≤ ε) :
    |fourthStratumSum k m F - fourthStratumSum k m G| ≤ ((k^m-1 : ℕ):ℝ)^4*ε := by
  classical
  have hdiff : fourthStratumSum k m F - fourthStratumSum k m G =
      fourthStratumSum k m (fun j σ w => F j σ w - G j σ w) := by
    simp only [fourthStratumSum,sum_sub_distrib,sub_div]
  rw [hdiff,abs_le]
  constructor
  · have hb' := stratum_mono k m (fun _ _ _ => -ε) _ (fun j hj σ w => (abs_le.mp (hb j hj σ w)).1)
    rwa [stratum_const,mul_neg] at hb'
  · have hb' := stratum_mono k m _ (fun _ _ _ => ε) (fun j hj σ w => (abs_le.mp (hb j hj σ w)).2)
    rwa [stratum_const] at hb'

set_option maxHeartbeats 1600000 in
/-- Direct transfer from the original fourth moment on the open interval to
all Haar-replaced rank classes, with total cost 32 L^4 ε. Here ε bounds
only the explicit per-row digit-weighted sum of one-dimensional errors. -/
theorem original_fourth_open_haar_replacement (k m : ℕ) [NeZero k]
    (q : Fin m → ℕ) (hq : ∀ i, 0 < q i) (hp : Pairwise fun i j => (q i).Coprime (q j))
    {h ε : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1)
    (S : (j : ℕ) → (Fin m → DigitColumn k j) → Finset (DigitColumn k j))
    (hQ : ∀ j ∈ Icc 1 4, ∀ w : ValidColumnWords k j m, ∀ v : ↥(S j w.val),
      1 < fiberModulus (selectedWordGroup w.val (S j w.val)) q v)
    (he : ∀ j ∈ Icc 1 4, ∀ w : ValidColumnWords k j m, ∀ i : Fin j,
      ∑ v : ↥(S j w.val), ((v.val i).val : ℝ) * unitPhaseError
        (fiberModulus (selectedWordGroup w.val (S j w.val)) q v) ≤ ε) :
    let L := k^m-1
    let F := (openInterval h).indicator (fun _ => (1 : ℝ))
    |(∫ u, ((∑ b : NonzeroWord (Fin m) k, F (∑ i, (b.val i).val • originalUnitPhase q u i)) - (L : ℝ)*h)^4
      ∂Measure.pi (fun i => uniformUnitMeasure (q i))) -
      fourthStratumSum k m (fun j σ w => haarColumnCorr q h σ.val w.val (S j w.val))| ≤
      32*(L:ℝ)^4*ε := by
  classical
  dsimp only
  unfold openInterval
  rw [original_fourth_by_distinct_columns k m q hq hp h S]
  have hb := fourthStratumSum_perturbation k m
    (fun j σ w => groupedColumnCorr q h σ.val w.val (S j w.val))
    (fun j σ w => haarColumnCorr q h σ.val w.val (S j w.val)) (ε := 32*ε) (by
      intro j hj σ w
      apply (groupedColumnCorr_open_replacement q hq hh h1 σ.val w.val _ (hQ j hj w)).trans
      have hs := sum_le_sum (s := (univ : Finset (Fin 4))) (fun a _ => he j hj w (σ.val a))
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by push_cast; ring))
  exact hb.trans_eq (by ring)

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.open_disagreement_near_endpoint
#print axioms Erdos394.CRTFourthMoment.open_row_product_replacement
#print axioms Erdos394.CRTFourthMoment.groupedColumnCorr_open_replacement
#print axioms Erdos394.CRTFourthMoment.fourthStratumSum_perturbation
#print axioms Erdos394.CRTFourthMoment.original_fourth_open_haar_replacement

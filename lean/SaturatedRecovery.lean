import DiagonalFourth

open MeasureTheory Finset
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment.SaturatedRecovery

def pivots {K P : Type*} [Fintype P] [DecidableEq P]
    (l : K → Option P) (T : Finset K) : Finset P :=
  univ.filter fun p => some p ∈ T.image l

theorem omitted_surplus {K P : Type*} [Fintype K] [DecidableEq K] [Fintype P] [DecidableEq P]
    (l : K → Option P) (hm : ∀ p, 2 ≤ rowMultiplicity l (some p)) (T : Finset K) (hT : T ≠ univ) :
    Fintype.card P + 1 ≤ Tᶜ.card + (pivots l T).card := by
  classical
  let lost := (pivots l T)ᶜ
  have hcard := card_compl (pivots l T)
  have hbound : 2 * lost.card ≤ Tᶜ.card := by
    let S := lost.image (some : P → Option P)
    have hS : S.card = lost.card := card_image_of_injective _ (Option.some_injective _)
    calc
      _ = ∑ _p ∈ S, 2 := by simp [hS]; omega
      _ ≤ ∑ p ∈ S, (Tᶜ.filter fun k => l k = p).card := by
        apply sum_le_sum
        intro p hp
        obtain ⟨p,hpl,rfl⟩ := (mem_image.mp (show p ∈ lost.image (some : P → Option P) from hp))
        have he : (Tᶜ.filter fun k => l k = some p) = univ.filter (fun k => l k = some p) := by
          ext k
          simp only [mem_filter,mem_compl,mem_univ,true_and]
          constructor
          · exact And.right
          · intro hk
            refine ⟨fun ht => ?_,hk⟩
            exact (mem_compl.mp hpl) (mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨k,ht,hk⟩⟩)
        rw [he]
        exact hm p
      _ = (Tᶜ.filter fun k => l k ∈ S).card := by
        simpa using (sum_fiberwise_eq_sum_filter Tᶜ S l (fun _ => (1:ℕ)))
      _ ≤ Tᶜ.card := card_filter_le _ _
  have hp0 : 0 < Tᶜ.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by simpa using hT))
  have hp1 := card_le_univ (pivots l T)
  change 2 * (pivots l T)ᶜ.card ≤ _ at hbound
  omega

/-- Haar probability of the retained tests, conditional on any exterior phases.
Only the distinct represented pivots cost factors of h. -/
theorem joint_mass_le {K P : Type*} [Fintype K] [Fintype P] [DecidableEq P]
    (l : K → Option P) (T : Finset K) (off : K → UnitAddCircle)
    (B : K → Set UnitAddCircle) (hB : ∀ k, MeasurableSet (B k))
    {h : ℝ} (h0 : 0 ≤ h) (hm : ∀ k, volume.real (B k) = h) :
    volume.real {y : P → UnitAddCircle | ∀ k ∈ T, (l k).elim 0 y + off k ∈ B k} ≤
      h ^ (pivots l T).card := by
  classical
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let S (p : P) := {z : UnitAddCircle | ∀ k ∈ T, l k = some p → z + off k ∈ B k}
  have hsub : {y : P → UnitAddCircle | ∀ k ∈ T, (l k).elim 0 y + off k ∈ B k} ⊆ Set.univ.pi S := by
    intro y hy p _ k hk hkp
    simpa only [hkp,Option.elim_some] using hy k hk
  have hsp (p : P) : volume (S p) ≤ if p ∈ pivots l T then ENNReal.ofReal h else 1 := by
    by_cases hp : p ∈ pivots l T
    · rw [if_pos hp]
      obtain ⟨k,hkt,hkp⟩ := mem_image.mp (mem_filter.mp hp).2
      have hincl : S p ⊆ (fun z : UnitAddCircle => z + off k) ⁻¹' B k := fun z hz => hz k hkt hkp
      apply (measure_mono hincl).trans
      rw [(measurePreserving_add_right volume (off k)).measure_preimage (hB k).nullMeasurableSet,← hm k,measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · rw [if_neg hp]
      exact prob_le_one
  have hrect : volume (Set.univ.pi S) ≤ ENNReal.ofReal (h^(pivots l T).card) := by
    rw [volume_pi,Measure.pi_pi,ENNReal.ofReal_pow h0]
    refine (Finset.prod_le_prod' (fun p _ => hsp p)).trans_eq ?_
    rw [Fintype.prod_ite_mem]
    simp
  simpa only [measureReal_def,ENNReal.toReal_ofReal (pow_nonneg h0 _)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hrect)


/-- Expansion after integrating against a finite measure, including omitted rows. -/
theorem centered_integral_expand {K Z : Type*} [Fintype K] [DecidableEq K] [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (B : K → Set Z) (hB : ∀ k, MeasurableSet (B k)) (h : ℝ) :
    (∫ z, ∏ k, ((B k).indicator (fun _ => (1:ℝ)) z - h) ∂μ) =
      ∑ T : Finset K, (-h)^Tᶜ.card * μ.real {z | ∀ k ∈ T, z ∈ B k} := by
  classical
  let E (T : Finset K) := {z | ∀ k ∈ T, z ∈ B k}
  have hm (T : Finset K) : MeasurableSet (E T) := by
    have he : E T = ⋂ k ∈ T, B k := by ext; simp [E]
    rw [he]
    exact MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ => hB k))
  have he (T : Finset K) (z : Z) :
      (∏ k ∈ T, (B k).indicator (fun _ => (1:ℝ)) z) = (E T).indicator (fun _ => (1:ℝ)) z := by
    by_cases hz : ∀ k ∈ T, z ∈ B k
    · rw [Set.indicator_of_mem (show z ∈ E T from hz)]
      exact prod_eq_one (fun k hk => Set.indicator_of_mem (hz k hk) _)
    · obtain ⟨k,hk,hn⟩ : ∃ k ∈ T, z ∉ B k := by simpa only [not_forall,exists_prop] using hz
      rw [Set.indicator_of_not_mem (show z ∉ E T from hz)]
      exact prod_eq_zero hk (Set.indicator_of_not_mem hn _)
  simp_rw [sub_eq_add_neg, Fintype.prod_add,prod_const,he]
  rw [integral_finset_sum]
  · apply sum_congr rfl
    intro T _
    rw [integral_mul_const,integral_indicator_const _ (hm T),smul_eq_mul,mul_one,mul_comm]
  · intro T _
    exact ((integrable_const (1:ℝ)).indicator (hm T)).mul_const _

/-- Summed centered Haar contribution when every pivot occurs at least twice.
The only outside input is the mass of a single event forced by the full tests. -/
theorem saturated_no_singleton {K P Ω : Type*} [Fintype K] [DecidableEq K] [Fintype P]
    [DecidableEq P] [Fintype Ω] (l : K → Option P)
    (hmult : ∀ p, 2 ≤ rowMultiplicity l (some p))
    (off : Ω → K → UnitAddCircle) (B : K → Set UnitAddCircle) (hB : ∀ k, MeasurableSet (B k))
    {h C : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hC : 1 ≤ C) (hm : ∀ k, volume.real (B k) = h)
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw : ∑ ω, w ω = 1) (rare : Finset Ω)
    (hrare : ∑ ω ∈ rare, w ω ≤ C*h)
    (hforce : ∀ ω (y : P → UnitAddCircle), (∀ k, (l k).elim 0 y + off ω k ∈ B k) → ω ∈ rare) :
    |∑ ω, w ω * ∫ y : P → UnitAddCircle, ∏ k, ((B k).indicator (fun _ => (1:ℝ))
      ((l k).elim 0 y + off ω k) - h)| ≤ (2:ℝ)^Fintype.card K * (C * h^(Fintype.card P+1)) := by
  classical
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let D (ω : Ω) (k : K) := {y : P → UnitAddCircle | (l k).elim 0 y + off ω k ∈ B k}
  let E (ω : Ω) (T : Finset K) := {y | ∀ k ∈ T, y ∈ D ω k}
  have hmD (ω : Ω) (k : K) : MeasurableSet (D ω k) := by
    apply MeasurableSet.preimage (hB k)
    apply Measurable.add _ measurable_const
    cases l k with
    | none => exact measurable_const
    | some p => exact measurable_pi_apply p
  have hi (ω : Ω) : (∫ y : P → UnitAddCircle, ∏ k, ((B k).indicator (fun _ => (1:ℝ))
      ((l k).elim 0 y + off ω k) - h)) =
      ∑ T : Finset K, (-h)^Tᶜ.card * volume.real (E ω T) := by
    exact centered_integral_expand volume (D ω) (hmD ω) h
  let mass (T : Finset K) := ∑ ω, w ω * volume.real (E ω T)
  have hmass0 (T : Finset K) : 0 ≤ mass T :=
    sum_nonneg (fun ω _ => mul_nonneg (hw0 ω) measureReal_nonneg)
  have hmT (ω : Ω) (T : Finset K) : volume.real (E ω T) ≤ h^(pivots l T).card :=
    joint_mass_le l T (off ω) B hB h0 hm
  have hmass (T : Finset K) : mass T ≤ h^(pivots l T).card := by
    refine (sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hmT ω T) (hw0 ω))).trans_eq ?_
    rw [← sum_mul,hw,one_mul]
  have hfull : pivots l univ = univ := by
    apply eq_univ_of_forall
    intro p
    have hp := hmult p
    have hp' : (univ.filter (fun k => l k = some p)).Nonempty := card_pos.mp (by
      change 0 < rowMultiplicity l (some p)
      omega)
    obtain ⟨k,hk⟩ := hp'
    exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨k,mem_univ _,(mem_filter.mp hk).2⟩⟩
  have hfullmass : mass univ ≤ (C*h) * h^(Fintype.card P) := by
    change (∑ ω, _) ≤ _
    rw [← sum_subset (subset_univ rare) (fun ω _ hn => show w ω * volume.real (E ω univ) = 0 by
      have hz : E ω univ = ∅ := Set.eq_empty_iff_forall_not_mem.mpr (fun y hy => hn (hforce ω y (fun k => hy k (mem_univ _))))
      simp [hz])]
    refine (sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hmT ω univ) (hw0 ω))).trans ?_
    rw [← sum_mul,hfull,card_univ]
    exact mul_le_mul_of_nonneg_right hrare (pow_nonneg h0 _)
  have ht (T : Finset K) : |(-h)^Tᶜ.card * mass T| ≤ C*h^(Fintype.card P+1) := by
    rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg h0,abs_of_nonneg (hmass0 T)]
    by_cases he : T = univ
    · subst T
      simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hfullmass
    · calc
        _ ≤ h^Tᶜ.card * h^(pivots l T).card := mul_le_mul_of_nonneg_left (hmass _) (pow_nonneg h0 _)
        _ = h^(Tᶜ.card + (pivots l T).card) := (pow_add _ _ _).symm
        _ ≤ h^(Fintype.card P+1) := pow_le_pow_of_le_one h0 h1 (omitted_surplus l hmult T he)
        _ ≤ _ := le_mul_of_one_le_left (pow_nonneg h0 _) hC
  simp_rw [hi,mul_sum]
  rw [sum_comm]
  have heq (T : Finset K) : (∑ ω, w ω * ((-h)^Tᶜ.card * volume.real (E ω T))) = (-h)^Tᶜ.card * mass T := by
    simp only [mass,mul_sum]
    apply sum_congr rfl
    intro ω _
    ring
  simp_rw [heq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun T _ => ht T)).trans_eq ?_)
  simp


/-- One unique pivot coordinate cancels exactly, even if the other rows
carry arbitrary offsets. -/
theorem singleton_pivot_zero {K P : Type*} [Fintype K] [Fintype P] [DecidableEq P]
    (l : K → Option P) (p : P) (hs : rowMultiplicity l (some p) = 1)
    (F : K → UnitAddCircle → ℝ) (hz : ∀ k, l k = some p → ∫ z, F k z = 0) :
    (∫ y : P → UnitAddCircle, ∏ k, F k ((l k).elim 0 y)) = 0 := by
  classical
  let G (s : Option P) (z : UnitAddCircle) := ∏ k ∈ univ.filter (fun k => l k = s), F k z
  have he (y : P → UnitAddCircle) : (∏ k, F k ((l k).elim 0 y)) =
      G none 0 * ∏ j, G (some j) (y j) := by
    rw [← prod_fiberwise univ l (fun k => F k ((l k).elim 0 y)),Fintype.prod_option]
    apply congrArg₂ (·*·)
    · apply prod_congr rfl
      intro k hk
      rw [(mem_filter.mp hk).2,Option.elim_none]
    · apply prod_congr rfl
      intro j _
      apply prod_congr rfl
      intro k hk
      rw [(mem_filter.mp hk).2,Option.elim_some]
  simp_rw [he]
  rw [integral_const_mul,integral_fintype_prod_eq_prod]
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ p)
  obtain ⟨k,hk⟩ := card_eq_one.mp hs
  have hmem : k ∈ univ.filter (fun j => l j = some p) := by rw [hk]; simp
  simpa only [G,hk,prod_singleton] using hz k (mem_filter.mp hmem).2

theorem singleton_arc_zero {K P : Type*} [Fintype K] [Fintype P] [DecidableEq P]
    (l : K → Option P) (p : P) (hs : rowMultiplicity l (some p) = 1)
    (off : K → UnitAddCircle) (B : K → Set UnitAddCircle) (hB : ∀ k, MeasurableSet (B k))
    {h : ℝ} (hm : ∀ k, volume.real (B k) = h) :
    (∫ y : P → UnitAddCircle, ∏ k, ((B k).indicator (fun _ => (1:ℝ))
      ((l k).elim 0 y + off k) - h)) = 0 := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  apply singleton_pivot_zero l p hs (fun k z => (B k).indicator (fun _ => (1:ℝ)) (z + off k) - h)
  intro k _
  let f (z : UnitAddCircle) := (B k).indicator (fun _ => (1:ℝ)) z - h
  have hf : Measurable f := (measurable_const.indicator (hB k)).sub measurable_const
  have hp := measurePreserving_add_right (volume : Measure UnitAddCircle) (off k)
  change (∫ z, f (z + off k)) = 0
  rw [← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable,hp.map_eq]
  unfold f
  rw [integral_sub ((integrable_const (1:ℝ)).indicator (hB k)) (integrable_const _),integral_indicator_const _ (hB k)]
  simp [hm]


/-- The projected real probability model, allowing every positive
multiplicity, for the literal interval (0,h). -/
theorem projected_open_moment {K P Ω : Type*} [Fintype K] [DecidableEq K] [Fintype P]
    [DecidableEq P] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (l : K → Option P) (cov : ∀ p, ∃ k, l k = some p)
    (off : Ω → K → UnitAddCircle) (Z : Ω → UnitAddCircle)
    (rel : ∀ ω, (∃ k, l k = none ∧ Z ω = off ω k) ∨
      ∃ k j, l k = l j ∧ Z ω = off ω k - off ω j)
    {h C : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hC : 1 ≤ C)
    (hrare : μ {ω | ‖Z ω‖ ≤ h} ≤ ENNReal.ofReal (C*h)) :
    let B := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h
    |∫ ω, ∫ y : P → UnitAddCircle, ∏ k, (B.indicator (fun _ => (1:ℝ))
      ((l k).elim 0 y + off ω k) - h) ∂volume ∂μ| ≤
      (2:ℝ)^Fintype.card K * (C * h^(Fintype.card P+1)) := by
  classical
  let B := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h
  obtain ⟨hB,hm⟩ := diagonal_open_arc_volume h0 h1
  dsimp only
  rw [integral_fintype _ Integrable.of_finite]
  simp only [smul_eq_mul]
  by_cases hs : ∃ p, rowMultiplicity l (some p) = 1
  · obtain ⟨p,hp⟩ := hs
    have hzero (ω : Ω) := singleton_arc_zero l p hp (off ω) (fun _ => ((↑): ℝ → UnitAddCircle) '' Set.Ioo 0 h) (fun _ => hB) (fun _ => hm)
    simp_rw [hzero]
    simp only [mul_zero,sum_const_zero,abs_zero]
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    positivity
  have hm' (p : P) : 2 ≤ rowMultiplicity l (some p) := by
    obtain ⟨k,hk⟩ := cov p
    have ht : 0 < rowMultiplicity l (some p) := card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
    have hn : rowMultiplicity l (some p) ≠ 1 := fun he => hs ⟨p,he⟩
    omega
  let r := univ.filter fun ω => ‖Z ω‖ ≤ h
  apply saturated_no_singleton l hm' off (fun _ => B) (fun _ => hB) h0 h1 hC (fun _ => hm)
    (fun ω => μ.real {ω}) (fun _ => measureReal_nonneg) (by simp) r
  · rw [sum_measureReal_singleton]
    have he : (r : Set Ω) = {ω | ‖Z ω‖ ≤ h} := by ext; simp [r]
    rw [he,measureReal_def]
    have hn : 0 ≤ C*h := mul_nonneg (zero_le_one.trans hC) h0
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hrare).trans_eq (ENNReal.toReal_ofReal hn)
  · intro ω y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases rel ω with ⟨k,hk,hz⟩ | ⟨k,j,he,hz⟩
    · obtain ⟨x,hx,hxe⟩ := hy k
      simp only [hk,Option.elim_none,zero_add] at hxe
      rw [hz,← hxe]
      exact (QuotientAddGroup.norm_mk_le_norm (m := x)).trans
        (by simpa [Real.norm_eq_abs,abs_of_pos hx.1] using hx.2.le)
    · obtain ⟨x,hx,hxe⟩ := hy k
      obtain ⟨v,hv,hve⟩ := hy j
      have hd : ((x-v : ℝ) : UnitAddCircle) = off ω k - off ω j := by
        rw [AddCircle.coe_sub,hxe,hve,he,add_sub_add_left_eq_sub]
      rw [hz,← hd]
      exact (QuotientAddGroup.norm_mk_le_norm (m := x-v)).trans
        (by rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith [hx.1,hx.2,hv.1,hv.2])

end Erdos394.CRTFourthMoment.SaturatedRecovery

#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.omitted_surplus
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.joint_mass_le
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.centered_integral_expand
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.saturated_no_singleton
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.singleton_pivot_zero
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.singleton_arc_zero
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.projected_open_moment

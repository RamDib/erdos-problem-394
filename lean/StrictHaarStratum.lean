import GeometricTransfer

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment

/-- Exact length in the circle, for the manuscript's genuinely open interval.
At h = 1 only the zero class is excluded. -/
theorem openInterval_mass {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) :
    volume.real (openInterval h) = h := by
  let π : ℝ → UnitAddCircle := (↑)
  have hinj : Set.InjOn π (Set.Ioc 0 1) := by
    intro x hx y hy he
    let x' : Set.Ioc (0 : ℝ) (0+1) := ⟨x,by simpa using hx⟩
    let y' : Set.Ioc (0 : ℝ) (0+1) := ⟨y,by simpa using hy⟩
    have hxy : x' = y' := by
      apply (AddCircle.equivIoc (1 : ℝ) 0).symm.injective
      exact he
    exact congrArg Subtype.val hxy
  have he : π ⁻¹' openInterval h ∩ Set.Ioc 0 1 = Set.Ioo 0 h := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,hyx⟩,hx⟩
      exact hinj ⟨hy.1,hy.2.le.trans h1⟩ hx hyx ▸ hy
    · intro hx
      exact ⟨⟨x,hx,rfl⟩,hx.1,hx.2.le.trans h1⟩
  have hmeas : MeasurableSet (openInterval h) := measurableSet_projected_Ioo h
  rw [measureReal_def, ← quantile_to_circle_preserves.measure_preimage hmeas.nullMeasurableSet,
    uniformQuantileMeasure,Measure.restrict_apply (AddCircle.measurable_mk' hmeas)]
  change (volume (π ⁻¹' openInterval h ∩ Set.Ioc 0 1)).toReal = _
  rw [he,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hh]

private theorem probUnits (q : ℕ) (hq : 0 < q) : IsProbabilityMeasure (uniformUnitMeasure q) := by
  constructor
  rw [uniformUnitMeasure,Measure.smul_apply,smul_eq_mul,Measure.count_apply_finite _ (Set.toFinite _)]
  have he : (Set.toFinite (Set.univ : Set ↥(unitResidues q))).toFinset = univ := by ext; simp
  rw [he,card_univ,Fintype.card_coe]
  change ENNReal.ofReal (1 / (q.totient : ℝ)) * (q.totient : ℝ≥0∞) = 1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have hn : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  simp [hn]

/-- Applying the matrix rank bound and integrating the offsets under their
actual CRT distribution. -/
theorem haarColumnCorr_rank_bound {k j m : ℕ} (q : Fin m → ℕ) (hq : ∀ i, 0 < q i)
    (w : Fin m → DigitColumn k j) (σ : Occurrences j) (δ : ℝ) {h : ℝ}
    (hh : 0 ≤ h) (h1 : h ≤ 1) :
    |haarColumnCorr q h σ.val w (frequentDigitColumns w δ)| ≤
      (2*h)^Module.finrank ℝ (frequentDigitSpan w δ) := by
  classical
  let S := frequentDigitColumns w δ
  let g := selectedWordGroup w S
  let A := frequentDigitMatrix w δ
  let B := openInterval h
  let μ := Measure.pi (fun i : groupFiber g none => uniformUnitMeasure (q i.val))
  letI (i : groupFiber g none) : IsProbabilityMeasure (uniformUnitMeasure (q i.val)) := probUnits _ (hq _)
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let d (a : Fin 4) (v : ↥S) := (v.val (σ.val a)).val
  have hb (u) : ‖∫ y, openRowProduct d (groupOutside w S q σ.val u) h y‖ ≤
      (2*h)^Module.finrank ℝ (frequentDigitSpan w δ) := by
    have H := strict_fourth_matrix_haar A σ.val σ.property (groupOutside w S q σ.val u) (fun _ => B)
      (fun _ => measurableSet_projected_Ioo h) hh h1 (fun _ => (openInterval_mass hh h1).le)
    simpa only [openRowProduct,B,openInterval,circleMatrix,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      frequentDigitMatrix,A,d,Real.norm_eq_abs,natCast_zsmul] using H
  simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hb)

/-- Uniform all-subspaces count for the literal strict word class. -/
theorem strictDigitWords_card (k j r : ℕ) (hk : 0 < k) : ∃ η ρ : ℝ,
    0 < η ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (m : ℕ) (δ : ℝ), 0 < δ → δ ≤ η →
      ((strictDigitWords k j m r δ).card : ℝ) ≤ (2:ℝ)^(k^j) * ((k:ℝ)^r*ρ)^m := by
  classical
  letI : NeZero k := ⟨hk.ne'⟩
  have hn : 0 < k^r := pow_pos hk _
  obtain ⟨η,ρ,hη,hρ,hρ',hgap⟩ := varying_frequent_alphabets (A := k^j) (T := k^r-1)
    (R := (k:ℝ)^r) (by exact_mod_cast (by omega : k^r-1 < k^r))
  refine ⟨η,ρ,hη,hρ,hρ',?_⟩
  intro m δ hδ hδη
  let d (b : DigitColumn k j) (i : Fin j) : ℝ := (b i).val
  have hd : Function.Injective d := by
    intro b c he
    funext i
    apply Fin.ext
    exact_mod_cast (show ((b i).val : ℝ) = (c i).val from congrFun he i)
  let W (w : Fin m → DigitColumn k j) := frequentDigitSpan w δ
  let S (w : Fin m → DigitColumn k j) := univ.filter fun b => d b ∈ W w
  apply hgap (DigitColumn k j) (by simp [DigitColumn]) _ _ S _ hδ hδη
  · intro w hw
    have hs : (gridPoints (realDigitGrid k) (W w)).card < k^r := (mem_filter.mp hw).2.2
    exact (alphabet_in_span_card_le_grid d hd (realDigitGrid k) (fun b i => mem_image.mpr ⟨b i,mem_univ _,rfl⟩) (W w)).trans
      (by omega)
  · intro w _ b hb
    let M : Matrix (Fin j) ↥(frequentDigitColumns w δ) ℝ := fun i b => frequentDigitMatrix w δ i b
    let b' : ↥(frequentDigitColumns w δ) := ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
    have hc : M.col b' ∈ LinearMap.range M.mulVecLin := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨b',rfl⟩
    have he : M.col b' = d b := by funext i; change (((b i).val : ℤ):ℝ) = (b i).val; norm_cast
    exact mem_filter.mpr ⟨mem_univ _,he ▸ hc⟩

noncomputable def validStrictWords (k j m r : ℕ) [NeZero k] (δ : ℝ) : Finset (ValidColumnWords k j m) := by
  classical
  exact univ.filter (fun w => w.val ∈ strictDigitWords k j m r δ)

/-- Bound on the actual strict stratum of the Haar sum in
original_fourth_open_geometric, including its normalizing factor 1/j!. -/
theorem strict_haar_stratum (k j r : ℕ) [NeZero k] (hk : 0 < k) : ∃ η ρ : ℝ,
    0 < η ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (m : ℕ) (q : Fin m → ℕ), (∀ i, 0 < q i) →
    ∀ (δ h : ℝ), 0 < δ → δ ≤ η → 0 ≤ h → h ≤ 1 →
    (∑ σ : Occurrences j, ∑ w ∈ validStrictWords k j m r δ,
        |haarColumnCorr q h σ.val w.val (frequentDigitColumns w.val δ)|) / (j.factorial : ℝ) ≤
      ((Fintype.card (Occurrences j) : ℝ)/(j.factorial : ℝ)) *
        ((2:ℝ)^(k^j) * ((k:ℝ)^r*ρ)^m) * (2*h)^r := by
  classical
  obtain ⟨η,ρ,hη,hρ,hρ',hcard⟩ := strictDigitWords_card k j r hk
  refine ⟨η,ρ,hη,hρ,hρ',?_⟩
  intro m q hq δ h hδ hδη hh h1
  have hc : (validStrictWords k j m r δ).card ≤ (strictDigitWords k j m r δ).card :=
    card_le_card_of_injOn Subtype.val (fun w hw => (mem_filter.mp hw).2) Subtype.val_injective.injOn
  have hb (σ : Occurrences j) : (∑ w ∈ validStrictWords k j m r δ,
      |haarColumnCorr q h σ.val w.val (frequentDigitColumns w.val δ)|) ≤
      ((2:ℝ)^(k^j) * ((k:ℝ)^r*ρ)^m) * (2*h)^r := by
    calc
      _ ≤ ∑ _w ∈ validStrictWords k j m r δ, (2*h)^r := by
        apply sum_le_sum
        intro w hw
        have hr : Module.finrank ℝ (frequentDigitSpan w.val δ) = r :=
          (mem_filter.mp ((mem_filter.mp hw).2 : w.val ∈ strictDigitWords k j m r δ)).2.1
        simpa only [hr] using haarColumnCorr_rank_bound q hq w.val σ δ hh h1
      _ = _ := by simp only [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (hcard m δ hδ hδη)) (by positivity)
  have hs := sum_le_sum (s := (univ : Finset (Occurrences j))) (fun σ _ => hb σ)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hs
  exact (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans_eq (by ring)

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.openInterval_mass
#print axioms Erdos394.CRTFourthMoment.haarColumnCorr_rank_bound
#print axioms Erdos394.CRTFourthMoment.strictDigitWords_card
#print axioms Erdos394.CRTFourthMoment.strict_haar_stratum

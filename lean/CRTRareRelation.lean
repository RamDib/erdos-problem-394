import CRTUnitQuantileProducts
import Mathlib.Data.ZMod.Units

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment
namespace RareReconstruction

private def units (q : ℕ) [NeZero q] : ↥(unitResidues q) ≃ (ZMod q)ˣ where
  toFun a := ZMod.unitOfCoprime a.val (mem_filter.mp a.property).2.symm
  invFun u := ⟨(u : ZMod q).val, mem_filter.mpr
    ⟨mem_range.mpr (ZMod.val_lt _), (ZMod.val_coe_unit_coprime u).symm⟩⟩
  left_inv a := Subtype.ext <| ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp a.property).1)
  right_inv _ := Units.ext (ZMod.natCast_zmod_val _)

private def reduce {q r : ℕ} [NeZero q] [NeZero r] (h : r ∣ q) (c : (ZMod r)ˣ)
    (a : ↥(unitResidues q)) := (units r).symm (c * ZMod.unitsMap h (units q a))

private noncomputable def fiber {q r : ℕ} [NeZero q] [NeZero r] (h : r ∣ q) (c : (ZMod r)ˣ)
    (b : ↥(unitResidues r)) : {a // reduce h c a = b} ≃ (ZMod.unitsMap h).ker :=
  (Equiv.subtypeEquiv (units q) (q := fun u => ZMod.unitsMap h u = c⁻¹ * units r b) (by
    intro a
    change (units r).symm _ = b ↔ _
    rw [Equiv.symm_apply_eq]
    exact eq_inv_mul_iff_mul_eq.symm)).trans
    (MonoidHom.fiberEquivKerOfSurjective (ZMod.unitsMap_surjective h) (c⁻¹ * units r b))

private theorem card_units (q : ℕ) : Fintype.card ↥(unitResidues q) = q.totient := by
  simp only [Fintype.card_coe,unitResidues,Nat.totient_eq_card_coprime]

private theorem reduce_preserves {q r : ℕ} [NeZero q] [NeZero r] (h : r ∣ q) (c : (ZMod r)ˣ) :
    MeasurePreserving (reduce h c) (uniformUnitMeasure q) (uniformUnitMeasure r) := by
  classical
  let f := reduce h c
  let n := Fintype.card (ZMod.unitsMap h).ker
  have hcard (b : ↥(unitResidues r)) : Fintype.card {a // f a = b} = n :=
    Fintype.card_congr (fiber h c b)
  have hm := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  simp only [Fintype.card_sigma,hcard,sum_const,card_univ,nsmul_eq_mul,card_units] at hm
  constructor
  · exact measurable_of_countable _
  · apply Measure.ext_of_singleton
    intro b
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    simp only [uniformUnitMeasure, Measure.smul_apply, smul_eq_mul, Measure.count_singleton,mul_one]
    rw [Measure.count_apply_finite _ (Set.toFinite _),Set.Finite.card_toFinset]
    have hcnt : Fintype.card ↥(reduce h c ⁻¹' {b}) = n := Fintype.card_congr (fiber h c b)
    rw [hcnt, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hq : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    have hr : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos r)).ne'
    have he : (r.totient : ℝ) * n = q.totient := by exact_mod_cast hm
    field_simp
    linarith

private def den (q : ℕ) (d : ℤ) := q / d.natAbs.gcd q
private def coeff (q : ℕ) (d : ℤ) := d / (d.natAbs.gcd q : ℕ)
private theorem pos (q : ℕ) (d : ℤ) (hq : 0 < q) : 0 < den q d :=
  Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hq)

private theorem coeff_unit (q : ℕ) (d : ℤ) (hq : 0 < q) : IsUnit (coeff q d : ZMod (den q d)) := by
  have hg := Int.gcd_div_gcd_div_gcd (i := d) (j := (q : ℤ)) (by
    change 0 < d.natAbs.gcd q
    exact Nat.gcd_pos_of_pos_right _ hq)
  change Int.gcd (coeff q d) ((q : ℤ) / (d.natAbs.gcd q : ℕ)) = 1 at hg
  rw [← Int.natCast_ediv] at hg
  have hc : IsCoprime (coeff q d) ((den q d : ℕ) : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hg)
  have hmap := hc.map (Int.castRingHom (ZMod (den q d)))
  exact isCoprime_zero_right.mp (by simpa using hmap)

private theorem fraction_reduce (q : ℕ) (d : ℤ) (hq : 0 < q) [NeZero q] [NeZero (den q d)]
    (a : ↥(unitResidues q)) :
    let r := den q d
    let b := reduce (q := q) (r := r) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) (coeff_unit q d hq).unit a
    ((((d : ℝ) * a.val / q) : ℝ) : UnitAddCircle) = (((b.val : ℝ)/r : ℝ) : UnitAddCircle) := by
  let r := den q d
  let g := d.natAbs.gcd q
  let c := coeff_unit q d hq
  let h : r ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  let b := reduce h c.unit a
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have hd : coeff q d * (g : ℤ) = d := Int.ediv_mul_cancel
    (show (g : ℤ) ∣ d from Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
  have hr : r*g=q := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hfrac : (d : ℝ) * a.val / q = (coeff q d : ℝ) * a.val / r := by
    have h1 : (coeff q d : ℝ) * g = d := by exact_mod_cast hd
    have h2 : (r:ℝ)*g = q := by exact_mod_cast hr
    rw [← h1,← h2]
    have hg' : (g : ℝ) ≠ 0 := by positivity
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (pos q d hq).ne'
    field_simp [hg',hr']
    ring
  dsimp only
  rw [hfrac]
  change _ = (((b.val : ℝ) / r : ℝ) : UnitAddCircle)
  have he : (b.val : ZMod r) = (coeff q d : ZMod r) * (a.val : ZMod r) := by
    change (((c.unit * ZMod.unitsMap h (units q a) : (ZMod r)ˣ) : ZMod r).val : ZMod r) = _
    rw [ZMod.natCast_zmod_val,Units.val_mul,IsUnit.unit_spec]
    congr 1
    change ZMod.castHom h (ZMod r) (a.val : ZMod q) = _
    simp
  have hh := congrArg ZMod.toAddCircle he
  rw [← Int.cast_natCast a.val, ← Int.cast_mul, ZMod.toAddCircle_intCast, ZMod.toAddCircle_natCast] at hh
  simpa using hh.symm


private theorem law {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) (d : ι → ℤ)
    (hq : ∀ i, 0 < q i) (hpair : Pairwise fun i j => (q i).Coprime (q j)) :
    MeasurePreserving (fun a : ∀ i, ↥(unitResidues (q i)) =>
      ∑ i, (((d i : ℝ) * (a i).val / q i : ℝ) : UnitAddCircle))
      (Measure.pi fun i => uniformUnitMeasure (q i))
      (unitPhaseMeasure (∏ i, den (q i) (d i))) := by
  let r (i : ι) := den (q i) (d i)
  have hr (i : ι) : 0 < r i := pos _ _ (hq i)
  have hdvd (i : ι) : r i ∣ q i := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  letI (i : ι) : NeZero (q i) := ⟨(hq i).ne'⟩
  letI (i : ι) : NeZero (r i) := ⟨(hr i).ne'⟩
  letI (i : ι) : IsFiniteMeasure (uniformUnitMeasure (r i)) := uniformUnitMeasure_isFinite _
  let f (i : ι) := reduce (hdvd i) (coeff_unit (q i) (d i) (hq i)).unit
  have hf := measurePreserving_pi (fun i => uniformUnitMeasure (q i)) (fun i => uniformUnitMeasure (r i))
    (fun i => reduce_preserves (hdvd i) (coeff_unit (q i) (d i) (hq i)).unit)
  have hcrt := groupedFractionSum_preserving r hr
    (fun i j hij => (hpair hij).of_dvd (hdvd i) (hdvd j))
  convert hcrt.comp hf using 1
  funext a
  change _ = (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (∑ i, ((f i (a i)).val : ℝ)/r i)
  rw [map_sum]
  exact sum_congr rfl (fun i _ => fraction_reduce (q i) (d i) (hq i) (a i))

private theorem norm_iff {x u : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖(x : UnitAddCircle)‖ ≤ u ↔ x ≤ u ∨ 1-x ≤ u := by
  by_cases h : x ≤ 1/2
  · rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).2 (by simpa [abs_of_nonneg hx] using h),
      abs_of_nonneg hx]
    constructor
    · exact Or.inl
    · rintro (hh|hh) <;> linarith
  · have he : ((x-1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
      rw [AddCircle.coe_sub,AddCircle.coe_period (1 : ℝ),sub_zero]
    rw [← he,(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).2
      (by rw [abs_of_nonpos (by linarith),abs_one]; linarith), abs_of_nonpos (by linarith)]
    constructor
    · intro hu; exact Or.inr (by linarith)
    · rintro (hu|hu) <;> linarith

private theorem mass {Q : ℕ} (hQ : 0 < Q) {u : ℝ} (hu : 0 ≤ u) :
    (unitPhaseMeasure Q) {x | ‖x‖ ≤ u} =
      ENNReal.ofReal (((nearZeroUnits Q ⌊u * (Q : ℝ)⌋₊).card : ℝ) / Q.totient) := by
  classical
  let f (a : ↥(unitResidues Q)) := (((a.val : ℝ) / Q : ℝ) : UnitAddCircle)
  let E := f ⁻¹' {x | ‖x‖ ≤ u}
  let S := nearZeroUnits Q ⌊u * (Q : ℝ)⌋₊
  have heq (a : ↥(unitResidues Q)) : a ∈ E ↔ a.val ∈ S := by
    obtain ⟨ha,hc⟩ := mem_filter.mp a.property
    have hlt := mem_range.mp ha
    rw [mem_nearZeroUnits_floor_iff hQ hu]
    change ‖(((a.val : ℝ)/Q : ℝ) : UnitAddCircle)‖ ≤ u ↔ _
    rw [norm_iff (by positivity) ((div_le_one (by positivity)).2 (by exact_mod_cast hlt.le))]
    exact ⟨fun h => ⟨hlt,hc,h⟩,fun h => h.2.2⟩
  let e : E ≃ ↥S := {
    toFun := fun a => ⟨a.val.val,(heq a.val).mp a.property⟩
    invFun := fun a => ⟨⟨a.val, (mem_filter.mp a.property).1⟩, (heq _).mpr a.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have he : Fintype.card ↥E = S.card := (Fintype.card_congr e).trans (Fintype.card_coe _)
  rw [unitPhaseMeasure_eq_map_uniformUnitMeasure]
  change (uniformUnitMeasure Q).map f {x | ‖x‖ ≤ u} = _
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_le continuous_norm.measurable measurable_const),
    uniformUnitMeasure, Measure.smul_apply, smul_eq_mul]
  change ENNReal.ofReal _ * Measure.count E = _
  rw [Measure.count_apply_finite E (Set.toFinite _), Set.Finite.card_toFinset, he,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change 1 / _ * (S.card : ℝ) = (S.card : ℝ) / _
  ring

end RareReconstruction

open RareReconstruction in
/-- A nonzero signed relation of size strictly below each original prime-power
modulus has small-ball probability bounded in terms of the number of moduli. -/
theorem signedRelation_rare_primePowers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p e : ι → ℕ) (d : ι → ℤ) (hp : ∀ i, (p i).Prime)
    (hpair : Pairwise fun i j => (p i ^ e i).Coprime (p j ^ e j))
    (hne : ∃ i, d i ≠ 0) (hsmall : ∀ i, (d i).natAbs < p i ^ e i)
    {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun i => uniformUnitMeasure (p i ^ e i)) {a |
      ‖∑ i, ((((d i : ℝ) * ((a i : ↥(unitResidues (p i ^ e i))).val : ℝ) /
        (p i ^ e i : ℕ) : ℝ)) : UnitAddCircle)‖ ≤ u} ≤
      ENNReal.ofReal (2 * u * (Fintype.card ι + 1)) := by
  let q (i : ι) := p i ^ e i
  let r (i : ι) := den (q i) (d i)
  have hq (i : ι) : 0 < q i := pow_pos (hp i).pos _
  have hr (i : ι) : 0 < r i := pos _ _ (hq i)
  have hprod : 1 < ∏ i, r i := by
    obtain ⟨i, hi⟩ := hne
    have hg := Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Nat.gcd_dvd_left (d i).natAbs (q i))
    have hmul : r i * (d i).natAbs.gcd (q i) = q i := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hs := hsmall i
    have hr1 : 1 < r i := by
      by_contra! h
      have he : r i = 1 := by have := hr i; omega
      rw [he, one_mul] at hmul
      change (d i).natAbs < q i at hs
      omega
    exact hr1.trans_le (Nat.le_of_dvd (Finset.prod_pos fun j _ => hr j) (dvd_prod_of_mem r (mem_univ i)))
  have hsub : (∏ i, r i).primeFactors ⊆ univ.image p := by
    intro t ht
    obtain ⟨htp, htdiv, _⟩ := Nat.mem_primeFactors.mp ht
    obtain ⟨i, hi, hri⟩ := (htp.prime.dvd_finset_prod_iff _).mp htdiv
    have hdvd : r i ∣ q i := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
    have hpi : t ∣ p i := htp.prime.dvd_of_dvd_pow (hri.trans hdvd)
    exact mem_image.mpr ⟨i, hi, ((Nat.prime_dvd_prime_iff_eq htp (hp i)).mp hpi).symm⟩
  have hlaw := law q d hq hpair
  exact (hlaw.measure_preimage (s := {x | ‖x‖ ≤ u})
    (measurableSet_le continuous_norm.measurable measurable_const).nullMeasurableSet).le.trans
    ((mass (Q := ∏ i, r i) (by omega) hu).le.trans (ENNReal.ofReal_le_ofReal
      (nearZeroUnits_uniformMass_le_of_primeFactors_card_le hprod
        ((card_le_card hsub).trans (Finset.card_image_le.trans_eq card_univ)) hu)))

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.signedRelation_rare_primePowers

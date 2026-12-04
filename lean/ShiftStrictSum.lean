import ShiftPatterns
import ShiftGrouped
import StrictHaarStratum
import SaturatedCRTRecovery

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment

variable {k : ℕ} [NeZero k]

/-- The L¹ pivot bound is uniform in the unselected coordinates, including
tuples in which a tested row occurs more than once. -/
theorem shift_rows_rank_bound {j m : ℕ} (A : ShiftAlphabet k)
    (w : Fin m → DigitColumn k j) (σ : Occurrences j) (δ : ℝ) {h : ℝ}
    (hh : 0 ≤ h) (h1 : h ≤ 1) (off : Fin 4 → UnitAddCircle) :
    |∫ y, openRowProduct (fun a (v : ↥(frequentDigitColumns w δ)) => A.digit (v.val (σ.val a))) off h y| ≤
      (2*h)^Module.finrank ℝ (shiftDigitSpan A w δ) := by
  have H := strict_fourth_matrix_haar (shiftDigitMatrix A w δ) σ.val σ.property off
    (fun _ => openInterval h) (fun _ => measurableSet_projected_Ioo h)
    hh h1 (fun _ => (openInterval_mass hh h1).le)
  simpa only [openRowProduct,circleMatrix,AddMonoidHom.coe_mk,ZeroHom.coe_mk,shiftDigitMatrix,natCast_zsmul]
    using H

theorem shiftHaarColumnCorr_rank_bound {j m : ℕ} (A : ShiftAlphabet k) (q : Fin m → ℕ)
    (hq : ∀ i, 0 < q i) (w : Fin m → DigitColumn k j) (σ : Occurrences j) (δ : ℝ) {h : ℝ}
    (hh : 0 ≤ h) (h1 : h ≤ 1) :
    |shiftHaarColumnCorr A q h σ.val w (frequentDigitColumns w δ)| ≤
      (2*h)^Module.finrank ℝ (shiftDigitSpan A w δ) := by
  classical
  let S := frequentDigitColumns w δ
  let g := selectedWordGroup w S
  let μ := Measure.pi (fun i : groupFiber g none => uniformUnitMeasure (q i.val))
  letI (i : groupFiber g none) : IsProbabilityMeasure (uniformUnitMeasure (q i.val)) :=
    SaturatedRecovery.unit_probability _ (hq _)
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let d (a : Fin 4) (v : ↥S) := A.digit (v.val (σ.val a))
  have hb (u) : ‖∫ y, openRowProduct d (shiftGroupOutside A w S q σ.val u) h y‖ ≤
      (2*h)^Module.finrank ℝ (shiftDigitSpan A w δ) :=
    shift_rows_rank_bound A w σ δ hh h1 _
  simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hb)

/-- Sum over the genuine, shifted-digit strict strata of rank r, with the
correct multiplicity over ordered occurrences and the actual outside-unit law. -/
theorem shift_strict_haar_stratum (A : ShiftAlphabet k) (j r : ℕ) : ∃ η ρ : ℝ,
    0 < η ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (m : ℕ) (q : Fin m → ℕ), (∀ i, 0 < q i) →
    ∀ (δ h : ℝ), 0 < δ → δ ≤ η → 0 ≤ h → h ≤ 1 →
    (∑ σ : Occurrences j, ∑ w ∈ validStrictShiftWords A j m r δ,
        |shiftHaarColumnCorr A q h σ.val w.val (frequentDigitColumns w.val δ)|) / (j.factorial : ℝ) ≤
      ((Fintype.card (Occurrences j) : ℝ)/(j.factorial : ℝ)) *
        ((2:ℝ)^(k^j) * ((k:ℝ)^r*ρ)^m) * (2*h)^r := by
  classical
  obtain ⟨η,ρ,hη,hρ,hρ',hcard⟩ := strictShiftWords_card k j r
  refine ⟨η,ρ,hη,hρ,hρ',?_⟩
  intro m q hq δ h hδ hδη hh h1
  have hc := validStrictShiftWords_card_le A j m r δ
  have hb (σ : Occurrences j) : (∑ w ∈ validStrictShiftWords A j m r δ,
      |shiftHaarColumnCorr A q h σ.val w.val (frequentDigitColumns w.val δ)|) ≤
      ((2:ℝ)^(k^j) * ((k:ℝ)^r*ρ)^m) * (2*h)^r := by
    calc
      _ ≤ ∑ _w ∈ validStrictShiftWords A j m r δ, (2*h)^r := by
        apply sum_le_sum
        intro w hw
        have hr : Module.finrank ℝ (shiftDigitSpan A w.val δ) = r :=
          (mem_filter.mp ((mem_filter.mp hw).2 : w.val ∈ strictShiftWords A j m r δ)).2.1
        simpa only [hr] using shiftHaarColumnCorr_rank_bound A q hq w.val σ δ hh h1
      _ = _ := by simp only [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (hcard A m δ hδ hδη)) (by positivity)
  have hs := sum_le_sum (s := (univ : Finset (Occurrences j))) (fun σ _ => hb σ)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hs
  exact (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans_eq (by ring)

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.shiftHaarColumnCorr_rank_bound
#print axioms Erdos394.CRTFourthMoment.shift_strict_haar_stratum

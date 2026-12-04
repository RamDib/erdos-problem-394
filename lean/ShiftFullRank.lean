import ShiftPatterns
import ShiftGrouped
import DiagonalFourth
import SaturatedCRTRecovery

open Finset MeasureTheory
open scoped BigOperators
namespace Erdos394.CRTFourthMoment

/-- In a full-rank valid word, the grouped Haar model contributes exactly
the independent-row mixed moment for the occurrence pattern. -/
theorem shift_full_rank_grouped_word {k j m : ℕ} [NeZero k] (D : ShiftAlphabet k) (q : Fin m → ℕ) (hq : ∀ c, 0 < q c)
    (w : Fin m → DigitColumn k j) (δ : ℝ) (σ : Fin 4 → Fin j)
    (hr : Module.finrank ℝ (shiftDigitSpan D w δ) = j) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    shiftHaarColumnCorr D q h σ w (frequentDigitColumns w δ) = diagonalCoefficient h σ := by
  classical
  let S := frequentDigitColumns w δ
  let A := shiftDigitMatrix D w δ
  let B := openInterval h
  let Qout (i : groupFiber (selectedWordGroup w S) none) := q i.val
  letI (i : groupFiber (selectedWordGroup w S) none) : IsProbabilityMeasure (uniformUnitMeasure (q i.val)) :=
    SaturatedRecovery.unit_probability _ (hq i.val)
  have hr' : shiftDigitSpan D w δ = ⊤ := Submodule.eq_top_of_finrank_eq
    (by simpa only [Module.finrank_pi,Fintype.card_fin] using hr)
  have hsur : Function.Surjective (fun (x : ↥S → ℝ) i => ∑ c, (A i c : ℝ) * x c) :=
    LinearMap.range_eq_top.mp hr'
  have hB := diagonal_open_arc_volume h0 h1
  have hconst (u : ∀ i, ↥(unitResidues (Qout i))) :
      (∫ y : ↥S → UnitAddCircle, openRowProduct (fun a v => D.digit (v.val (σ a))) (shiftGroupOutside D w S q σ u) h y) =
        diagonalCoefficient h σ := by
    let off (i : Fin j) := ∑ c : groupFiber (selectedWordGroup w S) none,
      D.digit (w c.val i) • originalUnitPhase Qout u c
    have hd := fullRank_haar_coefficient σ A hsur off (fun _ => B) (fun _ => hB.1) (fun _ => hB.2)
    simpa only [openRowProduct,shiftGroupOutside,off,Qout,B,A,shiftDigitMatrix,circleMatrix,
      AddMonoidHom.coe_mk,ZeroHom.coe_mk,natCast_zsmul] using hd
  unfold shiftHaarColumnCorr
  change (∫ u, (∫ y : ↥S → UnitAddCircle, openRowProduct _ (shiftGroupOutside D w S q σ u) h y) ∂Measure.pi (fun i : groupFiber (selectedWordGroup w S) none => uniformUnitMeasure (q i.val))) = _
  exact (integral_congr_ae (ae_of_all _ hconst)).trans (by simp)

/-- All full-rank terms in the actual factorially weighted distinct-row
expansion contribute at most Lh + 3(Lh)^2, with L = k^m - 1. -/
theorem shift_full_rank_grouped_sum {k m : ℕ} [NeZero k] (D : ShiftAlphabet k) (q : Fin m → ℕ)
    (hq : ∀ c, 0 < q c) (δ : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    fourthStratumSum k m (fun j σ w => if Module.finrank ℝ (shiftDigitSpan D w.val δ) = j
      then shiftHaarColumnCorr D q h σ.val w.val (frequentDigitColumns w.val δ) else 0) ≤
      ((k^m - 1 : ℕ):ℝ)*h + 3*(((k^m-1 : ℕ):ℝ)*h)^2 := by
  classical
  let L := NonzeroWord (Fin m) k
  let g : L ≃ Fin (Fintype.card L) := Fintype.equivFin _
  let F (t : Fin 4 → L) := diagonalCoefficient h (g ∘ t)
  have hrow (j : ℕ) (σ : Occurrences j) (w : ValidColumnWords k j m) :
      diagonalCoefficient h σ.val = F (fun a => validRow w (σ.val a)) := by
    apply diagonalCoefficient_injective h σ.val (g ∘ validRow w)
    exact g.injective.comp (fun _ _ he => w.property.2 (congrArg Subtype.val he))
  have hsum : fourthStratumSum k m (fun j σ w => diagonalCoefficient h σ.val) = ∑ t, F t := by
    rw [sum_four_nonzero_by_columns k m F]
    unfold fourthStratumSum
    apply sum_congr rfl
    intro j _
    congr 1
    apply sum_congr rfl
    intro σ _
    apply sum_congr rfl
    intro w _
    exact hrow j σ w
  apply le_trans (b := fourthStratumSum k m (fun j σ w => diagonalCoefficient h σ.val))
  · unfold fourthStratumSum
    apply sum_le_sum
    intro j _
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro σ _
    apply sum_le_sum
    intro w _
    dsimp only
    split
    next hr => exact (shift_full_rank_grouped_word D q hq w.val δ σ.val hr h0 h1).le
    next _ => exact diagonalCoefficient_four_nonneg h0 h1 _
  · rw [hsum]
    have he : (∑ t : Fin 4 → L, F t) =
        ∑ t : Fin 4 → Fin (Fintype.card L), diagonalCoefficient h t := by
      exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin 4)) g) _ _ (fun _ => rfl)
    rw [he]
    have hb := sum_diagonalCoefficient_le (n := Fintype.card L) univ h0 h1
    simpa only [L,card_nonzeroWord,Fintype.card_fin] using hb

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.shift_full_rank_grouped_word
#print axioms Erdos394.CRTFourthMoment.shift_full_rank_grouped_sum

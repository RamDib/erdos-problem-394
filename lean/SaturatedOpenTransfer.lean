import SaturatedDigitSum
import OpenTransfer

open Finset MeasureTheory
open scoped BigOperators
namespace Erdos394.CRTFourthMoment.SaturatedRecovery

theorem saturatedHaarCorr_eq {k j m : ℕ} (p e : Fin m → ℕ) (h δ : ℝ)
    (σ : Fin 4 → Fin j) (w : Fin m → DigitColumn k j) :
    saturatedHaarCorr p e h δ σ w =
      haarColumnCorr (fun i => p i^e i) h σ w (frequentDigitColumns w δ) := by
  classical
  let q (i : outside w δ) := p i.val ^ e i.val
  have hoff (a : Fin 4) (u : ∀ i, ↥(unitResidues (q i))) :
      signedPhase q (outsideDigit w δ (σ a)) u =
        groupOutside w (frequentDigitColumns w δ) (fun i => p i ^ e i) σ u a := by
    unfold signedPhase groupOutside
    apply sum_congr rfl
    intro i _
    unfold outsideDigit originalUnitPhase
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
    push_cast
    rw [mul_div_assoc]
    simp [q]
  unfold saturatedHaarCorr haarColumnCorr
  apply integral_congr_ae
  apply ae_of_all
  intro u
  apply integral_congr_ae
  apply ae_of_all
  intro y
  unfold openRowProduct
  apply prod_congr rfl
  intro a _
  rw [show signedPhase (fun i : outside w δ => p i.val ^ e i.val) (outsideDigit w δ (σ a)) u =
    groupOutside w (frequentDigitColumns w δ) (fun i => p i ^ e i) σ u a from hoff a u]
  simp only [circleMatrix,frequentDigitMatrix,AddMonoidHom.coe_mk,ZeroHom.coe_mk,natCast_zsmul,openInterval]
end Erdos394.CRTFourthMoment.SaturatedRecovery
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.saturatedHaarCorr_eq

import CRTFirstReindex
import ShiftUpperActivePhases
import ShiftFirstCore

open MeasureTheory Finset
open scoped BigOperators
namespace Erdos394.CRTFourthMoment
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {k : ℕ} [NeZero k]

/-- The minimum itself is preserved under a simultaneous reindexing of units and words. -/
theorem shiftFirst_reindex [DecidableEq I] [DecidableEq J] (A : ShiftAlphabet k) (e : J ≃ I) [Nonempty (NonzeroWord I k)] [Nonempty (NonzeroWord J k)]
    (q : I → ℕ) (u : ∀ j, ↥(unitResidues (q (e j)))) :
    shiftOriginalFirst A q (MeasurableEquiv.piCongrLeft (fun i => ↥(unitResidues (q i))) e u) =
      shiftOriginalFirst A (fun j => q (e j)) u := by
  classical
  let res := MeasurableEquiv.piCongrLeft (fun i => ↥(unitResidues (q i))) e
  let F (b : NonzeroWord I k) :=
    (AddCircle.equivIoc (1:ℝ) 0 (∑ i, A.digit (b.val i) • originalUnitPhase q (res u) i)).val
  let G (b : NonzeroWord J k) :=
    (AddCircle.equivIoc (1:ℝ) 0 (∑ j, A.digit (b.val j) • originalUnitPhase (fun j => q (e j)) u j)).val
  have he (b : NonzeroWord I k) : F b = G (reindexWord e b) := by
    unfold F G
    rw [← e.sum_comp (fun i => A.digit (b.val i) • originalUnitPhase q (res u) i)]
    simp only [originalUnitPhase,res,MeasurableEquiv.piCongrLeft_apply_apply,reindexWord,Equiv.coe_fn_mk]
  change univ.inf' univ_nonempty F = univ.inf' univ_nonempty G
  have hFG : F = G ∘ (reindexWord e) := funext he
  rw [hFG]
  exact (Finset.inf'_comp_eq_map (f := (reindexWord e).toEmbedding) G univ_nonempty).trans (by simp)

/-- The law of the first minimum is independent of how active primes are
indexed. The arbitrary test function includes both the mean and scaled mean. -/
theorem shiftFirst_integral_reindex [DecidableEq I] [DecidableEq J] (A : ShiftAlphabet k) (e : J ≃ I)
    [Nonempty (NonzeroWord I k)] [Nonempty (NonzeroWord J k)]
    (q : I → ℕ) (f : ℝ → ℝ) :
    (∫ u, f (shiftOriginalFirst A q u) ∂Measure.pi (fun i => uniformUnitMeasure (q i))) =
    ∫ u, f (shiftOriginalFirst A (fun j => q (e j)) u) ∂Measure.pi (fun j => uniformUnitMeasure (q (e j))) := by
  letI (i : I) : IsFiniteMeasure (uniformUnitMeasure (q i)) := uniformUnitMeasure_isFinite _
  let res := MeasurableEquiv.piCongrLeft (fun i => ↥(unitResidues (q i))) e
  have hp := measurePreserving_piCongrLeft (fun i => uniformUnitMeasure (q i)) e
  have ih := hp.integral_comp res.measurableEmbedding (fun u => f (shiftOriginalFirst A q u))
  rw [← ih]
  exact integral_congr_ae (ae_of_all _ fun u => congrArg f (shiftFirst_reindex A e q u))

/-- Canonical specialization from the finite active prime set to the Fintype-cardinal model. -/
theorem shiftFirst_integral_equivFin [DecidableEq I] (A : ShiftAlphabet k) [Nonempty (NonzeroWord I k)] (q : I → ℕ) (f : ℝ → ℝ) :
    let e := (Fintype.equivFin I).symm
    letI : Nonempty (NonzeroWord (Fin (Fintype.card I)) k) := Nonempty.map (reindexWord e) inferInstance
    (∫ u, f (shiftOriginalFirst A q u) ∂Measure.pi (fun i => uniformUnitMeasure (q i))) =
    ∫ u, f (shiftOriginalFirst A (fun j => q (e j)) u) ∂Measure.pi (fun j => uniformUnitMeasure (q (e j))) := by
  letI : Nonempty (NonzeroWord (Fin (Fintype.card I)) k) :=
    Nonempty.map (reindexWord (Fintype.equivFin I).symm) (inferInstance : Nonempty (NonzeroWord I k))
  exact shiftFirst_integral_reindex A (Fintype.equivFin I).symm q f


/-- The natural-valued labels used by the shell estimate, obtained by
forgetting the bounds on nonzero digit words. -/
def shiftWordLabels (I : Type*) [Fintype I] {k : ℕ} [NeZero k] (A : ShiftAlphabet k) : Finset (I → ℕ) := by
  classical
  exact univ.image (fun b : NonzeroWord I k => fun i => A.digit (b.val i))

theorem shiftWordLabels_nonempty (A : ShiftAlphabet k) [Nonempty (NonzeroWord I k)] : (shiftWordLabels I A).Nonempty := by
  classical
  exact univ_nonempty.image _

theorem shiftWordLabels_mem (A : ShiftAlphabet k) {b : I → ℕ} (hb : b ∈ shiftWordLabels I A) (i : I) : b i ∈ A.digits := by
  classical
  obtain ⟨w,_,rfl⟩ := mem_image.mp hb
  exact A.mem_digits _

theorem firstPhase_eq_shiftFirst (A : ShiftAlphabet k) [DecidableEq I] [Nonempty (NonzeroWord I k)]
    (q : I → ℕ) (u : ∀ i, ↥(unitResidues (q i))) :
    UpperShell.firstPhase q u (shiftWordLabels I A) (shiftWordLabels_nonempty A) = shiftOriginalFirst A q u := by
  classical
  unfold UpperShell.firstPhase shiftWordLabels shiftOriginalFirst
  simp only [min'_eq_inf', inf'_image, Function.comp_apply, id_eq]
  congr 2
  exact Subsingleton.elim _ _

/-- The shell minimum bounded directly by the original first minimum on active primes. -/
theorem shiftShellMean_le_first {s : ℕ} (A : ShiftAlphabet k) (hs : 0 < s)
    [Nonempty (NonzeroWord ↥(UpperShell.activeBlocks (A.cap+1) s) k)] :
    ShiftUpperShell.shellMean A.digits s ≤ ∫ u, shiftOriginalFirst A (fun i : ↥(UpperShell.activeBlocks (A.cap+1) s) =>
      UpperShell.primeBlock s i) u ∂Measure.pi (fun i : ↥(UpperShell.activeBlocks (A.cap+1) s) =>
        uniformUnitMeasure (UpperShell.primeBlock s i)) := by
  classical
  exact (ShiftUpperShell.shellMean_prime_active_integral (A.cap+1) A.zero_mem_digits hs
    (shiftWordLabels ↥(UpperShell.activeBlocks (A.cap+1) s) A) (shiftWordLabels_nonempty A)
    (fun _ hb i => shiftWordLabels_mem A hb i)).trans_eq
    (integral_congr_ae (ae_of_all _ fun u => firstPhase_eq_shiftFirst A _ u))

/-- Direct comparison with the canonically enumerated active prime powers
appearing as the inputs of the Fin m fourth-moment bound. -/
theorem shiftShellMean_le_first_equivFin {s : ℕ} (A : ShiftAlphabet k) (hs : 0 < s)
    [Nonempty (NonzeroWord ↥(UpperShell.activeBlocks (A.cap+1) s) k)] :
    let T := ↥(UpperShell.activeBlocks (A.cap+1) s)
    let e := (Fintype.equivFin T).symm
    letI : Nonempty (NonzeroWord (Fin (Fintype.card T)) k) := Nonempty.map (reindexWord e)
      (inferInstance : Nonempty (NonzeroWord T k))
    let q (j : Fin (Fintype.card T)) := UpperShell.primeBlock s (e j)
    ShiftUpperShell.shellMean A.digits s ≤ ∫ u, shiftOriginalFirst A q u ∂Measure.pi (fun j => uniformUnitMeasure (q j)) := by
  exact (shiftShellMean_le_first A hs).trans_eq (shiftFirst_integral_equivFin A
     (fun i : ↥(UpperShell.activeBlocks (A.cap+1) s) => UpperShell.primeBlock s i) id)

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.shiftFirst_reindex
#print axioms Erdos394.CRTFourthMoment.shiftFirst_integral_reindex
#print axioms Erdos394.CRTFourthMoment.shiftFirst_integral_equivFin
#print axioms Erdos394.CRTFourthMoment.shiftShellMean_le_first
#print axioms Erdos394.CRTFourthMoment.shiftShellMean_le_first_equivFin

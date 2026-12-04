import CRTFirstPositive
import UpperActivePhases

open MeasureTheory Finset
open scoped BigOperators
namespace Erdos394.CRTFourthMoment
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {k : ℕ} [NeZero k]

/-- Composition with an index equivalence preserves precisely the nonzero words. -/
def reindexWord (e : J ≃ I) : NonzeroWord I k ≃ NonzeroWord J k where
  toFun b := ⟨fun j => b.val (e j), fun he => b.property (funext fun i => by
    simpa only [e.apply_symm_apply,Pi.zero_apply] using congrFun he (e.symm i))⟩
  invFun b := ⟨fun i => b.val (e.symm i), fun he => b.property (funext fun j => by
    simpa only [e.symm_apply_apply,Pi.zero_apply] using congrFun he (e j))⟩
  left_inv b := Subtype.ext (funext fun i => congrArg b.val (e.apply_symm_apply i))
  right_inv b := Subtype.ext (funext fun j => congrArg b.val (e.symm_apply_apply j))

/-- Normalized positive representative in the original, ungrouped CRT model. -/
def originalFirst (q : I → ℕ) [Nonempty (NonzeroWord I k)]
    (u : ∀ i, ↥(unitResidues (q i))) : ℝ := by
  classical
  exact univ.inf' univ_nonempty (fun b : NonzeroWord I k =>
    (AddCircle.equivIoc (1:ℝ) 0 (∑ i, (b.val i).val • originalUnitPhase q u i)).val)

/-- The minimum itself is preserved under a simultaneous reindexing of units and words. -/
theorem originalFirst_reindex (e : J ≃ I) [Nonempty (NonzeroWord I k)] [Nonempty (NonzeroWord J k)]
    (q : I → ℕ) (u : ∀ j, ↥(unitResidues (q (e j)))) :
    originalFirst (k := k) q (MeasurableEquiv.piCongrLeft (fun i => ↥(unitResidues (q i))) e u) =
      originalFirst (k := k) (fun j => q (e j)) u := by
  classical
  let res := MeasurableEquiv.piCongrLeft (fun i => ↥(unitResidues (q i))) e
  let F (b : NonzeroWord I k) :=
    (AddCircle.equivIoc (1:ℝ) 0 (∑ i, (b.val i).val • originalUnitPhase q (res u) i)).val
  let G (b : NonzeroWord J k) :=
    (AddCircle.equivIoc (1:ℝ) 0 (∑ j, (b.val j).val • originalUnitPhase (fun j => q (e j)) u j)).val
  have he (b : NonzeroWord I k) : F b = G (reindexWord e b) := by
    unfold F G
    rw [← e.sum_comp (fun i => (b.val i).val • originalUnitPhase q (res u) i)]
    simp only [originalUnitPhase,res,MeasurableEquiv.piCongrLeft_apply_apply,reindexWord,Equiv.coe_fn_mk]
  change univ.inf' univ_nonempty F = univ.inf' univ_nonempty G
  have hFG : F = G ∘ (reindexWord e) := funext he
  rw [hFG]
  exact (Finset.inf'_comp_eq_map (f := (reindexWord e).toEmbedding) G univ_nonempty).trans (by simp)

/-- The law of the first minimum is independent of how active primes are
indexed. The arbitrary test function includes both the mean and scaled mean. -/
theorem originalFirst_integral_reindex (e : J ≃ I)
    [Nonempty (NonzeroWord I k)] [Nonempty (NonzeroWord J k)]
    (q : I → ℕ) (f : ℝ → ℝ) :
    (∫ u, f (originalFirst (k := k) q u) ∂Measure.pi (fun i => uniformUnitMeasure (q i))) =
    ∫ u, f (originalFirst (k := k) (fun j => q (e j)) u) ∂Measure.pi (fun j => uniformUnitMeasure (q (e j))) := by
  letI (i : I) : IsFiniteMeasure (uniformUnitMeasure (q i)) := uniformUnitMeasure_isFinite _
  let res := MeasurableEquiv.piCongrLeft (fun i => ↥(unitResidues (q i))) e
  have hp := measurePreserving_piCongrLeft (fun i => uniformUnitMeasure (q i)) e
  have ih := hp.integral_comp res.measurableEmbedding (fun u => f (originalFirst (k := k) q u))
  rw [← ih]
  exact integral_congr_ae (ae_of_all _ fun u => congrArg f (originalFirst_reindex e q u))

/-- Canonical specialization from the finite active prime set to the Fintype-cardinal model. -/
theorem originalFirst_integral_equivFin [Nonempty (NonzeroWord I k)] (q : I → ℕ) (f : ℝ → ℝ) :
    let e := (Fintype.equivFin I).symm
    letI : Nonempty (NonzeroWord (Fin (Fintype.card I)) k) := Nonempty.map (reindexWord e) inferInstance
    (∫ u, f (originalFirst (k := k) q u) ∂Measure.pi (fun i => uniformUnitMeasure (q i))) =
    ∫ u, f (originalFirst (k := k) (fun j => q (e j)) u) ∂Measure.pi (fun j => uniformUnitMeasure (q (e j))) := by
  letI : Nonempty (NonzeroWord (Fin (Fintype.card I)) k) :=
    Nonempty.map (reindexWord (Fintype.equivFin I).symm) (inferInstance : Nonempty (NonzeroWord I k))
  exact originalFirst_integral_reindex (Fintype.equivFin I).symm q f


omit [Fintype I] in
/-- On a nonempty index type the constant-one word is available for k≥2. -/
theorem nonempty_word_of_two_le [Nonempty I] (hk : 2 ≤ k) : Nonempty (NonzeroWord I k) := by
  refine ⟨⟨fun _ => ⟨1,hk⟩,?_⟩⟩
  intro he
  have hh := congrArg (fun b : I → Fin k => (b (Classical.arbitrary I)).val) he
  change (1:ℕ) = 0 at hh
  omega

/-- The natural-valued labels used by the shell estimate, obtained by
forgetting the bounds on nonzero digit words. -/
def activeWordLabels (I : Type*) [Fintype I] (k : ℕ) [NeZero k] : Finset (I → ℕ) := by
  classical
  exact univ.image (fun b : NonzeroWord I k => fun i => (b.val i).val)

theorem activeWordLabels_nonempty [Nonempty (NonzeroWord I k)] : (activeWordLabels I k).Nonempty := by
  classical
  exact univ_nonempty.image _

theorem activeWordLabels_lt {b : I → ℕ} (hb : b ∈ activeWordLabels I k) (i : I) : b i < k := by
  classical
  obtain ⟨w,_,rfl⟩ := mem_image.mp hb
  exact (w.val i).isLt

theorem firstPhase_eq_originalFirst [DecidableEq I] [Nonempty (NonzeroWord I k)]
    (q : I → ℕ) (u : ∀ i, ↥(unitResidues (q i))) :
    UpperShell.firstPhase q u (activeWordLabels I k) activeWordLabels_nonempty = originalFirst q u (k := k) := by
  classical
  unfold UpperShell.firstPhase activeWordLabels originalFirst
  simp only [min'_eq_inf', inf'_image, Function.comp_apply, id_eq]
  rfl

/-- The shell minimum bounded directly by the original first minimum on active primes. -/
theorem shellMean_le_originalFirst {s : ℕ} (hk : 0 < k) (hs : 0 < s)
    [Nonempty (NonzeroWord ↥(UpperShell.activeBlocks k s) k)] :
    UpperShell.shellMean k s ≤ ∫ u, originalFirst (k := k) (fun i : ↥(UpperShell.activeBlocks k s) =>
      UpperShell.primeBlock s i) u ∂Measure.pi (fun i : ↥(UpperShell.activeBlocks k s) =>
        uniformUnitMeasure (UpperShell.primeBlock s i)) := by
  classical
  exact (UpperShell.shellMean_prime_active_integral hk hs
    (activeWordLabels ↥(UpperShell.activeBlocks k s) k) activeWordLabels_nonempty
    (fun _ hb i => activeWordLabels_lt hb i)).trans_eq
    (integral_congr_ae (ae_of_all _ fun u => firstPhase_eq_originalFirst _ u))

/-- Direct comparison with the canonically enumerated active prime powers
appearing as the inputs of the Fin m fourth-moment bound. -/
theorem shellMean_le_first_equivFin {s : ℕ} (hk : 0 < k) (hs : 0 < s)
    [Nonempty (NonzeroWord ↥(UpperShell.activeBlocks k s) k)] :
    let T := ↥(UpperShell.activeBlocks k s)
    let e := (Fintype.equivFin T).symm
    letI : Nonempty (NonzeroWord (Fin (Fintype.card T)) k) := Nonempty.map (reindexWord e)
      (inferInstance : Nonempty (NonzeroWord T k))
    let q (j : Fin (Fintype.card T)) := UpperShell.primeBlock s (e j)
    UpperShell.shellMean k s ≤ ∫ u, originalFirst (k := k) q u ∂Measure.pi (fun j => uniformUnitMeasure (q j)) := by
  exact (shellMean_le_originalFirst hk hs).trans_eq (originalFirst_integral_equivFin
    (k := k) (fun i : ↥(UpperShell.activeBlocks k s) => UpperShell.primeBlock s i) id)

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.originalFirst_reindex
#print axioms Erdos394.CRTFourthMoment.originalFirst_integral_reindex
#print axioms Erdos394.CRTFourthMoment.originalFirst_integral_equivFin
#print axioms Erdos394.CRTFourthMoment.shellMean_le_originalFirst
#print axioms Erdos394.CRTFourthMoment.shellMean_le_first_equivFin

import OpenTransfer
import ShiftDefs

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment

noncomputable def shiftOriginalCount {k m : ℕ} [NeZero k] (A : ShiftAlphabet k)
    (q : Fin m → ℕ) (h : ℝ) (u : ∀ i, ↥(unitResidues (q i))) : ℝ :=
  ∑ d : NonzeroWord (Fin m) k, (openInterval h).indicator (fun _ => (1:ℝ))
    (∑ i, A.digit (d.val i) • originalUnitPhase q u i)

noncomputable def shiftGroupOutside {k j m : ℕ} [NeZero k] (A : ShiftAlphabet k)
    (w : Fin m → DigitColumn k j) (S : Finset (DigitColumn k j)) (q : Fin m → ℕ)
    (σ : Fin 4 → Fin j)
    (u : ∀ i : groupFiber (selectedWordGroup w S) none, ↥(unitResidues (q i.val))) (a : Fin 4) : UnitAddCircle :=
  ∑ i, A.digit (w i.val (σ a)) • originalUnitPhase (fun t : groupFiber (selectedWordGroup w S) none => q t.val) u i

noncomputable def shiftGroupedColumnCorr {k j m : ℕ} [NeZero k] (A : ShiftAlphabet k)
    (q : Fin m → ℕ) (h : ℝ) (σ : Fin 4 → Fin j) (w : Fin m → DigitColumn k j)
    (S : Finset (DigitColumn k j)) : ℝ :=
  let g := selectedWordGroup w S
  let F := (openInterval h).indicator (fun _ => (1 : ℝ))
  ∫ z, ∏ a, (F (groupedRow g q (fun i => A.digit (w i (σ a))) (fun v => A.digit (v.val (σ a))) z) - h)
    ∂(Measure.pi (fun i : groupFiber g none => uniformUnitMeasure (q i.val))).prod
      (Measure.pi fun j => unitPhaseMeasure (fiberModulus g q j))

noncomputable def shiftHaarColumnCorr {k j m : ℕ} [NeZero k] (A : ShiftAlphabet k)
    (q : Fin m → ℕ) (h : ℝ) (σ : Fin 4 → Fin j) (w : Fin m → DigitColumn k j)
    (S : Finset (DigitColumn k j)) : ℝ :=
  ∫ u, (∫ y, openRowProduct (fun a (v : ↥S) => A.digit (v.val (σ a))) (shiftGroupOutside A w S q σ u) h y)
    ∂Measure.pi (fun i : groupFiber (selectedWordGroup w S) none => uniformUnitMeasure (q i.val))


/-- Exact fourth-moment expansion for the actual alphabet values, after the
original independent CRT coordinates are grouped by the selected letters. -/
theorem shift_original_fourth_by_distinct_columns {k m : ℕ} [NeZero k] (A : ShiftAlphabet k)
    (q : Fin m → ℕ) (hq : ∀ i, 0 < q i) (hp : Pairwise fun i j => (q i).Coprime (q j)) (h : ℝ)
    (S : (j : ℕ) → (Fin m → DigitColumn k j) → Finset (DigitColumn k j)) :
    (∫ u, (shiftOriginalCount A q h u - ((k^m-1 : ℕ):ℝ)*h)^4
      ∂Measure.pi (fun i => uniformUnitMeasure (q i))) =
    ∑ j ∈ Icc 1 4, (∑ σ : Occurrences j, ∑ w : ValidColumnWords k j m,
      shiftGroupedColumnCorr A q h σ.val w.val (S j w.val)) / (j.factorial : ℝ) := by
  classical
  letI (i : Fin m) : IsFiniteMeasure (uniformUnitMeasure (q i)) := uniformUnitMeasure_isFinite _
  let F := (((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h).indicator (fun _ => (1 : ℝ))
  let T (b : NonzeroWord (Fin m) k) (u : ∀ i, ↥(unitResidues (q i))) :=
    F (∑ i, A.digit (b.val i) • originalUnitPhase q u i)
  have hs (u) : (∑ b, T b u) - ((k^m-1 : ℕ) : ℝ) * h = ∑ b, (T b u - h) := by
    simp [sum_sub_distrib,card_nonzeroWord]
  change (∫ u, ((∑ b, T b u) - ((k^m-1 : ℕ) : ℝ)*h)^4 ∂_) = _
  simp_rw [hs,fourthPower_sum]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  rw [sum_four_nonzero_by_columns]
  apply sum_congr rfl
  intro j _
  congr 1
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro w _
  exact original_joint_eq_grouped (selectedWordGroup w.val (S j w.val)) q hq hp
    (fun a i => A.digit (w.val i (σ.val a))) (fun a v => A.digit (v.val (σ.val a)))
    (fun a v i => congrArg (fun b : DigitColumn k j => A.digit (b (σ.val a)))
      (selectedWordGroup_digit w.val (S j w.val) v i))
    (fun _ => F) (fun _ => measurable_const.indicator (measurableSet_projected_Ioo h)) h


end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.shift_original_fourth_by_distinct_columns

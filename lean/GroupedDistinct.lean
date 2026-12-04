import TupleLabeling
import OriginalGrouped
import StrictRankSum

open Finset MeasureTheory
open scoped BigOperators
namespace Erdos394.CRTFourthMoment

abbrev Occurrences (j : ℕ) := {σ : Fin 4 → Fin j // Function.Surjective σ}

/-- Column words representing j distinct, nonzero rows of the original count. -/
abbrev ValidColumnWords (k j m : ℕ) [NeZero k] := {w : Fin m → DigitColumn k j //
  (∀ i, (fun c => w c i) ≠ (0 : Fin m → Fin k)) ∧ Function.Injective (fun i c => w c i)}

def validRow {k j m : ℕ} [NeZero k] (w : ValidColumnWords k j m) (i : Fin j) : NonzeroWord (Fin m) k :=
  ⟨fun c => w.val c i,w.property.1 i⟩

/-- Transposition of a rectangular digit array, keeping its distinct nonzero
row tests and the four-to-j occurrence assignment. -/
def labelingColumnEquiv (k j m : ℕ) [NeZero k] :
    Labeling (NonzeroWord (Fin m) k) j ≃ Occurrences j × ValidColumnWords k j m where
  toFun p := (⟨p.val.1,p.property.1⟩, ⟨fun c i => (p.val.2 i).val c,
    fun i => (p.val.2 i).property,fun _ _ he => p.property.2 (Subtype.ext he)⟩)
  invFun p := ⟨(p.1.val, validRow p.2),p.1.property,fun _ _ he =>
    p.2.property.2 (congrArg Subtype.val he)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact decomposition of any weighted sum over all original quadruples of
nonzero k-ary words into valid j-row column words and surjective occurrences. -/
theorem sum_four_nonzero_by_columns (k m : ℕ) [NeZero k] (F : (Fin 4 → NonzeroWord (Fin m) k) → ℝ) :
    (∑ t, F t) = ∑ j ∈ Icc 1 4, (∑ σ : Occurrences j, ∑ w : ValidColumnWords k j m,
      F (fun a => validRow w (σ.val a))) / (j.factorial : ℝ) := by
  classical
  rw [ordered_four_sum_by_distinct]
  apply sum_congr rfl
  intro j _
  congr 1
  exact (Fintype.sum_equiv (labelingColumnEquiv k j m) _ (fun p => F (fun a => validRow p.2 (p.1.val a)))
    (fun _ => rfl)).trans (Fintype.sum_prod_type _)

def selectedWordGroup {k j m : ℕ} (w : Fin m → DigitColumn k j) (S : Finset (DigitColumn k j))
    (c : Fin m) : Option ↥S := if hc : w c ∈ S then some ⟨w c,hc⟩ else none

theorem selectedWordGroup_digit {k j m : ℕ} (w : Fin m → DigitColumn k j)
    (S : Finset (DigitColumn k j)) (v : ↥S) (i : groupFiber (selectedWordGroup w S) (some v)) :
    w i.val = v.val := by
  have hi := i.property
  unfold selectedWordGroup at hi
  split at hi
  · exact congrArg Subtype.val (Option.some.inj hi)
  · contradiction

/-- Actual correlation in grouped prime-power coordinates for the open
interval, after transposing the j distinct rows to a column word. -/
noncomputable def groupedColumnCorr {k j m : ℕ} (q : Fin m → ℕ) (h : ℝ)
    (σ : Fin 4 → Fin j) (w : Fin m → DigitColumn k j) (S : Finset (DigitColumn k j)) : ℝ :=
  let g := selectedWordGroup w S
  let F := (((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h).indicator (fun _ => (1 : ℝ))
  ∫ z, ∏ a, (F (groupedRow g q (fun i => (w i (σ a)).val) (fun v => (v.val (σ a)).val) z) - h)
    ∂(Measure.pi (fun i : groupFiber g none => uniformUnitMeasure (q i.val))).prod
      (Measure.pi fun v => unitPhaseMeasure (fiberModulus g q v))

set_option maxHeartbeats 1500000 in
/-- The actual N of the manuscript and its Lh centering, split into its four
distinct-row strata. Each array is grouped by its j-row columns, so the
frequency cutoff uses k^j column patterns regardless of repeated occurrences.
No assumptions about correlation magnitudes or class sizes appear. -/
theorem original_fourth_by_distinct_columns (k m : ℕ) [NeZero k]
    (q : Fin m → ℕ) (hq : ∀ i, 0 < q i) (hp : Pairwise fun i j => (q i).Coprime (q j))
    (h : ℝ) (S : (j : ℕ) → (Fin m → DigitColumn k j) → Finset (DigitColumn k j)) :
    let L := k^m-1
    let F := (((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h).indicator (fun _ => (1 : ℝ))
    (∫ u, ((∑ b : NonzeroWord (Fin m) k, F (∑ i, (b.val i).val • originalUnitPhase q u i)) - (L : ℝ)*h)^4
      ∂Measure.pi (fun i => uniformUnitMeasure (q i))) =
    ∑ j ∈ Icc 1 4, (∑ σ : Occurrences j, ∑ w : ValidColumnWords k j m,
      groupedColumnCorr q h σ.val w.val (S j w.val)) / (j.factorial : ℝ) := by
  classical
  letI (i : Fin m) : IsFiniteMeasure (uniformUnitMeasure (q i)) := uniformUnitMeasure_isFinite _
  let F := (((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h).indicator (fun _ => (1 : ℝ))
  let T (b : NonzeroWord (Fin m) k) (u : ∀ i, ↥(unitResidues (q i))) :=
    F (∑ i, (b.val i).val • originalUnitPhase q u i)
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
    (fun a i => (w.val i (σ.val a)).val) (fun a v => (v.val (σ.val a)).val)
    (fun a v i => congrArg (fun b : DigitColumn k j => (b (σ.val a)).val)
      (selectedWordGroup_digit w.val (S j w.val) v i))
    (fun _ => F) (fun _ => measurable_const.indicator (measurableSet_projected_Ioo h)) h

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.labelingColumnEquiv
#print axioms Erdos394.CRTFourthMoment.sum_four_nonzero_by_columns
#print axioms Erdos394.CRTFourthMoment.original_fourth_by_distinct_columns

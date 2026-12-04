import CRTUnitQuantileProducts
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar row projections for the CRT phase model

An integer matrix with surjective real lift sends product Haar to product Haar.
The one-row case supplies the Haar hypothesis for interval tests.
-/

open Finset MeasureTheory
open scoped BigOperators ENNReal Nat

namespace Erdos394.CRTFourthMoment

section MatrixProjection
variable {ι κ : Type*} [Fintype ι]

/-- The integer-matrix action on a finite product of circles. -/
noncomputable def circleMatrix (A : κ → ι → ℤ) : (ι → UnitAddCircle) →+ (κ → UnitAddCircle) where
  toFun x j := ∑ i, A j i • x i
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp only [Pi.add_apply, zsmul_add, sum_add_distrib]

theorem circleMatrix_continuous (A : κ → ι → ℤ) : Continuous (circleMatrix A) := by
  refine continuous_pi fun j => continuous_finset_sum _ fun i _ => ?_
  exact (continuous_const_smul (A j i)).comp (continuous_apply i)

/-- A surjective real lift of the same matrix proves torus surjectivity. -/
theorem circleMatrix_surjective (A : κ → ι → ℤ)
    (hA : Function.Surjective (fun (x : ι → ℝ) j => ∑ i, (A j i : ℝ) * x i)) :
    Function.Surjective (circleMatrix A) := by
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  intro y
  have hlift (j : κ) : ∃ x : ℝ, π x = y j :=
    QuotientAddGroup.mk'_surjective _ (y j)
  choose z hz using hlift
  obtain ⟨x, hx⟩ := hA z
  refine ⟨fun i => π (x i), ?_⟩
  funext j
  change (∑ i, A j i • π (x i)) = y j
  calc
    _ = π (∑ i, (A j i : ℝ) * x i) := by
      rw [map_sum]
      simp only [← zsmul_eq_mul, map_zsmul]
    _ = y j := by
      have hsum : (∑ i, (A j i : ℝ) * x i) = z j := congrFun hx j
      rw [hsum, hz]

/-- Independent projections give exactly product Haar when the real lift is onto. -/
theorem circleMatrix_preserves_haar [Fintype κ] (A : κ → ι → ℤ)
    (hA : Function.Surjective (fun (x : ι → ℝ) j => ∑ i, (A j i : ℝ) * x i)) :
    MeasurePreserving (circleMatrix A)
      (Measure.pi (fun _ : ι => (volume : Measure UnitAddCircle)))
      (Measure.pi (fun _ : κ => (volume : Measure UnitAddCircle))) := by
  apply AddMonoidHom.measurePreserving (circleMatrix_continuous A) (circleMatrix_surjective A hA)
  simp only [Measure.pi_univ, UnitAddCircle.measure_univ, Finset.prod_const_one]

/-- Fixing any outside phases adds an arbitrary offset and keeps the joint Haar law. -/
theorem unitQuantile_matrix_haar_preserves [Fintype κ] (Q : ι → ℕ)
    (hQ : ∀ i, 1 < Q i) (A : κ → ι → ℤ)
    (hA : Function.Surjective (fun (x : ι → ℝ) j => ∑ i, (A j i : ℝ) * x i))
    (offset : κ → UnitAddCircle) :
    MeasurePreserving (fun u : ι → ℝ => circleMatrix A (fun i => (u i : UnitAddCircle)) + offset)
      (Measure.pi (fun _ : ι => uniformQuantileMeasure))
      (Measure.pi (fun _ : κ => (volume : Measure UnitAddCircle))) :=
  (measurePreserving_add_right _ offset).comp
    ((circleMatrix_preserves_haar A hA).comp (unitQuantile_product_coupling Q hQ).1)

end MatrixProjection

section Rows
variable {ι : Type*} [Fintype ι]

private noncomputable def circleRowHom (digit : ι → ℕ) : (ι → UnitAddCircle) →+ UnitAddCircle where
  toFun x := ∑ i, digit i • x i
  map_zero' := by simp
  map_add' x y := by simp [nsmul_add, sum_add_distrib]

/-- Any nonconstant integer-digit row, after a fixed offset, has Haar law. -/
theorem circleRow_preserves_haar (digit : ι → ℕ) (h : ∃ i, digit i ≠ 0)
    (offset : UnitAddCircle) :
    MeasurePreserving (fun x : ι → UnitAddCircle => (∑ i, digit i • x i) + offset)
      (Measure.pi (fun _ : ι => (volume : Measure UnitAddCircle))) volume := by
  classical
  have hcont : Continuous (circleRowHom digit) :=
    continuous_finset_sum _ fun i _ =>
      (continuous_const_smul (digit i)).comp (continuous_apply i)
  obtain ⟨j, hj⟩ := h
  have hsurj : Function.Surjective (circleRowHom digit) := by
    intro y
    let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective _ y
    have hcast : (digit j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    refine ⟨fun i => if i = j then π (z / digit j) else 0, ?_⟩
    change (∑ i, digit i • (if i = j then π (z / digit j) else 0)) = y
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, ← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hcast]
      exact hz
    · intro i _ hi
      simp [hi]
    · simp
  have hp : MeasurePreserving (circleRowHom digit)
      (Measure.pi (fun _ : ι => (volume : Measure UnitAddCircle))) volume := by
    apply AddMonoidHom.measurePreserving hcont hsurj
    simp only [Measure.pi_univ, UnitAddCircle.measure_univ, Finset.prod_const_one]
  exact (measurePreserving_add_right volume offset).comp hp

/-- Replacement by continuous phases changes an interval test in a nonzero row
with probability at most four times the weighted sum of the phase errors. -/
theorem unitQuantile_row_arc_disagreement_le (Q : ι → ℕ) (hQ : ∀ i, 1 < Q i)
    (digit : ι → ℕ) (hDigit : ∃ i, digit i ≠ 0) (offset : UnitAddCircle) (a b : ℝ) :
    (Measure.pi (fun _ : ι => uniformQuantileMeasure)) {u |
      ¬ (((∑ i, digit i • (u i : UnitAddCircle)) + offset) ∈ circleArc a b ↔
        ((∑ i, digit i • (unitQuantile (Q i) (by have := hQ i; omega) (u i) :
          UnitAddCircle)) + offset) ∈ circleArc a b)} ≤
      ENNReal.ofReal (4 * ∑ i, (digit i : ℝ) * unitPhaseError (Q i)) := by
  apply circleArc_disagreement_measure_le
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
      (by unfold unitPhaseError; positivity)
  · exact (circleRow_preserves_haar digit hDigit offset).comp
      (unitQuantile_product_coupling Q hQ).1
  · exact unitQuantile_row_dist_le Q hQ digit offset


/-- A bound for all row tests, including rows whose selected digit weights
are all zero. Those rows agree pointwise and contribute zero to the error. -/
theorem unitQuantile_rows_arc_disagreement_le {κ : Type*} [Fintype κ] (Q : ι → ℕ)
    (hQ : ∀ i, 1 < Q i) (digit : κ → ι → ℕ) (offset : κ → UnitAddCircle) (a b : κ → ℝ) :
    let reference (j : κ) (u : ι → ℝ) := (∑ i, digit j i • (u i : UnitAddCircle)) + offset j
    let discrete (j : κ) (u : ι → ℝ) :=
      (∑ i, digit j i • (unitQuantile (Q i) (by have := hQ i; omega) (u i) :
        UnitAddCircle)) + offset j
    (Measure.pi (fun _ : ι => uniformQuantileMeasure)) {u | ∃ j,
      ¬ (reference j u ∈ circleArc (a j) (b j) ↔ discrete j u ∈ circleArc (a j) (b j))} ≤
      ∑ j, ENNReal.ofReal (4 * ∑ i, (digit j i : ℝ) * unitPhaseError (Q i)) := by
  classical
  dsimp only
  rw [Set.setOf_exists]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro j _
  by_cases hDigit : ∃ i, digit j i ≠ 0
  · exact unitQuantile_row_arc_disagreement_le Q hQ (digit j) hDigit (offset j) (a j) (b j)
  · have hz (i : ι) : digit j i = 0 := by
      by_contra hn
      exact hDigit ⟨i, hn⟩
    simp only [hz, zero_nsmul, sum_const_zero, zero_add, iff_self, not_true_eq_false,
      Set.setOf_false, measure_empty, zero_le]

/-- Check that the family-level estimate accepts a mix of zero and nonzero rows. -/
example (a b : Fin 2 → ℝ) :
    let digit (j : Fin 2) (_ : Fin 1) := j.val
    let Q (_ : Fin 1) := 12
    let reference (j : Fin 2) (u : Fin 1 → ℝ) :=
      (∑ i, digit j i • (u i : UnitAddCircle)) + 0
    let discrete (j : Fin 2) (u : Fin 1 → ℝ) :=
      (∑ i, digit j i • (unitQuantile (Q i) (by change 0 < (12 : ℕ); decide) (u i) : UnitAddCircle)) + 0
    (Measure.pi (fun _ : Fin 1 => uniformQuantileMeasure)) {u | ∃ j,
      ¬ (reference j u ∈ circleArc (a j) (b j) ↔ discrete j u ∈ circleArc (a j) (b j))} ≤
      ∑ j : Fin 2, ENNReal.ofReal (4 * ∑ i : Fin 1, (digit j i : ℝ) * unitPhaseError (Q i)) :=
  unitQuantile_rows_arc_disagreement_le _ (fun _ => by decide) _ (fun _ => 0) a b

end Rows

/-- Explicit adjustable bound for the factorial decay. A cutoff m permits
any fixed geometric rate by taking m sufficiently large. -/
theorem unitPhaseError_le_factorial_tail (Q m : ℕ) (hQ : 0 < Q)
    (hm : m ≤ Q.primeFactors.card) :
    unitPhaseError Q ≤
      (2 * (2 : ℝ) ^ m / (m ! : ℝ)) *
        (2 / ((m : ℝ) + 1)) ^ (Q.primeFactors.card - m) := by
  let t := Q.primeFactors.card
  have hnum : (2 : ℝ) ^ t + 1 ≤ 2 * 2 ^ t := by
    have hpow : 1 ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    linarith
  have hdecomp : m + (t - m) = t := by omega
  have hfact : (m ! : ℝ) * ((m : ℝ) + 1) ^ (t - m) ≤ (t ! : ℝ) := by
    exact_mod_cast (show m ! * (m + 1) ^ (t - m) ≤ Nat.factorial t from by
      simpa only [hdecomp] using
        (Nat.factorial_mul_pow_le_factorial (m := m) (n := t - m)))
  change unitPhaseError Q ≤ (2 * (2 : ℝ) ^ m / (m ! : ℝ)) *
    (2 / ((m : ℝ) + 1)) ^ (t - m)
  calc
    unitPhaseError Q ≤ ((2 : ℝ) ^ t + 1) / (t ! : ℝ) :=
      unitPhaseError_le_factorial Q hQ
    _ ≤ (2 * (2 : ℝ) ^ t) / (t ! : ℝ) := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (2 * (2 : ℝ) ^ t) / ((m ! : ℝ) * ((m : ℝ) + 1) ^ (t - m)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfact
    _ = _ := by
      have hpow : (2 : ℝ) ^ t = 2 ^ m * 2 ^ (t - m) := by
        rw [← pow_add, hdecomp]
      rw [hpow, div_pow, div_mul_div_comm]
      ring

end Erdos394.CRTFourthMoment

#print axioms Erdos394.CRTFourthMoment.circleMatrix_preserves_haar
#print axioms Erdos394.CRTFourthMoment.unitQuantile_matrix_haar_preserves
#print axioms Erdos394.CRTFourthMoment.circleRow_preserves_haar
#print axioms Erdos394.CRTFourthMoment.unitQuantile_row_arc_disagreement_le
#print axioms Erdos394.CRTFourthMoment.unitQuantile_rows_arc_disagreement_le
#print axioms Erdos394.CRTFourthMoment.unitPhaseError_le_factorial_tail

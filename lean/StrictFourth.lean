import CRTFourthMoment
import CRTUnitQuantileRows
import Mathlib.MeasureTheory.Integral.Pi

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment

/-- Drop the factors outside an injectively indexed subproduct when their
absolute values are at most one. -/
private theorem prod_abs_le_selected {K P : Type*} [Fintype K] [Fintype P]
    (f : K → ℝ) (p : P ↪ K) (hf : ∀ k, |f k| ≤ 1) :
    |∏ k, f k| ≤ ∏ i, |f (p i)| := by
  classical
  rw [abs_prod, ← Finset.prod_map (univ : Finset P) p (fun k => |f k|)]
  have hc : (∏ k ∈ univ \ (univ.map p), |f k|) ≤ 1 :=
    prod_le_one (fun _ _ => abs_nonneg _) (fun k _ => hf k)
  rw [← Finset.prod_sdiff (f := fun k => |f k|) (subset_univ (univ.map p))]
  exact (mul_le_mul_of_nonneg_right hc (prod_nonneg fun _ _ => abs_nonneg _)).trans_eq (one_mul _)

/-- Under the actual integer matrix action on independent Haar phases,
r pivot factors suffice to bound the absolute integral of the whole tuple.
Offsets may depend on the occurrence and the occurrence map may repeat rows. -/
theorem pivot_product_haar_bound {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    (A : I → J → ℤ) (row : K → I) (hsur : Function.Surjective row)
    (off : K → UnitAddCircle) (f : K → UnitAddCircle → ℝ) (hm : ∀ k, Measurable (f k))
    (hf : ∀ k x, |f k x| ≤ 1) {u : ℝ} (hL : ∀ k, (∫ x, |f k x|) ≤ u) :
    let M : Matrix I J ℝ := fun i j => A i j
    |∫ y : J → UnitAddCircle, ∏ k, f k (circleMatrix A y (row k) + off k)| ≤
      u ^ Module.finrank ℝ (LinearMap.range M.mulVecLin) := by
  classical
  let M : Matrix I J ℝ := fun i j => A i j
  let W := LinearMap.range M.mulVecLin
  obtain ⟨S, hS, hbij⟩ := exists_pivot_coordinates W
  let rep (s : S) := (hsur s.val).choose
  have hrep (s : S) : row (rep s) = s.val := (hsur s.val).choose_spec
  let pick : S ↪ K := ⟨rep,fun s t he => Subtype.ext <| (hrep s).symm.trans ((congrArg row he).trans (hrep t))⟩
  let Ap (s : S) := A s.val
  have hreal : Function.Surjective (fun (x : J → ℝ) (s : S) => ∑ j, (Ap s j : ℝ) * x j) := by
    intro y
    obtain ⟨v,hv⟩ := hbij.2 y
    obtain ⟨x,hx⟩ := v.property
    exact ⟨x,funext fun s => (congrFun hx s.val).trans (congrFun hv s)⟩
  let F (x : S → UnitAddCircle) := ∏ s, |f (rep s) (x s + off (rep s))|
  have hF : Measurable F := Finset.measurable_prod _ fun s _ =>
    (continuous_abs.measurable.comp ((hm (rep s)).comp ((measurable_pi_apply s).add measurable_const)))
  have hp : MeasurePreserving (circleMatrix Ap) volume volume := by
    simpa only [MeasureTheory.volume_pi] using circleMatrix_preserves_haar Ap hreal
  have hpF : Measurable (fun y => F (circleMatrix Ap y)) := hF.comp hp.measurable
  have hi : Integrable (fun y => F (circleMatrix Ap y)) := by
    apply (integrable_const (1 : ℝ)).mono' hpF.aestronglyMeasurable
    apply ae_of_all
    intro y
    change |(∏ s, |f (rep s) (circleMatrix Ap y s + off (rep s))|)| ≤ 1
    rw [abs_of_nonneg (prod_nonneg fun _ _ => abs_nonneg _)]
    apply prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hf _ _)
  refine abs_integral_le_integral_abs.trans <| (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi ?_).trans ?_
  · apply ae_of_all
    intro y
    have he (s : S) : circleMatrix A y (row (pick s)) = circleMatrix Ap y s := by
      change circleMatrix A y (row (rep s)) = _
      rw [hrep]
      rfl
    exact (prod_abs_le_selected (fun k => f k (circleMatrix A y (row k) + off k)) pick
      (fun k => hf k _)).trans_eq (prod_congr rfl fun s _ => by rw [he]; rfl)
  · rw [← integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable,hp.map_eq]
    change (∫ x : S → UnitAddCircle, ∏ s, |f (rep s) (x s + off (rep s))|) ≤ _
    rw [integral_fintype_prod_eq_prod S (fun s z => |f (rep s) (z + off (rep s))|)]
    calc
      _ ≤ ∏ _s : S, u := by
        apply prod_le_prod (fun _ _ => integral_nonneg fun _ => abs_nonneg _)
        intro s _
        rw [integral_add_right_eq_self (fun z => |f (rep s) z|)]
        exact hL _
      _ = _ := by simp [← hS, M, W]

/-- L¹ bound for the centered indicator of a measurable circle interval
(or any measurable test of Haar mass h). -/
theorem centered_indicator_l1_le (B : Set UnitAddCircle) (hB : MeasurableSet B) {h : ℝ}
    (hh : 0 ≤ h) (hmass : volume.real B ≤ h) :
    (∫ x, |B.indicator (fun _ => (1 : ℝ)) x - h|) ≤ 2*h := by
  classical
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hI := (integrable_const (1 : ℝ) (μ := (volume : Measure UnitAddCircle))).indicator hB
  calc
    _ ≤ ∫ x, (B.indicator (fun _ => (1 : ℝ)) x + h) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hI.add (integrable_const h))
      apply ae_of_all
      intro x
      have hb : 0 ≤ B.indicator (fun _ => (1 : ℝ)) x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hb, abs_of_nonneg hh]; rfl)
    _ ≤ _ := by rw [integral_add hI (integrable_const h), integral_indicator_const _ hB, integral_const]; simp; linarith

/-- Centered Haar correlation in every rank-r class, hence in particular for
each strict class. The proof chooses r independent coordinates only once. -/
theorem strict_fourth_matrix_haar {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : I → J → ℤ) (row : Fin 4 → I) (hsur : Function.Surjective row)
    (off : Fin 4 → UnitAddCircle) (B : Fin 4 → Set UnitAddCircle)
    (hB : ∀ k, MeasurableSet (B k)) {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1)
    (hmass : ∀ k, volume.real (B k) ≤ h) :
    let M : Matrix I J ℝ := fun i j => A i j
    |∫ y : J → UnitAddCircle, ∏ k, ((B k).indicator (fun _ => (1 : ℝ))
      (circleMatrix A y (row k) + off k) - h)| ≤
      (2*h) ^ Module.finrank ℝ (LinearMap.range M.mulVecLin) := by
  classical
  apply pivot_product_haar_bound A row hsur off (fun k z => (B k).indicator (fun _ => (1 : ℝ)) z - h)
    (fun k => (measurable_const.indicator (hB k)).sub measurable_const) _ (fun k => centered_indicator_l1_le _ (hB k) hh (hmass k))
  intro k x
  change |(B k).indicator (fun _ => (1 : ℝ)) x - h| ≤ 1
  by_cases hx : x ∈ B k
  · rw [Set.indicator_of_mem hx,abs_le]; constructor <;> linarith
  · rw [Set.indicator_of_not_mem hx,zero_sub,abs_neg,abs_of_nonneg hh]; exact h1

end Erdos394.CRTFourthMoment

#print axioms Erdos394.CRTFourthMoment.pivot_product_haar_bound
#print axioms Erdos394.CRTFourthMoment.centered_indicator_l1_le
#print axioms Erdos394.CRTFourthMoment.strict_fourth_matrix_haar

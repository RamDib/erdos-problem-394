import Prop2FractionalMoments
import Prop2Bonferroni
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Final analytic reductions for Proposition 2. The exact lower window is
closed on the right: equality at a grid atom is treated without changing a
discrete probability. The geometric input for the exponential limit is
convergence of each binomial moment of this uncentered count. -/
open Finset Filter Topology MeasureTheory Set
namespace Erdos394.CRTFourthMoment
noncomputable section

/-- The number of the L positive representatives in (0,x/L]. -/
def scaledClosedCount {k m : ℕ} [NeZero k] (q : Fin m → ℕ)
    (u : ∀ i, ↥(unitResidues (q i))) (x : ℝ) : ℕ := by
  classical
  exact (univ.filter fun b : NonzeroWord (Fin m) k =>
    ((k^m-1:ℕ):ℝ) * (AddCircle.equivIoc (1:ℝ) 0
      (∑ i, (b.val i).val • originalUnitPhase q u i)).val ≤ x).card

theorem scaledClosedCount_eq_zero {k m : ℕ} [NeZero k]
    [Nonempty (NonzeroWord (Fin m) k)] (q : Fin m → ℕ)
    (u : ∀ i, ↥(unitResidues (q i))) (x : ℝ) :
    scaledClosedCount (k:=k) q u x = 0 ↔ x < ((k^m-1:ℕ):ℝ) * originalFirst (k:=k) q u := by
  classical
  let f (b : NonzeroWord (Fin m) k) :=
    (AddCircle.equivIoc (1:ℝ) 0 (∑ i, (b.val i).val • originalUnitPhase q u i)).val
  have hf : originalFirst (k:=k) q u = univ.inf' univ_nonempty f := by
    unfold originalFirst
    congr 2
    exact Subsingleton.elim _ _
  let L : ℝ := ((k^m-1:ℕ):ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hn : scaledClosedCount (k:=k) q u x = 0 ↔ ∀ b, x < L * f b := by
    unfold scaledClosedCount
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    simp [f,L]
  rw [hn,hf]
  constructor
  · intro h
    obtain ⟨b,_,hb⟩ := exists_mem_eq_inf' univ_nonempty f
    rw [hb]
    exact h b
  · intro h b
    exact h.trans_le (mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ b)) hL)

/-- An exponential survival limit plus the *proved* uniform arithmetic tail
gives convergence of the true normalized expectation. The finite probability
spaces, dimension and prime powers may all vary with the index. -/
theorem exp_survival_implies_mean_one {Ω : ℕ → Type*}
    [∀ i, Finite (Ω i)] [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] (Y : ∀ i, Ω i → ℝ)
    (hY : ∀ i ω, 0 ≤ Y i ω) {s C : ℝ} (hs : 0 < s)
    (hT : ∀ i, ∀ x : ℝ, 1 ≤ x → (μ i).real {ω | x < Y i ω} * x^(1+s) ≤ C)
    (hL : ∀ x : ℝ, 0 < x → Tendsto (fun i => (μ i).real {ω | x < Y i ω})
      atTop (𝓝 (Real.exp (-x)))) :
    Tendsto (fun i => ∫ ω, Y i ω ∂μ i) atTop (𝓝 1) := by
  let P (i : ℕ) (x : ℝ) := (μ i).real {ω | x < Y i ω}
  let g (x : ℝ) := if 1 < x then C * x ^ (-(1+s)) else 1
  have hg₁ : IntegrableOn g (Ioc 0 1) := by
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc (0:ℝ) 1) := integrableOn_const.mpr (.inr measure_Ioc_lt_top)
    exact hi.congr_fun (fun x hx => by simp [g,not_lt.mpr hx.2]) measurableSet_Ioc
  have hg₂ : IntegrableOn g (Ioi 1) := by
    have hi : IntegrableOn (fun x : ℝ => C * x ^ (-(1+s))) (Set.Ioi 1) := (integrableOn_Ioi_rpow_of_lt (a:= -(1+s)) (by linarith) (c:=1) (by norm_num)).const_mul C
    exact hi.congr_fun (fun x hx => by simp [g,show 1<x from hx]) measurableSet_Ioi
  have hg : IntegrableOn g (Ioi 0) := by
    have he := Set.Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)
    rw [← he,integrableOn_union]
    exact ⟨hg₁,hg₂⟩
  have hmeas (i : ℕ) : Measurable (P i) := by
    apply Antitone.measurable
    intro a b hab
    exact measureReal_mono (fun _ h => hab.trans_lt h)
  have hmaj (i : ℕ) (x : ℝ) : ‖P i x‖ ≤ g x := by
    have hp : 0 ≤ P i x := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs,abs_of_nonneg hp]
    dsimp [g]
    split
    next hx =>
      rw [Real.rpow_neg (by linarith : 0 ≤ x),← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mpr (hT i x hx.le)
    next =>
      exact (measureReal_mono (subset_univ _) (μ:=μ i)).trans_eq measureReal_univ_eq_one
  have ht := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ)))
    (F:=P) (f:=fun x => Real.exp (-x)) g
    (Eventually.of_forall (fun i => (hmeas i).aestronglyMeasurable))
    (Eventually.of_forall fun i => Eventually.of_forall (hmaj i)) hg
    ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx => hL x hx))
  rw [integral_exp_neg_Ioi_zero] at ht
  convert ht using 1
  funext i
  exact Integrable.integral_eq_integral_meas_lt (Integrable.of_finite (μ:=μ i))
    (Eventually.of_forall (hY i))

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.scaledClosedCount_eq_zero
#print axioms Erdos394.CRTFourthMoment.exp_survival_implies_mean_one

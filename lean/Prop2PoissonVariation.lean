import Prop2MixedPoisson
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.Distributions.Poisson
import Mathlib.MeasureTheory.Constructions.Pi

/-! Strong form of the joint law criterion: the distance in total variation
to Mathlib's product of Poisson distributions tends to zero. On a countable
state space this equals half the sum of absolute differences of atom masses. -/
open Finset Filter Topology MeasureTheory Set ProbabilityTheory
namespace Erdos394.CRTFourthMoment
noncomputable section

private theorem hasSum_atoms {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ] :
    HasSum (fun a : A => μ.real {a}) 1 := by
  have he : ∑' a : A, μ {a} = 1 := by
    simpa using μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  have hf : (∑' a : A, μ {a}) ≠ ⊤ := by simp [he]
  have hs := ENNReal.summable_toReal hf
  convert hs.hasSum using 1
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),he]
  rfl

/-- The countable-space Scheffé argument, by domination of the common mass
min(p,q) by the fixed target law. -/
theorem l1_of_pointwise_atoms {ι A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (l : Filter ι) (ν : ι → Measure A)
    [∀ i, IsProbabilityMeasure (ν i)] (μ : Measure A) [IsProbabilityMeasure μ]
    (h : ∀ a : A, Tendsto (fun i => (ν i).real {a}) l (𝓝 (μ.real {a}))) :
    Tendsto (fun i => ∑' a : A, |(ν i).real {a} - μ.real {a}|) l (𝓝 0) := by
  let p a := μ.real {a}
  let q i a := (ν i).real {a}
  let c i a := min (q i a) (p a)
  have hsp : HasSum p 1 := hasSum_atoms μ
  have hsq (i) : HasSum (q i) 1 := hasSum_atoms (ν i)
  have hb (i a) : ‖c i a‖ ≤ p a := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min measureReal_nonneg measureReal_nonneg)]
    exact min_le_right _ _
  have hsc (i) : Summable (c i) := hsp.summable.of_norm_bounded _ (hb i)
  have H : Tendsto (fun i => ∑' a, c i a) l (𝓝 1) := by
    rw [← hsp.tsum_eq]
    apply tendsto_tsum_of_dominated_convergence hsp.summable _ (Eventually.of_forall hb)
    intro a
    simpa only [min_self] using (h a).min (tendsto_const_nhds (x:=μ.real {a}))
  have he (i) : (∑' a, |q i a - p a|) = 2-2*(∑' a, c i a) := by
    have hh := ((hsq i).add hsp).sub ((hsc i).hasSum.mul_left 2)
    have rew (a) : q i a + p a - 2*c i a = |q i a - p a| := by
      rcases le_total (q i a) (p a) with h|h
      · rw [show c i a = q i a from min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [show c i a = p a from min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
    simp_rw [rew] at hh
    simpa only [one_add_one_eq_two] using hh.tsum_eq
  change Tendsto (fun i => ∑' a, |q i a-p a|) l (𝓝 0)
  simp_rw [he]
  simpa using (tendsto_const_nhds (x:=(2:ℝ))).sub (H.const_mul 2 : Tendsto (fun i => 2 * ∑' a, c i a) l (𝓝 (2*1)))

/-- Total-variation convergence to the product of the actual Poisson
measures on ℕ, with parameter zero allowed in any coordinate. -/
theorem mixed_binomial_moments_imply_poisson_l1 {ι R : Type*} [Fintype R]
    (l : Filter ι) (Ω : ι → Type*) [∀ i, Finite (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    [∀ i, MeasurableSingletonClass (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (N : ∀ i, Ω i → R → ℕ) (x : R → NNReal)
    (h : ∀ ord : R → ℕ, Tendsto (fun i => ∫ ω, ∏ r, ((N i ω r).choose (ord r) : ℝ) ∂μ i)
      l (𝓝 (∏ r, (x r:ℝ)^(ord r)/((ord r).factorial:ℝ)))) :
    Tendsto (fun i => ∑' m : R → ℕ,
      |(Measure.map (N i) (μ i)).real {m} -
        (Measure.pi fun r => poissonMeasure (x r)).real {m}|) l (𝓝 0) := by
  classical
  let ν (i : ι) := Measure.map (N i) (μ i)
  let target := Measure.pi fun r => poissonMeasure (x r)
  letI (i : ι) : IsProbabilityMeasure (ν i) := isProbabilityMeasure_map (measurable_of_countable (N i)).aemeasurable
  apply l1_of_pointwise_atoms l ν target
  intro m
  have ht : target.real {m} = ∏ r, ((x r:ℝ)^(m r)/((m r).factorial:ℝ))*Real.exp (-(x r:ℝ)) := by
    rw [measureReal_def,← Set.univ_pi_singleton m,Measure.pi_pi,ENNReal.toReal_prod]
    apply prod_congr rfl
    intro r _
    change ((poissonPMF (x r)).toMeasure {m r}).toReal = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change (ENNReal.ofReal (poissonPMFReal (x r) (m r))).toReal = _
    rw [ENNReal.toReal_ofReal poissonPMFReal_nonneg,poissonPMFReal]
    ring
  have hn (i : ι) : (ν i).real {m} = (μ i).real {ω | ∀ r, N i ω r = m r} := by
    rw [measureReal_def,Measure.map_apply (measurable_of_countable (N i)) (measurableSet_singleton _)]
    congr 2
    ext ω
    exact funext_iff
  simp_rw [ht,hn]
  exact joint_poisson_masses_of_mixed_binomial_moments l Ω μ N (fun r => (x r:ℝ)) h m

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.mixed_binomial_moments_imply_poisson_l1

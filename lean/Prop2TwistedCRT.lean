import Prop2CountLimit
import Prop2CRTEndpoints

/-! Endpoints of Proposition 2, without any unproved statistical input.
Convergence is uniform in the admissible prime powers: the moduli and all
their prime bases and exponents may be chosen afresh along *every* sequence
of dimensions tending to infinity. The quantitative positive-moment theorem
is `prop2_fractional_moments`. -/
open Finset Filter Topology MeasureTheory Set ProbabilityTheory
namespace Erdos394.CRTFourthMoment
noncomputable section

theorem ordered_arc_limits_prime_powers (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (p e : ∀ n, Fin (m n) → ℕ)
    (hp : ∀ n i, (p n i).Prime) (hd : ∀ n i, k ≤ p n i ^ e n i)
    (hc : ∀ n, Pairwise fun i j => (p n i ^ e n i).Coprime (p n j ^ e n j)) :
    OrderedArcLimits k m (fun n i => p n i ^ e n i) :=
  fun _ a b ha hab => crt_word_sum_poisson_limit hk m hm p e hp hd hc a b ha hab

/-- The entire joint law of the positively scaled disjoint CRT counts
converges in total variation to independent Poisson laws of the specified
interval lengths. Zero length is allowed. -/
theorem prop2_joint_poisson {R : Type*} [Fintype R] (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (p e : ∀ n, Fin (m n) → ℕ)
    (hp : ∀ n i, (p n i).Prime) (hd : ∀ n i, k ≤ p n i ^ e n i)
    (hc : ∀ n, Pairwise fun i j => (p n i ^ e n i).Coprime (p n j ^ e n j))
    (a b : R → ℝ) (ha : ∀ r, 0 ≤ a r) (hab : ∀ r, a r ≤ b r)
    (hdis : ∀ c d y, y ∈ Set.Ioc (a c) (b c) → y ∈ Set.Ioc (a d) (b d) → c=d) :
    let μ n := Measure.pi (fun i => uniformUnitMeasure (p n i ^ e n i))
    let N n u (r : R) := crtWordCount k (fun i => p n i ^ e n i)
      (circleArc (a r/labelScale k (m n)) (b r/labelScale k (m n))) u
    Tendsto (fun n => ∑' s : R → ℕ, |(Measure.map (N n) (μ n)).real {s} -
      (Measure.pi fun r => poissonMeasure ⟨b r-a r,sub_nonneg.mpr (hab r)⟩).real {s}|) atTop (𝓝 0) :=
  actual_crt_poisson_of_ordered_limits k hk m hm p e hp
    (ordered_arc_limits_prime_powers k hk m hm p e hp hd hc) a b ha hab hdis

/-- The least positive point times L has limiting survival e^(−x), x>0,
and its normalized mean tends to 1, uniformly over the prime powers. -/
theorem prop2_exponential_first_and_mean (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (m : ℕ → ℕ) [∀ n, Nonempty (NonzeroWord (Fin (m n)) k)] (hm0 : ∀ n, 0 < m n)
    (hm : Tendsto m atTop atTop) (p e : ∀ n, Fin (m n) → ℕ)
    (hp : ∀ n i, (p n i).Prime) (hd : ∀ n i, k ≤ p n i ^ e n i)
    (hc : ∀ n, Pairwise (fun i j => (p n i ^ e n i).Coprime (p n j ^ e n j))) :
    (∀ x : ℝ, 0 < x → Tendsto (fun n =>
      (Measure.pi (fun i => uniformUnitMeasure (p n i ^ e n i))).real
      {u | x < labelScale k (m n) * originalFirst (k:=k) (fun i => p n i ^ e n i) u})
      atTop (𝓝 (Real.exp (-x)))) ∧
    Tendsto (fun n => ∫ u, labelScale k (m n)*originalFirst (k:=k) (fun i => p n i ^ e n i) u
         ∂Measure.pi (fun i => uniformUnitMeasure (p n i ^ e n i))) atTop (𝓝 1) :=
  actual_crt_first_of_ordered_limits k hk m hm0 hm p e hp hd hc
    (ordered_arc_limits_prime_powers k hk m hm p e hp hd hc)

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.prop2_joint_poisson
#print axioms Erdos394.CRTFourthMoment.prop2_exponential_first_and_mean
#print axioms Erdos394.CRTFourthMoment.prop2_fractional_moments

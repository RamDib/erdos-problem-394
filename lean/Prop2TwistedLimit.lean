import Prop2FirstHitLimit

/-! Reduction of both one-dimensional *arithmetic* limit statements to one
precisely formulated remaining geometric hypothesis: convergence of all
binomial moments in fixed windows for the actual CRT unit model. No probability
limit or upper-tail estimate is imposed as an input hypothesis. -/
open Finset Filter Topology MeasureTheory Set
namespace Erdos394.CRTFourthMoment
noncomputable section

private theorem mass_upper_as_integral {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) (Y : Ω → ℝ) (x : ℝ) :
    μ.real {ω | x < Y ω} = ∫ ω, (if x < Y ω then (1:ℝ) else 0) ∂μ := by
  classical
  rw [← integral_indicator_one (μ:=μ) (Set.toFinite {ω | x < Y ω}).measurableSet]
  congr 1

/-- All-order binomial moments in (0,x/L] imply the unit exponential
survival law *and* convergence of the normalized means, for the literal
twisted CRT model. The sequence may have varying dimensions and prime powers:
no limit is asserted unless the displayed arithmetic moments converge. -/
theorem twisted_limits_of_binomial_moments (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (m : ℕ → ℕ) [∀ n, Nonempty (NonzeroWord (Fin (m n)) k)] (hm : ∀ n, 0 < m n)
    (p e : ∀ n, Fin (m n) → ℕ) (hp : ∀ n i, (p n i).Prime)
    (hd : ∀ n i, k ≤ p n i ^ e n i)
    (hc : ∀ n, Pairwise (fun i j => (p n i ^ e n i).Coprime (p n j ^ e n j)))
    (hG : ∀ x : ℝ, 0 < x → ∀ j : ℕ,
      Tendsto (fun n => ∫ u,
        ((scaledClosedCount (k:=k) (fun i => p n i ^ e n i) u x).choose j : ℝ)
         ∂Measure.pi (fun i => uniformUnitMeasure (p n i ^ e n i)))
         atTop (𝓝 (x ^ j / (j.factorial : ℝ)))) :
    (∀ x : ℝ, 0 < x → Tendsto (fun n =>
      (Measure.pi (fun i => uniformUnitMeasure (p n i ^ e n i))).real
      {u | x < ((k^(m n)-1:ℕ):ℝ) * originalFirst (k:=k) (fun i => p n i ^ e n i) u})
      atTop (𝓝 (Real.exp (-x)))) ∧
    Tendsto (fun n => ∫ u, ((k^(m n)-1:ℕ):ℝ)*originalFirst (k:=k) (fun i => p n i ^ e n i) u
         ∂Measure.pi (fun i => uniformUnitMeasure (p n i ^ e n i))) atTop (𝓝 1) := by
  classical
  let q (n : ℕ) (i : Fin (m n)) := p n i ^ e n i
  let Ω (n : ℕ) := ∀ i, ↥(unitResidues (q n i))
  let μ (n : ℕ) : Measure (Ω n) := Measure.pi (fun i => uniformUnitMeasure (q n i))
  letI (n : ℕ) (i : Fin (m n)) : IsProbabilityMeasure (uniformUnitMeasure (q n i)) :=
    SaturatedRecovery.unit_probability _ (pow_pos (hp n i).pos _)
  letI (n : ℕ) : IsProbabilityMeasure (μ n) := by dsimp [μ]; infer_instance
  let Y (n : ℕ) (u : Ω n) := ((k^(m n)-1:ℕ):ℝ)*originalFirst (k:=k) (q n) u
  have hL (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n => (μ n).real {u | x < Y n u}) atTop (𝓝 (Real.exp (-x))) := by
    have H := void_limit_of_binomial_moments atTop Ω μ
      (fun n u => scaledClosedCount (k:=k) (q n) u x) x (hG x hx)
    simp_rw [scaledClosedCount_eq_zero] at H
    simpa only [mass_upper_as_integral] using H
  refine ⟨hL,?_⟩
  obtain ⟨s,C,hs,_,_,hT⟩ := prop2_uniform_power_tail k hk
  apply exp_survival_implies_mean_one μ Y (C:=C) ?_ hs ?_ hL
  · intro n u
    apply mul_nonneg (Nat.cast_nonneg _)
    unfold originalFirst
    exact le_inf' _ _ fun _ _ => (AddCircle.equivIoc (1:ℝ) 0 _).property.1.le
  · intro n x hx
    rw [mass_upper_as_integral]
    exact hT (m n) (hm n) (p n) (e n) (hp n) (hd n) (hc n) x hx

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.twisted_limits_of_binomial_moments

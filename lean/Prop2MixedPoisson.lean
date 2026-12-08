import Prop2PoissonLaw
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Identification of the whole joint Poisson counting law from all fixed
mixed binomial moments. Distinct boxes need not be independent before the
limit. The proof conditions one count at a time by a weighted Bonferroni
squeeze, retaining *all* other mixed moments at each induction step. -/
open Finset Filter Topology MeasureTheory Set
namespace Erdos394.CRTFourthMoment
noncomputable section

private theorem split_at_coordinate {R : Type*} [Fintype R] [DecidableEq R]
    (a : R) (f g : R → ℝ) {c : ℝ} (h : ∀ r, r ≠ a → f r = g r) (ha : f a = c) :
    (∏ r, f r) = (∏ r ∈ (univ.erase a), g r) * c := by
  rw [← prod_erase_mul univ f (mem_univ a),ha]
  congr 1
  apply prod_congr rfl
  intro r hr
  exact h r (ne_of_mem_erase hr)

/-- The vector of counts has limiting mass at every specified vector equal to
the product of the Poisson masses. This is the entire joint law on the discrete
state space, rather than only its void or its one-coordinate marginals. -/
theorem joint_poisson_masses_of_mixed_binomial_moments {ι R : Type*} [Fintype R]
    (l : Filter ι) (Ω : ι → Type*) [∀ i, Finite (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    [∀ i, MeasurableSingletonClass (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (N : ∀ i, Ω i → R → ℕ) (x : R → ℝ)
    (h : ∀ ord : R → ℕ, Tendsto (fun i => ∫ ω, ∏ r, ((N i ω r).choose (ord r) : ℝ) ∂μ i)
      l (𝓝 (∏ r, (x r)^(ord r)/((ord r).factorial:ℝ)))) (m : R → ℕ) :
    Tendsto (fun i => (μ i).real {ω | ∀ r, N i ω r = m r}) l
      (𝓝 (∏ r, ((x r)^(m r)/((m r).factorial:ℝ))*Real.exp (-(x r)))) := by
  classical
  let f (S : Finset R) (ord : R → ℕ) (i : ι) (ω : Ω i) (r : R) :=
    if r ∈ S then (if N i ω r = m r then (1:ℝ) else 0) else ((N i ω r).choose (ord r):ℝ)
  let t (S : Finset R) (ord : R → ℕ) (r : R) :=
    if r ∈ S then ((x r)^(m r)/((m r).factorial:ℝ))*Real.exp (-(x r))
    else (x r)^(ord r)/((ord r).factorial:ℝ)
  have hi (S : Finset R) : ∀ ord : R → ℕ, Tendsto (fun i => ∫ ω, ∏ r, f S ord i ω r ∂μ i)
      l (𝓝 (∏ r, t S ord r)) := by
    induction S using Finset.induction with
    | empty =>
      intro ord
      simpa [f,t] using h ord
    | @insert a S ha ih =>
      intro ord
      let W i (ω : Ω i) := ∏ r ∈ (univ.erase a), f S ord i ω r
      let B := ∏ r ∈ (univ.erase a), t S ord r
      have hw (i : ι) (ω : Ω i) : 0 ≤ W i ω := by
        apply prod_nonneg
        intro r _
        dsimp [f]
        split
        · split <;> norm_num
        · positivity
      have hm (j : ℕ) : Tendsto (fun i => ∫ ω, W i ω * ((N i ω a).choose j : ℝ) ∂μ i)
          l (𝓝 (B*((x a)^j/(j.factorial:ℝ)))) := by
        let ord' := Function.update ord a j
        have hf (i : ι) (ω : Ω i) : (∏ r, f S ord' i ω r) = W i ω * ((N i ω a).choose j : ℝ) := by
          apply split_at_coordinate a _ (f S ord i ω)
          · intro r hr
            simp [f,ord',Function.update_of_ne hr]
          · simp [f,ord',ha]
        have ht : (∏ r, t S ord' r) = B * ((x a)^j/(j.factorial:ℝ)) := by
          apply split_at_coordinate a _ (t S ord)
          · intro r hr
            simp [t,ord',Function.update_of_ne hr]
          · simp [t,ord',ha]
        simpa only [hf,ht] using ih ord'
      have H := weighted_atom_limit_of_binomial_moments l Ω μ (fun i ω => N i ω a)
        W hw (x a) B (m a) hm
      have hf (i : ι) (ω : Ω i) : (∏ r, f (insert a S) ord i ω r) =
          W i ω * (if N i ω a = m a then (1:ℝ) else 0) := by
        apply split_at_coordinate a _ (f S ord i ω)
        · intro r hr
          simp [f,hr]
        · simp [f]
      have ht : (∏ r, t (insert a S) ord r) =
          (B*((x a)^(m a)/((m a).factorial:ℝ)))*Real.exp (-(x a)) := by
        rw [mul_assoc]
        apply split_at_coordinate a _ (t S ord)
        · intro r hr
          simp [t,hr]
        · simp [t]
      simpa only [hf,ht] using H
  have hm (i : ι) : (∫ ω, ∏ r, f univ (fun _ => 0) i ω r ∂μ i) =
      (μ i).real {ω | ∀ r, N i ω r = m r} := by
    rw [← integral_indicator_one (μ:=μ i) (Set.toFinite {ω | ∀ r, N i ω r=m r}).measurableSet]
    congr 1
    funext ω
    by_cases hy : ∀ r, N i ω r = m r
    · simp [Set.indicator,f,hy]
    · obtain ⟨r,hr⟩ := not_forall.mp hy
      rw [Set.indicator_of_not_mem (show ω ∉ {v | ∀ r, N i v r=m r} from hy)]
      apply prod_eq_zero (mem_univ r)
      simp [f,hr]
  simpa only [hm,t,Finset.mem_univ,if_true] using hi univ (fun _ => 0)

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.joint_poisson_masses_of_mixed_binomial_moments

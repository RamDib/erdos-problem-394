import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Passing from all factorial moments of a local count to its void probability.
The input consists of actual finite counting random variables, with no independence
assumption. It is enough to establish the input for each fixed moment order. -/
open Finset Filter Topology MeasureTheory
namespace Erdos394.CRTFourthMoment
noncomputable section

private theorem alternating_choose_partial (n r : ℕ) :
    ∑ j ∈ range (r+1), (-1:ℝ)^j * ((n+1).choose j : ℝ) =
      (-1:ℝ)^r * (n.choose r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ, Nat.cast_add,pow_succ]
    ring

theorem zero_count_bonferroni (n r : ℕ) :
    (∑ j ∈ range (2*r+2), (-1:ℝ)^j*(n.choose j : ℝ)) ≤ (if n=0 then 1 else 0) ∧
    (if n=0 then 1 else 0) ≤ ∑ j ∈ range (2*r+1), (-1:ℝ)^j*(n.choose j : ℝ) := by
  cases n with
  | zero =>
    have hz (j:ℕ) : (Nat.choose 0 j : ℝ) = if j=0 then 1 else 0 := by
      cases j <;> simp
    simp [hz,Finset.sum_ite_eq']
  | succ n =>
    rw [show 2*r+2 = (2*r+1)+1 by omega,alternating_choose_partial,alternating_choose_partial,
      pow_succ, pow_mul]
    simp

/-- Factorial moments of the local count (divided by j!) determine its
limiting void probability. The proof uses finite, alternating Bonferroni
bounds rather than an unproved moment-determinacy premise. -/
theorem void_limit_of_binomial_moments {ι : Type*} (l : Filter ι)
    (Ω : ι → Type*) [∀ i, Finite (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    [∀ i, MeasurableSingletonClass (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (N : ∀ i, Ω i → ℕ) (x : ℝ)
    (h : ∀ j : ℕ, Tendsto (fun i => ∫ ω, ((N i ω).choose j : ℝ) ∂μ i)
      l (𝓝 (x^j/(j.factorial:ℝ)))) :
    Tendsto (fun i => ∫ ω, (if N i ω=0 then (1:ℝ) else 0) ∂μ i) l (𝓝 (Real.exp (-x))) := by
  let b (i : ι) (j : ℕ) := ∫ ω, ((N i ω).choose j : ℝ) ∂μ i
  let p (i : ι) := ∫ ω, (if N i ω=0 then (1:ℝ) else 0) ∂μ i
  let S (r : ℕ) (i : ι) := ∑ j ∈ range r, (-1:ℝ)^j * b i j
  let t (r : ℕ) := ∑ j ∈ range r, (-x)^j/(j.factorial:ℝ)
  have ht (r : ℕ) : Tendsto (S r) l (𝓝 (t r)) := by
    have H := tendsto_finset_sum (range r) (fun j _ => (h j).const_mul ((-1:ℝ)^j))
    convert H using 1
    dsimp [t]
    apply congrArg
    apply sum_congr rfl
    intro j _
    rw [show -x = (-1)*x by ring,mul_pow]
    ring
  have bounds (i : ι) (r : ℕ) : S (2*r+2) i ≤ p i ∧ p i ≤ S (2*r+1) i := by
    have h1 := integral_mono (μ:=μ i) Integrable.of_finite Integrable.of_finite
      (fun ω => (zero_count_bonferroni (N i ω) r).1)
    have h2 := integral_mono (μ:=μ i) Integrable.of_finite Integrable.of_finite
      (fun ω => (zero_count_bonferroni (N i ω) r).2)
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)] at h1 h2
    simp_rw [integral_const_mul] at h1 h2
    exact ⟨h1,h2⟩
  have hs : HasSum (fun j : ℕ => (-x)^j/(j.factorial:ℝ)) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ (-x)
  have hlim : Tendsto t atTop (𝓝 (Real.exp (-x))) := hs.tendsto_sum_nat
  have hOdd : Tendsto (fun r : ℕ => 2*r+2) atTop atTop := tendsto_atTop_mono (fun _ => by simp only [id_eq]; omega) tendsto_id
  have hEven : Tendsto (fun r : ℕ => 2*r+1) atTop atTop := tendsto_atTop_mono (fun _ => by simp only [id_eq]; omega) tendsto_id
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,hr⟩ := ((hlim.comp hOdd).eventually_const_lt ha).exists
    filter_upwards [(ht (2*r+2)).eventually_const_lt hr] with i hi
    exact hi.trans_le (bounds i r).1
  · intro a ha
    obtain ⟨r,hr⟩ := ((hlim.comp hEven).eventually_lt_const ha).exists
    filter_upwards [(ht (2*r+1)).eventually_lt_const hr] with i hi
    exact (bounds i r).2.trans_lt hi

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.void_limit_of_binomial_moments

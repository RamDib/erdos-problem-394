import Prop2Bonferroni

/-! The finite-dimensional Poisson law follows from the mixed binomial
moments. The weighted one-variable argument can be applied successively,
so no tightness or moment-determinacy assertion is left implicit. -/
open Finset Filter Topology MeasureTheory
namespace Erdos394.CRTFourthMoment
noncomputable section
theorem weighted_void_limit_of_binomial_moments {ι : Type*} (l : Filter ι)
    (Ω : ι → Type*) [∀ i, Finite (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    [∀ i, MeasurableSingletonClass (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (N : ∀ i, Ω i → ℕ) (W : ∀ i, Ω i → ℝ) (hW : ∀ i ω, 0 ≤ W i ω) (x B : ℝ)
    (h : ∀ j : ℕ, Tendsto (fun i => ∫ ω, W i ω * ((N i ω).choose j : ℝ) ∂μ i)
      l (𝓝 (B*(x^j/(j.factorial:ℝ))))) :
    Tendsto (fun i => ∫ ω, W i ω * (if N i ω=0 then (1:ℝ) else 0) ∂μ i) l (𝓝 (B*Real.exp (-x))) := by
  let b (i : ι) (j : ℕ) := ∫ ω, W i ω * ((N i ω).choose j : ℝ) ∂μ i
  let p (i : ι) := ∫ ω, W i ω * (if N i ω=0 then (1:ℝ) else 0) ∂μ i
  let S (r : ℕ) (i : ι) := ∑ j ∈ range r, (-1:ℝ)^j * b i j
  let t (r : ℕ) := ∑ j ∈ range r, B*((-x)^j/(j.factorial:ℝ))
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
      (fun ω => mul_le_mul_of_nonneg_left (zero_count_bonferroni (N i ω) r).1 (hW i ω))
    have h2 := integral_mono (μ:=μ i) Integrable.of_finite Integrable.of_finite
      (fun ω => mul_le_mul_of_nonneg_left (zero_count_bonferroni (N i ω) r).2 (hW i ω))
    simp_rw [Finset.mul_sum] at h1 h2
    have hw (ω : Ω i) (j : ℕ) : W i ω * ((-1:ℝ)^j * ((N i ω).choose j : ℝ)) =
        (-1:ℝ)^j * (W i ω * ((N i ω).choose j : ℝ)) := by ring
    simp_rw [hw] at h1 h2
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)] at h1 h2
    simp_rw [integral_const_mul] at h1 h2
    exact ⟨h1,h2⟩
  have hs : HasSum (fun j : ℕ => (-x)^j/(j.factorial:ℝ)) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ (-x)
  have hlim : Tendsto t atTop (𝓝 (B*Real.exp (-x))) := by
    simpa only [t,Finset.mul_sum] using hs.tendsto_sum_nat.const_mul B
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

private theorem choose_shift_mul (n m j : ℕ) :
    n.choose m * (n-m).choose j = (m+j).choose m * n.choose (m+j) := by
  by_cases hj : m+j ≤ n
  · simpa [Nat.add_sub_cancel_left,mul_comm] using
      (Nat.choose_mul (n:=n) (k:=m+j) (s:=m) hj (by omega)).symm
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < m+j),mul_zero]
    by_cases hm : n < m
    · simp [Nat.choose_eq_zero_of_lt hm]
    · simp [Nat.choose_eq_zero_of_lt (by omega : n-m < j)]

private theorem shift_intensity (x : ℝ) (m j : ℕ) :
    ((m+j).choose m : ℝ) * (x^(m+j) / ((m+j).factorial:ℝ)) =
    (x^m / (m.factorial:ℝ)) * (x^j/(j.factorial:ℝ)) := by
  have hn := Nat.choose_mul_factorial_mul_factorial (n:=m+j) (k:=m) (by omega)
  rw [Nat.add_sub_cancel_left] at hn
  have hr : ((m+j).choose m : ℝ) * (m.factorial:ℝ) * (j.factorial:ℝ) = ((m+j).factorial:ℝ) := by exact_mod_cast hn
  rw [pow_add]
  field_simp
  linear_combination x^m*x^j*hr

theorem weighted_atom_limit_of_binomial_moments {ι : Type*} (l : Filter ι)
    (Ω : ι → Type*) [∀ i, Finite (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    [∀ i, MeasurableSingletonClass (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (N : ∀ i, Ω i → ℕ) (W : ∀ i, Ω i → ℝ)
    (hW : ∀ i ω, 0 ≤ W i ω) (x B : ℝ) (m : ℕ)
    (h : ∀ j : ℕ, Tendsto (fun i => ∫ ω, W i ω * ((N i ω).choose j : ℝ) ∂μ i)
      l (𝓝 (B*(x^j/(j.factorial:ℝ))))) :
    Tendsto (fun i => ∫ ω, W i ω * (if N i ω=m then (1:ℝ) else 0) ∂μ i) l
      (𝓝 ((B*(x^m/(m.factorial:ℝ)))*Real.exp (-x))) := by
  let V i (ω : Ω i) := W i ω * ((N i ω).choose m : ℝ)
  have hv (i) (ω : Ω i) : 0 ≤ V i ω := mul_nonneg (hW i ω) (by positivity)
  have hh (j : ℕ) : Tendsto (fun i => ∫ ω, V i ω * ((N i ω-m).choose j : ℝ) ∂μ i) l
      (𝓝 ((B*(x^m/(m.factorial:ℝ)))*(x^j/(j.factorial:ℝ)))) := by
    have he (i) (ω : Ω i) : V i ω * ((N i ω-m).choose j : ℝ) =
        ((m+j).choose m:ℝ) * (W i ω * ((N i ω).choose (m+j) : ℝ)) := by
      have H : ((N i ω).choose m : ℝ)*((N i ω-m).choose j : ℝ) =
          ((m+j).choose m : ℝ)*((N i ω).choose (m+j) : ℝ) := by exact_mod_cast choose_shift_mul (N i ω) m j
      dsimp [V]
      linear_combination W i ω*H
    simp_rw [he,integral_const_mul]
    convert (h (m+j)).const_mul ((m+j).choose m : ℝ) using 2
    linear_combination B * (shift_intensity x m j).symm
  have H := weighted_void_limit_of_binomial_moments l Ω μ (fun i ω => N i ω - m) V hv x
    (B*(x^m/(m.factorial:ℝ))) hh
  have he (i) (ω : Ω i) : V i ω * (if N i ω-m=0 then (1:ℝ) else 0) =
      W i ω * (if N i ω=m then (1:ℝ) else 0) := by
    rcases lt_trichotomy (N i ω) m with ht|ht|ht
    · simp [V,Nat.choose_eq_zero_of_lt ht,ht.ne]
    · simp [V,ht]
    · simp [V,ht.ne',show N i ω - m ≠ 0 by omega]
  simpa only [he] using H

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.weighted_atom_limit_of_binomial_moments

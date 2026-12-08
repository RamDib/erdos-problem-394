import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Exponential tilting for the concentration corollary. The moment estimate
is passed explicitly; this file does not postulate or prove the arithmetic
weighted estimate (3.1). -/
open Filter Finset
open scoped Topology

namespace Erdos394.Weighted

/-- A differentiable log-moment exponent supplies two fixed tilts with strictly
negative exponents for the two tails. -/
theorem separating_tilts {g : ℝ → ℝ} {μ ε r : ℝ}
    (hg : HasDerivAt g μ 0) (hg0 : g 0 = 0) (hε : 0 < ε) (hr : 0 < r) :
    ∃ a b : ℝ, 0 < a ∧ a < r ∧ -r < b ∧ b < 0 ∧
      g a < a * (μ + ε) ∧ g b < b * (μ - ε) := by
  have vr := hg.tendsto_slope_zero_right.eventually (gt_mem_nhds (show μ < μ+ε by linarith))
  have vl := hg.tendsto_slope_zero_left.eventually (lt_mem_nhds (show μ-ε < μ by linarith))
  have ra : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have rb : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r := (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
  have la : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
  have lb : ∀ᶠ t : ℝ in 𝓝[<] 0, -r < t :=
    (lt_mem_nhds (show -r < 0 by linarith)).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, har, ha'⟩ := (ra.and (rb.and vr)).exists
  obtain ⟨b, hb, hbr, hb'⟩ := (la.and (lb.and vl)).exists
  simp only [Set.mem_Iio, Set.mem_Ioi, zero_add,hg0,sub_zero,smul_eq_mul] at ha' hb'
  refine ⟨a,b,ha,har,hbr,hb,?_,?_⟩
  · have hx : g a / a < μ+ε := by simpa [div_eq_mul_inv,mul_comm] using ha'
    simpa [mul_comm] using (div_lt_iff₀ ha).mp hx
  · have hx : μ-ε < g b / b := by simpa [div_eq_mul_inv,mul_comm] using hb'
    simpa [mul_comm] using (lt_div_iff_of_neg hb).mp hx

/-- A single finite sum form of exponential Markov. It works for either
sign of the tilt; the event must be on its correct side. -/
theorem tilted_mass_le {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (a y : ℝ) (A : ι → Prop) [DecidablePred A]
    (hA : ∀ i ∈ s, A i → a*y ≤ a*z i) :
    ∑ i ∈ s.filter A, w i ≤
      Real.exp (-(a*y)) * ∑ i ∈ s, w i * Real.exp (a*z i) := by
  rw [mul_sum]
  refine (sum_le_sum (g := fun i => Real.exp (-(a*y)) * (w i * Real.exp (a*z i))) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ =>
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw i hi) (Real.exp_pos _).le)))
  intro i hi
  obtain ⟨his, hiA⟩ := mem_filter.mp hi
  have h1 : 1 ≤ Real.exp (-(a*y)+a*z i) := Real.one_le_exp (by linarith [hA i his hiA])
  calc w i = w i * 1 := (mul_one _).symm
       _ ≤ w i * Real.exp (-(a*y)+a*z i) := mul_le_mul_of_nonneg_left h1 (hw i his)
       _ = _ := by rw [Real.exp_add]; ring

/-- Concentration at the derivative of the limiting exponential-moment bound.
Weights need not be normalized in the statement: the conclusion bounds the
sum divided by the normalizing factor if the supplied weights already include it. -/
theorem concentration_from_laplace {ι : Type*} (s : ℕ → Finset ι)
    (w z : ℕ → ι → ℝ) (L g : ℝ → ℝ) (μ r : ℝ) (hr : 0 < r)
    (hg : HasDerivAt g μ 0) (hg0 : g 0 = 0)
    (hw : ∀ X i, i ∈ s X → 0 ≤ w X i)
    (hL : ∀ᶠ X : ℕ in atTop, 0 < L X)
    (hM : ∀ a : ℝ, |a| < r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∑ i ∈ s X, w X i * Real.exp (a*z X i) ≤ C * Real.exp (g a * L X))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ i ∈ (s X).filter (fun i => ε ≤ |z X i / L X - μ|), w X i) ≤
        C * Real.exp (-c * L X) := by
  classical
  obtain ⟨a,b,ha,har,hbr,hb,hga,hgb⟩ := separating_tilts hg hg0 hε hr
  obtain ⟨Ca,hCa,hMa⟩ := hM a (by simpa [abs_of_pos ha] using har)
  obtain ⟨Cb,hCb,hMb⟩ := hM b (by rw [abs_of_neg hb]; linarith)
  let c := min (a*(μ+ε) - g a) (b*(μ-ε) - g b)
  refine ⟨c,Ca+Cb,lt_min (by linarith) (by linarith),add_pos hCa hCb,?_⟩
  filter_upwards [hMa,hMb,hL] with X hX₁ hX₂ hLX
  let A := fun i => μ+ε ≤ z X i / L X
  let B := fun i => z X i / L X ≤ μ-ε
  have h_mass (d threshold K : ℝ) (E : ι → Prop) [DecidablePred E]
      (hE : ∀ i ∈ s X, E i → d*(threshold * L X) ≤ d*z X i)
      (hK : 0 ≤ K)
      (hX : ∑ i ∈ s X, w X i * Real.exp (d*z X i) ≤ K * Real.exp (g d * L X))
      (hc : c ≤ d*threshold-g d) :
      ∑ i ∈ (s X).filter E, w X i ≤ K * Real.exp (-c * L X) := by
    refine (tilted_mass_le _ _ _ (hw X) d (threshold*L X) E hE).trans ?_
    calc
      _ ≤ Real.exp (-(d*(threshold*L X))) * (K * Real.exp (g d*L X)) :=
        mul_le_mul_of_nonneg_left hX (Real.exp_pos _).le
      _ = K * Real.exp ((g d - d*threshold)*L X) := by
        rw [sub_mul, Real.exp_sub]; rw [show -(d*(threshold*L X)) = -((d*threshold)*L X) by ring,
          Real.exp_neg]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) hLX.le)) hK
  have hA := h_mass a (μ+ε) Ca A (fun i _ h =>
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hLX).mp h) ha.le) hCa.le hX₁ (min_le_left _ _)
  have hB := h_mass b (μ-ε) Cb B (fun i _ h =>
    mul_le_mul_of_nonpos_left ((div_le_iff₀ hLX).mp h) hb.le) hCb.le hX₂ (min_le_right _ _)
  rw [add_mul]
  refine le_trans ?_ (add_le_add hA hB)
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases h : ε ≤ |z X i / L X - μ|
  · rw [if_pos h]
    obtain h₁ | h₂ := le_abs.mp h
    · have ha' : A i := by dsimp [A]; linarith
      rw [if_pos ha']; split_ifs <;> linarith [hw X i hi]
    · have hb' : B i := by dsimp [B]; linarith
      rw [if_pos hb']; split_ifs <;> linarith [hw X i hi]
  · rw [if_neg h]
    split_ifs <;> linarith [hw X i hi]

end Erdos394.Weighted

import WeightedWindow
import UpperRankinShell

/-! Exact elementary accounting for the rough-prime tilt of an adaptive
cutoff. No distributional estimate for prime factors is needed. -/
open Finset
open scoped BigOperators
namespace Erdos394.WeightedUpper
open Erdos394.Weighted Erdos394.UpperShell
noncomputable section

theorem omega_coprime_mul {s r : ℕ} (h : s.Coprime r) :
    omega (s*r) = omega s + omega r := by
  simp only [omega, h.primeFactors_mul, card_union_of_disjoint h.disjoint_primeFactors]

/-- The distinct prime factors of a z-rough number give a product at
least z^ω(r), so their logarithmic count is pointwise bounded. -/
theorem log_rough_count (r : ℕ) (hr : 0 < r) {z X : ℝ} (hz : 1 < z)
    (hrX : (r:ℝ) ≤ X) (hrough : ∀ p ∈ r.primeFactors, z ≤ p) :
    (omega r : ℝ) * Real.log z ≤ Real.log X := by
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hp : z ^ omega r ≤ (r:ℝ) := by
    calc
      _ = ∏ _p∈r.primeFactors, z := by simp [omega]
      _ ≤ ∏ p∈r.primeFactors, (p:ℝ) := prod_le_prod (fun _ _ => hz0.le) hrough
      _ ≤ _ := by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)
  have hlog := Real.log_le_log (pow_pos hz0 _) (hp.trans hrX)
  simpa only [Real.log_pow] using hlog

/-- Uniform factor separated before sieving the rough variable, with the
same numerical coefficient as in the written adaptive argument. -/
theorem adaptive_tilt_cost {r : ℕ} (hr : 0 < r) (X : ℝ) (hX : 1 < X) (j : ℕ)
    (hrX : (r:ℝ) ≤ X) (hrough : ∀ p ∈ r.primeFactors, shellCutoff X j ≤ p)
    {u : ℝ} (hu : 0 < u) (hlogu : |Real.log u| ≤ 1/1000) :
    u^(omega r) ≤ Real.exp ((1/10:ℝ) * (2:ℝ)^j) := by
  have hx := zero_lt_one.trans hX
  have hz : 1 < shellCutoff X j := Real.one_lt_rpow hX (by positivity : 0 < (1/100:ℝ)/(2:ℝ)^j)
  have hc := log_rough_count r hr hz hrX hrough
  rw [shellCutoff,Real.log_rpow hx] at hc
  have hl := Real.log_pos hX
  have he : (omega r:ℝ) * ((1/100:ℝ)/(2:ℝ)^j) ≤ 1 := by
    apply (le_of_mul_le_mul_right (a:=Real.log X) _ hl)
    linarith only [hc]
  have h2 : 0 < (2:ℝ)^j := by positivity
  have hw : (omega r : ℝ) ≤ 100*(2:ℝ)^j := by
    have h : (omega r:ℝ)*(1/100:ℝ)/(2:ℝ)^j ≤ 1 := by convert he using 1; ring
    have hh := (div_le_iff₀ h2).mp h
    linarith
  have hxw := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hlogu) (Nat.cast_nonneg (omega r))
  rw [← Real.exp_log hu, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith)

end
end Erdos394.WeightedUpper

import Erdos394

open Finset Filter
namespace Erdos394

/-- Out-of-domain values of the totalized definition never enter sumT. -/
theorem t_mod_zero (k : ℕ) : t k 0 = 0 := by
  classical
  unfold t
  rw [dif_neg]
  rintro ⟨m,hm,hd⟩
  exact (window_pos (k := k) hm).ne' (zero_dvd_iff.mp hd)

theorem t_mod_one (k : ℕ) : t k 1 = 1 := by
  classical
  have h : ∃ m : ℕ, 0 < m ∧ 1 ∣ window k m := ⟨1,by decide,one_dvd _⟩
  have hz : 0 < t k 1 := by unfold t; rw [dif_pos h]; exact (Nat.find_spec h).1
  have hu : t k 1 ≤ 1 := t_le_of_dvd (by decide) (one_dvd _)
  omega

theorem t_empty_window {n : ℕ} (hn : n ≠ 1) : t 0 n = 0 := by
  classical
  unfold t
  rw [dif_neg]
  rintro ⟨m,_,hd⟩
  exact hn (Nat.dvd_one.mp (by simpa only [window_zero] using hd))

theorem t_smoke_moduli : t 2 2 = 1 ∧ t 2 3 = 2 ∧ t 2 8 = 7 ∧ t 2 6 = 2 := by
  have h2 := t_prime_power (p := 2) (e := 1) (k := 2) (by decide) (by decide) (by decide) (by decide)
  have h3 := t_prime_power (p := 3) (e := 1) (k := 2) (by decide) (by decide) (by decide) (by decide)
  have h8 := t_prime_power (p := 2) (e := 3) (k := 2) (by decide) (by decide) (by decide) (by decide)
  have h6 : t 2 6 ≤ 2 := t_le_of_dvd (by decide) (by norm_num [window_two])
  have htt := t_spec (k := 2) (n := 6) (by decide) (by decide)
  have hne : t 2 6 ≠ 1 := by
    intro he
    have hwin := htt.2
    rw [he,window_two] at hwin
    exact (by decide : ¬ 6 ∣ 1*(1+1)) hwin
  exact ⟨h2,h3,h8,by omega⟩

/-- Checks the first step and detects missing or shifted upper endpoints. -/
theorem sumT_small_values : sumT 2 0 = 0 ∧ sumT 2 1 = 1 ∧ sumT 2 3 = 4 := by
  obtain ⟨h2,h3,_,_⟩ := t_smoke_moduli
  norm_num [sumT,Finset.sum_range_succ,t_mod_one,h2,h3]

/-- The quantitative adjacent-k ratio from the displayed corollary, before
passing to the little-o limit. -/
theorem quantitative_ratio_of_sharp_order {k : ℕ} (hk : 0 < k) (h : SharpOrder k) (h' : SharpOrder (k+1)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop,
      sumT (k+1) X / sumT k X ≤ A * Real.log (X:ℝ)^(-(1/((k:ℝ)*((k:ℝ)+1)))) := by
  obtain ⟨c,_,hc,_,h⟩ := h
  obtain ⟨_,C,_,hC,h'⟩ := h'
  refine ⟨C/c,div_pos hC hc,?_⟩
  filter_upwards [h,h',eventually_ge_atTop 2] with X hx hx' hX
  have hX' : 1 < X := by omega
  have hl : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast hX')
  have hs : 0 < scale k X := div_pos (sq_pos_of_pos (by exact_mod_cast (by omega : 0<X))) (Real.rpow_pos_of_pos hl _)
  have hT : 0 < sumT k X := (mul_pos hc hs).trans_le hx.1
  rw [div_le_iff₀ hT]
  have hsf := scale_factor (k := k) hX'
  rw [exponent_gap hk] at hsf
  calc
    _ ≤ C * scale (k+1) X := hx'.2
    _ = (C/c * Real.log (X:ℝ)^(-(1/((k:ℝ)*((k:ℝ)+1))))) * (c*scale k X) := by rw [hsf]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx.1 (mul_nonneg (div_nonneg hC.le hc.le) (Real.rpow_nonneg hl.le _))

end Erdos394
#print axioms Erdos394.t_mod_zero
#print axioms Erdos394.t_empty_window
#print axioms Erdos394.t_smoke_moduli
#print axioms Erdos394.sumT_small_values
#print axioms Erdos394.quantitative_ratio_of_sharp_order

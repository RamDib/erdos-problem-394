import ShiftDefs

open Filter
namespace Erdos394

/-- Floor comparison for an arbitrary summatory sequence on the sharp scale.
This uses the same explicit cutoff constants as the consecutive-shift proof. -/
theorem sharpScale_real_cutoff {k : ℕ} (hk : 1 ≤ k) (F : ℕ → ℝ)
    (h : ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, c * scale k n ≤ F n ∧ F n ≤ C * scale k n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    c*(X^2/(Real.log X)^a k) ≤ F ⌊X⌋₊ ∧
      F ⌊X⌋₊ ≤ C*(X^2/(Real.log X)^a k) := by
  obtain ⟨c,C,hc,hC,hab⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hab
  refine ⟨c/4,2*C,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max (N:ℝ) 4)] with X hx
  let n := ⌊X⌋₊
  have hN' : N ≤ n := Nat.le_floor ((le_max_left _ _).trans hx)
  have hx4 : 4 ≤ X := (le_max_right _ _).trans hx
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (Nat.le_floor (by norm_num; linarith : ((2:ℕ):ℝ) ≤ X))
  have hnX : (n:ℝ) ≤ X := Nat.floor_le (by linarith)
  have hXn : X ≤ 2*n := by have := Nat.lt_floor_add_one X; dsimp [n] at *; linarith
  have hnl := Real.log_pos (by linarith : (1:ℝ)<n)
  have hxl := Real.log_pos (by linarith : (1:ℝ)<X)
  have hkn : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 ≤ a k := by unfold a; have := inv_le_one_of_one_le₀ hkn; linarith
  have ha1 : a k ≤ 1 := by unfold a; have := inv_nonneg.mpr (Nat.cast_nonneg k : (0:ℝ)≤k); linarith
  have hlow := Real.rpow_le_rpow hnl.le (Real.log_le_log (by linarith) hnX) ha
  have hhigh : (Real.log X)^a k ≤ 2*(Real.log n)^a k := by
    have hnsq : X ≤ (n:ℝ)^2 := by nlinarith
    have hl := Real.log_le_log (by linarith) hnsq
    rw [Real.log_pow] at hl
    calc _ ≤ (2*Real.log n)^a k := Real.rpow_le_rpow hxl.le (by simpa using hl) ha
         _ = (2:ℝ)^a k * (Real.log n)^a k := Real.mul_rpow (by norm_num) hnl.le
         _ ≤ _ := mul_le_mul_of_nonneg_right
           ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ha1).trans_eq (Real.rpow_one _))
           (Real.rpow_nonneg hnl.le _)
  obtain ⟨hl,hu⟩ := hN n hN'
  have hlp := Real.rpow_pos_of_pos hnl (a k)
  have hxp := Real.rpow_pos_of_pos hxl (a k)
  constructor
  · apply le_trans _ hl
    change _ ≤ c*((n:ℝ)^2/(Real.log n)^a k)
    have h : X^2 / (Real.log X)^a k ≤ (4*(n:ℝ)^2)/(Real.log n)^a k :=
      div_le_div₀ (by positivity) (by nlinarith) hlp hlow
    calc
      _ ≤ c/4*((4*(n:ℝ)^2)/(Real.log n)^a k) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  · apply hu.trans
    change C*((n:ℝ)^2/(Real.log n)^a k) ≤ _
    have hrat : (n:ℝ)^2/(Real.log n)^a k ≤ 2*X^2/(Real.log X)^a k := by
      apply (div_le_div_iff₀ hlp hxp).mpr
      calc
        _ ≤ (n:ℝ)^2*(2*(Real.log n)^a k) := mul_le_mul_of_nonneg_left hhigh (sq_nonneg _)
        _ ≤ X^2*(2*(Real.log n)^a k) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ C*(2*X^2/(Real.log X)^a k) := mul_le_mul_of_nonneg_left hrat hC.le
      _ = _ := by ring

/-- Real-cutoff transfer for an actual shift product's summatory function. -/
theorem shift_sharpOrder_real_cutoff {k : ℕ} (hk : 1 ≤ k) (D : Finset ℕ)
    (h : ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop,
      c * scale k n ≤ shiftSumNat D n ∧ shiftSumNat D n ≤ C * scale k n) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ X : ℝ in atTop,
      c * (X^2 / (Real.log X)^a k) ≤ shiftSum D X ∧
        shiftSum D X ≤ C * (X^2 / (Real.log X)^a k) :=
  sharpScale_real_cutoff hk (shiftSumNat D) h

end Erdos394
#print axioms Erdos394.sharpScale_real_cutoff
#print axioms Erdos394.shift_sharpOrder_real_cutoff

import Mathlib.Tactic

namespace Erdos394.CRTFourthMoment

/-- The distinction between k^m and the number k^m-1 of allowed rows
costs at most a factor two in each appearance of the local scale. -/
theorem firstHit_scale_le {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    {h : ℝ} (hh : 0 ≤ h) :
    (k:ℝ)^m*h ≤ 2 * (((k^m-1 : ℕ):ℝ)*h) := by
  have hk' : 1 < k^m := Nat.one_lt_pow hm.ne' (by omega)
  have hl : (k:ℝ)^m ≤ 2 * ((k^m-1 : ℕ):ℝ) := by
    exact_mod_cast (by omega : k^m ≤ 2 * (k^m-1))
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right hl hh

/-- Contribution of a strict rank stratum at the original scale x=Lh. -/
theorem strict_moment_scale {k m r : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hr : r ≤ 3)
    {ρ h : ℝ} (hρ : 0 ≤ ρ) (hh : 0 ≤ h) (hx : 1 ≤ ((k^m-1 : ℕ):ℝ)*h) :
    (((k:ℝ)^r)*ρ)^m * (2*h)^r ≤ 64*ρ^m*(((k^m-1 : ℕ):ℝ)*h)^3 := by
  let x := ((k^m-1:ℕ):ℝ)*h
  have hk' := firstHit_scale_le hk hm hh
  change (k:ℝ)^m * h ≤ 2*x at hk'
  have h0 : 0 ≤ (k:ℝ)^m*(2*h) := by positivity
  have hx1 : 1 ≤ x := hx
  have hsc : (k:ℝ)^m*(2*h) ≤ 4*x := by linarith
  have hpow := (pow_le_pow_left₀ h0 hsc r).trans
    (pow_le_pow_right₀ (show 1 ≤ 4*x by linarith) hr)
  calc
    _ = ρ^m * ((k:ℝ)^m * (2*h))^r := by
      simp only [mul_pow,← pow_mul]
      rw [Nat.mul_comm r m]
      ring
    _ ≤ ρ^m * (4*x)^3 := mul_le_mul_of_nonneg_left hpow (pow_nonneg hρ _)
    _ = _ := by change _ = 64*ρ^m*x^3; ring

/-- Contribution of a saturated rich-alphabet stratum with r ≤ 2.
The rate b can be specialized to (k+1)/2. -/
theorem saturated_moment_scale {k m r : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hr : r ≤ 2)
    {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (hx : 1 ≤ ((k^m-1 : ℕ):ℝ)*h) :
    (((k:ℝ)^r)*b)^m * (32*((m:ℝ)+1)*h^(r+1)) ≤
      256*((m:ℝ)+1)*(b/k)^m*(((k^m-1 : ℕ):ℝ)*h)^3 := by
  let x := ((k^m-1:ℕ):ℝ)*h
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h0 : 0 ≤ (k:ℝ)^m*h := by positivity
  have hx1 : 1 ≤ x := hx
  have hsc : (k:ℝ)^m*h ≤ 2*x := firstHit_scale_le hk hm hh
  have hpow := (pow_le_pow_left₀ h0 hsc (r+1)).trans
    (pow_le_pow_right₀ (show 1 ≤ 2*x by linarith) (show r+1 ≤ 3 by omega))
  have hcancel : (b/(k:ℝ))^m*(k:ℝ)^m = b^m := by
    rw [← mul_pow,div_mul_cancel₀ _ hk'.ne']
  have hfactor : ((k:ℝ)^r * b)^m * (32*((m:ℝ)+1)*h^(r+1)) =
      (32*((m:ℝ)+1)*(b/k)^m) * ((k:ℝ)^m*h)^(r+1) := by
    rw [pow_succ ((k:ℝ)^m*h),mul_pow ((k:ℝ)^r) b,← pow_mul, Nat.mul_comm r m,pow_mul]
    rw [mul_pow ((k:ℝ)^m) h,pow_succ h,← hcancel]
    ring
  rw [hfactor]
  calc
    _ ≤ (32*((m:ℝ)+1)*(b/k)^m) * (2*x)^3 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by change _ = 256*((m:ℝ)+1)*(b/k)^m*x^3; ring

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.firstHit_scale_le
#print axioms Erdos394.CRTFourthMoment.strict_moment_scale
#print axioms Erdos394.CRTFourthMoment.saturated_moment_scale

import UpperCutoffAssembly
import WeightedWindow

open Filter Finset Erdos394.UpperShell

namespace Erdos394.Weighted

theorem weighted_cutoff_scale {X : ℕ} (hx : 1 < (X : ℝ))
    (k j : ℕ) (β u : ℝ) :
    (X : ℝ)^(1+β) / Real.log (shellCutoff X j) *
      (Real.log (shellCutoff X j))^(u/(k:ℝ)^β) =
      (100:ℝ)^(1-u/(k:ℝ)^β) * wscale k X β u *
        ((2:ℝ)^j)^(1-u/(k:ℝ)^β) := by
  let B := u/(k:ℝ)^β
  change (X:ℝ)^(1+β) / Real.log (shellCutoff X j) *
    (Real.log (shellCutoff X j))^B =
    (100:ℝ)^(1-B) * wscale k X β u * ((2:ℝ)^j)^(1-B)
  have hL := Real.log_pos hx
  have hZ : 0 < Real.log (shellCutoff X j) := by
    apply Real.log_pos
    unfold shellCutoff
    exact Real.one_lt_rpow hx (by positivity)
  have h100 : 0 < (100:ℝ) := by norm_num
  have h2 : 0 < (2:ℝ)^j := pow_pos (by norm_num) _
  have he : Real.log (shellCutoff X j) = Real.log X / (100 * (2:ℝ)^j) := by
    rw [shellCutoff, Real.log_rpow (zero_lt_one.trans hx)]
    ring
  have hr : ∀ t : ℝ, 0 < t → t⁻¹ * t^B = t^(B-1) := by
    intro t ht
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
    congr 1
    ring
  rw [div_eq_mul_inv, mul_assoc, hr _ hZ, he,
    Real.div_rpow hL.le (mul_pos h100 h2).le,
    Real.mul_rpow h100.le h2.le]
  have hn : 1-B = -(B-1) := by ring
  rw [hn, Real.rpow_neg h100.le, Real.rpow_neg h2.le]
  unfold wscale
  rw [div_eq_mul_inv, mul_inv_rev]
  dsimp [B]
  ring

/-- The arithmetic shell estimates with a positive exponential saving imply
the full upper bound at the weighted scale. -/
theorem weighted_upper_bound_of_shell_estimates (k : ℕ) (β u C c : ℝ)
    (hu : 0 ≤ u) (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ᶠ X : ℕ in atTop, ∃ (J : ℕ) (A : ℕ → ℝ),
      wsum k X β u = ∑ j ∈ range J, A j ∧
      ∀ j ∈ range J, A j ≤ C * ((X:ℝ)^(1+β) / Real.log (shellCutoff X j) *
        (Real.log (shellCutoff X j))^(u/(k:ℝ)^β)) * Real.exp (-c*(2:ℝ)^j)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, wsum k X β u ≤ D * wscale k X β u := by
  let b := 1-u/(k:ℝ)^β
  let T := (2/c) * (1-Real.exp (-c/2))⁻¹
  let P := C*(100:ℝ)^b
  have hP : 0 ≤ P := mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hT : 0 < T := by
    dsimp [T]
    have he : Real.exp (-c/2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact mul_pos (div_pos (by norm_num) hc) (inv_pos.mpr (sub_pos.mpr he))
  have hb : b ≤ 1 := sub_le_self _ (div_nonneg hu (Real.rpow_nonneg (by positivity) _))
  refine ⟨P*T + 1, by linarith [mul_nonneg hP hT.le], ?_⟩
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with X hX h2
  obtain ⟨J, A, hsum, hA⟩ := hX
  have hx : 1 < (X:ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hw : 0 ≤ wscale k X β u :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (Real.log_pos hx).le _)
  rw [hsum]
  calc
    _ ≤ ∑ j ∈ range J, (P*wscale k X β u) *
        (((2:ℝ)^j)^b * Real.exp (-c*(2:ℝ)^j)) := by
      apply sum_le_sum
      intro j hj
      have hj' := hA j hj
      rw [weighted_cutoff_scale hx] at hj'
      exact hj'.trans_eq (by dsimp [P,b]; ring)
    _ = (P*wscale k X β u) *
        (∑ j ∈ range J, ((2:ℝ)^j)^b * Real.exp (-c*(2:ℝ)^j)) := (mul_sum ..).symm
    _ ≤ (P*wscale k X β u)*T :=
      mul_le_mul_of_nonneg_left (shell_sum_bounded hb hc J) (mul_nonneg hP hw)
    _ = (P*T)*wscale k X β u := by ring
    _ ≤ (P*T+1)*wscale k X β u := by gcongr; linarith

#print axioms weighted_cutoff_scale
#print axioms weighted_upper_bound_of_shell_estimates
end Erdos394.Weighted

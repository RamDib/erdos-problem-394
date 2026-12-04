import ShiftUpperFromPrimeFirst
import ShiftPrimeFirst
import ShiftRealCutoff

open Filter Finset
namespace Erdos394

/-- The unconditional upper half of the sharp order for a nonnegative shift
alphabet containing zero. The implied constant may depend on its values. -/
theorem shift_strong_upper_nat {k : ℕ} [NeZero k] (S : ShiftAlphabet k) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, shiftSumNat S.digits n ≤ C * scale k n := by
  obtain ⟨C,h⟩ := ShiftUpperShell.upper_from_fin_prime_first S hk (shift_prime_power_first_mean S hk)
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with n hn hn2
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hl.le _)))

/-- Arbitrary real summation cutoffs for the prescribed finite shift set. -/
theorem shift_strong_upper_real (D : Finset ℕ) (h0 : 0 ∈ D) (hk : 2 ≤ D.card) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      shiftSum D X ≤ C * (X^2 / (Real.log X)^a D.card) := by
  letI : NeZero D.card := ⟨by omega⟩
  have h := shift_strong_upper_nat (ShiftAlphabet.ofFinset D h0) hk
  simp only [ShiftAlphabet.digits_ofFinset] at h
  obtain ⟨C,hC,hbound⟩ := h
  have hself : ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop,
      c*scale D.card n ≤ scale D.card n ∧ scale D.card n ≤ C*scale D.card n := by
    refine ⟨1,1,zero_lt_one,zero_lt_one,Eventually.of_forall ?_⟩
    simp
  obtain ⟨_,C₁,_,hC₁,hscale⟩ := sharpScale_real_cutoff (by omega : 1 ≤ D.card) (scale D.card) hself
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound
  refine ⟨C*C₁,mul_pos hC hC₁,?_⟩
  filter_upwards [hscale,eventually_ge_atTop (N:ℝ)] with X hX hXN
  exact (hN ⌊X⌋₊ (Nat.le_floor hXN)).trans ((mul_le_mul_of_nonneg_left hX.2 hC.le).trans_eq (mul_assoc _ _ _).symm)

end Erdos394
#print axioms Erdos394.shift_strong_upper_nat
#print axioms Erdos394.shift_strong_upper_real

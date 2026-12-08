import WeightedPrimeLower

/-! Unconditional lower bound in the weighted estimate (3.1), with a
larger admissible parameter rectangle than the local theorem requires. -/

open Finset Filter Erdos394.Lower Erdos394.ArithmeticMean
noncomputable section
namespace Erdos394.Weighted

theorem weighted_lower {k : ℕ} (hk : 0<k) {β u : ℝ}
    (hβ : 0≤β) (hβ2 : β≤2) (hu : 0<u) (hB2 : u/(k:ℝ)^β ≤ 2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, c*wscale k X β u ≤ wsum k X β u := by
  let B := u/(k:ℝ)^β
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hB : 0<B := div_pos hu (Real.rpow_pos_of_pos hk' _)
  obtain ⟨c,hc,hred⟩ := weighted_truncated_prime_mass β u hβ hu hk
    (div_pos (Real.log_pos (by norm_num : (1:ℝ)<4)) (by norm_num)) dyadicPrimesReal_eventually_many
  let K := (32:ℝ)^B * (Real.exp (5*B) * (3:ℝ)^(k+1) * 2)
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨c/K,div_pos hc hK,?_⟩
  filter_upwards [hred,eventually_ge_atTop (2^32:ℕ)] with X h hX
  have hx : (2:ℝ)^32 ≤ X := by exact_mod_cast hX
  have hl : 0<Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  let T := lowerModuli k ⌊(X:ℝ)^(1/4:ℝ)⌋₊
  have he := weighted_mass_log_cutoff k (X:ℝ) B β hB.le hB2 hβ hβ2 hx
  change (Real.log (X:ℝ))^B ≤ K * ∑ s ∈ T, cofactorWeight B β s at he
  have hs := h T (by
    intro s hm
    obtain ⟨hb,hsf,hpr⟩ := mem_filter.mp hm
    exact ⟨hsf,(Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)).1 (mem_Icc.mp hb).2,hpr⟩)
  apply le_trans _ hs
  change c/K*wscale k X β u ≤ c*(X:ℝ)^(1+β)/Real.log X * ∑ s ∈ T, cofactorWeight B β s
  calc
    _ = (c*(X:ℝ)^(1+β)/Real.log X) * ((Real.log (X:ℝ))^B/K) := by
      rw [wscale,Real.rpow_sub hl,Real.rpow_one]
      dsimp only [B]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hK).2 (by simpa only [mul_comm K] using he))
      (by positivity)

theorem weighted_lower_rectangle {k : ℕ} (hk : 0<k) {β u : ℝ}
    (hβ : 0≤β) (hβ2 : β≤2) (hu : 0<u) (hu2 : u ≤ 2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, c*wscale k X β u ≤ wsum k X β u := by
  have h1 : 1 ≤ (k:ℝ)^β := Real.one_le_rpow (by exact_mod_cast hk : (1:ℝ) ≤ k) hβ
  exact weighted_lower hk hβ hβ2 hu ((div_le_self hu.le h1).trans hu2)

#print axioms weighted_lower_rectangle
end Erdos394.Weighted

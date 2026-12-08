import UpperRankinShell
import ArithmeticTilt

/-! Fractional moments on a single rough fiber of the adaptive sieve.
The local CRT moment is retained explicitly. This file does not assume
or claim the (global) sharpened weighted estimate. -/
open Finset
open scoped BigOperators
namespace Erdos394.WeightedUpper
open Erdos394.UpperShell Erdos394.Selberg.Progressions
noncomputable section

/-- The fractional moment that has to be bounded by the CRT argument. -/
def fiberMoment {k s : ℕ} [NeZero s] (hk : 0 < k) (hs : 0 < s) (β : ℝ) : ℝ :=
  (∑ a : (ZMod s)ˣ, ((leastCoefficient hk hs (a : ZMod s).val : ℝ) / s)^β) / s.totient

private def key (s r : ℕ) : (ZMod s)ˣ :=
  if h : r.Coprime s then ZMod.unitOfCoprime r h else 1

private theorem key_val {s r : ℕ} (h : r.Coprime s) :
    ((key s r : (ZMod s)ˣ) : ZMod s) = r := by
  unfold key
  rw [dif_pos h,ZMod.coe_unitOfCoprime]

/-- Even after fixing an extra divisor of the rough part, every nonnegative
real moment is controlled by the corresponding reduced-class moment. -/
theorem rough_fiber_moment {k s d : ℕ} [NeZero s] (hk : 0 < k) (hs : 0 < s)
    (hd : 0 < d) (hds : d.Coprime s) (V : Finset ℕ)
    (Y z X β : ℝ) (hβ : 0 ≤ β) (hX : 1 ≤ X) (hY : 0 ≤ Y) (hz : 1 < z)
    (hfull : (s:ℝ)*d*Y ≤ X)
    (hzX : z ≤ X^(1/100 : ℝ)) (hYX : X^(1/3 : ℝ) ≤ Y/s)
    (hV : ∀ v ∈ V, 0 < v ∧ (v : ℝ) ≤ Y ∧ v.Coprime s ∧
       ∀ p : ℕ, p.Prime → p ∣ v → z < (p : ℝ)) :
    (∑ v ∈ V, (t k (s*(d*v)) : ℝ)^β) ≤
      3 * Y / Real.log z * X^β * fiberMoment hk hs β := by
  classical
  let u : (ZMod s)ˣ := key s d
  let B (a : (ZMod s)ˣ) : ℝ := (leastCoefficient hk hs (a : ZMod s).val : ℝ) / s
  let C := 3 * (Y / ((s.totient : ℝ) * Real.log z))
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hB (a : (ZMod s)ˣ) : 0 ≤ B a := by dsimp [B]; positivity
  have hφ : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
  have hlog := Real.log_pos hz
  have hx : 0 ≤ X := by linarith
  rw [← sum_fiberwise V (key s)]
  calc
    _ ≤ ∑ a : (ZMod s)ˣ, C * (X^β * B (u*a)^β) := by
      apply sum_le_sum
      intro a _
      let V' := V.filter (fun v => key s v = a)
      have hpart {v : ℕ} (hv : v ∈ V') := mem_filter.mp hv
      have hget {v : ℕ} (hv : v ∈ V') : (a : ZMod s) = (v : ZMod s) := by
        rw [← (hpart hv).2,key_val (hV v (hpart hv).1).2.2.1]
      have hsub : V' ⊆ roughProgressionReal Y s (a : ZMod s).val z := by
        intro v hv
        obtain ⟨hv0,hvY,_,hrough⟩ := hV v (hpart hv).1
        exact (mem_roughProgressionReal hY (by linarith)).mpr ⟨hv0,hvY,
          (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [ZMod.natCast_zmod_val,hget hv]),hrough⟩
      have hsize : (V'.card : ℝ) ≤ C :=
        (show (V'.card : ℝ) ≤ (roughProgressionReal Y s (a : ZMod s).val z).card by
          exact_mod_cast card_le_card hsub).trans (roughProgressionReal_card_le Y z s _ hX hs hz hzX hYX)
      have hbound (v : ℕ) (hv : v ∈ V') : (t k (s*(d*v)) : ℝ)^β ≤ X^β * B (u*a)^β := by
        obtain ⟨hv0,hvY,hvs,_⟩ := hV v (hpart hv).1
        have he : Nat.ModEq s (d*v) ((u*a : (ZMod s)ˣ) : ZMod s).val :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
            rw [ZMod.natCast_zmod_val,Units.val_mul,Nat.cast_mul,hget hv,key_val hds])
        have ht := t_split_le hk hs (Nat.mul_pos hd hv0) (hds.symm.mul_right hvs.symm) he
        rw [← Real.mul_rpow hx (hB _)]
        apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hβ
        have hvX := (mul_le_mul_of_nonneg_left hvY (show 0 ≤ (s:ℝ)*d by positivity)).trans hfull
        calc
          _ ≤ ((d : ℝ)*v)*(leastCoefficient hk hs ((u*a : (ZMod s)ˣ) : ZMod s).val : ℝ) := by exact_mod_cast ht
          _ = ((s:ℝ)*d*v)*B (u*a) := by dsimp [B]; field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hvX (hB _)
      change (∑ v ∈ V', _) ≤ _
      have hnn := mul_nonneg (Real.rpow_nonneg hx β) (Real.rpow_nonneg (hB (u*a)) β)
      exact (sum_le_sum hbound).trans (by simpa using (mul_le_mul_of_nonneg_right hsize hnn))
    _ = _ := by
      have hperm : (∑ a : (ZMod s)ˣ, B (u*a)^β) = ∑ a, B a ^ β :=
        Equiv.sum_comp (Equiv.mulLeft u) (fun a => B a ^ β)
      simp only [← mul_sum,hperm]
      change _ = _ * ((∑ a : (ZMod s)ˣ, B a ^ β) / s.totient)
      dsimp [C]
      field_simp
      ring

end
end Erdos394.WeightedUpper

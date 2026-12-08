import Prop2CountTransfer
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exponential decay of each deficient rank after summing over all its
valid configurations, at the scale k^(-m). -/
open Finset Filter MeasureTheory Topology
open scoped BigOperators
namespace Erdos394.CRTFourthMoment
open SaturatedRecovery
noncomputable section

private theorem strict_count_scale (k r m : ℕ) (ρ h : ℝ) :
    (((k:ℝ)^r)*ρ)^m*h^r = ρ^m*((k:ℝ)^m*h)^r := by
  simp only [mul_pow,← pow_mul]
  rw [Nat.mul_comm r m]
  ring

private theorem saturated_count_scale (k r m : ℕ) (hk : 0 < (k:ℝ)) (b h : ℝ) :
    (((k:ℝ)^r)*b)^m*h^(r+1) = (b/k)^m*((k:ℝ)^m*h)^(r+1) := by
  have hc : (b/(k:ℝ))^m*(k:ℝ)^m = b^m := by rw [← mul_pow,div_mul_cancel₀ _ hk.ne']
  rw [pow_succ ((k:ℝ)^m*h),mul_pow ((k:ℝ)^r) b,← pow_mul,Nat.mul_comm r m,pow_mul,
    mul_pow ((k:ℝ)^m) h,pow_succ h,← hc]
  ring

/-- A whole deficient rank contributes o(1), even after subtracting a
different independent-model main term for *each* valid tuple. This includes
the loss of main terms caused by the deficient tuples. -/
theorem count_deficient_rank_vanishes {k j r : ℕ} [NeZero k] (hk : 2 ≤ k) (hrj : r<j)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (p e : ∀ n, Fin (m n) → ℕ) (hp : ∀ n i, (p n i).Prime)
    (hq : ∀ n i, k ≤ p n i ^ e n i)
    (hc : ∀ n, Pairwise fun i l => (p n i ^ e n i).Coprime (p n l ^ e n l))
    (U : ℕ → Fin j → Set UnitAddCircle) (hU : ∀ n i, MeasurableSet (U n i))
    (h : ℕ → ℝ) (h0 : ∀ n, 0 ≤ h n) (h1 : ∀ᶠ n in atTop, h n ≤ 1)
    (H : ℝ) (_hH : 0 ≤ H) (hscale : ∀ᶠ n in atTop, (k:ℝ)^(m n)*h n ≤ H)
    (hmass : ∀ᶠ n in atTop, ∀ i, volume.real (U n i) ≤ h n)
    (harc : ∀ᶠ n in atTop, ∀ i, U n i ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (h n)) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η →
      Tendsto (fun n =>
        (∑ w ∈ validStrictWords k j (m n) r δ,
          |countHaarHit (p n) (e n) δ w.val (U n) - ∏ i, volume.real (U n i)|) +
        (∑ w ∈ saturatedValidWords k j (m n) r δ,
          |countHaarHit (p n) (e n) δ w.val (U n) - ∏ i, volume.real (U n i)|))
        atTop (𝓝 0) := by
  classical
  let b := (3/2:ℝ)
  have hb : 1 < b := by norm_num [b]
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hb0 : 0 ≤ b / k := by positivity
  have hb1 : b/(k:ℝ) < 1 := (div_lt_one hk0).mpr (by dsimp [b]; linarith)
  obtain ⟨η,ρ,hη,hρ,hρ1,cs⟩ := strictDigitWords_card k j r (by omega)
  obtain ⟨θ,hθ,ct⟩ := saturated_valid_card (k:=k) (j:=j) (r:=r) hb
  refine ⟨min η θ,lt_min hη hθ,?_⟩
  intro δ hδ hδη
  let K := (2:ℝ)^(k^j)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let strictBound (n : ℕ) := (K*(2*H^r))*ρ^(m n)
  let satBound (n : ℕ) := (K*(3*H^(r+1)))*(((m n:ℝ)+1)*(b/k)^(m n))
  have hs0 : Tendsto strictBound atTop (𝓝 0) := by
    simpa [strictBound] using (((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1).comp hm).const_mul (K*(2*H^r)))
  have ht' := (tendsto_self_mul_const_pow_of_lt_one hb0 hb1).add (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1)
  have ht0 : Tendsto satBound atTop (𝓝 0) := by
    simpa [satBound,add_mul,Function.comp_def] using ((ht'.comp hm).const_mul (K*(3*H^(r+1))))
  have hboth : Tendsto (fun n => strictBound n + satBound n) atTop (𝓝 0) := by simpa using hs0.add ht0
  apply squeeze_zero' (Eventually.of_forall (fun n => add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _))) _ hboth
  filter_upwards [h1,hscale,hmass,harc] with n h1n hsc hmn han
  have hh := h0 n
  let M := m n
  let x := h n
  have hx : 0 ≤ x := hh
  have hmj : (∏ i, volume.real (U n i)) ≤ x^j :=
    (prod_le_prod (fun _ _ => measureReal_nonneg) (fun i _ => hmn i)).trans_eq (by simp [x])
  have hn : 0 ≤ ∏ i, volume.real (U n i) := prod_nonneg (fun _ _ => measureReal_nonneg)
  have hcS : (validStrictWords k j M r δ).card ≤ (strictDigitWords k j M r δ).card :=
    card_le_card_of_injOn Subtype.val (fun w hw => (mem_filter.mp hw).2) Subtype.val_injective.injOn
  have cs' := (Nat.cast_le (α:=ℝ)).mpr hcS |>.trans (cs M δ hδ (hδη.trans (min_le_left _ _)))
  have ct' := ct M δ hδ (hδη.trans (min_le_right _ _))
  have hpow (u : ℕ) := pow_le_pow_left₀ (show 0 ≤ (k:ℝ)^M*x by positivity) hsc u
  apply add_le_add
  · have point (w : ValidColumnWords k j M) (hw : w ∈ validStrictWords k j M r δ) :
        |countHaarHit (p n) (e n) δ w.val (U n) - ∏ i, volume.real (U n i)| ≤ 2*x^r := by
      have hr : Module.finrank ℝ (frequentDigitSpan w.val δ) = r :=
        (mem_filter.mp ((mem_filter.mp hw).2 : w.val ∈ strictDigitWords k j M r δ)).2.1
      have V := countHaarHit_rank_bound (p n) (e n) (hp n) δ w.val (U n) (hU n) hmn
      rw [hr] at V
      have T := hmj.trans (pow_le_pow_of_le_one hx h1n hrj.le)
      rw [abs_le]
      constructor <;> linarith [countHaarHit_nonneg (p n) (e n) δ w.val (U n),show 0 ≤ x^r by positivity]
    have V := sum_le_sum (s:=validStrictWords k j M r δ) point
    simp only [sum_const,nsmul_eq_mul] at V
    refine V.trans ((mul_le_mul_of_nonneg_right cs' (by positivity)).trans ?_)
    change K * (((k:ℝ)^r)*ρ)^M * (2*x^r) ≤ (K*(2*H^r))*ρ^M
    calc
      _ = (K*2) * (ρ^M*((k:ℝ)^M*x)^r) := by rw [← strict_count_scale]; ring
      _ ≤ _ := by have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow r) (pow_nonneg hρ.le M)) (show 0 ≤ K*2 by positivity); linarith
  · have point (w : ValidColumnWords k j M) (hw : w ∈ saturatedValidWords k j M r δ) :
        |countHaarHit (p n) (e n) δ w.val (U n) - ∏ i, volume.real (U n i)| ≤ 3*((M:ℝ)+1)*x^(r+1) := by
      have V := countHaarHit_saturated hk hrj (p n) (e n) (hp n) (hq n) (hc n) hh (U n) (hU n) hmn han w hw
      have T := hmj.trans (pow_le_pow_of_le_one hx h1n (Nat.succ_le_of_lt hrj))
      have W : x^(r+1) ≤ ((M:ℝ)+1)*x^(r+1) :=
        le_mul_of_one_le_left (pow_nonneg hx _) (by linarith [Nat.cast_nonneg (α:=ℝ) M])
      change countHaarHit (p n) (e n) δ w.val (U n) ≤ 2*((M:ℝ)+1)*x^(r+1) at V
      rw [abs_le]
      have T' : (∏ i, volume.real (U n i)) ≤ ((M:ℝ)+1)*x^(r+1) := T.trans W
      set v : ℝ := ((M:ℝ)+1)*x^(r+1)
      have hv : 0 ≤ v := by dsimp [v]; positivity
      have hV : countHaarHit (p n) (e n) δ w.val (U n) ≤ 2*v := V.trans_eq (by dsimp [v]; ring)
      have h3 : 3*((M:ℝ)+1)*x^(r+1) = 3*v := by dsimp [v]; ring
      rw [h3]
      constructor <;> linarith only [hv,hV,hn,T',countHaarHit_nonneg (p n) (e n) δ w.val (U n)]
    have V := sum_le_sum (s:=saturatedValidWords k j M r δ) point
    simp only [sum_const,nsmul_eq_mul] at V
    refine V.trans ((mul_le_mul_of_nonneg_right ct' (by positivity)).trans ?_)
    change K * (((k:ℝ)^r)*b)^M * (3*((M:ℝ)+1)*x^(r+1)) ≤ (K*(3*H^(r+1)))*(((M:ℝ)+1)*(b/k)^M)
    calc
      _ = (K*3*((M:ℝ)+1)) * ((b/k)^M*((k:ℝ)^M*x)^(r+1)) := by rw [← saturated_count_scale k r M hk0]; ring
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow (r+1)) (pow_nonneg hb0 M))
          (show 0 ≤ K*3*((M:ℝ)+1) by positivity)
        linarith
end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.count_deficient_rank_vanishes

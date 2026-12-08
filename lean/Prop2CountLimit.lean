import Prop2CountAssembly
import Mathlib.Analysis.SpecialFunctions.Choose
import MomentScales

/-! The all-order local-configuration sum for actual original CRT units.
All estimates are uniform in the triangular array of prime powers. -/
open Finset Filter MeasureTheory Topology Asymptotics
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment
noncomputable section

theorem crt_word_sum_poisson_limit {k j : ℕ} [NeZero k] (hk : 2 ≤ k)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (p e : ∀ n, Fin (m n) → ℕ) (hp : ∀ n i, (p n i).Prime)
    (hq : ∀ n i, k ≤ p n i ^ e n i)
    (hc : ∀ n, Pairwise fun i l => (p n i ^ e n i).Coprime (p n l ^ e n l))
    (a b : Fin j → ℝ) (ha : ∀ r, 0 ≤ a r) (hab : ∀ r, a r ≤ b r) :
    Tendsto (fun n => ∑ w : ValidColumnWords k j (m n),
      crtTupleHit k (fun i => p n i ^ e n i) (validRow w)
        (fun t => circleArc (a t / ((k^(m n)-1:ℕ):ℝ)) (b t / ((k^(m n)-1:ℕ):ℝ))))
      atTop (𝓝 (∏ t, (b t-a t))) := by
  classical
  let L (n : ℕ) := k^(m n) - 1
  let q (n : ℕ) (i : Fin (m n)) := p n i ^ e n i
  let C := ∑ r, b r
  have hb (r) : 0 ≤ b r := (ha r).trans (hab r)
  have hC : 0 ≤ C := sum_nonneg (fun r _ => hb r)
  have hc' (r) : b r ≤ C := single_le_sum (fun t _ => hb t) (mem_univ r)
  let h (n : ℕ) := C / (L n:ℝ)
  let U (n : ℕ) (r : Fin j) := circleArc (a r / (L n:ℝ)) (b r / (L n:ℝ))
  have hU (n r) : MeasurableSet (U n r) := measurableSet_circleArc _ _
  have hLnat : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [((Nat.tendsto_pow_atTop_atTop_of_one_lt (by omega : 1<k)).comp hm).eventually_ge_atTop (N+1)] with n hn
    change N ≤ k^(m n)-1
    change N+1 ≤ k^(m n) at hn
    omega
  have hLreal : Tendsto (fun n => (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hLnat
  have hLpos := hLreal.eventually_gt_atTop 0
  have h0 (n : ℕ) : 0 ≤ h n := div_nonneg hC (Nat.cast_nonneg _)
  have hlim : Tendsto h atTop (𝓝 0) := tendsto_const_nhds.div_atTop hLreal
  have h1 := hlim.eventually_le_const (by norm_num : (0:ℝ)<1)
  have hsc : ∀ᶠ n in atTop, (k:ℝ)^(m n)*h n ≤ 2*C := by
    filter_upwards [hm.eventually_gt_atTop 0,hLpos] with n hn hL
    have V := firstHit_scale_le hk hn (h0 n)
    change (k:ℝ)^(m n)*h n ≤ 2*((L n:ℝ)*(C/(L n:ℝ))) at V
    rw [show (L n:ℝ)*(C/(L n:ℝ)) = C by field_simp [ne_of_gt hL]] at V
    exact V
  have mass : ∀ᶠ n in atTop, ∀ r, volume.real (U n r) = (b r-a r)/(L n:ℝ) := by
    filter_upwards [h1,hLpos] with n h1n hL r
    have hbn : b r/(L n:ℝ) ≤ 1 := (div_le_div_of_nonneg_right (hc' r) hL.le).trans h1n
    dsimp only [U]
    rw [measureReal_def,circleArc_mass (div_nonneg (ha r) hL.le) hbn,ENNReal.toReal_ofReal,
      ← sub_div]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (hab r) hL.le)
  have hmass : ∀ᶠ n in atTop, ∀ r, volume.real (U n r) ≤ h n := by
    filter_upwards [mass] with n hn r
    rw [hn]
    exact div_le_div_of_nonneg_right (by linarith [hc' r,ha r]) (Nat.cast_nonneg _)
  have harc (n r) : U n r ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (h n) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,⟨(div_nonneg (ha r) (Nat.cast_nonneg _)).trans hz.1.le,
      hz.2.trans (div_le_div_of_nonneg_right (hc' r) (Nat.cast_nonneg _))⟩,rfl⟩
  obtain ⟨δ,hδ,hH⟩ := count_haar_total_discrepancy hk m hm p e hp hq hc U hU h h0 h1
    (2*C) (by positivity) hsc hmass (Eventually.of_forall harc)
  let V (n : ℕ) (w : ValidColumnWords k j (m n)) := crtTupleHit k (q n) (validRow w) (U n)
  let G (n : ℕ) (w : ValidColumnWords k j (m n)) := countHaarHit (p n) (e n) δ w.val (U n)
  let s (n : ℕ) := ∏ i, volume.real (U n i)
  have hD := count_total_transfer_vanishes hk m hm δ hδ p e hp hq hc
    (fun n r => a r/(L n:ℝ)) (fun n r => b r/(L n:ℝ))
  have Ht : Tendsto (fun n => (∑ w, |V n w-G n w|) + ∑ w, |G n w-s n|) atTop (𝓝 0) := by
    simpa only [zero_add] using hD.add hH
  have herror : Tendsto (fun n => (∑ w, V n w) - ∑ _w : ValidColumnWords k j (m n), s n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ Ht
    apply Eventually.of_forall
    intro n
    rw [Real.norm_eq_abs,← sum_sub_distrib,←sum_add_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro w _
    have hT := abs_add_le (V n w-G n w) (G n w-s n)
    rwa [sub_add_sub_cancel] at hT
  have ratio : Tendsto (fun n => ((L n).descFactorial j:ℝ) / (L n:ℝ)^j) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one ?_ |>.mp (isEquivalent_descFactorial j)).comp hLnat
    filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
    exact pow_ne_zero _ (by exact_mod_cast ht.ne')
  have main : Tendsto (fun n => ∑ _w : ValidColumnWords k j (m n), s n) atTop (𝓝 (∏ t, (b t-a t))) := by
    apply (show Tendsto (fun n => (((L n).descFactorial j:ℝ) / (L n:ℝ)^j) * ∏ t, (b t-a t)) atTop _ from
      by simpa using ratio.mul_const (∏ t, (b t-a t))).congr'
    filter_upwards [mass] with n hn
    have hw : Fintype.card (ValidColumnWords k j (m n)) = (L n).descFactorial j := by
      rw [Fintype.card_congr (countWordEquiv k j (m n)),Fintype.card_embedding_eq,Fintype.card_fin,card_nonzeroWord,Fintype.card_fin]
    simp only [sum_const,card_univ,nsmul_eq_mul,hw,s,hn,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
    ring
  simpa only [sub_add_cancel,zero_add] using herror.add main
end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.crt_word_sum_poisson_limit

import Prop2CountDecay

/-! Summing over all full- and deficient-rank configurations, and over
all geometric coupling errors. -/
open Finset Filter MeasureTheory Topology
open scoped BigOperators
namespace Erdos394.CRTFourthMoment
open SaturatedRecovery
noncomputable section

private theorem rank_cover_sum {k j m : ℕ} [NeZero k] (δ : ℝ)
    (F : ValidColumnWords k j m → ℝ) (hn : ∀ w, 0 ≤ F w)
    (hz : ∀ w, Module.finrank ℝ (frequentDigitSpan w.val δ) = j → F w = 0) :
    (∑ w, F w) ≤ ∑ r ∈ range j,
      ((∑ w ∈ validStrictWords k j m r δ, F w) + (∑ w ∈ saturatedValidWords k j m r δ, F w)) := by
  classical
  let T (r : ℕ) (w : ValidColumnWords k j m) :=
    (if w ∈ validStrictWords k j m r δ then F w else 0) +
    (if w ∈ saturatedValidWords k j m r δ then F w else 0)
  have hT (r) (w) : 0 ≤ T r w := by dsimp [T]; split_ifs <;> simp_all
  have h (w : ValidColumnWords k j m) : F w ≤ ∑ r ∈ range j, T r w := by
    let W := frequentDigitSpan w.val δ
    let r := Module.finrank ℝ W
    have hle : r ≤ j := by simpa [r,Module.finrank_pi] using Submodule.finrank_le W
    by_cases he : r=j
    · rw [hz w he]
      exact sum_nonneg (fun s _ => hT s w)
    · refine le_trans (b:=T r w) ?_ (single_le_sum (fun s _ => hT s w) (mem_range.mpr (lt_of_le_of_ne hle he)))
      have hcard := gridPoints_card_le_rank (realDigitGrid k) W
      have hg : (realDigitGrid k).card = k := by
        rw [realDigitGrid,card_image_of_injective _ (fun _ _ h => Fin.ext (Nat.cast_injective h)),card_univ,Fintype.card_fin]
      rw [hg] at hcard
      rcases lt_or_eq_of_le hcard with hs | hs
      · have hh : w ∈ validStrictWords k j m r δ := by
          simp only [validStrictWords,strictDigitWords,mem_filter,mem_univ,true_and]
          exact ⟨rfl,hs⟩
        dsimp only [T]
        rw [if_pos hh]
        exact le_add_of_nonneg_right (by split <;> simp_all)
      · have hh : w ∈ saturatedValidWords k j m r δ := by
          simp only [saturatedValidWords,mem_filter,mem_univ,true_and]
          exact ⟨rfl,hs⟩
        dsimp only [T]
        rw [if_pos hh]
        exact le_add_of_nonneg_left (by split <;> simp_all)
  refine (sum_le_sum (s:=univ) (fun w _ => h w)).trans_eq ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [T,sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter]

private theorem finite_small_threshold (S : Finset ℕ) (P : ℕ → ℝ → Prop)
    (h : ∀ r ∈ S, ∃ η : ℝ, 0<η ∧ ∀ δ, 0<δ → δ≤η → P r δ) :
    ∃ η : ℝ, 0<η ∧ ∀ δ, 0<δ → δ≤η → ∀ r ∈ S, P r δ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert r S hnot ih =>
    obtain ⟨η,hη,hη'⟩ := h r (mem_insert_self _ _)
    obtain ⟨θ,hθ,hθ'⟩ := ih (fun t ht => h t (mem_insert_of_mem ht))
    refine ⟨min η θ,lt_min hη hθ,?_⟩
    intro δ hδ hsmall t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hη' _ hδ (hsmall.trans (min_le_left _ _))
    · exact hθ' _ hδ (hsmall.trans (min_le_right _ _)) _ ht

theorem count_haar_total_discrepancy {k j : ℕ} [NeZero k] (hk : 2 ≤ k)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (p e : ∀ n, Fin (m n) → ℕ) (hp : ∀ n i, (p n i).Prime)
    (hq : ∀ n i, k ≤ p n i ^ e n i)
    (hc : ∀ n, Pairwise fun i l => (p n i ^ e n i).Coprime (p n l ^ e n l))
    (U : ℕ → Fin j → Set UnitAddCircle) (hU : ∀ n i, MeasurableSet (U n i))
    (h : ℕ → ℝ) (h0 : ∀ n, 0 ≤ h n) (h1 : ∀ᶠ n in atTop, h n ≤ 1)
    (H : ℝ) (hH : 0 ≤ H) (hscale : ∀ᶠ n in atTop, (k:ℝ)^(m n)*h n ≤ H)
    (hmass : ∀ᶠ n in atTop, ∀ i, volume.real (U n i) ≤ h n)
    (harc : ∀ᶠ n in atTop, ∀ i, U n i ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (h n)) :
    ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun n => ∑ w : ValidColumnWords k j (m n),
      |countHaarHit (p n) (e n) δ w.val (U n) - ∏ i, volume.real (U n i)|)
      atTop (𝓝 0) := by
  classical
  let F (δ : ℝ) (n : ℕ) (w : ValidColumnWords k j (m n)) :=
    |countHaarHit (p n) (e n) δ w.val (U n) - ∏ i, volume.real (U n i)|
  let P (r : ℕ) (δ : ℝ) := Tendsto (fun n =>
    (∑ w ∈ validStrictWords k j (m n) r δ, F δ n w) +
    (∑ w ∈ saturatedValidWords k j (m n) r δ, F δ n w)) atTop (𝓝 0)
  obtain ⟨δ,hδ,Hδ⟩ := finite_small_threshold (range j) P (fun r hr =>
    count_deficient_rank_vanishes hk (mem_range.mp hr) m hm p e hp hq hc U hU h h0 h1 H hH hscale hmass harc)
  refine ⟨δ,hδ,?_⟩
  have hlim := tendsto_finset_sum (range j) (fun r hr => Hδ δ hδ le_rfl r hr)
  apply squeeze_zero (fun _ => sum_nonneg (fun _ _ => abs_nonneg _)) _ (by simpa using hlim)
  intro n
  apply rank_cover_sum δ (F δ n) (fun _ => abs_nonneg _)
  intro w hw
  dsimp [F]
  rw [countHaarHit_full (p n) (e n) (hp n) δ w.val (U n) (hU n) hw,sub_self,abs_zero]

theorem count_total_transfer_vanishes {k j : ℕ} [NeZero k] (hk : 2 ≤ k)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (δ : ℝ) (hδ : 0 < δ)
    (p e : ∀ n, Fin (m n) → ℕ) (hp : ∀ n i, (p n i).Prime)
    (hq : ∀ n i, k ≤ p n i ^ e n i)
    (hc : ∀ n, Pairwise fun i l => (p n i ^ e n i).Coprime (p n l ^ e n l))
    (a b : ℕ → Fin j → ℝ) :
    Tendsto (fun n => ∑ w : ValidColumnWords k j (m n),
      |crtTupleHit k (fun i => p n i ^ e n i) (validRow w) (fun t => circleArc (a n t) (b n t)) -
       countHaarHit (p n) (e n) δ w.val (fun t => circleArc (a n t) (b n t))|)
      atTop (𝓝 0) := by
  classical
  let B := k^j+1
  have hkpow : 0 < k^j := pow_pos (by omega) _
  obtain ⟨C,hC,hW⟩ := frequent_rows_weight_geometric k j B (by omega) (by dsimp [B]; omega) δ hδ
  have hb : (0:ℝ) < B := by dsimp [B]; positivity
  have hr : (k^j:ℝ) / B < 1 := (div_lt_one hb).mpr (by dsimp [B]; norm_cast; omega)
  have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (k^j:ℝ)/B by positivity) hr).comp hm).const_mul (4*C)
  apply squeeze_zero' (Eventually.of_forall (fun n => sum_nonneg (fun _ _ => abs_nonneg _))) _ (by simpa only [mul_zero,Function.comp_def] using hl)
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  have he (i) : 0 < e n i := by
    by_contra! h
    have he' : e n i = 0 := Nat.eq_zero_of_le_zero h
    have := hq n i
    simp [he'] at this
    omega
  have hQ (i) : 1 < p n i^e n i := lt_of_lt_of_le (by omega : 1<k) (hq n i)
  have point (w : ValidColumnWords k j (m n)) :=
    (count_tuple_haar_transfer (p n) (e n) (hp n) (hc n) δ w (a n) (b n)
      (fun v => frequent_coupling_modulus_gt_one (by omega) hn δ hδ w.val v _ hQ)).trans
      (mul_le_mul_of_nonneg_left (hW _ w.val (p n) (e n) (hp n) he (hc n)) (by norm_num))
  have H := sum_le_sum (s:=univ) (fun w _ => point w)
  simp only [sum_const,card_univ,nsmul_eq_mul] at H
  have hcard : Fintype.card (ValidColumnWords k j (m n)) ≤ (k^j)^(m n) := by
    simpa [DigitColumn,Fintype.card_fun] using Fintype.card_le_of_injective
      (Subtype.val : ValidColumnWords k j (m n) → Fin (m n) → DigitColumn k j) Subtype.val_injective
  apply H.trans
  calc
    _ ≤ ((k:ℝ)^j)^(m n) * (4*(C/(B:ℝ)^(m n))) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by rw [div_pow]; ring

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.count_haar_total_discrepancy
#print axioms Erdos394.CRTFourthMoment.count_total_transfer_vanishes

import Prop2CRTEndpoints

/-! Finite twists may hit endpoints exactly. Their probability tends to
zero at each fixed rescaled coordinate; this is proved from the first
arithmetic moment, not by assuming that the discrete model has no atoms. -/
open Finset Filter Topology MeasureTheory Set
namespace Erdos394.CRTFourthMoment
noncomputable section

abbrev originalTestPhase {k m : ℕ} [NeZero k] (q : Fin m → ℕ)
    (u : ∀ i, ↥(unitResidues (q i))) (b : NonzeroWord (Fin m) k) : UnitAddCircle :=
  ∑ i, (b.val i).val • originalUnitPhase q u i

def hitsScaledPoint {k m : ℕ} [NeZero k] (q : Fin m → ℕ) (c : ℝ) :
    Set (∀ i, ↥(unitResidues (q i))) :=
  {u | ∃ b : NonzeroWord (Fin m) k, originalTestPhase q u b = ((c/labelScale k m:ℝ):UnitAddCircle)}

theorem crt_endpoint_hit_vanishes (k : ℕ) [NeZero k] (hk : 2 ≤ k) (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (q : ∀ n, Fin (m n) → ℕ) (hq : ∀ n i, 0 < q n i)
    (hpair : ∀ n, Pairwise fun i j => (q n i).Coprime (q n j)) (hd : ∀ n i, k ≤ q n i)
    (H : OrderedArcLimits k m q) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => (Measure.pi (fun i => uniformUnitMeasure (q n i))).real
      (hitsScaledPoint (k:=k) (q n) c)) atTop (𝓝 0) := by
  classical
  rcases hc.eq_or_lt with hz|hc
  · subst c
    have he (n : ℕ) : hitsScaledPoint (k:=k) (q n) 0 = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.2
      rintro u ⟨w,hw⟩
      exact original_nonzero_phase (q n) (hq n) (hpair n) (hd n) u w (by simpa [originalTestPhase] using hw)
    simp [he]
  let μ n := Measure.pi (fun i => uniformUnitMeasure (q n i))
  letI (n : ℕ) (i : Fin (m n)) : IsProbabilityMeasure (uniformUnitMeasure (q n i)) :=
    SaturatedRecovery.unit_probability _ (hq n i)
  have hL := labelScale_tendsto hk m hm
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg, ?_⟩
  intro ε hε
  let a := max 0 (c-ε/2)
  have ha : 0 ≤ a := le_max_left _ _
  have hac : a < c := max_lt hc (by linarith)
  have hε' : c-a < ε := by have := le_max_right (0:ℝ) (c-ε/2); dsimp [a]; linarith
  have H' := crt_mixed_choose_of_row_limits (R:=Unit) k m q hL H (fun _ => a) (fun _ => c)
    (fun _ => ha) (fun _ => hac.le) (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ => 1)
  simp only [Fintype.prod_unique,Nat.choose_one_right,pow_one,Nat.factorial_one,Nat.cast_one,div_one] at H'
  filter_upwards [hL.eventually_gt_atTop 0,H'.eventually_lt_const hε'] with n hn hn'
  let B := circleArc (a/labelScale k (m n)) (c/labelScale k (m n))
  have he (u) : (hitsScaledPoint (k:=k) (q n) c).indicator (fun _ => (1:ℝ)) u ≤
      (crtWordCount k (q n) B u : ℝ) := by
    by_cases hu : u ∈ hitsScaledPoint (k:=k) (q n) c
    · rw [Set.indicator_of_mem hu]
      obtain ⟨w,hw⟩ := hu
      have hp : 0 < crtWordCount k (q n) B u := by
        unfold crtWordCount
        apply Finset.card_pos.mpr
        exact ⟨w,mem_filter.mpr ⟨Finset.mem_univ _,⟨_,⟨(div_lt_div_iff_of_pos_right hn).2 hac,le_rfl⟩,hw.symm⟩⟩⟩
      exact_mod_cast hp
    · rw [Set.indicator_of_not_mem hu]
      positivity
  have hh := integral_mono (μ:=μ n) Integrable.of_finite Integrable.of_finite he
  rw [← integral_indicator_one (μ:=μ n) ((Set.toFinite (hitsScaledPoint (k:=k) (q n) c)).measurableSet)]
  exact hh.trans_lt hn'

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.crt_endpoint_hit_vanishes

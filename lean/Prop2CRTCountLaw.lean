import Prop2CountTransfer
import Prop2PoissonVariation
import Prop2TwistedLimit

/-! The exact endpoint interface between ordered valid-column estimates and
the univariate and multivariate laws of the original finite CRT point counts.
Disjointness is required for the (unscaled) test intervals, not falsely
assumed on the circle for every small dimension. -/
open Finset Filter Topology MeasureTheory Set ProbabilityTheory
namespace Erdos394.CRTFourthMoment
noncomputable section

abbrev labelScale (k m : ℕ) : ℝ := ((k^m-1:ℕ):ℝ)

/-- The geometric input does not require the row windows to be distinct:
they are deliberately repeated in mixed factorial moments. -/
def OrderedArcLimits (k : ℕ) [NeZero k] (m : ℕ → ℕ) (q : ∀ n, Fin (m n) → ℕ) : Prop :=
  ∀ (j : ℕ) (a b : Fin j → ℝ), (∀ r, 0 ≤ a r) → (∀ r, a r ≤ b r) →
    Tendsto (fun n => ∑ w : ValidColumnWords k j (m n),
      crtTupleHit k (q n) (validRow w)
        (fun r => circleArc (a r / labelScale k (m n)) (b r / labelScale k (m n))))
      atTop (𝓝 (∏ r, (b r - a r)))

/-- Reindex globally distinct row labels without introducing any symmetry
factor: the rows here are ordered, as required for descending factorials. -/
private theorem crt_sum_equiv_rows {T : Type*} [Fintype T]
    (k d : ℕ) [NeZero k] (q : Fin d → ℕ) (U : T → Set UnitAddCircle) :
    ∑ row : T ↪ NonzeroWord (Fin d) k, crtTupleHit k q row U =
    ∑ w : ValidColumnWords k (Fintype.card T) d, crtTupleHit k q (validRow w)
      (fun r => U ((Fintype.equivFin T).symm r)) := by
  classical
  let E := Fintype.equivFin T
  let W := (countWordEquiv k (Fintype.card T) d).trans
    (Equiv.embeddingCongr E.symm (Equiv.refl (NonzeroWord (Fin d) k)))
  symm
  apply Fintype.sum_equiv W
  intro w
  unfold crtTupleHit
  congr 1
  funext u
  apply Fintype.prod_equiv E.symm
  intro r
  change _ = (U (E.symm r)).indicator _ _
  simp [W,countWordEquiv,countEmbWord,Equiv.embeddingCongr,E]

private theorem scaled_arcs_disjoint {R : Type*} {a b : R → ℝ}
    (h0 : ∀ r, 0 ≤ a r)
    (hd : ∀ c d y, y ∈ Set.Ioc (a c) (b c) → y ∈ Set.Ioc (a d) (b d) → c=d)
    {L : ℝ} (hL : 0 < L) (hb : ∀ r, b r ≤ L) :
    ∀ c d z, z ∈ circleArc (a c/L) (b c/L) → z ∈ circleArc (a d/L) (b d/L) → c=d := by
  rintro c d _ ⟨v,hv,rfl⟩ ⟨w,hw,he⟩
  have hl {i : R} {u : ℝ} (hu : u ∈ Set.Ioc (a i/L) (b i/L)) :
      u ∈ Set.Ioc 0 (0+1:ℝ) := ⟨(div_nonneg (h0 _) hL.le).trans_lt hu.1,
        by simpa using hu.2.trans ((div_le_one hL).mpr (hb _))⟩
  let w' : Set.Ioc (0:ℝ) (0+1) := ⟨w,hl hw⟩
  let v' : Set.Ioc (0:ℝ) (0+1) := ⟨v,hl hv⟩
  have he' : w' = v' := (AddCircle.equivIoc (1:ℝ) 0).symm.injective he
  have hh : w = v := congrArg Subtype.val he' 
  rw [hh] at hw
  exact hd c d (v*L) ⟨(div_lt_iff₀ hL).mp hv.1,(le_div_iff₀ hL).mp hv.2⟩
    ⟨(div_lt_iff₀ hL).mp hw.1,(le_div_iff₀ hL).mp hw.2⟩

/-- Each fixed mixed binomial moment converges to the independent-product
intensity, in the actual CRT counting model for the indicated disjoint windows. -/
theorem crt_mixed_choose_of_row_limits {R : Type*} [Fintype R]
    (k : ℕ) [NeZero k] (m : ℕ → ℕ) (q : ∀ n, Fin (m n) → ℕ)
    (hscale : Tendsto (fun n => labelScale k (m n)) atTop atTop)
    (H : OrderedArcLimits k m q) (a b : R → ℝ) (ha : ∀ r, 0 ≤ a r) (hab : ∀ r, a r ≤ b r)
    (hd : ∀ c d y, y ∈ Set.Ioc (a c) (b c) → y ∈ Set.Ioc (a d) (b d) → c=d)
    (s : R → ℕ) :
    Tendsto (fun n => ∫ u, ∏ r, ((crtWordCount k (q n)
      (circleArc (a r/labelScale k (m n)) (b r/labelScale k (m n))) u).choose (s r) : ℝ)
      ∂Measure.pi (fun i => uniformUnitMeasure (q n i))) atTop
        (𝓝 (∏ r, (b r - a r)^(s r)/((s r).factorial:ℝ))) := by
  classical
  let T := Σ c, Fin (s c)
  let E := Fintype.equivFin T
  let A (r : Fin (Fintype.card T)) := a (E.symm r).1
  let B (r : Fin (Fintype.card T)) := b (E.symm r).1
  let U n c := circleArc (a c/labelScale k (m n)) (b c/labelScale k (m n))
  let c₀ := ∏ r, ((s r).factorial : ℝ)
  have hc₀ : c₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => by positivity
  have H' := H _ A B (fun r => ha _) (fun r => hab _)
  have Hp : ∏ r, (B r - A r) = ∏ r, (b r-a r)^(s r) := by
    calc
      _ = ∏ t : T, (b t.1 - a t.1) := Fintype.prod_equiv E.symm _ _ (fun _ => rfl)
      _ = _ := by simp [T,Fintype.prod_sigma]
  have hlarge : ∀ᶠ n in atTop, 0 < labelScale k (m n) ∧ ∀ r, b r ≤ labelScale k (m n) := by
    exact (hscale.eventually_gt_atTop 0).and (Filter.eventually_all.mpr (fun r => hscale.eventually_ge_atTop (b r)))
  have Hraw : Tendsto (fun n => ∫ u, ∏ r,
        ((crtWordCount k (q n) (U n r) u).descFactorial (s r) : ℝ)
        ∂Measure.pi (fun i => uniformUnitMeasure (q n i))) atTop
      (𝓝 (∏ r, (b r-a r)^(s r))) := by
    rw [← Hp]
    refine H'.congr' ?_
    filter_upwards [hlarge] with n hn
    rw [crt_mixed_factorial_eq_tuples k (q n) s (U n) (scaled_arcs_disjoint ha hd hn.1 hn.2)]
    exact (crt_sum_equiv_rows k (m n) (q n) (fun t : T => U n t.1)).symm
  have hdiv := Hraw.div_const c₀
  have he (n : ℕ) : (∫ u, ∏ r,
       ((crtWordCount k (q n) (U n r) u).descFactorial (s r) : ℝ)
        ∂Measure.pi (fun i => uniformUnitMeasure (q n i)))/c₀ =
      ∫ u, ∏ r, ((crtWordCount k (q n) (U n r) u).choose (s r):ℝ)
        ∂Measure.pi (fun i => uniformUnitMeasure (q n i)) := by
    simp_rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,Finset.prod_mul_distrib,integral_const_mul]
    exact mul_div_cancel_left₀ _ hc₀
  rw [show (∏ r, (b r-a r)^(s r))/c₀ = ∏ r, (b r-a r)^(s r)/((s r).factorial:ℝ) from (Finset.prod_div_distrib ..).symm] at hdiv
  simpa only [he] using hdiv

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.crt_mixed_choose_of_row_limits

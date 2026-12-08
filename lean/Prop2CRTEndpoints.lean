import Prop2CRTCountLaw

/-! Original CRT point-process and normalized-first-hit endpoints.
The single input `OrderedArcLimits` is expressed only as an arithmetic sum
over valid column words, never as a hypothesis about a limit law. -/
open Finset Filter Topology MeasureTheory Set ProbabilityTheory
namespace Erdos394.CRTFourthMoment
noncomputable section

theorem labelScale_tendsto {k : ℕ} (hk : 2 ≤ k) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => labelScale k (m n)) atTop atTop := by
  have H : Tendsto (fun n => ((m n):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  apply tendsto_atTop_mono _ H
  intro n
  have h : m n < k^(m n) := (Nat.lt_two_pow_self (n:=m n)).trans_le (Nat.pow_le_pow_left hk _)
  exact_mod_cast (by omega : m n ≤ k ^ m n - 1)

theorem scaledClosedCount_eq_crtWordCount {k m : ℕ} [NeZero k] (q : Fin m → ℕ)
    (u : ∀ i, ↥(unitResidues (q i))) (x : ℝ) (hL : 0 < labelScale k m)
    (hx : x ≤ labelScale k m) :
    scaledClosedCount (k:=k) q u x =
      crtWordCount k q (circleArc 0 (x/labelScale k m)) u := by
  classical
  unfold scaledClosedCount crtWordCount
  apply congrArg Finset.card
  ext w
  simp only [mem_filter, Finset.mem_univ,true_and]
  let z := ∑ i, (w.val i).val • originalUnitPhase q u i
  let rep := AddCircle.equivIoc (1:ℝ) 0 z
  have hc : ((rep.val:ℝ):UnitAddCircle) = z := (AddCircle.equivIoc (1:ℝ) 0).symm_apply_apply z
  change labelScale k m * rep.val ≤ x ↔ z ∈ _
  rw [mul_comm,← le_div_iff₀ hL]
  constructor
  · intro hv
    exact ⟨rep.val,⟨rep.property.1,hv⟩,hc⟩
  · rintro ⟨y,hy,he⟩
    let y' : Set.Ioc (0:ℝ) (0+1) := ⟨y,hy.1,by simpa using hy.2.trans ((div_le_one hL).2 hx)⟩
    have hh : y' = rep := (AddCircle.equivIoc (1:ℝ) 0).symm.injective (he.trans hc.symm)
    exact (show y = rep.val from congrArg Subtype.val hh) ▸ hy.2

/-- Joint convergence in total variation for the original CRT window counts,
with disjoint half-open unscaled windows (zero intensity is allowed). -/
theorem actual_crt_poisson_of_ordered_limits {R : Type*} [Fintype R] (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (p e : ∀ n, Fin (m n) → ℕ)
    (hp : ∀ n i, (p n i).Prime)
    (H : OrderedArcLimits k m (fun n i => p n i ^ e n i))
    (a b : R → ℝ) (ha : ∀ r, 0 ≤ a r) (hab : ∀ r, a r ≤ b r)
    (hd : ∀ c d y, y ∈ Set.Ioc (a c) (b c) → y ∈ Set.Ioc (a d) (b d) → c=d) :
    let μ n := Measure.pi (fun i => uniformUnitMeasure (p n i ^ e n i))
    let N n u (r : R) := crtWordCount k (fun i => p n i ^ e n i)
      (circleArc (a r/labelScale k (m n)) (b r/labelScale k (m n))) u
    Tendsto (fun n => ∑' s : R → ℕ, |(Measure.map (N n) (μ n)).real {s} -
      (Measure.pi fun r => poissonMeasure ⟨b r-a r,sub_nonneg.mpr (hab r)⟩).real {s}|) atTop (𝓝 0) := by
  dsimp only
  let q (n : ℕ) (i : Fin (m n)) := p n i ^ e n i
  let Ω (n : ℕ) := ∀ i, ↥(unitResidues (q n i))
  let μ (n : ℕ) : Measure (Ω n) := Measure.pi (fun i => uniformUnitMeasure (q n i))
  letI (n : ℕ) (i : Fin (m n)) : IsProbabilityMeasure (uniformUnitMeasure (q n i)) :=
    SaturatedRecovery.unit_probability _ (pow_pos (hp n i).pos _)
  letI (n : ℕ) : IsProbabilityMeasure (μ n) := by dsimp [μ]; infer_instance
  exact mixed_binomial_moments_imply_poisson_l1 atTop Ω μ
    (fun n u r => crtWordCount k (q n) (circleArc (a r/labelScale k (m n)) (b r/labelScale k (m n))) u)
    (fun r => ⟨b r-a r,sub_nonneg.mpr (hab r)⟩)
    (crt_mixed_choose_of_row_limits k m q (labelScale_tendsto hk m hm) H a b ha hab hd)

/-- The same row-sum estimate gives the exponential first-hit survival
function and convergence of E(LF) to one. -/
theorem actual_crt_first_of_ordered_limits (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (m : ℕ → ℕ) [∀ n, Nonempty (NonzeroWord (Fin (m n)) k)] (hm0 : ∀ n, 0 < m n)
    (hm : Tendsto m atTop atTop) (p e : ∀ n, Fin (m n) → ℕ)
    (hp : ∀ n i, (p n i).Prime) (hd : ∀ n i, k ≤ p n i ^ e n i)
    (hc : ∀ n, Pairwise (fun i j => (p n i ^ e n i).Coprime (p n j ^ e n j)))
    (H : OrderedArcLimits k m (fun n i => p n i ^ e n i)) :
    (∀ x : ℝ, 0 < x → Tendsto (fun n =>
      (Measure.pi (fun i => uniformUnitMeasure (p n i ^ e n i))).real
      {u | x < labelScale k (m n) * originalFirst (k:=k) (fun i => p n i ^ e n i) u})
      atTop (𝓝 (Real.exp (-x)))) ∧
    Tendsto (fun n => ∫ u, labelScale k (m n)*originalFirst (k:=k) (fun i => p n i ^ e n i) u
         ∂Measure.pi (fun i => uniformUnitMeasure (p n i ^ e n i))) atTop (𝓝 1) := by
  apply twisted_limits_of_binomial_moments k hk m hm0 p e hp hd hc
  intro x hx j
  let q (n : ℕ) (i : Fin (m n)) := p n i ^ e n i
  have hL := labelScale_tendsto hk m hm
  have H' := crt_mixed_choose_of_row_limits (R:=Unit) k m q hL H (fun _ => 0) (fun _ => x)
    (fun _ => le_rfl) (fun _ => hx.le) (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ => j)
  simp only [zero_div,sub_zero,Fintype.prod_unique] at H'
  apply H'.congr'
  filter_upwards [hL.eventually_gt_atTop 0,hL.eventually_ge_atTop x] with n hn hn'
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  exact congrArg (fun t : ℕ => (t.choose j : ℝ)) (scaledClosedCount_eq_crtWordCount (q n) u x hn hn').symm

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.actual_crt_poisson_of_ordered_limits
#print axioms Erdos394.CRTFourthMoment.actual_crt_first_of_ordered_limits

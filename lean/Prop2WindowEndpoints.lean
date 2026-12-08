import Prop2TwistedCRT
import Prop2BoundaryAtoms

/-! Every convention for including the endpoints of a bounded interval is
covered. The finite models are atomic; the proof explicitly controls the
probability of landing exactly at each rescaled endpoint before passing
to the limit. -/
open Finset Filter Topology MeasureTheory Set ProbabilityTheory
namespace Erdos394.CRTFourthMoment
noncomputable section

/-- Project the rescaled real window into the unit circle. -/
def scaledWindow (L : ℝ) (J : Set ℝ) : Set UnitAddCircle :=
  (fun x : ℝ => ((x/L:ℝ):UnitAddCircle)) '' J

private theorem agreement_off_ends {J : Set ℝ} {a b L : ℝ} (hL : 0 < L)
    (hi : Set.Ioo a b ⊆ J) (ho : J ⊆ Set.Icc a b) (z : UnitAddCircle)
    (hz₁ : z ≠ ((a/L:ℝ):UnitAddCircle)) (hz₂ : z ≠ ((b/L:ℝ):UnitAddCircle)) :
    z ∈ scaledWindow L J ↔ z ∈ circleArc (a/L) (b/L) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := ho hx
    have hstrict : a < x := h.1.lt_of_ne (fun hh => hz₁ (by rw [hh]))
    exact ⟨_,⟨(div_lt_div_iff_of_pos_right hL).2 hstrict,(div_le_div_iff_of_pos_right hL).2 h.2⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    have hxb : x < b/L := hx.2.lt_of_ne (fun he => hz₂ (by rw [he]))
    exact ⟨x*L,hi ⟨(div_lt_iff₀ hL).mp hx.1,(lt_div_iff₀ hL).mp hxb⟩,by simp [hL.ne']⟩

private theorem atom_mass_gap {Ω A : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N N' : Ω → A) (x : A) (B : Set Ω)
    (he : ∀ ω, ω ∉ B → N ω = N' ω) :
    |μ.real {ω | N ω = x} - μ.real {ω | N' ω = x}| ≤ μ.real B := by
  have h₁ : {ω | N ω = x} ⊆ {ω | N' ω = x} ∪ B := by
    intro ω hx
    by_cases hb : ω ∈ B
    · exact Or.inr hb
    · exact Or.inl ((he ω hb).symm.trans hx)
  have h₂ : {ω | N' ω = x} ⊆ {ω | N ω = x} ∪ B := by
    intro ω hx
    by_cases hb : ω ∈ B
    · exact Or.inr hb
    · exact Or.inl ((he ω hb).trans hx)
  have h₃ := (measureReal_mono (μ:=μ) h₁).trans (measureReal_union_le _ _)
  have h₄ := (measureReal_mono (μ:=μ) h₂).trans (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- With arbitrary choices at either endpoint, the entire vector of counts
converges in total variation to independent Poisson variables. -/
theorem prop2_poisson_any_endpoints {R : Type*} [Fintype R] (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (p e : ∀ n, Fin (m n) → ℕ)
    (hp : ∀ n i, (p n i).Prime) (hd : ∀ n i, k ≤ p n i ^ e n i)
    (hc : ∀ n, Pairwise fun i j => (p n i ^ e n i).Coprime (p n j ^ e n j))
    (a b : R → ℝ) (ha : ∀ r, 0 ≤ a r) (hab : ∀ r, a r ≤ b r)
    (hdis : ∀ c d y, y ∈ Set.Ioc (a c) (b c) → y ∈ Set.Ioc (a d) (b d) → c=d)
    (J : R → Set ℝ) (hi : ∀ r, Set.Ioo (a r) (b r) ⊆ J r)
    (ho : ∀ r, J r ⊆ Set.Icc (a r) (b r)) :
    let μ n := Measure.pi (fun i => uniformUnitMeasure (p n i ^ e n i))
    let N n u (r : R) := crtWordCount k (fun i => p n i ^ e n i)
      (scaledWindow (labelScale k (m n)) (J r)) u
    Tendsto (fun n => ∑' s : R → ℕ, |(Measure.map (N n) (μ n)).real {s} -
      (Measure.pi fun r => poissonMeasure ⟨b r-a r,sub_nonneg.mpr (hab r)⟩).real {s}|) atTop (𝓝 0) := by
  classical
  dsimp only
  let q (n : ℕ) (i : Fin (m n)) := p n i ^ e n i
  let Ω (n : ℕ) := ∀ i, ↥(unitResidues (q n i))
  let μ (n : ℕ) : Measure (Ω n) := Measure.pi (fun i => uniformUnitMeasure (q n i))
  letI (n : ℕ) (i : Fin (m n)) : IsProbabilityMeasure (uniformUnitMeasure (q n i)) :=
    SaturatedRecovery.unit_probability _ (pow_pos (hp n i).pos _)
  letI (n : ℕ) : IsProbabilityMeasure (μ n) := by dsimp [μ]; infer_instance
  let L n := labelScale k (m n)
  let N (n : ℕ) (u : Ω n) (r : R) := crtWordCount k (q n) (scaledWindow (L n) (J r)) u
  let C (n : ℕ) (u : Ω n) (r : R) := crtWordCount k (q n) (circleArc (a r/L n) (b r/L n)) u
  let P := Measure.pi (fun r => poissonMeasure ⟨b r-a r,sub_nonneg.mpr (hab r)⟩)
  let ν n := Measure.map (N n) (μ n)
  letI (n : ℕ) : IsProbabilityMeasure (ν n) := isProbabilityMeasure_map (measurable_of_countable (N n)).aemeasurable
  apply l1_of_pointwise_atoms atTop ν P
  intro s
  have HG := ordered_arc_limits_prime_powers k hk m hm p e hp hd hc
  have hL := labelScale_tendsto hk m hm
  have base := joint_poisson_masses_of_mixed_binomial_moments atTop Ω μ C (fun r => b r-a r)
    (crt_mixed_choose_of_row_limits k m q hL HG a b ha hab hdis) s
  let B (n : ℕ) : Set (Ω n) := ⋃ r, hitsScaledPoint (k:=k) (q n) (a r) ∪ hitsScaledPoint (k:=k) (q n) (b r)
  have hBad : Tendsto (fun n => (μ n).real (B n)) atTop (𝓝 0) := by
    have h (z : ℝ) (hz : 0 ≤ z) := crt_endpoint_hit_vanishes k hk m hm q
      (fun n i => pow_pos (hp n i).pos _) hc hd HG z hz
    have ht := tendsto_finset_sum (Finset.univ : Finset R) (fun r _ => (h (a r) (ha r)).add (h (b r) ((ha r).trans (hab r))))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ht)
      (fun _ => measureReal_nonneg) (fun n => ?_)
    exact (measureReal_iUnion_fintype_le (μ:=μ n) _).trans (Finset.sum_le_sum (fun _ _ => measureReal_union_le _ _))
  have he : ∀ᶠ n in atTop, ∀ u : Ω n, u ∉ B n → N n u = C n u := by
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    intro u hu
    funext r
    unfold N C crtWordCount
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro w _
    apply agreement_off_ends hn (hi r) (ho r)
    · exact fun hh => hu (Set.mem_iUnion.mpr ⟨r,Or.inl ⟨w,hh⟩⟩)
    · exact fun hh => hu (Set.mem_iUnion.mpr ⟨r,Or.inr ⟨w,hh⟩⟩)
  have hbase : Tendsto (fun n => (μ n).real {u | C n u = s}) atTop (𝓝 (P.real {s})) := by
    have hP : P.real {s} = ∏ r, ((b r-a r)^(s r)/((s r).factorial:ℝ))*Real.exp (-(b r-a r)) := by
      rw [measureReal_def,← Set.univ_pi_singleton s,Measure.pi_pi,ENNReal.toReal_prod]
      apply prod_congr rfl
      intro r _
      rw [poissonMeasure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      change (ENNReal.ofReal (poissonPMFReal _ _)).toReal = _
      rw [ENNReal.toReal_ofReal poissonPMFReal_nonneg,poissonPMFReal]
      push_cast
      ring
    simpa only [hP,funext_iff] using base
  have hgap : ∀ᶠ n in atTop, |(ν n).real {s}-(μ n).real {u | C n u = s}| ≤ (μ n).real (B n) := by
    filter_upwards [he] with n hn
    rw [measureReal_def,Measure.map_apply (measurable_of_countable (N n)) (measurableSet_singleton _)]
    exact atom_mass_gap (μ n) (N n) (C n) s (B n) hn
  have h₁ := hbase.sub hBad
  have h₂ := hbase.add hBad
  simp only [sub_zero,add_zero] at h₁ h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · filter_upwards [hgap] with n hn
    linarith [(abs_le.mp hn).1]
  · filter_upwards [hgap] with n hn
    linarith [(abs_le.mp hn).2]

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.prop2_poisson_any_endpoints

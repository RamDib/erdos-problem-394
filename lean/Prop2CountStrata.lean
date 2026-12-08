import FullRankGrouped
import StrictHaarStratum

/-! All-order bounds for the *uncentered* local-count tests. These are estimates on
the grouped Haar model, with the unselected phases still genuinely uniform CRT units. -/
open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment
noncomputable section

/-- Full real rank gives exactly the independent hit probability, allowing
a different interval, or even a different measurable set, for each row. -/
theorem count_full_rank_haar {R J : Type*} [Fintype R] [Fintype J] (A : R → J → ℤ)
    (hs : Function.Surjective (fun (x : J → ℝ) i => ∑ j, (A i j : ℝ)*x j))
    (off : R → UnitAddCircle) (B : R → Set UnitAddCircle) (hm : ∀ r, MeasurableSet (B r)) :
    (∫ y : J → UnitAddCircle, ∏ r, (B r).indicator (fun _ => (1:ℝ))
      (circleMatrix A y r + off r)) = ∏ r, volume.real (B r) := by
  classical
  let F (z : R → UnitAddCircle) := ∏ r, (B r).indicator (fun _ => (1:ℝ)) (z r)
  have hF : Measurable F := Finset.measurable_prod _ (fun r _ =>
    (measurable_const.indicator (hm r)).comp (measurable_pi_apply r))
  have hp : MeasurePreserving (fun y : J → UnitAddCircle => circleMatrix A y + off) volume volume := by
    apply (measurePreserving_add_right volume off).comp
    simpa only [volume_pi] using circleMatrix_preserves_haar A hs
  change (∫ y, F (circleMatrix A y + off)) = _
  rw [← integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable,hp.map_eq]
  unfold F
  rw [integral_fintype_prod_eq_prod]
  exact prod_congr rfl (fun r _ => by rw [integral_indicator_const _ (hm r),smul_eq_mul,mul_one])

/-- One Haar factor per pivot, for uncentered tests at any order. -/
theorem count_rank_haar_bound {R J : Type*} [Fintype R] [DecidableEq R] [Fintype J]
    (A : R → J → ℤ) (off : R → UnitAddCircle)
    (B : R → Set UnitAddCircle) (hm : ∀ r, MeasurableSet (B r)) {h : ℝ}
    (hmass : ∀ r, volume.real (B r) ≤ h) :
    let N : Matrix R J ℝ := fun r j => A r j
    |∫ y : J → UnitAddCircle, ∏ r, (B r).indicator (fun _ => (1:ℝ))
      (circleMatrix A y r + off r)| ≤ h^(Module.finrank ℝ (LinearMap.range N.mulVecLin)) := by
  classical
  apply pivot_product_haar_bound A id Function.surjective_id off
    (fun r => (B r).indicator (fun _ => (1:ℝ))) (fun r => measurable_const.indicator (hm r))
  · intro r x
    by_cases hx : x ∈ B r <;> simp [hx]
  · intro r
    have hn (x : UnitAddCircle) : 0 ≤ (B r).indicator (fun _ => (1:ℝ)) x :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    simp_rw [abs_of_nonneg (hn _)]
    rw [integral_indicator_const _ (hm r),smul_eq_mul,mul_one]
    exact hmass r

open SaturatedRecovery in
/-- For a saturated, rank-deficient grouped matrix the exterior prime-power
variables supply the extra power of interval size. The tests may all be
different and may include either endpoint. No conditional small-ball or
independence assumption is left in the conclusion. -/
theorem count_saturated_prime_power_haar {R J O : Type*} [Fintype R] [DecidableEq R]
    [Fintype J] [Fintype O] [DecidableEq O] (A : R → J → ℤ) (B : R → O → ℤ)
    (D : Finset ℝ) (d₀ M : ℝ) (hz : 0 ∈ D) (hd : d₀ ∈ D) (hm : M ∈ D) (hdpos : 0 < d₀)
    (hmin : ∀ d ∈ D, d = 0 ∨ d₀ ≤ d) (hmax : ∀ d ∈ D, d ≤ M)
    (hzero : ∀ r, (A r, B r) ≠ (0,0)) (hsep : Function.Injective (fun r => (A r, B r)))
    (p e : O → ℕ) (hp : ∀ i, (p i).Prime)
    (hpair : Pairwise fun i j => (p i ^ e i).Coprime (p j ^ e j))
    (hB : ∀ r i, 0 ≤ B r i ∧ B r i < (p i ^ e i : ℕ))
    (U : R → Set UnitAddCircle) (hU : ∀ r, MeasurableSet (U r)) {h : ℝ} (h0 : 0 ≤ h)
    (hmass : ∀ r, volume.real (U r) ≤ h)
    (harc : ∀ r, U r ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 h) :
    let N : Matrix R J ℝ := fun r j => A r j
    let W := LinearMap.range N.mulVecLin
    let rank := Module.finrank ℝ W
    let q (i : O) := p i ^ e i
    let μ := Measure.pi (fun i => uniformUnitMeasure (q i))
    rank < Fintype.card R → (gridPoints D W).card = D.card ^ rank →
    (∫ ω, ∫ y : J → UnitAddCircle, ∏ r, (U r).indicator (fun _ => (1:ℝ))
      (circleMatrix A y r + signedPhase q (B r) ω) ∂volume ∂μ) ≤
      2 * (Fintype.card O + 1 : ℝ) * h^(rank+1) := by
  classical
  dsimp only
  intro hr hgrid
  let q (i : O) := p i ^ e i
  let Ω := (∀ i, ↥(unitResidues (q i)))
  let μ : Measure Ω := Measure.pi (fun i => uniformUnitMeasure (q i))
  letI (i : O) : IsProbabilityMeasure (uniformUnitMeasure (q i)) := unit_probability _ (pow_pos (hp i).pos _)
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let N : Matrix R J ℝ := fun r j => A r j
  let W := LinearMap.range N.mulVecLin
  change Module.finrank ℝ W < Fintype.card R at hr
  obtain ⟨S,hS,l,_hpiv,hl⟩ := saturated_grid_coordinates D W d₀ M hz hd hm hdpos hmin hmax hgrid
  let Ap (s : S) := A s.val
  have hcoef (i : R) (j : J) : A i j = (l i).elim 0 (fun s : S => Ap s j) := by
    have hcol : N.col j ∈ W := by
      dsimp only [W]
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j,rfl⟩
    have hc := hl i ⟨N.col j,hcol⟩
    cases he : l i with
    | none => rw [he] at hc; exact_mod_cast (show (A i j : ℝ) = 0 from hc)
    | some s => rw [he] at hc; exact_mod_cast (show (A i j : ℝ) = A s.val j from hc)
  have hcircle (i : R) (y : J → UnitAddCircle) :
      circleMatrix A y i = (l i).elim 0 (circleMatrix Ap y) := by
    cases he : l i with
    | none =>
      have ht (j : J) : A i j = 0 := by simpa only [he,Option.elim_none] using hcoef i j
      change (∑ j, A i j • y j) = 0
      simp [ht]
    | some s =>
      have ht (j : J) : A i j = Ap s j := by simpa only [he,Option.elim_some] using hcoef i j
      change (∑ j, A i j • y j) = ∑ j, Ap s j • y j
      simp_rw [ht]
  have hn (i : R) : (l i, B i) ≠ (none,0) := by
    intro he
    have he₁ : l i = none := congrArg Prod.fst he
    have he₂ : B i = 0 := congrArg Prod.snd he
    exact hzero i (Prod.ext (funext fun j => by simpa only [he₁,Option.elim_none] using hcoef i j) he₂)
  have hs : Function.Injective (fun i => (l i, B i)) := by
    intro i i' he
    have he₁ : l i = l i' := congrArg Prod.fst he
    have he₂ : B i = B i' := congrArg Prod.snd he
    apply hsep
    apply Prod.ext _ he₂
    funext j
    change A i j = A i' j
    rw [hcoef i j,hcoef i' j,he₁]
  have hcard : Fintype.card ↥S = Module.finrank ℝ W := (Fintype.card_coe S).trans hS
  obtain ⟨d,hne,rel⟩ := extract_relation l B (hcard.trans_lt hr) hn hs
  have hsmall (i : O) : (d i).natAbs < q i := by
    rw [← Int.ofNat_lt,Int.natCast_natAbs,abs_lt]
    rcases rel with ⟨r,_,rfl⟩ | ⟨r,s,_,rfl⟩
    · have := hB r i
      dsimp only [q] at *
      omega
    · have := hB r i
      dsimp only [q] at *
      have := hB s i
      change -((p i^e i : ℕ):ℤ) < B r i - B s i ∧ B r i - B s i < _
      omega

  let E : Set Ω := {ω | ‖signedPhase q d ω‖ ≤ h}
  have hE : MeasurableSet E := E.toFinite.measurableSet
  have hprob : μ.real E ≤ 2*h*(Fintype.card O+1 : ℝ) := by
    have H := signedRelation_rare_primePowers p e d hp hpair hne hsmall h0
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq (ENNReal.toReal_ofReal (by positivity))
  let Z (ω : Ω) (y : J → UnitAddCircle) (r : R) := circleMatrix A y r + signedPhase q (B r) ω
  have hforce (ω : Ω) (y : J → UnitAddCircle) (hy : ∀ r, Z ω y r ∈ U r) : ω ∈ E := by
    change ‖signedPhase q d ω‖ ≤ h
    rcases rel with ⟨r,hr,rfl⟩ | ⟨r,t,hrt,rfl⟩
    · obtain ⟨x,hx,he⟩ := harc r (hy r)
      have hzero' : circleMatrix A y r = 0 := by simp only [hcircle,hr,Option.elim_none]
      change (x : UnitAddCircle) = circleMatrix A y r + signedPhase q (B r) ω at he
      rw [hzero',zero_add] at he
      rw [← he]
      exact (QuotientAddGroup.norm_mk_le_norm (m := x)).trans (by simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2)
    · obtain ⟨x,hx,hx'⟩ := harc r (hy r)
      obtain ⟨v,hv,hv'⟩ := harc t (hy t)
      have heq : circleMatrix A y r = circleMatrix A y t := by rw [hcircle,hcircle,hrt]
      have hz : ((x-v : ℝ) : UnitAddCircle) = signedPhase q (B r) ω - signedPhase q (B t) ω := by
        rw [AddCircle.coe_sub,hx',hv']
        change (circleMatrix A y r + _) - (circleMatrix A y t + _) = _
        rw [heq,add_sub_add_left_eq_sub]
      rw [signedPhase_sub,← hz]
      exact (QuotientAddGroup.norm_mk_le_norm (m := x-v)).trans
        (by rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith [hx.1,hx.2,hv.1,hv.2])
  let F (ω : Ω) := ∫ y, ∏ r, (U r).indicator (fun _ => (1:ℝ)) (Z ω y r)
  have hbound (ω : Ω) : F ω ≤ E.indicator (fun _ => h^Module.finrank ℝ W) ω := by
    by_cases hw : ω ∈ E
    · rw [Set.indicator_of_mem hw]
      exact (le_abs_self _).trans (count_rank_haar_bound A (fun r => signedPhase q (B r) ω) U hU hmass)
    · rw [Set.indicator_of_not_mem hw]
      have hbot (y : J → UnitAddCircle) := mt (hforce ω y) hw
      have hprod (y : J → UnitAddCircle) : (∏ r, (U r).indicator (fun _ => (1:ℝ)) (Z ω y r)) = 0 := by
        obtain ⟨r,hr⟩ := not_forall.mp (hbot y)
        exact prod_eq_zero (mem_univ r) (Set.indicator_of_not_mem hr _)
      simp [F,hprod]
  change (∫ ω, F ω ∂μ) ≤ _
  refine (integral_mono (μ:=μ) Integrable.of_finite Integrable.of_finite hbound).trans ?_
  rw [integral_indicator_const _ hE,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hprob (pow_nonneg h0 _)).trans_eq (by rw [pow_succ]; ring)

end
end Erdos394.CRTFourthMoment

#print axioms Erdos394.CRTFourthMoment.count_saturated_prime_power_haar

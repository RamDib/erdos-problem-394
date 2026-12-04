
import SaturatedMatrixRecovery
import CRTRareRelation

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment.SaturatedRecovery

noncomputable def signedPhase {O : Type*} [Fintype O] (q : O → ℕ) (v : O → ℤ)
    (ω : ∀ i, ↥(unitResidues (q i))) : UnitAddCircle :=
  ∑ i, (((v i : ℝ) * (ω i).val / (q i : ℝ) : ℝ) : UnitAddCircle)

theorem signedPhase_sub {O : Type*} [Fintype O] (q : O → ℕ) (v w : O → ℤ)
    (ω : ∀ i, ↥(unitResidues (q i))) :
    signedPhase q (fun i => v i - w i) ω = signedPhase q v ω - signedPhase q w ω := by
  unfold signedPhase
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_sub,sub_mul,sub_div,AddCircle.coe_sub]

theorem unit_probability (q : ℕ) (hq : 0 < q) : IsProbabilityMeasure (uniformUnitMeasure q) := by
  constructor
  rw [uniformUnitMeasure,Measure.smul_apply,smul_eq_mul,Measure.count_apply_finite _ (Set.toFinite _)]
  have he : (Set.toFinite (Set.univ : Set ↥(unitResidues q))).toFinset = univ := by ext; simp
  rw [he,card_univ,Fintype.card_coe]
  change ENNReal.ofReal (1 / (q.totient : ℝ)) * (q.totient : ℝ≥0∞) = 1
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  have hn : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  simp [hn]

/-- Arithmetic saturated estimate in grouped matrix coordinates. -/
theorem crt_matrix_open_moment {R J O : Type*} [Fintype R] [DecidableEq R]
    [Fintype J] [Fintype O] [DecidableEq O] (A : R → J → ℤ) (B : R → O → ℤ)
    (row : Fin 4 → R) (hrow : Function.Surjective row)
    (D : Finset ℝ) (d₀ M : ℝ) (hz : 0 ∈ D) (hd : d₀ ∈ D) (hm : M ∈ D) (hdpos : 0 < d₀)
    (hmin : ∀ d ∈ D, d = 0 ∨ d₀ ≤ d) (hmax : ∀ d ∈ D, d ≤ M)
    (hzero : ∀ r, (A r, B r) ≠ (0,0)) (hsep : Function.Injective (fun r => (A r, B r)))
    (p e : O → ℕ) (hp : ∀ i, (p i).Prime)
    (hpair : Pairwise fun i j => (p i ^ e i).Coprime (p j ^ e j))
    (hB : ∀ r i, 0 ≤ B r i ∧ B r i < (p i ^ e i : ℕ))
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    let N : Matrix R J ℝ := fun r j => A r j
    let W := LinearMap.range N.mulVecLin
    let rank := Module.finrank ℝ W
    let q (i : O) := p i ^ e i
    let μ := Measure.pi (fun i => uniformUnitMeasure (q i))
    let arc := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h
    rank < Fintype.card R → (gridPoints D W).card = D.card ^ rank →
    |∫ ω, ∫ y : J → UnitAddCircle, ∏ k, (arc.indicator (fun _ => (1:ℝ))
      (circleMatrix A y (row k) + signedPhase q (B (row k)) ω) - h) ∂volume ∂μ| ≤
        32 * (Fintype.card O + 1 : ℝ) * h^(rank+1) := by
  classical
  let q (i : O) := p i ^ e i
  letI (i : O) : IsProbabilityMeasure (uniformUnitMeasure (q i)) := unit_probability _ (pow_pos (hp i).pos _)
  dsimp only
  intro hr hg
  have hC : 1 ≤ 2 * (Fintype.card O + 1 : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) (Fintype.card O)
    linarith
  have hb := matrix_open_moment (Measure.pi fun i => uniformUnitMeasure (q i)) A B row hrow D d₀ M
    hz hd hm hdpos hmin hmax hzero hsep q hB (signedPhase q) (signedPhase_sub q) h0 h1 hC
    (fun d hn hs => by
      rw [show 2 * (Fintype.card O + 1 : ℝ) * h = 2 * h * (Fintype.card O + 1 : ℝ) by ring]
      exact signedRelation_rare_primePowers p e d hp hpair hn hs h0) hr hg
  exact hb.trans_eq (by ring)

/-- At rank three the fourth-order saturated Haar matrix contribution vanishes
for each fixed exterior configuration and all occurrence multiplicities. -/
theorem rank_three_matrix_zero {R J : Type*} [Fintype R] [DecidableEq R] [Fintype J]
    (A : R → J → ℤ) (row : Fin 4 → R) (hrow : Function.Surjective row)
    (D : Finset ℝ) (d₀ M : ℝ) (hz : 0 ∈ D) (hd : d₀ ∈ D) (hm : M ∈ D) (hdpos : 0 < d₀)
    (hmin : ∀ d ∈ D, d = 0 ∨ d₀ ≤ d) (hmax : ∀ d ∈ D, d ≤ M)
    (off : Fin 4 → UnitAddCircle) (B : Set UnitAddCircle) (hB : MeasurableSet B)
    {h : ℝ} (hMass : volume.real B = h) :
    let N : Matrix R J ℝ := fun r j => A r j
    let W := LinearMap.range N.mulVecLin
    Module.finrank ℝ W = 3 → (gridPoints D W).card = D.card ^ 3 →
      (∫ y : J → UnitAddCircle, ∏ k, (B.indicator (fun _ => (1:ℝ))
        (circleMatrix A y (row k) + off k) - h)) = 0 := by
  classical
  let N : Matrix R J ℝ := fun r j => A r j
  let W := LinearMap.range N.mulVecLin
  dsimp only
  intro hr hgrid
  change Module.finrank ℝ W = 3 at hr
  obtain ⟨S,hS,l,hp,hl⟩ := saturated_grid_coordinates D W d₀ M hz hd hm hdpos hmin hmax (by rwa [hr])
  let proj := (projection S).comp W.subtype
  have hinj : Function.Injective proj := by
    intro x y he
    apply Subtype.ext
    funext i
    rw [hl i x,hl i y]
    cases h : l i with
    | none => rfl
    | some j => exact congrFun he j
  have hdims : Module.finrank ℝ W = Module.finrank ℝ (↥S → ℝ) := by
    simp [Module.finrank_pi,← hS]
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdims).mp hinj
  let Ap (s : S) := A s.val
  have hreal : Function.Surjective (fun (x : J → ℝ) (s : S) => ∑ j, (Ap s j : ℝ)*x j) := by
    intro y
    obtain ⟨v,hv⟩ := hsur y
    obtain ⟨x,hx⟩ := v.property
    exact ⟨x,funext fun s => (congrFun hx s.val).trans (congrFun hv s)⟩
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

  have cover (p : S) : ∃ k, l (row k) = some p := by
    obtain ⟨k,hk⟩ := hrow p.val
    exact ⟨k,(congrArg l hk).trans (hp p)⟩
  obtain ⟨p,hs⟩ := rank_three_has_singleton (show Fintype.card ↥S = 3 by simpa using hS.trans hr)
    (fun k => l (row k)) cover
  let F (y : S → UnitAddCircle) := ∏ k,
    (B.indicator (fun _ => (1:ℝ)) ((l (row k)).elim 0 y + off k) - h)
  have hF : Measurable F := by
    apply Finset.measurable_prod
    intro k _
    apply Measurable.sub _ measurable_const
    apply (measurable_const.indicator hB).comp
    apply Measurable.add _ measurable_const
    cases l (row k) with
    | none => exact measurable_const
    | some p => exact measurable_pi_apply p
  have hpres : MeasurePreserving (circleMatrix Ap) volume volume := by
    simpa only [volume_pi] using circleMatrix_preserves_haar Ap hreal
  simp_rw [hcircle]
  change (∫ y, F (circleMatrix Ap y)) = 0
  rw [← integral_map hpres.measurable.aemeasurable hF.aestronglyMeasurable,hpres.map_eq]
  exact singleton_arc_zero (fun k => l (row k)) p hs off (fun _ => B) (fun _ => hB) (fun _ => hMass)

end Erdos394.CRTFourthMoment.SaturatedRecovery
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.crt_matrix_open_moment
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.rank_three_matrix_zero

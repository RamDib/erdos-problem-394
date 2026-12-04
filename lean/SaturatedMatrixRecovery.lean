import SaturatedRecovery

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment.SaturatedRecovery

/-- A nonzero row or a difference of complete rows survives outside. -/
theorem extract_relation {R P O : Type*} [Fintype R] [Fintype P]
    (l : R → Option P) (B : R → O → ℤ) (hr : Fintype.card P < Fintype.card R)
    (hn : ∀ r, (l r, B r) ≠ (none,0))
    (hs : Function.Injective (fun r => (l r,B r))) :
    ∃ d : O → ℤ, (∃ o, d o ≠ 0) ∧
      ((∃ r, l r = none ∧ d = B r) ∨ ∃ r s, l r = l s ∧ d = fun o => B r o - B s o) := by
  classical
  by_cases hz : ∃ r, l r = none
  · obtain ⟨r,he⟩ := hz
    refine ⟨B r,?_,Or.inl ⟨r,he,rfl⟩⟩
    by_contra! h
    exact hn r (Prod.ext he (funext h))
  · have hsome (r : R) : ∃ p, l r = some p := by
      cases he : l r with
      | none => exact (hz ⟨r,he⟩).elim
      | some p => exact ⟨p,rfl⟩
    choose f hf using hsome
    have hni : ¬ Function.Injective f := fun hi => (Nat.not_le_of_lt hr) (Fintype.card_le_of_injective f hi)
    obtain ⟨r,s,hrs,hne⟩ : ∃ r s, f r = f s ∧ r ≠ s := by
      by_contra! h
      exact hni (fun {_ _} he => h _ _ he)
    have he : l r = l s := (hf r).trans ((congrArg some hrs).trans (hf s).symm)
    refine ⟨fun i => B r i - B s i,?_,Or.inr ⟨r,s,he,rfl⟩⟩
    by_contra h
    apply hne
    apply hs
    apply Prod.ext he
    funext i
    apply sub_eq_zero.mp
    by_contra hi
    exact h ⟨i,hi⟩

/-- Saturated full matrix bound with the arithmetic small-ball statement displayed
as its sole measure-theoretic input on the exterior. -/
theorem matrix_open_moment {R J O Ω : Type*} [Fintype R] [DecidableEq R]
    [Fintype J] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : R → J → ℤ) (B : R → O → ℤ)
    (row : Fin 4 → R) (hrow : Function.Surjective row)
    (D : Finset ℝ) (d₀ M : ℝ) (hz : 0 ∈ D) (hd : d₀ ∈ D) (hm : M ∈ D) (hdpos : 0 < d₀)
    (hmin : ∀ d ∈ D, d = 0 ∨ d₀ ≤ d) (hmax : ∀ d ∈ D, d ≤ M)
    (hzero : ∀ r, (A r, B r) ≠ (0,0)) (hsep : Function.Injective (fun r => (A r, B r)))
    (q : O → ℕ) (hB : ∀ r o, 0 ≤ B r o ∧ B r o < (q o : ℤ))
    (phase : (O → ℤ) → Ω → UnitAddCircle)
    (hsub : ∀ v w ω, phase (fun o => v o - w o) ω = phase v ω - phase w ω)
    {h C : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hC : 1 ≤ C)
    (hrare : ∀ d : O → ℤ, (∃ o, d o ≠ 0) → (∀ o, (d o).natAbs < q o) →
       μ {ω | ‖phase d ω‖ ≤ h} ≤ ENNReal.ofReal (C*h)) :
    let N : Matrix R J ℝ := fun r j => A r j
    let W := LinearMap.range N.mulVecLin
    let rank := Module.finrank ℝ W
    let arc := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h
    rank < Fintype.card R → (gridPoints D W).card = D.card ^ rank →
    |∫ ω, ∫ y : J → UnitAddCircle, ∏ k, (arc.indicator (fun _ => (1:ℝ))
      (circleMatrix A y (row k) + phase (B (row k)) ω) - h) ∂volume ∂μ| ≤
        16 * (C * h^(rank+1)) := by
  classical
  let N : Matrix R J ℝ := fun r j => A r j
  let W := LinearMap.range N.mulVecLin
  let arc := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h
  dsimp only
  intro hr hgrid
  change Module.finrank ℝ W < Fintype.card R at hr
  obtain ⟨S,hS,l,hp,hl⟩ := saturated_grid_coordinates D W d₀ M hz hd hm hdpos hmin hmax hgrid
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
      omega
    · have := hB r i
      have := hB s i
      change -((q i):ℤ) < B r i - B s i ∧ B r i - B s i < _
      omega
  let off (ω : Ω) (k : Fin 4) := phase (B (row k)) ω
  have cover (p : S) : ∃ k, l (row k) = some p := by
    obtain ⟨k,hk⟩ := hrow p.val
    exact ⟨k,(congrArg l hk).trans (hp p)⟩
  have hrel (ω : Ω) : (∃ k, l (row k) = none ∧ phase d ω = off ω k) ∨
      ∃ k j, l (row k) = l (row j) ∧ phase d ω = off ω k - off ω j := by
    rcases rel with ⟨r,he,rfl⟩ | ⟨r,s,he,rfl⟩
    · obtain ⟨k,rfl⟩ := hrow r
      exact Or.inl ⟨k,he,rfl⟩
    · obtain ⟨k,rfl⟩ := hrow r
      obtain ⟨j,rfl⟩ := hrow s
      exact Or.inr ⟨k,j,he,hsub _ _ _⟩
  have hbound := projected_open_moment μ (fun k => l (row k)) cover off (phase d) hrel h0 h1 hC (hrare d hne hsmall)
  rw [hcard] at hbound
  have hpres : MeasurePreserving (circleMatrix Ap) volume volume := by
    simpa only [volume_pi] using circleMatrix_preserves_haar Ap hreal
  let F (ω : Ω) (y : S → UnitAddCircle) := ∏ k,
    (arc.indicator (fun _ => (1:ℝ)) ((l (row k)).elim 0 y + off ω k) - h)
  have hF (ω : Ω) : Measurable (F ω) := by
    apply Finset.measurable_prod
    intro k _
    apply Measurable.sub _ measurable_const
    apply (measurable_const.indicator (diagonal_open_arc_volume h0 h1).1).comp
    apply Measurable.add _ measurable_const
    cases l (row k) with
    | none => exact measurable_const
    | some p => exact measurable_pi_apply p
  have he (ω : Ω) : (∫ y : J → UnitAddCircle, ∏ k, (arc.indicator (fun _ => (1:ℝ))
      (circleMatrix A y (row k) + off ω k) - h)) = ∫ y, F ω y := by
    simp_rw [hcircle]
    change (∫ y, F ω (circleMatrix Ap y)) = _
    rw [← integral_map hpres.measurable.aemeasurable (hF ω).aestronglyMeasurable,hpres.map_eq]
  change |∫ ω, ∫ y : J → UnitAddCircle, ∏ k, (arc.indicator (fun _ => (1:ℝ))
      (circleMatrix A y (row k) + off ω k) - h) ∂volume ∂μ| ≤ _
  simp_rw [he]
  norm_num only [Fintype.card_fin, Nat.reducePow, OfNat.ofNat,reduceCtorEq] at hbound
  exact hbound

end Erdos394.CRTFourthMoment.SaturatedRecovery
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.extract_relation
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.matrix_open_moment

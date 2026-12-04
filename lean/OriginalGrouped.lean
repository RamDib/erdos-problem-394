import CRTUnitQuantileRows
import CRTFourthMoment

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
abbrev groupFiber (g : I → Option J) (o : Option J) := {i // g i = o}

private def splitUnits {α : I → Type*} (g : I → Option J) :
    (∀ i, α i) ≃ (∀ i : groupFiber g none, α i.val) × (∀ j, ∀ i : groupFiber g (some j), α i.val) where
  toFun u := (fun i => u i.val, fun _ i => u i.val)
  invFun v i := match he : g i with
    | none => v.1 ⟨i,he⟩
    | some j => v.2 j ⟨i,he⟩
  left_inv u := by funext i; dsimp only; split <;> rfl
  right_inv v := by
    apply Prod.ext
    · funext i
      have hi := i.property
      dsimp only
      split <;> rename_i he
      · rfl
      · simp [hi] at he
    · funext j i
      have hi := i.property
      dsimp only
      split <;> rename_i he
      · simp [hi] at he
      · rw [hi] at he
        cases he
        rfl

private theorem pi_atom {I : Type*} [Fintype I] {α : I → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (x : ∀ i, α i) :
    (Measure.pi μ) {x} = ∏ i, μ i {x i} := by
  have he : ({x} : Set (∀ i, α i)) = Set.univ.pi (fun i => {x i}) := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i => congrFun h i, funext⟩
  rw [he,Measure.pi_pi]

/-- Repartitioning arbitrary finite discrete coordinates splits off the outside
variables and keeps the selected fibers independent, with their original laws. -/
theorem split_group_fibers_preserves {α : I → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, Finite (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (g : I → Option J) (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)] :
    MeasurePreserving (fun u : ∀ i, α i =>
      ((fun i : groupFiber g none => u i.val), (fun j (i : groupFiber g (some j)) => u i.val)))
      (Measure.pi μ) ((Measure.pi (fun i : groupFiber g none => μ i.val)).prod
        (Measure.pi fun j => Measure.pi fun i : groupFiber g (some j) => μ i.val)) := by
  classical
  let e := splitUnits (α := α) g
  constructor
  · exact measurable_of_countable _
  · apply Measure.ext_of_singleton
    intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    change Measure.map e (Measure.pi μ) {e x} = _
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have he : e ⁻¹' {e x} = {x} := by ext; simp
    rw [he,pi_atom]
    change _ = ((Measure.pi (fun i : groupFiber g none => μ i.val)).prod
      (Measure.pi fun j => Measure.pi fun i : groupFiber g (some j) => μ i.val)) {((fun i : groupFiber g none => x i.val), (fun j (i : groupFiber g (some j)) => x i.val))}
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    simp_rw [pi_atom]
    have := Fintype.prod_fiberwise g (fun i => μ i {x i})
    rw [Fintype.prod_option] at this
    exact this.symm


/-- Modulus of the selected fiber, as a product of the original moduli. -/
def fiberModulus (g : I → Option J) (q : I → ℕ) (j : J) :=
  ∏ i : groupFiber g (some j), q i.val

noncomputable def originalUnitPhase (q : I → ℕ) (u : ∀ i, ↥(unitResidues (q i))) (i : I) : UnitAddCircle :=
  (((u i).val / (q i : ℝ) : ℝ) : UnitAddCircle)

/-- The map retains the actual outside units, and replaces each selected
fiber by the sum of its phases in the circle. -/
noncomputable def toGrouped (g : I → Option J) (q : I → ℕ)
    (u : ∀ i, ↥(unitResidues (q i))) :
    (∀ i : groupFiber g none, ↥(unitResidues (q i.val))) × (J → UnitAddCircle) :=
  (fun i => u i.val, fun j => ∑ i : groupFiber g (some j), originalUnitPhase q u i.val)

theorem toGrouped_preserves [DecidableEq I] (g : I → Option J) (q : I → ℕ)
    (hq : ∀ i, 0 < q i) (hp : Pairwise (fun i j => (q i).Coprime (q j))) :
    MeasurePreserving (toGrouped g q) (Measure.pi fun i => uniformUnitMeasure (q i))
      ((Measure.pi (fun i : groupFiber g none => uniformUnitMeasure (q i.val))).prod
        (Measure.pi fun j => unitPhaseMeasure (fiberModulus g q j))) := by
  classical
  let μ (i : I) := uniformUnitMeasure (q i)
  let ν (j : J) := Measure.pi fun i : groupFiber g (some j) => μ i.val
  let ω (j : J) := unitPhaseMeasure (fiberModulus g q j)
  let f (j : J) (u : ∀ i : groupFiber g (some j), ↥(unitResidues (q i.val))) :=
    ∑ i, originalUnitPhase (fun i : groupFiber g (some j) => q i.val) u i
  letI (i : I) : IsFiniteMeasure (μ i) := uniformUnitMeasure_isFinite _
  letI (j : J) : IsFiniteMeasure (ν j) := inferInstanceAs (IsFiniteMeasure (Measure.pi _))
  letI (j : J) : IsFiniteMeasure (ω j) := unitPhaseMeasure_isFinite _ (prod_pos fun i _ => hq i.val)
  have hf (j : J) : MeasurePreserving (f j) (ν j) (ω j) := by
    have h := groupedFractionSum_preserving (fun i : groupFiber g (some j) => q i.val)
      (fun i => hq i.val) (fun _ _ hne => hp (fun he => hne (Subtype.ext he)))
    convert h using 1
    funext u
    change _ = (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (∑ i, (u i).val / (q i.val : ℝ))
    rw [map_sum]
    rfl
  exact ((MeasurePreserving.id (Measure.pi fun i : groupFiber g none => μ i.val)).prod
    (measurePreserving_pi ν ω hf)).comp (split_group_fibers_preserves g μ)

noncomputable def groupedRow (g : I → Option J) (q : I → ℕ) (a : I → ℕ) (d : J → ℕ)
    (z : (∀ i : groupFiber g none, ↥(unitResidues (q i.val))) × (J → UnitAddCircle)) : UnitAddCircle :=
  (∑ j, d j • z.2 j) +
    ∑ i : groupFiber g none, a i.val • originalUnitPhase (fun t : groupFiber g none => q t.val) z.1 i

/-- Algebra of a single row, including the outside offset. -/
theorem original_row_eq_grouped (g : I → Option J) (q : I → ℕ) (a : I → ℕ) (d : J → ℕ)
    (ha : ∀ j, ∀ i : groupFiber g (some j), a i.val = d j) (u : ∀ i, ↥(unitResidues (q i))) :
    (∑ i, a i • originalUnitPhase q u i) = groupedRow g q a d (toGrouped g q u) := by
  classical
  have he := Fintype.sum_fiberwise g (fun i => a i • originalUnitPhase q u i)
  rw [Fintype.sum_option] at he
  rw [← he]
  unfold groupedRow toGrouped
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [ha j i]

private theorem groupedRow_measurable (g : I → Option J) (q : I → ℕ) (a : I → ℕ) (d : J → ℕ) :
    Measurable (groupedRow g q a d) :=
  (((continuous_finset_sum _ fun j _ => (continuous_const_smul (d j)).comp
    (continuous_apply j)).measurable).comp measurable_snd).add
    ((measurable_of_countable (fun u => ∑ i : groupFiber g none,
      a i.val • originalUnitPhase (fun t : groupFiber g none => q t.val) u i)).comp measurable_fst)

/-- Exact joint centered integral for a tuple of rows in the original variables
and in its independent grouped CRT variables. No replacement error occurs. -/
theorem original_joint_eq_grouped {K : Type*} [Fintype K] [DecidableEq I]
    (g : I → Option J) (q : I → ℕ) (hq : ∀ i, 0 < q i)
    (hp : Pairwise (fun i j => (q i).Coprime (q j))) (a : K → I → ℕ) (d : K → J → ℕ)
    (ha : ∀ k j, ∀ i : groupFiber g (some j), a k i.val = d k j)
    (F : K → UnitAddCircle → ℝ) (hm : ∀ k, Measurable (F k)) (h : ℝ) :
    (∫ u, ∏ k, (F k (∑ i, a k i • originalUnitPhase q u i) - h) ∂Measure.pi (fun i => uniformUnitMeasure (q i))) =
    ∫ z, ∏ k, (F k (groupedRow g q (a k) (d k) z) - h)
      ∂(Measure.pi (fun i : groupFiber g none => uniformUnitMeasure (q i.val))).prod
        (Measure.pi fun j => unitPhaseMeasure (fiberModulus g q j)) := by
  let f z := ∏ k, (F k (groupedRow g q (a k) (d k) z) - h)
  have hf : Measurable f := Finset.measurable_prod _ fun k _ =>
    ((hm k).comp (groupedRow_measurable g q (a k) (d k))).sub measurable_const
  have hm' := toGrouped_preserves g q hq hp
  simp_rw [fun k => original_row_eq_grouped g q (a k) (d k) (ha k)]
  change (∫ u, f (toGrouped g q u) ∂_) = ∫ z, f z ∂_
  rw [← integral_map hm'.measurable.aemeasurable hf.aestronglyMeasurable,hm'.map_eq]


/-- Selecting columns by their entire tuple of digits gives a definite
partition of the original moduli, independently for each ordered tuple. -/
def classifyColumn {K : Type*} [Fintype K] [DecidableEq K] (a : K → I → ℕ)
    (S : Finset (K → ℕ)) (i : I) : Option ↥S :=
  if hv : (fun k => a k i) ∈ S then some ⟨_,hv⟩ else none

omit [Fintype I] in
theorem classifyColumn_digit {K : Type*} [Fintype K] [DecidableEq K] (a : K → I → ℕ)
    (S : Finset (K → ℕ)) (k : K) (v : ↥S) (i : groupFiber (classifyColumn a S) (some v)) :
    a k i.val = v.val k := by
  have hi := i.property
  unfold classifyColumn at hi
  split at hi
  · exact congrFun (congrArg Subtype.val (Option.some.inj hi)) k
  · contradiction

/-- The original fourth moment equals the sum of actual grouped correlations.
Each ordered quadruple chooses its own set of selected column patterns, and the
outside factors and all grouped moduli are constructed from the original data. -/
theorem original_fourth_moment_eq_grouped {L : Type*} [Fintype L] [DecidableEq I]
    (q : I → ℕ) (hq : ∀ i, 0 < q i) (hp : Pairwise fun i j => (q i).Coprime (q j))
    (a : L → I → ℕ) (S : (Fin 4 → L) → Finset (Fin 4 → ℕ)) (F : UnitAddCircle → ℝ)
    (hm : Measurable F) (h : ℝ) :
    (∫ u, ((∑ b, F (∑ i, a b i • originalUnitPhase q u i)) - (Fintype.card L : ℝ) * h)^4
       ∂Measure.pi (fun i => uniformUnitMeasure (q i))) =
    ∑ row : Fin 4 → L, (let g := classifyColumn (fun k => a (row k)) (S row)
      ∫ z, ∏ k, (F (groupedRow g q (a (row k)) (fun v => v.val k) z) - h)
        ∂(Measure.pi (fun i : groupFiber g none => uniformUnitMeasure (q i.val))).prod
          (Measure.pi fun j => unitPhaseMeasure (fiberModulus g q j))) := by
  classical
  letI (i : I) : IsFiniteMeasure (uniformUnitMeasure (q i)) := uniformUnitMeasure_isFinite _
  let T (b : L) (u : ∀ i, ↥(unitResidues (q i))) := F (∑ i, a b i • originalUnitPhase q u i)
  have hsum (u : ∀ i, ↥(unitResidues (q i))) :
      (∑ b, T b u) - (Fintype.card L : ℝ) * h = ∑ b, (T b u - h) := by simp [sum_sub_distrib]
  change (∫ u, ((∑ b, T b u) - (Fintype.card L : ℝ)*h)^4 ∂_) = _
  simp_rw [hsum,fourthPower_sum]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  apply sum_congr rfl
  intro row _
  exact original_joint_eq_grouped (classifyColumn (fun k => a (row k)) (S row)) q hq hp
    (fun k => a (row k)) (fun k v => v.val k)
    (fun k => classifyColumn_digit _ _ k) (fun _ => F) (fun _ => hm) h

/-- Image of the manuscript's literal open interval on the quotient circle. -/
theorem measurableSet_projected_Ioo (h : ℝ) :
    MeasurableSet (((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h) := by
  exact (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)) _ isOpen_Ioo).measurableSet

/-- The L = k^m - 1 original digit labels are the nonzero k-ary vectors. -/
abbrev NonzeroWord (I : Type*) (k : ℕ) [NeZero k] := {b : I → Fin k // b ≠ 0}

theorem card_nonzeroWord [DecidableEq I] (k : ℕ) [NeZero k] : Fintype.card (NonzeroWord I k) = k^Fintype.card I - 1 := by
  classical
  simp [NonzeroWord,Fintype.card_subtype_compl]

set_option maxHeartbeats 1500000 in
/-- Specialization to N on the open interval, with the deterministic Lh
centering and the exact label count from the manuscript. -/
theorem open_digit_count_fourth_eq_grouped [DecidableEq I] (k : ℕ) [NeZero k]
    (q : I → ℕ) (hq : ∀ i, 0 < q i) (hp : Pairwise fun i j => (q i).Coprime (q j))
    (S : (Fin 4 → NonzeroWord I k) → Finset (Fin 4 → ℕ)) (h : ℝ) :
    let L := k ^ Fintype.card I - 1
    let F := (((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h).indicator (fun _ => (1 : ℝ))
    (∫ u, ((∑ b : NonzeroWord I k, F (∑ i, (b.val i).val • originalUnitPhase q u i)) - (L : ℝ)*h)^4
       ∂Measure.pi (fun i => uniformUnitMeasure (q i))) =
    ∑ row : Fin 4 → NonzeroWord I k, (let g := classifyColumn (fun t i => ((row t).val i).val) (S row)
      ∫ z, ∏ t, (F (groupedRow g q (fun i => ((row t).val i).val) (fun v => v.val t) z) - h)
        ∂(Measure.pi (fun i : groupFiber g none => uniformUnitMeasure (q i.val))).prod
          (Measure.pi fun j => unitPhaseMeasure (fiberModulus g q j))) := by
  dsimp only
  rw [← card_nonzeroWord (I := I) k]
  exact original_fourth_moment_eq_grouped q hq hp (fun (b : NonzeroWord I k) i => (b.val i).val)
    S _ (measurable_const.indicator (measurableSet_projected_Ioo h)) h

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.split_group_fibers_preserves
#print axioms Erdos394.CRTFourthMoment.toGrouped_preserves
#print axioms Erdos394.CRTFourthMoment.original_row_eq_grouped
#print axioms Erdos394.CRTFourthMoment.original_joint_eq_grouped
#print axioms Erdos394.CRTFourthMoment.classifyColumn_digit
#print axioms Erdos394.CRTFourthMoment.original_fourth_moment_eq_grouped
#print axioms Erdos394.CRTFourthMoment.measurableSet_projected_Ioo
#print axioms Erdos394.CRTFourthMoment.card_nonzeroWord
#print axioms Erdos394.CRTFourthMoment.open_digit_count_fourth_eq_grouped

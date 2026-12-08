import OriginalGrouped
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-! Exact mixed factorial moment expansion at arbitrary fixed order for the
distinct nonzero words of the paper's finite product of uniform CRT units.
There is no probabilistic replacement or moment-limit premise in the expansion. -/
open Finset MeasureTheory
open scoped BigOperators
namespace Erdos394.CRTFourthMoment
noncomputable section

private def mixedEmbEquiv {C L : Type*} (s : C → ℕ) (P : C → L → Prop)
    (hd : ∀ a b x, P a x → P b x → a = b) :
    (∀ c, Fin (s c) ↪ {x : L // P c x}) ≃
      {e : (Σ c, Fin (s c)) ↪ L // ∀ t, P t.1 (e t)} where
  toFun f := ⟨⟨fun t => (f t.1 t.2).val, by
    rintro ⟨a,i⟩ ⟨b,j⟩ he
    change (f a i).val = (f b j).val at he
    have hab : a=b := hd _ _ _ (f a i).property (he.symm ▸ (f b j).property)
    subst b
    have hij : i=j := (f a).injective (Subtype.ext he)
    subst j
    rfl⟩,fun t => (f t.1 t.2).property⟩
  invFun e c := ⟨fun i => ⟨e.val ⟨c,i⟩,e.property ⟨c,i⟩⟩,by
    intro i j he
    have hh := e.val.injective (congrArg Subtype.val he)
    simpa using hh⟩
  left_inv f := by funext c; ext i; rfl
  right_inv e := by apply Subtype.ext; ext t; rfl

/-- The product of descending factorials of the counts of disjoint tests
counts precisely the globally injective labelled tuples satisfying all tests. -/
theorem mixed_count_descFactorial_eq_inj {C L : Type*} [Fintype C] [Fintype L]
    (s : C → ℕ) (P : C → L → Prop) [∀ c, DecidablePred (P c)]
    (hd : ∀ a b x, P a x → P b x → a = b) :
    ∏ c, ((((univ.filter (P c)).card).descFactorial (s c) : ℕ) : ℝ) =
      ∑ e : ((Σ c, Fin (s c)) ↪ L), ∏ t, (if P t.1 (e t) then (1:ℝ) else 0) := by
  classical
  have h := Fintype.card_congr (mixedEmbEquiv s P hd)
  rw [Fintype.card_pi] at h
  simp only [Fintype.card_embedding_eq, Fintype.card_fin,Fintype.card_subtype] at h
  simp only [Fintype.prod_ite_zero,prod_const_one,Finset.sum_boole]
  exact_mod_cast h

/-- Actual count in a test set for the CRT point process (zero word omitted). -/
def crtWordCount {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) [NeZero k] (q : I → ℕ)
    (B : Set UnitAddCircle) (u : ∀ i, ↥(unitResidues (q i))) : ℕ := by
  classical
  exact (univ.filter (fun b : NonzeroWord I k =>
    (∑ i, (b.val i).val • originalUnitPhase q u i) ∈ B)).card

/-- Integral for a single ordered tuple of original CRT labels. -/
def crtTupleHit {I T : Type*} [Fintype I] [Fintype T] (k : ℕ) [NeZero k] (q : I → ℕ)
    (row : T → NonzeroWord I k) (U : T → Set UnitAddCircle) : ℝ :=
  ∫ u, ∏ t, (U t).indicator (fun _ => (1:ℝ))
    (∑ i, ((row t).val i).val • originalUnitPhase q u i)
    ∂Measure.pi (fun i => uniformUnitMeasure (q i))

/-- Uncentered joint hit probability over the grouped CRT phases for a single
tuple of tests and its chosen column partition. -/
def crtGroupedHit {I T J : Type*} [Fintype I] [Fintype T] [Fintype J] [DecidableEq J]
    (q : I → ℕ) (g : I → Option J) (a : T → I → ℕ) (d : T → J → ℕ)
    (U : T → Set UnitAddCircle) : ℝ :=
  ∫ z, ∏ t, (U t).indicator (fun _ => (1:ℝ)) (groupedRow g q (a t) (d t) z)
    ∂(Measure.pi (fun i : groupFiber g none => uniformUnitMeasure (q i.val))).prod
        (Measure.pi fun j => unitPhaseMeasure (fiberModulus g q j))

theorem crtTupleHit_eq_grouped {I T J : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    [Fintype J] [DecidableEq J] (k : ℕ) [NeZero k] (q : I → ℕ)
    (hq : ∀ i, 0 < q i) (hp : Pairwise fun i j => (q i).Coprime (q j))
    (row : T → NonzeroWord I k) (U : T → Set UnitAddCircle) (hm : ∀ t, MeasurableSet (U t))
    (g : I → Option J) (d : T → J → ℕ)
    (ha : ∀ t j, ∀ i : groupFiber g (some j), ((row t).val i.val).val = d t j) :
    crtTupleHit k q row U = crtGroupedHit q g (fun t i => ((row t).val i).val) d U := by
  have H := original_joint_eq_grouped g q hq hp (fun t i => ((row t).val i).val) d ha
    (fun t => (U t).indicator (fun _ => (1:ℝ))) (fun t => measurable_const.indicator (hm t)) 0
  simpa only [crtTupleHit,crtGroupedHit,sub_zero] using H

/-- Exact mixed falling-factorial expansion over globally distinct nonzero
words. Taking the orders arbitrarily large requires no extension of the identity. -/
theorem crt_mixed_factorial_eq_tuples {I C : Type*} [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] (k : ℕ) [NeZero k] (q : I → ℕ) (s : C → ℕ)
    (B : C → Set UnitAddCircle) (hd : ∀ a b x, x ∈ B a → x ∈ B b → a = b) :
    (∫ u, ∏ c, (((crtWordCount k q (B c) u).descFactorial (s c) : ℕ) : ℝ)
      ∂Measure.pi (fun i => uniformUnitMeasure (q i))) =
    ∑ row : ((Σ c, Fin (s c)) ↪ NonzeroWord I k),
      crtTupleHit k q row (fun t => B t.1) := by
  classical
  letI (i : I) : IsFiniteMeasure (uniformUnitMeasure (q i)) := uniformUnitMeasure_isFinite _
  let P (u : ∀ i, ↥(unitResidues (q i))) (c : C) (b : NonzeroWord I k) :=
    (∑ i, (b.val i).val • originalUnitPhase q u i) ∈ B c
  let F (row : (Σ c, Fin (s c)) ↪ NonzeroWord I k) (u : ∀ i, ↥(unitResidues (q i))) :=
    ∏ t, (B t.1).indicator (fun _ => (1:ℝ)) (∑ i, ((row t).val i).val • originalUnitPhase q u i)
  have hpoint (u : ∀ i, ↥(unitResidues (q i))) :
      (∏ c, (((crtWordCount k q (B c) u).descFactorial (s c) : ℕ) : ℝ)) = ∑ row, F row u := by
    have hh := mixed_count_descFactorial_eq_inj s (P u) (fun a b z => hd a b _)
    refine Eq.trans ?_ (hh.trans ?_)
    · apply prod_congr rfl
      intro c _
      have he : crtWordCount k q (B c) u = (univ.filter (P u c)).card := by
        unfold crtWordCount
        apply congrArg Finset.card
        ext b
        simp only [mem_filter,mem_univ,true_and,P]
      rw [he]
    · apply sum_congr rfl
      intro row _
      unfold F
      apply prod_congr rfl
      intro t _
      by_cases ht : P u t.1 (row t)
      · rw [if_pos ht, Set.indicator_of_mem ht]
      · rw [if_neg ht, Set.indicator_of_not_mem ht]
  let μ := Measure.pi (fun i => uniformUnitMeasure (q i))
  calc
    _ = ∫ u, ∑ row, F row u ∂μ := integral_congr_ae (ae_of_all _ hpoint)
    _ = ∑ row, ∫ u, F row u ∂μ := integral_finset_sum _ (fun _ _ => Integrable.of_finite)
    _ = _ := rfl

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.crt_mixed_factorial_eq_tuples
#print axioms Erdos394.CRTFourthMoment.crtTupleHit_eq_grouped

import CRTFourthMoment
import Mathlib.Data.Fintype.Perm

open Finset
open scoped BigOperators
namespace Erdos394.CRTFourthMoment

/-- A labeling of four occurrences by j distinct rows, with all rows used. -/
abbrev Labeling (L : Type*) (j : ℕ) :=
  {p : (Fin 4 → Fin j) × (Fin j → L) // Function.Surjective p.1 ∧ Function.Injective p.2}

def assemble {L : Type*} {j : ℕ} (p : Labeling L j) (i : Fin 4) := p.val.2 (p.val.1 i)

def tupleRows {L : Type*} [DecidableEq L] (t : Fin 4 → L) := univ.image t

private def rowOfOccurrence {L : Type*} [DecidableEq L] (t : Fin 4 → L) (i : Fin 4) :
    ↥(tupleRows t) := ⟨t i,mem_image_of_mem t (mem_univ i)⟩

private theorem rowOfOccurrence_surj {L : Type*} [DecidableEq L] (t : Fin 4 → L) :
    Function.Surjective (rowOfOccurrence t) := by
  rintro ⟨b,hb⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  exact ⟨i,rfl⟩

/-- The orderings of the distinct rows index exactly the factorizations of
a fixed tuple. This holds also when j disagrees with the number of rows,
in which case both sides are empty. -/
noncomputable def labelFiberEquiv {L : Type*} [DecidableEq L] (j : ℕ) (t : Fin 4 → L) :
    (Fin j ≃ ↥(tupleRows t)) ≃ {p : Labeling L j // assemble p = t} := by
  classical
  let mk (e : Fin j ≃ ↥(tupleRows t)) : Labeling L j :=
    ⟨(fun i => e.symm (rowOfOccurrence t i), fun a => (e a).val),
      e.symm.surjective.comp (rowOfOccurrence_surj t),Subtype.val_injective.comp e.injective⟩
  have hm (e) : assemble (mk e) = t := by
    funext i
    exact congrArg Subtype.val (e.apply_symm_apply (rowOfOccurrence t i))
  let F (e : Fin j ≃ ↥(tupleRows t)) : {p : Labeling L j // assemble p = t} := ⟨mk e,hm e⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro e f he
    ext i
    exact congrArg (fun p : {p : Labeling L j // assemble p = t} => p.val.val.2 i) he
  · rintro ⟨p,hp⟩
    have ht (i : Fin 4) : p.val.2 (p.val.1 i) = t i := congrFun hp i
    have hmem (a : Fin j) : p.val.2 a ∈ tupleRows t := by
      obtain ⟨i,hi⟩ := p.property.1 a
      exact mem_image.mpr ⟨i,mem_univ _,(ht i).symm.trans (congrArg p.val.2 hi)⟩
    let g (a : Fin j) : ↥(tupleRows t) := ⟨p.val.2 a,hmem a⟩
    have hg : Function.Bijective g := by
      refine ⟨fun _ _ he => p.property.2 (congrArg Subtype.val he),?_⟩
      rintro ⟨b,hb⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact ⟨p.val.1 i,Subtype.ext (ht i)⟩
    let e := Equiv.ofBijective g hg
    refine ⟨e,Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))⟩
    funext i
    change e.symm (rowOfOccurrence t i) = p.val.1 i
    apply e.injective
    exact (e.apply_symm_apply _).trans (Subtype.ext (ht i).symm)

theorem label_fiber_card {L : Type*} [Fintype L] [DecidableEq L] (j : ℕ) (t : Fin 4 → L) :
    Fintype.card {p : Labeling L j // assemble p = t} =
      if (tupleRows t).card = j then j.factorial else 0 := by
  classical
  let e := labelFiberEquiv j t
  rw [← Fintype.card_congr e]
  by_cases h : (tupleRows t).card = j
  · rw [if_pos h]
    let eqv := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h)).symm
    simpa only [Fintype.card_fin] using Fintype.card_equiv eqv
  · rw [if_neg h]
    haveI : IsEmpty (Fin j ≃ ↥(tupleRows t)) := ⟨fun e => h (by
      simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr e).symm)⟩
    exact Fintype.card_eq_zero

/-- Exact reindexing at j: each tuple with j distinct rows is hit j! times.
F may have arbitrary sign and may be restricted to any subset by an indicator. -/
theorem labeling_sum {L : Type*} [Fintype L] [DecidableEq L] (j : ℕ) (F : (Fin 4 → L) → ℝ) :
    (∑ p : Labeling L j, F (assemble p)) =
    (j.factorial : ℝ) * ∑ t ∈ univ.filter (fun t : Fin 4 → L => (tupleRows t).card = j), F t := by
  classical
  rw [← Fintype.sum_fiberwise (assemble (L := L) (j := j)) (fun p => F (assemble p))]
  calc
    _ = ∑ t : Fin 4 → L, if (tupleRows t).card = j then (j.factorial : ℝ) * F t else 0 := by
      apply sum_congr rfl
      intro t _
      have he (q : {p : Labeling L j // assemble p = t}) : F (assemble q.val) = F t :=
        congrArg F q.property
      simp_rw [he]
      simp only [sum_const,card_univ,nsmul_eq_mul,label_fiber_card]
      split <;> simp
    _ = _ := by rw [← sum_filter, Finset.mul_sum]

/-- The project's original sum over ordered four-tuples exactly decomposes
into the four possible positive row counts and their surjective labelings. -/
theorem ordered_four_sum_by_distinct {L : Type*} [Fintype L] [DecidableEq L] (F : (Fin 4 → L) → ℝ) :
    (∑ t, F t) = ∑ j ∈ Icc 1 4, (∑ p : Labeling L j, F (assemble p)) / (j.factorial : ℝ) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun t : Fin 4 → L => (tupleRows t).card) (t := Icc 1 4) ?_ F]
  · apply sum_congr rfl
    intro j _
    rw [labeling_sum]
    exact (mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.factorial_ne_zero j))).symm
  · intro t _
    exact mem_Icc.mpr ⟨card_pos.mpr ⟨t 0,mem_image_of_mem _ (mem_univ _)⟩,
      card_image_le.trans (by simp)⟩

/-- Multiplicities of the surjective occurrence maps, before dividing out by
the orderings of the j rows. -/
theorem surjective_occurrence_counts :
    (Fintype.card {σ : Fin 4 → Fin 1 // Function.Surjective σ} = 1) ∧
    (Fintype.card {σ : Fin 4 → Fin 2 // Function.Surjective σ} = 14) ∧
    (Fintype.card {σ : Fin 4 → Fin 3 // Function.Surjective σ} = 36) ∧
    (Fintype.card {σ : Fin 4 → Fin 4 // Function.Surjective σ} = 24) := by decide

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.label_fiber_card
#print axioms Erdos394.CRTFourthMoment.labeling_sum
#print axioms Erdos394.CRTFourthMoment.ordered_four_sum_by_distinct
#print axioms Erdos394.CRTFourthMoment.surjective_occurrence_counts

import CRTFourthMoment

open Finset Filter
namespace Erdos394.CRTFourthMoment

/-- A common positive cutoff and a decay rate strictly less than one for
a finite family. Each original local assertion remains available for every
smaller cutoff; no monotonicity of the assertion in its constants is needed. -/
theorem uniform_strata_parameters {I : Type*} [Fintype I] [Nonempty I]
    (P : I → ℝ → ℝ → ℝ → Prop)
    (h : ∀ i, ∃ η ρ C : ℝ, 0 < η ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ δ, 0 < δ → δ ≤ η → P i δ ρ C) :
    ∃ η ρ : ℝ, ∃ r c : I → ℝ, 0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ i, 0 < r i ∧ r i ≤ ρ ∧ 0 < c i) ∧
      ∀ δ, 0 < δ → δ ≤ η → ∀ i, P i δ (r i) (c i) := by
  classical
  choose η r c hη hr hr1 hc h using h
  let lo := univ.inf' univ_nonempty η
  let hi := univ.sup' univ_nonempty r
  have hl (i : I) : lo ≤ η i := inf'_le _ (mem_univ i)
  have hh (i : I) : r i ≤ hi := le_sup' _ (mem_univ i)
  have hp : 0 < lo := (lt_inf'_iff _).mpr (fun i _ => hη i)
  have hp' : 0 < hi := (hr (Classical.arbitrary I)).trans_le (hh _)
  have h1 : hi < 1 := (sup'_lt_iff _).mpr (fun i _ => hr1 i)
  exact ⟨lo,hi,r,c,hp,hp',h1,fun i => ⟨hr i,hh i,hc i⟩,fun δ hδ hδη i => h i δ hδ (hδη.trans (hl i))⟩

/-- A version directly indexed as in the fourth moment sum: 1≤j≤4 and
0≤r<j. Local constants can depend on rank and multiplicity but not on m. -/
theorem uniform_rank_parameters (P : ℕ → ℕ → ℝ → ℝ → ℝ → Prop)
    (h : ∀ j ∈ Icc 1 4, ∀ r ∈ range j,
      ∃ η ρ C : ℝ, 0 < η ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
        ∀ δ, 0 < δ → δ ≤ η → P j r δ ρ C) :
    ∃ η ρ C : ℝ, 0 < η ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ δ, 0 < δ → δ ≤ η → ∀ j ∈ Icc 1 4, ∀ r ∈ range j,
      ∃ ρ' C' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ 0 < C' ∧ C' ≤ C ∧ P j r δ ρ' C' := by
  classical
  let I := Σ j : ↥(Icc 1 4 : Finset ℕ), Fin j.val
  letI : Nonempty I := ⟨⟨⟨1,by decide⟩,⟨0,by decide⟩⟩⟩
  obtain ⟨η,ρ,r,c,hη,hρ,hρ1,he,hP⟩ := uniform_strata_parameters
    (fun i : I => P i.1.val i.2.val) (fun i => h i.1.val i.1.property i.2.val (mem_range.mpr i.2.isLt))
  let C := univ.sup' univ_nonempty c
  have hC (i : I) : c i ≤ C := le_sup' _ (mem_univ i)
  refine ⟨η,ρ,C,hη,hρ,hρ1, (he (Classical.arbitrary I)).2.2.trans_le (hC _),?_⟩
  intro δ hδ hδη j hj r' hr'
  let i : I := ⟨⟨j,hj⟩,⟨r',mem_range.mp hr'⟩⟩
  exact ⟨r i,c i,(he i).1,(he i).2.1,(he i).2.2,hC i,hP δ hδ hδη i⟩

/-- The actual triangular index set has ten terms. This bound keeps the
geometric error unmultiplied by a fourth power of x. -/
theorem sum_rank_envelopes {A ρ x : ℝ} (m : ℕ) (hA : 0 ≤ A) (hx : 0 ≤ x)
    (F : ℕ → ℕ → ℝ)
    (h : ∀ j ∈ Icc 1 4, ∀ r ∈ range j, ∃ ρ' C' : ℝ,
      0 ≤ ρ' ∧ ρ' ≤ ρ ∧ 0 ≤ C' ∧ C' ≤ A ∧
      F j r ≤ C' * ((m:ℝ)+1) * ρ'^m * x^3) :
    (∑ j ∈ Icc 1 4, ∑ r ∈ range j, F j r) ≤ (10*A) * ((m:ℝ)+1) * ρ^m * x^3 := by
  have hh (j) (hj : j ∈ Icc 1 4) (r) (hr : r ∈ range j) :
      F j r ≤ A*((m:ℝ)+1)*ρ^m*x^3 := by
    obtain ⟨b,C,hb,hb',_,hC,hf⟩ := h j hj r hr
    apply hf.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity)) (pow_le_pow_left₀ hb hb' _)
      (pow_nonneg hb _) (by positivity)
  let c := A*((m:ℝ)+1)*ρ^m*x^3
  calc
    _ ≤ ∑ j ∈ Icc 1 4, ∑ _r ∈ range j, c := sum_le_sum (fun j hj => sum_le_sum (hh j hj))
    _ = 10*c := by
      simp only [sum_const,card_range,nsmul_eq_mul,← sum_mul]
      have hnum : (∑ j ∈ Icc (1:ℕ) 4, (j:ℝ)) = 10 := by
        rw [← Nat.cast_sum]
        norm_num [show (∑ j ∈ Icc (1:ℕ) 4, j) = 10 by decide]
      rw [hnum]
    _ = _ := by dsimp [c]; ring

/-- Numerical closing step from the full-rank, deficient and replacement
terms, in the normalization used by the integrated first-positive bound. -/
theorem assemble_moment_envelope (m : ℕ) {M H U E A ρ x : ℝ}
    (hx : 1 ≤ x) (hρ : 0 ≤ ρ) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (hM : M ≤ H+U+E) (hH : H ≤ x+3*x^2) (hU : U ≤ A*((m:ℝ)+1)*ρ^m*x^3) :
    let B := 4 + A + E
    M ≤ B*x^2 + B*((m:ℝ)+1)*ρ^m*x^3 + B := by
  let B := 4 + A + E
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hx2 : x ≤ x^2 := by nlinarith [mul_nonneg hx' (sub_nonneg.mpr hx)]
  have hA' : A*((m:ℝ)+1)*ρ^m*x^3 ≤ B*((m:ℝ)+1)*ρ^m*x^3 := by
    dsimp [B]; gcongr; linarith
  have h4 : 4*x^2 ≤ B*x^2 := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg x)
  change M ≤ B*x^2 + B*((m:ℝ)+1)*ρ^m*x^3 + B
  have hEB : E ≤ B := by dsimp [B]; linarith
  linarith

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.uniform_strata_parameters
#print axioms Erdos394.CRTFourthMoment.uniform_rank_parameters
#print axioms Erdos394.CRTFourthMoment.sum_rank_envelopes
#print axioms Erdos394.CRTFourthMoment.assemble_moment_envelope

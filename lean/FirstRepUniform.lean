import CRTFirstPositive
import MomentTailUniform

open Finset MeasureTheory
namespace Erdos394.CRTFourthMoment
noncomputable section

/-- Convert a dimension-independent moment envelope at the grid points to
the normalized first-hit bound required by the arithmetic twist. -/
theorem first_rep_uniform_of_grid_moment (k : ℕ) [NeZero k] (hk : 2 ≤ k) {A ρ : ℝ}
    (hA : 0 ≤ A) (hr₀ : 0 ≤ ρ) (hr₁ : ρ < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m : ℕ) [Nonempty (NonzeroWord (Fin m) k)], 0 < m →
    ∀ (q : Fin m → ℕ), (∀ i, 0 < q i) → Pairwise (fun i j => (q i).Coprime (q j)) →
    (∀ i, k ≤ q i) →
    (let L := k^m-1
     ∀ i ∈ Icc 1 L,
      let h := (i:ℝ)/L
      let B := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h
      (∫ u, ((∑ b : NonzeroWord (Fin m) k, B.indicator (fun _ => (1:ℝ))
        (∑ j, (b.val j).val • originalUnitPhase q u j)) - (i:ℝ))^4
          ∂Measure.pi (fun j => uniformUnitMeasure (q j))) ≤
        A*(i:ℝ)^2 + A*((m:ℝ)+1)*ρ^m*(i:ℝ)^3 + A) →
    (∫ u, univ.inf' univ_nonempty (fun b : NonzeroWord (Fin m) k =>
        (AddCircle.equivIoc (1:ℝ) 0 (∑ i, (b.val i).val • originalUnitPhase q u i)).val)
        ∂Measure.pi (fun i => uniformUnitMeasure (q i))) ≤ D/(k:ℝ)^m := by
  obtain ⟨D,hD,hD'⟩ := moment_tail_uniform_constant k hk hA hr₀ hr₁
  refine ⟨2*D,by positivity,?_⟩
  intro m _ hm q hq hp hd hM
  let L := k^m-1
  have hK := one_lt_pow₀ (by omega : 1 < k) hm.ne'
  have hL : 0 < (L:ℝ) := by dsimp [L]; exact_mod_cast (by omega : 0 < k^m-1)
  have hcomp : (k:ℝ)^m ≤ 2*(L:ℝ) := by dsimp [L]; exact_mod_cast (by omega : k^m ≤ 2*(k^m-1))
  have ht := original_first_positive_mean q hq hp hd (A := 2*A) (C := A*((m:ℝ)+1)*ρ^m) (E := 0)
    (by positivity) (by positivity) (by
      simp only [Fintype.card_fin]
      intro i hi
      exact divide_moment_envelope (by exact_mod_cast (mem_Icc.mp hi).1) hA (hM i hi))
  simp only [Fintype.card_fin, mul_zero,add_zero,integral_const_mul] at ht
  have hb := ht.trans (hD' m hm)
  apply (le_div_iff₀ (pow_pos (by exact_mod_cast (show 0 < k by omega)) _)).mpr
  rw [mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right hcomp (integral_nonneg (fun _ =>
    le_inf' _ _ (fun b _ => (AddCircle.equivIoc (1:ℝ) 0 _).property.1.le))))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.first_rep_uniform_of_grid_moment

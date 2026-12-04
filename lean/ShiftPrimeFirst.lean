import ShiftOriginalMoment
import ShiftFirstCore

open Filter Finset MeasureTheory
namespace Erdos394
open CRTFourthMoment

private theorem shiftOriginalFirst_fin_explicit {k m : ℕ} [NeZero k] (S : ShiftAlphabet k) [Nonempty (NonzeroWord (Fin m) k)]
    (q : Fin m → ℕ) (u : ∀ i, ↥(unitResidues (q i))) :
    shiftOriginalFirst S q u = univ.inf' univ_nonempty (fun b : NonzeroWord (Fin m) k =>
        (AddCircle.equivIoc (1:ℝ) 0 (∑ i, S.digit (b.val i) • originalUnitPhase q u i)).val) := by
  unfold shiftOriginalFirst
  congr 2

set_option maxHeartbeats 2500000 in
/-- The uniform mean of the original first positive CRT representative. -/
theorem shift_prime_power_first_mean {k : ℕ} [NeZero k] (S : ShiftAlphabet k) (hk : 2 ≤ k) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m : ℕ) [Nonempty (NonzeroWord (Fin m) k)], 0 < m →
      ∀ (p e : Fin m → ℕ), (∀ i, (p i).Prime) → (∀ i, 0 < e i) →
      Pairwise (fun i j => (p i^e i).Coprime (p j^e j)) → (∀ i, S.cap < p i^e i) →
      (∫ u, shiftOriginalFirst S (fun i => p i ^ e i) u
        ∂Measure.pi (fun i => uniformUnitMeasure (p i ^ e i))) ≤ D/(k:ℝ)^m := by
  obtain ⟨A,ρ,hA,hr,hr1,hM⟩ := shift_original_count_fourth_moment S hk
  obtain ⟨D,hD,hf⟩ := shift_first_rep_uniform_of_grid_moment S hk hA.le hr.le hr1
  refine ⟨D,hD,?_⟩
  intro m _ hm p e hp _ hpair hd
  simp_rw [shiftOriginalFirst_fin_explicit]
  refine hf m hm (fun i => p i ^ e i) (fun i => pow_pos (hp i).pos _) hpair hd ?_
  dsimp only
  intro i hi
  let L := k^m-1
  have hkp := one_lt_pow₀ (by omega : 1 < k) hm.ne'
  have hL : 0 < (L:ℝ) := by dsimp [L]; exact_mod_cast (by omega : 0 < k^m-1)
  have hi1 : 1 ≤ (i:ℝ) := by exact_mod_cast (mem_Icc.mp hi).1
  have hiL : (i:ℝ) ≤ L := by exact_mod_cast (mem_Icc.mp hi).2
  let h := (i:ℝ)/L
  have hx : (L:ℝ)*h = i := by dsimp only [h]; field_simp
  have hb := hM m hm p e hp hd hpair h (div_nonneg (Nat.cast_nonneg i) hL.le)
    ((div_le_one hL).mpr hiL)
  change 1 ≤ (L:ℝ)*h → _ at hb
  specialize hb (by rw [hx]; exact hi1)
  change (∫ u, (shiftOriginalCount S (fun j => p j^e j) h u - (L:ℝ)*h)^4
    ∂Measure.pi (fun j => uniformUnitMeasure (p j^e j))) ≤
      A*((L:ℝ)*h)^2+A*((m:ℝ)+1)*ρ^m*((L:ℝ)*h)^3+A at hb
  rw [hx] at hb
  exact hb

end Erdos394
#print axioms Erdos394.shift_prime_power_first_mean

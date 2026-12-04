import OriginalMoment
import FirstRepUniform
import UpperFromPrimeFirst
import RealCutoff
import EndpointChecks

open Filter Finset MeasureTheory
open scoped Asymptotics
namespace Erdos394
open CRTFourthMoment

private theorem originalFirst_fin_explicit {k m : ℕ} [NeZero k] [Nonempty (NonzeroWord (Fin m) k)]
    (q : Fin m → ℕ) (u : ∀ i, ↥(unitResidues (q i))) :
    originalFirst (k := k) q u = univ.inf' univ_nonempty (fun b : NonzeroWord (Fin m) k =>
        (AddCircle.equivIoc (1:ℝ) 0 (∑ i, (b.val i).val • originalUnitPhase q u i)).val) := by
  unfold originalFirst
  congr 2
  exact Subsingleton.elim _ _

set_option maxHeartbeats 2500000 in
/-- The uniform mean of the original first positive CRT representative. -/
theorem prime_power_first_mean (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m : ℕ) [Nonempty (NonzeroWord (Fin m) k)], 0 < m →
      ∀ (p e : Fin m → ℕ), (∀ i, (p i).Prime) → (∀ i, 0 < e i) →
      Pairwise (fun i j => (p i^e i).Coprime (p j^e j)) → (∀ i, k ≤ p i^e i) →
      (∫ u, originalFirst (k := k) (fun i => p i ^ e i) u
        ∂Measure.pi (fun i => uniformUnitMeasure (p i ^ e i))) ≤ D/(k:ℝ)^m := by
  obtain ⟨A,ρ,hA,hr,hr1,hM⟩ := original_count_fourth_moment k hk
  obtain ⟨D,hD,hf⟩ := first_rep_uniform_of_grid_moment k hk hA.le hr.le hr1
  refine ⟨D,hD,?_⟩
  intro m _ hm p e hp _ hpair hd
  simp_rw [originalFirst_fin_explicit]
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
  change (∫ u, (originalCount (k := k) (fun j => p j^e j) h u - (L:ℝ)*h)^4
    ∂Measure.pi (fun j => uniformUnitMeasure (p j^e j))) ≤
      A*((L:ℝ)*h)^2+A*((m:ℝ)+1)*ρ^m*((L:ℝ)*h)^3+A at hb
  rw [hx] at hb
  exact hb

/-- Upper bound for every fixed k, with a positive constant independent of X. -/
theorem sharpOrder_upper {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, sumT k X ≤ C*scale k X := by
  letI : NeZero k := ⟨by omega⟩
  obtain ⟨C,hC⟩ := UpperShell.upper_from_fin_prime_first hk (prime_power_first_mean k hk)
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [hC,eventually_ge_atTop (2:ℕ)] with X hX h2
  have hl := (Real.log_pos (show 1 < (X:ℝ) by exact_mod_cast (by omega : 1<X))).le
  exact hX.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (div_nonneg (by positivity) (Real.rpow_nonneg hl _)))

/-- The two-sided sharp order, with the original least admissible positive
start t and the summation over 1 through X. -/
theorem sharp_order : SharpOrderTarget := by
  intro k hk
  obtain ⟨c,hc,hlo⟩ := sharpOrder_lower (by omega : 0<k)
  obtain ⟨C,hC,hhi⟩ := sharpOrder_upper hk
  exact ⟨c,C,hc,hC,hlo.and hhi⟩

theorem sharp_order_real {k : ℕ} (hk : 2 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      c*(X^2/(Real.log X)^a k) ≤ sumT k ⌊X⌋₊ ∧
      sumT k ⌊X⌋₊ ≤ C*(X^2/(Real.log X)^a k) :=
  sharpOrder_real_cutoff (by omega) (sharp_order k hk)

/-- The exponent 1/2 is attained and every larger exponent fails. -/
theorem optimal_half :
    (∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
        c*((X:ℝ)^2 / (Real.log X)^(1/2:ℝ)) ≤ sumT 2 X ∧
        sumT 2 X ≤ C*((X:ℝ)^2 / (Real.log X)^(1/2:ℝ))) ∧
    (∀ b : ℝ, 1/2 < b → ¬ ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
        sumT 2 X ≤ C*((X:ℝ)^2 / (Real.log X)^b)) := by
  refine ⟨?_,fun _ hb => no_upper_above_half hb⟩
  simpa only [SharpOrder,scale,show a 2 = 1/2 by norm_num [a]] using sharp_order 2 (by decide)

theorem quantitative_ratio {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop,
      sumT (k+1) X / sumT k X ≤ A * Real.log (X:ℝ)^(-(1/((k:ℝ)*((k:ℝ)+1)))) :=
  quantitative_ratio_of_sharp_order (by omega) (sharp_order k hk) (sharp_order (k+1) (by omega))

theorem erdos_hall_questions : firstQuestion ∧ secondQuestion := qualitative_of_sharp_order sharp_order

/-- The two-sided estimate with the logarithmic exponent displayed and the
positive constants chosen before the cutoff. -/
theorem sharp_order_explicit (k : ℕ) (hk : 2 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      c*X^2/(Real.log X)^(1-1/(k:ℝ)) ≤ sumT k ⌊X⌋₊ ∧
      sumT k ⌊X⌋₊ ≤ C*X^2/(Real.log X)^(1-1/(k:ℝ)) := by
  simpa only [a,one_div,mul_div_assoc] using sharp_order_real hk

end Erdos394

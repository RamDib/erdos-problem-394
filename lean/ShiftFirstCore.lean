import ShiftDefs
import FirstRepUniform

open MeasureTheory Finset
open scoped BigOperators
namespace Erdos394.CRTFourthMoment
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} [NeZero k]

/-- Realize shift labels in the ambient interval up to the largest shift. -/
def embedShiftWord (S : ShiftAlphabet k) (b : NonzeroWord I k) : NonzeroWord I (S.cap+1) :=
  ⟨fun i => ⟨S.digit (b.val i),Nat.lt_succ_of_le (S.le_cap _)⟩, by
    intro hz
    apply b.property
    funext i
    apply S.injective
    rw [Pi.zero_apply,S.digit_zero]
    exact congrArg Fin.val (congrFun hz i)⟩

def shiftOriginalFirst (S : ShiftAlphabet k) (q : I → ℕ) [Nonempty (NonzeroWord I k)]
    (u : ∀ i, ↥(unitResidues (q i))) : ℝ := by
  classical
  exact univ.inf' univ_nonempty (fun b : NonzeroWord I k =>
    (AddCircle.equivIoc (1:ℝ) 0 (∑ i, S.digit (b.val i) • originalUnitPhase q u i)).val)

private theorem shift_word_lift (S : ShiftAlphabet k) (q : I → ℕ) (hq : ∀ i,0 < q i)
    (hpair : Pairwise fun i j => (q i).Coprime (q j)) (hd : ∀ i,S.cap < q i)
    (u : ∀ i, ↥(unitResidues (q i))) (b : NonzeroWord I k) :
    wordRepresentative q u (embedShiftWord S b).val =
      (AddCircle.equivIoc (1:ℝ) 0 (∑ i, S.digit (b.val i) • originalUnitPhase q u i)).val :=
  wordRepresentative_eq_positiveLift q hq hpair (fun i => hd i) u (embedShiftWord S b)

/-- Transfer the original open-count fourth moments to the actual first
positive representative of a nonzero CRT digit word. No independence or
continuity assumption on a test boundary is needed. -/
theorem shift_original_first_positive_mean (S : ShiftAlphabet k) [Nonempty (NonzeroWord I k)]
    (q : I → ℕ) (hq : ∀ i,0 < q i) (hpair : Pairwise fun i j => (q i).Coprime (q j))
    (hd : ∀ i,S.cap < q i) {A C E : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hm : let L := k^Fintype.card I-1
      ∀ i ∈ Icc 1 L, let h := (i:ℝ)/L
      let B := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h
      (∫ u, ((∑ b : NonzeroWord I k, B.indicator (fun _ => (1:ℝ))
        (∑ j, S.digit (b.val j) • originalUnitPhase q u j)) - (i:ℝ))^4
          ∂Measure.pi (fun j => uniformUnitMeasure (q j)))/(i:ℝ)^4 ≤ A/(i:ℝ)^2 + C/i + E) :
    let L := k^Fintype.card I-1
    (∫ u, (L:ℝ)*univ.inf' univ_nonempty (fun b : NonzeroWord I k =>
        (AddCircle.equivIoc (1:ℝ) 0 (∑ i, S.digit (b.val i) • originalUnitPhase q u i)).val)
      ∂Measure.pi (fun j => uniformUnitMeasure (q j))) ≤ 1+2*A+C*(1+Real.log L)+L*E := by
  classical
  let L := k^Fintype.card I-1
  have hL : 0 < L := by dsimp [L]; rw [← card_nonzeroWord (I := I) k]; exact Fintype.card_pos
  letI (j : I) : IsProbabilityMeasure (uniformUnitMeasure (q j)) := by
    constructor
    rw [uniformUnitMeasure, Measure.smul_apply, smul_eq_mul,
      Measure.count_apply_finite _ (Set.toFinite _)]
    have hu : (Set.toFinite (Set.univ : Set ↥(unitResidues (q j)))).toFinset = univ := by ext; simp
    rw [hu,card_univ,Fintype.card_coe]
    change ENNReal.ofReal (1 / ((q j).totient : ℝ)) * ((q j).totient : ENNReal) = 1
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    have hφ : ((q j).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (hq j)).ne'
    simp [hφ]
  dsimp only
  simp_rw [← shift_word_lift S q hq hpair hd]
  apply firstHit_mean_of_moments (Measure.pi (fun j => uniformUnitMeasure (q j)))
    (fun u (b : NonzeroWord I k) => wordRepresentative q u (embedShiftWord S b).val)
    (fun u b => (wordRepresentative_mem_Ioo q hq hpair (fun i => hd i) u (embedShiftWord S b)).1)
    (fun u b => (wordRepresentative_mem_Ioo q hq hpair (fun i => hd i) u (embedShiftWord S b)).2.le) hL hA hC
  intro i hi
  have hl : (i:ℝ)/L ≤ 1 := (div_le_one (by exact_mod_cast hL : 0 < (L:ℝ))).2
    (by exact_mod_cast (mem_Icc.mp hi).2)
  have hh := hm i hi
  have ht (u : ∀ j, ↥(unitResidues (q j))) (b : NonzeroWord I k) :=
    wordRepresentative_open_test q u (embedShiftWord S b).val hl
  dsimp only at hh
  change (∫ u, ((∑ b : NonzeroWord I k, (((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 ((i:ℝ)/L)).indicator (fun _ => (1:ℝ)) (∑ j, S.digit (b.val j) • originalUnitPhase q u j))-(i:ℝ))^4 ∂Measure.pi (fun j => uniformUnitMeasure (q j)))/(i:ℝ)^4 ≤ _ at hh
  dsimp only [embedShiftWord] at ht
  simpa only [Set.indicator,ht,embedShiftWord] using hh

/-- Convert a dimension-independent moment envelope at the grid points to
the normalized first-hit bound required by the arithmetic twist. -/
theorem shift_first_rep_uniform_of_grid_moment (S : ShiftAlphabet k) (hk : 2 ≤ k) {A ρ : ℝ}
    (hA : 0 ≤ A) (hr₀ : 0 ≤ ρ) (hr₁ : ρ < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m : ℕ) [Nonempty (NonzeroWord (Fin m) k)], 0 < m →
    ∀ (q : Fin m → ℕ), (∀ i, 0 < q i) → Pairwise (fun i j => (q i).Coprime (q j)) →
    (∀ i, S.cap < q i) →
    (let L := k^m-1
     ∀ i ∈ Icc 1 L,
      let h := (i:ℝ)/L
      let B := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h
      (∫ u, ((∑ b : NonzeroWord (Fin m) k, B.indicator (fun _ => (1:ℝ))
        (∑ j, S.digit (b.val j) • originalUnitPhase q u j)) - (i:ℝ))^4
          ∂Measure.pi (fun j => uniformUnitMeasure (q j))) ≤
        A*(i:ℝ)^2 + A*((m:ℝ)+1)*ρ^m*(i:ℝ)^3 + A) →
    (∫ u, univ.inf' univ_nonempty (fun b : NonzeroWord (Fin m) k =>
        (AddCircle.equivIoc (1:ℝ) 0 (∑ i, S.digit (b.val i) • originalUnitPhase q u i)).val)
        ∂Measure.pi (fun i => uniformUnitMeasure (q i))) ≤ D/(k:ℝ)^m := by
  obtain ⟨D,hD,hD'⟩ := moment_tail_uniform_constant k hk hA hr₀ hr₁
  refine ⟨2*D,by positivity,?_⟩
  intro m _ hm q hq hp hd hM
  let L := k^m-1
  have hK := one_lt_pow₀ (by omega : 1 < k) hm.ne'
  have hL : 0 < (L:ℝ) := by dsimp [L]; exact_mod_cast (by omega : 0 < k^m-1)
  have hcomp : (k:ℝ)^m ≤ 2*(L:ℝ) := by dsimp [L]; exact_mod_cast (by omega : k^m ≤ 2*(k^m-1))
  have ht := shift_original_first_positive_mean S q hq hp hd (A := 2*A) (C := A*((m:ℝ)+1)*ρ^m) (E := 0)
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
#print axioms Erdos394.CRTFourthMoment.shift_first_rep_uniform_of_grid_moment

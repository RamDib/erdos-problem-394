import ShiftPatterns

open Finset
namespace Erdos394.CRTFourthMoment

/-- Two selected letters are collinear if read as their indices, but linearly
independent as columns of the actual sparse alphabet {0,1,2,3,5}. -/
private def sparseFive : ShiftAlphabet 5 where
  digit := ![0,1,2,3,5]
  injective := by decide
  digit_zero := rfl
  cap := 5
  le_cap := by decide

private def twoLetters : Fin 2 → DigitColumn 5 2 := ![![1,2],![2,4]]

private def marked (i : Fin 2) : ↥(frequentDigitColumns twoLetters 1) :=
  ⟨twoLetters i,by
    classical
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have hn : 1 ≤ (univ.filter fun t => twoLetters t = twoLetters i).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    change (1:ℝ)*2/Fintype.card (DigitColumn 5 2) ≤ _
    simpa only [DigitColumn,Fintype.card_fun,Fintype.card_fin] using
      (show (1:ℝ)*2/((5^2 : ℕ):ℝ) ≤ _ from le_trans (by norm_num : (1:ℝ)*2/((5^2:ℕ):ℝ) ≤ 1) (Nat.one_le_cast.mpr hn))⟩

theorem sparse_column_minor :
    shiftDigitMatrix sparseFive twoLetters 1 0 (marked 0) *
      shiftDigitMatrix sparseFive twoLetters 1 1 (marked 1) -
      shiftDigitMatrix sparseFive twoLetters 1 0 (marked 1) *
      shiftDigitMatrix sparseFive twoLetters 1 1 (marked 0) = 1 ∧
    frequentDigitMatrix twoLetters 1 0 (marked 0) * frequentDigitMatrix twoLetters 1 1 (marked 1) -
      frequentDigitMatrix twoLetters 1 0 (marked 1) * frequentDigitMatrix twoLetters 1 1 (marked 0) = 0 := by
  decide

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.sparse_column_minor

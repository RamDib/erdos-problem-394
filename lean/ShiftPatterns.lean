import ShiftDefs
import GroupedDistinct
import StrictRankSum

open Finset MeasureTheory
open scoped BigOperators
namespace Erdos394.CRTFourthMoment

variable {k : ℕ} [NeZero k]

/-- The actual real digit values; indices of repeated column patterns remain in Fin k. -/
noncomputable def shiftDigitGrid (A : Erdos394.ShiftAlphabet k) : Finset ℝ :=
  (univ : Finset (Fin k)).image (fun x => (A.digit x : ℝ))

def shiftDigitVector {j : ℕ} (A : Erdos394.ShiftAlphabet k) (v : DigitColumn k j) (i : Fin j) : ℝ :=
  A.digit (v i)

theorem shiftDigitVector_injective (A : Erdos394.ShiftAlphabet k) (j : ℕ) :
    Function.Injective (shiftDigitVector (j := j) A) := by
  intro v v' hv
  funext i
  apply A.injective
  exact_mod_cast (show (A.digit (v i) : ℝ) = A.digit (v' i) from congrFun hv i)

theorem shiftDigitVector_mem_grid {j : ℕ} (A : Erdos394.ShiftAlphabet k) (v : DigitColumn k j) (i : Fin j) :
    shiftDigitVector A v i ∈ shiftDigitGrid A := mem_image.mpr ⟨v i,mem_univ _,rfl⟩

theorem card_shiftDigitGrid (A : Erdos394.ShiftAlphabet k) : (shiftDigitGrid A).card = k := by
  classical
  have hi : Function.Injective (fun x => (A.digit x : ℝ)) :=
    fun x y h => A.injective (by exact_mod_cast (show (A.digit x : ℝ) = A.digit y from h))
  rw [shiftDigitGrid,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

/-- The entries of the torus homomorphism are integer digit values, which may be sparse. -/
def shiftDigitMatrix {j m : ℕ} (A : Erdos394.ShiftAlphabet k) (w : Fin m → DigitColumn k j) (δ : ℝ)
    (i : Fin j) (v : ↥(frequentDigitColumns w δ)) : ℤ := A.digit (v.val i)

noncomputable def shiftDigitSpan {j m : ℕ} (A : Erdos394.ShiftAlphabet k) (w : Fin m → DigitColumn k j) (δ : ℝ) :=
  LinearMap.range (Matrix.mulVecLin (fun i v => (shiftDigitMatrix A w δ i v : ℝ)))

theorem frequent_shift_column_mem {j m : ℕ} (A : Erdos394.ShiftAlphabet k)
    (w : Fin m → DigitColumn k j) (δ : ℝ) (v : ↥(frequentDigitColumns w δ)) :
    shiftDigitVector A v.val ∈ shiftDigitSpan A w δ := by
  let M : Matrix (Fin j) ↥(frequentDigitColumns w δ) ℝ := fun i v => shiftDigitMatrix A w δ i v
  have hc : M.col v ∈ LinearMap.range M.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨v,rfl⟩
  have he : M.col v = shiftDigitVector A v.val := by
    funext i
    change (((A.digit (v.val i) : ℕ) : ℤ) : ℝ) = (A.digit (v.val i) : ℝ)
    norm_cast
  exact he ▸ hc

noncomputable def strictShiftWords (A : Erdos394.ShiftAlphabet k) (j m r : ℕ) (δ : ℝ) :
    Finset (Fin m → DigitColumn k j) := by
  classical
  exact univ.filter fun w => Module.finrank ℝ (shiftDigitSpan A w δ) = r ∧
    (gridPoints (shiftDigitGrid A) (shiftDigitSpan A w δ)).card < k^r

noncomputable def validStrictShiftWords (A : Erdos394.ShiftAlphabet k) (j m r : ℕ) (δ : ℝ) :
    Finset (ValidColumnWords k j m) := by
  classical
  exact univ.filter (fun w => w.val ∈ strictShiftWords A j m r δ)

/-- The exponential gap is uniform even in the numerical values of the
injective digit coding, for fixed k, j, r. -/
theorem strictShiftWords_card (k j r : ℕ) [NeZero k] : ∃ η ρ : ℝ,
    0 < η ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (A : Erdos394.ShiftAlphabet k) (m : ℕ) (δ : ℝ), 0 < δ → δ ≤ η →
      ((strictShiftWords A j m r δ).card : ℝ) ≤ (2:ℝ)^(k^j) * ((k:ℝ)^r*ρ)^m := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn : 0 < k^r := pow_pos hk _
  obtain ⟨η,ρ,hη,hρ,hρ',hgap⟩ := varying_frequent_alphabets (A := k^j) (T := k^r-1)
    (R := (k:ℝ)^r) (by exact_mod_cast (by omega : k^r-1 < k^r))
  refine ⟨η,ρ,hη,hρ,hρ',?_⟩
  intro A m δ hδ hδη
  let W (w : Fin m → DigitColumn k j) := shiftDigitSpan A w δ
  let S (w : Fin m → DigitColumn k j) := univ.filter fun b => shiftDigitVector A b ∈ W w
  apply hgap (DigitColumn k j) (by simp [DigitColumn]) _ _ S _ hδ hδη
  · intro w hw
    have hs : (gridPoints (shiftDigitGrid A) (W w)).card < k^r := (mem_filter.mp hw).2.2
    exact (alphabet_in_span_card_le_grid _ (shiftDigitVector_injective A j) (shiftDigitGrid A)
      (shiftDigitVector_mem_grid A) (W w)).trans (by omega)
  · intro w _ b hb
    let b' : ↥(frequentDigitColumns w δ) := ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,frequent_shift_column_mem A w δ b'⟩

/-- Removing column words with a repeated or zero row can only decrease the count. -/
theorem validStrictShiftWords_card_le (A : Erdos394.ShiftAlphabet k) (j m r : ℕ) (δ : ℝ) :
    (validStrictShiftWords A j m r δ).card ≤ (strictShiftWords A j m r δ).card := by
  classical
  exact card_le_card_of_injOn Subtype.val (fun _ hw => (mem_filter.mp hw).2) Subtype.val_injective.injOn

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.frequent_shift_column_mem
#print axioms Erdos394.CRTFourthMoment.strictShiftWords_card
#print axioms Erdos394.CRTFourthMoment.validStrictShiftWords_card_le

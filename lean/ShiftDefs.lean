import Erdos394
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Polynomial.Eval.Defs

open Finset
namespace Erdos394
noncomputable section

/-- The polynomial with prescribed nonnegative shifts. -/
def shiftPolynomial (D : Finset ℕ) : Polynomial ℕ :=
  ∏ d ∈ D, (Polynomial.X + Polynomial.C d)

def shiftWindow (D : Finset ℕ) (m : ℕ) : ℕ := ∏ d ∈ D, (m+d)

@[simp] theorem shiftPolynomial_eval (D : Finset ℕ) (m : ℕ) :
    (shiftPolynomial D).eval m = shiftWindow D m := by
  simp [shiftPolynomial, shiftWindow, Polynomial.eval_prod]

theorem shift_factor_dvd {D : Finset ℕ} {d : ℕ} (hd : d ∈ D) (m : ℕ) :
    m+d ∣ shiftWindow D m := dvd_prod_of_mem _ hd

/-- The least positive admissible integer; zero is the default on empty domains. -/
def shiftLeast (D : Finset ℕ) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, 0 < m ∧ n ∣ shiftWindow D m then Nat.find h else 0

theorem shiftLeast_spec {D : Finset ℕ} (hD : 0 ∈ D) {n : ℕ} (hn : 0 < n) :
    0 < shiftLeast D n ∧ n ∣ shiftWindow D (shiftLeast D n) := by
  have h : ∃ m : ℕ, 0 < m ∧ n ∣ shiftWindow D m :=
    ⟨n,hn,by simpa using shift_factor_dvd hD n⟩
  rw [shiftLeast, dif_pos h]
  exact Nat.find_spec h

theorem shiftLeast_pos {D : Finset ℕ} (hD : 0 ∈ D) {n : ℕ} (hn : 0 < n) :
    0 < shiftLeast D n := (shiftLeast_spec hD hn).1

theorem shiftLeast_dvd {D : Finset ℕ} (hD : 0 ∈ D) {n : ℕ} (hn : 0 < n) :
    n ∣ shiftWindow D (shiftLeast D n) := (shiftLeast_spec hD hn).2

theorem shiftLeast_le_of_dvd {D : Finset ℕ} {n m : ℕ} (hm : 0 < m) (hd : n ∣ shiftWindow D m) :
    shiftLeast D n ≤ m := by
  rw [shiftLeast,dif_pos ⟨m,hm,hd⟩]
  exact Nat.find_min' _ ⟨hm,hd⟩

theorem shiftLeast_le {D : Finset ℕ} (_hD : 0 ∈ D) {n m : ℕ} (hm : 0 < m)
    (hd : n ∣ shiftWindow D m) : shiftLeast D n ≤ m := shiftLeast_le_of_dvd hm hd

def shiftSumNat (D : Finset ℕ) (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, (shiftLeast D n : ℝ)

def shiftSum (D : Finset ℕ) (X : ℝ) : ℝ := shiftSumNat D ⌊X⌋₊

@[simp] theorem shiftLeast_range (k n : ℕ) : shiftLeast (range k) n = t k n := rfl

/-- Labels and values are kept separate; only the number of labels enters the exponent. -/
structure ShiftAlphabet (k : ℕ) [NeZero k] where
  digit : Fin k → ℕ
  injective : Function.Injective digit
  digit_zero : digit 0 = 0
  cap : ℕ
  le_cap : ∀ i, digit i ≤ cap

namespace ShiftAlphabet
variable {k : ℕ} [NeZero k]

def digits (A : ShiftAlphabet k) : Finset ℕ := univ.image A.digit

theorem mem_digits (A : ShiftAlphabet k) (i : Fin k) : A.digit i ∈ A.digits :=
  mem_image_of_mem _ (mem_univ i)

theorem zero_mem_digits (A : ShiftAlphabet k) : 0 ∈ A.digits := A.digit_zero ▸ A.mem_digits 0

@[simp] theorem card_digits (A : ShiftAlphabet k) : A.digits.card = k := by
  simp [digits,card_image_of_injective _ A.injective]

def ofFinset (D : Finset ℕ) (hD : 0 ∈ D) [NeZero D.card] : ShiftAlphabet D.card where
  digit := D.orderEmbOfFin rfl
  injective := (D.orderEmbOfFin rfl).injective
  digit_zero := by
    change D.orderEmbOfFin rfl ⟨0, NeZero.pos D.card⟩ = 0
    rw [orderEmbOfFin_zero rfl]
    exact Nat.le_zero.mp (min'_le _ _ hD)
  cap := D.max' ⟨0,hD⟩
  le_cap i := le_max' _ _ (orderEmbOfFin_mem _ _ i)

@[simp] theorem digits_ofFinset (D : Finset ℕ) (hD : 0 ∈ D) [NeZero D.card] :
    (ofFinset D hD).digits = D := by
  ext d
  simp only [digits, mem_image, mem_univ, true_and, ofFinset]
  change d ∈ Set.range (D.orderEmbOfFin rfl) ↔ d ∈ D
  rw [range_orderEmbOfFin]
  rfl

end ShiftAlphabet
end
end Erdos394

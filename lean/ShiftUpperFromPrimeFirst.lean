import ShiftCRTFirstReindex
import ShiftUpperFromTwistMean

open Finset MeasureTheory Filter
open scoped BigOperators
namespace Erdos394.ShiftUpperShell
open Erdos394.CRTFourthMoment
open Erdos394.UpperShell (activeBlocks card_activeBlocks)
noncomputable section

theorem shellMean_le_one {digits : Finset ℕ} {s : ℕ} (hk : 0 ∈ digits) (hs : 0 < s) : shellMean digits s ≤ 1 := by
  classical
  letI : NeZero s := ⟨hs.ne'⟩
  simp only [shellMean,dif_pos hk,dif_pos hs,meanFraction]
  apply (div_le_one (mul_pos (by exact_mod_cast hs) (by exact_mod_cast Nat.totient_pos.mpr hs))).mpr
  calc
    _ ≤ ∑ _ : (ZMod s)ˣ, (s:ℝ) := by
      apply sum_le_sum
      intro a _
      exact_mod_cast leastCoefficient_le hk hs (a : ZMod s).val s hs
        ((dvd_mul_left s (a : ZMod s).val).trans (by simpa using shift_factor_dvd hk ((a : ZMod s).val*s)))
    _ = _ := by simp [ZMod.card_units_eq_totient,mul_comm]


/-- The first-fraction input needed by the end-to-end proof. It is stated
for nonempty lists of pairwise coprime prime powers above the digit cap. -/
theorem upper_from_fin_prime_first {k : ℕ} [NeZero k] (alphabet : ShiftAlphabet k) (hk : 2 ≤ k)
    (hm : ∃ D : ℝ, 0 < D ∧ ∀ (m : ℕ) [Nonempty (NonzeroWord (Fin m) k)], 0 < m →
      ∀ (p e : Fin m → ℕ), (∀ i, (p i).Prime) → (∀ i, 0 < e i) →
      Pairwise (fun i j => (p i^e i).Coprime (p j^e j)) → (∀ i, alphabet.cap < p i^e i) →
      (∫ u, shiftOriginalFirst alphabet (fun i => p i ^ e i) u
        ∂Measure.pi (fun i => uniformUnitMeasure (p i ^ e i))) ≤ D/(k:ℝ)^m) :
    ∃ A : ℝ, ∀ᶠ X : ℕ in atTop, shiftSumNat alphabet.digits X ≤ A*scale k X := by
  classical
  obtain ⟨D,hD,hd⟩ := hm
  apply upper_from_twist_mean k (alphabet.cap+1) (by omega : 1 ≤ k) alphabet.zero_mem_digits
  refine ⟨D+1,by linarith,?_⟩
  intro s hs
  let S := activeBlocks (alphabet.cap+1) s
  let m := Fintype.card ↥S
  have hm' : m = (s.primeFactors.filter (alphabet.cap+1 ≤ ·)).card := (Fintype.card_coe S).trans (card_activeBlocks (alphabet.cap+1) s)
  rw [← hm']
  by_cases hm0 : m = 0
  · rw [hm0,pow_zero,div_one]
    linarith [shellMean_le_one alphabet.zero_mem_digits hs]
  · have hpow : 1 < k^m := Nat.one_lt_pow hm0 (by omega)
    have hnI : 0 < Fintype.card (NonzeroWord ↥S k) := by
      rw [card_nonzeroWord]
      change 0 < k^m-1
      omega
    letI : Nonempty (NonzeroWord ↥S k) := Fintype.card_pos_iff.mp hnI
    have hnF : 0 < Fintype.card (NonzeroWord (Fin m) k) := by
      rw [card_nonzeroWord,Fintype.card_fin]
      omega
    letI : Nonempty (NonzeroWord (Fin m) k) := Fintype.card_pos_iff.mp hnF
    let f : Fin m ≃ ↥S := (Fintype.equivFin ↥S).symm
    let p (i : Fin m) : ℕ := (f i).val.val
    let e (i : Fin m) : ℕ := s.factorization (p i)
    have hp (i : Fin m) : (p i).Prime := Nat.prime_of_mem_primeFactors (f i).val.property
    have he (i : Fin m) : 0 < e i := (hp i).factorization_pos_of_dvd hs.ne' (Nat.mem_primeFactors.mp (f i).val.property).2.1
    have hpair : Pairwise fun i j => (p i^e i).Coprime (p j^e j) := by
      intro i j h
      apply Nat.Coprime.pow
      apply (hp i).coprime_iff_not_dvd.mpr
      intro hd'
      have := (Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hd'
      exact h (f.injective (Subtype.ext (Subtype.ext this)))
    have hsize (i : Fin m) : alphabet.cap < p i ^ e i :=
      (show alphabet.cap < p i from (mem_filter.mp (f i).property).2).trans_le (Nat.le_pow (he i))
    have hfirst := hd m (by omega) p e hp he hpair hsize
    apply (shiftShellMean_le_first_equivFin (s := s) alphabet hs).trans
    apply hfirst.trans
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end
end Erdos394.ShiftUpperShell
#print axioms Erdos394.ShiftUpperShell.shellMean_le_one
#print axioms Erdos394.ShiftUpperShell.upper_from_fin_prime_first

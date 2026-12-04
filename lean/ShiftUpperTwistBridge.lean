import ShiftUpperShellBlock
import UpperTwistBridge

open Finset
open scoped BigOperators
namespace Erdos394.ShiftUpperShell
open Erdos394.CRTFourthMoment
open Erdos394.UpperShell (twistEquiv positiveResidue digitNumerator firstNumerator)
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem posResidue_congr (Q n : ℕ) : Nat.ModEq Q (positiveResidue Q n) n := by
  unfold positiveResidue Nat.ModEq
  split <;> simp_all

private theorem posResidue_pos {Q : ℕ} (hQ : 0 < Q) (n : ℕ) : 0 < positiveResidue Q n := by
  unfold positiveResidue
  split <;> omega

private theorem digit_congr (q : I → ℕ) (u : ∀ i, ↥(unitResidues (q i))) (b : I → ℕ) (i : I) :
    Nat.ModEq (q i) (digitNumerator q u b) (b i * groupedNumerator q u) := by
  let f (j : I) := b j * ((u j).val * cofactor q j)
  have hdiv : q i ∣ ∑ j ∈ univ.erase i, f j := by
    apply dvd_sum
    intro j hj
    have hmem : i ∈ (univ : Finset I).erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,mem_univ _⟩
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_prod_of_mem q hmem) _) _
  have h : Nat.ModEq (q i) (digitNumerator q u b) (f i) := by
    rw [show digitNumerator q u b = (∑ j ∈ univ.erase i, f j) + f i from (sum_erase_add _ _ (mem_univ i)).symm]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hdiv).add (Nat.ModEq.refl (f i))
  exact h.trans ((groupedNumerator_modEq q u i).symm.mul_left (b i))

private theorem prod_dvd (q : I → ℕ) (hpair : Pairwise fun i j => (q i).Coprime (q j))
    {v : ℕ} (h : ∀ i, q i ∣ v) : (∏ i, q i) ∣ v := by
  suffices ∀ S : Finset I, (∏ i ∈ S, q i) ∣ v from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    have co : (q i).Coprime (∏ j ∈ S, q j) := Nat.coprime_prod_right_iff.mpr (fun j hj =>
      hpair (show i ≠ j from fun he => hi (he ▸ hj)))
    exact co.mul_dvd_of_dvd_of_dvd (h i) ih

/-- The positive representative of each digit-phase sum is an admissible
coefficient in the defining minimum of the arithmetic shell weight. -/
theorem leastCoefficient_le_digit {digits : Finset ℕ} (hk : 0 ∈ digits) (q : I → ℕ) [NeZero (∏ i, q i)]
    (hq : ∀ i, 0 < q i) (hpair : Pairwise fun i j => (q i).Coprime (q j))
    (u : ∀ i, ↥(unitResidues (q i))) (b : I → ℕ) (hb : ∀ i, b i ∈ digits) :
    leastCoefficient (s := ∏ i, q i) hk (prod_pos (fun i _ => hq i))
      ((twistEquiv q hq hpair u : (ZMod (∏ i, q i))ˣ) : ZMod (∏ i, q i)).val ≤
      positiveResidue (∏ i, q i) (digitNumerator q u b) := by
  let Q := ∏ i, q i
  let A : (ZMod Q)ˣ := twistEquiv q hq hpair u
  let a := (A : ZMod Q).val
  let v := positiveResidue Q (digitNumerator q u b)
  let g : (ZMod Q)ˣ := ZMod.unitOfCoprime (groupedNumerator q u) (mem_filter.mp ((groupedUnitsEquiv q hq hpair u).property)).2.symm
  have hglobal : Q ∣ a * groupedNumerator q u + 1 := by
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    have hg : (groupedNumerator q u : ZMod Q) = g := (ZMod.coe_unitOfCoprime _ (mem_filter.mp ((groupedUnitsEquiv q hq hpair u).property)).2.symm).symm
    change ((A : ZMod Q).val : ZMod Q) * (groupedNumerator q u : ZMod Q) + 1 = 0
    rw [ZMod.natCast_zmod_val,hg]
    change ((-(g⁻¹) : (ZMod Q)ˣ) : ZMod Q) * (g : ZMod Q) + 1 = 0
    simp
  apply leastCoefficient_le hk _ _ _ (posResidue_pos (prod_pos (fun i _ => hq i)) _)
  apply prod_dvd q hpair
  intro i
  have hqi : q i ∣ Q := dvd_prod_of_mem q (mem_univ i)
  have hmod : Nat.ModEq (q i) v (b i * groupedNumerator q u) :=
    ((posResidue_congr Q _).of_dvd hqi).trans (digit_congr q u b i)
  have hm : Nat.ModEq (q i) (a*v+b i) (b i * (a*groupedNumerator q u+1)) := by
    convert (hmod.mul_left a).add_right (b i) using 1
    ring
  have hd : q i ∣ a*v+b i := (hm.dvd_iff (dvd_refl _)).mpr
    (dvd_mul_of_dvd_right (hqi.trans hglobal) _)
  exact hd.trans (shift_factor_dvd (hb i) (a*v))

/-- Mean shell coefficient bounded by the first-positive fraction on the
actual independent uniform product of all local unit residues. -/
theorem shellMean_le_uniform_first {digits : Finset ℕ} (hk : 0 ∈ digits) (q : I → ℕ) [NeZero (∏ i, q i)]
    (hq : ∀ i, 0 < q i) (hpair : Pairwise fun i j => (q i).Coprime (q j))
    (L : Finset (I → ℕ)) (hL : L.Nonempty) (hb : ∀ b ∈ L, ∀ i, b i ∈ digits) :
    shellMean digits (∏ i, q i) ≤
      (∑ u : (∀ i, ↥(unitResidues (q i))),
        (firstNumerator q u L hL : ℝ) / (∏ i, q i : ℕ)) / (Fintype.card (∀ i, ↥(unitResidues (q i))) : ℝ) := by
  classical
  let Q := ∏ i, q i
  let hQ : 0 < Q := prod_pos (fun i _ => hq i)
  let e := twistEquiv q hq hpair
  let B (a : (ZMod Q)ˣ) : ℝ := leastCoefficient hk hQ (a : ZMod Q).val
  have hpoint (u : ∀ i, ↥(unitResidues (q i))) : B (e u) ≤ (firstNumerator q u L hL : ℝ) := by
    have hm := min'_mem (L.image fun b => positiveResidue Q (digitNumerator q u b)) (hL.image _)
    obtain ⟨b,hb',he⟩ := mem_image.mp hm
    have heq : positiveResidue Q (digitNumerator q u b) = firstNumerator q u L hL := he
    rw [← heq]
    dsimp only [B]
    exact_mod_cast leastCoefficient_le_digit hk q hq hpair u b (hb _ hb')
  have hcard := (Fintype.card_congr e).trans (ZMod.card_units_eq_totient Q)
  change shellMean digits Q ≤ _
  simp only [shellMean,dif_pos hk,dif_pos hQ,meanFraction]
  change (∑ a, B a) / ((Q:ℝ)*Q.totient) ≤ _
  rw [← Equiv.sum_comp e B,hcard,← sum_div,div_div]
  exact div_le_div_of_nonneg_right (sum_le_sum fun u _ => hpoint u) (by positivity)

end
end Erdos394.ShiftUpperShell
#print axioms Erdos394.ShiftUpperShell.leastCoefficient_le_digit
#print axioms Erdos394.ShiftUpperShell.shellMean_le_uniform_first

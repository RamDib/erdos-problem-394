import ShiftUpperTwistBridge
import UpperActivePhases

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.ShiftUpperShell
open Erdos394.CRTFourthMoment
open Erdos394.UpperShell (positiveLift digitPhase firstPhase firstNumerator digitNumerator positiveResidue digitPhase_positiveLift
  uniform_mean_eq_integral activeBlocks primeBlock)
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

private def extendDigits (S : Finset I) (b : ↥S → ℕ) (i : I) : ℕ :=
  if h : i ∈ S then b ⟨i,h⟩ else 0

private theorem phase_extend (S : Finset I) (q : I → ℕ) (u : ∀ i, ↥(unitResidues (q i))) (b : ↥S → ℕ) :
    digitPhase q u (extendDigits S b) =
      digitPhase (fun i : ↥S => q i) (fun i => u i) b := by
  unfold digitPhase
  let F (i : I) := extendDigits S b i • ((((u i).val : ℝ) / q i : ℝ) : UnitAddCircle)
  have hz : ∀ i ∈ univ, i ∉ S → F i = 0 := by intro i _ hi; simp [F,extendDigits,hi]
  change (∑ i, F i) = _
  rw [← sum_subset (subset_univ S) hz, S.sum_subtype (fun _ => Iff.rfl) F]
  apply sum_congr rfl
  intro i _
  simp [F,extendDigits,i.property]

private theorem avg_fst {U A B : Type*} [Fintype U] [Fintype A] [Fintype B] [Nonempty B]
    (e : U ≃ A × B) (F : A → ℝ) :
    (∑ u, F (e u).1) / (Fintype.card U : ℝ) = (∑ a, F a) / (Fintype.card A : ℝ) := by
  let g (p : A × B) := F p.1
  have he := Equiv.sum_comp e g
  change (∑ u, g (e u)) / _ = _
  rw [he,Fintype.card_congr e,Fintype.card_prod,Fintype.sum_prod_type]
  simp only [g,sum_const,card_univ,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
  have hn : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm (Fintype.card B : ℝ)]
  exact mul_div_mul_right _ _ hn

private theorem mean_restrict (S : Finset I) (q : I → ℕ) (hq : ∀ i, 0 < q i)
    (F : (∀ i : ↥S, ↥(unitResidues (q i))) → ℝ) :
    (∑ u : (∀ i, ↥(unitResidues (q i))), F (fun i => u i)) / (Fintype.card (∀ i, ↥(unitResidues (q i))) : ℝ) =
      (∑ u, F u) / (Fintype.card (∀ i : ↥S, ↥(unitResidues (q i))) : ℝ) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun i => ↥(unitResidues (q i)))
  let Comp := ∀ i : {i // i ∉ S}, ↥(unitResidues (q i))
  have hne (i : I) : Nonempty ↥(unitResidues (q i)) := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_coe,unitResidues,← Nat.totient_eq_card_coprime]
    exact Nat.totient_pos.mpr (hq i)
  letI : Nonempty Comp := ⟨fun i => Classical.choice (hne i)⟩
  exact avg_fst (B := Comp) e F

/-- The arithmetic shell mean is bounded by the expectation in the original
independent unit-fraction model on the active coordinates, with all inactive
digit constraints set to zero. -/
theorem shellMean_le_active_phase {digits : Finset ℕ} (hk : 0 ∈ digits) (q : I → ℕ) [NeZero (∏ i, q i)]
    (hq : ∀ i, 0 < q i) (hpair : Pairwise fun i j => (q i).Coprime (q j)) (S : Finset I)
    (L : Finset (↥S → ℕ)) (hL : L.Nonempty) (hb : ∀ b ∈ L, ∀ i, b i ∈ digits) :
    shellMean digits (∏ i, q i) ≤
      (∑ u : (∀ i : ↥S, ↥(unitResidues (q i))), firstPhase (fun i : ↥S => q i) u L hL) /
        (Fintype.card (∀ i : ↥S, ↥(unitResidues (q i))) : ℝ) := by
  classical
  let L' := L.image (extendDigits S)
  have hL' : L'.Nonempty := hL.image _
  have hB (b : I → ℕ) (h : b ∈ L') (i : I) : b i ∈ digits := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    by_cases hi : i ∈ S <;> simp [extendDigits,hi,hb v hv,hk]
  apply (shellMean_le_uniform_first hk q hq hpair L' hL' hB).trans
  rw [← mean_restrict S q hq (fun u => firstPhase (fun i : ↥S => q i) u L hL)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro u _
  have hm := min'_mem (L.image (fun b => positiveLift (digitPhase (fun i : ↥S => q i) (fun i => u i) b))) (hL.image _)
  obtain ⟨b,hbL,he⟩ := mem_image.mp hm
  change positiveLift _ = firstPhase _ _ L hL at he
  rw [←he,← phase_extend S q u b,digitPhase_positiveLift q hq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast min'_le _ _ (mem_image_of_mem (fun b => positiveResidue (∏ i, q i) (digitNumerator q u b))
    (mem_image_of_mem (extendDigits S) hbL))

theorem shellMean_prime_active_integral {digits : Finset ℕ} (T : ℕ) {s : ℕ} (hk : 0 ∈ digits) (hs : 0 < s)
    (L : Finset (↥(activeBlocks T s) → ℕ)) (hL : L.Nonempty) (hb : ∀ b ∈ L, ∀ i, b i ∈ digits) :
    shellMean digits s ≤ ∫ u, firstPhase (fun i : ↥(activeBlocks T s) => primeBlock s i) u L hL
      ∂MeasureTheory.Measure.pi (fun i : ↥(activeBlocks T s) => uniformUnitMeasure (primeBlock s i)) := by
  classical
  let q := primeBlock s
  have hq (p : ↥s.primeFactors) : 0 < q p := pow_pos (Nat.prime_of_mem_primeFactors p.property).pos _
  have he : ∏ i, q i = s := by
    change (∏ i : ↥s.primeFactors, i.val ^ s.factorization i.val) = s
    rw [Finset.prod_coe_sort s.primeFactors (fun p => p ^ s.factorization p)]
    exact Nat.factorization_prod_pow_eq_self hs.ne'
  letI : NeZero (∏ i, q i) := ⟨by rw [he]; exact hs.ne'⟩
  have hpair : Pairwise fun i j => (q i).Coprime (q j) := by
    intro i j hij
    apply Nat.Coprime.pow
    have hi := Nat.prime_of_mem_primeFactors i.property
    have hj := Nat.prime_of_mem_primeFactors j.property
    apply hi.coprime_iff_not_dvd.mpr
    intro hd
    exact hij (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hi hj).mp hd))
  calc
    shellMean digits s = shellMean digits (∏ i, q i) := congrArg (shellMean digits) he.symm
    _ ≤ _ := (shellMean_le_active_phase hk q hq hpair (activeBlocks T s) L hL hb).trans_eq
      (uniform_mean_eq_integral _ _)

end
end Erdos394.ShiftUpperShell
#print axioms Erdos394.ShiftUpperShell.shellMean_le_active_phase
#print axioms Erdos394.ShiftUpperShell.shellMean_prime_active_integral

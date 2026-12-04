import OriginalGrouped
import FirstHitGrid

open MeasureTheory Finset
open scoped BigOperators
namespace Erdos394.CRTFourthMoment
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Multiplying by the complementary product isolates the i-th unit
coordinate in the circle, by killing every other cyclic component. -/
theorem isolate_original_phase (q : I → ℕ) (hq : ∀ i, 0 < q i)
    (u : ∀ i, ↥(unitResidues (q i))) (b : I → ℕ) (i : I) :
    cofactor q i • (∑ j, b j • originalUnitPhase q u j) =
      cofactor q i • (b i • originalUnitPhase q u i) := by
  rw [Finset.smul_sum]
  apply sum_eq_single i
  · intro j _ hji
    obtain ⟨d,hd⟩ := dvd_prod_of_mem q (show j ∈ univ.erase i from mem_erase.mpr ⟨hji,mem_univ _⟩)
    change cofactor q i = q j*d at hd
    letI : NeZero (q j) := ⟨(hq j).ne'⟩
    have he : originalUnitPhase q u j = ZMod.toAddCircle ((u j).val : ZMod (q j)) :=
      (ZMod.toAddCircle_natCast _).symm
    rw [he, ← map_nsmul, ← map_nsmul, hd]
    simp [nsmul_eq_mul,Nat.cast_mul]
  · simp

/-- Digit vectors in the CRT grid evaluate to distinct phases for each
choice of the unit numerators, including composite and prime-power moduli. -/
theorem original_word_phase_injective {k : ℕ} (q : I → ℕ) (hq : ∀ i, 0 < q i)
    (hpair : Pairwise fun i j => (q i).Coprime (q j)) (hd : ∀ i,k ≤ q i)
    (u : ∀ i, ↥(unitResidues (q i))) :
    Function.Injective (fun b : I → Fin k => ∑ i, (b i).val • originalUnitPhase q u i) := by
  intro b c he
  funext i
  apply Fin.ext
  apply Nat.ModEq.eq_of_lt_of_lt _ ((b i).isLt.trans_le (hd i)) ((c i).isLt.trans_le (hd i))
  letI : NeZero (q i) := ⟨(hq i).ne'⟩
  have hc : (q i).Coprime (cofactor q i) := Nat.coprime_prod_right_iff.2 (fun j hj => hpair (mem_erase.mp hj).1.symm)
  have hu : (q i).Coprime (u i).val := (mem_filter.mp (u i).property).2
  have hz := congrArg (fun z : UnitAddCircle => cofactor q i • z) he
  change cofactor q i • (∑ j, (b j).val • originalUnitPhase q u j) =
      cofactor q i • (∑ j, (c j).val • originalUnitPhase q u j) at hz
  rw [isolate_original_phase q hq u (fun j => (b j).val),isolate_original_phase q hq u (fun j => (c j).val)] at hz
  have hu' : originalUnitPhase q u i = ZMod.toAddCircle ((u i).val : ZMod (q i)) := (ZMod.toAddCircle_natCast _).symm
  rw [hu',← map_nsmul,← map_nsmul,← map_nsmul,← map_nsmul,ZMod.toAddCircle_inj] at hz
  simp only [nsmul_eq_mul] at hz
  apply Nat.ModEq.cancel_right_of_coprime hu
  apply Nat.ModEq.cancel_left_of_coprime hc
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_mul] using hz

theorem original_nonzero_phase {k : ℕ} [NeZero k] (q : I → ℕ) (hq : ∀ i,0 < q i)
    (hpair : Pairwise fun i j => (q i).Coprime (q j)) (hd : ∀ i,k ≤ q i)
    (u : ∀ i, ↥(unitResidues (q i))) (b : NonzeroWord I k) :
    ∑ i, (b.val i).val • originalUnitPhase q u i ≠ 0 := by
  intro h
  apply b.property
  apply original_word_phase_injective q hq hpair hd u
  simpa only [Pi.zero_apply,Fin.val_zero,zero_smul,sum_const_zero] using h

/-- Real representative of the row phase in the standard interval [0,1). -/
def wordRepresentative {k : ℕ} (q : I → ℕ) (u : ∀ i, ↥(unitResidues (q i))) (b : I → Fin k) : ℝ :=
  (AddCircle.equivIco (1:ℝ) 0 (∑ i, (b i).val • originalUnitPhase q u i)).val

omit [DecidableEq I] in
theorem wordRepresentative_coe {k : ℕ} (q : I → ℕ) (u : ∀ i, ↥(unitResidues (q i))) (b : I → Fin k) :
    ((wordRepresentative q u b : ℝ) : UnitAddCircle) = ∑ i, (b i).val • originalUnitPhase q u i :=
  (AddCircle.equivIco (1:ℝ) 0).symm_apply_apply _

theorem wordRepresentative_mem_Ioo {k : ℕ} [NeZero k] (q : I → ℕ) (hq : ∀ i,0 < q i)
    (hpair : Pairwise fun i j => (q i).Coprime (q j)) (hd : ∀ i,k ≤ q i)
    (u : ∀ i, ↥(unitResidues (q i))) (b : NonzeroWord I k) : wordRepresentative q u b.val ∈ Set.Ioo 0 1 := by
  have hb := (AddCircle.equivIco (1:ℝ) 0 (∑ i,(b.val i).val • originalUnitPhase q u i)).property
  have h0 : wordRepresentative q u b.val ≠ 0 := by
    intro hh
    have he := wordRepresentative_coe q u b.val
    rw [hh,AddCircle.coe_zero] at he
    exact original_nonzero_phase q hq hpair hd u b he.symm
  exact ⟨lt_of_le_of_ne hb.1 h0.symm,by simpa only [zero_add] using hb.2⟩

omit [DecidableEq I] in
/-- The literal open interval in the moment calculation agrees exactly with
the two real comparisons in the first-hit estimate, also at h=1. -/
theorem wordRepresentative_open_test {k : ℕ} (q : I → ℕ) (u : ∀ i, ↥(unitResidues (q i))) (b : I → Fin k)
    {h : ℝ} (h1 : h ≤ 1) :
    (∑ i, (b i).val • originalUnitPhase q u i) ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h ↔
      (0 < wordRepresentative q u b ∧ wordRepresentative q u b < h) := by
  constructor
  · rintro ⟨x,hx,he⟩
    have hb := (AddCircle.equivIco (1:ℝ) 0 (∑ i,(b i).val • originalUnitPhase q u i)).property
    have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      (show x ∈ Set.Ico 0 (0+1:ℝ) from ⟨hx.1.le,by simpa only [zero_add] using hx.2.trans_le h1⟩) hb).1
      (he.trans (wordRepresentative_coe q u b).symm)
    change x = wordRepresentative q u b at hh
    rwa [← hh]
  · intro hm
    exact ⟨_,hm,wordRepresentative_coe q u b⟩

/-- The [0,1) and (0,1] representatives agree on every nonzero digit word. -/
theorem wordRepresentative_eq_positiveLift {k : ℕ} [NeZero k] (q : I → ℕ) (hq : ∀ i,0 < q i)
    (hpair : Pairwise fun i j => (q i).Coprime (q j)) (hd : ∀ i,k ≤ q i)
    (u : ∀ i, ↥(unitResidues (q i))) (b : NonzeroWord I k) :
    wordRepresentative q u b.val =
      (AddCircle.equivIoc (1:ℝ) 0 (∑ i, (b.val i).val • originalUnitPhase q u i)).val := by
  have hb := wordRepresentative_mem_Ioo q hq hpair hd u b
  let t : Set.Ioc (0:ℝ) (0+1) := ⟨_,hb.1,by simpa only [zero_add] using hb.2.le⟩
  have he : (AddCircle.equivIoc (1:ℝ) 0).symm t = ∑ i, (b.val i).val • originalUnitPhase q u i :=
    wordRepresentative_coe q u b.val
  have hh := congrArg (AddCircle.equivIoc (1:ℝ) 0) he
  rw [Equiv.apply_symm_apply] at hh
  exact congrArg Subtype.val hh

/-- Transfer the original open-count fourth moments to the actual first
positive representative of a nonzero CRT digit word. No independence or
continuity assumption on a test boundary is needed. -/
theorem original_first_positive_mean {k : ℕ} [NeZero k] [Nonempty (NonzeroWord I k)]
    (q : I → ℕ) (hq : ∀ i,0 < q i) (hpair : Pairwise fun i j => (q i).Coprime (q j))
    (hd : ∀ i,k ≤ q i) {A C E : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hm : let L := k^Fintype.card I-1
      ∀ i ∈ Icc 1 L, let h := (i:ℝ)/L
      let B := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h
      (∫ u, ((∑ b : NonzeroWord I k, B.indicator (fun _ => (1:ℝ))
        (∑ j, (b.val j).val • originalUnitPhase q u j)) - (i:ℝ))^4
          ∂Measure.pi (fun j => uniformUnitMeasure (q j)))/(i:ℝ)^4 ≤ A/(i:ℝ)^2 + C/i + E) :
    let L := k^Fintype.card I-1
    (∫ u, (L:ℝ)*univ.inf' univ_nonempty (fun b : NonzeroWord I k =>
        (AddCircle.equivIoc (1:ℝ) 0 (∑ i, (b.val i).val • originalUnitPhase q u i)).val)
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
  simp_rw [← wordRepresentative_eq_positiveLift q hq hpair hd]
  apply firstHit_mean_of_moments (Measure.pi (fun j => uniformUnitMeasure (q j)))
    (fun u (b : NonzeroWord I k) => wordRepresentative q u b.val)
    (fun u b => (wordRepresentative_mem_Ioo q hq hpair hd u b).1)
    (fun u b => (wordRepresentative_mem_Ioo q hq hpair hd u b).2.le) hL hA hC
  intro i hi
  have hl : (i:ℝ)/L ≤ 1 := (div_le_one (by exact_mod_cast hL : 0 < (L:ℝ))).2
    (by exact_mod_cast (mem_Icc.mp hi).2)
  have hh := hm i hi
  have ht (u : ∀ j, ↥(unitResidues (q j))) (b : NonzeroWord I k) :=
    wordRepresentative_open_test q u b.val hl
  dsimp only at hh
  change (∫ u, ((∑ b : NonzeroWord I k, (((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 ((i:ℝ)/L)).indicator (fun _ => (1:ℝ)) (∑ j, (b.val j).val • originalUnitPhase q u j))-(i:ℝ))^4 ∂Measure.pi (fun j => uniformUnitMeasure (q j)))/(i:ℝ)^4 ≤ _ at hh
  simpa only [Set.indicator,ht] using hh

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.original_word_phase_injective
#print axioms Erdos394.CRTFourthMoment.original_nonzero_phase
#print axioms Erdos394.CRTFourthMoment.wordRepresentative_open_test
#print axioms Erdos394.CRTFourthMoment.wordRepresentative_eq_positiveLift
#print axioms Erdos394.CRTFourthMoment.original_first_positive_mean

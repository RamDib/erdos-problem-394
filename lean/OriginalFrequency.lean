import GroupedDistinct
import OriginalClassData

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment

/-- The modulus used by the actual grouped-column correlation contains one
prime factor for each column equal to that selected pattern. -/
theorem selectedWord_modulus_frequency {k j m : ℕ} (w : Fin m → DigitColumn k j)
    (S : Finset (DigitColumn k j)) (v : ↥S) (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (he : ∀ i, 0 < e i)
    (hcop : Pairwise fun i l => (p i ^ e i).Coprime (p l ^ e l)) :
    (fiberModulus (selectedWordGroup w S) (fun i => p i ^ e i) v).primeFactors.card =
      (univ.filter fun i => w i = v.val).card := by
  classical
  rw [primeFactors_card_fiberModulus _ _ _ hp he hcop]
  let eqv : groupFiber (selectedWordGroup w S) (some v) ≃ ↥(univ.filter fun i => w i = v.val) :=
    Equiv.subtypeEquivRight (fun i => by
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · exact fun h => selectedWordGroup_digit w S v ⟨i,h⟩
      · intro h
        unfold selectedWordGroup
        split
        next _ => exact congrArg some (Subtype.ext h)
        next hn => exact (hn (h ▸ v.property)).elim)
  exact (Fintype.card_congr eqv).trans (Fintype.card_coe _)

theorem frequent_coupling_modulus_gt_one {k j m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (δ : ℝ) (hδ : 0 < δ) (w : Fin m → DigitColumn k j) (v : ↥(frequentDigitColumns w δ))
    (q : Fin m → ℕ) (hq : ∀ i, 1 < q i) :
    1 < fiberModulus (selectedWordGroup w (frequentDigitColumns w δ)) q v := by
  classical
  have hfr := (mem_filter.mp v.property).2
  change δ * ↑m / (Fintype.card (DigitColumn k j) : ℝ) ≤ ↑(univ.filter fun i => w i = v.val).card at hfr
  have hc : Fintype.card (DigitColumn k j) = k^j := by simp [DigitColumn]
  rw [hc] at hfr
  have hpos : 0 < (univ.filter fun i => w i = v.val).card := by
    exact_mod_cast ((show (0:ℝ)<δ*↑m/↑(k^j) by positivity).trans_le hfr)
  obtain ⟨i,hi⟩ := card_pos.mp hpos
  obtain ⟨_,hi⟩ := mem_filter.mp hi
  let g := selectedWordGroup w (frequentDigitColumns w δ)
  have hv : g i = some v := by
    dsimp [g,selectedWordGroup]
    rw [dif_pos (hi ▸ v.property)]
    exact congrArg some (Subtype.ext hi)
  let i' : groupFiber g (some v) := ⟨i,hv⟩
  exact (hq i).trans_le (Nat.le_of_dvd (prod_pos fun t _ => (hq t.val).le)
    (dvd_prod_of_mem (fun t : groupFiber g (some v) => q t.val) (mem_univ i')))

/-- For the actual manuscript threshold δm/k^j, every per-tuple four-row
replacement weight is bounded by C b^{-m}, simultaneously over j ≤ 4,
dimensions, words, and prime powers. -/
theorem frequent_four_weight_geometric (k b : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m j : ℕ), j ≤ 4 → ∀ (w : Fin m → DigitColumn k j)
      (row : Fin 4 → Fin j) (p e : Fin m → ℕ), (∀ i, (p i).Prime) → (∀ i, 0 < e i) →
      Pairwise (fun i l => (p i ^ e i).Coprime (p l ^ e l)) →
      (8 * ∑ a, ∑ v : ↥(frequentDigitColumns w δ), ((v.val (row a)).val : ℝ) *
        unitPhaseError (fiberModulus (selectedWordGroup w (frequentDigitColumns w δ))
          (fun i => p i ^ e i) v)) ≤ C / (b : ℝ)^m := by
  classical
  obtain ⟨d,hd⟩ := exists_nat_ge ((k : ℝ)^4 / δ)
  have hdk : (k:ℝ)^4 ≤ (d:ℝ)*δ := (div_le_iff₀ hδ).mp hd
  obtain ⟨C,hC,hbound⟩ := phase_error_uniform_geometric d b hb
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ⟨32 * (k:ℝ)^4 * k * C, by positivity,?_⟩
  intro m j hj w row p e hp he hcop
  let S := frequentDigitColumns w δ
  let Q v := fiberModulus (selectedWordGroup w S) (fun i => p i ^ e i) v
  have hdim : Fintype.card (DigitColumn k j) = k^j := by simp [DigitColumn]
  have hkj : k^j ≤ k^4 := Nat.pow_le_pow_right hk hj
  have hfreq (v : ↥S) : m ≤ d * (Q v).primeFactors.card := by
    rw [selectedWord_modulus_frequency w S v p e hp he hcop]
    have hv := (mem_filter.mp v.property).2
    change δ * ↑m / (Fintype.card (DigitColumn k j) : ℝ) ≤ ↑(univ.filter fun i => w i = v.val).card at hv
    rw [hdim,Nat.cast_pow] at hv
    have hcount := (div_le_iff₀ (pow_pos hk' _)).mp hv
    have hkj' : (k:ℝ)^j ≤ (k:ℝ)^4 := by exact_mod_cast hkj
    have hmul := mul_le_mul_of_nonneg_left (hkj'.trans hdk)
      (show 0 ≤ ((univ.filter fun i => w i = v.val).card : ℝ) by positivity)
    have hreal : (m:ℝ) ≤ d * ((univ.filter fun i => w i = v.val).card : ℝ) := by
      apply le_of_mul_le_mul_left (a := δ) _ hδ
      linarith only [hcount.trans hmul,show δ * ((d:ℝ) * ((univ.filter fun i => w i = v.val).card : ℝ)) =
        ((univ.filter fun i => w i = v.val).card : ℝ) * (d*δ) by ring]
    exact_mod_cast hreal
  have hterm (a : Fin 4) (v : ↥S) : ((v.val (row a)).val : ℝ) * unitPhaseError (Q v) ≤
      k * (C/(b:ℝ)^m) := by
    have hQ : 0 < Q v := prod_pos fun i _ => pow_pos (hp i.val).pos _
    exact mul_le_mul (by exact_mod_cast (v.val (row a)).isLt.le) (hbound _ _ hQ (hfreq v))
      (by unfold unitPhaseError; positivity) hk'.le
  have hcard : (Fintype.card ↥S : ℝ) ≤ (k:ℝ)^4 := by
    exact_mod_cast (show Fintype.card ↥S ≤ k^4 from by
      rw [Fintype.card_coe]; exact (card_le_univ S).trans (hdim.le.trans hkj))
  have ht := sum_le_sum (s := (univ : Finset (Fin 4))) fun a _ =>
    sum_le_sum (s := (univ : Finset ↥S)) (fun v _ => hterm a v)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hg := mul_le_mul_of_nonneg_right hcard
    (by positivity : 0 ≤ (k:ℝ) * (C/(b:ℝ)^m))
  change 8 * (∑ a, ∑ v : ↥S, _ * unitPhaseError (Q v)) ≤ _
  linarith [show 32 * (k:ℝ)^4 * k * C / (b:ℝ)^m =
    32*((k:ℝ)^4*(k*(C/(b:ℝ)^m))) by ring]


/-- The factorial weights in the distinct-row expansion sum to L^4 exactly. -/
theorem grouped_weighted_le {k m : ℕ} [NeZero k]
    (F : ∀ j, Occurrences j → ValidColumnWords k j m → ℝ) {B : ℝ}
    (hF : ∀ j ∈ Icc 1 4, ∀ σ w, F j σ w ≤ B) :
    (∑ j ∈ Icc 1 4, (∑ σ, ∑ w, F j σ w)/(j.factorial : ℝ)) ≤
      (Fintype.card (NonzeroWord (Fin m) k) : ℝ)^4 * B := by
  have he := sum_four_nonzero_by_columns k m (fun _ => B)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at he
  rw [he]
  apply sum_le_sum
  intro j hj
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun σ _ => sum_le_sum (s := univ) (fun w _ => hF j hj σ w))

noncomputable def fourWordWeight {k j m : ℕ} (p e : Fin m → ℕ) (δ : ℝ)
    (row : Fin 4 → Fin j) (w : Fin m → DigitColumn k j) :=
  8 * ∑ a, ∑ v : ↥(frequentDigitColumns w δ), ((v.val (row a)).val : ℝ) *
    unitPhaseError (fiberModulus (selectedWordGroup w (frequentDigitColumns w δ)) (fun i => p i ^ e i) v)

/-- After summing all ordered quadruples with their exact multiplicities,
the total replacement budget still decays at every prescribed geometric
rate. The constant precedes the dimension and all prime-power choices. -/
theorem total_four_word_weight_geometric (k b : ℕ) (hk : 1 ≤ k) [NeZero k] (hb : 1 ≤ b)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (p e : Fin m → ℕ), (∀ i, (p i).Prime) → (∀ i, 0 < e i) →
      Pairwise (fun i l => (p i ^ e i).Coprime (p l ^ e l)) →
      (∑ j ∈ Icc 1 4, (∑ σ : Occurrences j, ∑ w : ValidColumnWords k j m,
          fourWordWeight p e δ σ.val w.val)/(j.factorial : ℝ)) ≤ C / (b:ℝ)^m := by
  obtain ⟨C,hC,h⟩ := frequent_four_weight_geometric k (k^4*b) hk (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))) δ hδ
  refine ⟨C,hC,?_⟩
  intro m p e hp he hcop
  apply (grouped_weighted_le (F := fun _ σ w => fourWordWeight p e δ σ.val w.val)
    (fun j hj σ w => h m j (mem_Icc.mp hj).2 w.val σ.val p e hp he hcop)).trans
  have hL : (Fintype.card (NonzeroWord (Fin m) k) : ℝ) ≤ (k:ℝ)^m := by
    exact_mod_cast (show Fintype.card (NonzeroWord (Fin m) k) ≤ k^m from by
      rw [card_nonzeroWord,Fintype.card_fin]; omega)
  have hbpos : 0 < (b:ℝ) := by exact_mod_cast hb
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk
  calc
    _ ≤ ((k:ℝ)^m)^4 * (C / ((k^4*b : ℕ):ℝ)^m) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hL _) (by positivity)
    _ = C / (b:ℝ)^m := by
      push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m 4]
      field_simp
      ring

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.selectedWord_modulus_frequency
#print axioms Erdos394.CRTFourthMoment.frequent_coupling_modulus_gt_one
#print axioms Erdos394.CRTFourthMoment.frequent_four_weight_geometric
#print axioms Erdos394.CRTFourthMoment.grouped_weighted_le
#print axioms Erdos394.CRTFourthMoment.total_four_word_weight_geometric

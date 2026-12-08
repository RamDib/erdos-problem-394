import Prop2FirstHitLimit
import OriginalFrequency

/-! Finite geometric inputs valid in every fixed factorial order, not just
in the fourth centered moment used for the mean-order theorem. -/
open Finset Filter Topology MeasureTheory Set
namespace Erdos394.CRTFourthMoment
noncomputable section

/-- The binomial moment counts unordered *distinct* labels; in particular
no repeated-label correction is tacitly discarded. -/
theorem integral_choose_count {Ω α : Type*} [Finite Ω] [Fintype α]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : α → Ω → Prop) [∀ a ω, Decidable (E a ω)] (j : ℕ) :
    (∫ ω, ((((Finset.univ.filter fun a => E a ω).card).choose j : ℕ) : ℝ) ∂μ) =
    ∑ T ∈ (Finset.univ : Finset α).powersetCard j,
      μ.real {ω | ∀ a ∈ T, E a ω} := by
  classical
  have hc (ω : Ω) : ((((univ.filter fun a => E a ω).card).choose j : ℕ) : ℝ) =
      ∑ T ∈ (univ : Finset α).powersetCard j, (if ∀ a ∈ T, E a ω then (1:ℝ) else 0) := by
    rw [← Finset.card_powersetCard, ← Finset.sum_filter]
    have he : (univ.filter fun a => E a ω).powersetCard j =
        ((univ : Finset α).powersetCard j).filter (fun T => ∀ a ∈ T, E a ω) := by
      ext T
      simp only [mem_filter,mem_powersetCard,Finset.subset_univ,true_and]
      constructor
      · rintro ⟨h,hj⟩
        exact ⟨hj,fun a ha => (mem_filter.mp (h ha)).2⟩
      · rintro ⟨hj,h⟩
        exact ⟨fun a ha => mem_filter.mpr ⟨mem_univ _,h _ ha⟩,hj⟩
    rw [he]
    simp
  simp_rw [hc]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  apply sum_congr rfl
  intro T _
  simpa [Set.indicator] using (integral_indicator_one (μ:=μ) (Set.toFinite {ω | ∀ a ∈ T, E a ω}).measurableSet)

/-- Uniform total per-configuration coupling weight at any fixed order.
The geometric base may be taken larger than the total label growth k^j,
so the coupling error remains negligible after summing all configurations. -/
theorem frequent_rows_weight_geometric (k j b : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (w : Fin m → DigitColumn k j)
      (p e : Fin m → ℕ), (∀ i, (p i).Prime) → (∀ i, 0 < e i) →
      Pairwise (fun i l => (p i ^ e i).Coprime (p l ^ e l)) →
      (∑ a, ∑ v : ↥(frequentDigitColumns w δ), ((v.val a).val : ℝ) *
        unitPhaseError (fiberModulus (selectedWordGroup w (frequentDigitColumns w δ))
          (fun i => p i ^ e i) v)) ≤ C / (b : ℝ)^m := by
  classical
  obtain ⟨d,hd⟩ := exists_nat_ge ((k : ℝ)^j / δ)
  have hdk : (k:ℝ)^j ≤ (d:ℝ)*δ := (div_le_iff₀ hδ).mp hd
  obtain ⟨C,hC,hbound⟩ := phase_error_uniform_geometric d b hb
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ⟨1 + j * (k:ℝ)^j * k * C,by positivity,?_⟩
  intro m w p e hp he hcop
  let S := frequentDigitColumns w δ
  let Q v := fiberModulus (selectedWordGroup w S) (fun i => p i ^ e i) v
  have hdim : Fintype.card (DigitColumn k j) = k^j := by simp [DigitColumn]
  have hfreq (v : ↥S) : m ≤ d * (Q v).primeFactors.card := by
    rw [selectedWord_modulus_frequency w S v p e hp he hcop]
    have hv := (mem_filter.mp v.property).2
    change δ * ↑m / (Fintype.card (DigitColumn k j) : ℝ) ≤ ↑(univ.filter fun i => w i = v.val).card at hv
    rw [hdim,Nat.cast_pow] at hv
    have hh := (div_le_iff₀ (pow_pos hk' _)).mp hv
    have hmul := mul_le_mul_of_nonneg_left hdk
       (show 0 ≤ ((univ.filter fun i => w i = v.val).card : ℝ) by positivity)
    have hreal : (m:ℝ) ≤ d * ((univ.filter fun i => w i = v.val).card : ℝ) := by
      apply le_of_mul_le_mul_left (a := δ) _ hδ
      linarith only [hh.trans hmul,show δ * ((d:ℝ) * ((univ.filter fun i => w i = v.val).card : ℝ)) =
        ((univ.filter fun i => w i = v.val).card : ℝ) * (d*δ) by ring]
    exact_mod_cast hreal
  have hterm (a : Fin j) (v : ↥S) : ((v.val a).val : ℝ) * unitPhaseError (Q v) ≤ k*(C/(b:ℝ)^m) := by
    have hQ : 0 < Q v := prod_pos fun i _ => pow_pos (hp i.val).pos _
    exact mul_le_mul (by exact_mod_cast (v.val a).isLt.le) (hbound _ _ hQ (hfreq v))
      (by unfold unitPhaseError; positivity) hk'.le
  have hcard : (Fintype.card ↥S : ℝ) ≤ (k:ℝ)^j := by
    exact_mod_cast (show Fintype.card ↥S ≤ k^j from by rw [Fintype.card_coe]; exact (card_le_univ S).trans hdim.le)
  have ht := sum_le_sum (s := (univ : Finset (Fin j))) fun a _ =>
    sum_le_sum (s := (univ : Finset ↥S)) (fun v _ => hterm a v)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hfrac : 0 ≤ (k:ℝ)*(C/(b:ℝ)^m) := by positivity
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hfrac) (Nat.cast_nonneg j)).trans
  rw [show (j:ℝ)*((k:ℝ)^j*(k*(C/(b:ℝ)^m))) = (((j:ℝ)*k^j*k*C)/(b:ℝ)^m) by ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.integral_choose_count
#print axioms Erdos394.CRTFourthMoment.frequent_rows_weight_geometric

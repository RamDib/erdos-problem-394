import Prop2PowerTail
import StrongOrder

/-! Uniform positive fractional moments of the first positive twisted CRT
representative, including a fixed range strictly to the right of one. -/
open Finset MeasureTheory
namespace Erdos394.CRTFourthMoment
noncomputable section
set_option maxHeartbeats 3000000

private theorem actual_first_le {k m : ℕ} [NeZero k] [Nonempty (NonzeroWord (Fin m) k)]
    (q : Fin m → ℕ) (u : ∀ i, ↥(unitResidues (q i))) (b : NonzeroWord (Fin m) k) :
    originalFirst (k:=k) q u ≤
      (AddCircle.equivIoc (1:ℝ) 0 (∑ i, (b.val i).val • originalUnitPhase q u i)).val := by
  classical
  have he : originalFirst (k:=k) q u = univ.inf' univ_nonempty
      (fun w : NonzeroWord (Fin m) k =>
        (AddCircle.equivIoc (1:ℝ) 0 (∑ i, (w.val i).val • originalUnitPhase q u i)).val) := by
    unfold originalFirst
    congr 2
    exact Subsingleton.elim _ _
  rw [he]
  exact inf'_le _ (mem_univ b)

private theorem actual_first_bounds {k m : ℕ} [NeZero k] [Nonempty (NonzeroWord (Fin m) k)]
    (q : Fin m → ℕ) (u : ∀ i, ↥(unitResidues (q i))) :
    0 ≤ originalFirst (k:=k) q u ∧ originalFirst (k:=k) q u ≤ 1 := by
  classical
  constructor
  · unfold originalFirst
    exact le_inf' _ _ fun _ _ => (AddCircle.equivIoc (1:ℝ) 0 _).property.1.le
  · exact (actual_first_le q u (Classical.arbitrary (NonzeroWord (Fin m) k))).trans
      (by simpa using (AddCircle.equivIoc (1:ℝ) 0 _).property.2)

private theorem actual_count_zero {k m : ℕ} [NeZero k] [Nonempty (NonzeroWord (Fin m) k)]
    (q : Fin m → ℕ) (hq : ∀ i, 0 < q i) (hp : Pairwise (fun i j => (q i).Coprime (q j)))
    (hd : ∀ i, k ≤ q i) (u : ∀ i, ↥(unitResidues (q i))) {h : ℝ}
    (h1 : h ≤ 1) (hh : h ≤ originalFirst (k:=k) q u) : originalCount (k:=k) q h u = 0 := by
  classical
  unfold originalCount
  apply sum_eq_zero
  intro b _
  apply Set.indicator_of_not_mem
  intro he
  have ho := (wordRepresentative_open_test q u b.val h1).mp he
  have hz := (hh.trans (actual_first_le q u b))
  rw [← wordRepresentative_eq_positiveLift q hq hp hd u b] at hz
  exact (not_lt_of_ge hz) ho.2

/-- Uniform tail bound in the original CRT probability space, for every
real threshold at least one and any admissible prime powers. -/
theorem prop2_uniform_power_tail (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    ∃ s C : ℝ, 0 < s ∧ s < 1 ∧ 0 < C ∧
      ∀ (m : ℕ) [Nonempty (NonzeroWord (Fin m) k)], 0 < m →
      ∀ p e : Fin m → ℕ, (∀ i, (p i).Prime) → (∀ i, k ≤ p i^e i) →
      Pairwise (fun i j => (p i^e i).Coprime (p j^e j)) →
      ∀ x : ℝ, 1 ≤ x →
      ((∫ u, (if x < ((k^m-1:ℕ):ℝ)*originalFirst (k:=k) (fun i => p i^e i) u then (1:ℝ) else 0)
        ∂Measure.pi (fun i => uniformUnitMeasure (p i^e i))) * x^(1+s)) ≤ C := by
  obtain ⟨A,ρ,hA,hρ,hρ',hM⟩ := original_count_fourth_moment k hk
  obtain ⟨s,B,hs,hs',hB,hS⟩ := uniform_envelope_power_saving (k := (k:ℝ))
    (by exact_mod_cast (by omega : 1 < k)) hρ.le hρ'
  refine ⟨s,2*A+A*B,hs,hs',by positivity,?_⟩
  intro m _ hm p e hp hd hpair x hx
  classical
  let L := k^m-1
  let q (i : Fin m) := p i^e i
  letI (i : Fin m) : IsProbabilityMeasure (uniformUnitMeasure (q i)) :=
    SaturatedRecovery.unit_probability _ (pow_pos (hp i).pos _)
  let μ := Measure.pi (fun i => uniformUnitMeasure (q i))
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let Y (u : ∀ i, ↥(unitResidues (q i))) := (L:ℝ)*originalFirst (k:=k) q u
  change (∫ u, (if x < Y u then (1:ℝ) else 0) ∂μ) * x^(1+s) ≤ _
  by_cases hxL : x ≤ (L:ℝ)
  · let h := x/(L:ℝ)
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hL : 0 < (L:ℝ) := hx0.trans_le hxL
    have hh : 0 ≤ h := div_nonneg hx0.le hL.le
    have h1 : h ≤ 1 := (div_le_one hL).mpr hxL
    have hx' : (L:ℝ)*h = x := by dsimp [h]; field_simp
    have hmo := hM m hm p e hp hd hpair h hh h1
    change 1 ≤ (L:ℝ)*h → (∫ u, (originalCount (k:=k) q h u-(L:ℝ)*h)^4 ∂μ) ≤
      A*((L:ℝ)*h)^2 + A*((m:ℝ)+1)*ρ^m*((L:ℝ)*h)^3 + A at hmo
    rw [hx'] at hmo
    have hω (u : ∀ i, ↥(unitResidues (q i))) :
        (if x < Y u then (1:ℝ) else 0) ≤ (originalCount (k:=k) q h u - x)^4 / x^4 := by
      split
      next hu =>
        have hmin : h ≤ originalFirst (k:=k) q u :=
          (div_le_iff₀ hL).mpr (by simpa only [Y,mul_comm] using hu.le)
        rw [actual_count_zero q (fun i => pow_pos (hp i).pos _) hpair hd u h1 hmin,zero_sub]
        rw [show (-x)^4 = x^4 by ring,div_self (pow_ne_zero _ hx0.ne')]
      next => positivity
    have htail := integral_mono (μ:=μ) Integrable.of_finite Integrable.of_finite hω
    rw [integral_div] at htail
    have hdiv := divide_moment_envelope hx hA.le (hmo hx)
    rw [add_zero] at hdiv
    apply (mul_le_mul_of_nonneg_right (htail.trans hdiv) (Real.rpow_nonneg hx0.le _)).trans
    rw [mul_assoc A ((m:ℝ)+1) (ρ^m)]
    apply apply_uniform_envelope hx hA.le hs'.le
    apply hS m x hx (hxL.trans ?_)
    exact_mod_cast (Nat.sub_le (k^m) 1)
  · have hz (u : ∀ i, ↥(unitResidues (q i))) : ¬x < Y u := by
      dsimp [Y]
      rw [show ((L:ℕ):ℝ) = ((L:ℕ):ℝ)*1 from (mul_one _).symm] at hxL
      exact not_lt_of_ge ((mul_le_mul_of_nonneg_left (actual_first_bounds (k:=k) q u).2 (Nat.cast_nonneg L)).trans (le_of_not_ge hxL))
    simp [hz]
    positivity

/-- The fractional-moment assertion of Proposition 2 in the manuscript, in
the original (not Haar-substituted) product of random unit residues. The same
δ works for all positive prime-power dimensions and all admissible moduli. -/
theorem prop2_fractional_moments (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 ≤ β → β ≤ 1 + δ →
      ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) [Nonempty (NonzeroWord (Fin m) k)], 0 < m →
      ∀ p e : Fin m → ℕ, (∀ i, (p i).Prime) → (∀ i, k ≤ p i^e i) →
      Pairwise (fun i j => (p i^e i).Coprime (p j^e j)) →
      (∫ u, (originalFirst (k:=k) (fun i => p i^e i) u)^β
        ∂Measure.pi (fun i => uniformUnitMeasure (p i^e i))) ≤ K / ((k^m-1 : ℕ):ℝ)^β := by
  classical
  obtain ⟨s,C,hs,_,hC,hT⟩ := prop2_uniform_power_tail k hk
  refine ⟨s/2,by positivity,?_⟩
  intro β hβ hβ'
  have hβa : β < 1+s := by linarith
  have hγ : (2:ℝ)^(β-(1+s)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hβa)
  have hdpos : 0 < 1-(2:ℝ)^(β-(1+s)) := sub_pos.mpr hγ
  refine ⟨1+(2:ℝ)^β*C/(1-(2:ℝ)^(β-(1+s))),by positivity,?_⟩
  intro m _ hm p e hp hd hpair
  let q (i : Fin m) := p i^e i
  let L := k^m-1
  let F := fun u => originalFirst (k:=k) q u
  let Y := fun u => (L:ℝ)*F u
  letI (i : Fin m) : IsProbabilityMeasure (uniformUnitMeasure (q i)) :=
    SaturatedRecovery.unit_probability _ (pow_pos (hp i).pos _)
  let μ := Measure.pi (fun i => uniformUnitMeasure (q i))
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hK := one_lt_pow₀ (by omega : 1 < k) hm.ne'
  have hL : 0 < (L:ℝ) := by dsimp [L]; exact_mod_cast (by omega : 0 < k^m-1)
  have hY (u : ∀ i, ↥(unitResidues (q i))) : 0 ≤ Y u ∧ Y u ≤ (2:ℝ)^L := by
    have hb := actual_first_bounds (k:=k) q u
    refine ⟨mul_nonneg hL.le hb.1,?_⟩
    have h' : (L:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    exact ((mul_le_mul_of_nonneg_left hb.2 hL.le).trans_eq (mul_one _)).trans h'
  have ht (j : ℕ) (_ : j ∈ range L) :
      (∫ u, (if (2:ℝ)^j < Y u then (1:ℝ) else 0) ∂μ) ≤ C*((2:ℝ)^(-(1+s)))^j := by
    let x := (2:ℝ)^j
    have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
    have hh := hT m hm p e hp hd hpair x hx
    change (∫ u, (if x < Y u then (1:ℝ) else 0) ∂μ) * x^(1+s) ≤ C at hh
    apply ((le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)).mpr hh).trans_eq
    rw [div_eq_mul_inv,← Real.rpow_neg (zero_le_one.trans hx)]
    congr 1
    dsimp [x]
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  have H := dyadic_moment_of_power_tail μ Y L hY hβ hβa hC.le ht
  have hscale (u : ∀ i, ↥(unitResidues (q i))) : (Y u)^β = (L:ℝ)^β*(F u)^β :=
    Real.mul_rpow hL.le (actual_first_bounds (k:=k) q u).1
  simp_rw [hscale] at H
  rw [integral_const_mul] at H
  change (∫ u, (F u)^β ∂μ) ≤ _ / (L:ℝ)^β
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr ((mul_comm _ _).trans_le H)


end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.prop2_uniform_power_tail

#print axioms Erdos394.CRTFourthMoment.prop2_fractional_moments

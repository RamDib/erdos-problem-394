import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Discrete CRT unit fractions and the rare relation bound

CRT grouping is an exact bijection on tuples of units. The two end intervals
in the rare-relation bound are counted by reflection, with Q/φ(Q) controlled
by ordering the distinct prime divisors and telescoping.
-/

open Finset
open scoped BigOperators

namespace Erdos394.CRTFourthMoment

/-- The finite sample space for a uniform unit modulo q. -/
def unitResidues (q : ℕ) : Finset ℕ :=
  (range q).filter (fun a => q.Coprime a)

/-- Positive and negative displacements from zero in units of 1/Q. -/
def nearZeroUnits (Q B : ℕ) : Finset ℕ :=
  (unitResidues Q).filter (fun a => a ≤ B ∨ Q - a ≤ B)

theorem nearZeroUnits_card_le (Q B : ℕ) (hQ : 1 < Q) :
    (nearZeroUnits Q B).card ≤ 2 * B := by
  let high := (unitResidues Q).filter (fun a => Q - a ≤ B)
  have hsub : nearZeroUnits Q B ⊆ Icc 1 B ∪ high := by
    intro a ha
    obtain ⟨ha, hnear⟩ := mem_filter.mp ha
    rcases hnear with hlo | hhi
    · have hu := (mem_filter.mp ha).2
      have ha1 : 1 ≤ a := by
        by_contra! hy
        have hz : a = 0 := by omega
        rw [hz, Nat.coprime_zero_right] at hu
        omega
      exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨ha1, hlo⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨ha, hhi⟩))
  have hhigh : high.card ≤ B := by
    have hreflection : high.image (fun a => Q - a) ⊆ Icc 1 B := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      have haQ := mem_range.mp (mem_filter.mp (mem_filter.mp ha).1).1
      exact mem_Icc.mpr ⟨by omega, (mem_filter.mp ha).2⟩
    have hi : Set.InjOn (fun a => Q - a) high := by
      intro a ha b hb hab
      have haQ := mem_range.mp (mem_filter.mp (mem_filter.mp (show a ∈ high from ha)).1).1
      have hbQ := mem_range.mp (mem_filter.mp (mem_filter.mp (show b ∈ high from hb)).1).1
      change Q - a = Q - b at hab
      omega
    simpa only [card_image_of_injOn hi, Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hreflection
  have hc := (card_le_card hsub).trans (card_union_le (Icc 1 B) high)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  omega

private theorem reciprocal_telescope (n : ℕ) :
    (∏ i : Fin n, ((i : ℕ) + 1 : ℝ) / ((i : ℕ) + 2 : ℝ)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih, Nat.cast_succ]
    field_simp
    ring

private theorem ordered_primes_ge_index (n : ℕ) (p : Fin n → ℕ) (hp : StrictMono p)
    (hprime : ∀ i, (p i).Prime) (i : Fin n) : (i : ℕ) + 2 ≤ p i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact (hprime _).two_le
    | succ i ih =>
      have hi := hp (Fin.castSucc_lt_succ i)
      change (i : ℕ) + 2 ≤ p i.castSucc at ih
      change (i : ℕ) + 1 + 2 ≤ p i.succ
      omega

/-- Uniform bound on the reciprocal proportion of units. -/
theorem totient_ratio_le_primeFactors_card (Q : ℕ) (hQ : 0 < Q) :
    (Q : ℝ) / (Nat.totient Q : ℝ) ≤ (Q.primeFactors.card : ℝ) + 1 := by
  let S := Q.primeFactors
  let n := S.card
  let e : Fin n ≃o ↥S := S.orderIsoOfFin rfl
  let p (i : Fin n) : ℕ := e i
  have hprime (i : Fin n) : (p i).Prime := (Nat.mem_primeFactors.mp (e i).property).1
  have hp : StrictMono p := fun _ _ hij => e.strictMono hij
  have hbound := ordered_primes_ge_index n p hp hprime
  have hφ : (Nat.totient Q : ℝ) = (Q : ℝ) * ∏ q ∈ S, (1 - (q : ℝ)⁻¹) := by
    have hc := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors Q)
    push_cast at hc
    exact hc
  have hrQ : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hφ0 : 0 < (Nat.totient Q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hreciprocal : (1 : ℝ) / ((n : ℝ) + 1) ≤ (Nat.totient Q : ℝ) / Q := by
    rw [← reciprocal_telescope n, hφ, mul_comm (Q : ℝ), mul_div_cancel_right₀ _ hrQ.ne']
    have he : (∏ q ∈ S, (1 - (q : ℝ)⁻¹)) = ∏ i : Fin n, (1 - (p i : ℝ)⁻¹) := by
      calc
        _ = ∏ q : ↥S, (1 - ((q : ℕ) : ℝ)⁻¹) := (prod_coe_sort S _).symm
        _ = _ := Fintype.prod_equiv e.toEquiv.symm _ _ (fun q => by
          change 1 - ((q : ℕ) : ℝ)⁻¹ = 1 - (((e (e.symm q) : ↥S) : ℕ) : ℝ)⁻¹
          rw [e.apply_symm_apply])
    rw [he]
    apply prod_le_prod
    · intro i _
      positivity
    · intro i _
      have hpR : ((i : ℕ) : ℝ) + 2 ≤ p i := by exact_mod_cast hbound i
      have hiR : 0 < ((i : ℕ) : ℝ) + 2 := by positivity
      calc
        _ = 1 - (((i : ℕ) : ℝ) + 2)⁻¹ := by
          field_simp [hiR.ne']
          ring
        _ ≤ _ := sub_le_sub_left (inv_anti₀ hiR hpR) _
  apply (div_le_iff₀ hφ0).mpr
  have hh := (div_le_div_iff₀ hn hrQ).mp hreciprocal
  simpa [n, S, mul_comm] using hh

/-- Equation (2.1) for an actually uniform unit fraction modulo Q. The
parameter u is the radius of the tested two-sided neighborhood. -/
theorem nearZeroUnits_uniformMass_le {Q : ℕ} (hQ : 1 < Q) {u : ℝ} (hu : 0 ≤ u) :
    ((nearZeroUnits Q ⌊u * (Q : ℝ)⌋₊).card : ℝ) / (Nat.totient Q : ℝ) ≤
      2 * u * ((Q.primeFactors.card : ℝ) + 1) := by
  have hcount : ((nearZeroUnits Q ⌊u * (Q : ℝ)⌋₊).card : ℝ) ≤
      2 * (⌊u * (Q : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast nearZeroUnits_card_le Q ⌊u * (Q : ℝ)⌋₊ hQ
  have hfloor : (⌊u * (Q : ℝ)⌋₊ : ℝ) ≤ u * Q := Nat.floor_le (by positivity)
  have hφ : 0 ≤ (Nat.totient Q : ℝ) := by positivity
  calc
    _ ≤ (2 * (⌊u * (Q : ℝ)⌋₊ : ℝ)) / (Nat.totient Q : ℝ) :=
      div_le_div_of_nonneg_right hcount hφ
    _ ≤ (2 * (u * Q)) / (Nat.totient Q : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor (by norm_num)) hφ
    _ = 2 * u * ((Q : ℝ) / (Nat.totient Q : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (totient_ratio_le_primeFactors_card Q (by omega))
      (by positivity)

/-- Membership in the counted set agrees with the two interval tests on the
normalized unit representative. -/
theorem mem_nearZeroUnits_floor_iff {Q a : ℕ} (hQ : 0 < Q) {u : ℝ} (hu : 0 ≤ u) :
    a ∈ nearZeroUnits Q ⌊u * (Q : ℝ)⌋₊ ↔
      a < Q ∧ Q.Coprime a ∧
      ((a : ℝ) / Q ≤ u ∨ 1 - (a : ℝ) / Q ≤ u) := by
  have hQR : 0 < (Q : ℝ) := by exact_mod_cast hQ
  simp only [nearZeroUnits, unitResidues, mem_filter, mem_range, and_assoc,
    Nat.le_floor_iff (mul_nonneg hu hQR.le), div_le_iff₀ hQR]
  refine and_congr_right (fun ha => and_congr_right (fun _ => or_congr Iff.rfl ?_))
  rw [Nat.cast_sub ha.le]
  have he : 1 - (a : ℝ) / Q = ((Q : ℝ) - a) / Q := by
    rw [sub_div, div_self hQR.ne']
  rw [he, div_le_iff₀ hQR]

theorem nearZeroUnits_uniformMass_le_of_primeFactors_card_le {Q m : ℕ} (hQ : 1 < Q)
    (hm : Q.primeFactors.card ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    ((nearZeroUnits Q ⌊u * (Q : ℝ)⌋₊).card : ℝ) / (Nat.totient Q : ℝ) ≤
      2 * u * ((m : ℝ) + 1) := by
  apply (nearZeroUnits_uniformMass_le hQ hu).trans
  have hcard : (Q.primeFactors.card : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_left (add_le_add_right hcard 1) (by positivity)

section Grouping
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem unit_lt {q : ℕ} (a : ↥(unitResidues q)) : (a : ℕ) < q :=
  mem_range.mp (mem_filter.mp a.property).1

private theorem unit_coprime {q : ℕ} (a : ↥(unitResidues q)) : q.Coprime (a : ℕ) :=
  (mem_filter.mp a.property).2

/-- The integer coefficient Q/q_i in the common denominator representation. -/
def cofactor (q : ι → ℕ) (i : ι) : ℕ :=
  ∏ j ∈ (univ : Finset ι).erase i, q j

private theorem mul_cofactor_eq (q : ι → ℕ) (i : ι) :
    q i * cofactor q i = ∏ j, q j :=
  mul_prod_erase _ _ (mem_univ i)

private theorem coprime_cofactor (q : ι → ℕ) (hq : Pairwise (fun i j => (q i).Coprime (q j))) (i : ι) :
    (q i).Coprime (cofactor q i) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro j hj
  exact hq (Ne.symm (mem_erase.mp hj).1)

/-- Unreduced numerator of the sum of unit fractions over one column group. -/
def numeratorSum (q : ι → ℕ) (u : ∀ i, ↥(unitResidues (q i))) : ℕ :=
  ∑ j, (u j : ℕ) * cofactor q j

/-- Canonical numerator modulo the product of the moduli in the group. -/
def groupedNumerator (q : ι → ℕ) (u : ∀ i, ↥(unitResidues (q i))) : ℕ :=
  numeratorSum q u % (∏ j, q j)

theorem groupedNumerator_modEq (q : ι → ℕ) (u : ∀ i, ↥(unitResidues (q i))) (i : ι) :
    Nat.ModEq (q i) (groupedNumerator q u) ((u i : ℕ) * cofactor q i) := by
  let f (j : ι) := (u j : ℕ) * cofactor q j
  have hdiv : q i ∣ ∑ j ∈ (univ : Finset ι).erase i, f j := by
    apply Finset.dvd_sum
    intro j hj
    have hmem : i ∈ (univ : Finset ι).erase j :=
      mem_erase.mpr ⟨Ne.symm (mem_erase.mp hj).1, mem_univ _⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hmem) _
  have hsum : Nat.ModEq (q i) (numeratorSum q u) (f i) := by
    rw [show numeratorSum q u = (∑ j ∈ (univ : Finset ι).erase i, f j) + f i from
      (sum_erase_add _ _ (mem_univ i)).symm]
    simpa only [zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr hdiv).add (Nat.ModEq.refl (f i))
  have hmod : Nat.ModEq (∏ j, q j) (groupedNumerator q u) (numeratorSum q u) := by
    simp [groupedNumerator, Nat.ModEq]
  exact (hmod.of_dvd (dvd_prod_of_mem q (mem_univ i))).trans hsum

private theorem groupedNumerator_coprime (q : ι → ℕ)
    (hq : Pairwise (fun i j => (q i).Coprime (q j))) (u : ∀ i, ↥(unitResidues (q i))) :
    (∏ i, q i).Coprime (groupedNumerator q u) := by
  apply Nat.coprime_of_dvd
  intro p hp hpQ hpu
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finset_prod_iff q).mp hpQ
  have hu : p ∣ (u i : ℕ) * cofactor q i := Nat.modEq_zero_iff_dvd.mp
    (((groupedNumerator_modEq q u i).of_dvd hi).symm.trans (Nat.modEq_zero_iff_dvd.mpr hpu))
  have hcop : (q i).Coprime ((u i : ℕ) * cofactor q i) :=
    (unit_coprime (u i)).mul_right (coprime_cofactor q hq i)
  exact (hp.coprime_iff_not_dvd.mp (hcop.of_dvd_left hi)) hu

omit [Fintype ι] in
private theorem totient_prod_pairwise (q : ι → ℕ)
    (hq : Pairwise (fun i j => (q i).Coprime (q j))) (S : Finset ι) :
    Nat.totient (∏ i ∈ S, q i) = ∏ i ∈ S, Nat.totient (q i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hc : (q i).Coprime (∏ j ∈ S, q j) := Nat.coprime_prod_right_iff.mpr
      (fun j hj => hq (fun h => hi (h.symm ▸ hj)))
    rw [prod_insert hi, prod_insert hi, Nat.totient_mul hc, ih]

/-- Exact CRT grouping of independent uniform unit numerators. The forward
map is the numerator of the sum of the normalized fractions, reduced modulo Q. -/
noncomputable def groupedUnitsEquiv (q : ι → ℕ) (hpos : ∀ i, 0 < q i)
    (hq : Pairwise (fun i j => (q i).Coprime (q j))) :
    (∀ i, ↥(unitResidues (q i))) ≃ ↥(unitResidues (∏ i, q i)) := by
  classical
  let f (u : ∀ i, ↥(unitResidues (q i))) : ↥(unitResidues (∏ i, q i)) :=
    ⟨groupedNumerator q u, mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ (prod_pos (fun i _ => hpos i))),
        groupedNumerator_coprime q hq u⟩⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  constructor
  · intro u v h
    have he : groupedNumerator q u = groupedNumerator q v := congrArg Subtype.val h
    funext i
    apply Subtype.ext
    have hu := groupedNumerator_modEq q u i
    rw [he] at hu
    have hc := hu.symm.trans (groupedNumerator_modEq q v i)
    exact (Nat.ModEq.cancel_right_of_coprime (coprime_cofactor q hq i) hc).eq_of_lt_of_lt
      (unit_lt (u i)) (unit_lt (v i))
  · simp only [Fintype.card_pi, Fintype.card_coe]
    simpa only [unitResidues, Nat.totient_eq_card_coprime] using
      (totient_prod_pairwise q hq univ).symm

@[simp] theorem groupedUnitsEquiv_apply_val (q : ι → ℕ) (hpos : ∀ i, 0 < q i)
    (hq : Pairwise (fun i j => (q i).Coprime (q j))) (u : ∀ i, ↥(unitResidues (q i))) :
    (groupedUnitsEquiv q hpos hq u : ℕ) = groupedNumerator q u := rfl

/-- The grouped fraction and the sum of the fractions differ by the integer
quotient in the common denominator representation. -/
theorem sum_fractions_eq_grouped_add_quotient (q : ι → ℕ) (hpos : ∀ i, 0 < q i)
    (u : ∀ i, ↥(unitResidues (q i))) :
    (∑ i, ((u i : ℕ) : ℝ) / (q i : ℝ)) =
      (groupedNumerator q u : ℝ) / ((∏ i, q i : ℕ) : ℝ) +
      ((numeratorSum q u / (∏ i, q i : ℕ) : ℕ) : ℝ) := by
  let Q := ∏ i, q i
  have hQ : (Q : ℝ) ≠ 0 := by
    exact_mod_cast (prod_pos (fun i _ => hpos i) : 0 < Q).ne'
  calc
    _ = (numeratorSum q u : ℝ) / (Q : ℝ) := by
      unfold numeratorSum
      push_cast
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      have hm : (q i : ℝ) * (cofactor q i : ℝ) = (Q : ℝ) := by
        exact_mod_cast mul_cofactor_eq q i
      have hqi : (q i : ℝ) ≠ 0 := by exact_mod_cast (hpos i).ne'
      exact (div_eq_div_iff hqi hQ).mpr (by rw [← hm]; ring)
    _ = _ := by
      have h := Nat.mod_add_div (numeratorSum q u) Q
      have hc : (groupedNumerator q u : ℝ) + (Q : ℝ) * ((numeratorSum q u / Q : ℕ) : ℝ) =
          (numeratorSum q u : ℝ) := by exact_mod_cast h
      rw [← hc, add_div, mul_comm (Q : ℝ), mul_div_cancel_right₀ _ hQ]

/-- Multiplication by a coefficient coprime to q permutes its unit numerators. -/
noncomputable def twistUnitsEquiv (q c : ℕ) (hq : 0 < q) (hc : q.Coprime c) :
    ↥(unitResidues q) ≃ ↥(unitResidues q) := by
  let f (a : ↥(unitResidues q)) : ↥(unitResidues q) :=
    ⟨((a : ℕ) * c) % q, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), by
      apply Nat.coprime_of_dvd
      intro p pp hp had
      have hmod : Nat.ModEq q (((a : ℕ) * c) % q) ((a : ℕ) * c) := by simp [Nat.ModEq]
      have hdiv : p ∣ (a : ℕ) * c := Nat.modEq_zero_iff_dvd.mp
        ((hmod.of_dvd hp).symm.trans (Nat.modEq_zero_iff_dvd.mpr had))
      exact (pp.coprime_iff_not_dvd.mp (((unit_coprime a).mul_right hc).of_dvd_left hp)) hdiv⟩⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  refine ⟨?_, rfl⟩
  intro a b h
  have he : (a : ℕ) * c % q = (b : ℕ) * c % q := congrArg Subtype.val h
  apply Subtype.ext
  exact (Nat.ModEq.cancel_right_of_coprime hc he).eq_of_lt_of_lt (unit_lt a) (unit_lt b)

@[simp] theorem twistUnitsEquiv_apply_val (q c : ℕ) (hq : 0 < q) (hc : q.Coprime c)
    (a : ↥(unitResidues q)) : (twistUnitsEquiv q c hq hc a : ℕ) = (a : ℕ) * c % q :=
  rfl

end Grouping

end Erdos394.CRTFourthMoment

#print axioms Erdos394.CRTFourthMoment.nearZeroUnits_card_le
#print axioms Erdos394.CRTFourthMoment.totient_ratio_le_primeFactors_card
#print axioms Erdos394.CRTFourthMoment.nearZeroUnits_uniformMass_le
#print axioms Erdos394.CRTFourthMoment.mem_nearZeroUnits_floor_iff
#print axioms Erdos394.CRTFourthMoment.nearZeroUnits_uniformMass_le_of_primeFactors_card_le
#print axioms Erdos394.CRTFourthMoment.groupedNumerator_modEq
#print axioms Erdos394.CRTFourthMoment.groupedUnitsEquiv
#print axioms Erdos394.CRTFourthMoment.groupedUnitsEquiv_apply_val
#print axioms Erdos394.CRTFourthMoment.sum_fractions_eq_grouped_add_quotient
#print axioms Erdos394.CRTFourthMoment.twistUnitsEquiv
#print axioms Erdos394.CRTFourthMoment.twistUnitsEquiv_apply_val

import CRTUnitFractions
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Inclusion–exclusion and the discrepancy of unit fractions

The arithmetic estimate holds for every positive modulus and every nonnegative
real endpoint. For a product of t distinct prime powers, the error is 2^t.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Erdos394.CRTFourthMoment

/-- Positive integers up to N that are coprime to Q. -/
def positiveUnitsUpTo (Q N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun a => Q.Coprime a)

private theorem multiples_Icc_card (N d : ℕ) :
    ((Icc 1 N).filter (fun a => d ∣ a)).card = N / d := by
  convert Nat.card_multiples' N d using 2
  ext a
  simp only [mem_filter, mem_Icc, mem_range]
  omega

private theorem coprime_indicator_eq_moebius (Q a : ℕ) (hQ : 0 < Q) :
    (if Q.Coprime a then (1 : ℝ) else 0) =
      ∑ d ∈ Q.divisors, (if d ∣ a then (μ d : ℝ) else 0) := by
  classical
  have hg : Q.gcd a ≠ 0 := (Nat.gcd_pos_of_pos_left a hQ).ne'
  have hdiv : Q.divisors.filter (fun d => d ∣ a) = (Q.gcd a).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hQ.ne', hg, and_assoc]
  rw [← sum_filter, hdiv]
  have h (n : ℕ) : (∑ d ∈ n.divisors, μ d) = if n = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply (f := μ),
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  have hh : (∑ d ∈ (Q.gcd a).divisors, (μ d : ℝ)) =
      if Q.gcd a = 1 then 1 else 0 := by exact_mod_cast h (Q.gcd a)
  rw [hh]

/-- Exact inclusion–exclusion at an integer cutoff. -/
theorem positiveUnitsUpTo_card_eq_moebius (Q N : ℕ) (hQ : 0 < Q) :
    ((positiveUnitsUpTo Q N).card : ℝ) =
      ∑ d ∈ Q.divisors, (μ d : ℝ) * ((N / d : ℕ) : ℝ) := by
  classical
  calc
    _ = ∑ a ∈ Icc 1 N, (if Q.Coprime a then (1 : ℝ) else 0) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl
    _ = ∑ a ∈ Icc 1 N, ∑ d ∈ Q.divisors, (if d ∣ a then (μ d : ℝ) else 0) := by
      apply sum_congr rfl
      intro a _
      exact coprime_indicator_eq_moebius Q a hQ
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul, multiples_Icc_card, mul_comm]

theorem positiveUnitsUpTo_card_self (Q : ℕ) :
    (positiveUnitsUpTo Q Q).card = Q.totient := by
  have hs : Icc 1 Q = Ico 1 (1 + Q) := by
    ext a
    simp only [mem_Icc, mem_Ico]
    omega
  unfold positiveUnitsUpTo
  rw [hs, Nat.filter_coprime_Ico_eq_totient]

private theorem totient_eq_moebius_real (Q : ℕ) (hQ : 0 < Q) :
    (Q.totient : ℝ) = ∑ d ∈ Q.divisors, (μ d : ℝ) * ((Q : ℝ) / d) := by
  rw [← positiveUnitsUpTo_card_self Q, positiveUnitsUpTo_card_eq_moebius Q Q hQ]
  apply sum_congr rfl
  intro d hd
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]

/-- There are exactly 2^ω(Q) squarefree divisors. -/
theorem card_squarefree_divisors (Q : ℕ) (hQ : Q ≠ 0) :
    (Q.divisors.filter Squarefree).card = 2 ^ Q.primeFactors.card := by
  classical
  have h := congrArg Multiset.card (Nat.divisors_filter_squarefree hQ)
  simp only [← Finset.card_def, Multiset.card_map] at h
  rw [Finset.card_powerset, Nat.factors_eq] at h
  exact h

/-- Uniform discrepancy of the positive unit count, with the constant 1
in front of 2^ω(Q). -/
theorem positive_unit_discrepancy (Q : ℕ) (hQ : 0 < Q) {y : ℝ} (hy : 0 ≤ y) :
    |((positiveUnitsUpTo Q ⌊y * (Q : ℝ)⌋₊).card : ℝ) - y * Q.totient| ≤
      (2 : ℝ) ^ Q.primeFactors.card := by
  classical
  rw [positiveUnitsUpTo_card_eq_moebius _ _ hQ, totient_eq_moebius_real Q hQ, mul_sum,
    ← sum_sub_distrib]
  let f (d : ℕ) :=
    (μ d : ℝ) * ((⌊y * (Q : ℝ)⌋₊ / d : ℕ) : ℝ) - y * ((μ d : ℝ) * ((Q : ℝ) / d))
  change |∑ d ∈ Q.divisors, f d| ≤ _
  have hfilter : (∑ d ∈ Q.divisors, f d) = ∑ d ∈ Q.divisors.filter Squarefree, f d := by
    rw [sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases h : Squarefree d
    · simp [h]
    · simp [f, h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  rw [hfilter]
  calc
    _ ≤ ∑ d ∈ Q.divisors.filter Squarefree, |f d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Q.divisors.filter Squarefree, (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors (mem_filter.mp hd).1
      have hfloor : (⌊(y * (Q : ℝ)) / d⌋₊ : ℝ) ≤ (y * (Q : ℝ)) / d :=
        Nat.floor_le (by positivity)
      have hlt := Nat.lt_floor_add_one ((y * (Q : ℝ)) / d)
      have hbound : |(⌊(y * (Q : ℝ)) / d⌋₊ : ℝ) - (y * (Q : ℝ)) / d| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have he : f d = (μ d : ℝ) * ((⌊(y * (Q : ℝ)) / d⌋₊ : ℝ) - (y * (Q : ℝ)) / d) := by
        rw [Nat.floor_div_natCast]
        unfold f
        ring
      rw [he, abs_mul]
      exact mul_le_one₀ hμ (abs_nonneg _) hbound
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, mul_one, card_squarefree_divisors Q hQ.ne', Nat.cast_pow]
      norm_num

section Quantile

open MeasureTheory

/-- Unit representatives in increasing order. -/
def unitAt (Q : ℕ) : Fin Q.totient ↪o ℕ :=
  (unitResidues Q).orderEmbOfFin rfl

theorem unitAt_mem (Q : ℕ) (i : Fin Q.totient) : unitAt Q i ∈ unitResidues Q :=
  (unitResidues Q).orderEmbOfFin_mem rfl i

private theorem positiveUnitsUpTo_atom (Q : ℕ) (hQ : 1 < Q) (i : Fin Q.totient) :
    positiveUnitsUpTo Q (unitAt Q i) =
      (Iic i).map (unitAt Q).toEmbedding := by
  classical
  have ha : unitAt Q i < Q := mem_range.mp (mem_filter.mp (unitAt_mem Q i)).1
  ext a
  constructor
  · intro h
    obtain ⟨ha', hu⟩ := mem_filter.mp h
    have hle := (mem_Icc.mp ha').2
    have hm : a ∈ unitResidues Q := mem_filter.mpr ⟨mem_range.mpr (hle.trans_lt ha), hu⟩
    have hiso : a ∈ Set.range (unitAt Q) := by
      rw [show Set.range (unitAt Q) = (unitResidues Q : Set ℕ) from
        (unitResidues Q).range_orderEmbOfFin rfl]
      exact hm
    obtain ⟨j, rfl⟩ := hiso
    exact mem_map.mpr ⟨j, mem_Iic.mpr ((unitAt Q).le_iff_le.mp hle), rfl⟩
  · intro h
    obtain ⟨j, hj, rfl⟩ := mem_map.mp h
    have hle : unitAt Q j ≤ unitAt Q i := (unitAt Q).monotone (mem_Iic.mp hj)
    have hu := (mem_filter.mp (unitAt_mem Q j)).2
    have hn : 1 ≤ unitAt Q j := by
      by_contra! he
      have hz : unitAt Q j = 0 := by omega
      rw [hz, Nat.coprime_zero_right] at hu
      omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn, hle⟩, hu⟩

/-- At the i-th atom, the positive unit count is i+1. -/
theorem positiveUnitsUpTo_atom_card (Q : ℕ) (hQ : 1 < Q) (i : Fin Q.totient) :
    (positiveUnitsUpTo Q (unitAt Q i)).card = (i : ℕ) + 1 := by
  rw [positiveUnitsUpTo_atom Q hQ i, card_map, Fin.card_Iic]

/-- The index of the right-closed cell (i/n, (i+1)/n] containing u. -/
noncomputable def rightQuantileIndex (n : ℕ) (hn : 0 < n) (u : ℝ) : Fin n :=
  let j := ⌈u * (n : ℝ)⌉₊ - 1
  if h : j < n then ⟨j, h⟩ else ⟨0, hn⟩

private theorem rightQuantileIndex_val (n : ℕ) (hn : 0 < n) {u : ℝ}
    (hu1 : u ≤ 1) :
    (rightQuantileIndex n hn u : ℕ) = ⌈u * (n : ℝ)⌉₊ - 1 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : ⌈u * (n : ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hj : ⌈u * (n : ℝ)⌉₊ - 1 < n := by omega
  simp [rightQuantileIndex, hj]

theorem rightQuantileIndex_eq_iff (n : ℕ) (hn : 0 < n) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (i : Fin n) :
    rightQuantileIndex n hn u = i ↔
      ((i : ℕ) : ℝ) < u * n ∧ u * n ≤ ((i : ℕ) : ℝ) + 1 := by
  rw [Fin.ext_iff, rightQuantileIndex_val n hn hu1]
  have hpos : 1 ≤ ⌈u * (n : ℝ)⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
  have hi : ⌈u * (n : ℝ)⌉₊ - 1 = (i : ℕ) ↔ ⌈u * (n : ℝ)⌉₊ = (i : ℕ) + 1 := by omega
  rw [hi, Nat.ceil_eq_iff (Nat.add_one_ne_zero _), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

/-- Each index has exactly one interval as its fiber inside (0,1]. -/
theorem rightQuantileIndex_fiber (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (rightQuantileIndex n hn ⁻¹' ({i} : Set (Fin n))) ∩ Set.Ioc (0 : ℝ) 1 =
      Set.Ioc (((i : ℕ) : ℝ) / n) ((((i : ℕ) : ℝ) + 1) / n) := by
  ext u
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi : ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc,
    div_lt_iff₀ hnR, le_div_iff₀ hnR]
  constructor
  · rintro ⟨heq, hu0, hu1⟩
    exact (rightQuantileIndex_eq_iff n hn hu0 hu1 i).mp heq
  · rintro ⟨hl, hr⟩
    have h0 : 0 < u := by
      by_contra! hz
      have hm : u * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz hnR.le
      exact (not_lt_of_ge (Nat.cast_nonneg _)) (hl.trans_le hm)
    have h1 : u ≤ 1 := by
      apply (le_div_iff₀ hnR).mpr at hr
      exact hr.trans ((div_le_iff₀ hnR).mpr (by simpa using hi))
    exact ⟨(rightQuantileIndex_eq_iff n hn h0 h1 i).mpr ⟨hl, hr⟩, h0, h1⟩

theorem rightQuantileIndex_measurable (n : ℕ) (hn : 0 < n) :
    Measurable (rightQuantileIndex n hn) := by
  let clip (j : ℕ) : Fin n := if h : j < n then ⟨j, h⟩ else ⟨0, hn⟩
  change Measurable (fun u : ℝ => clip (⌈u * (n : ℝ)⌉₊ - 1))
  exact (measurable_of_countable clip).comp
    ((measurable_of_countable (fun j : ℕ => j - 1)).comp
      ((measurable_id.mul_const (n : ℝ)).nat_ceil))

/-- The quantile index of a uniform point of (0,1] has exactly the
uniform counting law on Fin n. -/
theorem rightQuantileIndex_uniform (n : ℕ) (hn : 0 < n) :
    (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (rightQuantileIndex n hn) =
      ENNReal.ofReal (1 / (n : ℝ)) • (Measure.count : Measure (Fin n)) := by
  apply Measure.ext_of_singleton
  intro i
  rw [Measure.map_apply (rightQuantileIndex_measurable n hn) (measurableSet_singleton i),
    Measure.restrict_apply ((rightQuantileIndex_measurable n hn) (measurableSet_singleton i)),
    rightQuantileIndex_fiber, Real.volume_Ioc, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  congr 1
  ring

/-- The discrete point coupled to u by the common quantile. -/
noncomputable def unitQuantile (Q : ℕ) (hQ : 0 < Q) (u : ℝ) : ℝ :=
  (unitAt Q (rightQuantileIndex Q.totient (Nat.totient_pos.mpr hQ) u) : ℝ) / Q

/-- The deterministic quantitative estimate for the common-quantile pair. -/
theorem unitQuantile_abs_sub_le (Q : ℕ) (hQ : 1 < Q) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |unitQuantile Q (by omega) u - u| ≤
      ((2 : ℝ) ^ Q.primeFactors.card + 1) / Q.totient := by
  have hQ0 : 0 < Q := by omega
  have hQR : 0 < (Q : ℝ) := by exact_mod_cast hQ0
  have hφ : 0 < Q.totient := Nat.totient_pos.mpr hQ0
  have hφR : 0 < (Q.totient : ℝ) := by exact_mod_cast hφ
  let i := rightQuantileIndex Q.totient hφ u
  let a := unitAt Q i
  let v := (a : ℝ) / Q
  have hd := positive_unit_discrepancy Q hQ0 (y := v) (by dsimp [v]; positivity)
  have hv : v * (Q : ℝ) = (a : ℝ) := div_mul_cancel₀ _ hQR.ne'
  rw [hv, Nat.floor_natCast] at hd
  change |((positiveUnitsUpTo Q (unitAt Q i)).card : ℝ) - v * Q.totient| ≤ _ at hd
  rw [positiveUnitsUpTo_atom_card Q hQ i, Nat.cast_add, Nat.cast_one] at hd
  have hc := (rightQuantileIndex_eq_iff Q.totient hφ hu0 hu1 i).mp rfl
  change |v - u| ≤ _
  apply (le_div_iff₀ hφR).mpr
  rw [← abs_of_pos hφR, ← abs_mul, abs_le]
  have hdis := abs_le.mp hd
  constructor <;> nlinarith only [hc.1, hc.2, hdis.1, hdis.2]

end Quantile

section HaarCoupling

open MeasureTheory

/-- The probability measure for a common quantile on a fundamental interval. -/
noncomputable def uniformQuantileMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- Passing the underlying quantile to the circle gives normalized Haar. -/
theorem quantile_to_circle_preserves :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) uniformQuantileMeasure volume := by
  simpa [uniformQuantileMeasure] using UnitAddCircle.measurePreserving_mk 0

/-- The uniform discrete law, transported from the sorted unit indices. -/
noncomputable def unitPhaseMeasure (Q : ℕ) : Measure UnitAddCircle :=
  (ENNReal.ofReal (1 / (Q.totient : ℝ)) • (Measure.count : Measure (Fin Q.totient))).map
    (fun i => (((unitAt Q i : ℝ) / Q : ℝ) : UnitAddCircle))

theorem unitQuantile_circle_preserves (Q : ℕ) (hQ : 0 < Q) :
    MeasurePreserving (fun u : ℝ => (unitQuantile Q hQ u : UnitAddCircle))
      uniformQuantileMeasure (unitPhaseMeasure Q) := by
  let f : Fin Q.totient → UnitAddCircle := fun i => (((unitAt Q i : ℝ) / Q : ℝ) : UnitAddCircle)
  let g := rightQuantileIndex Q.totient (Nat.totient_pos.mpr hQ)
  have hf : Measurable f := measurable_of_countable _
  have hg : Measurable g := rightQuantileIndex_measurable _ _
  refine ⟨hf.comp hg, ?_⟩
  change uniformQuantileMeasure.map (f ∘ g) =
    (ENNReal.ofReal (1 / (Q.totient : ℝ)) • (Measure.count : Measure (Fin Q.totient))).map f
  rw [← Measure.map_map hf hg]
  exact congrArg (fun m : Measure (Fin Q.totient) => m.map f)
    (rightQuantileIndex_uniform Q.totient (Nat.totient_pos.mpr hQ))

/-- Coupled phases are at the claimed distance on the circle. -/
theorem unitQuantile_circle_dist_le (Q : ℕ) (hQ : 1 < Q) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    dist (unitQuantile Q (by omega) u : UnitAddCircle) (u : UnitAddCircle) ≤
      ((2 : ℝ) ^ Q.primeFactors.card + 1) / Q.totient := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (QuotientAddGroup.norm_mk_le_norm (m := unitQuantile Q (by omega) u - u)).trans
    (by simpa only [Real.norm_eq_abs] using unitQuantile_abs_sub_le Q hQ hu0 hu1)

/-- The common quantile gives specified Haar and discrete marginals on the
same probability space, and the claimed distance almost everywhere. -/
theorem unitQuantile_haar_coupling (Q : ℕ) (hQ : 1 < Q) :
    let continuous : ℝ → UnitAddCircle := (↑)
    let discrete : ℝ → UnitAddCircle := fun u => (unitQuantile Q (by omega) u : UnitAddCircle)
    MeasurePreserving continuous uniformQuantileMeasure volume ∧
      MeasurePreserving discrete uniformQuantileMeasure (unitPhaseMeasure Q) ∧
      ∀ᵐ u ∂uniformQuantileMeasure,
        dist (discrete u) (continuous u) ≤ ((2 : ℝ) ^ Q.primeFactors.card + 1) / Q.totient := by
  refine ⟨quantile_to_circle_preserves, unitQuantile_circle_preserves Q (by omega), ?_⟩
  have hmem : ∀ᵐ u ∂uniformQuantileMeasure, u ∈ Set.Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [hmem] with u hu
  exact unitQuantile_circle_dist_le Q hQ hu.1 hu.2

/-- Composite-modulus smoke test for the cumulative count. -/
example : (positiveUnitsUpTo 12 9).card = 3 := by decide

/-- Internal grid points belong to the cell on their left. -/
example : rightQuantileIndex 4 (by decide) (1 / 2 : ℝ) = ⟨1, by decide⟩ :=
  (rightQuantileIndex_eq_iff 4 (by decide) (by norm_num) (by norm_num) _).2 (by norm_num)

/-- The right endpoint belongs to the final cell. -/
example : rightQuantileIndex 4 (by decide) (1 : ℝ) = ⟨3, by decide⟩ :=
  (rightQuantileIndex_eq_iff 4 (by decide) (by norm_num) (by norm_num) _).2 (by norm_num)

end HaarCoupling

end Erdos394.CRTFourthMoment

#print axioms Erdos394.CRTFourthMoment.positiveUnitsUpTo_card_eq_moebius
#print axioms Erdos394.CRTFourthMoment.card_squarefree_divisors
#print axioms Erdos394.CRTFourthMoment.positive_unit_discrepancy
#print axioms Erdos394.CRTFourthMoment.rightQuantileIndex_uniform
#print axioms Erdos394.CRTFourthMoment.unitQuantile_abs_sub_le
#print axioms Erdos394.CRTFourthMoment.unitQuantile_haar_coupling

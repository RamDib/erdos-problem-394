import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SelbergSieve

/-!
# Exact progression counts for the Selberg sieve

The CRT reduces the pair counts to one residue modulo the product.
The finite sieve bound then follows with no hypothesis on the pair errors.
-/

open Finset
open scoped BigOperators

namespace Erdos394.Selberg.Progressions

/-- The positive integers up to Y in a given residue class modulo s. -/
def progression (Y s a : ℕ) : Finset ℕ :=
  (Icc 1 Y).filter (fun v => Nat.ModEq s v a)

/-- The first positive representative of the CRT class determined by a and 0. -/
def firstMultiple {s d : ℕ} (co : s.Coprime d) (a : ℕ) : ℕ :=
  let r := (Nat.chineseRemainder co a 0 : ℕ)
  if r = 0 then s * d else r

theorem firstMultiple_spec {s d : ℕ} (hs : 0 < s) (hd : 0 < d)
    (co : s.Coprime d) (a : ℕ) :
    0 < firstMultiple co a ∧ firstMultiple co a ≤ s * d ∧
      Nat.ModEq s (firstMultiple co a) a ∧ d ∣ firstMultiple co a := by
  let r := Nat.chineseRemainder co a 0
  have hlt := Nat.chineseRemainder_lt_mul co a 0 hs.ne' hd.ne'
  change (r : ℕ) < s * d at hlt
  have hfirst : firstMultiple co a = if (r : ℕ) = 0 then s * d else r := rfl
  rw [hfirst]
  by_cases hr : (r : ℕ) = 0
  · have hma : Nat.ModEq s (s * d) a := by
      apply (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right s d)).trans
      simpa only [hr] using r.property.1
    simpa only [hr, if_pos] using
      And.intro (Nat.mul_pos hs hd) (And.intro (le_refl (s * d))
        (And.intro hma (dvd_mul_left d s)))
  · simpa only [hr, if_neg] using
      And.intro (Nat.pos_of_ne_zero hr) (And.intro hlt.le
        (And.intro r.property.1 (Nat.modEq_zero_iff_dvd.mp r.property.2)))

/-- A progression with first positive representative b consists of b + m*j,
for j less than the displayed natural floor. -/
theorem card_progression_exact (Y m b : ℕ) (hb : 0 < b) (hbm : b ≤ m) :
    (progression Y m b).card = (Y + m - b) / m := by
  have hm : 0 < m := hb.trans_le hbm
  let count := (Y + m - b) / m
  have hbound (j : ℕ) : j < count ↔ b + m * j ≤ Y := by
    change j < (Y + m - b) / m ↔ _
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hm, Nat.succ_mul, Nat.mul_comm j m]
    omega
  have hrepr {v : ℕ} (hv : 1 ≤ v) (hmod : Nat.ModEq m v b) :
      v = b + m * ((v - 1) / m) := by
    have hs : Nat.ModEq m (v - 1) (b - 1) := by
      apply Nat.ModEq.add_right_cancel' 1
      simpa only [Nat.sub_add_cancel hv, Nat.sub_add_cancel hb] using hmod
    have hlt : b - 1 < m := by omega
    change (v - 1) % m = (b - 1) % m at hs
    rw [Nat.mod_eq_of_lt hlt] at hs
    have heq := Nat.mod_add_div (v - 1) m
    rw [hs] at heq
    omega
  change (progression Y m b).card = count
  rw [← card_range count]
  symm
  refine card_bij (fun j _ => b + m * j) ?_ ?_ ?_
  · intro j hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.succ_le_iff.mpr hb).trans (Nat.le_add_right b (m * j)), (hbound j).mp (mem_range.mp hj)⟩, ?_⟩
    have hzero : Nat.ModEq m (m * j) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m j)
    simpa only [Nat.add_zero] using (Nat.ModEq.refl b).add hzero
  · intro i _ j _ hij
    have heq : m * i = m * j := Nat.add_left_cancel hij
    exact Nat.eq_of_mul_eq_mul_left hm heq
  · intro v hv
    obtain ⟨hv, hmod⟩ := mem_filter.mp hv
    obtain ⟨hmin, hmax⟩ := mem_Icc.mp hv
    have h := hrepr hmin hmod
    exact ⟨(v - 1) / m, mem_range.mpr ((hbound _).mpr (h ▸ hmax)), h.symm⟩

/-- Exact floor for multiples of d in the class a modulo s. The class may be
arbitrary, and the representative s*d accounts for the zero CRT class. -/
theorem card_multiples_exact (Y a : ℕ) {s d : ℕ} (hs : 0 < s) (hd : 0 < d)
    (co : s.Coprime d) :
    ((progression Y s a).filter (fun v => d ∣ v)).card =
      (Y + s * d - firstMultiple co a) / (s * d) := by
  obtain ⟨hb, hbm, hba, hbd⟩ := firstMultiple_spec hs hd co a
  have hsets : (progression Y s a).filter (fun v => d ∣ v) =
      progression Y (s * d) (firstMultiple co a) := by
    ext v
    simp only [progression, mem_filter]
    constructor
    · rintro ⟨⟨hv, hva⟩, hvd⟩
      have hs' := hva.trans hba.symm
      have hd' := (Nat.modEq_zero_iff_dvd.mpr hvd).trans (Nat.modEq_zero_iff_dvd.mpr hbd).symm
      exact ⟨hv, (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨hs', hd'⟩⟩
    · rintro ⟨hv, hmod⟩
      obtain ⟨hvs, hvd⟩ := (Nat.modEq_and_modEq_iff_modEq_mul co).mpr hmod
      exact ⟨⟨hv, hvs.trans hba⟩, Nat.modEq_zero_iff_dvd.mp
        (hvd.trans (Nat.modEq_zero_iff_dvd.mpr hbd))⟩
  rw [hsets, card_progression_exact Y _ _ hb hbm]

/-- The unit absolute error for a CRT pair count. -/
theorem card_multiples_error (Y a : ℕ) {s d : ℕ} (hs : 0 < s) (hd : 0 < d)
    (co : s.Coprime d) :
    |(((progression Y s a).filter (fun v => d ∣ v)).card : ℝ) -
      ((Y : ℝ) / s) / d| ≤ 1 := by
  rw [card_multiples_exact Y a hs hd co, div_div, ← Nat.cast_mul]
  let m := s * d
  let b := firstMultiple co a
  let n := (Y + m - b) / m
  have hm : 0 < m := Nat.mul_pos hs hd
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hbm : b ≤ m := (firstMultiple_spec hs hd co a).2.1
  have hupper : n * m ≤ Y + m := by
    dsimp only [n]
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hlower : Y ≤ (n + 1) * m := by
    have h := Nat.lt_mul_div_succ (Y + m - b) (b := m) hm
    rw [Nat.mul_comm] at h
    exact (show Y ≤ Y + m - b by omega).trans h.le
  have hlo : (Y : ℝ) / m ≤ (n : ℝ) + 1 :=
    (div_le_iff₀ hmR).mpr (by exact_mod_cast hlower)
  have hup' : (n : ℝ) ≤ ((Y : ℝ) + m) / m :=
    (le_div_iff₀ hmR).mpr (by exact_mod_cast hupper)
  rw [add_div, div_self hmR.ne'] at hup'
  change |(n : ℝ) - (Y : ℝ) / m| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The z-rough integers in the given progression. -/
def roughProgression (Y s a z : ℕ) : Finset ℕ :=
  (progression Y s a).filter (fun v => ∀ p ∈ v.primeFactors, z < p)

/-- Finite progression sieve with the pair errors discharged by CRT. -/
theorem roughProgression_card_le (Y a : ℕ) {s P z : ℕ} (hs : 0 < s)
    (hP : Squarefree P) (co : s.Coprime P) (hz : 1 ≤ z) :
    ((roughProgression Y s a z).card : ℝ) ≤
      ((Y : ℝ) / s) / normalizer (cutoffDivisors P z) + (z : ℝ) ^ 4 := by
  apply cutoff_count_le hP hz (progression Y s a) (roughProgression Y s a z)
    (filter_subset _ _) ((Y : ℝ) / s)
  · intro v hv d hd hdv
    by_contra h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨hv', hrough⟩ := mem_filter.mp hv
    have hpos : 0 < v := (mem_Icc.mp (mem_filter.mp hv').1).1
    have hlt := hrough p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hdv, hpos.ne'⟩)
    exact (not_lt_of_ge ((Nat.le_of_dvd (positive_of_mem_cutoffDivisors hd) hpd).trans
      (mem_filter.mp hd).2)) hlt
  · intro d hd e he
    have hdP := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    have heP := Nat.dvd_of_mem_divisors (mem_filter.mp he).1
    have hpos := Nat.lcm_pos (positive_of_mem_cutoffDivisors hd)
      (positive_of_mem_cutoffDivisors he)
    exact card_multiples_error Y a hs hpos (co.of_dvd_right (Nat.lcm_dvd hdP heP))

/-- Product of the primes at most z that do not divide s. -/
def sievingProduct (s z : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 z).filter (fun p => p.Prime ∧ ¬p ∣ s), p

private theorem squarefree_prime_product (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    rw [prod_insert hpT]
    have hp := hT p (mem_insert_self p T)
    have hprime (q : ℕ) (hq : q ∈ T) : q.Prime := hT q (mem_insert_of_mem hq)
    have hco : p.Coprime (∏ q ∈ T, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply hp.coprime_iff_not_dvd.mpr
      intro hdvd
      have heq := ((hprime q hq).dvd_iff_eq hp.ne_one).mp hdvd
      exact hpT (heq ▸ hq)
    exact (Nat.squarefree_mul hco).mpr ⟨hp.prime.squarefree, ih hprime⟩

theorem sievingProduct_squarefree (s z : ℕ) : Squarefree (sievingProduct s z) :=
  squarefree_prime_product _ (fun _ hp => (mem_filter.mp hp).2.1)

theorem sievingProduct_coprime (s z : ℕ) : s.Coprime (sievingProduct s z) :=
  Nat.coprime_prod_right_iff.mpr
    (fun _ hp => ((mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2).symm)

/-- Finite bound for the exact product of eligible primes in the manuscript. -/
theorem roughProgression_card_le_sievingProduct (Y a s z : ℕ) (hs : 0 < s) (hz : 1 ≤ z) :
    ((roughProgression Y s a z).card : ℝ) ≤
      ((Y : ℝ) / s) / normalizer (cutoffDivisors (sievingProduct s z) z) + (z : ℝ) ^ 4 :=
  roughProgression_card_le Y a hs (sievingProduct_squarefree s z) (sievingProduct_coprime s z) hz

/-- The scale conditions of the manuscript absorb the algebraic error z⁴
into Y / (φ(s) log z). -/
theorem sieve_error_absorbed_real (Y z : ℝ) (s : ℕ) {X : ℝ}
    (hX : 1 ≤ X) (hs : 0 < s) (hz : 1 < z)
    (hzX : z ≤ X ^ (1 / 100 : ℝ)) (hYX : X ^ (1 / 3 : ℝ) ≤ Y / s) :
    z ^ 4 ≤ Y / ((Nat.totient s : ℝ) * Real.log z) := by
  have hz0 : 0 ≤ z := by positivity
  have hlog : 0 < Real.log z := Real.log_pos hz
  have hφR : 0 < (Nat.totient s : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hs
  have hφs : (Nat.totient s : ℝ) ≤ s := by exact_mod_cast Nat.totient_le s
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hpowers : z ^ 5 ≤ Y / s := by
    calc
      _ = z ^ (5 : ℝ) := (Real.rpow_natCast _ 5).symm
      _ ≤ (X ^ (1 / 100 : ℝ)) ^ (5 : ℝ) := Real.rpow_le_rpow hz0 hzX (by norm_num)
      _ = X ^ (1 / 20 : ℝ) := by rw [← Real.rpow_mul (by positivity : 0 ≤ X)]; norm_num
      _ ≤ X ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
      _ ≤ _ := hYX
  have hlog_le : Real.log z ≤ z :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hlogprod : z ^ 4 * Real.log z ≤ Y / s := by
    calc
      _ ≤ z ^ 4 * z := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = z ^ 5 := by ring
      _ ≤ _ := hpowers
  apply (le_div_iff₀ (mul_pos hφR hlog)).mpr
  calc
    _ = (Nat.totient s : ℝ) * (z ^ 4 * Real.log z) := by ring
    _ ≤ (s : ℝ) * (z ^ 4 * Real.log z) :=
      mul_le_mul_of_nonneg_right hφs (by positivity)
    _ ≤ (s : ℝ) * (Y / s) := mul_le_mul_of_nonneg_left hlogprod hsR.le
    _ = _ := by exact mul_div_cancel₀ _ hsR.ne'

theorem sieve_error_absorbed (Y s z : ℕ) {X : ℝ} (hX : 1 ≤ X) (hs : 0 < s) (hz : 1 < z)
    (hzX : (z : ℝ) ≤ X ^ (1 / 100 : ℝ)) (hYX : X ^ (1 / 3 : ℝ) ≤ (Y : ℝ) / s) :
    (z : ℝ) ^ 4 ≤ (Y : ℝ) / ((Nat.totient s : ℝ) * Real.log z) :=
  sieve_error_absorbed_real Y z s hX hs (by exact_mod_cast hz) hzX hYX

/-- Reduction of the paper's uniform progression bound to the scalar lower
bound for G. The conclusion has the explicit constant C + 1. -/
theorem roughProgression_card_le_log_of_normalizer (Y a s z : ℕ) {X C : ℝ}
    (hX : 1 ≤ X) (hs : 0 < s) (hz : 1 < z) (hC : 0 < C)
    (hzX : (z : ℝ) ≤ X ^ (1 / 100 : ℝ)) (hYX : X ^ (1 / 3 : ℝ) ≤ (Y : ℝ) / s)
    (hG : (Nat.totient s : ℝ) * Real.log z / (C * s) ≤
      normalizer (cutoffDivisors (sievingProduct s z) z)) :
    ((roughProgression Y s a z).card : ℝ) ≤
      (C + 1) * ((Y : ℝ) / ((Nat.totient s : ℝ) * Real.log z)) := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hφ : 0 < (Nat.totient s : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hs
  have hzR : (1 : ℝ) < z := by exact_mod_cast hz
  have hlog : 0 < Real.log (z : ℝ) := Real.log_pos hzR
  have hprod : 0 < (Nat.totient s : ℝ) * Real.log z := mul_pos hφ hlog
  have hsmall : 0 < (Nat.totient s : ℝ) * Real.log z / (C * s) :=
    div_pos hprod (mul_pos hC hsR)
  calc
    _ ≤ ((Y : ℝ) / s) / normalizer (cutoffDivisors (sievingProduct s z) z) + (z : ℝ) ^ 4 :=
      roughProgression_card_le_sievingProduct Y a s z hs hz.le
    _ ≤ ((Y : ℝ) / s) / ((Nat.totient s : ℝ) * Real.log z / (C * s)) +
        (Y : ℝ) / ((Nat.totient s : ℝ) * Real.log z) :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) hsmall hG)
        (sieve_error_absorbed Y s z hX hs hz hzX hYX)
    _ = _ := by
      field_simp [hsR.ne', hC.ne', hφ.ne', hlog.ne']
      ring

end Erdos394.Selberg.Progressions

#print axioms Erdos394.Selberg.Progressions.firstMultiple_spec
#print axioms Erdos394.Selberg.Progressions.card_progression_exact
#print axioms Erdos394.Selberg.Progressions.card_multiples_exact
#print axioms Erdos394.Selberg.Progressions.card_multiples_error
#print axioms Erdos394.Selberg.Progressions.roughProgression_card_le
#print axioms Erdos394.Selberg.Progressions.sievingProduct_squarefree
#print axioms Erdos394.Selberg.Progressions.sievingProduct_coprime
#print axioms Erdos394.Selberg.Progressions.roughProgression_card_le_sievingProduct
#print axioms Erdos394.Selberg.Progressions.sieve_error_absorbed
#print axioms Erdos394.Selberg.Progressions.roughProgression_card_le_log_of_normalizer
#print axioms Erdos394.Selberg.Progressions.sieve_error_absorbed_real

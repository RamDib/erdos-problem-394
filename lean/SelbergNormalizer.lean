import Mathlib.NumberTheory.Harmonic.Bounds
import SelbergProgressions

/-!
# A lower bound for the denominator in the progression sieve

A harmonic sum restricted to integers coprime to s loses at most the Euler
factor φ(s)/s. Writing an integer as a square times a squarefree factor
then bounds this restricted sum by twice the Selberg denominator.
-/

open Finset
open scoped BigOperators

namespace Erdos394.Selberg.Progressions

noncomputable section

private def avoiding (T : Finset ℕ) (z : ℕ) : Finset ℕ :=
  (Icc 1 z).filter (fun n => ∀ p ∈ T, ¬p ∣ n)

private def harmonicAvoiding (T : Finset ℕ) (z : ℕ) : ℝ :=
  ∑ n ∈ avoiding T z, (n : ℝ)⁻¹

private theorem harmonicAvoiding_insert (T : Finset ℕ) (z p : ℕ) (hp : 0 < p) :
    (1 - (p : ℝ)⁻¹) * harmonicAvoiding T z ≤ harmonicAvoiding (insert p T) z := by
  classical
  let removed := (avoiding T z).filter (fun n => p ∣ n)
  have hkeep : (avoiding T z).filter (fun n => ¬p ∣ n) = avoiding (insert p T) z := by
    ext n
    simp [avoiding, and_assoc, and_left_comm, and_comm]
  have hsplit : (∑ n ∈ removed, (n : ℝ)⁻¹) + harmonicAvoiding (insert p T) z =
      harmonicAvoiding T z := by
    unfold harmonicAvoiding
    rw [← hkeep]
    exact sum_filter_add_sum_filter_not (avoiding T z) (fun n => p ∣ n) _
  have hmap : removed.image (fun n => n / p) ⊆ avoiding T z := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hj
    obtain ⟨hnT, hpn⟩ := mem_filter.mp hn
    obtain ⟨hnz, hav⟩ := mem_filter.mp hnT
    obtain ⟨hn1, hnz⟩ := mem_Icc.mp hnz
    have hdiv := Nat.div_dvd_of_dvd hpn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdiv hn1,
      (Nat.div_le_self _ _).trans hnz⟩, fun q hq hd => hav q hq (hd.trans hdiv)⟩
  have hinj : ∀ n ∈ removed, ∀ m ∈ removed, n / p = m / p → n = m := by
    intro n hn m hm heq
    calc
      _ = n / p * p := (Nat.div_mul_cancel (mem_filter.mp hn).2).symm
      _ = m / p * p := by rw [heq]
      _ = _ := Nat.div_mul_cancel (mem_filter.mp hm).2
  have hremove : (∑ n ∈ removed, (n : ℝ)⁻¹) ≤ (p : ℝ)⁻¹ * harmonicAvoiding T z := by
    calc
      _ = (p : ℝ)⁻¹ * ∑ n ∈ removed, ((n / p : ℕ) : ℝ)⁻¹ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n hn
        have he := Nat.div_mul_cancel (mem_filter.mp hn).2
        have heR : ((n / p : ℕ) : ℝ) * (p : ℝ) = n := by exact_mod_cast he
        rw [← heR, mul_inv_rev]
      _ = (p : ℝ)⁻¹ * ∑ j ∈ removed.image (fun n => n / p), (j : ℝ)⁻¹ := by
        rw [sum_image hinj]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)) (by positivity)
  rw [sub_mul, one_mul]
  linarith only [hsplit, hremove]

private theorem harmonicAvoiding_prod (T : Finset ℕ) (z : ℕ) (hT : ∀ p ∈ T, 0 < p) :
    (∏ p ∈ T, (1 - (p : ℝ)⁻¹)) * harmonicAvoiding ∅ z ≤ harmonicAvoiding T z := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    have hp := hT p (mem_insert_self p T)
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hp0 : 0 ≤ 1 - (p : ℝ)⁻¹ := by
      rw [sub_nonneg, inv_eq_one_div]
      exact div_le_self zero_le_one hpR
    rw [prod_insert hpT, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (fun q hq => hT q (mem_insert_of_mem hq))) hp0).trans
      (harmonicAvoiding_insert T z p hp)

/-- The harmonic sum over integers coprime to s. -/
def coprimeHarmonic (s z : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 z).filter (fun n => s.Coprime n), (n : ℝ)⁻¹

theorem totient_mul_log_le_coprimeHarmonic (s z : ℕ) (u : ℝ) (hs : 0 < s)
    (hu : 0 < u) (huz : u ≤ (z : ℝ) + 1) :
    ((Nat.totient s : ℝ) / s) * Real.log u ≤ coprimeHarmonic s z := by
  have hcop : avoiding s.primeFactors z = (Icc 1 z).filter (fun n => s.Coprime n) := by
    ext n
    simp only [avoiding, mem_filter]
    refine and_congr_right (fun _ => ⟨?_, ?_⟩)
    · intro h
      exact Nat.coprime_of_dvd (fun p hp hps =>
        h p (Nat.mem_primeFactors.mpr ⟨hp, hps, hs.ne'⟩))
    · intro h p hp hpn
      obtain ⟨pp, hps, _⟩ := Nat.mem_primeFactors.mp hp
      exact (pp.coprime_iff_not_dvd.mp (h.of_dvd_left hps)) hpn
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have ht : (Nat.totient s : ℝ) = (s : ℝ) * ∏ p ∈ s.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors s)
    push_cast at h
    exact h
  have ht' : (∏ p ∈ s.primeFactors, (1 - (p : ℝ)⁻¹)) = (Nat.totient s : ℝ) / s := by
    rw [ht, mul_comm, mul_div_cancel_right₀ _ hsR.ne']
  have hzlog : Real.log u ≤ harmonicAvoiding ∅ z := by
    have hl := Real.strictMonoOn_log.monotoneOn (show u ∈ Set.Ioi 0 from hu)
      (show (z : ℝ) + 1 ∈ Set.Ioi 0 from hu.trans_le huz) huz
    have hh := log_add_one_le_harmonic z
    simp only [Nat.cast_add, Nat.cast_one, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast] at hh
    simpa [harmonicAvoiding, avoiding] using hl.trans hh
  have hh := harmonicAvoiding_prod s.primeFactors z
    (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)
  rw [ht'] at hh
  have hfinite := (mul_le_mul_of_nonneg_left hzlog (by positivity)).trans hh
  simpa only [harmonicAvoiding, hcop, coprimeHarmonic] using hfinite

private theorem reciprocal_squares_le_two (z : ℕ) :
    (∑ n ∈ Icc 1 z, ((n : ℝ) ^ 2)⁻¹) ≤ 2 := by
  have hstrong (w : ℕ) :
      (∑ n ∈ Icc 1 (w + 1), ((n : ℝ) ^ 2)⁻¹) ≤ 2 - ((w + 1 : ℕ) : ℝ)⁻¹ := by
    induction w with
    | zero => norm_num
    | succ w ih =>
      have hset : Icc 1 (w + 1 + 1) = insert (w + 1 + 1) (Icc 1 (w + 1)) := by
        ext n
        simp only [mem_Icc, mem_insert]
        omega
      change (∑ n ∈ Icc 1 (w + 1 + 1), ((n : ℝ) ^ 2)⁻¹) ≤
        2 - ((w + 1 + 1 : ℕ) : ℝ)⁻¹
      rw [hset, sum_insert (by simp [mem_Icc])]
      have ht : (((w + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
          ((w + 1 : ℕ) : ℝ)⁻¹ - ((w + 1 + 1 : ℕ) : ℝ)⁻¹ := by
        have hw : (0 : ℝ) < (w : ℝ) + 1 := by positivity
        have hw' : (0 : ℝ) < (w : ℝ) + 1 + 1 := by positivity
        push_cast
        have he : ((w : ℝ) + 1)⁻¹ - ((w : ℝ) + 1 + 1)⁻¹ =
            (((w : ℝ) + 1) * ((w : ℝ) + 1 + 1))⁻¹ := by
          field_simp [hw.ne', hw'.ne']
        rw [he]
        apply inv_anti₀ (mul_pos hw hw')
        nlinarith only [hw]
      linarith only [ih, ht]
  cases z with
  | zero => norm_num
  | succ w => exact (hstrong w).trans (sub_le_self _ (by positivity))

private theorem squarefree_mem_sieve_cutoff {s z b : ℕ} (hbz : b ≤ z)
    (hbs : s.Coprime b) (hbf : Squarefree b) :
    b ∈ cutoffDivisors (sievingProduct s z) z := by
  have hP := sievingProduct_squarefree s z
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hP.ne_zero⟩, hbz⟩
  rw [← Nat.prod_primeFactors_of_squarefree hbf]
  refine prod_dvd_prod_of_subset _ _ id ?_
  intro p hp
  obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  have hco : p.Coprime s := hbs.symm.of_dvd_left hpd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.pos, (Nat.le_of_dvd hbf.ne_zero.bot_lt hpd).trans hbz⟩,
    hprime, hprime.coprime_iff_not_dvd.mp hco⟩

theorem coprimeHarmonic_le_two_normalizer (s z : ℕ) :
    coprimeHarmonic s z ≤ 2 * normalizer (cutoffDivisors (sievingProduct s z) z) := by
  classical
  let D := cutoffDivisors (sievingProduct s z) z
  let pairs := (Icc 1 z) ×ˢ D
  let product (a : ℕ × ℕ) := a.1 ^ 2 * a.2
  have hcover : (Icc 1 z).filter (fun n => s.Coprime n) ⊆ pairs.image product := by
    intro n hn
    obtain ⟨hnz, hco⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnz⟩ := mem_Icc.mp hnz
    obtain ⟨b, a, _hb, ha, hab, hbf⟩ := Nat.sq_mul_squarefree_of_pos hn1
    have hav : a ∣ n := by rw [← hab, pow_two]; exact dvd_mul_right _ _ |>.trans (dvd_mul_right _ _)
    have hbv : b ∣ n := by rw [← hab]; exact dvd_mul_left _ _
    have haz := (Nat.le_of_dvd hn1 hav).trans hnz
    have hbz := (Nat.le_of_dvd hn1 hbv).trans hnz
    exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨mem_Icc.mpr ⟨ha, haz⟩,
      squarefree_mem_sieve_cutoff hbz (hco.of_dvd_right hbv) hbf⟩, hab⟩
  calc
    _ ≤ ∑ n ∈ pairs.image product, (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
    _ ≤ ∑ a ∈ pairs, ((product a : ℕ) : ℝ)⁻¹ :=
      sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = (∑ a ∈ Icc 1 z, ((a : ℝ) ^ 2)⁻¹) * ∑ d ∈ D, (d : ℝ)⁻¹ := by
      rw [sum_product, sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      simp [product, mul_inv_rev, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul (reciprocal_squares_le_two z) ?_
        (sum_nonneg (fun _ _ => by positivity)) (by norm_num)
      unfold normalizer
      refine sum_le_sum (fun d hd => ?_)
      rw [one_div]
      exact inv_anti₀ (by exact_mod_cast Nat.totient_pos.mpr (positive_of_mem_cutoffDivisors hd))
        (by exact_mod_cast Nat.totient_le d)

/-- An unconditional denominator bound, with the explicit constant 1/2. -/
theorem log_le_two_normalizer (s z : ℕ) (u : ℝ) (hs : 0 < s)
    (hu : 0 < u) (huz : u ≤ (z : ℝ) + 1) :
    (Nat.totient s : ℝ) * Real.log u / (2 * s) ≤
      normalizer (cutoffDivisors (sievingProduct s z) z) := by
  have hh := (totient_mul_log_le_coprimeHarmonic s z u hs hu huz).trans
    (coprimeHarmonic_le_two_normalizer s z)
  calc
    _ = (((Nat.totient s : ℝ) / s) * Real.log u) / 2 := by
      rw [mul_comm (2 : ℝ) (s : ℝ), ← div_div, div_mul_eq_mul_div₀]
    _ ≤ _ := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa [mul_comm] using hh)

/-- Uniform rough progression bound with an explicit constant, for natural cutoffs. -/
theorem roughProgression_card_le_log (Y a s z : ℕ) {X : ℝ}
    (hX : 1 ≤ X) (hs : 0 < s) (hz : 1 < z)
    (hzX : (z : ℝ) ≤ X ^ (1 / 100 : ℝ)) (hYX : X ^ (1 / 3 : ℝ) ≤ (Y : ℝ) / s) :
    ((roughProgression Y s a z).card : ℝ) ≤
      3 * ((Y : ℝ) / ((Nat.totient s : ℝ) * Real.log z)) := by
  simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using roughProgression_card_le_log_of_normalizer Y a s z hX hs hz
    (by norm_num : (0 : ℝ) < 2) hzX hYX (log_le_two_normalizer s z z hs (by exact_mod_cast (show 0 < z by omega)) (by linarith))

/-- Integers in [1,Y] in the class a modulo s with all prime divisors > z. -/
def roughProgressionReal (Y : ℝ) (s a : ℕ) (z : ℝ) : Finset ℕ :=
  roughProgression ⌊Y⌋₊ s a ⌊z⌋₊

theorem mem_roughProgressionReal {Y z : ℝ} (hY : 0 ≤ Y) (hz : 0 ≤ z) {s a v : ℕ} :
    v ∈ roughProgressionReal Y s a z ↔
      1 ≤ v ∧ (v : ℝ) ≤ Y ∧ Nat.ModEq s v a ∧
        ∀ p : ℕ, p.Prime → p ∣ v → z < (p : ℝ) := by
  simp only [roughProgressionReal, roughProgression, progression, mem_filter, mem_Icc,
    Nat.le_floor_iff hY, Nat.floor_lt hz]
  constructor
  · rintro ⟨⟨⟨hv, hvY⟩, hmod⟩, hrough⟩
    exact ⟨hv, hvY, hmod, fun p hp hd =>
      hrough p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)⟩
  · rintro ⟨hv, hvY, hmod, hrough⟩
    refine ⟨⟨⟨hv, hvY⟩, hmod⟩, fun p hp => ?_⟩
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact hrough p hp hd

/-- Uniform rough progression bound for real cutoffs, including 1 < z < 2. -/
theorem roughProgressionReal_card_le (Y z : ℝ) (s a : ℕ) {X : ℝ}
    (hX : 1 ≤ X) (hs : 0 < s) (hz : 1 < z)
    (hzX : z ≤ X ^ (1 / 100 : ℝ)) (hYX : X ^ (1 / 3 : ℝ) ≤ Y / s) :
    ((roughProgressionReal Y s a z).card : ℝ) ≤
      3 * (Y / ((Nat.totient s : ℝ) * Real.log z)) := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hYratio : 0 < Y / (s : ℝ) := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hX) _).trans_le hYX
  have hY0 : 0 ≤ Y := by
    simpa only [zero_mul] using ((lt_div_iff₀ hsR).mp hYratio).le
  let G := normalizer (cutoffDivisors (sievingProduct s ⌊z⌋₊) ⌊z⌋₊)
  let denominator := (Nat.totient s : ℝ) * Real.log z
  have hden : 0 < denominator := by
    have hφ : 0 < (Nat.totient s : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hs
    exact mul_pos hφ (Real.log_pos hz)
  have hsmall : 0 < denominator / (2 * s) := div_pos hden (by positivity)
  have hG : denominator / (2 * s) ≤ G :=
    log_le_two_normalizer s ⌊z⌋₊ z hs hz0 (Nat.lt_floor_add_one z).le
  have hzNat : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hz.le)
  have hYfloor : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY0
  have hzfloor : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hz0.le
  change ((roughProgression ⌊Y⌋₊ s a ⌊z⌋₊).card : ℝ) ≤ 3 * (Y / denominator)
  calc
    _ ≤ ((⌊Y⌋₊ : ℝ) / s) / G + (⌊z⌋₊ : ℝ) ^ 4 :=
      roughProgression_card_le_sievingProduct ⌊Y⌋₊ a s ⌊z⌋₊ hs hzNat
    _ ≤ (Y / s) / G + z ^ 4 :=
      add_le_add
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hYfloor hsR.le)
          (hsmall.trans_le hG).le)
        (pow_le_pow_left₀ (by positivity) hzfloor _)
    _ ≤ (Y / s) / (denominator / (2 * s)) + Y / denominator :=
      add_le_add (div_le_div_of_nonneg_left hYratio.le hsmall hG)
        (sieve_error_absorbed_real Y z s hX hs hz hzX hYX)
    _ = _ := by
      field_simp [hsR.ne', hden.ne']
      ring

end
end Erdos394.Selberg.Progressions

#print axioms Erdos394.Selberg.Progressions.totient_mul_log_le_coprimeHarmonic
#print axioms Erdos394.Selberg.Progressions.coprimeHarmonic_le_two_normalizer
#print axioms Erdos394.Selberg.Progressions.log_le_two_normalizer
#print axioms Erdos394.Selberg.Progressions.roughProgression_card_le_log
#print axioms Erdos394.Selberg.Progressions.mem_roughProgressionReal
#print axioms Erdos394.Selberg.Progressions.roughProgressionReal_card_le

import ArithmeticTilt

open Finset
namespace Erdos394.ArithmeticMean

/-- Removing small prime factors from a squarefree modulus increases its lower-bound weight. -/
private theorem lowerWeight_mul_le_right {k a b : ℕ} (hk : 1 ≤ k)
    (h : Squarefree (a*b)) : lowerWeight k (a*b) ≤ lowerWeight k b := by
  have hab := Nat.coprime_of_squarefree_mul h
  have ha : 0 < a := Nat.pos_of_mul_pos_right h.ne_zero.bot_lt
  have hb : 0 < b := Nat.pos_of_mul_pos_left h.ne_zero.bot_lt
  have hf : b.primeFactors ⊆ (a*b).primeFactors := by
    rw [Nat.primeFactors_mul ha.ne' hb.ne']
    exact subset_union_right
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hpow := pow_le_pow_right₀ hk' (card_le_card hf)
  have hcast : (a.totient:ℝ) ≤ (a:ℝ)^2 := by
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    have ht : (a.totient:ℝ) ≤ a := by exact_mod_cast Nat.totient_le a
    nlinarith [mul_nonneg (by positivity : 0 ≤ (a:ℝ)) (sub_nonneg.mpr ha')]
  rw [lowerWeight,lowerWeight,Nat.totient_mul hab,Nat.cast_mul,Nat.cast_mul]
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hk'' : 0 < (k:ℝ) := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ ≤ ((a:ℝ)^2 * b.totient) * ((b:ℝ)^2 * (k:ℝ)^b.primeFactors.card) := by gcongr
    _ ≤ b.totient * (((a:ℝ)*b)^2 * (k:ℝ)^(a*b).primeFactors.card) := by
      have hm := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (b.totient:ℝ) * ((a:ℝ)*b)^2 by positivity)
      convert hm using 1 <;> ring

/-- Excluding one more prime costs a factor at most two. All higher
prime powers are already excluded by the squarefree condition. -/
theorem lowerModuli_step (k T M : ℕ) (hk : 1 ≤ k) :
    (∑ n ∈ lowerModuli T M, lowerWeight k n) ≤ 2 * ∑ n ∈ lowerModuli (T+1) M, lowerWeight k n := by
  classical
  let A := lowerModuli T M
  let B := lowerModuli (T+1) M
  let p := T+1
  let bad := A.filter (fun n => p ∈ n.primeFactors)
  have hkeep : A.filter (fun n => ¬p ∈ n.primeFactors) = B := by
    ext n
    simp only [A,B,lowerModuli,mem_filter]
    constructor
    · rintro ⟨⟨hn,hs,ht⟩,hp⟩
      refine ⟨hn,hs,?_⟩
      intro q hq
      have hne : q ≠ T+1 := fun he => hp (by simpa only [he,p] using hq)
      have := ht q hq
      omega
    · rintro ⟨hn,hs,ht⟩
      exact ⟨⟨hn,hs, fun q hq => (Nat.lt_succ_self _).trans (ht q hq)⟩,fun hp => (lt_irrefl p) (ht p hp)⟩
  have hmap {n} (hn : n ∈ bad) : n/p ∈ B := by
    obtain ⟨hnA,hp⟩ := mem_filter.mp hn
    obtain ⟨hnM,hs,ht⟩ := mem_filter.mp hnA
    obtain ⟨hn1,hnM⟩ := mem_Icc.mp hnM
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have he := Nat.div_mul_cancel hd
    have hsf := hs
    rw [← he] at hsf
    have hcop := Nat.coprime_of_squarefree_mul hsf
    have hdiv := Nat.div_dvd_of_dvd hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdiv hn1,(Nat.div_le_self _ _).trans hnM⟩,
      hs.squarefree_of_dvd hdiv,?_⟩
    intro q hq
    have hq₁ := ht q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,(Nat.dvd_of_mem_primeFactors hq).trans hdiv,(show n ≠ 0 by omega)⟩)
    have hne : q ≠ T+1 := by
      intro h
      change q = p at h
      apply (hp'.coprime_iff_not_dvd.mp hcop.symm)
      have hh : q ∣ n/p := Nat.dvd_of_mem_primeFactors hq
      simpa only [h] using hh
    change T+1 < q
    omega
  have hbad : ∑ n ∈ bad, lowerWeight k n ≤ ∑ n ∈ B, lowerWeight k n := by
    have hinj : Set.InjOn (fun n => n/p) ↑bad := by
      intro a ha b hb he
      have hda := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (mem_filter.mp ha).2)
      have hdb := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (mem_filter.mp hb).2)
      exact hda.symm.trans ((congrArg (fun x => x*p) he).trans hdb)
    calc
      _ ≤ ∑ n ∈ bad, lowerWeight k (n/p) := by
        apply sum_le_sum
        intro n hn
        have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (mem_filter.mp hn).2)
        have hs := (mem_filter.mp (mem_filter.mp hn).1).2.1
        have hf : Squarefree (p * (n/p)) := he.symm ▸ hs
        simpa only [he] using lowerWeight_mul_le_right hk hf
      _ = ∑ n ∈ bad.image (fun n => n/p), lowerWeight k n := (sum_image (fun a ha b hb he => hinj ha hb he)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by rintro n hn; obtain ⟨a,ha,rfl⟩ := mem_image.mp hn; exact hmap ha)
        (fun n _ _ => by dsimp [lowerWeight]; positivity)
  have e := sum_filter_add_sum_filter_not A (fun n => p ∈ n.primeFactors) (lowerWeight k)
  rw [hkeep] at e
  change (∑ n ∈ bad, lowerWeight k n) + _ = _ at e
  change (∑ n ∈ A, lowerWeight k n) ≤ 2*∑ n ∈ B, lowerWeight k n
  linarith

/-- The lower Euler mass retains exponent 1/k after discarding every prime
up to an arbitrary fixed cutoff T (which may exceed k). -/
theorem lower_weight_sum_log_cutoff_independent (k T : ℕ) (hk : 1 ≤ k) (X : ℝ)
    (hX : (2:ℝ)^16 ≤ X) :
    (Real.log X)^((k:ℝ)⁻¹) ≤
      (((16:ℝ)^((k:ℝ)⁻¹) * (Real.exp (3*(k:ℝ)⁻¹) * (2:ℝ)^(k+1) * 2)) * 2^T) *
        ∑ n ∈ lowerModuli T ⌊X^(1/4:ℝ)⌋₊, lowerWeight k n := by
  let M := ⌊X^(1/4:ℝ)⌋₊
  have hT : (∑ n ∈ lowerModuli 0 M, lowerWeight k n) ≤
      (2:ℝ)^T * ∑ n ∈ lowerModuli T M, lowerWeight k n := by
    induction T with
    | zero => simp
    | succ T ih =>
      exact ih.trans ((mul_le_mul_of_nonneg_left (lowerModuli_step k T M hk) (by positivity)).trans_eq (by rw [pow_succ,mul_assoc]))
  have hK : lowerModuli k M ⊆ lowerModuli 0 M := by
    intro n hn
    obtain ⟨hn,hs,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn,hs,fun p hp => (Nat.prime_of_mem_primeFactors hp).pos⟩
  have hsum := (sum_le_sum_of_subset_of_nonneg (f := lowerWeight k) hK
    (fun n _ _ => by dsimp [lowerWeight]; positivity)).trans hT
  exact (lower_weight_sum_log_cutoff k hk X hX).trans
    ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_assoc _ _ _).symm)

/-- The discrepancy between any two cutoffs for active primes costs at most
the T small prime slots, independently of the smooth integer. -/
theorem active_reciprocal_le (k T n : ℕ) (hk : 1 ≤ k) :
    1/(k:ℝ)^(n.primeFactors.filter (T ≤ ·)).card ≤
      (k:ℝ)^T * (1/(k:ℝ)^(n.primeFactors.filter (k ≤ ·)).card) := by
  let A := n.primeFactors.filter (k ≤ ·)
  let B := n.primeFactors.filter (T ≤ ·)
  have hi : A ⊆ (range T) ∪ B := by
    intro p hp
    by_cases h : T ≤ p
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hp).1,h⟩)
    · exact mem_union_left _ (mem_range.mpr (lt_of_not_ge h))
  have hc := (card_le_card hi).trans (card_union_le _ _)
  rw [card_range] at hc
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp := pow_le_pow_right₀ hkr hc
  rw [pow_add] at hp
  change 1/(k:ℝ)^B.card ≤ (k:ℝ)^T * (1/(k:ℝ)^A.card)
  rw [← mul_div_assoc, mul_one]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa only [one_mul] using hp)

noncomputable def shiftedSmoothConstant (k T : ℕ) : ℝ :=
  (k:ℝ)^T * smoothEulerConstant k

theorem shiftedSmoothConstant_pos (k T : ℕ) (hk : 1 ≤ k) : 0 < shiftedSmoothConstant k T := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  unfold shiftedSmoothConstant smoothEulerConstant
  positivity

/-- Upper Rankin sum with exponent 1/k and an independent support threshold. -/
theorem smooth_tilted_sum_upper_independent (k T : ℕ) (hk : 1 ≤ k) (D : Finset ℕ) {z θ : ℝ}
    (hz : Real.sqrt 2 ≤ z) (hθ : 0 ≤ θ) (hθz : θ ≤ 1/(10*Real.log (z^2)))
    (hd : ∀ n ∈ D, 0 < n ∧ ∀ p ∈ n.primeFactors, (p:ℝ) ≤ z) :
    (∑ n ∈ D, ((1 / (k:ℝ)^(n.primeFactors.filter (T ≤ ·)).card) / n) * (n:ℝ)^θ) ≤
      shiftedSmoothConstant k T * (Real.log z)^((k:ℝ)⁻¹) := by
  have he := smooth_tilted_sum_upper k hk D hz hθ hθz hd
  calc
    _ ≤ ∑ n ∈ D, (k:ℝ)^T * (((1/(k:ℝ)^(n.primeFactors.filter (k ≤ ·)).card) / n) * (n:ℝ)^θ) := by
      apply sum_le_sum
      intro n _
      have hterm := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (active_reciprocal_le k T n hk)
        (show 0 ≤ (n:ℝ) by positivity)) (Real.rpow_nonneg (show 0 ≤ (n:ℝ) by positivity) θ)
      exact hterm.trans_eq (by ring)
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (mul_assoc _ _ _).symm

end Erdos394.ArithmeticMean
#print axioms Erdos394.ArithmeticMean.lowerModuli_step
#print axioms Erdos394.ArithmeticMean.lower_weight_sum_log_cutoff_independent
#print axioms Erdos394.ArithmeticMean.active_reciprocal_le
#print axioms Erdos394.ArithmeticMean.shiftedSmoothConstant_pos
#print axioms Erdos394.ArithmeticMean.smooth_tilted_sum_upper_independent

import UpperRankinShell

open Filter Finset
open scoped Topology BigOperators
namespace Erdos394.UpperShell

private theorem cutoff_pos {X : ℝ} (hX : 1 < X) (j : ℕ) : 1 < shellCutoff X j :=
  Real.one_lt_rpow hX (by positivity)

theorem cutoff_square {X : ℝ} (hX : 1 < X) (j : ℕ) :
    shellCutoff X (j+1)^2 = shellCutoff X j := by
  unfold shellCutoff
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ X)]
  congr 1
  rw [pow_succ]
  push_cast
  ring

/-- Existence of the first admissible scale with all endpoints of the
Mertens and Rankin estimates still within their uniform range. -/
theorem cutoff_terminal {X : ℝ} (hX : (2:ℝ)^100 ≤ X) :
    ∃ J : ℕ, shellCutoff X J < 2 ∧ ∀ j ≤ J, Real.sqrt 2 ≤ shellCutoff X j := by
  have hx : 1 < X := lt_of_lt_of_le (by norm_num) hX
  have hzero : (2:ℝ) ≤ shellCutoff X 0 := by
    unfold shellCutoff
    simp only [pow_zero,div_one]
    have h := Real.rpow_le_rpow (by positivity) hX (by norm_num : (0:ℝ)≤1/100)
    rw [← Real.rpow_natCast (2:ℝ) 100,← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have ht : Tendsto (shellCutoff X) atTop (𝓝 1) := by
    have hpow : Tendsto (fun j : ℕ => (2:ℝ)^j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have he : Tendsto (fun j : ℕ => (1/100 : ℝ)/(2:ℝ)^j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow
    simpa only [shellCutoff,Real.rpow_zero] using ((Real.continuous_const_rpow (by linarith : X ≠ 0)).continuousAt.tendsto.comp he)
  have hex : ∃ j, shellCutoff X j < 2 := (ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))).exists
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  intro j hj
  rcases j with _ | j
  · exact (show Real.sqrt 2 ≤ 2 by apply Real.sqrt_le_iff.mpr; norm_num).trans hzero
  · have hprev : 2 ≤ shellCutoff X j := le_of_not_gt (Nat.find_min hex (by omega))
    apply (Real.sqrt_le_iff).mpr
    exact ⟨(cutoff_pos hx _).le.trans' zero_le_one,(cutoff_square hx j).ge.trans' hprev⟩

theorem cutoff_scale {X : ℕ} (hx : 1 < (X:ℝ)) (k j : ℕ) :
    (X:ℝ)^2 / Real.log (shellCutoff X j) * (Real.log (shellCutoff X j))^((k:ℝ)⁻¹) =
      (100:ℝ)^(a k) * scale k X * ((2:ℝ)^j)^(a k) := by
  have hl := Real.log_pos hx
  have hz := Real.log_pos (cutoff_pos hx j)
  have hlog : Real.log (shellCutoff X j) = Real.log X / (100 * (2:ℝ)^j) := by
    rw [shellCutoff, Real.log_rpow (zero_lt_one.trans hx)]
    ring
  have hu : ∀ t : ℝ, 0 < t → t⁻¹ * t^((k:ℝ)⁻¹) = t^(-a k) := by
    intro t ht
    rw [← Real.rpow_neg_one,← Real.rpow_add ht]
    congr 1
    unfold a
    ring
  rw [div_eq_mul_inv,mul_assoc,hu _ hz,hlog,Real.div_rpow hl.le (by positivity),
    Real.mul_rpow (by norm_num : (0:ℝ)≤100) (by positivity)]
  simp only [Real.rpow_neg (by norm_num : (0:ℝ)≤100),Real.rpow_neg (by positivity : (0:ℝ)≤2^j),
    Real.rpow_neg hl.le,scale]
  field_simp
  ring

theorem smoothPart_support (n z : ℕ) (hn : 0 < n) :
    0 < smoothPart n z ∧ ∀ p ∈ (smoothPart n z).primeFactors, p ≤ z := by
  have hm := smooth_mul_rough hn z
  constructor
  · exact Nat.pos_of_ne_zero (fun he => by simp [he] at hm; omega)
  · intro p hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra! h
    apply hpp.coprime_iff_not_dvd.mp _ hpd
    apply Nat.coprime_list_prod_right_iff.mpr
    intro t ht
    have htpr := Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp ht).1
    have htz : t ≤ z := of_decide_eq_true (List.mem_filter.mp ht).2
    exact hpp.coprime_iff_not_dvd.mpr fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq hpp htpr).mp hd
      omega

/-- Assembly from two local Dirichlet-sum bounds, independent of X and of
the shell populations. The crossing and the summation in j are proved here. -/
theorem upper_from_local_sums {k : ℕ} (hk : 0 < k) {C K : ℝ} (hC : 0 < C) (hK : 0 ≤ K)
    (hsmooth : ∀ z θ : ℝ, Real.sqrt 2 ≤ z → 0 ≤ θ → θ ≤ 1/(10*Real.log (z^2)) →
      ∀ S : Finset ℕ, (∀ s ∈ S, 0 < s ∧ ∀ p ∈ s.primeFactors, p ≤ ⌊z⌋₊) →
      ∑ s ∈ S, shellMean k s/s*(s:ℝ)^θ ≤ C*(Real.log z)^((k:ℝ)⁻¹))
    (hband : ∀ z : ℝ, Real.sqrt 2 ≤ z → ∀ D : Finset ℕ,
      (∀ d ∈ D, 0 < d ∧ ∀ p ∈ d.primeFactors, ⌊z⌋₊ < p ∧ p ≤ ⌊z^2⌋₊) →
      ∑ d ∈ D, (d:ℝ)⁻¹*(d:ℝ)^(1/(10*Real.log (z^2))) ≤ K) :
    ∃ D : ℝ, ∀ᶠ X : ℕ in atTop, sumT k X ≤ D*scale k X := by
  let C₁ := 3*C*(1+K)*(100:ℝ)^(a k)
  have hc1 : 0 < C₁ := by dsimp [C₁]; positivity
  let c := (5/6:ℝ)
  have hc : 0 < c := by norm_num [c]
  apply upper_bound_of_shell_estimates k (C₁*Real.exp c) c (by positivity) hc
  filter_upwards [eventually_ge_atTop (2^100 : ℕ)] with X hX
  have hX' : (2:ℝ)^100 ≤ X := by exact_mod_cast hX
  have hx : 1 < (X:ℝ) := lt_of_lt_of_le (by norm_num) hX'
  let z := shellCutoff (X:ℝ)
  obtain ⟨J,hJ,hz⟩ := cutoff_terminal hX'
  obtain ⟨N,hpart,hN⟩ := sumT_cutoff_partition k J z (by exact_mod_cast hx.le)
    ((cutoff_pos hx J).le.trans' zero_le_one) hJ
  refine ⟨J+1, fun j => ∑ n ∈ N j, (t k n:ℝ),hpart,?_⟩
  intro j hj
  have hj' : j ≤ J := by have := mem_range.mp hj; omega
  have hzj := hz j hj'
  have hz1 := cutoff_pos hx j
  have hzX (i : ℕ) : z i ≤ (X:ℝ)^(1/100:ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  let M := (Real.log (z j))^((k:ℝ)⁻¹)
  have hM : 0 ≤ M := Real.rpow_nonneg (Real.log_pos hz1).le _
  have hposθ : 0 ≤ 1/(10*Real.log (z j^2)) := by
    have := Real.log_pos (one_lt_pow₀ hz1 (by decide : 2 ≠ 0))
    positivity
  have hsum (A : Finset ℕ) (ha : A ⊆ N j) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/(10*Real.log (z j^2))) :=
    hsmooth (z j) θ hzj hθ hθ' (A.image fun n => smoothPart n ⌊z j⌋₊) (by
      intro s hs
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hs
      exact smoothPart_support _ _ (hN j n (ha hn)).1)
  have hfin : (∑ n ∈ N j, (t k n:ℝ)) ≤
      (3*(X:ℝ)^2/Real.log (z j)) * (C*M*(1+K)) *
        (if j=0 then 1 else Real.exp (-c * (2:ℝ)^j)) := by
    cases j with
    | zero =>
      simp only [ite_true, mul_one, if_pos (show (0:ℕ)=0 from rfl)]
      apply (unconditioned_cutoff hk (N 0) _ _ hx.le hz1 (hzX 0) (by
        intro n hn; obtain ⟨hn₀,hnX,hs,_⟩ := hN 0 n hn; exact ⟨hn₀,by exact_mod_cast hnX,hs⟩)).trans
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) (Real.log_pos hz1).le)
      have h0 := hsum (N 0) (Subset.rfl) 0 le_rfl hposθ
      simp only [Real.rpow_zero,mul_one] at h0
      exact h0.trans (le_mul_of_one_le_right (mul_nonneg hC.le hM) (by linarith))
    | succ t =>
      simp only [Nat.succ_ne_zero,if_false]
      have he : z (t+1)^2 = z t := cutoff_square hx t
      have hzz : z (t+1) ≤ z t := by
        calc
          z (t+1) = z (t+1)*1 := (mul_one _).symm
          _ ≤ z (t+1)*z (t+1) := mul_le_mul_of_nonneg_left hz1.le (zero_lt_one.trans hz1).le
          _ = _ := by simpa [pow_two] using he
      let θ := 1/(10*Real.log (z (t+1)^2))
      let H := (X:ℝ)^(1/6:ℝ)
      let f := fun n => smoothPart n ⌊z (t+1)⌋₊
      let small := (N (t+1)).filter fun n => f n ≤ ⌊H⌋₊
      let large := (N (t+1)).filter fun n => ¬ f n ≤ ⌊H⌋₊
      have hh := failed_cutoff_rankin (Z := ⌊z t⌋₊) hk (N (t+1)) (z (t+1)) X θ hx.le hz1
        (Nat.floor_mono hzz) (hzX _) ((Nat.floor_le ((cutoff_pos hx t).le.trans' zero_le_one)).trans (hzX _))
        hposθ (by intro n hn; obtain ⟨hn₀,hnX,hs,hf⟩ := hN (t+1) n hn
                  exact ⟨hn₀,by exact_mod_cast hnX,hs,hf t (by omega)⟩)
      have ha := hsum large (filter_subset _ _) θ hposθ le_rfl
      have hb := hsum small (filter_subset _ _) 0 le_rfl hposθ
      simp only [Real.rpow_zero,mul_one] at hb
      let D := bandDivisors ⌊z (t+1)⌋₊ ⌊z t⌋₊ ⌊H⌋₊
      have hD := hband (z (t+1)) hzj D (by
        intro d hd; obtain ⟨hI,hp⟩ := mem_filter.mp hd
        exact ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hI).1, by simpa only [he] using hp⟩)
      have hsave : (X:ℝ)^(-θ/6) = Real.exp (-c*(2:ℝ)^(t+1)) := by
        dsimp only [θ]; rw [he]; exact rankin_saving hx t
      dsimp only at hh
      rw [hsave] at hh
      apply hh.trans
      have hprod := mul_le_mul hb hD (sum_nonneg (fun d _ => mul_nonneg (by positivity)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (mul_nonneg hC.le hM)
      have hboth := add_le_add ha hprod
      apply le_trans (mul_le_mul_of_nonneg_left hboth (mul_nonneg (div_nonneg (by positivity)
        (Real.log_pos hz1).le) (Real.exp_pos _).le))
      dsimp only [M,z]
      apply le_of_eq
      ring
  have hfactor :
      (if j=0 then 1 else Real.exp (-c*(2:ℝ)^j)) ≤ Real.exp c * Real.exp (-c*(2:ℝ)^j) := by
    split_ifs with h
    · subst j; simp [← Real.exp_add]
    · exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hc.le)
  have hscale := cutoff_scale hx k j
  change (X:ℝ)^2 / Real.log (z j) * M = _ at hscale
  have hfac' := mul_le_mul_of_nonneg_left hfactor (mul_nonneg (div_nonneg (by positivity : 0 ≤ 3*(X:ℝ)^2)
    (Real.log_pos hz1).le) (mul_nonneg (mul_nonneg hC.le hM) (by linarith : 0 ≤ 1+K)))
  apply (hfin.trans hfac').trans_eq
  dsimp only [C₁]
  linear_combination (3*C*(1+K)*Real.exp c*Real.exp (-c*(2:ℝ)^j)) * hscale

end Erdos394.UpperShell
#print axioms Erdos394.UpperShell.upper_from_local_sums

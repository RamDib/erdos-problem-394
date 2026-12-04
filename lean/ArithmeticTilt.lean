import ArithmeticMeanBlock

open Finset
namespace Erdos394.ArithmeticMean

/-- Uniform local estimate when the cutoff ensures θ log p ≤ 1/4. -/
private theorem tilt_control {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1/4) :
    1 ≤ Real.exp t ∧ Real.exp t ≤ 3/2 ∧ Real.exp t - 1 ≤ 2*t := by
  have hx := Real.add_one_le_exp (-t)
  rw [Real.exp_neg] at hx
  have hh := (le_inv_comm₀ (by linarith : 0 < -t+1) (Real.exp_pos t)).mp hx
  have H := (le_div_iff₀ (by linarith : 0 < -t+1)).mp (hh.trans_eq (one_div _).symm)
  refine ⟨Real.one_le_exp ht, ?_, ?_⟩
  · nlinarith [mul_nonneg (Real.exp_pos t).le (sub_nonneg.mpr h)]
  · by_contra! H'
    have := mul_lt_mul_of_pos_right (show 1+2*t < Real.exp t by linarith) (show 0 < -t+1 by linarith)
    nlinarith [mul_nonneg ht (show 0 ≤ 1/2-t by linarith)]

/-- The prime reciprocal sum on a band of bounded logarithmic width, with
a constant independent of the endpoints. -/
theorem reciprocal_prime_band (N : ℕ) (hN : 1 < N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N ∧ Real.log (N:ℝ) ≤ 2*Real.log (p:ℝ)) :
    ∑ p ∈ S, (p:ℝ)⁻¹ ≤ 4 := by
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
  apply le_of_mul_le_mul_left (a := Real.log (N:ℝ)) _ hlog
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, 2*(Real.log p / p) := by
      apply sum_le_sum
      intro p hp
      have hh := mul_le_mul_of_nonneg_right (hS p hp).2.2 (show 0 ≤ (p:ℝ)⁻¹ by positivity)
      convert hh using 1
      ring
    _ = 2*∑ p ∈ S, Real.log p / p := (mul_sum ..).symm
    _ ≤ _ := by linarith [prime_log_div_sum_le N hN.le S (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩)]

/-- The main weighted geometric local factor after Rankin tilting. -/
noncomputable def tiltedFactor (B θ : ℝ) (p : ℕ) :=
  1+B*(p:ℝ)^(θ-1)/(1-(p:ℝ)^(θ-1))

private theorem tilt_local {p : ℕ} (hp : p.Prime) {θ : ℝ} (hθ : 0 ≤ θ)
    (hc : θ * Real.log (p:ℝ) ≤ 1/4) :
    let t := (p:ℝ)^(θ-1)
    0 ≤ t ∧ t ≤ 3/4 ∧ t / (1-t) ≤ 6*(p:ℝ)⁻¹ ∧
      t/(1-t) ≤ ((p:ℝ)-1)⁻¹ + 16*θ*(Real.log p / p) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hθp := tilt_control (mul_nonneg hθ (Real.log_natCast_nonneg p)) hc
  let u := (p:ℝ)^θ
  have he : u = Real.exp (θ * Real.log p) := by dsimp only [u]; rw [Real.rpow_def_of_pos hp0,mul_comm]
  rw [← he] at hθp
  rw [Real.rpow_sub_one hp0.ne']
  change 0 ≤ u / p ∧ u / p ≤ 3/4 ∧ _ ∧ _
  have ht0 : 0 ≤ u/p := div_nonneg (by linarith [hθp.1]) hp0.le
  have ht1 : u/(p:ℝ) ≤ 3/4 := (div_le_iff₀ hp0).mpr (by linarith [hθp.2.1])
  have hrat : (u/(p:ℝ))/(1-u/p) ≤ 6*(p:ℝ)⁻¹ := by
    apply (div_le_iff₀ (by linarith : 0 < 1-u/(p:ℝ))).2
    rw [div_eq_mul_inv]
    have hh := mul_le_mul_of_nonneg_right (show u ≤ 6*(1-u/(p:ℝ)) by linarith [hθp.2.1]) (inv_nonneg.mpr hp0.le)
    convert hh using 1
    ring
  refine ⟨ht0,ht1,hrat,?_⟩
  have hpp : (p:ℝ) - 1 ≠ 0 := by linarith
  have hden : 1 - 1/(p:ℝ) ≥ 1/2 := by
    have hs := (div_le_iff₀ hp0).mpr (by linarith : (1:ℝ) ≤ 1/2*p)
    linarith
  have hmul : (1:ℝ)/8 ≤ (1-u/(p:ℝ))*(1-1/p) := by
    apply le_trans _ (mul_le_mul (by linarith : (1:ℝ)/4 ≤ 1-u/(p:ℝ)) hden (by norm_num) (by linarith))
    norm_num
  have hr : (u/(p:ℝ))/(1-u/p)-((p:ℝ)-1)⁻¹ =
      ((u-1)/p) / ((1-u/p)*(1-1/p)) := by
    field_simp [hp0.ne',hpp,(show (p:ℝ)-u ≠ 0 by linarith [hθp.2.1])]
    ring
  apply sub_le_iff_le_add'.mp
  rw [hr]
  apply (div_le_iff₀ (by linarith)).2
  calc
    _ ≤ (2*θ*(Real.log p / p)) := by
      rw [div_le_iff₀ hp0]
      convert hθp.2.2 using 1
      field_simp
      ring
    _ = (16*θ*(Real.log p / p))* (1/8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)


/-- Two uniform Euler product bounds for the large- and small-smooth-part
Rankin alternatives. The first comparison keeps its sharp logarithmic exponent. -/
theorem tilted_weighted_euler_upper (N : ℕ) (hN : 1 < N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N) {θ B : ℝ} (hθ : 0 ≤ θ) (hB : 0 ≤ B)
    (hθN : θ*Real.log N ≤ 1/4) :
    (∏ p ∈ S, tiltedFactor B θ p) ≤ Real.exp (10*B) * (2*(1+4*Real.log N))^B := by
  let base (p : ℕ) := 1 + B / ((p:ℝ)-1)
  let e (p : ℕ) := 16*B*θ*(Real.log p / p)
  have ht (p) (hp : p ∈ S) := tilt_local (hS p hp).1 hθ
    ((mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (hS p hp).1.pos)
      (by exact_mod_cast (hS p hp).2)) hθ).trans hθN)
  have he0 (p : ℕ) : 0 ≤ e p := by dsimp [e]; positivity
  have hb1 (p) (hp : p ∈ S) : 1 ≤ base p := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hS p hp).1.two_le
    exact le_add_of_nonneg_right (div_nonneg hB (by linarith))
  have hfact (p) (hp : p ∈ S) : tiltedFactor B θ p ≤ base p * Real.exp (e p) := by
    have hlocal := mul_le_mul_of_nonneg_left (ht p hp).2.2.2 hB
    calc
      _ ≤ base p + e p := by dsimp [tiltedFactor,base,e]; convert add_le_add_right hlocal 1 using 1 <;> ring
      _ ≤ base p * (e p + 1) := by nlinarith [(hb1 p hp),mul_le_mul_of_nonneg_right (hb1 p hp) (he0 p)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (zero_le_one.trans (hb1 p hp))
  have hpos (p) (hp : p ∈ S) : 0 ≤ tiltedFactor B θ p := by
    have h0 := (ht p hp).1
    have h1 := (ht p hp).2.1
    dsimp only [tiltedFactor]
    apply add_nonneg zero_le_one
    exact div_nonneg (mul_nonneg hB h0) (by linarith)
  have hg := prod_le_prod hpos hfact
  rw [prod_mul_distrib,← Real.exp_sum] at hg
  have he : ∑ p ∈ S, e p ≤ 8*B := by
    dsimp only [e]
    rw [← mul_sum]
    have hh := mul_le_mul_of_nonneg_left (prime_log_div_sum_le N hN.le S hS)
      (show 0 ≤ 16*B*θ by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hθN hB]
  have hh := mul_le_mul (weighted_euler_upper hB N hN S hS) (Real.exp_le_exp.mpr he)
    (Real.exp_pos _).le (by positivity)
  apply hg.trans (hh.trans_eq ?_)
  calc _ = (Real.exp (2*B)*Real.exp (8*B)) * (2*(1+4*Real.log N))^B := by ring
       _ = _ := by rw [← Real.exp_add]; ring_nf

theorem tilted_band_upper (N : ℕ) (hN : 1 < N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N ∧ Real.log (N:ℝ) ≤ 2 * Real.log (p:ℝ))
    {θ : ℝ} (hθ : 0 ≤ θ) (hθN : θ * Real.log N ≤ 1/4) :
    (∏ p ∈ S, (1-(p:ℝ)^(θ-1))⁻¹) ≤ Real.exp 24 := by
  have ht (p) (hp : p ∈ S) := tilt_local (hS p hp).1 hθ
    ((mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (hS p hp).1.pos)
      (by exact_mod_cast (hS p hp).2.1)) hθ).trans hθN)
  have hpos (p) (hp : p ∈ S) : 0 < 1-(p:ℝ)^(θ-1) := by linarith [(ht p hp).2.1]
  have hl (p) (hp : p ∈ S) : Real.log (1-(p:ℝ)^(θ-1))⁻¹ ≤ 6*(p:ℝ)⁻¹ := by
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr (hpos p hp))
    refine hh.trans (le_trans (le_of_eq ?_) (ht p hp).2.2.1)
    field_simp [(hpos p hp).ne']
  apply (Real.log_le_iff_le_exp (prod_pos fun p hp => inv_pos.mpr (hpos p hp))).mp
  rw [Real.log_prod _ _ (fun p hp => (inv_pos.mpr (hpos p hp)).ne')]
  apply (sum_le_sum hl).trans
  rw [← mul_sum]
  linarith [reciprocal_prime_band N hN S hS]


/-- The finitely many inactive primes have weight 1 instead of 1/k. -/
theorem tilted_active_real_upper (k : ℕ) (hk : 1 ≤ k) (Z : ℝ) (hZ : 1 ≤ Z)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ Z) {θ : ℝ}
    (hθ : 0 ≤ θ) (hc : θ*Real.log Z ≤ 1/4) :
    (∏ p ∈ S, tiltedFactor (if k ≤ p then (k:ℝ)⁻¹ else 1) θ p) ≤
      4^k * Real.exp (10*(k:ℝ)⁻¹) * (2*(1+4*Real.log Z))^((k:ℝ)⁻¹) := by
  classical
  let B := (k:ℝ)⁻¹
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let N := ⌊Z⌋₊
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ
  have hn : (N:ℝ) ≤ Z := Nat.floor_le hZ0
  have hsn (p) (hp : p ∈ S) : p.Prime ∧ p ≤ N := ⟨(hS p hp).1,Nat.le_floor (hS p hp).2⟩
  have hn1 : 1 ≤ N := Nat.le_floor (by simpa using hZ)
  have hlog : Real.log N ≤ Real.log Z := Real.log_le_log (by exact_mod_cast hn1) hn
  have hm : (∏ p ∈ S, tiltedFactor B θ p) ≤ Real.exp (10*B) * (2*(1+4*Real.log Z))^B := by
    by_cases hN : 1 < N
    · refine (tilted_weighted_euler_upper N hN S hsn hθ hB ((mul_le_mul_of_nonneg_left hlog hθ).trans hc)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Real.rpow_le_rpow (by positivity) (by linarith) hB
    · have hempty : S = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by intro p hp; have := (hsn p hp).1.two_le; have := (hsn p hp).2; omega)
      rw [hempty,prod_empty]
      have h1 : 1 ≤ 2*(1+4*Real.log Z) := by linarith [Real.log_nonneg hZ]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (Real.one_le_rpow h1 hB)
  have ht (p) (hp : p ∈ S) := tilt_local (hS p hp).1 hθ
    ((mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (hS p hp).1.pos) (hS p hp).2) hθ).trans hc)
  have hf (p) (hp : p ∈ S) (b : ℝ) (hb : 0 ≤ b) : 1 ≤ tiltedFactor b θ p := by
    apply le_add_of_nonneg_right
    exact div_nonneg (mul_nonneg hb (ht p hp).1) (by linarith [(ht p hp).2.1])
  let f (p : ℕ) : ℝ := if p<k then 4 else 1
  have hh (p) (hp : p ∈ S) : tiltedFactor (if k ≤ p then B else 1) θ p ≤ f p * tiltedFactor B θ p := by
    by_cases hk' : k ≤ p
    · simp [hk',f,not_lt.mpr hk']
    · simp only [if_neg hk',f,if_pos (lt_of_not_ge hk')]
      have h1 : tiltedFactor 1 θ p ≤ 4 := by
        dsimp only [tiltedFactor]; rw [one_mul]
        have he := (ht p hp).2.1
        have hz : 0 < 1-(p:ℝ)^(θ-1) := by linarith
        linarith [(div_le_iff₀ hz).mpr (by linarith : (p:ℝ)^(θ-1) ≤ 3*(1-(p:ℝ)^(θ-1)))]
      linarith [hf p hp B hB]
  have hprod := prod_le_prod (fun p hp => zero_le_one.trans (hf p hp _ (by split_ifs <;> positivity))) hh
  rw [prod_mul_distrib] at hprod
  have hfprod : ∏ p ∈ S, f p ≤ (4:ℝ)^k := by
    dsimp only [f]
    rw [prod_ite,prod_const,prod_const_one,mul_one]
    apply pow_le_pow_right₀ (by norm_num)
    apply (card_le_card (t := range k) _).trans_eq (card_range _)
    exact fun p hp => mem_range.mpr (mem_filter.mp hp).2
  exact hprod.trans ((mul_le_mul hfprod hm (prod_nonneg fun p hp => zero_le_one.trans (hf p hp B hB))
    (by positivity)).trans_eq (mul_assoc _ _ _).symm)

theorem tilted_real_band_upper (Z z : ℝ) (hz : 1 ≤ z) (hwidth : Real.log Z ≤ 2*Real.log z)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ z < (p:ℝ) ∧ (p:ℝ) ≤ Z)
    {θ : ℝ} (hθ : 0 ≤ θ) (hc : θ*Real.log Z ≤ 1/4) :
    (∏ p ∈ S, (1-(p:ℝ)^(θ-1))⁻¹) ≤ Real.exp 24 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · rw [prod_empty]; exact Real.one_le_exp (by norm_num)
  · let N := ⌊Z⌋₊
    have hn : 1 < N := (hS p hp).1.one_lt.trans_le (Nat.le_floor (hS p hp).2.2)
    have hlog : Real.log N ≤ Real.log Z := Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
      (Nat.floor_le (by linarith [(hS p hp).2.1,(hS p hp).2.2]))
    apply tilted_band_upper N hn _ _ hθ ((mul_le_mul_of_nonneg_left hlog hθ).trans hc)
    intro t ht
    have hlogz := Real.log_le_log (lt_of_lt_of_le zero_lt_one hz) (hS t ht).2.1.le
    exact ⟨(hS t ht).1,Nat.le_floor (hS t ht).2.2,by linarith⟩


private theorem local_geometric_sum (E : Finset ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (ht' : t < 1) :
    (∑ e ∈ E, if e=0 then 1 else a*t^e) ≤ 1 + a*t/(1-t) := by
  let g (e : ℕ) : ℝ := if e=0 then 1 else a*t^e
  have he (n : ℕ) : g (n+1) = (a*t)*t^n := by simp [g,pow_succ]; ring
  have hsum := (summable_geometric_of_lt_one ht ht').mul_left (a*t)
  have hg : Summable g := (summable_nat_add_iff 1).mp (hsum.congr fun n => (he n).symm)
  apply (hg.sum_le_tsum E (fun e _ => by dsimp [g]; split_ifs <;> positivity)).trans_eq
  rw [hg.tsum_eq_zero_add]
  simp only [he,tsum_mul_left,tsum_geometric_of_lt_one ht ht']
  simp [g,div_eq_mul_inv]

/-- A finite nonnegative sum over arbitrary positive smooth integers is
bounded by the geometric Euler product, with the weight b(p) once per
distinct prime. No multiplicative mean-value theorem or formal Dirichlet
series assumption is used. -/
theorem smooth_sum_le_tilted_product (D S : Finset ℕ) (b : ℕ → ℝ) (θ : ℝ)
    (hb : ∀ p ∈ S, 0 ≤ b p) (hd : ∀ n ∈ D, 0 < n ∧ n.primeFactors ⊆ S)
    (ht : ∀ p ∈ S, (p:ℝ)^(θ-1) < 1) :
    (∑ n ∈ D, (∏ p ∈ n.primeFactors, b p) * (n:ℝ)^(θ-1)) ≤
      ∏ p ∈ S, tiltedFactor (b p) θ p := by
  classical
  let f (n : ℕ) (p : ↥S) : ℕ := n.factorization p.val
  let E (p : ↥S) : Finset ℕ := D.image fun n => f n p
  let F (p : ℕ) (e : ℕ) := if e = 0 then 1 else b p * ((p:ℝ)^(θ-1))^e
  have hg {p e : ℕ} (hp : p ∈ S) : 0 ≤ F p e := by
    dsimp only [F]; split_ifs
    · norm_num
    · exact mul_nonneg (hb p hp) (by positivity)
  have hinj : Set.InjOn f ↑D := by
    intro n hn m hm he
    have heq : n.factorization = m.factorization := by
      ext p
      by_cases hp : p ∈ S
      · exact congrFun he ⟨p,hp⟩
      · have hn' : p ∉ n.factorization.support := fun h => hp ((hd n hn).2 h)
        have hm' : p ∉ m.factorization.support := fun h => hp ((hd m hm).2 h)
        simp only [Finsupp.not_mem_support_iff.mp hn', Finsupp.not_mem_support_iff.mp hm']
    calc n = n.factorization.prod (fun p e => p^e) := (Nat.factorization_prod_pow_eq_self (hd n hn).1.ne').symm
         _ = m.factorization.prod (fun p e => p^e) := congrArg (fun v : ℕ →₀ ℕ => v.prod (fun p e => p^e)) heq
         _ = m := Nat.factorization_prod_pow_eq_self (hd m hm).1.ne'
  have val (n) (hn : n ∈ D) :
      (∏ p ∈ n.primeFactors, b p) * (n:ℝ)^(θ-1) = ∏ p : ↥S, F p.val (f n p) := by
    change _ = ∏ p : ↥S, F p.val (n.factorization p.val)
    rw [Finset.prod_coe_sort S (fun p => F p (n.factorization p))]
    have hr := Nat.factorization_prod_pow_eq_self (hd n hn).1.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hr
    have hR : (n:ℝ)^(θ-1) = ∏ p ∈ n.primeFactors, ((p:ℝ)^(θ-1))^(n.factorization p) := by
      conv_lhs => rw [← hr]
      simp only [Nat.cast_prod,Nat.cast_pow]
      rw [← Real.finset_prod_rpow n.primeFactors (fun p : ℕ => (p:ℝ)^n.factorization p) (fun p _ => pow_nonneg (Nat.cast_nonneg p) _) (θ-1)]
      exact prod_congr rfl fun p _ => (Real.rpow_pow_comm (by positivity : 0 ≤ (p:ℝ)) _ _).symm
    rw [hR,← prod_mul_distrib]
    refine (prod_congr rfl (g := fun p => F p (n.factorization p)) (fun p hp => ?_)).trans
      (prod_subset (hd n hn).2 (fun p _ hp => ?_))
    · exact (if_neg (Finsupp.mem_support_iff.mp hp)).symm
    · have heq : n.factorization p = 0 := Finsupp.not_mem_support_iff.mp hp
      simp [F,heq]
  let π := Fintype.piFinset E
  have hsub : D.image f ⊆ π := by
    intro v hv
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
    exact Fintype.mem_piFinset.mpr (fun p => mem_image.mpr ⟨n,hn,rfl⟩)
  calc
    _ = ∑ v ∈ D.image f, ∏ p : ↥S, F p.val (v p) := by
      rw [sum_image (fun a ha b hb he => hinj ha hb he)]; exact sum_congr rfl val
    _ ≤ ∑ v ∈ π, ∏ p : ↥S, F p.val (v p) :=
      sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => prod_nonneg fun p _ => hg p.property
    _ = ∏ p : ↥S, ∑ e ∈ E p, F p.val e := (prod_univ_sum E (fun p e => F p.val e)).symm
    _ ≤ ∏ p : ↥S, tiltedFactor (b p.val) θ p.val := by
      apply prod_le_prod (fun p _ => sum_nonneg fun e _ => hg p.property)
      exact fun p _ => local_geometric_sum (E p) (hb _ p.property) (by positivity) (ht _ p.property)
    _ = _ := Finset.prod_coe_sort S (fun p : ℕ => tiltedFactor (b p) θ p)


noncomputable def smoothEulerConstant (k : ℕ) : ℝ :=
  4^k * Real.exp (10*(k:ℝ)⁻¹) * (8+4/Real.log 2)^((k:ℝ)⁻¹)

private theorem cutoff_log {z θ : ℝ} (hz : Real.sqrt 2 ≤ z)
    (hh : θ ≤ 1/(10*Real.log (z^2))) :
    1 < z ∧ Real.log 2 / 2 ≤ Real.log z ∧ θ*Real.log z ≤ 1/4 ∧ θ*Real.log (z^2) ≤ 1/4 := by
  have hz' : 1 < z := (show (1:ℝ) < Real.sqrt 2 by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]).trans_le hz
  have hz0 := zero_lt_one.trans hz'
  have hl := Real.log_le_log (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) hz
  rw [Real.log_sqrt (by norm_num : (0:ℝ)≤2)] at hl
  rw [Real.log_pow] at hh ⊢
  have hlog := Real.log_pos hz'
  have he := (le_div_iff₀ (by positivity)).mp hh
  norm_num at he ⊢
  refine ⟨hz',hl,?_,?_⟩ <;> nlinarith

/-- The exact upper smooth harmonic sum for every finite collection of
positive z-smooth moduli and the entire range of Rankin parameters. -/
theorem smooth_tilted_sum_upper (k : ℕ) (hk : 1 ≤ k) (D : Finset ℕ) {z θ : ℝ}
    (hz : Real.sqrt 2 ≤ z) (hθ : 0 ≤ θ) (hθz : θ ≤ 1/(10*Real.log (z^2)))
    (hd : ∀ n ∈ D, 0 < n ∧ ∀ p ∈ n.primeFactors, (p:ℝ) ≤ z) :
    (∑ n ∈ D, ((1 / (k:ℝ)^(n.primeFactors.filter (k ≤ ·)).card) / n) * (n:ℝ)^θ) ≤
      smoothEulerConstant k * (Real.log z)^((k:ℝ)⁻¹) := by
  classical
  obtain ⟨hz1,hlog,hc,_⟩ := cutoff_log hz hθz
  let S := (Icc 2 ⌊z⌋₊).filter Nat.Prime
  let b (p : ℕ) : ℝ := if k ≤ p then (k:ℝ)⁻¹ else 1
  have hset (p) (hp : p ∈ S) : p.Prime ∧ (p:ℝ) ≤ z :=
    ⟨(mem_filter.mp hp).2,(Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp (mem_filter.mp hp).1).2⟩
  have hsub (n) (hn : n ∈ D) : 0 < n ∧ n.primeFactors ⊆ S := ⟨(hd n hn).1,fun p hp =>
    mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,Nat.le_floor ((hd n hn).2 p hp)⟩,
      Nat.prime_of_mem_primeFactors hp⟩⟩
  have hsmall (p) (hp : p ∈ S) : (p:ℝ)^(θ-1) < 1 := by
    have hh := tilt_local (hset p hp).1 hθ ((mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (hset p hp).1.pos) (hset p hp).2) hθ).trans hc)
    linarith [hh.2.1]
  have hs := (smooth_sum_le_tilted_product D S b θ (fun p _ => by dsimp [b]; split_ifs <;> positivity) hsub hsmall).trans
    (tilted_active_real_upper k hk z hz1.le S hset hθ hc)
  have hterm (n) (hn : n ∈ D) : ((1 / (k:ℝ)^(n.primeFactors.filter (k ≤ ·)).card) / n) * (n:ℝ)^θ =
      (∏ p ∈ n.primeFactors, b p) * (n:ℝ)^(θ-1) := by
    dsimp only [b]
    rw [prod_ite,prod_const,prod_const_one,mul_one,inv_pow,Real.rpow_sub_one (by exact_mod_cast (hd n hn).1.ne')]
    ring
  rw [sum_congr rfl hterm]
  apply hs.trans
  have hcst : 2*(1+4*Real.log z) ≤ (8+4/Real.log 2)*Real.log z := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have he : (2:ℝ) ≤ (4*Real.log z)/Real.log 2 := (le_div_iff₀ hlog2).mpr (by linarith)
    have hh : 2 ≤ 4/Real.log 2 * Real.log z := by convert he using 1; ring
    linarith
  have hzpow := Real.rpow_le_rpow (by linarith [Real.log_nonneg hz1.le]) hcst (by positivity : 0 ≤ (k:ℝ)⁻¹)
  rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ 8+4/Real.log 2) (Real.log_nonneg hz1.le)] at hzpow
  exact (mul_le_mul_of_nonneg_left hzpow (by positivity)).trans_eq (mul_assoc _ _ _).symm

/-- Uniform tilted harmonic sum of candidate band divisors. -/
theorem band_tilted_sum_upper (D : Finset ℕ) {z θ : ℝ} (hz : Real.sqrt 2 ≤ z)
    (hθ : 0 ≤ θ) (hθz : θ ≤ 1/(10*Real.log (z^2)))
    (hd : ∀ d ∈ D, 0 < d ∧ ∀ p ∈ d.primeFactors, z < (p:ℝ) ∧ (p:ℝ) ≤ z^2) :
    (∑ d ∈ D, (d:ℝ)⁻¹ * (d:ℝ)^θ) ≤ Real.exp 24 := by
  classical
  obtain ⟨hz1,_,_,hc⟩ := cutoff_log hz hθz
  let S := ((Icc 2 ⌊z^2⌋₊).filter Nat.Prime).filter (fun p : ℕ => z < (p:ℝ))
  have hset (p) (hp : p ∈ S) : p.Prime ∧ z < (p:ℝ) ∧ (p:ℝ) ≤ z^2 :=
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2,
      (Nat.le_floor_iff (sq_nonneg z)).mp (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2⟩
  have hsub (d) (hd' : d ∈ D) : 0 < d ∧ d.primeFactors ⊆ S := ⟨(hd d hd').1, fun p hp => mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,Nat.le_floor ((hd d hd').2 p hp).2⟩,
      Nat.prime_of_mem_primeFactors hp⟩,((hd d hd').2 p hp).1⟩⟩
  have ht (p) (hp : p ∈ S) : (p:ℝ)^(θ-1) < 1 := by
    have hh := tilt_local (hset p hp).1 hθ ((mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (hset p hp).1.pos) (hset p hp).2.2) hθ).trans hc)
    linarith [hh.2.1]
  have he := smooth_sum_le_tilted_product D S (fun _ => 1) θ (fun _ _ => zero_le_one) hsub ht
  have he' := tilted_real_band_upper (z^2) z hz1.le (by rw [Real.log_pow]; norm_num) S hset hθ hc
  have hfac (p) (hp : p ∈ S) : tiltedFactor 1 θ p = (1-(p:ℝ)^(θ-1))⁻¹ := by
    dsimp [tiltedFactor]
    field_simp [(sub_pos.mpr (ht p hp)).ne']
  have hterm (d) (h : d ∈ D) : (d:ℝ)⁻¹ * (d:ℝ)^θ = (d:ℝ)^(θ-1) := by
    rw [Real.rpow_sub_one (by exact_mod_cast (hd d h).1.ne')]; ring
  simp only [prod_const_one,one_mul] at he
  rw [sum_congr rfl hterm]
  exact (he.trans_eq (prod_congr rfl hfac)).trans he'

end Erdos394.ArithmeticMean
#print axioms Erdos394.ArithmeticMean.reciprocal_prime_band
#print axioms Erdos394.ArithmeticMean.tilted_weighted_euler_upper
#print axioms Erdos394.ArithmeticMean.tilted_band_upper
#print axioms Erdos394.ArithmeticMean.tilted_active_real_upper
#print axioms Erdos394.ArithmeticMean.tilted_real_band_upper
#print axioms Erdos394.ArithmeticMean.smooth_sum_le_tilted_product
#print axioms Erdos394.ArithmeticMean.smooth_tilted_sum_upper
#print axioms Erdos394.ArithmeticMean.band_tilted_sum_upper

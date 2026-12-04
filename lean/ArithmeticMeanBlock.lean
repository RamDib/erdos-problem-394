import SelbergNormalizer
import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset
namespace Erdos394.ArithmeticMean

/-- A finite first-Mertens upper bound, with no asymptotic prime-counting input. -/
theorem prime_log_div_sum_le (N : ℕ) (hN : 0 < N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N) :
    ∑ p ∈ S, Real.log p / p ≤ 2 * Real.log N := by
  have hF : ∀ p ∈ S, N / p ≤ (N.factorial).factorization p := by
    intro p h
    have hp := (hS p h).1
    apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne').mp
    apply (hp.pow_dvd_factorial_iff (b := Nat.log p N + 2) (by omega)).mpr
    simpa only [pow_one] using (single_le_sum (s := Ico 1 (Nat.log p N + 2))
      (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl,by omega⟩))
  have hT := Nat.factorial_pos N
  have hsub : S ⊆ (N.factorial).factorization.support := by
    intro p hp
    apply Finsupp.mem_support_iff.mpr
    exact (lt_of_lt_of_le (Nat.div_pos (hS p hp).2 (hS p hp).1.pos) (hF p hp)).ne'
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ =>
    ((N.factorial).factorization p : ℝ) * Real.log p) hsub
      (fun p _ _ => mul_nonneg (by positivity) (Real.log_natCast_nonneg p))
  have hlog : (∑ p ∈ S, ((N.factorial).factorization p : ℝ) * Real.log p) ≤ Real.log (N.factorial) := by
    rw [Real.log_nat_eq_sum_factorization]
    exact hh
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  apply le_of_mul_le_mul_left (a := (N : ℝ)) _ hN'
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, 2 * (((N.factorial).factorization p : ℝ) * Real.log p) := by
      apply sum_le_sum
      intro p hp
      have hpos := (hS p hp).1.pos
      have hp' : (0:ℝ) < p := by exact_mod_cast hpos
      have hq := Nat.div_pos (hS p hp).2 hpos
      have hfloor : N ≤ 2 * (N / p) * p := by
        have hh' := Nat.lt_mul_div_succ N hpos
        have hl : N / p + 1 ≤ 2 * (N / p) := by omega
        exact hh'.le.trans ((Nat.mul_le_mul_left p hl).trans_eq (Nat.mul_comm _ _))
      have hfrac : (N : ℝ) / p ≤ 2 * (N.factorial.factorization p : ℝ) := by
        apply (div_le_iff₀ hp').2
        exact_mod_cast hfloor.trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (hF p hp)))
      convert mul_le_mul_of_nonneg_right hfrac (Real.log_natCast_nonneg p) using 1 <;> ring
    _ = 2 * ∑ p ∈ S, ((N.factorial).factorization p : ℝ) * Real.log p := (mul_sum ..).symm
    _ ≤ 2 * Real.log (N.factorial : ℕ) := by linarith
    _ ≤ _ := by
      have hm := Real.log_le_log (show (0:ℝ) < N.factorial by exact_mod_cast hT)
        (show (N.factorial : ℝ) ≤ (N : ℝ)^N by exact_mod_cast Nat.factorial_le_pow N)
      rw [Real.log_pow] at hm
      linarith


/-- The log-moment under the product of independent squarefree choices. -/
theorem euler_subset_moment {ι : Type*} (S : Finset ι) (w c : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∑ T ∈ S.powerset, (∏ i ∈ T, w i) * (∑ i ∈ T, c i) =
      (∏ i ∈ S, (1+w i)) * (∑ i ∈ S, w i * c i / (1+w i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hm : ∀ j ∈ S, 0 ≤ w j := fun j hj => hw j (mem_insert_of_mem hj)
    have hwi := hw i (mem_insert_self _ _)
    have hn : 1+w i ≠ 0 := by linarith
    rw [sum_powerset_insert hi, prod_insert hi, sum_insert hi]
    have he : ∀ T ∈ S.powerset, (∏ j ∈ insert i T, w j) * (∑ j ∈ insert i T, c j) =
        w i * c i * (∏ j ∈ T, w j) + w i * ((∏ j ∈ T, w j) * ∑ j ∈ T, c j) := by
      intro T hT
      have hh : i ∉ T := fun hh => hi (mem_powerset.mp hT hh)
      rw [prod_insert hh, sum_insert hh]
      ring
    rw [sum_congr rfl he,sum_add_distrib,← mul_sum,← mul_sum,← prod_one_add,ih hm]
    field_simp
    ring

/-- Positive squarefree weights retain at least half their mass on the
subsets whose additive cost is at most twice its mean bound. -/
theorem euler_subset_truncate {ι : Type*} (S : Finset ι) (w c : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hc : ∀ i ∈ S, 0 ≤ c i)
    {A : ℝ} (hA : 0 < A) (hmean : ∑ i ∈ S, w i * c i / (1+w i) ≤ A) :
    (∏ i ∈ S, (1+w i)) ≤
      2 * ∑ T ∈ S.powerset.filter (fun T => ∑ i ∈ T, c i ≤ 2*A), ∏ i ∈ T, w i := by
  classical
  let weight (T : Finset ι) := ∏ i ∈ T, w i
  let cost (T : Finset ι) := ∑ i ∈ T, c i
  have hwT {T} (h : T ∈ S.powerset) : 0 ≤ weight T := prod_nonneg fun i hi => hw i (mem_powerset.mp h hi)
  have hcT {T} (h : T ∈ S.powerset) : 0 ≤ cost T := sum_nonneg fun i hi => hc i (mem_powerset.mp h hi)
  have h: ∑ T ∈ S.powerset.filter (fun T => ¬ cost T ≤ 2*A), (2*A) * weight T ≤
      ∑ T ∈ S.powerset, weight T * cost T := by
    refine (sum_le_sum (g := fun T => weight T * cost T) fun T hT => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T hT _ => mul_nonneg (hwT hT) (hcT hT))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge (mem_filter.mp hT).2) (hwT (mem_filter.mp hT).1)
  have hm := (euler_subset_moment S w c hw).le.trans (mul_le_mul_of_nonneg_left hmean
    (prod_nonneg fun i hi => by linarith [hw i hi]))
  change ∑ T ∈ S.powerset, weight T * cost T ≤ _ at hm
  rw [← mul_sum] at h
  have hsplit := sum_filter_add_sum_filter_not S.powerset (fun T => cost T ≤ 2*A) weight
  change _ = ∑ T ∈ S.powerset, ∏ i ∈ T, w i at hsplit
  rw [← prod_one_add] at hsplit
  change _ ≤ 2 * ∑ T ∈ S.powerset.filter (fun T => cost T ≤ 2*A), weight T
  nlinarith only [h.trans hm,hsplit,hA, mul_pos hA (show 0 < (1 : ℝ) by norm_num)]

/-- Mertens' product upper bound in its positive squarefree form. The
proof truncates the actual Euler expansion at N^4, then uses harmonic sums. -/
theorem squarefree_euler_upper (N : ℕ) (hN : 1 < N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N) :
    (∏ p ∈ S, (1+(p:ℝ)⁻¹)) ≤ 2 * (1+4*Real.log N) := by
  classical
  let P (T : Finset ℕ) := ∏ p ∈ T, p
  let good := S.powerset.filter (fun T : Finset ℕ => ∑ p ∈ T, Real.log p ≤ 2*(2*Real.log N))
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hlog := Real.log_pos hN'
  have mean : ∑ p ∈ S, (p:ℝ)⁻¹ * Real.log p / (1+(p:ℝ)⁻¹) ≤ 2*Real.log N := by
    apply le_trans _ (prime_log_div_sum_le N (by omega) S hS)
    apply sum_le_sum
    intro p hp
    rw [div_eq_mul_inv (Real.log _),mul_comm (Real.log _)]
    exact div_le_self (mul_nonneg (by positivity) (Real.log_natCast_nonneg p)) (by simpa only [le_add_iff_nonneg_right] using (show 0 ≤ (p:ℝ)⁻¹ by positivity))
  have hfirst := euler_subset_truncate S (fun p : ℕ => (p:ℝ)⁻¹) (fun p => Real.log p)
    (fun _ _ => by positivity) (fun p _ => Real.log_natCast_nonneg p)
    (by positivity : 0 < 2 * Real.log N) mean
  refine hfirst.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  change ∑ T ∈ good, ∏ p ∈ T, (p:ℝ)⁻¹ ≤ _
  have hprime {T : Finset ℕ} (ht : T ∈ good) : ∀ p ∈ T, p.Prime :=
    fun p hp => (hS p (mem_powerset.mp (mem_filter.mp ht).1 hp)).1
  have hsub : good.image P ⊆ Icc 1 (N^4) := by
    intro x hx
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hx
    have hpos : 0 < P T := prod_pos fun p hp => (hprime hT p hp).pos
    refine mem_Icc.mpr ⟨hpos,?_⟩
    have he : Real.log (P T) = ∑ p ∈ T, Real.log p := by
      simp only [P, Nat.cast_prod, Real.log_prod _ _ fun p hp => (Nat.cast_ne_zero.mpr (hprime hT p hp).ne_zero)]
    have hlg := (mem_filter.mp hT).2
    change ∑ p ∈ T, Real.log p ≤ 2 * (2*Real.log N) at hlg
    have hlogpow := Real.log_pow (N:ℝ) 4
    have : Real.log (P T) ≤ Real.log ((N:ℝ)^4) := by rw [he,hlogpow]; norm_num; linarith
    exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hpos) (by positivity)).mp this
  have hinj : Set.InjOn P ↑good := by
    intro T ht U hu hh
    calc T = (P T).primeFactors := (Nat.primeFactors_prod (hprime ht)).symm
         _ = (P U).primeFactors := congrArg Nat.primeFactors hh
         _ = U := Nat.primeFactors_prod (hprime hu)
  calc
    _ = ∑ n ∈ good.image P, (n:ℝ)⁻¹ := by
      rw [sum_image (fun a ha b hb he => hinj ha hb he)]
      simp only [P,Nat.cast_prod,prod_inv_distrib]
    _ ≤ ∑ n ∈ Icc 1 (N^4), (n:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (harmonic (N^4) : ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ _ := by
      have hf := harmonic_le_one_add_log (N^4)
      have he : ((N ^ 4 : ℕ) : ℝ) = (N : ℝ)^4 := by norm_cast
      rw [he,Real.log_pow] at hf
      exact hf


/-- A summable error majorant, including small primes. -/
noncomputable def correction (p : ℕ) : ℝ := ((p:ℝ)-1)⁻¹ - (p:ℝ)⁻¹

private theorem correction_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ correction p := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp
  exact sub_nonneg.mpr (inv_anti₀ (by linarith) (by linarith))

theorem sum_correction_le_one (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 2 N) :
    ∑ p ∈ S, correction p ≤ 1 := by
  apply (sum_le_sum_of_subset_of_nonneg hS fun _ hp _ => correction_nonneg (mem_Icc.mp hp).1).trans
  clear hS
  cases N with
  | zero => simp
  | succ N =>
    suffices he : ∑ p ∈ Icc 2 (N+1), correction p = 1-((N+1:ℕ):ℝ)⁻¹ from
      he.le.trans (sub_le_self _ (by positivity))
    induction N with
    | zero => simp
    | succ N ih =>
      have hset : Icc 2 (N+1+1) = insert (N+1+1) (Icc 2 (N+1)) := by
        ext n; simp only [mem_Icc,mem_insert]; omega
      rw [hset,sum_insert (by simp [mem_Icc]),ih]
      simp only [correction,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      ring

/-- A weighted Mertens upper bound for the exact local factors appearing in
the upper estimate, without a prime number theorem or analytic axioms. -/
theorem weighted_euler_upper {B : ℝ} (hB : 0 ≤ B) (N : ℕ) (hN : 1 < N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N) :
    (∏ p ∈ S, (1+B/((p:ℝ)-1))) ≤
      Real.exp (2*B) * (2 * (1+4*Real.log N))^B := by
  let A (p : ℕ) := 1+B/((p:ℝ)-1)
  let V (p : ℕ) := 1+(p:ℝ)⁻¹
  have hA {p} (hp : p ∈ S) : 0 < A p := by
    have hh : (2:ℝ) ≤ p := by exact_mod_cast (hS p hp).1.two_le
    dsimp [A]; exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hB (by linarith))
  have hV (p : ℕ) : 0 < V p := by dsimp [V]; positivity
  have hloc (p) (hp : p ∈ S) : Real.log (A p) ≤ B * Real.log (V p) + 2*B*correction p := by
    have hh : (2:ℝ) ≤ p := by exact_mod_cast (hS p hp).1.two_le
    have hp0 : (0:ℝ) < p := by linarith
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    have h₁ := Real.log_le_sub_one_of_pos (hA hp)
    have h₂ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (hV p)) hB
    apply h₁.trans
    apply le_trans _ (add_le_add_right h₂ _)
    dsimp [V,A,correction]
    have he : B*(1-(1+(p:ℝ)⁻¹)⁻¹) + 2*B*(((p:ℝ)-1)⁻¹-(p:ℝ)⁻¹) - (1+B/((p:ℝ)-1)-1)
        = 2*B / (((p:ℝ)-1)*p*(p+1)) := by
      field_simp [hp0.ne',hp1.ne',(show (p:ℝ)+1 ≠ 0 by positivity)]
      ring
    linarith [div_nonneg (show 0 ≤ 2*B by positivity) (show 0 ≤ ((p:ℝ)-1)*p*(p+1) by positivity)]
  have hsum := sum_le_sum hloc
  rw [sum_add_distrib,← mul_sum,← mul_sum,← Real.log_prod _ _ (fun p hp => (hA hp).ne'),
    ← Real.log_prod _ _ (fun p _ => (hV p).ne')] at hsum
  have hc := sum_correction_le_one N S fun p hp => mem_Icc.mpr ⟨(hS p hp).1.two_le,(hS p hp).2⟩
  have hm := squarefree_euler_upper N hN S hS
  have hL : Real.log (∏ p ∈ S, V p) ≤ Real.log (2*(1+4*Real.log N)) :=
    Real.log_le_log (prod_pos fun p _ => hV p) hm
  have hn : 0 < 2*(1+4*Real.log (N:ℝ)) := by positivity
  apply (Real.log_le_log_iff (prod_pos fun p hp => hA hp) (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hn _))).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hn _).ne', Real.log_exp,Real.log_rpow hn]
  nlinarith [mul_le_mul_of_nonneg_left hL hB,mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*B by positivity)]


/-- Elementary lower Mertens inequality via the coprime harmonic bound at
the primorial. Every integer in [2,N] shares a prime with this primorial. -/
theorem mertens_primorial_lower (N : ℕ) (hN : 1 ≤ N) :
    Real.log ((N:ℝ)+1) ≤ ∏ p ∈ (Icc 2 N).filter Nat.Prime, (1-(p:ℝ)⁻¹)⁻¹ := by
  classical
  let S := (Icc 2 N).filter Nat.Prime
  let M := ∏ p ∈ S, p
  have hps {p} (h : p ∈ S) := (mem_filter.mp h).2
  have hM : 0 < M := prod_pos fun p hp => (hps hp).pos
  have hco : (Icc 1 N).filter (fun n => M.Coprime n) = {1} := by
    ext n
    simp only [mem_filter,mem_Icc,mem_singleton]
    constructor
    · rintro ⟨⟨hn,hn'⟩,hc⟩
      by_contra hne
      have hp := Nat.minFac_prime hne
      have hmem : n.minFac ∈ S :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,(Nat.minFac_le hn).trans hn'⟩,hp⟩
      exact (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left (dvd_prod_of_mem id hmem))) (Nat.minFac_dvd n)
    · rintro rfl
      exact ⟨⟨by decide,hN⟩,Nat.coprime_one_right _⟩
  have hφ := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors M)
  push_cast at hφ
  have hf : M.primeFactors = S := Nat.primeFactors_prod fun _ hp => hps hp
  rw [hf] at hφ
  have hh := Selberg.Progressions.totient_mul_log_le_coprimeHarmonic M N ((N:ℝ)+1) hM (by positivity) le_rfl
  rw [Selberg.Progressions.coprimeHarmonic,hco,sum_singleton,Nat.cast_one,inv_one,hφ,mul_div_cancel_left₀ _ (by exact_mod_cast hM.ne')] at hh
  have hpos : 0 < ∏ p ∈ S, (1-(p:ℝ)⁻¹) := prod_pos fun p hp => by
    have hl : (1:ℝ) < p := by exact_mod_cast (hps hp).one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hl)
  rw [prod_inv_distrib]
  rw [← one_div]
  exact (le_div_iff₀ hpos).2 (by simpa only [mul_comm] using hh)


/-- The lower-bound local weights retain the Mertens exponent for 0 ≤ B ≤ 1. -/
theorem weighted_euler_lower (N : ℕ) (hN : 1 ≤ N) {B : ℝ} (hB : 0 ≤ B) (hB1 : B ≤ 1) :
    (Real.log ((N:ℝ)+1))^B ≤ Real.exp (3*B) *
      ∏ p ∈ (Icc 2 N).filter Nat.Prime, (1+B*(1-(p:ℝ)⁻¹)/p) := by
  classical
  let S := (Icc 2 N).filter Nat.Prime
  let M (p : ℕ) := (1-(p:ℝ)⁻¹)⁻¹
  let x (p : ℕ) := B*(1-(p:ℝ)⁻¹)/p
  have hp2 {p : ℕ} (hp : p ∈ S) : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have hMp {p} (hp : p ∈ S) : 0 < M p := by
    exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [hp2 hp])))
  have hx {p} (hp : p ∈ S) : 0 ≤ x p := by
    apply div_nonneg (mul_nonneg hB _) (by positivity)
    exact sub_nonneg.mpr (inv_lt_one_of_one_lt₀ (by linarith [hp2 hp])).le
  have hxp {p} (hp : p ∈ S) : 0 < 1 + x p := by linarith [hx hp]
  have hl (p) (hp : p ∈ S) : B*Real.log (M p) ≤ Real.log (1+x p) + 3*B*correction p := by
    have hh := hp2 hp
    have hp0 : (0:ℝ) < p := by linarith
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    have hx1 : x p ≤ (p:ℝ)⁻¹ := by
      rw [← one_div]
      apply div_le_div_of_nonneg_right _ hp0.le
      refine (mul_le_mul_of_nonneg_right hB1 (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ (by linarith)).le)).trans ?_
      simp only [one_mul,sub_le_self_iff]; positivity
    have hMl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hMp hp)) hB
    have hlow : x p / (1+(p:ℝ)⁻¹) ≤ Real.log (1+x p) := by
      apply (div_le_div_of_nonneg_left (hx hp) (hxp hp) (by linarith : 1+x p ≤ 1+(p:ℝ)⁻¹)).trans
      apply le_trans _ (Real.one_sub_inv_le_log_of_pos (hxp hp))
      exact le_of_eq (by field_simp [(hxp hp).ne'])
    apply hMl.trans
    apply le_trans _ (add_le_add_right hlow _)
    have he : x p / (1+(p:ℝ)⁻¹) + 3*B*correction p - B*(M p-1) =
        4*B / (((p:ℝ)-1)*p*(p+1)) := by
      dsimp [x,M,correction]
      field_simp [hp0.ne',hp1.ne',(show (p:ℝ)+1 ≠ 0 by positivity)]
      ring
    linarith [div_nonneg (show 0 ≤ 4*B by positivity) (show 0 ≤ ((p:ℝ)-1)*p*(p+1) by positivity)]
  have hs := sum_le_sum hl
  rw [sum_add_distrib,← mul_sum,← mul_sum,← Real.log_prod _ _ (fun p hp => (hMp hp).ne'),
    ← Real.log_prod _ _ (fun p hp => (hxp hp).ne')] at hs
  have hc := sum_correction_le_one N S (filter_subset _ _)
  have hn' : (0:ℝ) < N := by exact_mod_cast hN
  have hlog : 0 < Real.log ((N:ℝ)+1) := Real.log_pos (by linarith)
  have hm := Real.log_le_log hlog (mertens_primorial_lower N hN)
  change Real.log (Real.log ((N:ℝ)+1)) ≤ Real.log (∏ p ∈ S, M p) at hm
  change _ ≤ Real.exp _ * ∏ p ∈ S, (1+x p)
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hlog _) (mul_pos (Real.exp_pos _) (prod_pos fun p hp => hxp hp))).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (prod_pos fun p hp => hxp hp).ne',Real.log_exp,Real.log_rpow hlog]
  nlinarith [mul_le_mul_of_nonneg_left hm hB,mul_le_mul_of_nonneg_left hc (show 0 ≤ 3*B by positivity)]


/-- The finite mass in the prime lower bound. -/
def lowerModuli (k M : ℕ) := (Icc 1 M).filter (fun n => Squarefree n ∧ ∀ p ∈ n.primeFactors, k < p)

noncomputable def lowerWeight (k n : ℕ) : ℝ :=
  (n.totient:ℝ) / ((n:ℝ)^2 * (k:ℝ)^n.primeFactors.card)

/-- The truncated Euler mass after omitting the fixed primes up to k; all
prime products produced by the truncation are squarefree and at most N^4. -/
theorem lower_weight_sum (k N M : ℕ) (hk : 1 ≤ k) (hN : 1 < N) (hM : N^4 ≤ M) :
    (Real.log ((N:ℝ)+1))^((k:ℝ)⁻¹) ≤
      (Real.exp (3*(k:ℝ)⁻¹) * (2:ℝ)^(k+1) * 2) * ∑ n ∈ lowerModuli k M, lowerWeight k n := by
  classical
  let B := (k:ℝ)⁻¹
  let S := (Icc 2 N).filter Nat.Prime
  let L := S.filter (fun p => k < p)
  let w (p : ℕ) := B*(1-(p:ℝ)⁻¹)/p
  let P (T : Finset ℕ) := ∏ p ∈ T, p
  let good := L.powerset.filter (fun T : Finset ℕ => ∑ p ∈ T, Real.log p ≤ 2*(2*Real.log N))
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hB : 0 ≤ B := inv_nonneg.mpr hk0.le
  have hB1 : B ≤ 1 := by exact inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hwp {p : ℕ} (hp : p ∈ S) : 0 ≤ w p ∧ w p ≤ (p:ℝ)⁻¹ := by
    have hpp : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    have hp' : 0 ≤ 1-(p:ℝ)⁻¹ := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hpp).le
    constructor
    · exact div_nonneg (mul_nonneg hB hp') (by positivity)
    · rw [← one_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_right hB1 hp').trans (by simp only [one_mul,sub_le_self_iff]; positivity)
  have incl : L ⊆ S := filter_subset _ _
  have hpos {p} (hp : p ∈ S) : 0 ≤ 1+w p := by linarith [(hwp hp).1]
  let sm := S.filter fun p => ¬ k < p
  have hsc : sm.card ≤ k+1 := by
    apply (card_le_card (t := range (k+1)) _).trans_eq (card_range _)
    exact fun p hp => mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
  have hsprod : ∏ p ∈ sm, (1+w p) ≤ (2:ℝ)^(k+1) := by
    refine (prod_le_prod (fun p hp => hpos (mem_filter.mp hp).1) (g := fun _ => (2:ℝ)) (fun p hp => ?_)).trans ?_
    · have hp' := (mem_filter.mp hp).1
      have hn : (1:ℝ) < p := by exact_mod_cast (show p.Prime from (mem_filter.mp hp').2).one_lt
      change 1 + w p ≤ 2
      linarith [(hwp hp').2,(inv_lt_one_of_one_lt₀ hn).le]
    · simpa only [prod_const] using (show (2:ℝ)^sm.card ≤ 2^(k+1) from pow_le_pow_right₀ (by norm_num) hsc)
  have eul := weighted_euler_lower N hN.le hB hB1
  change _ ≤ Real.exp _ * ∏ p ∈ S, (1+w p) at eul
  have spl : (∏ p ∈ L, (1+w p)) * ∏ p ∈ sm, (1+w p) = ∏ p ∈ S, (1+w p) :=
    prod_filter_mul_prod_filter_not S _ _
  rw [← spl] at eul
  have mean : ∑ p ∈ L, w p * Real.log p / (1+w p) ≤ 2 * Real.log N := by
    apply le_trans _ (prime_log_div_sum_le N hN.le L (fun p hp =>
      ⟨(mem_filter.mp (incl hp)).2,(mem_Icc.mp (mem_filter.mp (incl hp)).1).2⟩))
    apply sum_le_sum
    intro p hp
    have hh := hwp (incl hp)
    rw [div_eq_mul_inv (Real.log _),mul_comm (Real.log _)]
    exact (div_le_self (mul_nonneg hh.1 (Real.log_natCast_nonneg _)) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hh.2 (Real.log_natCast_nonneg _))
  have trunc := euler_subset_truncate L w (fun p => Real.log p) (fun p hp => (hwp (incl hp)).1)
    (fun p _ => Real.log_natCast_nonneg p) (mul_pos (by norm_num) (Real.log_pos hN')) mean
  have hprime {T : Finset ℕ} (ht : T ∈ good) : ∀ p ∈ T, p.Prime :=
    fun p hp => (mem_filter.mp (incl (mem_powerset.mp (mem_filter.mp ht).1 hp))).2
  have hf {T} (ht : T ∈ good) : (P T).primeFactors = T := Nat.primeFactors_prod (hprime ht)
  have hm {T} (ht : T ∈ good) : P T ∈ lowerModuli k M := by
    have hposT : 0 < P T := prod_pos fun p hp => (hprime ht p hp).pos
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hposT,le_trans ?_ hM⟩,?_,?_⟩
    · have he : Real.log (P T) = ∑ p ∈ T, Real.log p := by
        simp only [P,Nat.cast_prod, Real.log_prod _ _ fun p hp => Nat.cast_ne_zero.mpr (hprime ht p hp).ne_zero]
      have hlg := (mem_filter.mp ht).2
      change ∑ p ∈ T, Real.log p ≤ 2*(2*Real.log N) at hlg
      have hl : Real.log (P T) ≤ Real.log ((N:ℝ)^4) := by rw [he,Real.log_pow]; norm_num; linarith
      exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hposT) (by positivity)).mp hl
    · apply (Selberg.Progressions.sievingProduct_squarefree 1 N).squarefree_of_dvd
      apply prod_dvd_prod_of_subset _ _ id
      intro p hp
      have hL := mem_powerset.mp (mem_filter.mp ht).1 hp
      have hh := mem_filter.mp (incl hL)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hh.2.pos,(mem_Icc.mp hh.1).2⟩,hh.2,hh.2.not_dvd_one⟩
    · intro p hp
      exact (mem_filter.mp (mem_powerset.mp (mem_filter.mp ht).1 (hf ht ▸ hp))).2
  have hwt {T} (ht : T ∈ good) : (∏ p ∈ T, w p) = lowerWeight k (P T) := by
    have hpt : 0 < P T := prod_pos fun p hp => (hprime ht p hp).pos
    have hφ := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors (P T))
    push_cast at hφ
    rw [hf ht] at hφ
    rw [lowerWeight,hφ,hf ht]
    simp only [w,prod_div_distrib,prod_mul_distrib,prod_const,B,inv_pow,← Nat.cast_prod]
    rw [show (∏ p ∈ T, (p:ℝ)) = (P T : ℝ) by simp only [P,Nat.cast_prod]]
    field_simp [(show (P T:ℝ) ≠ 0 by exact_mod_cast hpt.ne'),hk0.ne']
    ring
  have hinj : Set.InjOn P ↑good := by
    intro T ht U hu he
    exact (hf ht).symm.trans ((congrArg Nat.primeFactors he).trans (hf hu))
  have H : (∑ T ∈ good, ∏ p ∈ T, w p) ≤ ∑ n ∈ lowerModuli k M, lowerWeight k n := by
    rw [sum_congr rfl (fun T ht => hwt ht),← sum_image (fun a ha b hb he => hinj ha hb he)]
    apply sum_le_sum_of_subset_of_nonneg
    · rintro n hn
      obtain ⟨_, ht,rfl⟩ := mem_image.mp hn
      exact hm ht
    · intro n _ _
      dsimp [lowerWeight]; positivity
  have ht := trunc.trans (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 2))
  exact eul.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul ht hsprod (prod_nonneg fun p hp => hpos (mem_filter.mp hp).1)
      (le_trans (prod_nonneg fun p hp => hpos (incl hp)) ht)) (Real.exp_pos _).le).trans_eq (by ring))


/-- The log-power lower bound for the exact squarefree-modulus sum used
after counting good primes, with the manuscript's real cutoff X^(1/4). -/
theorem lower_weight_sum_log_cutoff (k : ℕ) (hk : 1 ≤ k) (X : ℝ)
    (hX : (2:ℝ)^16 ≤ X) :
    (Real.log X)^((k:ℝ)⁻¹) ≤
      ((16:ℝ)^((k:ℝ)⁻¹) * (Real.exp (3*(k:ℝ)⁻¹) * (2:ℝ)^(k+1) * 2)) *
        ∑ n ∈ lowerModuli k ⌊X^(1/4:ℝ)⌋₊, lowerWeight k n := by
  let z := X^(1/16:ℝ)
  let N := ⌊z⌋₊
  have hX1 : 1 ≤ X := by norm_num at hX; linarith
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  have hz2 : 2 ≤ z := by
    have H := Real.rpow_le_rpow (by positivity) hX (by norm_num : (0:ℝ) ≤ 1/16)
    rw [← Real.rpow_natCast (2:ℝ) 16,← Real.rpow_mul (by norm_num)] at H
    norm_num at H
    exact H
  have hN : 1 < N := Nat.le_floor (by simpa only [Nat.cast_ofNat] using hz2)
  have hNM : N^4 ≤ ⌊X^(1/4:ℝ)⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)) (Nat.floor_le (by linarith : 0 ≤ z)) 4).trans_eq ?_
    change (X^(1/16:ℝ))^4 = _
    rw [← Real.rpow_natCast _ 4,← Real.rpow_mul hX0.le]
    norm_num
  have hlog : Real.log X ≤ 16 * Real.log ((N:ℝ)+1) := by
    have hh := Real.log_le_log (by linarith : 0 < z) (Nat.lt_floor_add_one z).le
    dsimp only [z] at hh
    rw [Real.log_rpow hX0] at hh
    change Real.log ((⌊z⌋₊:ℝ)+1) ≥ _ at hh
    dsimp only [N]
    linarith
  have H := Real.rpow_le_rpow (Real.log_nonneg hX1) hlog (by positivity : 0 ≤ (k:ℝ)⁻¹)
  rw [Real.mul_rpow (by norm_num) (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) N; linarith : 1 ≤ (N:ℝ)+1))] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (lower_weight_sum k N _ hk hN hNM) (by positivity)).trans_eq
    (mul_assoc _ _ _).symm)

end Erdos394.ArithmeticMean
#print axioms Erdos394.ArithmeticMean.prime_log_div_sum_le
#print axioms Erdos394.ArithmeticMean.euler_subset_moment
#print axioms Erdos394.ArithmeticMean.euler_subset_truncate
#print axioms Erdos394.ArithmeticMean.squarefree_euler_upper
#print axioms Erdos394.ArithmeticMean.sum_correction_le_one
#print axioms Erdos394.ArithmeticMean.weighted_euler_upper
#print axioms Erdos394.ArithmeticMean.mertens_primorial_lower
#print axioms Erdos394.ArithmeticMean.weighted_euler_lower
#print axioms Erdos394.ArithmeticMean.lower_weight_sum
#print axioms Erdos394.ArithmeticMean.lower_weight_sum_log_cutoff

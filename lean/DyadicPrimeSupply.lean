import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Finset Filter
namespace Erdos394

def dyadicPrimes (n : ℕ) := (Ioc n (2*n)).filter Nat.Prime

/-- Keep the large primes in the central-binomial-coefficient proof of Bertrand. -/
theorem centralBinom_dyadic_bound (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^(2*n).sqrt * 4^(2*n/3) * (2*n)^(dyadicPrimes n).card := by
  classical
  let f (x : ℕ) := x^n.centralBinom.factorization x
  let S := (range (2*n/3+1)).filter Nat.Prime
  have hs : Disjoint S (dyadicPrimes n) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hp' := mem_range.mp (mem_filter.mp hp).1
    have hq' := (mem_Ioc.mp (mem_filter.mp hq).1).1
    omega
  have he : n.centralBinom = (∏ p ∈ S, f p) * ∏ p ∈ dyadicPrimes n, f p := by
    rw [← prod_union hs, ← n.prod_pow_factorization_centralBinom]
    symm
    apply prod_subset
    · intro p hp
      rcases mem_union.mp hp with h | h
      · exact mem_range.mpr (by have := mem_range.mp (mem_filter.mp h).1; omega)
      · exact mem_range.mpr (by have := (mem_Ioc.mp (mem_filter.mp h).1).2; omega)
    · intro p hp h
      change p^n.centralBinom.factorization p = 1
      by_cases hprime : p.Prime
      · have hmax := mem_range.mp hp
        have hle : p ≤ n := by
          by_contra! hc
          exact h (mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hc,by omega⟩,hprime⟩))
        have hmin : 2*n/3 < p := by
          by_contra! hc
          exact h (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hprime⟩))
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hle (by omega),pow_zero]
      · rw [Nat.factorization_eq_zero_of_non_prime _ hprime,pow_zero]
  have h2 : 0 < 2*n := by omega
  have hlow : (∏ p ∈ S, f p) ≤ (2*n)^(2*n).sqrt * 4^(2*n/3) := by
    rw [← prod_filter_mul_prod_filter_not S (· ≤ (2*n).sqrt)]
    apply mul_le_mul'
    · refine (prod_le_prod' fun p _ => (Nat.pow_factorization_choose_le h2 : f p ≤ 2*n)).trans ?_
      rw [prod_const]
      apply pow_right_mono₀ h2
      calc
        _ ≤ (Icc 1 (2*n).sqrt).card := card_le_card fun p hp => by
          obtain ⟨hS,hp⟩ := mem_filter.mp hp
          exact mem_Icc.mpr ⟨(mem_filter.mp hS).2.one_lt.le,hp⟩
        _ = _ := by simp
    · apply le_trans _ (primorial_le_4_pow (2*n/3))
      refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
        exact (pow_right_mono₀ (mem_filter.mp hp₁).2.one_lt.le
          (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hp₂)))).trans (pow_one p).le
      · apply Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
        exact fun p hp _ => (mem_filter.mp hp).2.one_lt.le
  rw [he]
  apply Nat.mul_le_mul hlow
  simpa using (prod_le_prod' (s := dyadicPrimes n) (fun p _ => (Nat.pow_factorization_choose_le h2 : f p ≤ 2*n)))

/-- A fixed positive multiple of n/log(2n) primes in every sufficiently
large dyadic interval, obtained without a prime number theorem. -/
theorem dyadicPrimes_eventually_many :
    ∀ᶠ n : ℕ in atTop, (Real.log 4 / 6) * n / Real.log (2*n) ≤ (dyadicPrimes n).card := by
  have hc : 0 < Real.log 4 / 24 := by positivity
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound hc
  have hinf : Tendsto (fun n : ℕ => (2:ℝ)*n) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,hinf.eventually hlog] with n hn hlog'
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have ht : 1 < (2:ℝ)*n := by
    have : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    linarith
  have hl := Real.log_pos ht
  have hsn := Real.sq_sqrt (by linarith : (0:ℝ) ≤ 2*n)
  have hd : Real.log (2*n) ≤ (Real.log 4 / 24) * Real.sqrt (2*n) := by
    simpa only [Real.norm_eq_abs,abs_of_pos hl,abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 2*(n:ℝ)) (1/2:ℝ)),
      Real.sqrt_eq_rpow] using hlog'
  have hs1 : 1 ≤ Real.sqrt (2*n) := (Real.one_le_sqrt).mpr ht.le
  have hsn' : ((2*n).sqrt : ℝ) ≤ Real.sqrt (2*n) := by
    simpa using (Real.nat_sqrt_le_real_sqrt (a := 2*n))
  have h3 : ((2*n/3 : ℕ) : ℝ) ≤ 2*n/3 := by
    exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := 2*n) (n := 3))
  have hnat := (Nat.four_pow_lt_mul_centralBinom n (by omega)).le.trans
    (Nat.mul_le_mul_left n (centralBinom_dyadic_bound n (by omega)))
  have hreal : (4:ℝ)^n ≤ (n:ℝ) * ((2*(n:ℝ))^(2*n).sqrt * 4^(2*n/3:ℕ) *
      (2*(n:ℝ))^(dyadicPrimes n).card) := by exact_mod_cast hnat
  have h := Real.log_le_log (by positivity) hreal
  rw [Real.log_mul hn'.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  simp only [Real.log_pow] at h
  have hln : Real.log n ≤ Real.log (2*n) := Real.log_le_log hn' (by linarith)
  have hsq := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (2*(n:ℝ)))
  have hsq' := mul_le_mul_of_nonneg_right hsn' hl.le
  have hlin := mul_le_mul_of_nonneg_right hs1 hl.le
  have hthird := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ Real.log 4)
  apply (div_le_iff₀ hl).mpr
  nlinarith only [h, hln, hlin, hsq', hsq, hthird,
    congrArg (fun v : ℝ => (Real.log 4 / 24)*v) hsn]

/-- Real upper endpoints, using n = floor(Y/2). Every integer p>n is >Y/2. -/
noncomputable def dyadicPrimesReal (Y : ℝ) : Finset ℕ :=
  (Ioc ⌊Y/2⌋₊ ⌊Y⌋₊).filter Nat.Prime

theorem dyadicPrimesReal_eventually_many :
    ∀ᶠ Y : ℝ in atTop, (Real.log 4 / 24) * Y / Real.log Y ≤ (dyadicPrimesReal Y).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp dyadicPrimes_eventually_many
  filter_upwards [eventually_ge_atTop (2 * (N:ℝ) + 8)] with Y hY
  let n := ⌊Y/2⌋₊
  have hn : N ≤ n := (Nat.le_floor (show (N:ℝ) ≤ Y/2 by linarith))
  have hy : 0 ≤ Y/2 := by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hlo : (n:ℝ) ≤ Y/2 := Nat.floor_le hy
  have hhi : Y/2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : 1 < (2:ℝ)*n := by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hY1 : 1 < Y := by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hsub : dyadicPrimes n ⊆ dyadicPrimesReal Y := by
    intro p hp'
    obtain ⟨hp₁,hpp⟩ := mem_filter.mp hp'
    obtain ⟨hpn,hnp⟩ := mem_Ioc.mp hp₁
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨hpn,Nat.le_floor ?_⟩,hpp⟩
    · have h : (p:ℝ) ≤ ((2*n : ℕ):ℝ) := Nat.cast_le.mpr hnp
      push_cast at h
      linarith
  apply le_trans _ ((hN n hn).trans (Nat.cast_le.mpr (card_le_card hsub)))
  apply (div_le_div_iff₀ (Real.log_pos hY1) (Real.log_pos hp)).2
  have hl := Real.log_le_log (zero_lt_one.trans hp) (show (2:ℝ)*n ≤ Y by linarith)
  have hylog := (Real.log_pos hY1).le
  have hz : 0 ≤ Real.log 4 := by positivity
  have hn4 : Y ≤ 4*(n:ℝ) := by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  calc
    _ ≤ (Real.log 4/24)*Y*Real.log Y := by gcongr
    _ ≤ (Real.log 4/24)*(4*(n:ℝ))*Real.log Y := by gcongr
    _ = _ := by ring

end Erdos394
#print axioms Erdos394.dyadicPrimesReal_eventually_many
#print axioms Erdos394.centralBinom_dyadic_bound
#print axioms Erdos394.dyadicPrimes_eventually_many

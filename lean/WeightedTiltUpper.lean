import ArithmeticTilt

/-! The sharp Euler exponent for the weighted smooth-part sums in (3.1).
The finitely many inactive primes receive a different weight. -/
open Finset
open scoped BigOperators
namespace Erdos394.WeightedUpper
open Erdos394.ArithmeticMean
noncomputable section

private def eulerBound (B Z : ℝ) : ℝ := Real.exp (10*B) * (2*(1+4*Real.log Z))^B

private theorem real_cutoff_bound (S : Finset ℕ) {B Z θ : ℝ} (hB : 0 ≤ B)
    (hZ : 1 ≤ Z) (hθ : 0 ≤ θ) (hc : θ * Real.log Z ≤ 1/4)
    (hp : ∀ p∈S, p.Prime ∧ (p:ℝ) ≤ Z) :
    ∏ p∈S, tiltedFactor B θ p ≤ eulerBound B Z := by
  let N := ⌊Z⌋₊
  have hn : 1 ≤ N := Nat.le_floor (by simpa using hZ)
  have hl : Real.log N ≤ Real.log Z := Real.log_le_log (by exact_mod_cast hn)
    (Nat.floor_le (zero_le_one.trans hZ))
  by_cases hn2 : 1 < N
  · apply (tilted_weighted_euler_upper N hn2 S (fun p m => ⟨(hp p m).1, Nat.le_floor (hp p m).2⟩)
      hθ hB ((mul_le_mul_of_nonneg_left hl hθ).trans hc)).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact Real.rpow_le_rpow (by positivity) (by linarith) hB
  · have h : S = ∅ := eq_empty_iff_forall_not_mem.mpr (by
      intro p m
      have h2 := (hp p m).1.two_le
      have h3 : p ≤ N := Nat.le_floor (hp p m).2
      omega)
    rw [h,prod_empty]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (Real.one_le_rpow (by linarith [Real.log_nonneg hZ]) hB)

private theorem euler_mono {B z Z : ℝ} (hB : 0 ≤ B) (hz : 1 ≤ z) (h : z ≤ Z) :
    eulerBound B z ≤ eulerBound B Z := by
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.rpow_le_rpow (by linarith [Real.log_nonneg hz]) _ hB
  linarith [Real.log_le_log (zero_lt_one.trans_le hz) h]

/-- Constants can depend on the active threshold and the two local weights,
but the growing power is that of the active prime weight B. -/
theorem active_tilted_weighted_product (k : ℕ) (hk : 1 ≤ k) (S : Finset ℕ)
    {u B Z θ : ℝ} (hu : 0 ≤ u) (hB : 0 ≤ B) (hZ : 1 ≤ Z)
    (hθ : 0 ≤ θ) (hc : θ * Real.log Z ≤ 1/4)
    (hp : ∀ p∈S, p.Prime ∧ (p:ℝ) ≤ Z) :
    ∏ p∈S, tiltedFactor (if k ≤ p then B else u) θ p ≤
      (Real.exp (10*B) * (2*(1+4*Real.log Z))^B) *
      (Real.exp (10*u) * (2*(1+4*Real.log (k:ℝ)))^u) := by
  classical
  let z := min Z (k:ℝ)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hz : 1 ≤ z := le_min hZ hk'
  have hzZ : z ≤ Z := min_le_left _ _
  have hzk : z ≤ (k:ℝ) := min_le_right _ _
  have hl := Real.log_le_log (zero_lt_one.trans_le hz) hzZ
  have ha := real_cutoff_bound (S.filter (k ≤ ·)) hB hZ hθ hc
    (fun p m => hp p (mem_filter.mp m).1)
  have hb := real_cutoff_bound (S.filter (fun p => ¬ k ≤ p)) hu hz hθ
    ((mul_le_mul_of_nonneg_left hl hθ).trans hc) (by
      intro p m
      rcases mem_filter.mp m with ⟨m,h⟩
      exact ⟨(hp p m).1, le_min (hp p m).2 (by exact_mod_cast (lt_of_not_ge h).le)⟩)
  have hprod : (∏ p∈S, tiltedFactor (if k ≤ p then B else u) θ p) =
      (∏ p∈S.filter (k ≤ ·), tiltedFactor B θ p) *
      (∏ p∈S.filter (fun p => ¬ k ≤ p), tiltedFactor u θ p) := by
    classical
    convert prod_ite (s:=S) (p:= (k ≤ ·)) (fun p => tiltedFactor B θ p)
      (fun p => tiltedFactor u θ p) using 1
    apply prod_congr rfl
    intro p _
    split_ifs <;> rfl
  rw [hprod]
  have hinact : 0 ≤ ∏ p∈S.filter (fun p => ¬ k ≤ p), tiltedFactor u θ p := by
    apply prod_nonneg
    intro p m
    have hp' := (hp p (mem_filter.mp m).1).1
    have hlog := Real.log_le_log (by exact_mod_cast hp'.pos) (hp p (mem_filter.mp m).1).2
    have hθp := (mul_le_mul_of_nonneg_left hlog hθ).trans hc
    have hlog2 : (1:ℝ)/4 < Real.log p := by
      have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      have hh := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ p by exact_mod_cast hp'.two_le)
      linarith
    have hθ' : θ < 1 := by nlinarith
    have hbase : (p:ℝ)^(θ-1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp'.one_lt) (by linarith)
    unfold tiltedFactor
    exact add_nonneg zero_le_one (div_nonneg (mul_nonneg hu (by positivity)) (by linarith))
  exact mul_le_mul ha (hb.trans (euler_mono hu hz hzk)) hinact
    (by have := Real.log_nonneg hZ; positivity)

/-- Arithmetic transfer from the termwise CRT saving to a smooth Euler
sum with exact exponent u / k^β, uniformly in the adaptive Rankin tilt. -/
theorem weighted_smooth_sum (k : ℕ) (hk : 1 ≤ k) (D : Finset ℕ)
    {β u z θ : ℝ} (hu : 0 ≤ u) (hz : Real.sqrt 2 ≤ z) (hθ : 0 ≤ θ)
    (hθz : θ ≤ 1/(10*Real.log (z^2)))
    (hd : ∀ n ∈ D, 0 < n ∧ ∀ p ∈ n.primeFactors, (p:ℝ) ≤ z) :
    let B := u/(k:ℝ)^β
    (∑ n∈D, (u ^ n.primeFactors.card / ((k:ℝ)^β)^(n.primeFactors.filter (k ≤ ·)).card) *
        (n:ℝ)^(θ-1)) ≤
      (Real.exp (10*B) * (8+4/Real.log 2)^B *
        (Real.exp (10*u) * (2*(1+4*Real.log (k:ℝ)))^u)) * (Real.log z)^B := by
  classical
  let B := u/(k:ℝ)^β
  let b (p : ℕ) := if k ≤ p then B else u
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hB : 0 ≤ B := div_nonneg hu (Real.rpow_nonneg hk'.le _)
  have hz1 : 1 < z := (show (1:ℝ) < Real.sqrt 2 by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]).trans_le hz
  have hlog := Real.log_pos hz1
  have hl := Real.log_le_log (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) hz
  rw [Real.log_sqrt (by norm_num : (0:ℝ)≤2)] at hl
  have hc : θ*Real.log z ≤ 1/4 := by
    rw [Real.log_pow] at hθz
    have he := (le_div_iff₀ (by positivity)).mp hθz
    norm_num at he
    nlinarith
  let S := (Icc 2 ⌊z⌋₊).filter Nat.Prime
  have hset (p) (hp : p ∈ S) : p.Prime ∧ (p:ℝ) ≤ z :=
    ⟨(mem_filter.mp hp).2,(Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp (mem_filter.mp hp).1).2⟩
  have hsub (n) (hn : n ∈ D) : 0 < n ∧ n.primeFactors ⊆ S := ⟨(hd n hn).1,fun p hp =>
    mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,Nat.le_floor ((hd n hn).2 p hp)⟩,
      Nat.prime_of_mem_primeFactors hp⟩⟩
  have hsmall (p) (hp : p ∈ S) : (p:ℝ)^(θ-1) < 1 := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hset p hp).1.two_le
    have hp1 : 1 < (p:ℝ) := by linarith
    have ht := (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (hset p hp).2) hθ).trans hc
    have hlog2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have hlogp := Real.log_le_log (by norm_num : (0:ℝ)<2) hp2
    apply Real.rpow_lt_one_of_one_lt_of_neg hp1
    nlinarith
  have hh := (smooth_sum_le_tilted_product D S b θ (fun p _ => by dsimp [b]; split_ifs <;> assumption)
    hsub hsmall).trans (active_tilted_weighted_product k hk S hu hB hz1.le hθ hc hset)
  have hb (n : ℕ) : (∏ p∈n.primeFactors, b p) =
      u ^ n.primeFactors.card / ((k:ℝ)^β)^(n.primeFactors.filter (k ≤ ·)).card := by
    have h (p : ℕ) : b p = u * (if k ≤ p then ((k:ℝ)^β)⁻¹ else 1) := by
      by_cases hc : k ≤ p <;> simp [b,B,hc,div_eq_mul_inv]
    simp only [h,prod_mul_distrib,prod_const,prod_ite,prod_const_one,one_pow,mul_one,inv_pow,div_eq_mul_inv]
  simp_rw [hb] at hh
  apply hh.trans
  have hp : 2*(1+4*Real.log z) ≤ (8+4/Real.log 2)*Real.log z := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have he : (2:ℝ) ≤ (4*Real.log z)/Real.log 2 := (le_div_iff₀ hl2).mpr (by linarith)
    have hh' : 2 ≤ 4/Real.log 2 * Real.log z := by convert he using 1; ring
    linarith
  have hw := Real.rpow_le_rpow (by positivity) hp hB
  rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ 8+4/Real.log 2) hlog.le] at hw
  have hconst : 0 ≤ (Real.exp (10*u) * (2*(1+4*Real.log (k:ℝ)))^u) := by
    have hkl := Real.log_nonneg (by exact_mod_cast hk : 1 ≤ (k:ℝ))
    positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le) hconst).trans_eq (by ring)

end
end Erdos394.WeightedUpper

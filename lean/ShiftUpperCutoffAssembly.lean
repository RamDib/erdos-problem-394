import ShiftUpperRankinShell
import UpperCutoffAssembly

open Filter Finset
open scoped Topology BigOperators
namespace Erdos394.ShiftUpperShell
open Erdos394.UpperShell (shellCutoff rankin_saving cutoff_square cutoff_terminal cutoff_scale smoothPart_support bandDivisors)

private theorem cutoff_pos {X : ℝ} (hX : 1 < X) (j : ℕ) : 1 < shellCutoff X j :=
  Real.one_lt_rpow hX (by positivity)

private theorem sum_of_shell_estimates (k : ℕ) (digits : Finset ℕ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ᶠ X : ℕ in atTop, ∃ (J : ℕ) (B : ℕ → ℝ),
      shiftSumNat digits X = ∑ j ∈ Finset.range J, B j ∧
      ∀ j ∈ Finset.range J, B j ≤ (C * scale k X) *
        (((2 : ℝ) ^ j) ^ a k * Real.exp (-c * (2 : ℝ) ^ j))) :
    ∃ D : ℝ, ∀ᶠ X : ℕ in atTop, shiftSumNat digits X ≤ D * scale k X := by
  let t := (2 / c) * (1 - Real.exp (-c / 2))⁻¹
  refine ⟨C * t, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with X hX h2
  obtain ⟨J, B, hsum, hB⟩ := hX
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hs : 0 ≤ scale k X := by
    dsimp [scale]
    exact div_nonneg (by positivity) (Real.rpow_nonneg hlog.le _)
  have ha : a k ≤ 1 := by
    unfold a
    have hnon : 0 ≤ (k : ℝ)⁻¹ := by positivity
    linarith
  rw [hsum]
  calc
    _ ≤ ∑ j ∈ Finset.range J, (C * scale k X) *
        (((2 : ℝ) ^ j) ^ a k * Real.exp (-c * (2 : ℝ) ^ j)) := Finset.sum_le_sum hB
    _ = (C * scale k X) *
        (∑ j ∈ Finset.range J, ((2 : ℝ) ^ j) ^ a k * Real.exp (-c * (2 : ℝ) ^ j)) :=
      (Finset.mul_sum ..).symm
    _ ≤ (C * scale k X) * t :=
      mul_le_mul_of_nonneg_left (shell_sum_bounded ha hc J) (mul_nonneg hC hs)
    _ = C * t * scale k X := by ring

/-- Assembly from two local Dirichlet-sum bounds, independent of X and of
the shell populations. The crossing and the summation in j are proved here. -/
theorem upper_from_local_sums (k : ℕ) {digits : Finset ℕ} (hk : 0 ∈ digits) {C K : ℝ} (hC : 0 < C) (hK : 0 ≤ K)
    (hsmooth : ∀ z θ : ℝ, Real.sqrt 2 ≤ z → 0 ≤ θ → θ ≤ 1/(10*Real.log (z^2)) →
      ∀ S : Finset ℕ, (∀ s ∈ S, 0 < s ∧ ∀ p ∈ s.primeFactors, p ≤ ⌊z⌋₊) →
      ∑ s ∈ S, shellMean digits s/s*(s:ℝ)^θ ≤ C*(Real.log z)^((k:ℝ)⁻¹))
    (hband : ∀ z : ℝ, Real.sqrt 2 ≤ z → ∀ D : Finset ℕ,
      (∀ d ∈ D, 0 < d ∧ ∀ p ∈ d.primeFactors, ⌊z⌋₊ < p ∧ p ≤ ⌊z^2⌋₊) →
      ∑ d ∈ D, (d:ℝ)⁻¹*(d:ℝ)^(1/(10*Real.log (z^2))) ≤ K) :
    ∃ D : ℝ, ∀ᶠ X : ℕ in atTop, shiftSumNat digits X ≤ D*scale k X := by
  let C₁ := 3*C*(1+K)*(100:ℝ)^(a k)
  have hc1 : 0 < C₁ := by dsimp [C₁]; positivity
  let c := (5/6:ℝ)
  have hc : 0 < c := by norm_num [c]
  apply sum_of_shell_estimates k digits (C₁*Real.exp c) c (by positivity) hc
  filter_upwards [eventually_ge_atTop (2^100 : ℕ)] with X hX
  have hX' : (2:ℝ)^100 ≤ X := by exact_mod_cast hX
  have hx : 1 < (X:ℝ) := lt_of_lt_of_le (by norm_num) hX'
  let z := shellCutoff (X:ℝ)
  obtain ⟨J,hJ,hz⟩ := cutoff_terminal hX'
  obtain ⟨N,hpart,hN⟩ := sumT_cutoff_partition digits J z (by exact_mod_cast hx.le)
    ((cutoff_pos hx J).le.trans' zero_le_one) hJ
  refine ⟨J+1, fun j => ∑ n ∈ N j, (shiftLeast digits n:ℝ),hpart,?_⟩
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
  have hfin : (∑ n ∈ N j, (shiftLeast digits n:ℝ)) ≤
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

end Erdos394.ShiftUpperShell
#print axioms Erdos394.ShiftUpperShell.upper_from_local_sums

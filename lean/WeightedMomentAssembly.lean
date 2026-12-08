import WeightedAdaptiveFiber
import WeightedCutoffReduction
import WeightedTiltUpper
import UpperCutoffAssembly

/-! Assembly of the weighted shell estimates from an explicit CRT input. -/
open Finset Filter
open scoped BigOperators Topology
namespace Erdos394.WeightedUpper
open Erdos394.UpperShell Erdos394.Weighted
noncomputable section

def weightedShell (k s : ℕ) (β u : ℝ) : ℝ :=
  if hk : 0 < k then if hs : 0 < s then
    haveI : NeZero s := ⟨hs.ne'⟩
    u^(omega s) * fiberMoment hk hs β
  else 0 else 0

private theorem weightedShell_nonneg (k s : ℕ) (β : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ weightedShell k s β u := by
  unfold weightedShell
  split
  · split
    · unfold fiberMoment
      positivity
    · exact le_rfl
  · exact le_rfl

def wterm (k : ℕ) (β u : ℝ) (n : ℕ) : ℝ := (t k n:ℝ)^β*u^(omega n)

private theorem fiber_price_at {k : ℕ} (hk : 0 < k) {β u : ℝ} (hβ : 0 ≤ β)
    (hu : 0 < u) (hul : |Real.log u| ≤ 1/1000) {X : ℝ} (hx : 1 < X) (j : ℕ) :
    FiberPrice (wterm k β u) (fun s => weightedShell k s β u)
      (3*X^(1+β)/Real.log (shellCutoff X j)*Real.exp ((1/10:ℝ)*2^j)) (shellCutoff X j) X := by
  intro s d hs hd T hYX hT
  letI : NeZero s := ⟨hs.ne'⟩
  apply (adaptive_weighted_smooth_fiber hk hs hd T X hx j hβ hu hul hYX hT).trans_eq
  simp only [weightedShell,dif_pos hk,dif_pos hs]
  ring

/-- This input is precisely a uniform fractional moment for a finite
reduced-residue average, with all size loss explicit. -/
def FiberMomentBound (k : ℕ) (hk : 0 < k) (β : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ (s : ℕ) [NeZero s] (hs : 0 < s),
    fiberMoment hk hs β ≤ D / ((k:ℝ)^β)^(s.primeFactors.filter (k ≤ ·)).card

private theorem smooth_input {k : ℕ} (hk : 0 < k) {β u : ℝ} (hu : 0 < u)
    (hh : FiberMomentBound k hk β) :
    ∃ C : ℝ, 0<C ∧ ∀ z θ : ℝ, Real.sqrt 2 ≤ z → 0 ≤ θ → θ ≤ 1/(10*Real.log (z^2)) →
      ∀ S : Finset ℕ, (∀ s ∈ S, 0 < s ∧ ∀ p ∈ s.primeFactors, p ≤ ⌊z⌋₊) →
      ∑ s ∈ S, weightedShell k s β u/s*(s:ℝ)^θ ≤ C*(Real.log z)^(u/(k:ℝ)^β) := by
  obtain ⟨D,hD,hd⟩ := hh
  let B := u/(k:ℝ)^β
  let E := Real.exp (10*B) * (8+4/Real.log 2)^B *
        (Real.exp (10*u) * (2*(1+4*Real.log (k:ℝ)))^u)
  have hE : 0 < E := by
    have := Real.log_nonneg (by exact_mod_cast hk : 1 ≤ (k:ℝ))
    dsimp [E]
    positivity
  refine ⟨D*E, mul_pos hD hE, ?_⟩
  intro z θ hz hθ hθz S hs
  have hz0 := (Real.sqrt_nonneg 2).trans hz
  have he := weighted_smooth_sum k hk S (β:=β) hu.le hz hθ hθz (by
    intro s hs'
    obtain ⟨hp,ht⟩ := hs s hs'
    exact ⟨hp,fun p h => (Nat.le_floor_iff hz0).mp (ht p h)⟩)
  calc
    _ ≤ ∑ s∈S, D*((u ^ s.primeFactors.card / ((k:ℝ)^β)^(s.primeFactors.filter (k ≤ ·)).card)*(s:ℝ)^(θ-1)) := by
      apply sum_le_sum
      intro s hs'
      have hs0 := (hs s hs').1
      haveI : NeZero s := ⟨hs0.ne'⟩
      have hm := hd s hs0
      have hw := mul_le_mul_of_nonneg_left hm (show 0 ≤ u^(omega s) by positivity)
      have hsr : (s:ℝ) ≠ 0 := by exact_mod_cast hs0.ne'
      simp only [weightedShell,dif_pos hk,dif_pos hs0]
      rw [Real.rpow_sub_one hsr]
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw (Nat.cast_nonneg s))
        (Real.rpow_nonneg (Nat.cast_nonneg s) _)).trans_eq (by unfold omega; ring)
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hD.le).trans_eq (mul_assoc _ _ _).symm

theorem weighted_shell_estimates {k : ℕ} (hk : 0 < k) {β u : ℝ} (hβ : 0 ≤ β)
    (hu : 0 < u) (hul : |Real.log u| ≤ 1/1000)
    (hh : FiberMomentBound k hk β) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∃ (J : ℕ) (A : ℕ → ℝ),
      wsum k X β u = ∑ j∈range J, A j ∧ ∀ j ∈ range J,
        A j ≤ C*(X:ℝ)^(1+β) / Real.log (shellCutoff X j) *
          (Real.log (shellCutoff X j))^(u/(k:ℝ)^β) *
          Real.exp (-((5/6:ℝ)-1/10)*2^j) := by
  obtain ⟨C,hC,hsmooth⟩ := smooth_input hk hu hh
  let K := Real.exp 24
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hband (z : ℝ) (hz : Real.sqrt 2 ≤ z) (S : Finset ℕ)
      (hs : ∀ d ∈ S, 0 < d ∧ ∀ p ∈ d.primeFactors, ⌊z⌋₊ < p ∧ p ≤ ⌊z^2⌋₊) :
      ∑ d ∈ S, (d:ℝ)⁻¹*(d:ℝ)^(1/(10*Real.log (z^2))) ≤ K := by
    have hz0 := (Real.sqrt_nonneg 2).trans hz
    have hz1 : 1 < z := (show (1:ℝ) < Real.sqrt 2 by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]).trans_le hz
    have hl := Real.log_pos (one_lt_pow₀ hz1 (by decide : 2 ≠ 0))
    exact ArithmeticMean.band_tilted_sum_upper S hz (by positivity) le_rfl (by
      intro s hs'
      obtain ⟨hp,hd⟩ := hs s hs'
      exact ⟨hp, fun p h => ⟨(Nat.floor_lt hz0).mp (hd p h).1,(Nat.le_floor_iff (sq_nonneg z)).mp (hd p h).2⟩⟩)
  let c := (5/6:ℝ)
  have hc : 0 < c := by norm_num [c]
  refine ⟨3*C*(1+K)*Real.exp c, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2^100 : ℕ)] with X hX
  have hX' : (2:ℝ)^100 ≤ X := by exact_mod_cast hX
  have hx : 1 < (X:ℝ) := lt_of_lt_of_le (by norm_num) hX'
  have cutoff_pos (j : ℕ) : 1 < shellCutoff (X:ℝ) j := Real.one_lt_rpow hx (by positivity)
  let z := shellCutoff (X:ℝ)
  obtain ⟨J,hJ,hz⟩ := cutoff_terminal hX'
  obtain ⟨N,hpart,hN⟩ := weighted_cutoff_partition (wterm k β u) J z (by exact_mod_cast hx.le)
    ((cutoff_pos J).le.trans' zero_le_one) hJ
  refine ⟨J+1, fun j => ∑ n ∈ N j, wterm k β u n,hpart,?_⟩
  intro j hj
  have hj' : j ≤ J := by have := mem_range.mp hj; omega
  have hzj := hz j hj'
  have hz1 := cutoff_pos j
  have hzX (i : ℕ) : z i ≤ (X:ℝ)^(1/100:ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  let M := (Real.log (z j))^(u/(k:ℝ)^β)
  have hM : 0 ≤ M := Real.rpow_nonneg (Real.log_pos hz1).le _
  have hposθ : 0 ≤ 1/(10*Real.log (z j^2)) := by
    have := Real.log_pos (one_lt_pow₀ hz1 (by decide : 2 ≠ 0))
    positivity
  have hsum (A : Finset ℕ) (ha : A ⊆ N j) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/(10*Real.log (z j^2))) :=
    hsmooth (z j) θ hzj hθ hθ' (A.image fun n => smoothPart n ⌊z j⌋₊) (by
      intro s hs
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hs
      exact smoothPart_support _ _ (hN j n (ha hn)).1)
  let price := 3*(X:ℝ)^(1+β)/Real.log (z j) * Real.exp ((1/10:ℝ)*2^j)
  have hprice : 0 ≤ price := by dsimp [price]; have := Real.log_pos hz1; positivity
  have hp := fiber_price_at hk hβ hu hul hx j
  have hfin : (∑ n ∈ N j, wterm k β u n) ≤
      price * (C*M*(1+K)) *
        (if j=0 then 1 else Real.exp (-c * (2:ℝ)^j)) := by
    cases j with
    | zero =>
      simp only [ite_true, mul_one, if_pos (show (0:ℕ)=0 from rfl)]
      apply (unconditioned_price (N 0) hp hx.le (by
        intro n hn; obtain ⟨hn₀,hnX,hs,_⟩ := hN 0 n hn; exact ⟨hn₀,by exact_mod_cast hnX,hs⟩)).trans
      apply mul_le_mul_of_nonneg_left _ hprice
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
      have hh := failed_rankin_price (Z := ⌊z t⌋₊) (N (t+1)) hp hprice (fun s => weightedShell_nonneg k s β hu.le) θ hx.le
        (Nat.floor_mono hzz) ((Nat.floor_le ((cutoff_pos t).le.trans' zero_le_one)).trans (hzX _))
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
      apply le_trans (mul_le_mul_of_nonneg_left hboth (mul_nonneg hprice (Real.exp_pos _).le))
      dsimp only [M,z]
      apply le_of_eq
      ring

  have hfactor :
      (if j=0 then 1 else Real.exp (-c*(2:ℝ)^j)) ≤ Real.exp c * Real.exp (-c*(2:ℝ)^j) := by
    split_ifs with h
    · subst j; simp [← Real.exp_add]
    · exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hc.le)
  have hmul := mul_le_mul_of_nonneg_left hfactor
    (mul_nonneg hprice (mul_nonneg (mul_nonneg hC.le hM) (by linarith : 0 ≤ 1+K)))
  apply (hfin.trans hmul).trans_eq
  have hpow : Real.exp ((1/10:ℝ)*2^j) * Real.exp (-c*2^j) =
      Real.exp (-((5/6:ℝ)-1/10)*2^j) := by rw [← Real.exp_add]; dsimp [c]; congr 1; ring
  dsimp only [price, M,z]
  rw [← hpow]
  ring

end
end Erdos394.WeightedUpper

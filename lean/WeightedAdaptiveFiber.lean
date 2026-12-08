import WeightedShellUpper
import WeightedRoughCost

/-! The weighted sieve in the original integer variable, on an adaptive
cutoff, retaining the inverse of each prescribed rough divisor. -/
open Finset
open scoped BigOperators
namespace Erdos394.WeightedUpper
open Erdos394.UpperShell Erdos394.Weighted
noncomputable section
private theorem prime_dvd_filtered {p n : ℕ} (hp : p.Prime) {f : ℕ → Bool}
    (hdiv : p ∣ (n.primeFactorsList.filter f).prod) : f p = true := by
  suffices aux : ∀ l : List ℕ, (∀ b ∈ l, b.Prime) → p ∣ (l.filter f).prod → f p = true by
    exact aux _ (fun _ => Nat.prime_of_mem_primeFactorsList) hdiv
  intro l
  induction l with
  | nil => simp [hp.not_dvd_one]
  | cons b l ih =>
    intro hb hd
    have hbl : ∀ a ∈ l, a.Prime := fun a ha => hb a (List.mem_cons_of_mem _ ha)
    by_cases hf : f b = true
    · simp only [List.filter_cons,hf,↓reduceIte,List.prod_cons] at hd
      rcases hp.dvd_mul.mp hd with hpb | hpl
      · exact ((Nat.prime_dvd_prime_iff_eq hp (hb b List.mem_cons_self)).mp hpb).symm ▸ hf
      · exact ih hbl hpl
    · exact ih hbl (by simpa [hf] using hd)


/-- Before summing the smooth parameter, the complete weighted summand
factors into the local fractional CRT moment, u^ω(s), and the controlled
rough loss. Note the 1/d saving after the progression sieve. -/
theorem adaptive_weighted_smooth_fiber {k s d : ℕ} [NeZero s] (hk : 0 < k) (hs : 0 < s)
    (hd : 0 < d) (T : Finset ℕ) (X : ℝ) (hx : 1 < X) (j : ℕ)
    {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 < u) (hlogu : |Real.log u| ≤ 1/1000)
    (hYX : X^(1/3 : ℝ) ≤ X/((s:ℝ)*d)/s)
    (hT : ∀ n ∈ T, 0 < n ∧ (n:ℝ) ≤ X ∧ smoothPart n ⌊shellCutoff X j⌋₊ = s ∧
        d ∣ roughPart n ⌊shellCutoff X j⌋₊) :
    (∑ n ∈ T, (t k n : ℝ)^β * u^(omega n)) ≤
      (3 * X^(1+β) / ((s:ℝ)*d*Real.log (shellCutoff X j))) *
        fiberMoment hk hs β * (u^(omega s) * Real.exp ((1/10:ℝ)*2^j)) := by
  classical
  let z := shellCutoff X j
  have hX : 1 ≤ X := hx.le
  have hz : 1 < z := Real.one_lt_rpow hx (by positivity : 0 < (1/100:ℝ)/(2:ℝ)^j)
  have hzX : z ≤ X^(1/100:ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  by_cases hne : T.Nonempty
  · let v (n : ℕ) := roughPart n ⌊z⌋₊ / d
    have hfac {n : ℕ} (hn : n ∈ T) : s*(d*v n) = n := by
      rw [show d*v n = roughPart n ⌊z⌋₊ from Nat.mul_div_cancel' (hT n hn).2.2.2,← (hT n hn).2.2.1]
      exact smooth_mul_rough (hT n hn).1 _
    have hco {n : ℕ} (hn : n ∈ T) : s.Coprime (roughPart n ⌊z⌋₊) := by
      rw [← (hT n hn).2.2.1]; exact coprime_smooth_rough n ⌊z⌋₊
    obtain ⟨w,hw⟩ := hne
    have hds := ((hco hw).of_dvd_right (hT w hw).2.2.2).symm
    let V := T.image v
    have hV (b : ℕ) (hb : b ∈ V) : 0 < b ∧ (b : ℝ) ≤ X/((s:ℝ)*d) ∧ b.Coprime s ∧
        ∀ p : ℕ, p.Prime → p ∣ b → z < (p:ℝ) := by
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hb
      have hf := hfac hn
      have hnn := (hT n hn).1
      have hsd : 0 < (s : ℝ)*d := by positivity
      have hr : d*v n = roughPart n ⌊z⌋₊ := Nat.mul_div_cancel' (hT n hn).2.2.2
      have hdv : v n ∣ roughPart n ⌊z⌋₊ := hr ▸ dvd_mul_left _ _
      refine ⟨Nat.pos_of_ne_zero (fun he => by simp [he] at hf; omega), ?_, ((hco hn).of_dvd_right hdv).symm, ?_⟩
      · apply (le_div_iff₀ hsd).mpr
        have hcast : (s:ℝ)*((d:ℝ)*(v n:ℝ)) = (n:ℝ) := by exact_mod_cast hf
        linarith only [(show (v n:ℝ)*((s:ℝ)*d) = n by linarith only [hcast]),(hT n hn).2.1]
      · intro p hp hpb
        have hlt : ⌊z⌋₊ < p := of_decide_eq_true (prime_dvd_filtered (n := n)
          (f := fun x => decide (⌊z⌋₊ < x)) hp (hpb.trans hdv))
        exact (Nat.floor_lt (by linarith : 0 ≤ z)).mp hlt

    have hsr : (0:ℝ) < s := by exact_mod_cast hs
    have hdr : (0:ℝ) < d := by exact_mod_cast hd
    have hfull : (s:ℝ)*d*(X/((s:ℝ)*d)) ≤ X := by
      apply le_of_eq
      field_simp
    have ha := rough_fiber_moment hk hs hd hds V (X/((s:ℝ)*d)) z X β hβ hX
      (by positivity) hz hfull hzX hYX hV
    change (∑ b ∈ T.image v, (t k (s*(d*b)) : ℝ)^β) ≤ _ at ha
    have hinj : ∀ a ∈ T, ∀ b ∈ T, v a = v b → a = b := fun a ha b hb he =>
      (hfac ha).symm.trans ((congrArg (fun x => s*(d*x)) he).trans (hfac hb))
    rw [sum_image hinj] at ha
    have hsum : (∑ n ∈ T, (t k (s*(d*v n)) : ℝ)^β) = ∑ n ∈ T, (t k n : ℝ)^β :=
      sum_congr rfl fun _ hn => by rw [hfac hn]
    rw [hsum] at ha
    have hw (n : ℕ) (hn : n ∈ T) :
        u^(omega n) ≤ u^(omega s)*Real.exp ((1/10:ℝ)*2^j) := by
      let r := roughPart n ⌊z⌋₊
      have hf : s*r=n := by rw [← (hT n hn).2.2.1]; exact smooth_mul_rough (hT n hn).1 ⌊z⌋₊
      have hr : 0 < r := by
        apply Nat.pos_of_ne_zero
        intro h
        have hz0 : 0 = n := by simpa only [h,Nat.mul_zero] using hf
        exact (hT n hn).1.ne' hz0.symm
      have hrX : (r:ℝ) ≤ X := by
        apply le_trans _ (hT n hn).2.1
        exact_mod_cast Nat.le_of_dvd (hT n hn).1 (hf ▸ dvd_mul_left r s)
      have hrp (p : ℕ) (hp : p ∈ r.primeFactors) : z ≤ (p:ℝ) := by
        obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
        have hh := of_decide_eq_true (prime_dvd_filtered (n := n)
          (f := fun x => decide (⌊z⌋₊ < x)) hpr hpd)
        exact ((Nat.floor_lt (by linarith : 0 ≤ z)).mp hh).le
      rw [← hf,omega_coprime_mul (hco hn),pow_add]
      exact mul_le_mul_of_nonneg_left (adaptive_tilt_cost hr X hx j hrX hrp hu hlogu) (by positivity)
    let K := u^(omega s)*Real.exp ((1/10:ℝ)*2^j)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    calc
      _ ≤ ∑ n∈T, (t k n:ℝ)^β*K := sum_le_sum (fun n hn =>
        mul_le_mul_of_nonneg_left (hw n hn) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ = (∑ n∈T, (t k n:ℝ)^β)*K := (sum_mul ..).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_right ha hK).trans_eq (by
        dsimp only [K,z] at *
        rw [Real.rpow_add (zero_lt_one.trans hx), Real.rpow_one]
        ring)
  · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
    unfold fiberMoment
    have hlog := Real.log_pos hz
    change 0 ≤ 3 * X^(1+β) / ((s:ℝ)*d*Real.log z) * _ * _
    positivity

end
end Erdos394.WeightedUpper

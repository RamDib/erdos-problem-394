import Erdos394
import WeightedConcentration

/-! The arithmetic tilts and the weighted sampling law from §3 and Corollary 4.
The transfer theorem is explicitly conditional on a two-sided estimate at the
origin and the weighted **upper** estimates near the origin. -/
noncomputable section
open Filter Finset
open scoped BigOperators Topology
namespace Erdos394.Weighted

def omega (n : ℕ) : ℕ := n.primeFactors.card
def wsum (k X : ℕ) (β u : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 X, (t k n : ℝ)^β * u^(omega n)
def wscale (k : ℕ) (x β u : ℝ) : ℝ :=
  x^(1+β) * (Real.log x)^(u / (k:ℝ)^β - 1)

theorem wsum_one_one (k X : ℕ) : wsum k X 1 1 =
    ∑ n ∈ Icc 1 X, (t k n : ℝ) := by simp [wsum]
theorem wsum_zero_one (k X : ℕ) : wsum k X 0 1 = X := by simp [wsum, Nat.card_Icc]

def probWeight (k X n : ℕ) : ℝ := (t k n : ℝ) / wsum k X 1 1
def obs (k X n : ℕ) (u v : ℝ) : ℝ :=
  u*(omega n : ℝ) + v*Real.log ((t k n : ℝ)/(X:ℝ))
def exponent (k : ℕ) (u v a : ℝ) : ℝ :=
  (Real.exp (a*(u-v*Real.log (k:ℝ)))-1)/(k:ℝ)

/-- The exact finite moment identity, including the X-normalization. -/
theorem finite_mgf (k X : ℕ) (hk : 0 < k) (hX : 0 < X) (u v a : ℝ) :
    ∑ n ∈ Icc 1 X, probWeight k X n * Real.exp (a*obs k X n u v) =
      wsum k X (1+a*v) (Real.exp (a*u)) / wsum k X 1 1 / (X:ℝ)^(a*v) := by
  have hX' : 0 < (X:ℝ) := by exact_mod_cast hX
  unfold wsum
  rw [sum_div, sum_div]
  apply sum_congr rfl
  intro n hn
  have ht : 0 < (t k n : ℝ) := by
    exact_mod_cast (t_spec hk (show 0<n by have := (mem_Icc.mp hn).1; omega)).1
  unfold obs probWeight
  rw [show a*(u*(omega n:ℝ) + v*Real.log ((t k n:ℝ)/X)) =
        (omega n:ℝ)*(a*u) + Real.log ((t k n:ℝ)/X)*(a*v) by ring,
      Real.exp_add, Real.exp_nat_mul,
      ← Real.rpow_def_of_pos (div_pos ht hX'), Real.div_rpow ht.le hX'.le,
      Real.rpow_add ht,Real.rpow_one]
  unfold wsum
  ring

theorem scale_mgf (k : ℕ) (hk : 0<k) (x : ℝ) (hx : 1<x) (u v a : ℝ) :
    wscale k x (1+a*v) (Real.exp (a*u)) / wscale k x 1 1 / x^(a*v) =
      Real.exp (exponent k u v a * Real.log (Real.log x)) := by
  have hx₀ := lt_trans zero_lt_one hx
  have hl := Real.log_pos hx
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast hk
  have hpow : x^(1+(1+a*v)) = x^(1+(1:ℝ)) * x^(a*v) := by
    rw [← Real.rpow_add hx₀]; ring_nf
  have hexp : Real.exp (a*u)/(k:ℝ)^(1+a*v) - 1/(k:ℝ) = exponent k u v a := by
    unfold exponent
    rw [Real.rpow_add hk₀, Real.rpow_one, Real.rpow_def_of_pos hk₀,
      show a*(u-v*Real.log (k:ℝ)) = a*u - Real.log (k:ℝ)*(a*v) by ring,Real.exp_sub]
    field_simp; ring
  unfold wscale
  rw [hpow, Real.rpow_one (k:ℝ)]
  have hr (z : ℝ) : (Real.log x)^z ≠ 0 := (Real.rpow_pos_of_pos hl _).ne'
  have hp (z : ℝ) : x^z ≠ 0 := (Real.rpow_pos_of_pos hx₀ _).ne'
  calc
    _ = (Real.log x)^(Real.exp (a*u)/(k:ℝ)^(1+a*v)-1) /
          (Real.log x)^(1/(k:ℝ)-1) := by field_simp; ring
    _ = (Real.log x)^(exponent k u v a) := by
      rw [← Real.rpow_sub hl, ← hexp]; congr 1; ring
    _ = _ := by rw [Real.rpow_def_of_pos hl]; congr 1; ring

/-- The denominator in the t-weighted sampling law is strictly positive for
positive k and X. -/
theorem wsum_pos (k X : ℕ) (hk : 0<k) (hX : 0<X) : 0 < wsum k X 1 1 := by
  rw [wsum_one_one]
  have hin : 1 ∈ Icc 1 X := mem_Icc.mpr ⟨le_rfl,hX⟩
  have hh : 0 < (t k 1:ℝ) := by exact_mod_cast (t_spec hk (by decide : 0 < 1)).1
  exact lt_of_lt_of_le hh (single_le_sum (fun i _ => Nat.cast_nonneg (t k i)) hin)

theorem mass_one (k X : ℕ) (hk : 0<k) (hX : 0<X) :
    ∑ n ∈ Icc 1 X, probWeight k X n = 1 := by
  simp only [probWeight, ← sum_div,← wsum_one_one,div_self (wsum_pos k X hk hX).ne']

theorem deriv_exponent (k : ℕ) (u v : ℝ) :
    HasDerivAt (exponent k u v) ((u-v*Real.log (k:ℝ))/(k:ℝ)) 0 := by
  have hh := ((hasDerivAt_id (0:ℝ)).mul_const (u-v*Real.log (k:ℝ))).exp
  simpa [exponent] using (hh.sub_const 1).div_const (k:ℝ)

/-- A local version of (3.1). Only upper estimates are needed off the origin. -/
def localWeightedUpper (k : ℕ) (δ τ : ℝ) : Prop :=
  ∀ β u : ℝ, 0 ≤ β → β ≤ 1+δ → 0 < u → |Real.log u| ≤ τ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, wsum k X β u ≤ C*wscale k X β u

theorem wscale_pos (k : ℕ) {x : ℝ} (hx : 1<x) (β u : ℝ) :
    0 < wscale k x β u :=
  mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hx) _) (Real.rpow_pos_of_pos (Real.log_pos hx) _)

/-- A neighborhood of zero along any fixed bivariate tilt stays inside the
parameter box of (3.1). -/
theorem box_radius (u v δ τ : ℝ) (hδ : 0<δ) (hτ : 0<τ) :
    ∃ r : ℝ, 0<r ∧ ∀ a : ℝ, |a| < r →
      0 ≤ 1+a*v ∧ 1+a*v ≤ 1+δ ∧ |Real.log (Real.exp (a*u))| ≤ τ := by
  let m := min 1 (min δ τ)
  let d := 1+|u|+|v|
  have hd : 0<d := by dsimp [d]; positivity
  have hm : 0<m := lt_min zero_lt_one (lt_min hδ hτ)
  refine ⟨m/d,div_pos hm hd,?_⟩
  intro a ha
  have h := (lt_div_iff₀ hd).mp ha
  have hu : |a*u| < m := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left
    (show |u| ≤ d by dsimp [d]; linarith [abs_nonneg v]) (abs_nonneg _)).trans_lt h
  have hv : |a*v| < m := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left
    (show |v| ≤ d by dsimp [d]; linarith [abs_nonneg u]) (abs_nonneg _)).trans_lt h
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmδ : m ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hmτ : m ≤ τ := (min_le_right _ _).trans (min_le_right _ _)
  rw [Real.log_exp]
  exact ⟨by linarith [(abs_lt.mp hv).1],by linarith [(abs_lt.mp hv).2],hu.le.trans hmτ⟩

/-- The arithmetic weighted moment estimate (3.1), together with the ordinary
lower bound at (1,1), implies the concentration result for every fixed real
linear combination of the two observables of Corollary 4. The two separate
estimates are (u,v)=(1,0) and (0,1). -/
theorem corollary4_of_local_weighted_upper (k : ℕ) (hk : 0<k)
    (δ τ : ℝ) (hδ : 0<δ) (hτ : 0<τ) (hU : localWeightedUpper k δ τ)
    (hLower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * wscale k X 1 1 ≤ wsum k X 1 1)
    (u v ε : ℝ) (hε : 0<ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ i ∈ (Icc 1 X).filter (fun i =>
        ε ≤ |obs k X i u v / Real.log (Real.log X) - (u-v*Real.log (k:ℝ))/(k:ℝ)|),
          probWeight k X i) ≤ C * (Real.log X)^(-c) := by
  classical
  obtain ⟨r,hr,hbox⟩ := box_radius u v δ τ hδ hτ
  obtain ⟨c₀,hc₀,hbase⟩ := hLower
  have hlarge : ∀ᶠ X : ℕ in atTop, 1 < (X:ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop 1
  have hL : ∀ᶠ X : ℕ in atTop, 0 < Real.log (Real.log X) :=
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  have hw (X i : ℕ) (_ : i ∈ Icc 1 X) : 0 ≤ probWeight k X i := by
    unfold probWeight; rw [wsum_one_one]; positivity
  obtain ⟨c,C,hc,hC,hdev⟩ := concentration_from_laplace
    (fun X => Icc 1 X) (probWeight k) (fun X i => obs k X i u v)
    (fun x => Real.log (Real.log x)) (exponent k u v) _
    r hr (deriv_exponent k u v) (by simp [exponent]) hw hL
    (fun a ha => by
      obtain ⟨hp,hq,ht⟩ := hbox a ha
      obtain ⟨A,hA,hup⟩ := hU (1+a*v) (Real.exp (a*u)) hp hq (Real.exp_pos _) ht
      refine ⟨A/c₀,div_pos hA hc₀,?_⟩
      filter_upwards [hup,hbase,hlarge] with X hU' hB hx
      have hx₀ : 0 < (X:ℝ) := lt_trans zero_lt_one hx
      have hn : 0<X := by exact_mod_cast hx₀
      rw [finite_mgf k X hk hn,← scale_mgf k hk _ hx]
      have hs := wscale_pos k hx (1+a*v) (Real.exp (a*u))
      have hbasepos := wscale_pos k hx 1 1
      calc
        _ ≤ ((A*wscale k X (1+a*v) (Real.exp (a*u))) /
            (c₀*wscale k X 1 1)) / (X:ℝ)^(a*v) := by
          apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos hx₀ _).le
          apply div_le_div_of_nonneg_left ((mul_pos hA hs).le) (mul_pos hc₀ hbasepos) hB |>.trans' _
          exact div_le_div_of_nonneg_right hU' (wsum_pos k X hk hn).le
        _ = _ := by ring) ε hε
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hdev,hlarge] with X hX hx
  simpa [Real.rpow_def_of_pos (Real.log_pos hx),mul_comm (Real.log (Real.log (X:ℝ)))] using hX

#print axioms corollary4_of_local_weighted_upper
end Erdos394.Weighted

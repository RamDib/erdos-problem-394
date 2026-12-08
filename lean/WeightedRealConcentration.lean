import WeightedFullOrder

/-! Corollary 4 at an arbitrary real cutoff X. The arithmetic distribution has
support 1 ≤ n ≤ floor X; the observable and its normalization use X itself. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace Erdos394.Weighted

def obsReal (k : ℕ) (X : ℝ) (n : ℕ) (u v : ℝ) : ℝ :=
  u*(omega n : ℝ) + v*Real.log ((t k n : ℝ)/X)

private theorem floor_logs {X : ℝ} (hX : 4≤X) :
    let n := (⌊X⌋₊:ℝ)
    0<n ∧ 0<Real.log n ∧ n≤X ∧
    0≤Real.log X-Real.log n ∧ Real.log X-Real.log n≤Real.log 2 ∧
    0≤Real.log (Real.log X)-Real.log (Real.log n) ∧
    Real.log (Real.log X)-Real.log (Real.log n)≤Real.log 2 ∧ Real.log X≤2*Real.log n := by
  let n := (⌊X⌋₊:ℝ)
  have hn2 : (2:ℝ)≤n := by dsimp only [n]; exact_mod_cast (Nat.le_floor (by norm_num;linarith : ((2:ℕ):ℝ)≤X))
  have hnX : n≤X := Nat.floor_le (by linarith)
  have hp : 0<n := by linarith
  have hx : 0<X := by linarith
  have hXn : X≤2*n := by have h := Nat.lt_floor_add_one X; change X<n+1 at h; linarith
  have ln := Real.log_pos (by linarith : 1<n)
  have lX := Real.log_pos (by linarith : 1<X)
  have lnX := Real.log_le_log hp hnX
  have hd := Real.log_le_log hx hXn
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hp.ne'] at hd
  have lXn := Real.log_le_log hx (by nlinarith : X≤n^2)
  rw [Real.log_pow] at lXn
  have hl : Real.log X ≤ 2*Real.log n := by simpa using lXn
  have hh := Real.log_le_log lX hl
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) ln.ne'] at hh
  exact ⟨hp,ln,hnX,sub_nonneg.mpr lnX,by linarith,sub_nonneg.mpr (Real.log_le_log ln lnX),by linarith,hl⟩

private theorem perturb_good {T S L l a d e Q : ℝ} (hL : 0<L) (hl : 0<l) (hL' : l≤L)
    (hd : T=S+d) (hd' : |d|≤Q) (hshift : |a| *(L-l)+Q < (e/2)*L)
    (hg : |S/l-a|<e/2) (he : 0<e) : |T/L-a|<e := by
  have hx : |S-a*l| < (e/2)*l := by
    rw [show S-a*l=(S/l-a)*l by field_simp; ring, abs_mul, abs_of_pos hl]
    exact mul_lt_mul_of_pos_right hg hl
  have htmp : |T-a*L| ≤ |S-a*l| + |d| + |a| *(L-l) := by
    rw [show T-a*L=(S-a*l)+d+(-a)*(L-l) by rw [hd]; ring]
    exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) (by rw [abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hL')]))
  have hV : |T-a*L| < e*L := by
    have hy := mul_le_mul_of_nonneg_left hL' (by linarith : 0≤e/2)
    linarith
  rw [show T/L-a=(T-a*L)/L by field_simp; ring,abs_div,abs_of_pos hL]
  exact (div_lt_iff₀ hL).mpr hV

/-- Literal two-sided logarithmic concentration for the real parameter X in
the paper, and in fact for every real linear combination of the two coordinates. -/
theorem weighted_real_quantitative_concentration (k : ℕ) (hk : 2≤k)
    (u v ε : ℝ) (hε : 0<ε) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ X : ℝ in atTop,
      (∑ i ∈ (Icc 1 ⌊X⌋₊).filter (fun i =>
        ε ≤ |obsReal k X i u v / Real.log (Real.log X) - (u-v*Real.log (k:ℝ))/(k:ℝ)|),
        probWeight k ⌊X⌋₊ i) ≤ C*(Real.log X)^(-c) := by
  classical
  let a := (u-v*Real.log (k:ℝ))/(k:ℝ)
  let W := (|a|+|v|)*Real.log 2
  obtain ⟨c,C,hc,hC,hdata⟩ := weighted_quantitative_concentration k hk u v (ε/2) (by linarith)
  refine ⟨c,C*2^c,hc,by positivity,?_⟩
  have hfar := (tendsto_nat_floor_atTop (α:=ℝ)).eventually hdata
  have hL := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop (2*W/ε)
  have hN := ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop (α:=ℝ)))).eventually_gt_atTop (0:ℝ)
  filter_upwards [hfar,hL,hN,eventually_ge_atTop (4:ℝ)] with X hf hlarge hpos hx
  let n := ⌊X⌋₊
  let L := Real.log (Real.log X)
  let l := Real.log (Real.log n)
  change 2*W/ε<L at hlarge
  change 0<l at hpos
  obtain ⟨hn,ln,hnX,d0,d2,ll0,ll2,hl⟩ := floor_logs hx
  have hlL : l≤L := sub_nonneg.mp ll0
  have hL0 := lt_of_lt_of_le hpos hlL
  have Wbound : W<ε/2*L := by have h := (div_lt_iff₀ hε).mp hlarge; linarith
  have hinc : ((Icc 1 n).filter (fun i =>
      ε ≤ |obsReal k X i u v/L-a|)) ⊆
      ((Icc 1 n).filter (fun i => ε/2 ≤ |obs k n i u v/l-a|)) := by
    intro i hi
    obtain ⟨him,hdev⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨him,?_⟩
    by_contra! hgood
    have hi₀ : 0 < i := (mem_Icc.mp him).1
    have ht : 0<(t k i:ℝ) := by exact_mod_cast (t_spec (by omega : 0<k) hi₀).1
    have hd : obsReal k X i u v = obs k n i u v + v*(Real.log n-Real.log X) := by
      unfold obsReal obs
      rw [Real.log_div ht.ne' (by linarith : X≠0),Real.log_div ht.ne' hn.ne']
      ring
    have habs : |v*(Real.log n-Real.log X)| ≤ |v| *Real.log 2 := by
      rw [abs_mul,abs_sub_comm,abs_of_nonneg d0]
      exact mul_le_mul_of_nonneg_left d2 (abs_nonneg _)
    have hs : |a| *(L-l)+|v| *Real.log 2 < ε/2*L := by
      apply lt_of_le_of_lt _ Wbound
      dsimp only [W]; rw [add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left ll2 (abs_nonneg a)) _
    exact (not_lt_of_ge hdev) (perturb_good hL0 hpos hlL hd habs hs hgood hε)
  have hin := sum_le_sum_of_subset_of_nonneg hinc (fun i _ _ => (by
    unfold probWeight; rw [wsum_one_one]; positivity : 0≤probWeight k n i))
  apply (hin.trans hf).trans
  have cc : (Real.log X)^c ≤ (2:ℝ)^c*(Real.log n)^c := by
    rw [← Real.mul_rpow (by norm_num) ln.le]
    exact Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hl hc.le
  rw [Real.rpow_neg ln.le,Real.rpow_neg (Real.log_nonneg (by linarith : 1≤X))]
  have lp := Real.rpow_pos_of_pos ln c
  have xp := Real.rpow_pos_of_pos (Real.log_pos (by linarith : 1<X)) c
  rw [← div_eq_mul_inv,← div_eq_mul_inv]
  apply (div_le_div_iff₀ lp xp).mpr
  exact (mul_le_mul_of_nonneg_left cc hC.le).trans_eq (mul_assoc _ _ _).symm

/-- Literal convergence in probability as the real cutoff tends to infinity. -/
theorem weighted_real_convergence (k : ℕ) (hk : 2≤k) (u v ε : ℝ) (hε : 0<ε) :
    Tendsto (fun X : ℝ => ∑ i ∈ (Icc 1 ⌊X⌋₊).filter (fun i =>
      ε ≤ |obsReal k X i u v / Real.log (Real.log X) - (u-v*Real.log (k:ℝ))/(k:ℝ)|),
      probWeight k ⌊X⌋₊ i) atTop (𝓝 0) := by
  obtain ⟨c,C,hc,_,h⟩ := weighted_real_quantitative_concentration k hk u v ε hε
  have ht := ((tendsto_rpow_neg_atTop hc).comp Real.tendsto_log_atTop).const_mul C
  apply squeeze_zero' _ h (by simpa only [mul_zero,Function.comp_apply] using ht)
  exact Eventually.of_forall fun X => sum_nonneg fun i _ =>
    div_nonneg (Nat.cast_nonneg _) (by rw [wsum_one_one]; positivity)

#print axioms weighted_real_quantitative_concentration
#print axioms weighted_real_convergence
end Erdos394.Weighted

import WeightedPaperWindow
import WeightedUpperFinal

/-! The full weighted statement and its concentration corollary. -/
open Filter Finset
open scoped Topology
noncomputable section
namespace Erdos394.Weighted

private def lowFactor (a : ℝ) : ℝ := (1/2 : ℝ) ^ max a 0
private def highFactor (a : ℝ) : ℝ := (1/2 : ℝ) ^ min a 0

private theorem scale_factor_on_half {x y : ℝ} (hx : 0 < x)
    (hxy : x/2 ≤ y) (hyx : y ≤ x) (a : ℝ) :
    lowFactor a * x^a ≤ y^a ∧ y^a ≤ highFactor a * x^a := by
  let t := y/x
  have ht : (1/2 : ℝ) ≤ t := (le_div_iff₀ hx).2 (by linarith)
  have ht1 : t ≤ 1 := (div_le_one hx).2 hyx
  have htp : 0 < t := (by norm_num : (0:ℝ)<1/2).trans_le ht
  have he : y^a = t^a*x^a := by
    rw [← Real.mul_rpow htp.le hx.le]
    rw [show t*x = y by dsimp [t]; field_simp]
  have hpos : 0 ≤ x^a := Real.rpow_nonneg hx.le _
  rw [he]
  constructor <;> apply mul_le_mul_of_nonneg_right _ hpos
  · by_cases ha : 0 ≤ a
    · simpa [lowFactor, max_eq_left ha] using Real.rpow_le_rpow (by norm_num) ht ha
    · simpa [lowFactor, max_eq_right (le_of_not_ge ha)] using
        (Real.rpow_le_rpow_of_exponent_nonpos htp ht1 (le_of_not_ge ha))
  · by_cases ha : 0 ≤ a
    · simpa [highFactor, min_eq_right ha] using Real.rpow_le_rpow htp.le ht1 ha
    · simpa [highFactor, min_eq_left (le_of_not_ge ha)] using
        (Real.rpow_le_rpow_of_exponent_nonpos (by norm_num) ht (le_of_not_ge ha))

private theorem weighted_real_cutoff {k : ℕ} {β u : ℝ}
    (h : ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop,
      c * wscale k n β u ≤ wsum k n β u ∧ wsum k n β u ≤ C * wscale k n β u) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ X : ℝ in atTop,
      c * wscale k X β u ≤ wsum k ⌊X⌋₊ β u ∧ wsum k ⌊X⌋₊ β u ≤ C * wscale k X β u := by
  obtain ⟨c,C,hc,hC,hh⟩ := h
  let a : ℝ := 1+β
  let b : ℝ := u/(k:ℝ)^β-1
  have hlow (v : ℝ) : 0 < lowFactor v := Real.rpow_pos_of_pos (by norm_num) _
  have hhigh (v : ℝ) : 0 < highFactor v := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨c*(lowFactor a*lowFactor b), C*(highFactor a*highFactor b),
    mul_pos hc (mul_pos (hlow _) (hlow _)), mul_pos hC (mul_pos (hhigh _) (hhigh _)), ?_⟩
  have hh' := (tendsto_nat_floor_atTop (α := ℝ)).eventually hh
  filter_upwards [hh', eventually_ge_atTop (4:ℝ)] with X hX h4
  let n : ℝ := (⌊X⌋₊ : ℕ)
  have hnX : n ≤ X := Nat.floor_le (by linarith)
  have hn2 : 2 ≤ n := by
    change (2:ℝ) ≤ (⌊X⌋₊ : ℕ)
    exact_mod_cast (Nat.le_floor (by norm_num; linarith : ((2:ℕ):ℝ) ≤ X))
  have hXn : X ≤ 2*n := by
    have hlf := Nat.lt_floor_add_one X
    change X < n+1 at hlf
    linarith
  have hp : 0 < X := by linarith
  have hnp : 0 < n := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hlogX : Real.log n ≤ Real.log X := Real.log_le_log hnp hnX
  have hloghalf : Real.log X/2 ≤ Real.log n := by
    have hz := Real.log_le_log hp (show X ≤ n^2 by nlinarith)
    rw [Real.log_pow] at hz
    norm_num at hz
    linarith
  obtain ⟨hA,hA'⟩ := scale_factor_on_half hp (by linarith : X/2 ≤ n) hnX a
  obtain ⟨hB,hB'⟩ := scale_factor_on_half hlog hloghalf hlogX b
  have hscale : (lowFactor a*lowFactor b)*wscale k X β u ≤ wscale k n β u := by
    change (lowFactor a*lowFactor b)*(X^a*(Real.log X)^b) ≤ n^a*(Real.log n)^b
    rw [show (lowFactor a*lowFactor b)*(X^a*(Real.log X)^b) =
      (lowFactor a*X^a)*(lowFactor b*(Real.log X)^b) by ring]
    exact mul_le_mul hA hB (mul_nonneg (hlow _).le (Real.rpow_nonneg hlog.le _))
      (Real.rpow_nonneg hnp.le _)
  have hscale' : wscale k n β u ≤ (highFactor a*highFactor b)*wscale k X β u := by
    change n^a*(Real.log n)^b ≤
      (highFactor a*highFactor b)*(X^a*(Real.log X)^b)
    rw [show (highFactor a*highFactor b)*(X^a*(Real.log X)^b) =
      (highFactor a*X^a)*(highFactor b*(Real.log X)^b) by ring]
    exact mul_le_mul hA' hB' (Real.rpow_nonneg hlogn.le _)
      (mul_nonneg (hhigh _).le (Real.rpow_nonneg hp.le _))
  constructor
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hscale hc.le).trans hX.1
  · rw [mul_assoc]
    exact hX.2.trans (mul_le_mul_of_nonneg_left hscale' hC.le)

/-- The manuscript's two-sided weighted order, with a real cutoff (3.1). -/
theorem weighted_order_literal (k : ℕ) (hk : 2≤k) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ ∀ β u : ℝ, 0≤β → β≤1+δ → 0<u →
      |Real.log u|≤1/1000 →
        ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ X : ℝ in atTop,
          c*wscale k X β u ≤ wsum k ⌊X⌋₊ β u ∧
          wsum k ⌊X⌋₊ β u ≤ C*wscale k X β u := by
  obtain ⟨δ,hδ,hδ1,hU⟩ := local_weighted_upper k hk
  refine ⟨δ,hδ,hδ1,fun β u hβ hβδ hu hlu => ?_⟩
  exact weighted_real_cutoff (weighted_order_of_local_upper
    (by omega : 0<k) hδ1 hU hβ hβδ hu hlu)

/-- The manuscript's concentration bound, including both coordinate choices,
with an explicit negative power of the logarithm. -/
theorem weighted_quantitative_concentration (k : ℕ) (hk : 2≤k)
    (u v ε : ℝ) (hε : 0<ε) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ i ∈ (Icc 1 X).filter (fun i =>
        ε ≤ |obs k X i u v / Real.log (Real.log X) - (u-v*Real.log (k:ℝ))/(k:ℝ)|),
        probWeight k X i) ≤ C*(Real.log X)^(-c) := by
  obtain ⟨δ,hδ,_,hU⟩ := local_weighted_upper k hk
  exact quantitative_tails_of_weighted_upper k hk δ (1/1000) hδ (by norm_num) hU u v ε hε

#print axioms weighted_order_literal
#print axioms weighted_quantitative_concentration
end Erdos394.Weighted

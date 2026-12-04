import CRTFourthMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Finset Filter
open scoped Topology BigOperators
namespace Erdos394.CRTFourthMoment

/-- A column word lies in the fixed-pattern class when every frequent letter
belongs to S. No bound on the class cardinality is assumed. -/
noncomputable def frequentClass {B : Type*} [Fintype B] [DecidableEq B]
    (m : ℕ) (S : Finset B) (η : ℝ) : Finset (Fin m → B) := by
  classical
  exact univ.filter fun f => ∀ b, η * m / Fintype.card B ≤
    ((univ.filter fun i => f i = b).card : ℝ) → b ∈ S

private theorem tilt_sum {B : Type*} [Fintype B] [DecidableEq B]
    (S : Finset B) (m : ℕ) (u : ℝ) :
    (∑ f : Fin m → B, u ^ (univ.filter fun i => f i ∉ S).card) =
      ((S.card : ℝ) + (Sᶜ.card : ℝ)*u)^m := by
  classical
  let w (b : B) : ℝ := if b ∉ S then u else 1
  have hprod (f : Fin m → B) : (∏ i, w (f i)) = u ^ (univ.filter fun i => f i ∉ S).card := by
    simp only [w, ← Finset.prod_filter, prod_const]
  have hsum : (∑ b, w b) = (S.card : ℝ) + (Sᶜ.card : ℝ)*u := by
    rw [← Finset.sum_add_sum_compl S]
    have hgood : (∑ b ∈ S, w b) = ∑ _b ∈ S, (1 : ℝ) := by
      apply sum_congr rfl
      intro b hb
      simp [w,hb]
    have hout : (∑ b ∈ Sᶜ, w b) = ∑ _b ∈ Sᶜ, u := by
      apply sum_congr rfl
      intro b hb
      simp [w,mem_compl.mp hb]
    simp [hgood,hout]
  simp_rw [← hprod]
  rw [← Fintype.prod_sum]
  simp [hsum]

theorem frequentClass_card_tilt {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    (S : Finset B) (m : ℕ) {u η : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hη : 0 < η) :
    ((frequentClass m S η).card : ℝ) ≤
      (((S.card : ℝ) + (Sᶜ.card : ℝ)*u) / u^η)^m := by
  classical
  rcases m with _ | m
  · simpa using (Nat.cast_le.mpr (card_le_univ (frequentClass 0 S η)) : ((frequentClass 0 S η).card : ℝ) ≤ (Fintype.card (Fin 0 → B) : ℝ))
  let n := m+1
  let C := frequentClass n S η
  let bad (f : Fin n → B) := (univ.filter fun i => f i ∉ S).card
  have hsmall (f) (hf : f ∈ C) : (bad f : ℝ) ≤ η*n := by
    have hmem : ∀ b, η * n / Fintype.card B ≤ ((univ.filter fun i => f i = b).card : ℝ) → b ∈ S :=
      (mem_filter.mp hf).2
    haveI : Nonempty (Fin n) := ⟨⟨0,Nat.zero_lt_succ m⟩⟩
    apply le_trans _ (by simpa only [Fintype.card_fin] using (infrequent_columns_card_lt f hη).le)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    simp only [mem_filter,mem_univ,true_and] at *
    exact lt_of_not_ge (fun h => hi (hmem (f i) h))
  have hlower (f) (hf : f ∈ C) : (u^η)^n ≤ u^(bad f) := by
    rw [← Real.rpow_mul_natCast hu.le, ← Real.rpow_natCast u (bad f)]
    exact Real.rpow_le_rpow_of_exponent_ge hu hu' (hsmall f hf)
  change (C.card : ℝ) ≤ (_ / _)^n
  rw [div_pow,le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hu _) _)]
  calc
    _ = ∑ _f ∈ C, (u^η)^n := by simp
    _ ≤ ∑ f ∈ C, u^(bad f) := sum_le_sum hlower
    _ ≤ ∑ f, u^(bad f) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := tilt_sum S n u

/-- Uniform in m, the class with at most T allowed frequent patterns has
growth strictly below any prescribed R>T, after fixing the frequency cutoff.
Both the cutoff and the decay depend only on the alphabet size, T and R. -/
theorem frequentClass_exponential_gap {A T : ℕ} {R : ℝ} (hTR : (T : ℝ) < R) :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (B : Type*) [Fintype B] [DecidableEq B] [Nonempty B], Fintype.card B ≤ A →
      ∀ S : Finset B, S.card ≤ T → ∀ m : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ η →
        ((frequentClass m S δ).card : ℝ) ≤ (R*ρ)^m := by
  let u := min (1/2 : ℝ) ((R-T)/(2*((A : ℝ)+1)))
  have hR : 0 < R := (Nat.cast_nonneg T).trans_lt hTR
  have hu : 0 < u := lt_min (by norm_num) (div_pos (sub_pos.mpr hTR) (by positivity))
  have hu1 : u ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hx : u * (2*((A : ℝ)+1)) ≤ R-T :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let C := (T : ℝ) + (A : ℝ)*u
  have hC : C < R := by dsimp [C]; nlinarith
  have hlim : Tendsto (fun x : ℝ => R*u^x) (𝓝[>] (0 : ℝ)) (𝓝 R) := by
    have hc := (continuous_const.mul (Real.continuous_const_rpow hu.ne') :
      Continuous (fun x : ℝ => R*u^x))
    simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  obtain ⟨η,hη,hgap⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    (hlim.eventually (Ioi_mem_nhds hC))).exists
  have hη' : 0 < η := hη
  let b := C / u^η
  have hb : b < R := (div_lt_iff₀ (Real.rpow_pos_of_pos hu _)).mpr hgap
  let ρ := (1 + b/R)/2
  have hb0 : 0 ≤ b := by dsimp [b,C]; positivity
  have hbr := (div_lt_one hR).2 hb
  have heq : b/R * R = b := div_mul_cancel₀ _ hR.ne'
  refine ⟨η,ρ,hη',by dsimp [ρ]; positivity, by dsimp [ρ]; linarith,?_⟩
  intro B _ _ _ hA S hS m δ hδ hδη
  apply (frequentClass_card_tilt S m hu hu1 hδ).trans
  apply pow_le_pow_left₀ (by positivity)
  have hsc : (Sᶜ.card : ℝ) ≤ (A : ℝ) := by exact_mod_cast (card_le_univ Sᶜ).trans hA
  have hst : (S.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast hS
  have hb' : ((S.card : ℝ) + (Sᶜ.card : ℝ)*u)/u^δ ≤ b := by
    change _ ≤ C / u^η
    apply div_le_div₀ (show 0 ≤ C by dsimp [C]; positivity)
      (add_le_add hst (mul_le_mul_of_nonneg_right hsc hu.le)) (Real.rpow_pos_of_pos hu _)
    exact Real.rpow_le_rpow_of_exponent_ge hu hu1 hδη
  apply hb'.trans
  dsimp [ρ]
  nlinarith

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.frequentClass_card_tilt
#print axioms Erdos394.CRTFourthMoment.frequentClass_exponential_gap

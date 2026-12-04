import Erdos394
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Finite combinatorics and estimates for the CRT fourth moment

The coordinates represent distinct rows and a separate map records the row tested
by each occurrence. This module proves the grid and rank assertions and the finite
moment estimates. The per-tuple pivot probabilities and the construction of a
coupling from unit fractions to Haar measure are inputs to these estimates.
-/

open Finset
open scoped BigOperators

namespace Erdos394.CRTFourthMoment

noncomputable section

variable {K ι σ : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Projection to the retained coordinates. -/
def projection (S : Finset ι) : (ι → K) →ₗ[K] (↥S → K) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Vectors supported on the deleted coordinates. -/
def vanishingOn (S : Finset ι) : Submodule K (ι → K) :=
  LinearMap.ker (projection S)

/-- Rank of the retained row projections on the frequent-pattern span W. -/
def projectionRank (W : Submodule K (ι → K)) (S : Finset ι) : ℕ :=
  Module.finrank K (LinearMap.range ((projection S).comp W.subtype))

private def extendByZero (S : Finset ι) : (↥(Sᶜ) → K) →ₗ[K] ↥(vanishingOn (K := K) S) where
  toFun f := ⟨fun i => if hi : i ∈ Sᶜ then f ⟨i, hi⟩ else 0, by
    change (fun i : ↥S => if hi : (i : ι) ∈ Sᶜ then f ⟨i, hi⟩ else 0) = 0
    funext i
    simp [i.property]⟩
  map_add' f g := by
    ext i
    change (if hi : i ∈ Sᶜ then f ⟨i, hi⟩ + g ⟨i, hi⟩ else 0) =
      (if hi : i ∈ Sᶜ then f ⟨i, hi⟩ else 0) + (if hi : i ∈ Sᶜ then g ⟨i, hi⟩ else 0)
    by_cases hi : i ∈ Sᶜ <;> simp [hi]
  map_smul' a f := by
    ext i
    change (if hi : i ∈ Sᶜ then a * f ⟨i, hi⟩ else 0) =
      a * (if hi : i ∈ Sᶜ then f ⟨i, hi⟩ else 0)
    by_cases hi : i ∈ Sᶜ <;> simp [hi]

private theorem extendByZero_bijective (S : Finset ι) :
    Function.Bijective (extendByZero (K := K) S) := by
  constructor
  · intro f g hfg
    funext i
    have h := congrArg (fun v : vanishingOn (K := K) S => (v : ι → K) i) hfg
    have hi := mem_compl.mp i.property
    simpa [extendByZero, hi] using h
  · intro x
    refine ⟨fun i => (x : ι → K) i, ?_⟩
    ext i
    have hx : projection S (x : ι → K) = 0 := x.property
    by_cases hi : i ∈ S
    · have hxi : (x : ι → K) i = 0 := congrFun hx ⟨i, hi⟩
      simp [extendByZero, hi, hxi]
    · simp [extendByZero, hi]

theorem finrank_vanishingOn (S : Finset ι) :
    Module.finrank K (vanishingOn (K := K) S) = Sᶜ.card := by
  rw [← (LinearEquiv.ofBijective _ (extendByZero_bijective (K := K) S)).finrank_eq,
    Module.finrank_pi_fintype]
  simp

omit [Fintype ι] [DecidableEq ι] in
private theorem map_ker_restricted_eq (W : Submodule K (ι → K)) (S : Finset ι) :
    (LinearMap.ker ((projection S).comp W.subtype)).map W.subtype = W ⊓ vanishingOn S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, hz⟩
    exact ⟨⟨x, hx⟩, hz, rfl⟩

omit [DecidableEq ι] in
/-- The loss of rank is exactly the dimension of vectors in W supported on
the deleted coordinates. -/
theorem projection_rank_nullity (W : Submodule K (ι → K)) (S : Finset ι) :
    projectionRank W S + Module.finrank K (W ⊓ vanishingOn S : Submodule K (ι → K)) =
      Module.finrank K W := by
  let f := (projection S).comp W.subtype
  have h := (Submodule.equivMapOfInjective W.subtype W.subtype_injective (LinearMap.ker f)).finrank_eq
  rw [show (LinearMap.ker f).map W.subtype = W ⊓ vanishingOn S from map_ker_restricted_eq W S] at h
  exact h ▸ f.finrank_range_add_finrank_ker

theorem projection_rank_loss_le (W : Submodule K (ι → K)) (S : Finset ι) :
    Module.finrank K W ≤ Sᶜ.card + projectionRank W S := by
  have hn := projection_rank_nullity W S
  have hle := Submodule.finrank_mono (R := K)
    (inf_le_right : W ⊓ vanishingOn S ≤ vanishingOn S)
  rw [finrank_vanishingOn] at hle
  omega

/-- If omitting t occurrences loses exactly t ranks, exactly t coordinates
were deleted, and every row relation on W has coefficient zero there. -/
theorem tight_expansion_omits_no_relation
    [Fintype σ] [DecidableEq σ] (row : σ → ι) (hrow : Function.Surjective row)
    (tested : Finset σ) (W : Submodule K (ι → K)) :
    let S := tested.image row
    let t := testedᶜ.card
    Module.finrank K W ≤ t + projectionRank W S ∧
      (t + projectionRank W S = Module.finrank K W →
        Sᶜ.card = t ∧ vanishingOn S ≤ W ∧
          ∀ a : ι → K, (∀ x ∈ W, ∑ i, a i * x i = 0) → ∀ i ∉ S, a i = 0) := by
  dsimp only
  let S := tested.image row
  let t := testedᶜ.card
  have hsubset : Sᶜ ⊆ (testedᶜ).image row := by
    intro i hi
    obtain ⟨j, rfl⟩ := hrow i
    refine mem_image.mpr ⟨j, mem_compl.mpr ?_, rfl⟩
    intro hj
    exact (mem_compl.mp hi) (mem_image_of_mem row hj)
  have hcard : Sᶜ.card ≤ t := (card_le_card hsubset).trans card_image_le
  have hloss := projection_rank_loss_le W S
  change Module.finrank K W ≤ t + projectionRank W S ∧ _
  refine ⟨by omega, ?_⟩
  intro htight
  change t + projectionRank W S = Module.finrank K W at htight
  have heq : Sᶜ.card = t := by omega
  have hnull := projection_rank_nullity W S
  have hker : W ⊓ vanishingOn S = vanishingOn S := by
    apply Submodule.eq_of_le_of_finrank_le inf_le_right
    rw [finrank_vanishingOn, heq]
    omega
  have hW : vanishingOn S ≤ W := hker ▸ inf_le_left
  refine ⟨heq, hW, ?_⟩
  intro a ha i hi
  let e : ι → K := fun j => if j = i then 1 else 0
  have he : e ∈ vanishingOn S := by
    change projection S e = 0
    funext j
    have hji : (j : ι) ≠ i := fun h => hi (h ▸ j.property)
    simp [projection, e, hji]
  simpa [e, mul_ite] using ha e (hW he)

/-- In the saturated rank-three case all three pivots occur. With four
occurrences, at least one pivot is tested exactly once. "None" is a row
whose projection on the frequent span is zero. -/
theorem rank_three_has_singleton {π : Type*} [Fintype π] [DecidableEq π] (hπ : Fintype.card π = 3)
    (pivot : Fin 4 → Option π) (hits : ∀ i : π, ∃ j, pivot j = some i) :
    ∃ i : π, ((univ : Finset (Fin 4)).filter (fun j => pivot j = some i)).card = 1 := by
  classical
  by_contra! h
  have hge (i : π) :
      2 ≤ ((univ : Finset (Fin 4)).filter (fun j => pivot j = some i)).card := by
    obtain ⟨j, hj⟩ := hits i
    have hp : 0 < ((univ : Finset (Fin 4)).filter (fun j => pivot j = some i)).card :=
      card_pos.mpr ⟨j, by simp [hj]⟩
    have hn := h i
    omega
  have hfiber := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin 4))
    ((univ : Finset π).image (some : π → Option π)) pivot
  rw [sum_image (fun _ _ _ _ h => Option.some.inj h)] at hfiber
  have hupper : ((univ : Finset (Fin 4)).filter
      (fun j => pivot j ∈ (univ : Finset π).image some)).card ≤ 4 := by
    simpa only [card_univ, Fintype.card_fin] using
      card_filter_le (s := (univ : Finset (Fin 4))) (fun j => pivot j ∈ (univ : Finset π).image some)
  have hlower := sum_le_sum (s := (univ : Finset π)) (fun i _ => hge i)
  norm_num only [sum_const, nsmul_eq_mul, card_univ, hπ, Nat.reduceMul] at hlower
  omega

section CenteredExpansion
variable {Ω : Type*} [Fintype Ω] [Fintype σ] [DecidableEq σ]

/-- The uncentered joint test for the subset of retained occurrences. -/
def jointTest (w : Ω → ℝ) (test : σ → Ω → ℝ) (T : Finset σ) : ℝ :=
  ∑ ω, w ω * ∏ j ∈ T, test j ω

/-- Average of the centered product, with centering fixed at h. -/
def centeredTest (w : Ω → ℝ) (test : σ → Ω → ℝ) (h : ℝ) : ℝ :=
  ∑ ω, w ω * ∏ j, (test j ω - h)

theorem centeredTest_expand (w : Ω → ℝ) (test : σ → Ω → ℝ) (h : ℝ) :
    centeredTest w test h =
      ∑ T : Finset σ, (-h) ^ Tᶜ.card * jointTest w test T := by
  classical
  unfold centeredTest jointTest
  simp_rw [sub_eq_add_neg, Fintype.prod_add, prod_const, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro ω _
  ring

private theorem centeredTest_abs_le
    (w : Ω → ℝ) (test : σ → Ω → ℝ) {h M : ℝ} (hh : 0 ≤ h)
    (hterm : ∀ T : Finset σ, h ^ Tᶜ.card * |jointTest w test T| ≤ M) :
    |centeredTest w test h| ≤ (2 : ℝ) ^ Fintype.card σ * M := by
  rw [centeredTest_expand]
  calc
    _ ≤ ∑ T : Finset σ, |(-h) ^ Tᶜ.card * jointTest w test T| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T : Finset σ, M := by
      apply sum_le_sum
      intro T _
      simpa only [abs_mul, abs_pow, abs_neg, abs_of_nonneg hh] using hterm T
    _ = _ := by simp [Fintype.card_finset]

/-- The strict-grid estimate for one tuple: pivot bounds on all uncentered tests
give a centered bound of 2^(number of occurrences) times h^r. -/
theorem centeredTest_abs_le_rank
    (row : σ → ι) (hrow : Function.Surjective row) (W : Submodule K (ι → K))
    (w : Ω → ℝ) (test : σ → Ω → ℝ) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (pivot : ∀ T : Finset σ, |jointTest w test T| ≤ h ^ projectionRank W (T.image row)) :
    |centeredTest w test h| ≤ (2 : ℝ) ^ Fintype.card σ * h ^ Module.finrank K W := by
  apply centeredTest_abs_le w test hh0
  intro T
  calc
    _ ≤ h ^ Tᶜ.card * h ^ projectionRank W (T.image row) :=
      mul_le_mul_of_nonneg_left (pivot T) (pow_nonneg hh0 _)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one hh0 hh1 (tight_expansion_omits_no_relation row hrow T W).1

/-- The saturated-grid estimate for one tuple. The extra rare-event factor is
only needed for subsets with tight rank loss. -/
theorem centeredTest_abs_le_rank_succ
    (row : σ → ι) (hrow : Function.Surjective row) (W : Submodule K (ι → K))
    (w : Ω → ℝ) (test : σ → Ω → ℝ) {h C : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hC : 1 ≤ C)
    (pivot : ∀ T : Finset σ, |jointTest w test T| ≤ h ^ projectionRank W (T.image row))
    (rare : ∀ T : Finset σ, Tᶜ.card + projectionRank W (T.image row) = Module.finrank K W →
      |jointTest w test T| ≤ C * h ^ (projectionRank W (T.image row) + 1)) :
    |centeredTest w test h| ≤ (2 : ℝ) ^ Fintype.card σ * (C * h ^ (Module.finrank K W + 1)) := by
  apply centeredTest_abs_le w test hh0
  intro T
  let t := Tᶜ.card
  let r' := projectionRank W (T.image row)
  let r := Module.finrank K W
  have hr : r ≤ t + r' := (tight_expansion_omits_no_relation row hrow T W).1
  change h ^ t * |jointTest w test T| ≤ C * h ^ (r + 1)
  by_cases he : t + r' = r
  · calc
      _ ≤ h ^ t * (C * h ^ (r' + 1)) :=
        mul_le_mul_of_nonneg_left (rare T he) (pow_nonneg hh0 _)
      _ = C * h ^ (r + 1) := by rw [mul_left_comm, ← pow_add, ← Nat.add_assoc, he]
  · calc
      _ ≤ h ^ t * h ^ r' := mul_le_mul_of_nonneg_left (pivot T) (pow_nonneg hh0 _)
      _ ≤ h ^ (r + 1) := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one hh0 hh1 (by omega)
      _ ≤ _ := le_mul_of_one_le_left (pow_nonneg hh0 _) hC

end CenteredExpansion

section Diagonal

/-- Weight of one Bernoulli bit with success parameter h. -/
def bitWeight (h : ℝ) (b : Bool) : ℝ := if b then h else 1 - h

/-- Exact finite expectation in the independent Bernoulli model. -/
def bernoulliExpect {n : ℕ} (h : ℝ) (F : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ b : Fin n → Bool, (∏ i, bitWeight h (b i)) * F b

/-- Sum of the tested indicators, centered at the deterministic value n*h. -/
def bernoulliCentered (h : ℝ) {n : ℕ} (b : Fin n → Bool) : ℝ :=
  ∑ i, ((if b i then 1 else 0) - h)

def bernoulliVariance (h : ℝ) : ℝ := h * (1 - h)
def bernoulliSingleFourth (h : ℝ) : ℝ := h * (1 - h) ^ 4 + (1 - h) * h ^ 4

private theorem bernoulliExpect_cons {n : ℕ} (h : ℝ) (F : (Fin (n + 1) → Bool) → ℝ) :
    bernoulliExpect h F =
      (1 - h) * bernoulliExpect h (fun b => F (Fin.cons false b)) +
        h * bernoulliExpect h (fun b => F (Fin.cons true b)) := by
  unfold bernoulliExpect
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  calc
    _ = ∑ p : Bool × (Fin n → Bool), (∏ i, bitWeight h ((e p) i)) * F (e p) :=
      Fintype.sum_equiv e.symm _ _ (fun b => by simp)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have hb (p : Bool) (b : Fin n → Bool) : e (p, b) = Fin.cons p b := rfl
      simp only [hb, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fintype.sum_bool,
        bitWeight, Bool.false_eq_true, if_false, if_true]
      rw [mul_sum, mul_sum]
      nth_rewrite 1 [add_comm]
      apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro b _ <;> ring

private theorem bernoulliExpect_add {n : ℕ} (h : ℝ) (F G : (Fin n → Bool) → ℝ) :
    bernoulliExpect h (fun b => F b + G b) = bernoulliExpect h F + bernoulliExpect h G := by
  simp only [bernoulliExpect, mul_add, sum_add_distrib]

private theorem bernoulliExpect_const_mul {n : ℕ} (h c : ℝ) (F : (Fin n → Bool) → ℝ) :
    bernoulliExpect h (fun b => c * F b) = c * bernoulliExpect h F := by
  simp only [bernoulliExpect, mul_sum]
  apply sum_congr rfl
  intro b _
  ring

private theorem bernoulliExpect_combine {n : ℕ} (h : ℝ) (F G : (Fin n → Bool) → ℝ) :
    (1 - h) * bernoulliExpect h F + h * bernoulliExpect h G =
      bernoulliExpect h (fun b => (1 - h) * F b + h * G b) := by
  rw [bernoulliExpect_add, bernoulliExpect_const_mul, bernoulliExpect_const_mul]

private theorem bernoulliExpect_const {n : ℕ} (h c : ℝ) :
    bernoulliExpect h (fun _ : Fin n → Bool => c) = c := by
  induction n with
  | zero => simp [bernoulliExpect]
  | succ n ih =>
    rw [bernoulliExpect_cons]
    simp only [ih]
    ring

private theorem bernoulliCentered_cons {n : ℕ} (h : ℝ) (p : Bool) (b : Fin n → Bool) :
    bernoulliCentered h (Fin.cons p b) =
      bernoulliCentered h b + (if p then 1 else 0) - h := by
  unfold bernoulliCentered
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private theorem bernoulliExpect_centered_first (h : ℝ) (n : ℕ) :
    bernoulliExpect h (fun b : Fin n → Bool => bernoulliCentered h b) = 0 := by
  induction n with
  | zero =>
    have hf : (fun b : Fin 0 → Bool => bernoulliCentered h b) = fun _ => 0 := by
      funext b
      simp [bernoulliCentered]
    rw [hf, bernoulliExpect_const]
  | succ n ih =>
    rw [bernoulliExpect_cons, bernoulliExpect_combine]
    have hf : (fun b : Fin n → Bool =>
        (1 - h) * bernoulliCentered h (Fin.cons false b) +
          h * bernoulliCentered h (Fin.cons true b)) = fun b => bernoulliCentered h b := by
      funext b
      simp only [bernoulliCentered_cons, Bool.false_eq_true, if_false, if_true]
      ring
    rw [hf, ih]

private theorem bernoulliExpect_centered_second (h : ℝ) (n : ℕ) :
    bernoulliExpect h (fun b : Fin n → Bool => bernoulliCentered h b ^ 2) =
      (n : ℝ) * bernoulliVariance h := by
  induction n with
  | zero =>
    have hf : (fun b : Fin 0 → Bool => bernoulliCentered h b ^ 2) = fun _ => 0 := by
      funext b
      simp [bernoulliCentered]
    rw [hf, bernoulliExpect_const]
    simp
  | succ n ih =>
    rw [bernoulliExpect_cons, bernoulliExpect_combine]
    have hf : (fun b : Fin n → Bool =>
        (1 - h) * bernoulliCentered h (Fin.cons false b) ^ 2 +
          h * bernoulliCentered h (Fin.cons true b) ^ 2) =
        fun b => bernoulliCentered h b ^ 2 + bernoulliVariance h := by
      funext b
      simp only [bernoulliCentered_cons, Bool.false_eq_true, if_false, if_true, bernoulliVariance]
      ring
    rw [hf, bernoulliExpect_add, bernoulliExpect_const, ih, Nat.cast_succ]
    ring

/-- Exact independent diagonal contribution, with the four-equal term and
the two-pair term displayed separately. -/
theorem bernoulliExpect_centered_fourth (h : ℝ) (n : ℕ) :
    bernoulliExpect h (fun b : Fin n → Bool => bernoulliCentered h b ^ 4) =
      (n : ℝ) * bernoulliSingleFourth h +
        3 * (n : ℝ) * ((n : ℝ) - 1) * bernoulliVariance h ^ 2 := by
  induction n with
  | zero =>
    have hf : (fun b : Fin 0 → Bool => bernoulliCentered h b ^ 4) = fun _ => 0 := by
      funext b
      simp [bernoulliCentered]
    rw [hf, bernoulliExpect_const]
    simp
  | succ n ih =>
    rw [bernoulliExpect_cons, bernoulliExpect_combine]
    have hf : (fun b : Fin n → Bool =>
        (1 - h) * bernoulliCentered h (Fin.cons false b) ^ 4 +
          h * bernoulliCentered h (Fin.cons true b) ^ 4) =
        fun b => bernoulliCentered h b ^ 4 +
          (6 * bernoulliVariance h) * bernoulliCentered h b ^ 2 +
          (4 * bernoulliVariance h * (1 - 2 * h)) * bernoulliCentered h b +
          bernoulliSingleFourth h := by
      funext b
      simp only [bernoulliCentered_cons, Bool.false_eq_true, if_false, if_true,
        bernoulliVariance, bernoulliSingleFourth]
      ring
    rw [hf]
    simp only [bernoulliExpect_add, bernoulliExpect_const_mul, bernoulliExpect_const, ih,
      bernoulliExpect_centered_first, bernoulliExpect_centered_second, Nat.cast_succ]
    ring

/-- The manuscript's O(Lh + L²h²) term, with explicit constants. -/
theorem bernoulliExpect_centered_fourth_le {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (n : ℕ) :
    bernoulliExpect h (fun b : Fin n → Bool => bernoulliCentered h b ^ 4) ≤
      (n : ℝ) * h + 3 * ((n : ℝ) * h) ^ 2 := by
  have hv0 : 0 ≤ bernoulliVariance h := mul_nonneg hh0 (sub_nonneg.mpr hh1)
  have hv : bernoulliVariance h ≤ h := by
    unfold bernoulliVariance
    nlinarith [sq_nonneg h]
  have hm : bernoulliSingleFourth h ≤ h := by
    calc
      _ = bernoulliVariance h * (1 - 3 * bernoulliVariance h) := by
        unfold bernoulliSingleFourth bernoulliVariance
        ring
      _ ≤ bernoulliVariance h := mul_le_of_le_one_right hv0 (by linarith)
      _ ≤ _ := hv
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hn' : 3 * (n : ℝ) * ((n : ℝ) - 1) ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
  rw [bernoulliExpect_centered_fourth]
  calc
    _ ≤ (n : ℝ) * h + 3 * (n : ℝ) ^ 2 * bernoulliVariance h ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hm hn)
        (mul_le_mul_of_nonneg_right hn' (sq_nonneg _))
    _ ≤ (n : ℝ) * h + 3 * (n : ℝ) ^ 2 * h ^ 2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv _) (by positivity)) _
    _ = _ := by ring

end Diagonal

section FourthPower

variable {Ω : Type*} [Fintype Ω]

omit [DecidableEq ι] in
/-- Expansion over ordered row occurrences, including repetitions. -/
theorem fourthPower_sum (f : ι → ℝ) :
    (∑ i, f i) ^ 4 = ∑ row : Fin 4 → ι, ∏ j, f (row j) := by
  calc
    _ = ∏ _j : Fin 4, ∑ i, f i := by simp
    _ = _ := Fintype.prod_sum (fun (_ : Fin 4) (i : ι) => f i)

omit [DecidableEq ι] in
/-- Fourth-moment expansion at the deterministic center Lh. -/
theorem fourthMoment_eq_sum_centeredTests
    (w : Ω → ℝ) (test : ι → Ω → ℝ) (h : ℝ) :
    (∑ ω, w ω * ((∑ i, test i ω) - (Fintype.card ι : ℝ) * h) ^ 4) =
      ∑ row : Fin 4 → ι, centeredTest w (fun j => test (row j)) h := by
  have hsum (ω : Ω) : ((∑ i, test i ω) - (Fintype.card ι : ℝ) * h) =
      ∑ i, (test i ω - h) := by simp [sum_sub_distrib]
  simp_rw [hsum, fourthPower_sum, mul_sum, centeredTest]
  exact sum_comm

/-- Pointwise product comparison for centered indicators under a coupling. -/
private theorem abs_prod_sub_prod_le (S : Finset σ) (f g : σ → ℝ)
    (hf : ∀ j ∈ S, |f j| ≤ 1) (hg : ∀ j ∈ S, |g j| ≤ 1) :
    |(∏ j ∈ S, f j) - ∏ j ∈ S, g j| ≤ ∑ j ∈ S, |f j - g j| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hfS := fun j hj => hf j (mem_insert_of_mem hj)
    have hgS := fun j hj => hg j (mem_insert_of_mem hj)
    have hprod : |∏ j ∈ S, f j| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one (fun _ _ => abs_nonneg _) hfS
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    calc
      _ = |(f a - g a) * (∏ j ∈ S, f j) +
          g a * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j)| := by congr 1; ring
      _ ≤ |(f a - g a) * (∏ j ∈ S, f j)| +
          |g a * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hprod)
          ((mul_le_of_le_one_left (abs_nonneg _) (hg a (mem_insert_self _ _))).trans (ih hfS hgS))

/-- If each interval test changes on mass at most δ, the centered product
changes on average by at most (number of occurrences) * δ. The weights
describe a common finite coupling of the two families of tests. -/
theorem centeredTest_coupling_le [Fintype σ] [DecidableEq σ]
    (w : Ω → ℝ) (test test' : σ → Ω → ℝ) (h δ : ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (ht : ∀ j ω, |test j ω - h| ≤ 1)
    (ht' : ∀ j ω, |test' j ω - h| ≤ 1)
    (hδ : ∀ j, (∑ ω, w ω * |test j ω - test' j ω|) ≤ δ) :
    |centeredTest w test h - centeredTest w test' h| ≤ (Fintype.card σ : ℝ) * δ := by
  unfold centeredTest
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ ω, |w ω * ((∏ j, (test j ω - h)) - ∏ j, (test' j ω - h))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, w ω * ∑ j, |test j ω - test' j ω| := by
      apply sum_le_sum
      intro ω _
      rw [abs_mul, abs_of_nonneg (hw ω)]
      apply mul_le_mul_of_nonneg_left _ (hw ω)
      simpa only [sub_sub_sub_cancel_right] using
        abs_prod_sub_prod_le univ (fun j => test j ω - h) (fun j => test' j ω - h)
          (fun j _ => ht j ω) (fun j _ => ht' j ω)
    _ = ∑ j, ∑ ω, w ω * |test j ω - test' j ω| := by
      simp_rw [mul_sum]
      exact sum_comm
    _ ≤ ∑ _j : σ, δ := sum_le_sum (fun j _ => hδ j)
    _ = _ := by simp

/-- Finite Markov step at the zero count. -/
theorem zero_count_mass_le_fourth_moment (w : Ω → ℝ) (count : Ω → ℕ) {x : ℝ}
    (hx : 0 < x) (hw : ∀ ω, 0 ≤ w ω) :
    (∑ ω ∈ (univ : Finset Ω).filter (fun ω => count ω = 0), w ω) ≤
      (∑ ω, w ω * ((count ω : ℝ) - x) ^ 4) / x ^ 4 := by
  classical
  apply (le_div_iff₀ (pow_pos hx _)).mpr
  rw [sum_mul, sum_filter]
  apply sum_le_sum
  intro ω _
  by_cases hω : count ω = 0
  · simp [hω, show (-x) ^ 4 = x ^ 4 by ring]
  · simp only [if_neg hω, zero_mul]
    exact mul_nonneg (hw ω) (by positivity)

end FourthPower

section Patterns

/-- The number of infrequent columns is strictly below ηm when a pattern
is frequent at multiplicity at least ηm divided by the alphabet size. -/
theorem infrequent_columns_card_lt {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [Nonempty α] [Nonempty β]
    (column : α → β) {η : ℝ} (hη : 0 < η) :
    (((univ : Finset α).filter (fun i =>
      ((((univ : Finset α).filter (fun j => column j = column i)).card : ℝ) <
        η * Fintype.card α / Fintype.card β))).card : ℝ) < η * Fintype.card α := by
  classical
  let occurrences (p : β) := ((univ : Finset α).filter (fun j => column j = p)).card
  let cap := η * (Fintype.card α : ℝ) / (Fintype.card β : ℝ)
  let rare := (univ : Finset β).filter (fun p => (occurrences p : ℝ) < cap)
  let R := (univ : Finset α).filter (fun i => column i ∈ rare)
  have hR : R = (univ : Finset α).filter (fun i => (occurrences (column i) : ℝ) < cap) := by
    ext i
    simp [R, rare]
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hcap : 0 < cap := div_pos (mul_pos hη hα) hβ
  change (((univ : Finset α).filter (fun i => (occurrences (column i) : ℝ) < cap)).card : ℝ) < _
  rw [← hR]
  have hfiber : (R.card : ℝ) = ∑ p ∈ rare, (occurrences p : ℝ) := by
    exact_mod_cast (sum_card_fiberwise_eq_card_filter (univ : Finset α) rare column).symm
  rw [hfiber]
  by_cases hrare : rare.Nonempty
  · have hcard : (rare.card : ℝ) ≤ Fintype.card β := by exact_mod_cast card_le_univ rare
    calc
      _ < ∑ _p ∈ rare, cap :=
        sum_lt_sum_of_nonempty hrare (fun p hp => (mem_filter.mp hp).2)
      _ = (rare.card : ℝ) * cap := by simp
      _ ≤ (Fintype.card β : ℝ) * cap := mul_le_mul_of_nonneg_right hcard hcap.le
      _ = _ := by
        dsimp only [cap]
        field_simp [hβ.ne']
  · rw [not_nonempty_iff_eq_empty.mp hrare, sum_empty]
    exact mul_pos hη hα

/-- Digit patterns lying in W. -/
def gridPoints (D : Finset K) (W : Submodule K (ι → K)) : Finset (ι → K) := by
  classical
  exact (Fintype.piFinset (fun _ : ι => D)).filter (fun v => v ∈ W)

private theorem gridProjection_subset (D : Finset K) (W : Submodule K (ι → K))
    (S : Finset ι) [DecidableEq (↥S → K)] :
    (gridPoints D W).image (projection S) ⊆ Fintype.piFinset (fun _ : ↥S => D) := by
  classical
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact Fintype.mem_piFinset.mpr (fun i =>
    Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)

private theorem gridProjection_card_eq (D : Finset K) (W : Submodule K (ι → K))
    (S : Finset ι) [DecidableEq (↥S → K)]
    (hinj : Function.Injective ((projection S).comp W.subtype)) :
    ((gridPoints D W).image (projection S)).card = (gridPoints D W).card := by
  classical
  apply card_image_of_injOn
  intro x hx y hy he
  exact congrArg Subtype.val
    (hinj (a₁ := ⟨x, (mem_filter.mp hx).2⟩) (a₂ := ⟨y, (mem_filter.mp hy).2⟩) he)

/-- An injective coordinate projection gives T_W ≤ |D|^(number of pivots). -/
theorem gridPoints_card_le_of_injective (D : Finset K) (W : Submodule K (ι → K))
    (S : Finset ι) (hinj : Function.Injective ((projection S).comp W.subtype)) :
    (gridPoints D W).card ≤ D.card ^ S.card := by
  classical
  have h := card_le_card (gridProjection_subset D W S)
  rwa [gridProjection_card_eq D W S hinj, Fintype.card_piFinset, prod_const, card_univ,
    Fintype.card_coe] at h

/-- At equality every word in the pivot coordinates has a lift to the grid
inside W. This is the saturation premise of the existing rigidity lemma. -/
theorem saturated_grid_lifts (D : Finset K) (W : Submodule K (ι → K))
    (S : Finset ι) (hinj : Function.Injective ((projection S).comp W.subtype))
    (hsat : (gridPoints D W).card = D.card ^ S.card) (y : ↥S → K) (hy : ∀ i, y i ∈ D) :
    ∃ x ∈ gridPoints D W, projection S x = y := by
  classical
  have heq := eq_of_subset_of_card_le (gridProjection_subset D W S) (by
    rw [gridProjection_card_eq D W S hinj, hsat, Fintype.card_piFinset, prod_const, card_univ,
      Fintype.card_coe])
  exact mem_image.mp (heq.symm ▸ Fintype.mem_piFinset.mpr hy)

/-- A minimum injective restriction is onto: each deleted-coordinate
witness supplies a coordinate basis vector in its image. -/
theorem exists_pivot_coordinates (W : Submodule K (ι → K)) :
    ∃ S : Finset ι, S.card = Module.finrank K W ∧
      Function.Bijective ((projection S).comp W.subtype) := by
  classical
  let good := (univ : Finset (Finset ι)).filter
    (fun S => Function.Injective ((projection S).comp W.subtype))
  have hg : (univ : Finset ι) ∈ good := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro x y hxy
    apply Subtype.ext
    funext i
    exact congrFun hxy ⟨i, mem_univ _⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image good card ⟨univ, hg⟩
  have hinj := (mem_filter.mp hS).2
  let f := (projection S).comp W.subtype
  have hsingle (i : ↥S) : Pi.single i (1 : K) ∈ LinearMap.range f := by
    have hbad : ¬Function.Injective ((projection (S.erase (i : ι))).comp W.subtype) := by
      intro h
      have hh := hmin (S.erase (i : ι)) (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact (not_lt_of_ge hh) (card_erase_lt_of_mem i.property)
    obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hbad
    let v : W := x - y
    have hv : v ≠ 0 := sub_ne_zero.mpr hne
    have hout (j : ι) (hj : j ∈ S) (hne' : j ≠ (i : ι)) : (v : ι → K) j = 0 := by
      have hvalue : (x : ι → K) j = (y : ι → K) j :=
        congrFun hxy ⟨j, mem_erase.mpr ⟨hne', hj⟩⟩
      change (x : ι → K) j - (y : ι → K) j = 0
      exact sub_eq_zero.mpr hvalue
    have hvi : (v : ι → K) i ≠ 0 := by
      intro hi
      apply hv
      apply hinj
      funext j
      change (v : ι → K) j = 0
      by_cases hj : (j : ι) = i
      · exact hj.symm ▸ hi
      · exact hout j j.property hj
    refine ⟨((v : ι → K) i)⁻¹ • v, ?_⟩
    funext j
    have hformula : f (((v : ι → K) i)⁻¹ • v) j =
        ((v : ι → K) i)⁻¹ * (v : ι → K) j := rfl
    rw [hformula]
    by_cases hj : j = i
    · subst j
      simp [hvi]
    · have hval : (j : ι) ≠ i := fun h => hj (Subtype.ext h)
      rw [hout j j.property hval, mul_zero, Pi.single_eq_of_ne hj]
  have hsurj : Function.Surjective f := by
    intro y
    have hy : (∑ i : ↥S, y i • (Pi.single i (1 : K) : ↥S → K)) = y := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero]
      simp [eq_comm]
    have hmem : (∑ i : ↥S, y i • (Pi.single i (1 : K) : ↥S → K)) ∈ LinearMap.range f :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hsingle i))
    exact hy ▸ hmem
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  have hdim := (LinearEquiv.ofBijective f hbij).finrank_eq
  rw [Module.finrank_pi_fintype] at hdim
  have heq : (∑ _i : ↥S, Module.finrank K K) = S.card := by simp
  rw [heq] at hdim
  exact ⟨S, hdim.symm, hbij⟩

theorem gridPoints_card_le_rank (D : Finset K) (W : Submodule K (ι → K)) :
    (gridPoints D W).card ≤ D.card ^ Module.finrank K W := by
  obtain ⟨S, hS, hp⟩ := exists_pivot_coordinates W
  simpa only [hS] using gridPoints_card_le_of_injective D W S hp.1

/-- Saturation forces every row coordinate to be zero or a pivot coordinate
on W. The coordinate labels are canonical on pivot rows. -/
theorem saturated_grid_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Finset ℝ) (W : Submodule ℝ (ι → ℝ)) (d₀ M : ℝ)
    (h0 : 0 ∈ D) (hd : d₀ ∈ D) (hM : M ∈ D) (hdpos : 0 < d₀)
    (hmin : ∀ d ∈ D, d = 0 ∨ d₀ ≤ d) (hmax : ∀ d ∈ D, d ≤ M)
    (hsat : (gridPoints D W).card = D.card ^ Module.finrank ℝ W) :
    ∃ S : Finset ι, S.card = Module.finrank ℝ W ∧
      ∃ label : ι → Option ↥S, (∀ i : ↥S, label i = some i) ∧
        ∀ i (x : W), (x : ι → ℝ) i = (label i).elim 0 (fun j => (x : ι → ℝ) j) := by
  classical
  obtain ⟨S, hS, hbij⟩ := exists_pivot_coordinates W
  let e : W ≃ₗ[ℝ] (↥S → ℝ) := LinearEquiv.ofBijective ((projection S).comp W.subtype) hbij
  let f (i : ι) : (↥S → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp (W.subtype.comp e.symm.toLinearMap)
  let A (i : ι) (j : ↥S) := f i (Pi.single j (1 : ℝ))
  have hformula (i : ι) (y : ↥S → ℝ) : f i y = ∑ j, A i j * y j := by
    have hs : (∑ j : ↥S, y j • (Pi.single j (1 : ℝ) : ↥S → ℝ)) = y := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero]
      simp [eq_comm]
    nth_rewrite 1 [← hs]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply sum_congr rfl
    intro j _
    exact mul_comm _ _
  have hxvalue (i : ι) (x : W) : f i (e x) = (x : ι → ℝ) i := by
    change ((e.symm (e x) : W) : ι → ℝ) i = _
    rw [e.symm_apply_apply]
  have hmap (i : ι) (y : ↥S → ℝ) (hy : ∀ j, y j ∈ D) : (∑ j, A i j * y j) ∈ D := by
    obtain ⟨x, hx, he⟩ := saturated_grid_lifts D W S hbij.1 (by rwa [hS]) y hy
    let xW : W := ⟨x, (mem_filter.mp hx).2⟩
    have hey : e xW = y := he
    rw [← hformula, ← hey, hxvalue]
    exact Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i
  have hlabels (i : ι) : ∃ p : Option ↥S,
      ∀ x : W, (x : ι → ℝ) i = p.elim 0 (fun j => (x : ι → ℝ) j) := by
    rcases Erdos394.full_grid_projection_or_zero D d₀ M h0 hd hM hdpos hmin hmax
        (A i) (hmap i) with hz | ⟨j, hj, hrest⟩
    · refine ⟨none, fun x => ?_⟩
      rw [← hxvalue i x, hformula]
      simp [hz]
    · refine ⟨some j, fun x => ?_⟩
      rw [← hxvalue i x, hformula]
      have hsingle (l : ↥S) : A i l = if l = j then 1 else 0 := by
        by_cases hl : l = j
        · subst l
          simp [hj]
        · simp [hl, hrest l hl]
      simp only [hsingle, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
      rfl
  let label (i : ι) : Option ↥S := if hi : i ∈ S then some ⟨i, hi⟩ else (hlabels i).choose
  refine ⟨S, hS, label, fun i => ?_, fun i x => ?_⟩
  · simp [label, i.property]
  · by_cases hi : i ∈ S
    · simp [label, hi]
    · simpa [label, hi] using (hlabels i).choose_spec x

/-- Saturated rank three gives an actual singleton pivot in the four tests. -/
theorem saturated_rank_three_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Finset ℝ) (W : Submodule ℝ (ι → ℝ)) (d₀ M : ℝ)
    (h0 : 0 ∈ D) (hd : d₀ ∈ D) (hM : M ∈ D) (hdpos : 0 < d₀)
    (hmin : ∀ d ∈ D, d = 0 ∨ d₀ ≤ d) (hmax : ∀ d ∈ D, d ≤ M)
    (hr : Module.finrank ℝ W = 3) (hsat : (gridPoints D W).card = D.card ^ 3)
    (row : Fin 4 → ι) (hrow : Function.Surjective row) :
    ∃ (S : Finset ι) (label : ι → Option ↥S) (p : ↥S),
      S.card = 3 ∧
      (∀ i (x : W), (x : ι → ℝ) i = (label i).elim 0 (fun j => (x : ι → ℝ) j)) ∧
      ((univ : Finset (Fin 4)).filter (fun j => label (row j) = some p)).card = 1 := by
  obtain ⟨S, hS, label, hpivot, hlabel⟩ :=
    saturated_grid_coordinates D W d₀ M h0 hd hM hdpos hmin hmax (by rwa [hr])
  have hc : Fintype.card ↥S = 3 := by rw [Fintype.card_coe, hS, hr]
  obtain ⟨p, hp⟩ := rank_three_has_singleton hc (fun j => label (row j)) (fun i => by
    obtain ⟨j, hj⟩ := hrow i
    refine ⟨j, ?_⟩
    change label (row j) = some i
    rw [hj, hpivot])
  exact ⟨S, label, p, hS.trans hr, hlabel, hp⟩

end Patterns

end
end Erdos394.CRTFourthMoment

#print axioms Erdos394.CRTFourthMoment.finrank_vanishingOn
#print axioms Erdos394.CRTFourthMoment.projection_rank_nullity
#print axioms Erdos394.CRTFourthMoment.projection_rank_loss_le
#print axioms Erdos394.CRTFourthMoment.tight_expansion_omits_no_relation
#print axioms Erdos394.CRTFourthMoment.rank_three_has_singleton
#print axioms Erdos394.CRTFourthMoment.centeredTest_expand
#print axioms Erdos394.CRTFourthMoment.centeredTest_abs_le_rank
#print axioms Erdos394.CRTFourthMoment.centeredTest_abs_le_rank_succ
#print axioms Erdos394.CRTFourthMoment.bernoulliExpect_centered_fourth
#print axioms Erdos394.CRTFourthMoment.bernoulliExpect_centered_fourth_le
#print axioms Erdos394.CRTFourthMoment.fourthPower_sum
#print axioms Erdos394.CRTFourthMoment.fourthMoment_eq_sum_centeredTests
#print axioms Erdos394.CRTFourthMoment.centeredTest_coupling_le
#print axioms Erdos394.CRTFourthMoment.zero_count_mass_le_fourth_moment
#print axioms Erdos394.CRTFourthMoment.infrequent_columns_card_lt
#print axioms Erdos394.CRTFourthMoment.exists_pivot_coordinates
#print axioms Erdos394.CRTFourthMoment.gridPoints_card_le_rank
#print axioms Erdos394.CRTFourthMoment.saturated_grid_lifts
#print axioms Erdos394.CRTFourthMoment.saturated_grid_coordinates
#print axioms Erdos394.CRTFourthMoment.saturated_rank_three_singleton

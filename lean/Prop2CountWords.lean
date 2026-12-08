import Prop2CountStrata
import SaturatedDigitSum
import Prop2JointArcs

/-! The genuine frequent-column stratification for distinct nonzero digit rows,
now at arbitrary (uncentered) factorial order. -/
open Finset MeasureTheory
open scoped BigOperators
namespace Erdos394.CRTFourthMoment
open SaturatedRecovery
noncomputable section

def countHaarHit {k j m : ℕ} (p e : Fin m → ℕ) (δ : ℝ)
    (w : Fin m → DigitColumn k j) (U : Fin j → Set UnitAddCircle) : ℝ :=
  let q (i : outside w δ) := p i.val ^ e i.val
  ∫ ω, ∫ y : ↥(frequentDigitColumns w δ) → UnitAddCircle,
    ∏ r, (U r).indicator (fun _ => (1:ℝ))
      (circleMatrix (frequentDigitMatrix w δ) y r +
        signedPhase q (outsideDigit w δ r) ω)
      ∂volume ∂Measure.pi (fun i => uniformUnitMeasure (q i))

theorem countHaarHit_nonneg {k j m : ℕ} (p e : Fin m → ℕ) (δ : ℝ)
    (w : Fin m → DigitColumn k j) (U : Fin j → Set UnitAddCircle) :
    0 ≤ countHaarHit p e δ w U :=
  integral_nonneg fun _ => integral_nonneg fun _ => prod_nonneg (fun _ _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem countHaarHit_rank_bound {k j m : ℕ} (p e : Fin m → ℕ) (hp : ∀ i, (p i).Prime)
    (δ : ℝ) (w : Fin m → DigitColumn k j) (U : Fin j → Set UnitAddCircle)
    (hU : ∀ r, MeasurableSet (U r)) {h : ℝ} (hmass : ∀ r, volume.real (U r) ≤ h) :
    countHaarHit p e δ w U ≤ h^Module.finrank ℝ (frequentDigitSpan w δ) := by
  let q (i : outside w δ) := p i.val ^ e i.val
  let μ := Measure.pi (fun i => uniformUnitMeasure (q i))
  letI (i : outside w δ) : IsProbabilityMeasure (uniformUnitMeasure (q i)) :=
    unit_probability _ (pow_pos (hp _).pos _)
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hb ω := (le_abs_self _).trans (count_rank_haar_bound (frequentDigitMatrix w δ)
    (fun r => signedPhase q (outsideDigit w δ r) ω) U hU hmass)
  exact (integral_mono (μ:=μ) Integrable.of_finite (integrable_const _) hb).trans_eq (by simp; rfl)

theorem countHaarHit_full {k j m : ℕ} (p e : Fin m → ℕ) (hp : ∀ i, (p i).Prime)
    (δ : ℝ) (w : Fin m → DigitColumn k j) (U : Fin j → Set UnitAddCircle)
    (hU : ∀ r, MeasurableSet (U r)) (hr : Module.finrank ℝ (frequentDigitSpan w δ) = j) :
    countHaarHit p e δ w U = ∏ r, volume.real (U r) := by
  let q (i : outside w δ) := p i.val ^ e i.val
  let μ := Measure.pi (fun i => uniformUnitMeasure (q i))
  letI (i : outside w δ) : IsProbabilityMeasure (uniformUnitMeasure (q i)) :=
    unit_probability _ (pow_pos (hp _).pos _)
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hr' : frequentDigitSpan w δ = ⊤ := Submodule.eq_top_of_finrank_eq
    (by simpa only [Module.finrank_pi,Fintype.card_fin] using hr)
  have hsur : Function.Surjective (fun (x : ↥(frequentDigitColumns w δ) → ℝ) i =>
    ∑ v, (frequentDigitMatrix w δ i v : ℝ)*x v) := LinearMap.range_eq_top.mp hr'
  have H ω := count_full_rank_haar (frequentDigitMatrix w δ) hsur
    (fun r => signedPhase q (outsideDigit w δ r) ω) U hU
  exact (integral_congr_ae (μ:=μ) (ae_of_all _ H)).trans (by simp)

private theorem grid_data {k : ℕ} (hk : 2 ≤ k) :
    0 ∈ realDigitGrid k ∧ 1 ∈ realDigitGrid k ∧ ((k-1 : ℕ):ℝ) ∈ realDigitGrid k ∧
    (∀ a ∈ realDigitGrid k, a = 0 ∨ 1 ≤ a) ∧ (∀ a ∈ realDigitGrid k, a ≤ ((k-1 : ℕ):ℝ)) ∧
    (realDigitGrid k).card = k := by
  refine ⟨mem_image.mpr ⟨⟨0,by omega⟩,mem_univ _,by simp⟩,
    mem_image.mpr ⟨⟨1,by omega⟩,mem_univ _,by simp⟩,
    mem_image.mpr ⟨⟨k-1,by omega⟩,mem_univ _,rfl⟩,?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    by_cases he : b.val = 0
    · exact Or.inl (by exact_mod_cast he)
    · exact Or.inr (by exact_mod_cast (show 1 ≤ b.val by omega))
  · intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact_mod_cast (show b.val ≤ k-1 by have := b.isLt; omega)
  · unfold realDigitGrid
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    intro a b he
    change (a.val:ℝ) = (b.val:ℝ) at he
    exact Fin.ext (by exact_mod_cast he)

private theorem recover_digit {k j m : ℕ} (w : Fin m → DigitColumn k j) (δ : ℝ)
    (r : Fin j) (c : Fin m) :
    (∃ i : outside w δ, (w c r).val = outsideDigit w δ r i ∧ i.val = c) ∨
      ∃ b : ↥(frequentDigitColumns w δ), w c = b.val := by
  let S := frequentDigitColumns w δ
  cases he : selectedWordGroup w S c with
  | none => exact Or.inl ⟨⟨c,he⟩,rfl,rfl⟩
  | some b => exact Or.inr ⟨b,selectedWordGroup_digit w S b ⟨c,he⟩⟩

theorem countHaarHit_saturated {k j m r : ℕ} [NeZero k] (hk : 2 ≤ k) (hrj : r < j)
    (p e : Fin m → ℕ) (hp : ∀ i, (p i).Prime) (hq : ∀ i, k ≤ p i^e i)
    (hpair : Pairwise fun i j => (p i ^ e i).Coprime (p j ^ e j))
    {h δ : ℝ} (hh : 0 ≤ h) (U : Fin j → Set UnitAddCircle)
    (hU : ∀ r, MeasurableSet (U r)) (hmass : ∀ r, volume.real (U r) ≤ h)
    (harc : ∀ r, U r ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 h)
    (w : ValidColumnWords k j m) (hw : w ∈ saturatedValidWords k j m r δ) :
    countHaarHit p e δ w.val U ≤ 2*((m:ℝ)+1)*h^(r+1) := by
  classical
  let A := frequentDigitMatrix w.val δ
  let B := outsideDigit w.val δ
  have hzero (a : Fin j) : (A a, B a) ≠ (0,0) := by
    intro he
    apply w.property.1 a
    funext c
    apply Fin.ext
    change (w.val c a).val = (0:Fin k).val
    rw [Fin.val_zero]
    rcases recover_digit w.val δ a c with ⟨i,hi,rfl⟩ | ⟨v,hv⟩
    · exact Int.ofNat_inj.mp (show B a i = 0 from congrFun (congrArg Prod.snd he) i)
    · rw [hv]
      exact Int.ofNat_inj.mp (show A a v = 0 from congrFun (congrArg Prod.fst he) v)
  have hsep : Function.Injective (fun a => (A a, B a)) := by
    intro a b he
    apply w.property.2
    funext c
    apply Fin.ext
    change (w.val c a).val = (w.val c b).val
    rcases recover_digit w.val δ a c with ⟨i,hi,rfl⟩ | ⟨v,hv⟩
    · exact Int.ofNat_inj.mp (show B a i = B b i from congrFun (congrArg Prod.snd he) i)
    · rw [hv]
      exact Int.ofNat_inj.mp (show A a v = A b v from congrFun (congrArg Prod.fst he) v)
  obtain ⟨hz,hd,hm,hmin,hmax,hcard⟩ := grid_data hk
  obtain ⟨hr,hg⟩ := (mem_filter.mp hw).2
  have hs := count_saturated_prime_power_haar A B (realDigitGrid k) 1 ((k-1:ℕ):ℝ) hz hd hm
    zero_lt_one hmin hmax hzero hsep (fun i : outside w.val δ => p i.val) (fun i => e i.val)
    (fun i => hp i.val) (fun _ _ hi => hpair (fun he => hi (Subtype.ext he)))
    (fun a i => ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr ((w.val i.val a).isLt.trans_le (hq i.val))⟩)
    U hU hh hmass harc
  have hb := hs (by simpa only [←hr,Fintype.card_fin] using (show Module.finrank ℝ (frequentDigitSpan w.val δ) < j from hr.trans_lt hrj))
    (by change (gridPoints (realDigitGrid k) (frequentDigitSpan w.val δ)).card = (realDigitGrid k).card ^ Module.finrank ℝ (frequentDigitSpan w.val δ); rw [hcard,hr]; exact hg)
  have hn : Fintype.card (outside w.val δ) ≤ m :=
    (Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq (Fintype.card_fin _)
  have hle : 2 * (Fintype.card (outside w.val δ) + 1 : ℝ) ≤ 2 * ((m:ℝ)+1) := by
    exact mul_le_mul_of_nonneg_left (add_le_add_right (Nat.cast_le.mpr hn) _) (by norm_num)
  change countHaarHit p e δ w.val U ≤ 2 * (Fintype.card (outside w.val δ)+1:ℝ) * h^(Module.finrank ℝ (frequentDigitSpan w.val δ)+1) at hb
  rw [hr] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg hh _))

/-- Actual uncentered hit mass of a saturated stratum, any fixed order. -/
theorem countHaarHit_saturated_sum {k j r : ℕ} [NeZero k] (hk : 2 ≤ k) (hrj : r < j)
    {b : ℝ} (hb : 1 < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ m (δ h : ℝ), 0 < δ → δ ≤ η → 0 ≤ h →
    ∀ (p e : Fin m → ℕ), (∀ i, (p i).Prime) → (∀ i, k ≤ p i^e i) →
      Pairwise (fun i j => (p i^e i).Coprime (p j^e j)) →
    ∀ (U : Fin j → Set UnitAddCircle), (∀ r, MeasurableSet (U r)) →
      (∀ r, volume.real (U r) ≤ h) → (∀ r, U r ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 h) →
    (∑ w ∈ saturatedValidWords k j m r δ, countHaarHit p e δ w.val U) ≤
      (2:ℝ)^(k^j) * (((k:ℝ)^r)*b)^m * (2*((m:ℝ)+1)*h^(r+1)) := by
  classical
  obtain ⟨η,hη,hcount⟩ := saturated_valid_card (k:=k) (j:=j) (r:=r) hb
  refine ⟨η,hη,?_⟩
  intro m δ h hδ hδη hh p e hp hq hpair U hU hmass harc
  have H := sum_le_sum (s:=saturatedValidWords k j m r δ)
    (fun w hw => countHaarHit_saturated hk hrj p e hp hq hpair hh U hU hmass harc w hw)
  simp only [sum_const,nsmul_eq_mul] at H
  exact H.trans (mul_le_mul_of_nonneg_right (hcount m δ hδ hδη) (by positivity))

/-- Total strict-rank contribution, with the full exponential gain before taking a limit. -/
theorem countHaarHit_strict_sum {k j r : ℕ} [NeZero k] (hk : 0 < k) :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ m (δ h : ℝ), 0 < δ → δ ≤ η → 0 ≤ h →
    ∀ (p e : Fin m → ℕ), (∀ i, (p i).Prime) →
    ∀ (U : Fin j → Set UnitAddCircle), (∀ r, MeasurableSet (U r)) → (∀ r, volume.real (U r) ≤ h) →
    (∑ w ∈ validStrictWords k j m r δ, countHaarHit p e δ w.val U) ≤
      (2:ℝ)^(k^j) * (((k:ℝ)^r)*ρ)^m * h^r := by
  classical
  obtain ⟨η,ρ,hη,hρ,hρ',hcard⟩ := strictDigitWords_card k j r hk
  refine ⟨η,ρ,hη,hρ,hρ',?_⟩
  intro m δ h hδ hδη hh p e hp U hU hmass
  have hc : (validStrictWords k j m r δ).card ≤ (strictDigitWords k j m r δ).card :=
    card_le_card_of_injOn Subtype.val (fun w hw => (mem_filter.mp hw).2) Subtype.val_injective.injOn
  calc
    _ ≤ ∑ _w ∈ validStrictWords k j m r δ, h^r := by
      apply sum_le_sum
      intro w hw
      have hr : Module.finrank ℝ (frequentDigitSpan w.val δ) = r :=
        (mem_filter.mp ((mem_filter.mp hw).2 : w.val ∈ strictDigitWords k j m r δ)).2.1
      simpa only [hr] using countHaarHit_rank_bound p e hp δ w.val U hU hmass
    _ = _ := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (hcard m δ hδ hδη)) (pow_nonneg hh _)

end
end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.countHaarHit_saturated_sum

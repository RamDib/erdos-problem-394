import ShiftPatterns
import ShiftGrouped
import SaturatedDigitSum

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment.SaturatedRecovery



private theorem grid_extrema (D : Finset ℝ) (hz : 0 ∈ D) (hcard : 2 ≤ D.card)
    (hn : ∀ x ∈ D, 0 ≤ x) :
    ∃ d M, d ∈ D ∧ M ∈ D ∧ 0 < d ∧ (∀ a ∈ D, a = 0 ∨ d ≤ a) ∧ ∀ a ∈ D, a ≤ M := by
  classical
  have hne : (D.erase 0).Nonempty := card_pos.mp (by rw [card_erase_of_mem hz]; omega)
  let d := (D.erase 0).min' hne
  let M := D.max' ⟨0,hz⟩
  have hdm : d ∈ D.erase 0 := min'_mem _ _
  have hd : d ∈ D := mem_of_mem_erase hdm
  refine ⟨d,M,hd,max'_mem _ _,lt_of_le_of_ne (hn d hd) (ne_of_mem_erase hdm).symm,?_,?_⟩
  · intro a ha
    by_cases he : a = 0
    · exact Or.inl he
    · exact Or.inr (min'_le _ _ (mem_erase.mpr ⟨he,ha⟩))
  · exact fun a ha => le_max' _ a ha



def shiftOutsideDigit {k j m : ℕ} [NeZero k] (D : ShiftAlphabet k) (w : Fin m → DigitColumn k j)
    (δ : ℝ) (r : Fin j) (i : outside w δ) : ℤ := D.digit (w i.val r)

noncomputable def shiftSignedHaarCorr {k j m : ℕ} [NeZero k] (D : ShiftAlphabet k)
    (p e : Fin m → ℕ) (h δ : ℝ) (σ : Fin 4 → Fin j) (w : Fin m → DigitColumn k j) : ℝ :=
  let q (i : outside w δ) := p i.val ^ e i.val
  let arc := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h
  ∫ ω, ∫ y : ↥(frequentDigitColumns w δ) → UnitAddCircle, ∏ a,
    (arc.indicator (fun _ => (1:ℝ)) (circleMatrix (shiftDigitMatrix D w δ) y (σ a) +
      signedPhase q (shiftOutsideDigit D w δ (σ a)) ω) - h) ∂volume
        ∂Measure.pi (fun i => uniformUnitMeasure (q i))

noncomputable def shiftSaturatedValidWords {k : ℕ} [NeZero k] (D : ShiftAlphabet k) (j m r : ℕ)
    (δ : ℝ) : Finset (ValidColumnWords k j m) := by
  classical
  exact univ.filter (fun w => Module.finrank ℝ (shiftDigitSpan D w.val δ) = r ∧
    (gridPoints (shiftDigitGrid D) (shiftDigitSpan D w.val δ)).card = k^r)

private theorem shift_grid_data {k : ℕ} [NeZero k] (D : ShiftAlphabet k) (hk : 2 ≤ k) :
    0 ∈ shiftDigitGrid D ∧ ∃ d M, d ∈ shiftDigitGrid D ∧ M ∈ shiftDigitGrid D ∧
      0 < d ∧ (∀ a ∈ shiftDigitGrid D, a = 0 ∨ d ≤ a) ∧ ∀ a ∈ shiftDigitGrid D, a ≤ M := by
  have hz : 0 ∈ shiftDigitGrid D := mem_image.mpr ⟨0,mem_univ _,by simp [D.digit_zero]⟩
  refine ⟨hz,grid_extrema _ hz (by rw [card_shiftDigitGrid]; exact hk) ?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  positivity

private theorem classified_at {k j m : ℕ} (w : Fin m → DigitColumn k j) (δ : ℝ) (c : Fin m) :
    selectedWordGroup w (frequentDigitColumns w δ) c = none ∨
      ∃ v : ↥(frequentDigitColumns w δ), w c = v.val := by
  cases he : selectedWordGroup w (frequentDigitColumns w δ) c with
  | none => exact Or.inl rfl
  | some b => exact Or.inr ⟨b,selectedWordGroup_digit _ _ b ⟨c,he⟩⟩

theorem shift_signed_word_bound {k j m r : ℕ} [NeZero k] (D : ShiftAlphabet k) (hk : 2 ≤ k) (hrj : r < j)
    (p e : Fin m → ℕ) (hp : ∀ i, (p i).Prime) (hq : ∀ i, D.cap < p i^e i)
    (hpair : Pairwise fun i j => (p i ^ e i).Coprime (p j ^ e j))
    {h δ : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) (σ : Occurrences j)
    (w : ValidColumnWords k j m) (hw : w ∈ shiftSaturatedValidWords D j m r δ) :
    |shiftSignedHaarCorr D p e h δ σ.val w.val| ≤ 32*((m:ℝ)+1)*h^(r+1) := by
  classical
  let A := shiftDigitMatrix D w.val δ
  let B := shiftOutsideDigit D w.val δ
  have hzero (a : Fin j) : (A a, B a) ≠ (0,0) := by
    intro he
    apply w.property.1 a
    funext c
    apply D.injective
    change D.digit (w.val c a) = D.digit 0
    rw [D.digit_zero]
    rcases classified_at w.val δ c with hnone | ⟨v,hv⟩
    · let i : outside w.val δ := ⟨c,hnone⟩
      exact Int.ofNat_inj.mp (show B a i = 0 from congrFun (congrArg Prod.snd he) i)
    · rw [hv]
      exact Int.ofNat_inj.mp (show A a v = 0 from congrFun (congrArg Prod.fst he) v)
  have hsep : Function.Injective (fun a => (A a, B a)) := by
    intro a b he
    apply w.property.2
    funext c
    apply D.injective
    change D.digit (w.val c a) = D.digit (w.val c b)
    rcases classified_at w.val δ c with hnone | ⟨v,hv⟩
    · let i : outside w.val δ := ⟨c,hnone⟩
      exact Int.ofNat_inj.mp (show B a i = B b i from congrFun (congrArg Prod.snd he) i)
    · rw [hv]
      exact Int.ofNat_inj.mp (show A a v = A b v from congrFun (congrArg Prod.fst he) v)
  obtain ⟨hz,d,M,hd,hm,hdpos,hmin,hmax⟩ := shift_grid_data D hk
  have hcard := card_shiftDigitGrid D
  obtain ⟨hr,hg⟩ := (mem_filter.mp hw).2
  have hs := crt_matrix_open_moment A B σ.val σ.property (shiftDigitGrid D) d M hz hd hm
    hdpos hmin hmax hzero hsep (fun i : outside w.val δ => p i.val) (fun i => e i.val)
    (fun i => hp i.val) (fun _ _ hi => hpair (fun he => hi (Subtype.ext he)))
    (fun a i => ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr ((D.le_cap _).trans_lt (hq i.val))⟩)
    hh h1
  have hb := hs (by simpa only [←hr,Fintype.card_fin] using (show Module.finrank ℝ (shiftDigitSpan D w.val δ) < j from hr.trans_lt hrj))
    (by change (gridPoints (shiftDigitGrid D) (shiftDigitSpan D w.val δ)).card = (shiftDigitGrid D).card ^ Module.finrank ℝ (shiftDigitSpan D w.val δ); rw [hcard,hr]; exact hg)
  have hn : Fintype.card (outside w.val δ) ≤ m :=
    (Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq (Fintype.card_fin _)
  have hle : 32 * (Fintype.card (outside w.val δ) + 1 : ℝ) ≤ 32 * ((m:ℝ)+1) := by
    exact mul_le_mul_of_nonneg_left (add_le_add_right (Nat.cast_le.mpr hn) _) (by norm_num)
  change |shiftSignedHaarCorr D p e h δ σ.val w.val| ≤ 32 * (Fintype.card (outside w.val δ)+1:ℝ) * h^(Module.finrank ℝ (shiftDigitSpan D w.val δ)+1) at hb
  rw [hr] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg hh _))

theorem shift_signed_three_zero {k j m : ℕ} [NeZero k] (D : ShiftAlphabet k) (hk : 2 ≤ k)
    (p e : Fin m → ℕ) {h δ : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) (σ : Occurrences j)
    (w : ValidColumnWords k j m) (hw : w ∈ shiftSaturatedValidWords D j m 3 δ) :
    shiftSignedHaarCorr D p e h δ σ.val w.val = 0 := by
  classical
  obtain ⟨hz,d,M,hd,hm,hdpos,hmin,hmax⟩ := shift_grid_data D hk
  have hcard := card_shiftDigitGrid D
  obtain ⟨hr,hg⟩ := (mem_filter.mp hw).2
  obtain ⟨hmB,hmass⟩ := diagonal_open_arc_volume hh h1
  unfold shiftSignedHaarCorr
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro ω
  exact rank_three_matrix_zero (shiftDigitMatrix D w.val δ) σ.val σ.property
    (shiftDigitGrid D) d M hz hd hm hdpos hmin hmax _ _ hmB hmass hr (by rwa [hcard])


/-- The entropy loss can be made smaller than any fixed exponential b^m,
b>1, uniformly for all words in this saturated stratum. -/
theorem shift_saturated_valid_card {k j r : ℕ} [NeZero k] (D : ShiftAlphabet k) {b : ℝ} (hb : 1 < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ m (δ : ℝ), 0 < δ → δ ≤ η →
      ((shiftSaturatedValidWords D j m r δ).card : ℝ) ≤ (2:ℝ)^(k^j) * (((k:ℝ)^r)*b)^m := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hp : 0 < (k:ℝ)^r := pow_pos (by exact_mod_cast hk) _
  have ht : ((k^r:ℕ):ℝ) < (k:ℝ)^r * b := by rw [Nat.cast_pow]; nlinarith [mul_pos hp (sub_pos.mpr hb)]
  obtain ⟨η,ρ,hη,hρ,hρ1,hgap⟩ := varying_frequent_alphabets (A := k^j) ht
  refine ⟨η,hη,?_⟩
  intro m δ hδ hδη
  let C := shiftSaturatedValidWords D j m r δ
  let W := (C.image Subtype.val)
  have hsize (w : Fin m → DigitColumn k j) (hw : w ∈ W) :
      (frequentDigitColumns w δ).card ≤ k^r := by
    obtain ⟨v,hvC,rfl⟩ := mem_image.mp hw
    rw [← (mem_filter.mp hvC).2.2]
    apply card_le_card_of_injOn (shiftDigitVector D) _ (shiftDigitVector_injective D j).injOn
    intro b hbc
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i =>
      shiftDigitVector_mem_grid D b i),frequent_shift_column_mem D v.val δ ⟨b,hbc⟩⟩
  have hc := hgap (DigitColumn k j) (by simp [DigitColumn,Fintype.card_fun]) m W
    (fun w => frequentDigitColumns w δ) δ hδ hδη hsize
    (fun w _ v hfreq => mem_filter.mpr ⟨mem_univ _,hfreq⟩)
  have hWC : W.card = C.card := card_image_of_injective C Subtype.val_injective
  rw [hWC] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity))
  exact mul_le_of_le_one_right (by positivity) hρ1.le



theorem shift_signed_eq_grouped {k j m : ℕ} [NeZero k] (D : ShiftAlphabet k) (p e : Fin m → ℕ) (h δ : ℝ)
    (σ : Fin 4 → Fin j) (w : Fin m → DigitColumn k j) :
    shiftSignedHaarCorr D p e h δ σ w =
      shiftHaarColumnCorr D (fun i => p i^e i) h σ w (frequentDigitColumns w δ) := by
  classical
  let q (i : outside w δ) := p i.val ^ e i.val
  have hoff (a : Fin 4) (u : ∀ i, ↥(unitResidues (q i))) :
      signedPhase q (shiftOutsideDigit D w δ (σ a)) u =
        shiftGroupOutside D w (frequentDigitColumns w δ) (fun i => p i ^ e i) σ u a := by
    unfold signedPhase shiftGroupOutside
    apply sum_congr rfl
    intro i _
    unfold shiftOutsideDigit originalUnitPhase
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
    push_cast
    rw [mul_div_assoc]
    simp [q]
  unfold shiftSignedHaarCorr shiftHaarColumnCorr
  apply integral_congr_ae
  apply ae_of_all
  intro u
  apply integral_congr_ae
  apply ae_of_all
  intro y
  unfold openRowProduct
  apply prod_congr rfl
  intro a _
  rw [show signedPhase (fun i : outside w δ => p i.val ^ e i.val) (shiftOutsideDigit D w δ (σ a)) u =
    shiftGroupOutside D w (frequentDigitColumns w δ) (fun i => p i ^ e i) σ u a from hoff a u]
  simp only [circleMatrix,shiftDigitMatrix,AddMonoidHom.coe_mk,ZeroHom.coe_mk,natCast_zsmul,openInterval]

/-- Total of the genuine mixed CRT/Haar correlations over valid saturated words
of a fixed deficient rank, with all surjective occurrence assignments and the
same j! normalization as the original fourth-moment identity. -/
theorem shift_saturated_valid_sum {k j r : ℕ} [NeZero k] (D : ShiftAlphabet k) (hk : 2 ≤ k) (hrj : r < j)
    {b : ℝ} (hb : 1 < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m : ℕ) (δ h : ℝ), 0 < δ → δ ≤ η → 0 ≤ h → h ≤ 1 →
    ∀ (p e : Fin m → ℕ), (∀ i, (p i).Prime) → (∀ i, D.cap < p i^e i) →
      Pairwise (fun i j => (p i^e i).Coprime (p j^e j)) →
    (∑ σ : Occurrences j, ∑ w ∈ shiftSaturatedValidWords D j m r δ,
      |shiftHaarColumnCorr D (fun i => p i^e i) h σ.val w.val (frequentDigitColumns w.val δ)|) / (j.factorial:ℝ) ≤
      (j:ℝ)^4 * ((2:ℝ)^(k^j) * ((k:ℝ)^r*b)^m) * (32*((m:ℝ)+1)*h^(r+1)) / (j.factorial:ℝ) := by
  classical
  obtain ⟨η,hη,hcount⟩ := shift_saturated_valid_card (j:=j) (r:=r) D hb
  refine ⟨η,hη,?_⟩
  intro m δ h hδ hδη hh h1 p e hp hq hpair
  apply div_le_div_of_nonneg_right _ (by positivity)
  let S := shiftSaturatedValidWords D j m r δ
  let u := 32*((m:ℝ)+1)*h^(r+1)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hσ : Fintype.card (Occurrences j) ≤ j^4 := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective
      (Subtype.val : Occurrences j → (Fin 4 → Fin j)) Subtype.val_injective
  calc
    _ ≤ ∑ _σ : Occurrences j, ∑ _w ∈ S, u := by
      apply sum_le_sum
      intro σ _
      apply sum_le_sum
      intro w hw
      rw [← shift_signed_eq_grouped D p e h δ σ.val w.val]
      exact shift_signed_word_bound D hk hrj p e hp hq hpair hh h1 σ w hw
    _ = ((Fintype.card (Occurrences j):ℝ) * S.card) * u := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hσ)
      (hcount m δ hδ hδη) (Nat.cast_nonneg _) (by positivity)) hu

theorem shift_saturated_rank_three_sum_zero {k j m : ℕ} [NeZero k] (D : ShiftAlphabet k) (hk : 2 ≤ k)
    (p e : Fin m → ℕ) {h δ : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) :
    (∑ σ : Occurrences j, ∑ w ∈ shiftSaturatedValidWords D j m 3 δ,
      |shiftHaarColumnCorr D (fun i => p i^e i) h σ.val w.val (frequentDigitColumns w.val δ)|) / (j.factorial:ℝ) = 0 := by
  have he (σ : Occurrences j) : (∑ w ∈ shiftSaturatedValidWords D j m 3 δ,
      |shiftHaarColumnCorr D (fun i => p i^e i) h σ.val w.val (frequentDigitColumns w.val δ)|) = 0 := by
    apply sum_eq_zero
    intro w hw
    rw [← shift_signed_eq_grouped D p e h δ σ.val w.val,shift_signed_three_zero D hk p e hh h1 σ w hw,abs_zero]
  simp [he]

end Erdos394.CRTFourthMoment.SaturatedRecovery

#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.shift_signed_word_bound
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.shift_signed_three_zero
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.shift_saturated_valid_card
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.shift_signed_eq_grouped
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.shift_saturated_valid_sum
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.shift_saturated_rank_three_sum_zero

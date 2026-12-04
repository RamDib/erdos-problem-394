import SaturatedCRTRecovery
import GroupedDistinct

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment.SaturatedRecovery

abbrev outside {k j m : ℕ} (w : Fin m → DigitColumn k j) (δ : ℝ) :=
  groupFiber (selectedWordGroup w (frequentDigitColumns w δ)) none

def outsideDigit {k j m : ℕ} (w : Fin m → DigitColumn k j) (δ : ℝ) (r : Fin j) (i : outside w δ) : ℤ :=
  (w i.val r).val

noncomputable def saturatedHaarCorr {k j m : ℕ} (p e : Fin m → ℕ) (h δ : ℝ)
    (σ : Fin 4 → Fin j) (w : Fin m → DigitColumn k j) : ℝ :=
  let q (i : outside w δ) := p i.val ^ e i.val
  let arc := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 h
  ∫ ω, ∫ y : ↥(frequentDigitColumns w δ) → UnitAddCircle, ∏ a,
    (arc.indicator (fun _ => (1:ℝ)) (circleMatrix (frequentDigitMatrix w δ) y (σ a) +
      signedPhase q (outsideDigit w δ (σ a)) ω) - h) ∂volume
        ∂Measure.pi (fun i => uniformUnitMeasure (q i))

noncomputable def saturatedValidWords (k j m r : ℕ) [NeZero k] (δ : ℝ) :
    Finset (ValidColumnWords k j m) := by
  classical
  exact univ.filter (fun w =>
    Module.finrank ℝ (frequentDigitSpan w.val δ) = r ∧
    (gridPoints (realDigitGrid k) (frequentDigitSpan w.val δ)).card = k^r)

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

theorem saturated_word_crt_bound {k j m r : ℕ} [NeZero k] (hk : 2 ≤ k) (hrj : r < j)
    (p e : Fin m → ℕ) (hp : ∀ i, (p i).Prime) (hq : ∀ i, k ≤ p i^e i)
    (hpair : Pairwise fun i j => (p i ^ e i).Coprime (p j ^ e j))
    {h δ : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) (σ : Occurrences j)
    (w : ValidColumnWords k j m) (hw : w ∈ saturatedValidWords k j m r δ) :
    |saturatedHaarCorr p e h δ σ.val w.val| ≤ 32*((m:ℝ)+1)*h^(r+1) := by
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
  have hs := crt_matrix_open_moment A B σ.val σ.property (realDigitGrid k) 1 ((k-1:ℕ):ℝ) hz hd hm
    zero_lt_one hmin hmax hzero hsep (fun i : outside w.val δ => p i.val) (fun i => e i.val)
    (fun i => hp i.val) (fun _ _ hi => hpair (fun he => hi (Subtype.ext he)))
    (fun a i => ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr ((w.val i.val a).isLt.trans_le (hq i.val))⟩)
    hh h1
  have hb := hs (by simpa only [←hr,Fintype.card_fin] using (show Module.finrank ℝ (frequentDigitSpan w.val δ) < j from hr.trans_lt hrj))
    (by change (gridPoints (realDigitGrid k) (frequentDigitSpan w.val δ)).card = (realDigitGrid k).card ^ Module.finrank ℝ (frequentDigitSpan w.val δ); rw [hcard,hr]; exact hg)
  have hn : Fintype.card (outside w.val δ) ≤ m :=
    (Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq (Fintype.card_fin _)
  have hle : 32 * (Fintype.card (outside w.val δ) + 1 : ℝ) ≤ 32 * ((m:ℝ)+1) := by
    exact mul_le_mul_of_nonneg_left (add_le_add_right (Nat.cast_le.mpr hn) _) (by norm_num)
  change |saturatedHaarCorr p e h δ σ.val w.val| ≤ 32 * (Fintype.card (outside w.val δ)+1:ℝ) * h^(Module.finrank ℝ (frequentDigitSpan w.val δ)+1) at hb
  rw [hr] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg hh _))

theorem saturated_rank_three_word_zero {k j m : ℕ} [NeZero k] (hk : 2 ≤ k)
    (p e : Fin m → ℕ) {h δ : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) (σ : Occurrences j)
    (w : ValidColumnWords k j m) (hw : w ∈ saturatedValidWords k j m 3 δ) :
    saturatedHaarCorr p e h δ σ.val w.val = 0 := by
  classical
  obtain ⟨hz,hd,hm,hmin,hmax,hcard⟩ := grid_data hk
  obtain ⟨hr,hg⟩ := (mem_filter.mp hw).2
  obtain ⟨hmB,hmass⟩ := diagonal_open_arc_volume hh h1
  unfold saturatedHaarCorr
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro ω
  exact rank_three_matrix_zero (frequentDigitMatrix w.val δ) σ.val σ.property
    (realDigitGrid k) 1 ((k-1:ℕ):ℝ) hz hd hm zero_lt_one hmin hmax _ _ hmB hmass hr (by rwa [hcard])


/-- The entropy loss can be made smaller than any fixed exponential b^m,
b>1, uniformly for all words in this saturated stratum. -/
theorem saturated_valid_card {k j r : ℕ} [NeZero k] {b : ℝ} (hb : 1 < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ m (δ : ℝ), 0 < δ → δ ≤ η →
      ((saturatedValidWords k j m r δ).card : ℝ) ≤ (2:ℝ)^(k^j) * (((k:ℝ)^r)*b)^m := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hp : 0 < (k:ℝ)^r := pow_pos (by exact_mod_cast hk) _
  have ht : ((k^r:ℕ):ℝ) < (k:ℝ)^r * b := by rw [Nat.cast_pow]; nlinarith [mul_pos hp (sub_pos.mpr hb)]
  obtain ⟨η,ρ,hη,hρ,hρ1,hgap⟩ := varying_frequent_alphabets (A := k^j) ht
  refine ⟨η,hη,?_⟩
  intro m δ hδ hδη
  let C := saturatedValidWords k j m r δ
  let W := (C.image Subtype.val)
  let d (v : DigitColumn k j) (i : Fin j) : ℝ := (v i).val
  have hd : Function.Injective d := by
    intro b c he
    funext i
    apply Fin.ext
    exact_mod_cast (show ((b i).val:ℝ) = (c i).val from congrFun he i)
  have hv (w : Fin m → DigitColumn k j) (v : ↥(frequentDigitColumns w δ)) :
      d v.val ∈ frequentDigitSpan w δ := by
    let M : Matrix (Fin j) ↥(frequentDigitColumns w δ) ℝ := fun i b => frequentDigitMatrix w δ i b
    have hcol : M.col v ∈ LinearMap.range M.mulVecLin := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨v,rfl⟩
    have he : M.col v = d v.val := by
      funext i
      change (((v.val i).val:ℤ):ℝ) = (v.val i).val
      norm_cast
    exact he ▸ hcol
  have hsize (w : Fin m → DigitColumn k j) (hw : w ∈ W) :
      (frequentDigitColumns w δ).card ≤ k^r := by
    obtain ⟨v,hvC,rfl⟩ := mem_image.mp hw
    rw [← (mem_filter.mp hvC).2.2]
    apply card_le_card_of_injOn d _ hd.injOn
    intro b hbc
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i =>
      mem_image.mpr ⟨b i,mem_univ _,rfl⟩),hv v.val ⟨b,hbc⟩⟩
  have hc := hgap (DigitColumn k j) (by simp [DigitColumn,Fintype.card_fun]) m W
    (fun w => frequentDigitColumns w δ) δ hδ hδη hsize
    (fun w _ v hfreq => mem_filter.mpr ⟨mem_univ _,hfreq⟩)
  have hWC : W.card = C.card := card_image_of_injective C Subtype.val_injective
  rw [hWC] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity))
  exact mul_le_of_le_one_right (by positivity) hρ1.le

/-- Total of the genuine mixed CRT/Haar correlations over valid saturated words
of a fixed deficient rank, with all surjective occurrence assignments and the
same j! normalization as the original fourth-moment identity. -/
theorem saturated_valid_sum {k j r : ℕ} [NeZero k] (hk : 2 ≤ k) (hrj : r < j)
    {b : ℝ} (hb : 1 < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m : ℕ) (δ h : ℝ), 0 < δ → δ ≤ η → 0 ≤ h → h ≤ 1 →
    ∀ (p e : Fin m → ℕ), (∀ i, (p i).Prime) → (∀ i, k ≤ p i^e i) →
      Pairwise (fun i j => (p i^e i).Coprime (p j^e j)) →
    (∑ σ : Occurrences j, ∑ w ∈ saturatedValidWords k j m r δ,
      |saturatedHaarCorr p e h δ σ.val w.val|) / (j.factorial:ℝ) ≤
      (j:ℝ)^4 * ((2:ℝ)^(k^j) * ((k:ℝ)^r*b)^m) * (32*((m:ℝ)+1)*h^(r+1)) / (j.factorial:ℝ) := by
  classical
  obtain ⟨η,hη,hcount⟩ := saturated_valid_card (k:=k) (j:=j) (r:=r) hb
  refine ⟨η,hη,?_⟩
  intro m δ h hδ hδη hh h1 p e hp hq hpair
  apply div_le_div_of_nonneg_right _ (by positivity)
  let S := saturatedValidWords k j m r δ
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
      exact saturated_word_crt_bound hk hrj p e hp hq hpair hh h1 σ w hw
    _ = ((Fintype.card (Occurrences j):ℝ) * S.card) * u := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hσ)
      (hcount m δ hδ hδη) (Nat.cast_nonneg _) (by positivity)) hu

theorem saturated_rank_three_sum_zero {k j m : ℕ} [NeZero k] (hk : 2 ≤ k)
    (p e : Fin m → ℕ) {h δ : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) :
    (∑ σ : Occurrences j, ∑ w ∈ saturatedValidWords k j m 3 δ,
      |saturatedHaarCorr p e h δ σ.val w.val|) / (j.factorial:ℝ) = 0 := by
  have he (σ : Occurrences j) : (∑ w ∈ saturatedValidWords k j m 3 δ,
      |saturatedHaarCorr p e h δ σ.val w.val|) = 0 := by
    apply sum_eq_zero
    intro w hw
    rw [saturated_rank_three_word_zero hk p e hh h1 σ w hw,abs_zero]
  simp [he]
end Erdos394.CRTFourthMoment.SaturatedRecovery

#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.saturated_word_crt_bound
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.saturated_rank_three_word_zero
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.saturated_valid_card
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.saturated_valid_sum
#print axioms Erdos394.CRTFourthMoment.SaturatedRecovery.saturated_rank_three_sum_zero

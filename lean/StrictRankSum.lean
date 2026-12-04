import StrictFourth
import PatternGrowth

open Finset MeasureTheory
open scoped BigOperators
namespace Erdos394.CRTFourthMoment

/-- A word whose allowed frequent letters belong to a small, word-dependent
set. Even if every word chooses a different set, there are at most 2^|B|
classes, independent of word length. -/
theorem varying_frequent_alphabets {A T : ℕ} {R : ℝ} (hTR : (T : ℝ) < R) :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (B : Type*) [Fintype B] [DecidableEq B] [Nonempty B], Fintype.card B ≤ A →
      ∀ (m : ℕ) (C : Finset (Fin m → B)) (allowed : (Fin m → B) → Finset B)
        (δ : ℝ), 0 < δ → δ ≤ η →
        (∀ w ∈ C, (allowed w).card ≤ T) →
        (∀ w ∈ C, ∀ b, δ*m/Fintype.card B ≤
          ((univ.filter fun i => w i = b).card : ℝ) → b ∈ allowed w) →
        (C.card : ℝ) ≤ 2^A * (R*ρ)^m := by
  obtain ⟨η,ρ,hη,hρ,hρ',hgap⟩ := frequentClass_exponential_gap (A := A) hTR
  refine ⟨η,ρ,hη,hρ,hρ',?_⟩
  intro B _ _ _ hA m C allowed δ hδ hδη hsize hallowed
  classical
  let sets := C.image allowed
  have hfiber (S : Finset B) (hS : S ∈ sets) :
      ((C.filter (fun w => allowed w = S)).card : ℝ) ≤ (R*ρ)^m := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hS
    refine (Nat.cast_le.mpr (card_le_card (t := frequentClass m (allowed w) δ) ?_)).trans
      (hgap B hA _ (hsize _ hw) m δ hδ hδη)
    intro u hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_univ _,fun b hb => he ▸ hallowed u hu b hb⟩
  have hc : C.card = ∑ S ∈ sets, (C.filter (fun w => allowed w = S)).card :=
    card_eq_sum_card_fiberwise (fun _ => mem_image_of_mem _)
  have hsets : sets.card ≤ 2^A := (card_le_univ sets).trans (by
    rw [Fintype.card_finset]
    exact Nat.pow_le_pow_right (by decide) hA)
  rw [hc,Nat.cast_sum]
  refine (sum_le_sum hfiber).trans ?_
  simp only [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast hsets)
  have hR : 0 ≤ R := (Nat.cast_nonneg _).trans hTR.le
  positivity

/-- Real vectors of grid letters lying in the span form a subset of the actual
intersection with the digit grid. No count of the tuple class is assumed. -/
theorem alphabet_in_span_card_le_grid {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    (d : B → I → ℝ) (hd : Function.Injective d) (D : Finset ℝ) (hD : ∀ b i, d b i ∈ D)
    (W : Submodule ℝ (I → ℝ)) [DecidablePred (fun b => d b ∈ W)] :
    (univ.filter (fun b => d b ∈ W)).card ≤ (gridPoints D W).card := by
  classical
  apply card_le_card_of_injOn d
  · intro b hb
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (hD b),(mem_filter.mp hb).2⟩
  · exact hd.injOn

/-- Total strict-rank Haar contribution for any collection of column words of
the indicated rank. The logarithmic cutoff and decay rate are uniform in m,
the chosen spanning patterns, the four occurrences, and their fixed offsets.
The row alphabet is injected in a finite grid, so the strict-grid condition
is expressed on the geometric span itself. -/
theorem strict_rank_haar_sum {a n : ℕ} (hn : 0 < n) :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ (B I : Type*) [Fintype B] [DecidableEq B] [Nonempty B]
      [Fintype I] [DecidableEq I],
    Fintype.card B ≤ a →
    ∀ (d : B → I → ℝ) (D : Finset ℝ), Function.Injective d → (∀ b i, d b i ∈ D) →
    ∀ (m r : ℕ) (C : Finset (Fin m → B)) (J : (Fin m → B) → Type*) [∀ w, Fintype (J w)]
      (A : (w : Fin m → B) → I → J w → ℤ)
      (row : (Fin m → B) → Fin 4 → I) (off : (Fin m → B) → Fin 4 → UnitAddCircle)
      (U : (Fin m → B) → Fin 4 → Set UnitAddCircle) (h δ : ℝ),
    0 < δ → δ ≤ η → 0 ≤ h → h ≤ 1 →
    (∀ w ∈ C, Function.Surjective (row w)) →
    (∀ w ∈ C, ∀ k, MeasurableSet (U w k) ∧ volume.real (U w k) ≤ h) →
    let W (w : Fin m → B) := LinearMap.range (Matrix.mulVecLin (fun i j => (A w i j : ℝ)))
    (∀ w ∈ C, Module.finrank ℝ (W w) = r) →
    (∀ w ∈ C, (gridPoints D (W w)).card < n) →
    (∀ w ∈ C, ∀ b, δ*m/Fintype.card B ≤ ((univ.filter fun i => w i = b).card : ℝ) → d b ∈ W w) →
    (∑ w ∈ C, |∫ y : J w → UnitAddCircle, ∏ k, ((U w k).indicator (fun _ => (1 : ℝ))
      (circleMatrix (A w) y (row w k) + off w k) - h)|) ≤
      (2:ℝ)^a * ((n:ℝ)*ρ)^m * (2*h)^r := by
  have hn' : ((n-1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n-1 < n)
  obtain ⟨η,ρ,hη,hρ,hρ',hgap⟩ := varying_frequent_alphabets (A := a) hn'
  refine ⟨η,ρ,hη,hρ,hρ',?_⟩
  intro B I _ _ _ _ _ ha d D hd hD m r C J _ A row off U h δ hδ hδη hh h1 hs hU
  classical
  let W (w : Fin m → B) := LinearMap.range (Matrix.mulVecLin (fun i j => (A w i j : ℝ)))
  dsimp only
  intro hr hg hf
  let allowed (w : Fin m → B) := univ.filter (fun b => d b ∈ W w)
  have hc := hgap B ha m C allowed δ hδ hδη
    (fun w hw => (alphabet_in_span_card_le_grid d hd D hD (W w)).trans
      (by have hg' : (gridPoints D (W w)).card < n := hg w hw; omega))
    (fun w hw b hb => mem_filter.mpr ⟨mem_univ _,hf w hw b hb⟩)
  calc
    _ ≤ ∑ _w ∈ C, (2*h)^r := by
      apply sum_le_sum
      intro w hw
      have hbound := strict_fourth_matrix_haar (A w) (row w) (hs w hw) (off w) (U w)
        (fun k => (hU w hw k).1) hh h1 (fun k => (hU w hw k).2)
      simpa only [hr w hw] using hbound
    _ = (C.card : ℝ) * (2*h)^r := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)


/-- A column encodes one digit for each of the j distinct rows. -/
abbrev DigitColumn (k j : ℕ) := Fin j → Fin k

noncomputable def realDigitGrid (k : ℕ) : Finset ℝ :=
  (univ : Finset (Fin k)).image (fun x => (x.val : ℝ))

noncomputable def frequentDigitColumns {k j m : ℕ}
    (w : Fin m → DigitColumn k j) (δ : ℝ) : Finset (DigitColumn k j) := by
  classical
  exact univ.filter (fun b => δ*m/Fintype.card (DigitColumn k j) ≤
    ((univ.filter fun i => w i = b).card : ℝ))

def frequentDigitMatrix {k j m : ℕ} (w : Fin m → DigitColumn k j) (δ : ℝ)
    (i : Fin j) (b : ↥(frequentDigitColumns w δ)) : ℤ := (b.val i).val

noncomputable def frequentDigitSpan {k j m : ℕ} (w : Fin m → DigitColumn k j) (δ : ℝ) :=
  LinearMap.range (Matrix.mulVecLin (fun i b => (frequentDigitMatrix w δ i b : ℝ)))

noncomputable def strictDigitWords (k j m r : ℕ) (δ : ℝ) : Finset (Fin m → DigitColumn k j) := by
  classical
  exact univ.filter (fun w => Module.finrank ℝ (frequentDigitSpan w δ) = r ∧
    (gridPoints (realDigitGrid k) (frequentDigitSpan w δ)).card < k^r)

/-- Actual strict-rank strata of digit words, with all frequent column
groups replaced by Haar. Both the spanning and the strictness hypotheses are
discharged by the definitions of the matrix and the stratum. -/
theorem strict_digit_words_haar_sum (k j r : ℕ) (hk : 0 < k) :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (m : ℕ) (δ h : ℝ),
    0 < δ → δ ≤ η → 0 ≤ h → h ≤ 1 →
    ∀ (row : Fin 4 → Fin j), Function.Surjective row →
    ∀ (off : (Fin m → DigitColumn k j) → Fin 4 → UnitAddCircle)
      (U : Fin 4 → Set UnitAddCircle),
    (∀ a, MeasurableSet (U a) ∧ volume.real (U a) ≤ h) →
    (∑ w ∈ strictDigitWords k j m r δ, |∫ y : ↥(frequentDigitColumns w δ) → UnitAddCircle,
      ∏ a, ((U a).indicator (fun _ => (1 : ℝ))
        (circleMatrix (frequentDigitMatrix w δ) y (row a) + off w a) - h)|) ≤
      (2:ℝ)^(k^j) * ((k:ℝ)^r * ρ)^m * (2*h)^r := by
  classical
  letI : NeZero k := ⟨hk.ne'⟩
  obtain ⟨η,ρ,hη,hρ,hρ',hb⟩ := strict_rank_haar_sum (a := k^j) (n := k^r) (pow_pos hk _)
  refine ⟨η,ρ,hη,hρ,hρ',?_⟩
  intro m δ h hδ hδη hh h1 row hr off U hU
  let d (b : DigitColumn k j) (i : Fin j) : ℝ := (b i).val
  have hd : Function.Injective d := by
    intro b c he
    funext i
    apply Fin.ext
    exact_mod_cast (show ((b i).val : ℝ) = (c i).val from congrFun he i)
  have hv (w : Fin m → DigitColumn k j) (b : DigitColumn k j)
      (hc : δ*m/Fintype.card (DigitColumn k j) ≤ ((univ.filter fun i => w i = b).card : ℝ)) :
      d b ∈ frequentDigitSpan w δ := by
    let M : Matrix (Fin j) ↥(frequentDigitColumns w δ) ℝ := fun i b => frequentDigitMatrix w δ i b
    let b' : ↥(frequentDigitColumns w δ) := ⟨b, mem_filter.mpr ⟨mem_univ _,hc⟩⟩
    have hcol : M.col b' ∈ LinearMap.range M.mulVecLin := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨b',rfl⟩
    have he : M.col b' = d b := by
      funext i
      change (((b i).val : ℤ) : ℝ) = (b i).val
      norm_cast
    exact he ▸ hcol
  have hc := hb (DigitColumn k j) (Fin j) (by simp [DigitColumn,Fintype.card_fun])
    d (realDigitGrid k) hd (fun b i => mem_image.mpr ⟨b i,mem_univ _,rfl⟩)
    m r (strictDigitWords k j m r δ) (fun w => ↥(frequentDigitColumns w δ)) (fun w => frequentDigitMatrix w δ)
    (fun _ => row) off (fun _ => U) h δ hδ hδη hh h1 (fun _ _ => hr) (fun _ _ => hU)
    (fun _ hw => (mem_filter.mp hw).2.1) (fun _ hw => (mem_filter.mp hw).2.2)
    (fun w _ => hv w)
  simpa only [Nat.cast_pow] using hc

end Erdos394.CRTFourthMoment

#print axioms Erdos394.CRTFourthMoment.varying_frequent_alphabets
#print axioms Erdos394.CRTFourthMoment.alphabet_in_span_card_le_grid
#print axioms Erdos394.CRTFourthMoment.strict_rank_haar_sum
#print axioms Erdos394.CRTFourthMoment.strict_digit_words_haar_sum

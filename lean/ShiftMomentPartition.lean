import ShiftFullRank
import ShiftStrictSum
import ShiftSaturated
import MomentScales

open Finset MeasureTheory
open scoped BigOperators
namespace Erdos394.CRTFourthMoment
open SaturatedRecovery

noncomputable def shiftDeficientWordSum {k j m : ℕ} [NeZero k] (A : ShiftAlphabet k) (r : ℕ) (δ : ℝ)
    (F : Occurrences j → ValidColumnWords k j m → ℝ) :=
  (∑ σ, ∑ w ∈ validStrictShiftWords A j m r δ, |F σ w|)/(j.factorial : ℝ) +
  (∑ σ, ∑ w ∈ shiftSaturatedValidWords A j m r δ, |F σ w|)/(j.factorial : ℝ)

private theorem shift_cover_word {k j m : ℕ} [NeZero k] (A : ShiftAlphabet k) (w : ValidColumnWords k j m)
    (δ : ℝ) (x : ℝ) :
    x ≤ (if Module.finrank ℝ (shiftDigitSpan A w.val δ) = j then x else 0) +
        ∑ r ∈ range j, ((if w ∈ validStrictShiftWords A j m r δ then |x| else 0) +
          (if w ∈ shiftSaturatedValidWords A j m r δ then |x| else 0)) := by
  classical
  let W := shiftDigitSpan A w.val δ
  let r := Module.finrank ℝ W
  have hle : r ≤ j := by simpa [r,Module.finrank_pi] using Submodule.finrank_le W
  have nn (r' : ℕ) : 0 ≤ (if w ∈ validStrictShiftWords A j m r' δ then |x| else 0) +
      (if w ∈ shiftSaturatedValidWords A j m r' δ then |x| else 0) := by positivity
  by_cases he : r = j
  · rw [if_pos he]
    exact le_add_of_nonneg_right (sum_nonneg fun n _ => nn n)
  · rw [if_neg he,zero_add]
    apply le_trans (b := (if w ∈ validStrictShiftWords A j m r δ then |x| else 0) +
      (if w ∈ shiftSaturatedValidWords A j m r δ then |x| else 0))
    · have hg : (shiftDigitGrid A).card = k := card_shiftDigitGrid A
      have hcard := gridPoints_card_le_rank (shiftDigitGrid A) W
      rw [hg] at hcard
      rcases lt_or_eq_of_le hcard with hlt | hsat
      · have hs : w ∈ validStrictShiftWords A j m r δ := by
          simp only [validStrictShiftWords,strictShiftWords,mem_filter,mem_univ,true_and]
          exact ⟨rfl,hlt⟩
        rw [if_pos hs]
        exact (le_abs_self x).trans (le_add_of_nonneg_right (by positivity))
      · have hs : w ∈ shiftSaturatedValidWords A j m r δ := by
          simp only [shiftSaturatedValidWords,mem_filter,mem_univ,true_and]
          exact ⟨rfl,hsat⟩
        rw [if_pos hs]
        exact (le_abs_self x).trans (le_add_of_nonneg_left (by positivity))
    · exact single_le_sum (fun n _ => nn n) (mem_range.mpr (lt_of_le_of_ne hle he))

/-- The strict and saturated deficient classes cover every missing ordered
quadruple, with its factorial multiplicity. -/
theorem shift_grouped_rank_partition {k m : ℕ} [NeZero k] (A : ShiftAlphabet k) (δ : ℝ)
    (F : ∀ j, Occurrences j → ValidColumnWords k j m → ℝ) :
    fourthStratumSum k m F ≤
      fourthStratumSum k m (fun j σ w => if Module.finrank ℝ (shiftDigitSpan A w.val δ) = j
        then F j σ w else 0) +
      ∑ j ∈ Icc 1 4, ∑ r ∈ range j, shiftDeficientWordSum A r δ (F j) := by
  classical
  unfold fourthStratumSum
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hs := sum_le_sum (s := (univ : Finset (Occurrences j))) (fun σ _ =>
    sum_le_sum (s := (univ : Finset (ValidColumnWords k j m))) (fun w _ => shift_cover_word A w δ (F j σ w)))
  simp only [sum_add_distrib] at hs
  have hex (S : ℕ → Finset (ValidColumnWords k j m)) :
      (∑ σ, ∑ w, ∑ r ∈ range j, if w ∈ S r then |F j σ w| else 0) =
        ∑ r ∈ range j, ∑ σ, ∑ w ∈ S r, |F j σ w| := by
    symm
    have hif (σ : Occurrences j) (r : ℕ) : (∑ w ∈ S r, |F j σ w|) =
        ∑ w, if w ∈ S r then |F j σ w| else 0 := by rw [← sum_filter]; simp
    simp_rw [hif]
    rw [sum_comm]
    apply sum_congr rfl
    intro σ _
    exact sum_comm
  unfold shiftDeficientWordSum
  simp only [sum_add_distrib,← sum_div]
  apply (div_le_div_of_nonneg_right hs (by positivity)).trans_eq
  simp only [add_div,hex]


/-- Complete estimate for a fixed deficient pair of ranks in the actual
grouped Haar expansion. Constants precede the dimension, primes, and h. -/
theorem shift_one_deficient_pair {k : ℕ} [NeZero k] (A : ShiftAlphabet k) (j r : ℕ) (hk : 2 ≤ k) (hj : j ≤ 4) (hr : r < j) :
    ∃ η ρ C : ℝ, 0 < η ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
    ∀ (m : ℕ), 0 < m → ∀ (p e : Fin m → ℕ), (∀ i, (p i).Prime) → (∀ i, A.cap < p i^e i) →
      Pairwise (fun i l => (p i^e i).Coprime (p l^e l)) →
    ∀ (δ h : ℝ), 0 < δ → δ ≤ η → 0 ≤ h → h ≤ 1 → 1 ≤ ((k^m-1 : ℕ):ℝ)*h →
      shiftDeficientWordSum (j := j) (m := m) A r δ (fun σ w => shiftHaarColumnCorr A (fun i => p i^e i) h σ.val w.val (frequentDigitColumns w.val δ)) ≤
        C*((m:ℝ)+1)*ρ^m*(((k^m-1 : ℕ):ℝ)*h)^3 := by
  classical
  obtain ⟨η,τ,hη,hτ,hτ1,hstrict⟩ := shift_strict_haar_stratum A j r
  let b : ℝ := 3/2
  have hb : 1 < b := by norm_num [b]
  obtain ⟨θ,hθ,hsat⟩ := shift_saturated_valid_sum (j := j) (r := r) A hk hr hb
  let ρ := max τ (b/k)
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hbk : b/(k:ℝ) < 1 := (div_lt_one hk0).2 (by dsimp [b]; linarith)
  let M : ℝ := (Fintype.card (Occurrences j) : ℝ)/(j.factorial : ℝ) * (2:ℝ)^(k^j)
  let N : ℝ := (j:ℝ)^4 * (2:ℝ)^(k^j) / (j.factorial : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hρ : 0 < ρ := lt_of_lt_of_le hτ (le_max_left _ _)
  refine ⟨min η θ,ρ,1+64*M+256*N,lt_min hη hθ,hρ,max_lt hτ1 hbk,by positivity,?_⟩
  intro m hm p e hp hq hcop δ h hδ hδη hh h1 hx
  let x := ((k^m-1 : ℕ):ℝ)*h
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  let U := ((m:ℝ)+1)*ρ^m*x^3
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let F (σ : Occurrences j) (w : ValidColumnWords k j m) :=
    shiftHaarColumnCorr A (fun i => p i^e i) h σ.val w.val (frequentDigitColumns w.val δ)
  have h1a := hstrict m (fun i => p i^e i) (fun i => pow_pos (hp i).pos _) δ h hδ
    (hδη.trans (min_le_left _ _)) hh h1
  have hscale := strict_moment_scale (r := r) hk hm (by omega) hτ.le hh hx
  have hless : τ^m * x^3 ≤ U := by
    dsimp only [U]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx0 _)
    calc
      _ ≤ ρ^m := pow_le_pow_left₀ hτ.le (le_max_left _ _) _
      _ ≤ _ := le_mul_of_one_le_left (pow_nonneg hρ.le _) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hstrict' : (∑ σ, ∑ w ∈ validStrictShiftWords A j m r δ, |F σ w|)/(j.factorial : ℝ) ≤ 64*M*U := by
    apply h1a.trans
    calc
      _ = M * ((((k:ℝ)^r)*τ)^m * (2*h)^r) := by dsimp [M]; ring
      _ ≤ M * (64*τ^m*x^3) := mul_le_mul_of_nonneg_left hscale hM
      _ ≤ 64*M*U := by
        have := mul_le_mul_of_nonneg_left hless (by positivity : 0 ≤ 64*M)
        linarith only [this]
  have hsat' : (∑ σ, ∑ w ∈ shiftSaturatedValidWords A j m r δ, |F σ w|)/(j.factorial : ℝ) ≤ 256*N*U := by
    dsimp only [F]
    by_cases heq : r = 3
    · subst r
      rw [shift_saturated_rank_three_sum_zero A hk p e hh h1]
      positivity
    have hs := hsat m δ h hδ (hδη.trans (min_le_right _ _)) hh h1 p e hp hq hcop
    have hscl := saturated_moment_scale (r := r) hk hm (by omega) (zero_le_one.trans hb.le) hh hx
    have hbk0 : 0 ≤ b/(k:ℝ) := div_nonneg (zero_le_one.trans hb.le) hk0.le
    have hbρ : (m+1:ℝ)*(b/k)^m*x^3 ≤ U := by
      dsimp only [U]
      gcongr
      exact le_max_right _ _
    apply hs.trans
    calc
      _ = N * ((((k:ℝ)^r)*b)^m*(32*((m:ℝ)+1)*h^(r+1))) := by dsimp [N]; ring
      _ ≤ N*(256*((m:ℝ)+1)*(b/k)^m*x^3) := mul_le_mul_of_nonneg_left hscl hN
      _ ≤ 256*N*U := by
        have := mul_le_mul_of_nonneg_left hbρ (by positivity : 0 ≤ 256*N)
        linarith only [this]
  change _ + _ ≤ (1+64*M+256*N)*((m:ℝ)+1)*ρ^m*x^3
  calc
    _ ≤ 64*M*U+256*N*U := add_le_add hstrict' hsat'
    _ ≤ (1+64*M+256*N)*U := by linarith
    _ = _ := by dsimp [U]; ring


end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.shift_grouped_rank_partition
#print axioms Erdos394.CRTFourthMoment.shift_one_deficient_pair

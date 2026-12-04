import ShiftMomentPartition
import ShiftTransfer
import UniformStrata

open Finset MeasureTheory
open scoped BigOperators
namespace Erdos394.CRTFourthMoment

/-- Uniform fourth moment in the original independent prime-power unit
variables, with constants depending only on the fixed alphabet A. -/
theorem shift_original_count_fourth_moment {k : ℕ} [NeZero k] (A : ShiftAlphabet k) (hk : 2 ≤ k) :
    ∃ B ρ : ℝ, 0 < B ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (m : ℕ), 0 < m →
    ∀ p e : Fin m → ℕ, (∀ i, (p i).Prime) → (∀ i, A.cap < p i^e i) →
    Pairwise (fun i j => (p i^e i).Coprime (p j^e j)) →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
    let x := ((k^m-1 : ℕ):ℝ)*h
    let q (i) := p i^e i
    1 ≤ x →
    (∫ u, (shiftOriginalCount A q h u - x)^4 ∂Measure.pi (fun i => uniformUnitMeasure (q i))) ≤
      B*x^2 + B*((m:ℝ)+1)*ρ^m*x^3 + B := by
  classical
  let P (j r : ℕ) (δ ρ C : ℝ) := ∀ (m : ℕ), 0 < m → ∀ (p e : Fin m → ℕ),
    (∀ i, (p i).Prime) → (∀ i, A.cap < p i^e i) → Pairwise (fun i l => (p i^e i).Coprime (p l^e l)) →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 → 1 ≤ ((k^m-1 : ℕ):ℝ)*h →
    shiftDeficientWordSum (j := j) (m := m) A r δ
      (fun σ w => shiftHaarColumnCorr A (fun i => p i^e i) h σ.val w.val (frequentDigitColumns w.val δ)) ≤
      C*((m:ℝ)+1)*ρ^m*(((k^m-1 : ℕ):ℝ)*h)^3
  have localBound (j : ℕ) (hj : j ∈ Icc 1 4) (r : ℕ) (hr : r ∈ range j) :
      ∃ η ρ C : ℝ, 0 < η ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ ∀ δ, 0 < δ → δ ≤ η → P j r δ ρ C := by
    obtain ⟨η,ρ,C,hη,hρ,hρ',hC,hb⟩ := shift_one_deficient_pair A j r hk (mem_Icc.mp hj).2 (mem_range.mp hr)
    refine ⟨η,ρ,C,hη,hρ,hρ',hC,?_⟩
    exact fun δ hδ hδη m hm p e hp hq hcop h hh h1 hx => hb m hm p e hp hq hcop δ h hδ hδη hh h1 hx
  obtain ⟨δ,ρ,C,hδ,hρ,hρ',hC,hpair⟩ := uniform_rank_parameters P localBound
  obtain ⟨E,hE,ht⟩ := shift_original_fourth_open_geometric A 1 hk (by decide) δ hδ
  refine ⟨4 + 10*C + E, ρ, by positivity, hρ,hρ',?_⟩
  intro m hm p e hp hq hcop h hh h1
  dsimp only
  intro hx
  let q (i : Fin m) := p i ^ e i
  let x := ((k^m-1 : ℕ):ℝ)*h
  let M := ∫ u, (shiftOriginalCount A q h u - x)^4 ∂Measure.pi (fun i => uniformUnitMeasure (q i))
  let F (j : ℕ) (σ : Occurrences j) (w : ValidColumnWords k j m) :=
    shiftHaarColumnCorr A q h σ.val w.val (frequentDigitColumns w.val δ)
  let H := fourthStratumSum k m (fun j σ w => if Module.finrank ℝ (shiftDigitSpan A w.val δ) = j
      then F j σ w else 0)
  let D (j r : ℕ) := shiftDeficientWordSum (j := j) (m := m) A r δ (F j)
  have he (i : Fin m) : 0 < e i := by
    by_contra! hn
    have hi := hq i
    rw [Nat.eq_zero_of_le_zero hn,pow_zero] at hi
    have hcap : 0 < A.cap := by
      by_contra! hzero
      let i : Fin k := ⟨1,by omega⟩
      have hd := A.le_cap i
      have heq : A.digit i = A.digit 0 := by rw [A.digit_zero]; omega
      have h := congrArg Fin.val (A.injective heq)
      change 1 = 0 at h
      omega
    omega
  have hM : |M - fourthStratumSum k m F| ≤ E := by
    simpa only [Nat.cast_one,one_pow,div_one] using ht m hm p e hp he hcop h hh h1
  have hH : H ≤ x+3*x^2 := shift_full_rank_grouped_sum A q (fun i => pow_pos (hp i).pos _) δ hh h1
  have hU := sum_rank_envelopes m hC.le (zero_le_one.trans hx) D (fun j hj r hr => by
    obtain ⟨τ,B,hτ,hτρ,hB,hBC,hb⟩ := hpair δ hδ le_rfl j hj r hr
    exact ⟨τ,B,hτ.le,hτρ,hB.le,hBC,hb m hm p e hp hq hcop h hh h1 hx⟩)
  have hb : fourthStratumSum k m F ≤ H+∑ j ∈ Icc 1 4, ∑ r ∈ range j, D j r := shift_grouped_rank_partition A δ F
  exact assemble_moment_envelope m hx hρ.le hE.le (show 0 ≤ 10*C by positivity)
    (show M ≤ H+(∑ j ∈ Icc 1 4, ∑ r ∈ range j, D j r)+E by linarith [(abs_le.mp hM).2]) hH hU

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.shift_original_count_fourth_moment

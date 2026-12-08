import WeightedShellUpper
import Prop2FractionalMoments
import CRTFirstReindex

/-! The positive fractional-moment bound in arbitrary arithmetic fibers.
The comparison is pointwise before taking any power, so this also covers
moments strictly above one. -/

open Finset MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Erdos394.WeightedUpper
open Erdos394.UpperShell Erdos394.CRTFourthMoment

variable {I : Type*} [Fintype I] [DecidableEq I]

private def extendDigits (S : Finset I) (b : ↥S → ℕ) (i : I) : ℕ :=
  if h : i ∈ S then b ⟨i,h⟩ else 0

private theorem phase_extend (S : Finset I) (q : I → ℕ) (u : ∀ i, ↥(unitResidues (q i))) (b : ↥S → ℕ) :
    digitPhase q u (extendDigits S b) =
      digitPhase (fun i : ↥S => q i) (fun i => u i) b := by
  unfold digitPhase
  let F (i : I) := extendDigits S b i • ((((u i).val : ℝ) / q i : ℝ) : UnitAddCircle)
  have hz : ∀ i ∈ univ, i ∉ S → F i = 0 := by intro i _ hi; simp [F,extendDigits,hi]
  change (∑ i, F i) = _
  rw [← sum_subset (subset_univ S) hz, S.sum_subtype (fun _ => Iff.rfl) F]
  apply sum_congr rfl
  intro i _
  simp [F,extendDigits,i.property]

private theorem avg_fst {U A B : Type*} [Fintype U] [Fintype A] [Fintype B] [Nonempty B]
    (e : U ≃ A × B) (F : A → ℝ) :
    (∑ u, F (e u).1) / (Fintype.card U : ℝ) = (∑ a, F a) / (Fintype.card A : ℝ) := by
  let g (p : A × B) := F p.1
  have he := Equiv.sum_comp e g
  change (∑ u, g (e u)) / _ = _
  rw [he,Fintype.card_congr e,Fintype.card_prod,Fintype.sum_prod_type]
  simp only [g,sum_const,card_univ,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
  have hn : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm (Fintype.card B : ℝ)]
  exact mul_div_mul_right _ _ hn

private theorem mean_restrict (S : Finset I) (q : I → ℕ) (hq : ∀ i, 0 < q i)
    (F : (∀ i : ↥S, ↥(unitResidues (q i))) → ℝ) :
    (∑ u : (∀ i, ↥(unitResidues (q i))), F (fun i => u i)) / (Fintype.card (∀ i, ↥(unitResidues (q i))) : ℝ) =
      (∑ u, F u) / (Fintype.card (∀ i : ↥S, ↥(unitResidues (q i))) : ℝ) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun i => ↥(unitResidues (q i)))
  let Comp := ∀ i : {i // i ∉ S}, ↥(unitResidues (q i))
  have hne (i : I) : Nonempty ↥(unitResidues (q i)) := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_coe,unitResidues,← Nat.totient_eq_card_coprime]
    exact Nat.totient_pos.mpr (hq i)
  letI : Nonempty Comp := ⟨fun i => Classical.choice (hne i)⟩
  exact avg_fst (B := Comp) e F


private theorem active_moment {k : ℕ} (hk : 0 < k) (q : I → ℕ) [NeZero (∏ i, q i)]
    (hq : ∀ i, 0 < q i) (hpair : Pairwise fun i j => (q i).Coprime (q j)) (S : Finset I)
    (L : Finset (↥S → ℕ)) (hL : L.Nonempty) (hb : ∀ b ∈ L, ∀ i, b i < k)
    {β : ℝ} (hβ : 0≤β) :
    fiberMoment (s:=∏ i, q i) hk (prod_pos (fun i _ => hq i)) β ≤
      (∑ u : (∀ i : ↥S, ↥(unitResidues (q i))), (firstPhase (fun i : ↥S => q i) u L hL)^β) /
        (Fintype.card (∀ i : ↥S, ↥(unitResidues (q i))) : ℝ) := by
  classical
  let Q := ∏ i, q i
  let hQ : 0 < Q := prod_pos (fun i _ => hq i)
  have hQR : (0:ℝ)<Q := by exact_mod_cast hQ
  let e := twistEquiv q hq hpair
  let B (a : (ZMod Q)ˣ) : ℝ := (leastCoefficient hk hQ (a : ZMod Q).val : ℝ)/Q
  have hpoint (u : ∀ i, ↥(unitResidues (q i))) :
      B (e u) ≤ firstPhase (fun i : ↥S => q i) (fun i => u i) L hL := by
    have hm := min'_mem (L.image (fun b => positiveLift (digitPhase (fun i : ↥S => q i) (fun i => u i) b))) (hL.image _)
    obtain ⟨b,hbl,he⟩ := mem_image.mp hm
    change positiveLift _ = firstPhase _ _ L hL at he
    rw [← he,← phase_extend S q u b,digitPhase_positiveLift q hq]
    apply div_le_div_of_nonneg_right _ hQR.le
    apply Nat.cast_le.mpr
    apply leastCoefficient_le_digit hk q hq hpair
    intro i
    by_cases h : i ∈ S <;> simp [extendDigits,h,hb b hbl,hk]
  rw [← mean_restrict S q hq (fun u => (firstPhase (fun i : ↥S => q i) u L hL)^β)]
  have hcard := (Fintype.card_congr e).trans (ZMod.card_units_eq_totient Q)
  change ((∑ a, (B a)^β) / Q.totient) ≤ _
  rw [← Equiv.sum_comp e (fun a => (B a)^β), hcard]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun u _ => Real.rpow_le_rpow (div_nonneg (by positivity) hQR.le) (hpoint u) hβ

private theorem fiber_prime_active_integral {k s : ℕ} (hk : 0 < k) (hs : 0 < s) [NeZero s] {β : ℝ} (hβ : 0 ≤ β)
    (L : Finset (↥(activeBlocks k s) → ℕ)) (hL : L.Nonempty) (hb : ∀ b ∈ L, ∀ i, b i < k) :
    fiberMoment hk hs β ≤ ∫ u, (firstPhase (fun i : ↥(activeBlocks k s) => primeBlock s i) u L hL)^β
      ∂MeasureTheory.Measure.pi (fun i : ↥(activeBlocks k s) => uniformUnitMeasure (primeBlock s i)) := by
  classical
  let q := primeBlock s
  have hq (p : ↥s.primeFactors) : 0 < q p := pow_pos (Nat.prime_of_mem_primeFactors p.property).pos _
  have he : ∏ i, q i = s := by
    change (∏ i : ↥s.primeFactors, i.val ^ s.factorization i.val) = s
    rw [Finset.prod_coe_sort s.primeFactors (fun p => p ^ s.factorization p)]
    exact Nat.factorization_prod_pow_eq_self hs.ne'
  letI : NeZero (∏ i, q i) := ⟨by rw [he]; exact hs.ne'⟩
  have hpair : Pairwise fun i j => (q i).Coprime (q j) := by
    intro i j hij
    apply Nat.Coprime.pow
    have hi := Nat.prime_of_mem_primeFactors i.property
    have hj := Nat.prime_of_mem_primeFactors j.property
    apply hi.coprime_iff_not_dvd.mpr
    intro hd
    exact hij (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hi hj).mp hd))
  have hh := active_moment hk q hq hpair (activeBlocks k s) L hL hb hβ
  have ht := hh.trans_eq (uniform_mean_eq_integral _ _)
  convert ht using 1
  simp only [he]

private theorem fiber_first {k s : ℕ} [NeZero k] [NeZero s] (hk : 0<k) (hs : 0<s)
    [Nonempty (NonzeroWord ↥(activeBlocks k s) k)] {β : ℝ} (hβ : 0 ≤ β) :
    let T := ↥(activeBlocks k s)
    let e := (Fintype.equivFin T).symm
    letI : Nonempty (NonzeroWord (Fin (Fintype.card T)) k) := Nonempty.map (reindexWord e)
      (inferInstance : Nonempty (NonzeroWord T k))
    let q (j : Fin (Fintype.card T)) := primeBlock s (e j)
    fiberMoment hk hs β ≤ ∫ u, (originalFirst (k := k) q u)^β ∂Measure.pi (fun j => uniformUnitMeasure (q j)) := by
  have hh := fiber_prime_active_integral hk hs hβ
    (activeWordLabels ↥(activeBlocks k s) k) activeWordLabels_nonempty (fun _ hb i => activeWordLabels_lt hb i)
  exact (hh.trans_eq (integral_congr_ae (ae_of_all _ fun u =>
    congrArg (fun x : ℝ => x^β) (firstPhase_eq_originalFirst _ u)))).trans_eq
      (originalFirst_integral_equivFin (k:=k) (fun i : ↥(activeBlocks k s) => primeBlock s i) (fun x => x^β))

private theorem fiber_le_one {k s : ℕ} [NeZero s] (hk : 0 < k) (hs : 0 < s) {β : ℝ} (hβ : 0≤β) :
    fiberMoment hk hs β ≤ 1 := by
  unfold fiberMoment
  apply (div_le_one (by exact_mod_cast Nat.totient_pos.mpr hs)).mpr
  calc
    _ ≤ ∑ _ : (ZMod s)ˣ, (1:ℝ) := by
      apply sum_le_sum
      intro a _
      have hle := leastCoefficient_le hk hs (a : ZMod s).val s hs
        ((dvd_mul_left s (a : ZMod s).val).trans (by simpa using factor_dvd_window (m := (a : ZMod s).val*s) (i := 0) hk))
      exact Real.rpow_le_one (by positivity) ((div_le_one (by exact_mod_cast hs)).mpr (by exact_mod_cast hle)) hβ
    _ = _ := by simp [ZMod.card_units_eq_totient]

/-- Fractional moments of the genuine reduced-class coefficient distribution
with the full saving from the number of active prime factors. -/
theorem uniform_fiber_moments (k : ℕ) (hk : 2≤k) :
    ∃ δ : ℝ, 0<δ ∧ ∀ β : ℝ, 0≤β → β≤1+δ →
      ∃ D : ℝ, 0<D ∧ ∀ (s : ℕ) [NeZero s] (hs : 0<s),
        fiberMoment (by omega : 0<k) hs β ≤
          D / ((k:ℝ)^β)^(s.primeFactors.filter (k ≤ ·)).card := by
  classical
  letI : NeZero k := ⟨by omega⟩
  obtain ⟨δ,hδ,hp⟩ := prop2_fractional_moments k hk
  refine ⟨δ,hδ,?_⟩
  intro β hβ hb
  obtain ⟨K,hK,hD⟩ := hp β hβ hb
  refine ⟨K*2^β+1,by positivity,?_⟩
  intro s _ hs
  let S := activeBlocks k s
  let m := Fintype.card ↥S
  have hm' : m = (s.primeFactors.filter (k ≤ ·)).card := (Fintype.card_coe S).trans (card_activeBlocks k s)
  rw [← hm']
  by_cases hm0 : m = 0
  · rw [hm0,pow_zero,div_one]
    have hh := fiber_le_one (k:=k) (by omega) hs hβ
    linarith [mul_nonneg hK.le (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) β)]
  · have hpow : 1 < k^m := Nat.one_lt_pow hm0 (by omega)
    have hnI : 0 < Fintype.card (NonzeroWord ↥S k) := by
      rw [card_nonzeroWord]
      change 0 < k^m-1
      omega
    letI : Nonempty (NonzeroWord ↥S k) := Fintype.card_pos_iff.mp hnI
    have hnF : 0 < Fintype.card (NonzeroWord (Fin m) k) := by
      rw [card_nonzeroWord,Fintype.card_fin]
      omega
    letI : Nonempty (NonzeroWord (Fin m) k) := Fintype.card_pos_iff.mp hnF
    let f : Fin m ≃ ↥S := (Fintype.equivFin ↥S).symm
    let p (i : Fin m) : ℕ := (f i).val.val
    let e (i : Fin m) : ℕ := s.factorization (p i)
    have hp (i : Fin m) : (p i).Prime := Nat.prime_of_mem_primeFactors (f i).val.property
    have he (i : Fin m) : 0 < e i := (hp i).factorization_pos_of_dvd hs.ne' (Nat.mem_primeFactors.mp (f i).val.property).2.1
    have hpair : Pairwise fun i j => (p i^e i).Coprime (p j^e j) := by
      intro i j h
      apply Nat.Coprime.pow
      apply (hp i).coprime_iff_not_dvd.mpr
      intro hd'
      have := (Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hd'
      exact h (f.injective (Subtype.ext (Subtype.ext this)))
    have hsize (i : Fin m) : k ≤ p i ^ e i :=
      (show k ≤ p i from (mem_filter.mp (f i).property).2).trans (Nat.le_pow (he i))

    have hf := hD m (by omega) p e hp hsize hpair
    apply (fiber_first (k:=k) (by omega) hs hβ).trans
    apply hf.trans
    have hr : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0<k)
    have h1 : 0<(((k^m-1:ℕ)):ℝ) := by exact_mod_cast (by omega : 0<k^m-1)
    have hle : (k:ℝ)^m ≤ 2*(((k^m-1:ℕ)):ℝ) := by exact_mod_cast (by omega : k^m≤2*(k^m-1))
    have hpow' := Real.rpow_le_rpow (pow_nonneg hr.le _) hle hβ
    rw [Real.mul_rpow (by norm_num) h1.le] at hpow'
    have hid : ((k:ℝ)^m)^β = ((k:ℝ)^β)^m := by
      rw [← Real.rpow_natCast_mul hr.le, ← Real.rpow_mul_natCast hr.le]; ring_nf
    rw [hid] at hpow'
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos h1 _) (pow_pos (Real.rpow_pos_of_pos hr _) _)).mpr
    calc _ ≤ K*((2:ℝ)^β*(((k^m-1:ℕ)):ℝ)^β) := mul_le_mul_of_nonneg_left hpow' hK.le
         _ ≤ _ := by nlinarith [Real.rpow_pos_of_pos h1 β]

#print axioms uniform_fiber_moments
end Erdos394.WeightedUpper

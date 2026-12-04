import ShiftUpperShellBlock
import UpperRankinShell

open Finset
open scoped BigOperators
namespace Erdos394.ShiftUpperShell
open Erdos394.UpperShell (rankin_sum shellCutoff rankin_saving bandDivisors)
noncomputable section

/-- One entire later cutoff. Both branches have the same Rankin factor,
derived using the integer floors of the real thresholds. -/
theorem failed_cutoff_rankin {digits : Finset ℕ} {Z : ℕ} (hk : 0 ∈ digits) (N : Finset ℕ) (z X θ : ℝ)
    (hX : 1 ≤ X) (hz : 1 < z) (hzZ : ⌊z⌋₊ ≤ Z)
    (hzX : z ≤ X^(1/100 : ℝ)) (hZX : (Z:ℝ) ≤ X^(1/100 : ℝ)) (hθ : 0 ≤ θ)
    (hN : ∀ n ∈ N, 0 < n ∧ (n:ℝ) ≤ X ∧ (smoothPart n ⌊z⌋₊ : ℝ) ≤ X^(1/3 : ℝ) ∧
      X^(1/3 : ℝ) < (smoothPart n Z : ℝ)) :
    let H := X^(1/6 : ℝ)
    let T := ⌊H⌋₊
    let f (n : ℕ) := smoothPart n ⌊z⌋₊
    let small := (N.filter (fun n => f n ≤ T)).image f
    let large := (N.filter (fun n => ¬ f n ≤ T)).image f
    ∑ n ∈ N, (shiftLeast digits n : ℝ) ≤
      (3 * X^2 / Real.log z) * X^(-θ/6) *
        ((∑ s ∈ large, shellMean digits s / s * (s:ℝ)^θ) +
         (∑ s ∈ small, shellMean digits s / s) * ∑ d ∈ bandDivisors ⌊z⌋₊ Z T, (d:ℝ)⁻¹ * (d:ℝ)^θ) := by
  classical
  let H := X^(1/6 : ℝ)
  let T := ⌊H⌋₊
  let f (n : ℕ) := smoothPart n ⌊z⌋₊
  let V := N.filter (fun n => f n ≤ T)
  let W := N.filter (fun n => ¬ f n ≤ T)
  let C := 3*X^2/Real.log z
  let M (n : ℕ) := shellMean digits n / n
  let D := bandDivisors ⌊z⌋₊ Z T
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hH : 0 < H := Real.rpow_pos_of_pos hx _
  have hT : 1 ≤ T := Nat.le_floor (by
    simpa only [Nat.cast_one] using (Real.one_le_rpow hX (by norm_num : (0:ℝ) ≤ 1/6)))
  have hTH : (T:ℝ) ≤ H := Nat.floor_le hH.le
  have hH2 : H * H = X^(1/3 : ℝ) := by
    rw [← Real.rpow_add hx]
    norm_num
  have hC : 0 ≤ C := div_nonneg (by positivity) (Real.log_pos hz).le
  have hM (n : ℕ) : 0 ≤ M n := div_nonneg (shellMean_nonneg _ _) (Nat.cast_nonneg _)
  have hsmall : (∑ n ∈ V, (shiftLeast digits n : ℝ)) ≤ C * (∑ s ∈ V.image f, M s) * ∑ d ∈ D, (d:ℝ)⁻¹ := by
    apply small_part_cutoff hk hT V z X hX hz hzZ hzX hZX hTH
    intro n hn
    obtain ⟨hn,hle⟩ := mem_filter.mp hn
    obtain ⟨hn0,hnX,_,hfail⟩ := hN n hn
    refine ⟨hn0,hnX,hle,?_⟩
    have hb := mul_le_mul hTH hTH (by positivity : 0 ≤ (T:ℝ)) hH.le
    rw [hH2] at hb
    exact_mod_cast hb.trans_lt hfail
  have hlarge : (∑ n ∈ W, (shiftLeast digits n : ℝ)) ≤ C * (∑ s ∈ W.image f, M s) := by
    apply unconditioned_cutoff hk W z X hX hz hzX
    intro n hn
    obtain ⟨hn',_⟩ := mem_filter.mp hn
    exact ⟨(hN n hn').1,(hN n hn').2.1,(hN n hn').2.2.1⟩
  have h1 := rankin_sum (W.image f) M hH hθ (fun n _ => hM n) (by
    intro s hs
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hs
    exact ((Nat.floor_lt hH.le).mp (Nat.lt_of_not_ge (mem_filter.mp hn).2)).le)
  have h2 := rankin_sum D (fun d => (d:ℝ)⁻¹) hH hθ (fun n _ => by positivity) (by
    intro d hd
    exact ((Nat.floor_lt hH.le).mp (mem_Ioc.mp (mem_filter.mp hd).1).1).le)
  have hpos : 0 ≤ C * ∑ s ∈ V.image f, M s := mul_nonneg hC (sum_nonneg (fun n _ => hM n))
  have hpow : H^(-θ) = X^(-θ/6) := by
    dsimp [H]
    rw [← Real.rpow_mul hx.le]
    congr 1
    ring
  dsimp only
  change (∑ n ∈ N, (shiftLeast digits n : ℝ)) ≤ C * X^(-θ/6) * ((∑ s ∈ W.image f, M s * (s:ℝ)^θ) +
         (∑ s ∈ V.image f, M s) * ∑ d ∈ D, (d:ℝ)⁻¹ * (d:ℝ)^θ)
  rw [← sum_filter_add_sum_filter_not N (fun n => f n ≤ T)]
  apply (add_le_add (hsmall.trans (mul_le_mul_of_nonneg_left h2 hpos))
    (hlarge.trans (mul_le_mul_of_nonneg_left h1 hC))).trans_eq
  rw [hpow]
  ring

private theorem smooth_below_two (n : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz : z < 2) :
    smoothPart n ⌊z⌋₊ = 1 := by
  have hZ : ⌊z⌋₊ < 2 := (Nat.floor_lt hz0).mpr (by simpa using hz)
  unfold smoothPart
  have he : n.primeFactorsList.filter (fun p => decide (p ≤ ⌊z⌋₊)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hp).1
    have hle : p ≤ ⌊z⌋₊ := of_decide_eq_true (List.mem_filter.mp hp).2
    have := hpp.two_le
    omega
  simp [he]

/-- Actual integer shell partition at the first admissible cutoff, including
the endpoint n=X. The minimality property supplies the failed predecessor
needed by failed_cutoff_rankin. -/
theorem sumT_cutoff_partition {X : ℕ} (digits : Finset ℕ) (J : ℕ) (z : ℕ → ℝ) (hX : 1 ≤ X)
    (hz0 : 0 ≤ z J) (hz : z J < 2) :
    ∃ N : ℕ → Finset ℕ,
      shiftSumNat digits X = ∑ j ∈ range (J+1), ∑ n ∈ N j, (shiftLeast digits n : ℝ) ∧
      ∀ j, ∀ n ∈ N j, 0 < n ∧ n ≤ X ∧ (smoothPart n ⌊z j⌋₊ : ℝ) ≤ (X:ℝ)^(1/3 : ℝ) ∧
        ∀ i < j, (X:ℝ)^(1/3 : ℝ) < (smoothPart n ⌊z i⌋₊ : ℝ) := by
  classical
  let H := (X:ℝ)^(1/3 : ℝ)
  have hH : 1 ≤ H := Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
  have hex (n : ℕ) : ∃ j, (smoothPart n ⌊z j⌋₊ : ℝ) ≤ H :=
    ⟨J, by simpa only [smooth_below_two n hz0 hz,Nat.cast_one] using hH⟩
  let pick (n : ℕ) := Nat.find (hex n)
  let N (j : ℕ) := (Icc 1 X).filter fun n => pick n = j
  refine ⟨N,?_,?_⟩
  · calc
      shiftSumNat digits X = ∑ n ∈ Icc 1 X, (shiftLeast digits n : ℝ) := rfl
      _ = _ := (sum_fiberwise_of_maps_to (g := pick) (fun n _ => mem_range.mpr
        (Nat.lt_succ_of_le (Nat.find_min' (hex n) (by simpa only [smooth_below_two n hz0 hz,Nat.cast_one] using hH))))
        (fun n => (shiftLeast digits n : ℝ))).symm
  · intro j n hn
    have hh : n ∈ Icc 1 X ∧ pick n = j := mem_filter.mp hn
    obtain ⟨hn',hnX⟩ := mem_Icc.mp hh.1
    rw [← hh.2]
    exact ⟨hn',hnX,Nat.find_spec (hex n),fun i hi => lt_of_not_ge (Nat.find_min (hex n) hi)⟩

end
end Erdos394.ShiftUpperShell
#print axioms Erdos394.ShiftUpperShell.failed_cutoff_rankin
#print axioms Erdos394.ShiftUpperShell.sumT_cutoff_partition

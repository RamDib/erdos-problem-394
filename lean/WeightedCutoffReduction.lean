import UpperRankinShell

/-! Generic adaptive partition and Rankin assembly. Each fiber price is
provided independently; the sieve proof for the weighted price is separate. -/
open Finset
open scoped BigOperators
namespace Erdos394.WeightedUpper
open Erdos394.UpperShell
noncomputable section
private theorem prime_dvd_filtered {p n : ℕ} (hp : p.Prime) {f : ℕ → Bool}
    (hdiv : p ∣ (n.primeFactorsList.filter f).prod) : f p = true := by
  suffices aux : ∀ l : List ℕ, (∀ b ∈ l, b.Prime) → p ∣ (l.filter f).prod → f p = true by
    exact aux _ (fun _ => Nat.prime_of_mem_primeFactorsList) hdiv
  intro l
  induction l with
  | nil => simp [hp.not_dvd_one]
  | cons b l ih =>
    intro hb hd
    have hbl : ∀ a ∈ l, a.Prime := fun a ha => hb a (List.mem_cons_of_mem _ ha)
    by_cases hf : f b = true
    · simp only [List.filter_cons,hf,↓reduceIte,List.prod_cons] at hd
      rcases hp.dvd_mul.mp hd with hpb | hpl
      · exact ((Nat.prime_dvd_prime_iff_eq hp (hb b List.mem_cons_self)).mp hpb).symm ▸ hf
      · exact ih hbl hpl
    · exact ih hbl (by simpa [hf] using hd)

private theorem basic_length {X s : ℝ} (hX : 1 ≤ X) (hs : 0 < s) (h : s ≤ X^(1/3 : ℝ)) :
    X^(1/3 : ℝ) ≤ X/(s*1)/s := by
  have hx : 0 < X := zero_lt_one.trans_le hX
  rw [mul_one]
  apply (le_div_iff₀ hs).mpr
  apply (le_div_iff₀ hs).mpr
  calc
    _ ≤ X^(1/3 : ℝ)*X^(1/3 : ℝ)*X^(1/3 : ℝ) := by gcongr
    _ = X := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num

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


/-- All eligible divisor fibers obey the prescribed price C·M(s)/(s d). -/
def FiberPrice (w M : ℕ → ℝ) (C z X : ℝ) : Prop :=
  ∀ (s d : ℕ), 0 < s → 0 < d → ∀ T : Finset ℕ, X^(1/3:ℝ) ≤ X/((s:ℝ)*d)/s →
    (∀ n ∈ T, 0<n ∧ (n:ℝ) ≤ X ∧ smoothPart n ⌊z⌋₊ = s ∧ d ∣ roughPart n ⌊z⌋₊) →
    ∑ n∈T, w n ≤ C*(M s / s)*(d:ℝ)⁻¹
theorem divisor_price {s : ℕ} (hs : 0 < s) (T D : Finset ℕ)
    {w M : ℕ → ℝ} {C z X : ℝ} (hprice : FiberPrice w M C z X)
    (hD : ∀ d ∈ D, 0 < d ∧ X^(1/3 : ℝ) ≤ X/((s:ℝ)*d)/s)
    (hT : ∀ n ∈ T, 0 < n ∧ (n:ℝ) ≤ X ∧ smoothPart n ⌊z⌋₊ = s ∧ ∃ d ∈ D, d ∣ roughPart n ⌊z⌋₊) :
    (∑ n ∈ T, w n) ≤
      C*(M s/s) * (∑ d ∈ D, (d:ℝ)⁻¹) := by
  classical
  let pick (n : ℕ) := if hn : n ∈ T then (hT n hn).2.2.2.choose else 1
  have hp {n : ℕ} (hn : n ∈ T) : pick n ∈ D ∧ pick n ∣ roughPart n ⌊z⌋₊ := by
    simpa only [pick,dif_pos hn] using (hT n hn).2.2.2.choose_spec
  rw [← sum_fiberwise_of_maps_to (g := pick) (fun n hn => (hp (n := n) hn).1) (fun n => w n),
    mul_sum]
  apply sum_le_sum
  intro d hd
  apply hprice s d hs (hD d hd).1 _ (hD d hd).2
  · intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    exact ⟨(hT n hn).1,(hT n hn).2.1,(hT n hn).2.2.1,he ▸ (hp hn).2⟩

theorem failed_small_price {s T Z : ℕ} (hs : 0 < s) (hT : 1 ≤ T)
    (N : Finset ℕ) {w M : ℕ → ℝ} {C z X : ℝ} (hp : FiberPrice w M C z X) (hX : 1 ≤ X) (hzZ : ⌊z⌋₊ ≤ Z)
    (hZX : (Z:ℝ) ≤ X^(1/100 : ℝ))
    (hsT : s ≤ T) (hTX : (T:ℝ) ≤ X^(1/6 : ℝ))
    (hN : ∀ n ∈ N, 0 < n ∧ (n:ℝ) ≤ X ∧ smoothPart n ⌊z⌋₊ = s ∧ T*T < smoothPart n Z) :
    (∑ n ∈ N, w n) ≤
      C*(M s/s) *
        ∑ d ∈ bandDivisors ⌊z⌋₊ Z T, (d:ℝ)⁻¹ := by
  apply divisor_price hs _ _ hp
  · intro d hd
    obtain ⟨hdT,hdZ⟩ := mem_Ioc.mp (mem_filter.mp hd).1
    have hd0 : 0 < d := by omega
    refine ⟨hd0,band_length hX (by exact_mod_cast hs) (by exact_mod_cast hd0)
      ((show (s:ℝ) ≤ T by exact_mod_cast hsT).trans hTX) ?_ hZX⟩
    exact (show (d:ℝ) ≤ (T:ℝ)*Z by exact_mod_cast hdZ).trans (mul_le_mul_of_nonneg_right hTX (by positivity))
  · intro n hn
    obtain ⟨hn0,hnX,hns,hfail⟩ := hN n hn
    obtain ⟨d,hdb,hdr,hdT,hdZ⟩ := adaptive_band_case hzZ hT (hns.trans_le hsT) hfail
    refine ⟨hn0,hnX,hns,d,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hdT,hdZ⟩,?_⟩,hdr⟩
    intro p hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    exact of_decide_eq_true (prime_dvd_filtered (n := n) (f := fun x => decide (⌊z⌋₊ < x ∧ x ≤ Z)) hpp (hpd.trans hdb))

theorem unconditioned_price (N : Finset ℕ) {w M : ℕ → ℝ} {C z X : ℝ} (hp : FiberPrice w M C z X)
    (hX : 1 ≤ X)
    (hN : ∀ n ∈ N, 0 < n ∧ (n:ℝ) ≤ X ∧ (smoothPart n ⌊z⌋₊ : ℝ) ≤ X^(1/3 : ℝ)) :
    (∑ n ∈ N, w n) ≤ C *
      ∑ s ∈ N.image (fun n => smoothPart n ⌊z⌋₊), M s / s := by
  classical
  let f (n : ℕ) := smoothPart n ⌊z⌋₊
  rw [mul_sum,← sum_fiberwise_of_maps_to (g := f) (fun n hn => mem_image_of_mem f hn) (fun n => w n)]
  apply sum_le_sum
  intro s hs
  obtain ⟨w,hw,he⟩ := mem_image.mp hs
  have hs0 : 0 < s := by
    have hh := smooth_mul_rough (hN w hw).1 ⌊z⌋₊
    change smoothPart w ⌊z⌋₊ = s at he
    rw [he] at hh
    by_contra! h
    have := (hN w hw).1
    simp [show s = 0 by omega] at hh
    omega
  have hsX : (s:ℝ) ≤ X^(1/3 : ℝ) := he ▸ (hN w hw).2.2
  apply (hp s 1 hs0 (by decide) _
    (by simpa using (basic_length hX (by exact_mod_cast hs0) hsX)) ?_).trans_eq
  · simp
  · intro n hn
    obtain ⟨hn,he'⟩ := mem_filter.mp hn
    exact ⟨(hN n hn).1,(hN n hn).2.1,he',one_dvd _⟩

theorem small_part_price {T Z : ℕ} (hT : 1 ≤ T)
    (N : Finset ℕ) {w M : ℕ → ℝ} {C z X : ℝ} (hp : FiberPrice w M C z X) (hX : 1 ≤ X) (hzZ : ⌊z⌋₊ ≤ Z)
    (hZX : (Z:ℝ) ≤ X^(1/100 : ℝ))
    (hTX : (T:ℝ) ≤ X^(1/6 : ℝ))
    (hN : ∀ n ∈ N, 0 < n ∧ (n:ℝ) ≤ X ∧ smoothPart n ⌊z⌋₊ ≤ T ∧ T*T < smoothPart n Z) :
    (∑ n ∈ N, w n) ≤
      (C * ∑ s ∈ N.image (fun n => smoothPart n ⌊z⌋₊), M s / s) *
        ∑ d ∈ bandDivisors ⌊z⌋₊ Z T, (d:ℝ)⁻¹ := by
  classical
  let f (n : ℕ) := smoothPart n ⌊z⌋₊
  rw [mul_sum (s := N.image f),sum_mul,← sum_fiberwise_of_maps_to (g := f) (fun n hn => mem_image_of_mem f hn) (fun n => w n)]
  apply sum_le_sum
  intro s hs
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
  have hs0 : 0 < f w := by
    have hh := smooth_mul_rough (hN w hw).1 ⌊z⌋₊
    change f w * _ = _ at hh
    by_contra! h
    have := (hN w hw).1
    simp [show f w = 0 by omega] at hh
    omega
  apply (failed_small_price hs0 hT _ hp hX hzZ hZX (hN w hw).2.2.1 hTX ?_).trans_eq
  · ring
  · intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    exact ⟨(hN n hn).1,(hN n hn).2.1,he,(hN n hn).2.2.2⟩
theorem failed_rankin_price {Z : ℕ} (N : Finset ℕ) {w m : ℕ → ℝ} {C z X : ℝ} (hp : FiberPrice w m C z X) (hC : 0 ≤ C) (hm : ∀ n, 0 ≤ m n) (θ : ℝ)
    (hX : 1 ≤ X) (hzZ : ⌊z⌋₊ ≤ Z)
    (hZX : (Z:ℝ) ≤ X^(1/100 : ℝ)) (hθ : 0 ≤ θ)
    (hN : ∀ n ∈ N, 0 < n ∧ (n:ℝ) ≤ X ∧ (smoothPart n ⌊z⌋₊ : ℝ) ≤ X^(1/3 : ℝ) ∧
      X^(1/3 : ℝ) < (smoothPart n Z : ℝ)) :
    let H := X^(1/6 : ℝ)
    let T := ⌊H⌋₊
    let f (n : ℕ) := smoothPart n ⌊z⌋₊
    let small := (N.filter (fun n => f n ≤ T)).image f
    let large := (N.filter (fun n => ¬ f n ≤ T)).image f
    ∑ n ∈ N, w n ≤
      C * X^(-θ/6) *
        ((∑ s ∈ large, m s / s * (s:ℝ)^θ) +
         (∑ s ∈ small, m s / s) * ∑ d ∈ bandDivisors ⌊z⌋₊ Z T, (d:ℝ)⁻¹ * (d:ℝ)^θ) := by
  classical
  let H := X^(1/6 : ℝ)
  let T := ⌊H⌋₊
  let f (n : ℕ) := smoothPart n ⌊z⌋₊
  let V := N.filter (fun n => f n ≤ T)
  let W := N.filter (fun n => ¬ f n ≤ T)
  let M (n : ℕ) := m n / n
  let D := bandDivisors ⌊z⌋₊ Z T
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hH : 0 < H := Real.rpow_pos_of_pos hx _
  have hT : 1 ≤ T := Nat.le_floor (by
    simpa only [Nat.cast_one] using (Real.one_le_rpow hX (by norm_num : (0:ℝ) ≤ 1/6)))
  have hTH : (T:ℝ) ≤ H := Nat.floor_le hH.le
  have hH2 : H * H = X^(1/3 : ℝ) := by
    rw [← Real.rpow_add hx]
    norm_num
  have hM (n : ℕ) : 0 ≤ M n := div_nonneg (hm n) (Nat.cast_nonneg _)
  have hsmall : (∑ n ∈ V, w n) ≤ C * (∑ s ∈ V.image f, M s) * ∑ d ∈ D, (d:ℝ)⁻¹ := by
    apply small_part_price hT V hp hX hzZ hZX hTH
    intro n hn
    obtain ⟨hn,hle⟩ := mem_filter.mp hn
    obtain ⟨hn0,hnX,_,hfail⟩ := hN n hn
    refine ⟨hn0,hnX,hle,?_⟩
    have hb := mul_le_mul hTH hTH (by positivity : 0 ≤ (T:ℝ)) hH.le
    rw [hH2] at hb
    exact_mod_cast hb.trans_lt hfail
  have hlarge : (∑ n ∈ W, w n) ≤ C * (∑ s ∈ W.image f, M s) := by
    apply unconditioned_price W hp hX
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
  change (∑ n ∈ N, w n) ≤ C * X^(-θ/6) * ((∑ s ∈ W.image f, M s * (s:ℝ)^θ) +
         (∑ s ∈ V.image f, M s) * ∑ d ∈ D, (d:ℝ)⁻¹ * (d:ℝ)^θ)
  rw [← sum_filter_add_sum_filter_not N (fun n => f n ≤ T)]
  apply (add_le_add (hsmall.trans (mul_le_mul_of_nonneg_left h2 hpos))
    (hlarge.trans (mul_le_mul_of_nonneg_left h1 hC))).trans_eq
  rw [hpow]
  ring

theorem weighted_cutoff_partition {X : ℕ} (w : ℕ → ℝ) (J : ℕ) (z : ℕ → ℝ) (hX : 1 ≤ X)
    (hz0 : 0 ≤ z J) (hz : z J < 2) :
    ∃ N : ℕ → Finset ℕ,
      (∑ n∈Icc 1 X, w n) = ∑ j ∈ range (J+1), ∑ n ∈ N j, w n ∧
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
  · exact (sum_fiberwise_of_maps_to (g := pick) (fun n _ => mem_range.mpr
        (Nat.lt_succ_of_le (Nat.find_min' (hex n) (by simpa only [smooth_below_two n hz0 hz,Nat.cast_one] using hH))))
        w).symm
  · intro j n hn
    have hh : n ∈ Icc 1 X ∧ pick n = j := mem_filter.mp hn
    obtain ⟨hn',hnX⟩ := mem_Icc.mp hh.1
    rw [← hh.2]
    exact ⟨hn',hnX,Nat.find_spec (hex n),fun i hi => lt_of_not_ge (Nat.find_min (hex n) hi)⟩

end
end Erdos394.WeightedUpper

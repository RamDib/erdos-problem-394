import ArithmeticMeanBlock
import WeightedWindow

/-! Truncated squarefree Euler mass for the lower half of (3.1). -/

open Finset Filter
noncomputable section
namespace Erdos394.Weighted
open Erdos394.ArithmeticMean

private def wloc (B β : ℝ) (p : ℕ) : ℝ := B * (1 - (p:ℝ)⁻¹)^β / p

/-- The weighted local factors have summably small logarithmic error, including
for 1 < B ≤ 2. -/
private theorem local_log_loss (B β : ℝ) (p : ℕ) (hp : 2 ≤ p)
    (hB : 0 ≤ B) (hB2 : B ≤ 2) (hβ : 0 ≤ β) (hβ2 : β ≤ 2) :
    B * Real.log (1-(p:ℝ)⁻¹)⁻¹ ≤ Real.log (1+wloc B β p) + 5*B*correction p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hp1 : (0:ℝ)<p-1 := by linarith
  let z := (p:ℝ)⁻¹
  have hz : 0<z := inv_pos.mpr hp0
  have hz₁ : z<1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hw0 : 0 ≤ wloc B β p := div_nonneg (mul_nonneg hB (Real.rpow_nonneg (by linarith : 0≤1-z) _)) hp0.le
  have hw1 : wloc B β p ≤ B*z := by
    dsimp [wloc,z]; rw [div_eq_mul_inv]
    gcongr
    simpa using (mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (by linarith : 0≤1-z) (by linarith) hβ) hB)
  have hw2 : B*z*(1-z)^2 ≤ wloc B β p := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by linarith : 0<1-z) (by linarith) hβ2
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
    calc _ ≤ B*z*(1-z)^β := mul_le_mul_of_nonneg_left h (mul_nonneg hB hz.le)
         _ = _ := by dsimp [wloc,z]; ring
  have hlog : wloc B β p - (wloc B β p)^2 ≤ Real.log (1+wloc B β p) := by
    let w := wloc B β p
    have hh := Real.one_sub_inv_le_log_of_pos (show 0<1+w by dsimp [w]; linarith)
    apply le_trans _ hh
    have hpos : 0<1+w := by dsimp [w]; linarith
    have e : 1 - (1+w)⁻¹ = w/(1+w) := by field_simp
    rw [e]; apply (le_div_iff₀ hpos).mpr
    change (w - w^2)*(1+w) ≤ w
    nlinarith [pow_nonneg (show 0≤w from hw0) 3]
  have hc : z^2 ≤ correction p := by
    have hh : correction p = z / ((p:ℝ)-1) := by dsimp [correction,z]; field_simp; ring
    rw [hh,pow_two,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hp1 (by linarith)) hz.le
  have hvar : (wloc B β p)^2 ≤ 2*B*z^2 := by
    refine (pow_le_pow_left₀ hw0 hw1 2).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hB2 (mul_nonneg hB (sq_nonneg z))]
  have hw3 : B*z - 2*B*z^2 ≤ wloc B β p := by nlinarith [mul_nonneg (mul_nonneg hB hz.le) (sq_nonneg z)]
  have hM := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0<1-z))) hB
  have hid : (1-z)⁻¹ - 1 = z + correction p := by dsimp [correction,z]; field_simp
  rw [hid] at hM
  change B * Real.log (1-z)⁻¹ ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hc hB]

theorem weighted_mertens_lower (N : ℕ) (hN : 1≤N) (B β : ℝ)
    (hB : 0≤B) (hB2 : B≤2) (hβ : 0≤β) (hβ2 : β≤2) :
    (Real.log ((N:ℝ)+1))^B ≤ Real.exp (5*B) *
      ∏ p ∈ (Icc 2 N).filter Nat.Prime, (1+B*(1-(p:ℝ)⁻¹)^β/p) := by
  classical
  let S := (Icc 2 N).filter Nat.Prime
  let M (p : ℕ) := (1-(p:ℝ)⁻¹)⁻¹
  have hp2 {p : ℕ} (h : p ∈ S) : 2≤p := (mem_Icc.mp (mem_filter.mp h).1).1
  have hm {p : ℕ} (h : p ∈ S) : 0<M p := by
    dsimp [M]; apply inv_pos.mpr; apply sub_pos.mpr; apply inv_lt_one_of_one_lt₀
    exact_mod_cast (by have := hp2 h; omega : 1<p)
  have hw {p : ℕ} (h : p ∈ S) : 0 < 1+wloc B β p := by
    have hpp : 1 < (p:ℝ) := by exact_mod_cast (by have := hp2 h; omega : 1<p)
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hB
      (Real.rpow_nonneg (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hpp).le) _)) (Nat.cast_nonneg _))
  have hs := sum_le_sum (fun (p:ℕ) (h:p∈S) => local_log_loss B β p (hp2 h) hB hB2 hβ hβ2)
  change (∑ p ∈ S, B*Real.log (M p)) ≤ _ at hs
  rw [sum_add_distrib,← mul_sum,← mul_sum,← Real.log_prod _ _ (fun p hp => (hm hp).ne'),
    ← Real.log_prod _ _ (fun p hp => (hw hp).ne')] at hs
  have hn' : (0:ℝ)<N := by exact_mod_cast hN
  have hlog : 0<Real.log ((N:ℝ)+1) := Real.log_pos (by linarith)
  have he := Real.log_le_log hlog (mertens_primorial_lower N hN)
  change Real.log (Real.log ((N:ℝ)+1)) ≤ Real.log (∏ p ∈ S,M p) at he
  change _ ≤ Real.exp _ * ∏ p ∈ S,(1+wloc B β p)
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hlog _)
    (mul_pos (Real.exp_pos _) (prod_pos fun _ hp => hw hp))).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (prod_pos fun _ hp => hw hp).ne',Real.log_exp,Real.log_rpow hlog]
  have hc := sum_correction_le_one N S (filter_subset _ _)
  linarith [mul_le_mul_of_nonneg_left he hB,mul_le_mul_of_nonneg_left hc (show 0≤5*B by positivity)]

/-- Squarefree cofactor mass, written in Euler-factor form. -/
def cofactorWeight (B β : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (B*(1-(p:ℝ)⁻¹)^β/p)

/-- Restriction to cofactors up to N⁸ keeps a fixed fraction of the Euler mass. -/
theorem weighted_mass_truncated (k N M : ℕ) (B β : ℝ)
    (hB : 0≤B) (hB2 : B≤2) (hβ : 0≤β) (hβ2 : β≤2) (hN : 1<N) (hM : N^8≤M) :
    (Real.log ((N:ℝ)+1))^B ≤
      (Real.exp (5*B) * (3:ℝ)^(k+1) * 2) * ∑ n ∈ lowerModuli k M, cofactorWeight B β n := by
  classical
  let S := (Icc 2 N).filter Nat.Prime
  let L := S.filter (fun p => k < p)
  let w (p : ℕ) := B*(1-(p:ℝ)⁻¹)^β/p
  let P (T : Finset ℕ) := ∏ p ∈ T, p
  let good := L.powerset.filter (fun T : Finset ℕ => ∑ p ∈ T, Real.log p ≤ 2*(4*Real.log N))
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hwp {p : ℕ} (hp : p ∈ S) : 0 ≤ w p ∧ w p ≤ 2*(p:ℝ)⁻¹ := by
    have hpp : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    have hz : 0 ≤ 1-(p:ℝ)⁻¹ := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hpp).le
    constructor
    · exact div_nonneg (mul_nonneg hB (Real.rpow_nonneg hz _)) (by positivity)
    · dsimp [w]; rw [div_eq_mul_inv]
      gcongr
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one hz (by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p)]) hβ) hB).trans (by simpa using hB2)
  have incl : L ⊆ S := filter_subset _ _
  have hpos {p} (hp : p ∈ S) : 0 ≤ 1+w p := by linarith [(hwp hp).1]
  let sm := S.filter fun p => ¬ k < p
  have hsc : sm.card ≤ k+1 := by
    apply (card_le_card (t := range (k+1)) _).trans_eq (card_range _)
    exact fun p hp => mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
  have hsprod : ∏ p ∈ sm, (1+w p) ≤ (3:ℝ)^(k+1) := by
    refine (prod_le_prod (fun p hp => hpos (mem_filter.mp hp).1) (g := fun _ => (3:ℝ)) (fun p hp => ?_)).trans ?_
    · have hp' := (mem_filter.mp hp).1
      have hn : (1:ℝ) < p := by exact_mod_cast (show p.Prime from (mem_filter.mp hp').2).one_lt
      change 1 + w p ≤ 3
      linarith [(hwp hp').2,(inv_lt_one_of_one_lt₀ hn).le]
    · simpa only [prod_const] using (show (3:ℝ)^sm.card ≤ 3^(k+1) from pow_le_pow_right₀ (by norm_num) hsc)
  have eul := weighted_mertens_lower N hN.le B β hB hB2 hβ hβ2
  change _ ≤ Real.exp _ * ∏ p ∈ S, (1+w p) at eul
  have spl : (∏ p ∈ L, (1+w p)) * ∏ p ∈ sm, (1+w p) = ∏ p ∈ S, (1+w p) :=
    prod_filter_mul_prod_filter_not S _ _
  rw [← spl] at eul
  have mean : ∑ p ∈ L, w p * Real.log p / (1+w p) ≤ 4 * Real.log N := by
    have hsum := prime_log_div_sum_le N hN.le L (fun p hp =>
      ⟨(mem_filter.mp (incl hp)).2,(mem_Icc.mp (mem_filter.mp (incl hp)).1).2⟩)
    apply le_trans _ (show 2*(∑ p ∈ L, Real.log (p:ℝ)/p) ≤ 4*Real.log N by linarith)
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro p hp
    have hh := hwp (incl hp)
    rw [div_eq_mul_inv (Real.log _),mul_comm (Real.log _)]
    have ht := (div_le_self (mul_nonneg hh.1 (Real.log_natCast_nonneg p)) (by linarith : 1 ≤ 1+w p)).trans
      (mul_le_mul_of_nonneg_right hh.2 (Real.log_natCast_nonneg p))
    apply ht.trans_eq; ring
  have trunc := euler_subset_truncate L w (fun p => Real.log p) (fun p hp => (hwp (incl hp)).1)
    (fun p _ => Real.log_natCast_nonneg p) (mul_pos (by norm_num) (Real.log_pos hN')) mean
  have hprime {T : Finset ℕ} (ht : T ∈ good) : ∀ p ∈ T, p.Prime :=
    fun p hp => (mem_filter.mp (incl (mem_powerset.mp (mem_filter.mp ht).1 hp))).2
  have hf {T} (ht : T ∈ good) : (P T).primeFactors = T := Nat.primeFactors_prod (hprime ht)
  have hm {T} (ht : T ∈ good) : P T ∈ lowerModuli k M := by
    have hposT : 0 < P T := prod_pos fun p hp => (hprime ht p hp).pos
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hposT,le_trans ?_ hM⟩,?_,?_⟩
    · have he : Real.log (P T) = ∑ p ∈ T, Real.log p := by
        simp only [P,Nat.cast_prod, Real.log_prod _ _ fun p hp => Nat.cast_ne_zero.mpr (hprime ht p hp).ne_zero]
      have hlg := (mem_filter.mp ht).2
      change ∑ p ∈ T, Real.log p ≤ 2*(4*Real.log N) at hlg
      have hl : Real.log (P T) ≤ Real.log ((N:ℝ)^8) := by rw [he,Real.log_pow]; norm_num; linarith
      exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hposT) (by positivity)).mp hl
    · apply (Selberg.Progressions.sievingProduct_squarefree 1 N).squarefree_of_dvd
      apply prod_dvd_prod_of_subset _ _ id
      intro p hp
      have hL := mem_powerset.mp (mem_filter.mp ht).1 hp
      have hh := mem_filter.mp (incl hL)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hh.2.pos,(mem_Icc.mp hh.1).2⟩,hh.2,hh.2.not_dvd_one⟩
    · intro p hp
      exact (mem_filter.mp (mem_powerset.mp (mem_filter.mp ht).1 (hf ht ▸ hp))).2
  have hwt {T} (ht : T ∈ good) : (∏ p ∈ T, w p) = cofactorWeight B β (P T) := by
    simp only [cofactorWeight,hf ht,w]
  have hinj : Set.InjOn P ↑good := by
    intro T ht U hu he
    exact (hf ht).symm.trans ((congrArg Nat.primeFactors he).trans (hf hu))
  have H : (∑ T ∈ good, ∏ p ∈ T, w p) ≤ ∑ n ∈ lowerModuli k M, cofactorWeight B β n := by
    rw [sum_congr rfl (fun T ht => hwt ht),← sum_image (fun a ha b hb he => hinj ha hb he)]
    apply sum_le_sum_of_subset_of_nonneg
    · rintro n hn
      obtain ⟨_, ht,rfl⟩ := mem_image.mp hn
      exact hm ht
    · intro n _ _
      unfold cofactorWeight
      exact prod_nonneg fun p hp => div_nonneg (mul_nonneg hB (Real.rpow_nonneg
        (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)).le) _)) (Nat.cast_nonneg _)
  have ht := trunc.trans (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 2))
  exact eul.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul ht hsprod (prod_nonneg fun p hp => hpos (mem_filter.mp hp).1)
      (le_trans (prod_nonneg fun p hp => hpos (incl hp)) ht)) (Real.exp_pos _).le).trans_eq (by ring))


/-- The log-power lower bound for the exact squarefree-modulus sum used
after counting good primes, with the manuscript's real cutoff X^(1/4). -/
theorem weighted_mass_log_cutoff (k : ℕ) (X B β : ℝ) (hB : 0≤B) (hB2 : B≤2) (hβ : 0≤β) (hβ2 : β≤2)
    (hX : (2:ℝ)^32 ≤ X) :
    (Real.log X)^(B) ≤
      ((32:ℝ)^(B) * (Real.exp (5*B) * (3:ℝ)^(k+1) * 2)) *
        ∑ n ∈ lowerModuli k ⌊X^(1/4:ℝ)⌋₊, cofactorWeight B β n := by
  let z := X^(1/32:ℝ)
  let N := ⌊z⌋₊
  have hX1 : 1 ≤ X := by norm_num at hX; linarith
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  have hz2 : 2 ≤ z := by
    have H := Real.rpow_le_rpow (by positivity) hX (by norm_num : (0:ℝ) ≤ 1/32)
    rw [← Real.rpow_natCast (2:ℝ) 32,← Real.rpow_mul (by norm_num)] at H
    norm_num at H
    exact H
  have hN : 1 < N := Nat.le_floor (by simpa only [Nat.cast_ofNat] using hz2)
  have hNM : N^8 ≤ ⌊X^(1/4:ℝ)⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)) (Nat.floor_le (by linarith : 0 ≤ z)) 8).trans_eq ?_
    change (X^(1/32:ℝ))^8 = _
    rw [← Real.rpow_natCast _ 8,← Real.rpow_mul hX0.le]
    norm_num
  have hlog : Real.log X ≤ 32 * Real.log ((N:ℝ)+1) := by
    have hh := Real.log_le_log (by linarith : 0 < z) (Nat.lt_floor_add_one z).le
    dsimp only [z] at hh
    rw [Real.log_rpow hX0] at hh
    change Real.log ((⌊z⌋₊:ℝ)+1) ≥ _ at hh
    dsimp only [N]
    linarith
  have H := Real.rpow_le_rpow (Real.log_nonneg hX1) hlog (by positivity : 0 ≤ B)
  rw [Real.mul_rpow (by norm_num) (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) N; linarith : 1 ≤ (N:ℝ)+1))] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (weighted_mass_truncated k N _ B β hB hB2 hβ hβ2 hN hNM) (by positivity)).trans_eq
    (mul_assoc _ _ _).symm)


#print axioms weighted_mass_log_cutoff
end Erdos394.Weighted

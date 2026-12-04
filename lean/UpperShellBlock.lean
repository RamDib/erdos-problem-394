import Erdos394
import SelbergNormalizer
import Mathlib.Data.ZMod.Units

open Finset
open scoped BigOperators
namespace Erdos394.UpperShell
open Erdos394.Selberg.Progressions
noncomputable section

/-- The progression weight is a finite least coefficient. It exists even
for a nonunit residue, since the coefficient s is always admissible. -/
private theorem existsCoefficient {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (a : ℕ) :
    ∃ b, 0 < b ∧ s ∣ window k (a*b) :=
  ⟨s,hs,(dvd_mul_left s a).trans (by simpa using factor_dvd_window (m := a*s) (i := 0) hk)⟩

def leastCoefficient {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (a : ℕ) : ℕ :=
  Nat.find (existsCoefficient hk hs a)

theorem leastCoefficient_spec {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (a : ℕ) :
    0 < leastCoefficient hk hs a ∧ s ∣ window k (a * leastCoefficient hk hs a) :=
  Nat.find_spec (existsCoefficient hk hs a)

theorem leastCoefficient_le {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (a b : ℕ)
    (hb : 0 < b) (hdiv : s ∣ window k (a*b)) : leastCoefficient hk hs a ≤ b :=
  Nat.find_min' (existsCoefficient hk hs a) ⟨hb,hdiv⟩

private theorem window_congr {m a b : ℕ} (hab : Nat.ModEq m a b) (k : ℕ) :
    Nat.ModEq m (window k a) (window k b) := by
  induction k with
  | zero => exact Nat.ModEq.refl 1
  | succ k ih => rw [window_succ,window_succ]; exact ih.mul (hab.add_right _)

/-- For n=s*r the candidate r*b provides a genuine positive root modulo n. -/
theorem t_split_le {k s r a : ℕ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r)
    (hco : s.Coprime r) (hmod : Nat.ModEq s r a) :
    t k (s*r) ≤ r * leastCoefficient hk hs a := by
  let b := leastCoefficient hk hs a
  obtain ⟨hb,hdiv⟩ := leastCoefficient_spec hk hs a
  apply t_le_of_dvd (Nat.mul_pos hr hb)
  apply hco.mul_dvd_of_dvd_of_dvd
  · exact ((window_congr (hmod.mul_right b) k).dvd_iff (dvd_refl s)).mpr hdiv
  · exact (dvd_mul_right r b).trans (by simpa using factor_dvd_window (m := r*b) (i := 0) hk)

/-- Mean normalized least coefficient over reduced classes modulo s. -/
def meanFraction {k s : ℕ} [NeZero s] (hk : 0 < k) (hs : 0 < s) : ℝ :=
  (∑ a : (ZMod s)ˣ, (leastCoefficient hk hs (a : ZMod s).val : ℝ)) /
    ((s : ℝ) * s.totient)

private def unitKey (s r : ℕ) : (ZMod s)ˣ :=
  if h : r.Coprime s then ZMod.unitOfCoprime r h else 1

private theorem coe_unitKey {s r : ℕ} (h : r.Coprime s) :
    ((unitKey s r : (ZMod s)ˣ) : ZMod s) = r := by
  unfold unitKey
  rw [dif_pos h,ZMod.coe_unitOfCoprime]

/-- Arithmetic shell with a fixed extra divisor d. Its remaining coordinate v
may be any finite subset of positive rough integers coprime to s. -/
theorem rough_fiber_sum {k s d : ℕ} [NeZero s] (hk : 0 < k) (hs : 0 < s)
    (hd : 0 < d) (hds : d.Coprime s) (V : Finset ℕ)
    (Y z X : ℝ) (hX : 1 ≤ X) (hY : 0 ≤ Y) (hz : 1 < z)
    (hzX : z ≤ X^(1/100 : ℝ)) (hYX : X^(1/3 : ℝ) ≤ Y/s)
    (hV : ∀ v ∈ V, 0 < v ∧ (v : ℝ) ≤ Y ∧ v.Coprime s ∧
       ∀ p : ℕ, p.Prime → p ∣ v → z < (p : ℝ)) :
    (∑ v ∈ V, (t k (s*(d*v)) : ℝ)) ≤
      3 * d * (Y^2) * s / Real.log z * meanFraction hk hs := by
  classical
  let u : (ZMod s)ˣ := unitKey s d
  let B (a : (ZMod s)ˣ) : ℝ := leastCoefficient hk hs (a : ZMod s).val
  let C := 3 * (Y / ((s.totient : ℝ) * Real.log z))
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hφ : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
  have hlog := Real.log_pos hz
  rw [← sum_fiberwise V (unitKey s)]
  calc
    _ ≤ ∑ a : (ZMod s)ˣ, C * ((d : ℝ)*Y*B (u*a)) := by
      apply sum_le_sum
      intro a _
      let V' := V.filter (fun v => unitKey s v = a)
      have hpart {v : ℕ} (hv : v ∈ V') := (mem_filter.mp hv)
      have hget {v : ℕ} (hv : v ∈ V') : (a : ZMod s) = (v : ZMod s) := by
        rw [← (hpart hv).2,coe_unitKey (hV v (hpart hv).1).2.2.1]
      have hsub : V' ⊆ roughProgressionReal Y s (a : ZMod s).val z := by
        intro v hv
        obtain ⟨hv0,hvY,_,hrough⟩ := hV v (hpart hv).1
        exact (mem_roughProgressionReal hY (by linarith)).mpr ⟨hv0,hvY,
          (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [ZMod.natCast_zmod_val,hget hv]),hrough⟩
      have hsize : (V'.card : ℝ) ≤ C :=
        (show (V'.card : ℝ) ≤ (roughProgressionReal Y s (a : ZMod s).val z).card by
          exact_mod_cast card_le_card hsub).trans (roughProgressionReal_card_le Y z s _ hX hs hz hzX hYX)
      have hbound (v : ℕ) (hv : v ∈ V') : (t k (s*(d*v)) : ℝ) ≤ (d : ℝ)*Y*B (u*a) := by
        obtain ⟨hv0,hvY,hvs,_⟩ := hV v (hpart hv).1
        have he : Nat.ModEq s (d*v) ((u*a : (ZMod s)ˣ) : ZMod s).val :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
            rw [ZMod.natCast_zmod_val,Units.val_mul,Nat.cast_mul,hget hv,coe_unitKey hds])
        have ht := t_split_le hk hs (Nat.mul_pos hd hv0) (hds.symm.mul_right hvs.symm) he
        calc
          _ ≤ (d : ℝ)*v*B (u*a) := by dsimp [B]; exact_mod_cast ht
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvY (by positivity)) (by dsimp [B]; positivity)
      change (∑ v ∈ V', _) ≤ _
      have hnn : 0 ≤ (d : ℝ)*Y*B (u*a) := by dsimp [B]; positivity
      exact (sum_le_sum hbound).trans (by simpa using (mul_le_mul_of_nonneg_right hsize hnn))
    _ = _ := by
      have hperm : (∑ a : (ZMod s)ˣ, B (u*a)) = ∑ a, B a := Equiv.sum_comp (Equiv.mulLeft u) B
      simp only [← mul_sum,hperm]
      change _ = _ * ((∑ a : (ZMod s)ˣ, B a) / ((s : ℝ)*s.totient))
      dsimp [C]
      field_simp
      ring

/-- The two complimentary filtered lists retain every prime power. -/
theorem smooth_mul_rough {n : ℕ} (hn : 0 < n) (z : ℕ) :
    smoothPart n z * roughPart n z = n := by
  unfold smoothPart roughPart
  apply Eq.trans _ (Nat.prod_primeFactorsList hn.ne')
  generalize n.primeFactorsList = l
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases h : p ≤ z
    · simpa [h,show ¬ z < p by omega, mul_assoc] using congrArg (p * ·) ih
    · simpa [h,show z < p by omega, mul_left_comm, mul_assoc] using congrArg (p * ·) ih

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

theorem coprime_smooth_rough (n z : ℕ) : (smoothPart n z).Coprime (roughPart n z) := by
  by_contra h
  obtain ⟨p,hp,hps,hpr⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hle : p ≤ z := of_decide_eq_true (prime_dvd_filtered (f := fun x => decide (x ≤ z)) (n := n) hp hps)
  have hlt : z < p := of_decide_eq_true (prime_dvd_filtered (f := fun x => decide (z < x)) (n := n) hp hpr)
  omega

/-- The exact fiber estimate for original n, with prescribed smooth part s
and prescribed divisor d of the rough part. Its factor 1/d is the input
to the Rankin bound in the second adaptive case. -/
theorem smooth_fiber_bound {k s d : ℕ} [NeZero s] (hk : 0 < k) (hs : 0 < s)
    (hd : 0 < d) (T : Finset ℕ) (z X : ℝ) (hX : 1 ≤ X) (hz : 1 < z)
    (hzX : z ≤ X^(1/100 : ℝ)) (hYX : X^(1/3 : ℝ) ≤ X/((s:ℝ)*d)/s)
    (hT : ∀ n ∈ T, 0 < n ∧ (n:ℝ) ≤ X ∧ smoothPart n ⌊z⌋₊ = s ∧ d ∣ roughPart n ⌊z⌋₊) :
    (∑ n ∈ T, (t k n : ℝ)) ≤
      (3 * X^2 / ((s:ℝ)*d*Real.log z)) * meanFraction hk hs := by
  classical
  by_cases hne : T.Nonempty
  · let v (n : ℕ) := roughPart n ⌊z⌋₊ / d
    have hfac {n : ℕ} (hn : n ∈ T) : s*(d*v n) = n := by
      rw [show d*v n = roughPart n ⌊z⌋₊ from Nat.mul_div_cancel' (hT n hn).2.2.2,← (hT n hn).2.2.1]
      exact smooth_mul_rough (hT n hn).1 _
    have hco {n : ℕ} (hn : n ∈ T) : s.Coprime (roughPart n ⌊z⌋₊) := by
      simpa only [(hT n hn).2.2.1] using coprime_smooth_rough n ⌊z⌋₊
    obtain ⟨w,hw⟩ := hne
    have hds := ((hco hw).of_dvd_right (hT w hw).2.2.2).symm
    let V := T.image v
    have hV (b : ℕ) (hb : b ∈ V) : 0 < b ∧ (b : ℝ) ≤ X/((s:ℝ)*d) ∧ b.Coprime s ∧
        ∀ p : ℕ, p.Prime → p ∣ b → z < (p:ℝ) := by
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hb
      have hf := hfac hn
      have hnn := (hT n hn).1
      have hsd : 0 < (s : ℝ)*d := by positivity
      have hr : d*v n = roughPart n ⌊z⌋₊ := Nat.mul_div_cancel' (hT n hn).2.2.2
      have hdv : v n ∣ roughPart n ⌊z⌋₊ := hr ▸ dvd_mul_left _ _
      refine ⟨Nat.pos_of_ne_zero (fun he => by simp [he] at hf; omega), ?_, ((hco hn).of_dvd_right hdv).symm, ?_⟩
      · apply (le_div_iff₀ hsd).mpr
        have hcast : (s:ℝ)*((d:ℝ)*(v n:ℝ)) = (n:ℝ) := by exact_mod_cast hf
        linarith only [(show (v n:ℝ)*((s:ℝ)*d) = n by linarith only [hcast]),(hT n hn).2.1]
      · intro p hp hpb
        have hlt : ⌊z⌋₊ < p := of_decide_eq_true (prime_dvd_filtered (n := n)
          (f := fun x => decide (⌊z⌋₊ < x)) hp (hpb.trans hdv))
        exact (Nat.floor_lt (by linarith : 0 ≤ z)).mp hlt
    have ha := rough_fiber_sum hk hs hd hds V (X/((s:ℝ)*d)) z X hX (by positivity) hz hzX hYX hV
    change (∑ b ∈ T.image v, (t k (s*(d*b)) : ℝ)) ≤ _ at ha
    have hinj : ∀ a ∈ T, ∀ b ∈ T, v a = v b → a = b := fun a ha b hb he =>
      (hfac ha).symm.trans ((congrArg (fun x => s*(d*x)) he).trans (hfac hb))
    rw [sum_image hinj] at ha
    have hsum : (∑ n ∈ T, (t k (s*(d*v n)) : ℝ)) = ∑ n ∈ T, (t k n : ℝ) :=
      sum_congr rfl fun _ hn => by rw [hfac hn]
    rw [hsum] at ha
    apply ha.trans_eq
    have hsr : (s:ℝ) ≠ 0 := by positivity
    have hdr : (d:ℝ) ≠ 0 := by positivity
    have hlog := (Real.log_pos hz).ne'
    field_simp [hsr,hdr,hlog]
    ring
  · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
    unfold meanFraction
    have hlog := Real.log_pos hz
    positivity

/-- A usable totalization for summation over ordinary natural indices. -/
def shellMean (k s : ℕ) : ℝ :=
  if hk : 0 < k then if hs : 0 < s then
    haveI : NeZero s := ⟨hs.ne'⟩
    meanFraction hk hs
  else 0 else 0

private theorem shellMean_pos_eq {k s : ℕ} [NeZero s] (hk : 0 < k) (hs : 0 < s) :
    shellMean k s = meanFraction hk hs := by unfold shellMean; rw [dif_pos hk,dif_pos hs]

/-- Any covering set of band divisors works. A witness is chosen separately
for each n, avoiding all overcounting issues before the sieve inequality. -/
theorem divisor_shell_bound {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (T D : Finset ℕ)
    (z X : ℝ) (hX : 1 ≤ X) (hz : 1 < z) (hzX : z ≤ X^(1/100 : ℝ))
    (hD : ∀ d ∈ D, 0 < d ∧ X^(1/3 : ℝ) ≤ X/((s:ℝ)*d)/s)
    (hT : ∀ n ∈ T, 0 < n ∧ (n:ℝ) ≤ X ∧ smoothPart n ⌊z⌋₊ = s ∧ ∃ d ∈ D, d ∣ roughPart n ⌊z⌋₊) :
    (∑ n ∈ T, (t k n : ℝ)) ≤
      3 * X^2 / ((s:ℝ)*Real.log z) * shellMean k s * (∑ d ∈ D, (d:ℝ)⁻¹) := by
  classical
  letI : NeZero s := ⟨hs.ne'⟩
  let pick (n : ℕ) := if hn : n ∈ T then (hT n hn).2.2.2.choose else 1
  have hp {n : ℕ} (hn : n ∈ T) : pick n ∈ D ∧ pick n ∣ roughPart n ⌊z⌋₊ := by
    simpa only [pick,dif_pos hn] using (hT n hn).2.2.2.choose_spec
  rw [← sum_fiberwise_of_maps_to (g := pick) (fun n hn => (hp (n := n) hn).1) (fun n => (t k n : ℝ)),
    mul_sum]
  apply sum_le_sum
  intro d hd
  apply (smooth_fiber_bound hk hs (hD d hd).1 _ z X hX hz hzX (hD d hd).2 ?_).trans_eq
  · rw [shellMean_pos_eq hk hs]
    ring
  · intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    exact ⟨(hT n hn).1,(hT n hn).2.1,(hT n hn).2.2.1,he ▸ (hp hn).2⟩

/-- Sieve length after extraction of a bounded band divisor. -/
theorem band_length {X s d Z : ℝ} (hX : 1 ≤ X) (hs : 0 < s) (hd : 0 < d)
    (hsX : s ≤ X^(1/6 : ℝ)) (hdX : d ≤ X^(1/6 : ℝ)*Z)
    (hZX : Z ≤ X^(1/100 : ℝ)) :
    X^(1/3 : ℝ) ≤ X/(s*d)/s := by
  have hx : 0 < X := zero_lt_one.trans_le hX
  apply (le_div_iff₀ hs).mpr
  apply (le_div_iff₀ (mul_pos hs hd)).mpr
  calc
    _ = X^(1/3 : ℝ) * s * s * d := by ring
    _ ≤ X^(1/3 : ℝ) * X^(1/6 : ℝ) * X^(1/6 : ℝ) * (X^(1/6 : ℝ) * X^(1/100 : ℝ)) := by
      gcongr
      exact hdX.trans (mul_le_mul_of_nonneg_left hZX (by positivity))
    _ = X^((1/3 : ℝ)+1/6+1/6+(1/6+1/100)) := by simp only [Real.rpow_add hx]
    _ ≤ X^((1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
    _ = X := Real.rpow_one X

/-- Explicit divisor support of the failed-cutoff branch, with finite caps
retained while sieving, including any repeated prime factors. -/
def bandDivisors (z Z T : ℕ) : Finset ℕ :=
  (Ioc T (T*Z)).filter fun d => ∀ p ∈ d.primeFactors, z < p ∧ p ≤ Z

/-- The contribution at a fixed smooth part in the small-s, previous-cutoff
failed branch. No bound on the mean of the twists or on the harmonic band
sum is assumed. -/
theorem failed_cutoff_small_s {k s T Z : ℕ} (hk : 0 < k) (hs : 0 < s) (hT : 1 ≤ T)
    (N : Finset ℕ) (z X : ℝ) (hX : 1 ≤ X) (hz : 1 < z) (hzZ : ⌊z⌋₊ ≤ Z)
    (hzX : z ≤ X^(1/100 : ℝ)) (hZX : (Z:ℝ) ≤ X^(1/100 : ℝ))
    (hsT : s ≤ T) (hTX : (T:ℝ) ≤ X^(1/6 : ℝ))
    (hN : ∀ n ∈ N, 0 < n ∧ (n:ℝ) ≤ X ∧ smoothPart n ⌊z⌋₊ = s ∧ T*T < smoothPart n Z) :
    (∑ n ∈ N, (t k n : ℝ)) ≤
      3 * X^2 / ((s:ℝ)*Real.log z) * shellMean k s *
        ∑ d ∈ bandDivisors ⌊z⌋₊ Z T, (d:ℝ)⁻¹ := by
  apply divisor_shell_bound hk hs _ _ _ _ hX hz hzX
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

private theorem basic_length {X s : ℝ} (hX : 1 ≤ X) (hs : 0 < s) (h : s ≤ X^(1/3 : ℝ)) :
    X^(1/3 : ℝ) ≤ X/(s*1)/s := by
  have hx : 0 < X := zero_lt_one.trans_le hX
  rw [mul_one]
  apply (le_div_iff₀ hs).mpr
  apply (le_div_iff₀ hs).mpr
  calc
    _ ≤ X^(1/3 : ℝ)*X^(1/3 : ℝ)*X^(1/3 : ℝ) := by gcongr
    _ = X := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num

theorem shellMean_nonneg (k s : ℕ) : 0 ≤ shellMean k s := by
  unfold shellMean
  split
  · split
    · unfold meanFraction; positivity
    · exact le_rfl
  · exact le_rfl

/-- The unconditioned sieve bound, for actual integer labels n in an arbitrary
subset of the first cutoff. Replacing N by a later-cutoff subset is valid. -/
theorem unconditioned_cutoff {k : ℕ} (hk : 0 < k) (N : Finset ℕ) (z X : ℝ)
    (hX : 1 ≤ X) (hz : 1 < z) (hzX : z ≤ X^(1/100 : ℝ))
    (hN : ∀ n ∈ N, 0 < n ∧ (n:ℝ) ≤ X ∧ (smoothPart n ⌊z⌋₊ : ℝ) ≤ X^(1/3 : ℝ)) :
    (∑ n ∈ N, (t k n : ℝ)) ≤ 3 * X^2 / Real.log z *
      ∑ s ∈ N.image (fun n => smoothPart n ⌊z⌋₊), shellMean k s / s := by
  classical
  let f (n : ℕ) := smoothPart n ⌊z⌋₊
  rw [mul_sum,← sum_fiberwise_of_maps_to (g := f) (fun n hn => mem_image_of_mem f hn) (fun n => (t k n : ℝ))]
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
  haveI : NeZero s := ⟨hs0.ne'⟩
  apply (smooth_fiber_bound (d := 1) hk hs0 (by decide) _ _ _ hX hz hzX
    (by simpa using (basic_length hX (by exact_mod_cast hs0) hsX)) ?_).trans_eq
  · rw [shellMean_pos_eq hk hs0]
    push_cast
    ring
  · intro n hn
    obtain ⟨hn,he'⟩ := mem_filter.mp hn
    exact ⟨(hN n hn).1,(hN n hn).2.1,he',one_dvd _⟩

/-- For the later shell, sum the small-s failed-cutoff bound over all smooth
parts while retaining the *same* finite harmonic band factor. -/
theorem small_part_cutoff {k T Z : ℕ} (hk : 0 < k) (hT : 1 ≤ T)
    (N : Finset ℕ) (z X : ℝ) (hX : 1 ≤ X) (hz : 1 < z) (hzZ : ⌊z⌋₊ ≤ Z)
    (hzX : z ≤ X^(1/100 : ℝ)) (hZX : (Z:ℝ) ≤ X^(1/100 : ℝ))
    (hTX : (T:ℝ) ≤ X^(1/6 : ℝ))
    (hN : ∀ n ∈ N, 0 < n ∧ (n:ℝ) ≤ X ∧ smoothPart n ⌊z⌋₊ ≤ T ∧ T*T < smoothPart n Z) :
    (∑ n ∈ N, (t k n : ℝ)) ≤
      (3 * X^2 / Real.log z * ∑ s ∈ N.image (fun n => smoothPart n ⌊z⌋₊), shellMean k s / s) *
        ∑ d ∈ bandDivisors ⌊z⌋₊ Z T, (d:ℝ)⁻¹ := by
  classical
  let f (n : ℕ) := smoothPart n ⌊z⌋₊
  rw [mul_sum (s := N.image f),sum_mul,← sum_fiberwise_of_maps_to (g := f) (fun n hn => mem_image_of_mem f hn) (fun n => (t k n : ℝ))]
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
  apply (failed_cutoff_small_s hk hs0 hT _ _ _ hX hz hzZ hzX hZX (hN w hw).2.2.1 hTX ?_).trans_eq
  · ring
  · intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    exact ⟨(hN n hn).1,(hN n hn).2.1,he,(hN n hn).2.2.2⟩

end
end Erdos394.UpperShell
#print axioms Erdos394.UpperShell.t_split_le
#print axioms Erdos394.UpperShell.rough_fiber_sum
#print axioms Erdos394.UpperShell.smooth_fiber_bound
#print axioms Erdos394.UpperShell.divisor_shell_bound
#print axioms Erdos394.UpperShell.band_length
#print axioms Erdos394.UpperShell.failed_cutoff_small_s
#print axioms Erdos394.UpperShell.unconditioned_cutoff
#print axioms Erdos394.UpperShell.small_part_cutoff

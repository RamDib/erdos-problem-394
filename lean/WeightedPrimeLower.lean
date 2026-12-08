import LowerPrimeBlock
import WeightedEulerLower

/-! Prime-splitting lower bound with the full positive arithmetic weight. -/
open Finset Filter Erdos394.Lower Erdos394.ArithmeticMean
noncomputable section
namespace Erdos394.Weighted

private theorem prime_mul_omega {p s : ℕ} (hs : 0<s) (hp : p.Prime) (hlt : s<p) :
    omega (p*s) = omega s + 1 := by
  unfold omega
  rw [Nat.primeFactors_mul hp.ne_zero hs.ne',hp.primeFactors,← insert_eq,
    card_insert_of_not_mem]
  intro h
  exact (not_le.mpr hlt) (Nat.le_of_dvd hs (Nat.dvd_of_mem_primeFactors h))

theorem weighted_good_prime_products {k X : ℕ} (S : Finset ℕ) (C : ℕ → Finset ℕ)
    (V : ℕ → ℕ) (β u : ℝ) (hβ : 0≤β) (hu : 0≤u)
    (hs : ∀ s ∈ S,0<s)
    (hp : ∀ s ∈ S, ∀ p ∈ C s, p.Prime ∧ s < p ∧ p*s ≤ X) :
    ∑ s ∈ S, ((V s:ℝ)^β * u^(omega s+1) *
      ((C s).filter (fun p => V s < t k (p*s))).card) ≤ wsum k X β u := by
  classical
  let G (s : ℕ) := (C s).filter (fun p => V s < t k (p*s))
  let F := S.sigma G
  let idx (z : (s : ℕ) × ℕ) := z.2*z.1
  have spec (z : (s : ℕ) × ℕ) (hz : z ∈ F) :
      0<z.1 ∧ z.2.Prime ∧ z.1<z.2 ∧ idx z≤X ∧ V z.1<t k (idx z) := by
    obtain ⟨hh,hp'⟩ := mem_sigma.mp hz
    obtain ⟨hmem,hgood⟩ := mem_filter.mp hp'
    obtain ⟨hpr,hlt,hle⟩ := hp _ hh _ hmem
    exact ⟨hs _ hh,hpr,hlt,hle,hgood⟩
  have inj : ∀ a ∈ F, ∀ b ∈ F, idx a = idx b → a = b := by
    rintro ⟨s,p⟩ ha ⟨s',p'⟩ hb he
    obtain ⟨h1,h2,h3,_⟩ := spec _ ha
    obtain ⟨h4,h5,h6,_⟩ := spec _ hb
    obtain ⟨rfl,rfl⟩ := recover_large_prime h2 h5 h1 h4 h3 h6 he
    rfl
  calc
    _ = ∑ s ∈ S, ∑ _p ∈ G s, (V s:ℝ)^β*u^(omega s+1) := by simp [G,mul_comm]
    _ = ∑ z ∈ F, (V z.1:ℝ)^β*u^(omega z.1+1) := sum_sigma' _ _ _
    _ ≤ ∑ z ∈ F, (t k (idx z):ℝ)^β*u^(omega (idx z)) := by
      apply sum_le_sum
      intro z hz
      obtain ⟨h1,h2,h3,_,h5⟩ := spec z hz
      rw [show omega (idx z)=omega z.1+1 from prime_mul_omega h1 h2 h3]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h5.le) hβ) (pow_nonneg hu _)
    _ = ∑ n ∈ F.image idx, (t k n:ℝ)^β*u^(omega n) :=
      (sum_image (f:=fun n => (t k n:ℝ)^β*u^(omega n)) inj).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ =>
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hu _))
      intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      obtain ⟨h1,h2,_,h4,_⟩ := spec z hz
      exact mem_Icc.mpr ⟨Nat.mul_pos h2.pos h1,h4⟩

theorem weighted_prime_split_lower (β u : ℝ) (hβ : 0≤β) (hu : 0≤u) {k X : ℕ} (hk : 0 < k) (S : Finset ℕ)
    (C : ℕ → Finset ℕ) (V P : ℕ → ℕ) (A : ℕ → ℝ)
    (hs : ∀ s ∈ S, Squarefree s ∧ ∀ l ∈ s.primeFactors,k ≤ l)
    (hP : ∀ s ∈ S,0 < P s) (hA : ∀ s ∈ S,0 ≤ A s)
    (hC : ∀ s ∈ S,∀ p ∈ C s,p.Prime ∧ s < p ∧ p*s ≤ X ∧ k ≤ p ∧ P s ≤ p)
    (hAP : ∀ s ∈ S,∀ z, z ∣ s → ∀ b : ℕ,b.Coprime z →
      (((C s).filter (fun p => p ≡ b [MOD z])).card : ℝ) ≤ A s / (z.totient : ℝ)) :
    ∑ s ∈ S, ((V s : ℝ)^β*u^(omega s+1)) * (((C s).card : ℝ) -
      (k : ℝ)^(s.primeFactors.card+1) * ((V s+k : ℕ)/(P s : ℝ)) * A s / (s.totient : ℝ))
        ≤ wsum k X β u := by
  apply le_trans _ (weighted_good_prime_products S C V β u hβ hu (fun s h => Nat.pos_of_ne_zero (hs s h).1.ne_zero)
    (fun s h p hp => ⟨(hC s h p hp).1,(hC s h p hp).2.1,(hC s h p hp).2.2.1⟩))
  apply sum_le_sum
  intro s h
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hu _))
  let q : ↥s.primeFactors → ℕ := Subtype.val
  have hq (i : ↥s.primeFactors) : (q i).Prime := Nat.prime_of_mem_primeFactors i.property
  have he : ∏ i,q i = s := by
    change ∏ i : ↥s.primeFactors,(i : ℕ) = s
    exact (prod_coe_sort s.primeFactors (fun l => l)).trans (Nat.prod_primeFactors_of_squarefree (hs s h).1)
  have hc (p : ℕ) (hpC : p ∈ C s) :
      p.Prime ∧ k ≤ p ∧ P s ≤ p ∧ ∀ i,p.Coprime (q i) := by
    obtain ⟨hp,hlt,_,hkp,hlo⟩ := hC s h p hpC
    refine ⟨hp,hkp,hlo,fun i => (Nat.coprime_primes hp (hq i)).2 ?_⟩
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (hs s h).1.ne_zero) (Nat.dvd_of_mem_primeFactors i.property)
    change p ≠ (i : ℕ)
    omega
  have hb := bad_primes_bound (V := V s) q hq (fun _ _ hne => (Nat.coprime_primes (hq _) (hq _)).2 (fun heq => hne (Subtype.ext heq)))
    (fun i => (hs s h).2 i i.property) hk (C s) hc (hP s h) (A s) (hA s h)
    (fun z hd b hb => hAP s h z (by rwa [← he]) b hb)
  rw [he,Fintype.card_coe] at hb
  have hcount := filter_card_add_filter_neg_card_eq_card (s := C s) (fun p => t k (p*s) ≤ V s)
  simp only [not_le] at hcount
  have hcount' := congrArg (Nat.cast : ℕ → ℝ) hcount
  push_cast at hcount'
  linarith

/-- Selberg supplies the progression bound for the very primes used in the
lower construction; Brun--Titchmarsh is not required as an external input. -/
theorem weighted_prime_split_sieved (β u : ℝ) (hβ : 0≤β) (hu : 0≤u) {k X : ℕ} (hk : 0 < k) (hX : (1 : ℝ) ≤ X) (S : Finset ℕ)
    (C : ℕ → Finset ℕ) (V P : ℕ → ℕ) (Y : ℕ → ℝ) (Z : ℝ)
    (hZ : 1 < Z) (hZX : Z ≤ (X : ℝ)^(1/100 : ℝ))
    (hs : ∀ s ∈ S,Squarefree s ∧ ∀ l ∈ s.primeFactors,k ≤ l)
    (hP : ∀ s ∈ S,0 < P s) (hY : ∀ s ∈ S, (X : ℝ)^(1/3 : ℝ) ≤ Y s / s)
    (hC : ∀ s ∈ S,∀ p ∈ C s,p.Prime ∧ s < p ∧ p*s ≤ X ∧ k ≤ p ∧ P s ≤ p ∧ Z < p ∧ (p : ℝ) ≤ Y s) :
    ∑ s ∈ S, ((V s : ℝ)^β*u^(omega s+1)) * (((C s).card : ℝ) -
      (k : ℝ)^(s.primeFactors.card+1) * ((V s+k : ℕ)/(P s : ℝ)) *
        (3 * Y s / Real.log Z) / (s.totient : ℝ)) ≤ wsum k X β u := by
  have hYs (s : ℕ) (h : s ∈ S) : 0 ≤ Y s := by
    have hss : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero (hs s h).1.ne_zero
    have hx := Real.rpow_pos_of_pos (zero_lt_one.trans_le hX) (1/3 : ℝ)
    exact ((lt_div_iff₀ hss).mp (hx.trans_le (hY s h))).le.trans' (by simp)
  apply weighted_prime_split_lower β u hβ hu hk S C V P (fun s => 3 * Y s / Real.log Z) hs hP
    (fun s h => div_nonneg (mul_nonneg (by norm_num) (hYs s h)) (Real.log_pos hZ).le)
    (fun s h p hp => by obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := hC s h p hp; exact ⟨h₁,h₂,h₃,h₄,h₅⟩)
  intro s h z hz b _
  have hsn := Nat.pos_of_ne_zero (hs s h).1.ne_zero
  have hzn : 0 < z := Nat.pos_of_dvd_of_pos hz hsn
  have hzR : (0 : ℝ) < z := by exact_mod_cast hzn
  have hle : (z : ℝ) ≤ s := by exact_mod_cast Nat.le_of_dvd hsn hz
  have hratio := (hY s h).trans (div_le_div_of_nonneg_left (hYs s h) hzR hle)
  have hsub : (C s).filter (fun p => p ≡ b [MOD z]) ⊆ Selberg.Progressions.roughProgressionReal (Y s) z b Z := by
    intro p hp
    obtain ⟨hmem,hm⟩ := mem_filter.mp hp
    obtain ⟨hpr,_,_,_,_,hlow,hupper⟩ := hC s h p hmem
    refine (Selberg.Progressions.mem_roughProgressionReal (hYs s h) (by linarith)).2
      ⟨hpr.pos,hupper,hm,fun l hpl hd => ?_⟩
    rwa [(Nat.prime_dvd_prime_iff_eq hpl hpr).mp hd]
  calc
    _ ≤ _ := (by exact_mod_cast card_le_card hsub :
      ((filter (fun p => p ≡ b [MOD z]) (C s)).card : ℝ) ≤ (Selberg.Progressions.roughProgressionReal (Y s) z b Z).card)
    _ ≤ _ := (Selberg.Progressions.roughProgressionReal_card_le (Y s) Z z b hX hzn hZ hZX hratio).trans_eq (by ring)


/-- The lower Euler weight equals the totient expression in formula (4.1). -/
theorem cofactorWeight_eq (B β : ℝ) {s : ℕ} (hs : Squarefree s) :
    cofactorWeight B β s = B^(omega s) * ((s.totient:ℝ)/s)^β / s := by
  have hp : 0<s := Nat.pos_of_ne_zero hs.ne_zero
  have he := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors s)
  push_cast at he
  have hp0 : (s:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpr : ∏ p ∈ s.primeFactors,(p:ℝ) = (s:ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  have hφ : (s.totient:ℝ)/s = ∏ p ∈ s.primeFactors, (1-(p:ℝ)⁻¹) := by
    apply (div_eq_iff hp0).mpr; simpa [mul_comm] using he
  rw [cofactorWeight,prod_div_distrib,prod_mul_distrib,prod_const,hpr,hφ,Real.finset_prod_rpow]
  · rfl
  · intro p h; exact sub_nonneg.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt)).le

private theorem weighted_threshold {β u x s f k y p L c lam n V : ℝ} {m : ℕ}
    (hβ : 0≤β) (hu : 0<u) (hx : 0<x) (hs : 0<s) (hks : 0<k) (hf : 0<f)
    (hyd : y=x/s) (hp : 0<p) (hL : 0<L) (hc : 0<c) (hl : 0<lam)
    (hcost : 24*lam*k ≤ c) (hlo : y≤2*p) (hcount : c*y/L≤n)
    (hloV : (lam*f*y/k^m)/2 ≤ V) (hhiV : V+k ≤ 2*(lam*f*y/k^m)) :
    (c/2*(lam/2)^β*u)*x^(1+β)/L *
      ((u/k^β)^m*(f/s)^β/s) ≤
      V^β*u^(m+1)*(n-k^(m+1)*((V+k)/p)*(3*y/L)/f) := by
  have hy : 0<y := hyd ▸ div_pos hx hs
  have hg : 0<k^m := pow_pos hks _
  have he : k^(m+1)*((V+k)/p)*(3*y/L)/f ≤ (c/2)*(y/L) := by
    rw [pow_succ]
    calc
      _ ≤ (k^m*k)*(2*(lam*f*y/k^m)/p)*(3*y/L)/f := by gcongr
      _ = (6*lam*k)*(y/p)*(y/L) := by field_simp; ring
      _ ≤ (6*lam*k)*2*(y/L) := by gcongr; exact (div_le_iff₀ hp).mpr hlo
      _ ≤ _ := by gcongr; linarith
  have hrest : (c/2)*(y/L) ≤ n-k^(m+1)*((V+k)/p)*(3*y/L)/f := by
    linarith [show c*y/L = 2*((c/2)*(y/L)) by ring]
  have hnorm : (lam*f*y/k^m)/2 = (lam/2)*(f/s)*x/k^m := by rw [hyd]; ring
  have hκ : (k^m)^β = (k^β)^m := by
    rw [← Real.rpow_natCast_mul hks.le, ← Real.rpow_mul_natCast hks.le]; ring_nf
  have hv := Real.rpow_le_rpow (show 0≤(lam*f*y/k^m)/2 by positivity) hloV hβ
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_right hv (pow_nonneg hu.le _))
    hrest (by positivity) (mul_nonneg (Real.rpow_nonneg ((by positivity : 0≤(lam*f*y/k^m)/2).trans hloV) _) (pow_nonneg hu.le _)))
  rw [hnorm,Real.div_rpow (by positivity) hg.le,Real.mul_rpow (by positivity) hx.le,
    Real.mul_rpow (by positivity) (div_nonneg hf.le hs.le),hκ, div_pow, pow_succ u, Real.rpow_add hx, Real.rpow_one,hyd]
  apply le_of_eq
  ring

set_option maxHeartbeats 2000000 in
theorem weighted_prime_split_euler_mass (β u : ℝ) (hβ : 0≤β) (hu : 0<u) {k X : ℕ} (hk : 0 < k) (hX : 1 < (X : ℝ)) (S : Finset ℕ)
    (C : ℕ → Finset ℕ) (P : ℕ → ℕ) (Z c lam : ℝ)
    (hZ : 1 < Z) (hZX : Z ≤ (X : ℝ)^(1/100 : ℝ))
    (hc : 0 < c) (hl : 0 < lam) (hcost : 24*lam*k ≤ c)
    (hs : ∀ s ∈ S,Squarefree s ∧ ∀ l ∈ s.primeFactors,k ≤ l)
    (hP : ∀ s ∈ S, 0 < P s ∧ (X : ℝ)/s ≤ 2*P s)
    (hY : ∀ s ∈ S,(X : ℝ)^(1/3 : ℝ) ≤ (X : ℝ)/s/s)
    (hC : ∀ s ∈ S,∀ p ∈ C s,p.Prime ∧ s < p ∧ p*s ≤ X ∧ k ≤ p ∧ P s ≤ p ∧ Z < p)
    (hcount : ∀ s ∈ S,c*((X : ℝ)/s)/Real.log Z ≤ ((C s).card : ℝ))
    (hsize : ∀ s ∈ S, (max k 2 : ℕ) ≤ lam*s.totient*((X : ℝ)/s)/(k : ℝ)^s.primeFactors.card) :
    (c/2*(lam/2)^β*u)*(X:ℝ)^(1+β)/Real.log Z *
      (∑ s ∈ S,cofactorWeight (u/(k:ℝ)^β) β s) ≤ wsum k X β u := by
  let Y (s : ℕ) := (X : ℝ)/s
  let g (s : ℕ) := (k : ℝ)^s.primeFactors.card
  let D (s : ℕ) := lam*s.totient*(Y s)/g s
  let V (s : ℕ) := ⌊D s⌋₊
  have hnat (s : ℕ) (h : s ∈ S) : 0 < s := Nat.pos_of_ne_zero (hs s h).1.ne_zero
  have hb := weighted_prime_split_sieved β u hβ hu.le hk hX.le S C V P Y Z hZ hZX hs (fun s h => (hP s h).1) hY
    (fun s h p hp => by
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hC s h p hp
      refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,(le_div_iff₀ (by exact_mod_cast hnat s h : (0:ℝ)<s)).2 ?_⟩
      exact_mod_cast h₃)
  apply le_trans _ hb
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro s h
  have hss : (0 : ℝ) < s := by exact_mod_cast hnat s h
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : (0 : ℝ) < X := by linarith
  have hg : 0 < g s := pow_pos hkr _
  have hf : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr (hnat s h)
  have hyd : 0 ≤ Y s := div_nonneg hx.le hss.le
  have hd : 0 ≤ D s := div_nonneg (mul_nonneg (by positivity) hyd) hg.le
  have hV := Nat.floor_le hd
  have hd' := Nat.lt_floor_add_one (D s)
  have hmax : ((max k 2 : ℕ) : ℝ) ≤ D s := hsize s h
  have h2 : 2 ≤ D s := le_trans (by exact_mod_cast (le_max_right k 2)) hmax
  have hkd : (k : ℝ) ≤ D s := le_trans (by exact_mod_cast (le_max_left k 2)) hmax
  rw [cofactorWeight_eq _ _ (hs s h).1]
  simp only [Nat.cast_add]
  exact weighted_threshold (m:=s.primeFactors.card) hβ hu hx hss hkr hf rfl (by exact_mod_cast (hP s h).1)
    (Real.log_pos hZ) hc hl hcost (hP s h).2 (hcount s h)
    (show D s / 2 ≤ (V s : ℝ) by dsimp [V]; linarith)
    (show (V s : ℝ)+k ≤ 2*(D s) by dsimp [V]; linarith)

private theorem fourth_root_geometry {R X s : ℝ} (hR : 2 ≤ R) (h4 : R^4 = X)
    (hs : 0 < s) (hsR : s ≤ R) :
    R ≤ (X/s)/2 ∧ R^2 ≤ (X/s)/s := by
  have hr : 0 ≤ R := by linarith
  constructor
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ)<2)).2
    apply (le_div_iff₀ hs).2
    calc
      R*2*s ≤ R*2*R := by gcongr
      _ ≤ R^4 := by nlinarith [sq_nonneg R, mul_nonneg (sq_nonneg R) (show 0 ≤ R^2-2 by nlinarith)]
      _ = X := h4
  · apply (le_div_iff₀ hs).2
    apply (le_div_iff₀ hs).2
    calc
      R^2*s*s ≤ R^2*R*R := by gcongr
      _ = X := by rw [← h4]; ring

theorem weighted_truncated_prime_mass (β u : ℝ) (hβ : 0≤β) (hu : 0<u) {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : 0 < b)
    (hprimes : ∀ᶠ Y : ℝ in Filter.atTop,
      b*Y/Real.log Y ≤ (((Ioc ⌊Y/2⌋₊ ⌊Y⌋₊).filter Nat.Prime).card : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop, ∀ S : Finset ℕ,
      (∀ s ∈ S, Squarefree s ∧ (s : ℝ) ≤ (X : ℝ)^(1/4 : ℝ) ∧ ∀ l ∈ s.primeFactors,k < l) →
      c*(X:ℝ)^(1+β)/Real.log X *
        (∑ s ∈ S,cofactorWeight (u/(k:ℝ)^β) β s) ≤ wsum k X β u := by
  classical
  obtain ⟨Y₀,h₀⟩ := Filter.eventually_atTop.1 hprimes
  let a := b/100
  let lam := a/(24*(k : ℝ))
  have ha : 0 < a := div_pos hb (by norm_num)
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hl : 0 < lam := div_pos ha (by positivity)
  have hcost : 24*lam*(k : ℝ) ≤ a := by dsimp [lam]; exact le_of_eq (by field_simp; ring)
  refine ⟨100*(a/2*(lam/2)^β*u),by positivity,?_⟩
  have ht : Filter.Tendsto (fun X : ℕ => (X : ℝ)^(1/4 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), ht.eventually_ge_atTop (2 : ℝ),
    ht.eventually_ge_atTop (k : ℝ), ht.eventually_ge_atTop Y₀,
    ht.eventually_ge_atTop (((max k 2 : ℕ) : ℝ)/lam)] with X hXN h2 hK hR₀ hRlam
  intro S hS
  let R := (X : ℝ)^(1/4 : ℝ)
  let Z := (X : ℝ)^(1/100 : ℝ)
  let y (s : ℕ) := (X : ℝ)/s
  let P (s : ℕ) := ⌊y s/2⌋₊+1
  let C (s : ℕ) := (Ioc ⌊y s/2⌋₊ ⌊y s⌋₊).filter Nat.Prime
  have hx : (1 : ℝ) < X := by exact_mod_cast hXN
  have hx0 : (0 : ℝ) < X := by linarith
  have hz : 1 < Z := Real.one_lt_rpow hx (by norm_num)
  have hzr : Z ≤ R := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have h4 : R^4 = X := by
    rw [show R^4 = R^(4 : ℝ) by norm_cast]
    dsimp [R]; rw [← Real.rpow_mul hx0.le]; norm_num
  have hhalf : (X : ℝ)^(1/3 : ℝ) ≤ R^2 := by
    rw [show R^2 = R^(2 : ℝ) by norm_cast]
    dsimp [R]; rw [← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hlog : Real.log Z = Real.log X / 100 := by dsimp [Z]; rw [Real.log_rpow hx0]; ring
  have hspos (s : ℕ) (hs : s ∈ S) : 0 < s := Nat.pos_of_ne_zero (hS s hs).1.ne_zero
  have geo (s : ℕ) (hs : s ∈ S) : R ≤ y s/2 ∧ R^2 ≤ y s/s :=
    fourth_root_geometry h2 h4 (by exact_mod_cast hspos s hs) (hS s hs).2.1
  have ybig (s : ℕ) (hs : s ∈ S) : R ≤ y s := by linarith [(geo s hs).1,show 2 ≤ R from h2]
  have y₁ (s : ℕ) (hs : s ∈ S) : 1 < y s := by linarith [ybig s hs,show 2 ≤ R from h2]
  have yx (s : ℕ) (hs : s ∈ S) : y s ≤ X := div_le_self hx0.le (by exact_mod_cast hspos s hs)
  have hbound := weighted_prime_split_euler_mass β u hβ hu hk hx S C P Z a lam hz le_rfl ha hl hcost
    (fun s h => ⟨(hS s h).1,fun l hl' => ((hS s h).2.2 l hl').le⟩)
    (fun s h => by
      refine ⟨Nat.succ_pos _,?_⟩
      have hh' := Nat.lt_floor_add_one (y s/2)
      change y s ≤ 2*((⌊y s/2⌋₊+1 : ℕ) : ℝ)
      push_cast; linarith)
    (fun s h => hhalf.trans (geo s h).2)
    (fun s h p hp => by
      obtain ⟨hp1,hpr⟩ := mem_filter.mp hp
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hp1
      have hpR : y s/2 < (p : ℝ) := (Nat.floor_lt (by linarith [y₁ s h])).1 hlo
      have hpY : (p : ℝ) ≤ y s := (Nat.le_floor_iff (show 0 ≤ y s by linarith [y₁ s h])).1 hhi
      have hsR : (s : ℝ) < p := ((hS s h).2.1.trans (geo s h).1).trans_lt hpR
      have hkR : (k : ℝ) ≤ p := (hK.trans (geo s h).1).trans hpR.le
      exact ⟨hpr,by exact_mod_cast hsR,by exact_mod_cast ((le_div_iff₀ (by exact_mod_cast hspos s h : (0:ℝ)<s)).1 hpY),
        by exact_mod_cast hkR,hlo,(hzr.trans (geo s h).1).trans_lt hpR⟩)
    (fun s h => by
      have hlow := h₀ (y s) (hR₀.trans (ybig s h))
      change a*y s/Real.log Z ≤ ((C s).card : ℝ)
      rw [hlog]
      apply le_trans _ hlow
      calc
        _ = b*y s/Real.log X := by dsimp [a]; ring
        _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hb.le (by linarith [y₁ s h])) (Real.log_pos (y₁ s h))
          (Real.log_le_log (by linarith [y₁ s h]) (yx s h)))
    (fun s h => by
      let g := (k:ℝ)^s.primeFactors.card
      have hg : 0 < g := pow_pos hkr _
      have hf : g ≤ (s.totient:ℝ) := by dsimp [g]; exact_mod_cast pow_card_primeFactors_le_totient (hS s h).1 (hS s h).2.2
      have h₁ := (div_le_iff₀ hl).1 (hRlam.trans (ybig s h))
      apply (le_div_iff₀ hg).2
      calc
        _ ≤ (y s*lam)*g := mul_le_mul_of_nonneg_right h₁ hg.le
        _ ≤ (y s*lam)*s.totient := mul_le_mul_of_nonneg_left hf (mul_nonneg (by linarith [y₁ s h]) hl.le)
        _ = _ := by ring)
  rw [hlog] at hbound
  convert hbound using 1
  ring_nf


#print axioms weighted_truncated_prime_mass
end Erdos394.Weighted

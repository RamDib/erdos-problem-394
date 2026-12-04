import ShiftDefs
import LowerPrimeBlock

open Finset
open scoped BigOperators
namespace Erdos394.ShiftLower
open Erdos394.Lower
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Embed the actual shift values in the larger interval used only to separate
different residues. The number of choices remains the number of shifts in D. -/
def digit {D : Finset ℕ} {H : ℕ} (hD : ∀ d ∈ D,d < H) (d : ↥D) : Fin H :=
  ⟨d.val,hD _ d.property⟩

private theorem assigned_shift {D : Finset ℕ} {p v : ℕ} (hp : p.Prime)
    (h : p ∣ shiftWindow D v) : ∃ d : ↥D, p ∣ v + d.val := by
  obtain ⟨i,hi,hd⟩ := (hp.prime.dvd_finset_prod_iff _).1 h
  exact ⟨⟨i,hi⟩,hd⟩

omit [Fintype I] in
private theorem prod_prime_dvd {q : I → ℕ} (hpair : Pairwise fun i j => (q i).Coprime (q j))
    (T : Finset I) {x : ℕ} (hh : ∀ i ∈ T, q i ∣ x) : (∏ i ∈ T,q i) ∣ x := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [prod_insert hi]
    have hc : (q i).Coprime (∏ j ∈ T,q j) := Nat.coprime_prod_right_iff.2
      (fun j hj => hpair (ne_of_mem_of_not_mem hj hi).symm)
    exact hc.mul_dvd_of_dvd_of_dvd (hh i (mem_insert_self _ _)) (ih fun j hj => hh j (mem_insert_of_mem hj))

theorem exists_ticket_of_small_shift {D : Finset ℕ} (h0 : 0 ∈ D) {H : ℕ} (hD : ∀ d ∈ D,d < H)
    {p V P : ℕ} (q : I → ℕ) (hq : ∀ i,(q i).Prime)
    (hpair : Pairwise fun i j => (q i).Coprime (q j))
    (hp : p.Prime) (hc : ∀ i,p.Coprime (q i))
    (hP : 0 < P) (hlo : P ≤ p) (hbad : shiftLeast D (p * ∏ i,q i) ≤ V) :
    ∃ (a : I → ↥D) (j : ↥D) (w : ℕ),
      w ∈ Icc 1 ((V+H)/P/agree q (digit hD ∘ a) (digit hD j)) ∧
        Ticket q (digit hD ∘ a) (digit hD j) w p := by
  let s := ∏ i,q i
  let v := shiftLeast D (p*s)
  have hs : 0 < s := prod_pos fun i _ => (hq i).pos
  have hv := shiftLeast_pos h0 (Nat.mul_pos hp.pos hs)
  have hd := shiftLeast_dvd h0 (Nat.mul_pos hp.pos hs)
  change p*s ∣ shiftWindow D v at hd
  obtain ⟨j,hj⟩ := assigned_shift hp ((dvd_mul_right p s).trans hd)
  have he (i : I) : ∃ d : ↥D, q i ∣ v + d.val :=
    assigned_shift (hq i) ((dvd_prod_of_mem q (mem_univ i)).trans ((dvd_mul_left s p).trans hd))
  choose a ha using he
  let b := digit hD ∘ a
  let t := digit hD j
  have hqj : agree q b t ∣ v + j.val := by
    apply prod_prime_dvd hpair
    intro i hi
    have he : (a i).val = j.val := congrArg Fin.val (mem_filter.mp hi).2
    simpa only [he] using ha i
  have hc' : p.Coprime (agree q b t) := Nat.coprime_prod_right_iff.2 fun i _ => hc i
  obtain ⟨w,hw⟩ := hc'.mul_dvd_of_dvd_of_dvd hj hqj
  have hpos : 0 < agree q b t := prod_pos fun i _ => (hq i).pos
  refine ⟨a,j,w,mem_Icc.2 ⟨?_,?_⟩,⟨v,by simpa [b,t,Nat.mul_assoc] using hw,ha⟩⟩
  · by_contra! h
    have : w = 0 := by omega
    rw [this,mul_zero] at hw
    change 0 < v at hv
    omega
  · apply (Nat.le_div_iff_mul_le hpos).2
    apply (Nat.le_div_iff_mul_le hP).2
    calc
      w * agree q b t * P ≤ w * agree q b t * p := Nat.mul_le_mul_left _ hlo
      _ = v + j.val := by rw [hw]; ac_rfl
      _ ≤ V+H := Nat.add_le_add hbad (hD _ j.property).le

/-- The lower-bound union over all tickets, from an arbitrary finite
upper bound on prime counts in reduced residue classes of divisors of s.
No distributional estimate for least starts is assumed. -/
theorem bad_shift_primes_bound {D : Finset ℕ} (h0 : 0 ∈ D) {H V P : ℕ} (hD : ∀ d ∈ D,d < H) (q : I → ℕ) (hq : ∀ i,(q i).Prime)
    (hpair : Pairwise fun i j => (q i).Coprime (q j)) (hlarge : ∀ i,H ≤ q i)
    (C : Finset ℕ) (hC : ∀ p ∈ C, p.Prime ∧ H ≤ p ∧ P ≤ p ∧ ∀ i,p.Coprime (q i))
    (hP : 0 < P) (A : ℝ) (hA : 0 ≤ A)
    (hAP : ∀ z, z ∣ ∏ i,q i → ∀ b : ℕ, b.Coprime z →
      ((C.filter (fun p => p ≡ b [MOD z])).card : ℝ) ≤ A / (z.totient : ℝ)) :
    ((C.filter (fun p => shiftLeast D (p * ∏ i,q i) ≤ V)).card : ℝ) ≤
      (D.card : ℝ)^(Fintype.card I+1) * ((V+H : ℕ) / (P : ℝ)) * A / ((∏ i,q i).totient : ℝ) := by
  classical
  let s := ∏ i,q i
  let W (a : (I → ↥D) × ↥D) := Icc 1 ((V+H)/P/agree q (digit hD ∘ a.1) (digit hD a.2))
  let F (a : (I → ↥D) × ↥D) (w : ℕ) := C.filter (Ticket q (digit hD ∘ a.1) (digit hD a.2) w)
  let B := C.filter (fun p => shiftLeast D (p*s) ≤ V)
  have hsub : B ⊆ univ.biUnion (fun a => (W a).biUnion (F a)) := by
    intro p hp
    obtain ⟨hpC,ht⟩ := mem_filter.mp hp
    obtain ⟨hp',_,hlo,hcop⟩ := hC p hpC
    obtain ⟨a,j,w,hw,hT⟩ := exists_ticket_of_small_shift h0 hD q hq hpair hp' hcop hP hlo ht
    exact mem_biUnion.mpr ⟨(a,j),mem_univ _,mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hpC,hT⟩⟩⟩
  have hsum : (B.card : ℝ) ≤ ∑ a, ∑ w ∈ W a, ((F a w).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
  have hclass (a : (I → ↥D) × ↥D) (w : ℕ) :
      ((F a w).card : ℝ) ≤ A / ((other q (digit hD ∘ a.1) (digit hD a.2)).totient : ℝ) := by
    by_cases he : (F a w).Nonempty
    · obtain ⟨b,hb⟩ := he
      obtain ⟨hbC,hbt⟩ := mem_filter.mp hb
      have hc : b.Coprime (other q (digit hD ∘ a.1) (digit hD a.2)) := Nat.coprime_prod_right_iff.2 (fun i _ => (hC b hbC).2.2.2 i)
      have hdiv : other q (digit hD ∘ a.1) (digit hD a.2) ∣ s := by
        change other q (digit hD ∘ a.1) (digit hD a.2) ∣ ∏ i,q i
        rw [← agree_mul_other q (digit hD ∘ a.1) (digit hD a.2)]
        exact dvd_mul_left _ _
      refine le_trans ?_ (hAP _ hdiv b hc)
      exact_mod_cast card_le_card (show F a w ⊆ C.filter (fun p => p ≡ b [MOD other q (digit hD ∘ a.1) (digit hD a.2)]) from
        fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, ticket_modEq q hq hpair hlarge (mem_filter.mp hp).2 hbt⟩)
    · rw [not_nonempty_iff_eq_empty.mp he]
      simpa using (div_nonneg hA (Nat.cast_nonneg (other q (digit hD ∘ a.1) (digit hD a.2)).totient))
  have htot (a : (I → ↥D) × ↥D) :
      s.totient ≤ agree q (digit hD ∘ a.1) (digit hD a.2) * (other q (digit hD ∘ a.1) (digit hD a.2)).totient := by
    have hc : (agree q (digit hD ∘ a.1) (digit hD a.2)).Coprime (other q (digit hD ∘ a.1) (digit hD a.2)) := Nat.coprime_prod_left_iff.2
      (fun i hi => Nat.coprime_prod_right_iff.2 (fun j hj => hpair (fun he =>
        (mem_filter.mp hj).2 (he ▸ (mem_filter.mp hi).2))))
    change (∏ i,q i).totient ≤ _
    rw [← agree_mul_other q (digit hD ∘ a.1) (digit hD a.2), Nat.totient_mul hc]
    exact Nat.mul_le_mul_right _ (Nat.totient_le _)
  have hbound (a : (I → ↥D) × ↥D) :
      ∑ w ∈ W a, ((F a w).card : ℝ) ≤ ((V+H : ℕ)/(P : ℝ))*A / (s.totient : ℝ) := by
    let d := agree q (digit hD ∘ a.1) (digit hD a.2)
    let z := other q (digit hD ∘ a.1) (digit hD a.2)
    have hdN : 0 < d := prod_pos fun i _ => (hq i).pos
    have hzN : 0 < z := prod_pos fun i _ => (hq i).pos
    have hsN : 0 < s := prod_pos fun i _ => (hq i).pos
    have hd : (0 : ℝ) < d := by exact_mod_cast hdN
    have hz : (0 : ℝ) < z.totient := by exact_mod_cast Nat.totient_pos.mpr hzN
    have hs : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hsN
    have hc : (s.totient : ℝ) ≤ (d : ℝ) * z.totient := by exact_mod_cast htot a
    have hw : ((W a).card : ℝ) ≤ ((V+H : ℕ)/(P : ℝ))/(d : ℝ) := by
      simp only [W,Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right Nat.cast_div_le hd.le)
    calc
      _ ≤ ∑ _w ∈ W a, A/(z.totient : ℝ) := sum_le_sum (fun w _ => hclass a w)
      _ = ((W a).card : ℝ) * (A/z.totient) := by simp
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_right hw (div_nonneg hA hz.le)).trans
        rw [div_mul_div_comm]
        exact div_le_div_of_nonneg_left (by positivity) hs hc
  refine hsum.trans ((sum_le_sum (fun a _ => hbound a)).trans_eq ?_)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Nat.cast_mul,Nat.cast_pow]
  rw [pow_succ]
  ring

/-- Insert the good prime products in the actual defining sum of t, without
any multiplicity loss. -/
theorem shiftSum_ge_good_prime_products {D : Finset ℕ} {X : ℕ} (S : Finset ℕ) (C : ℕ → Finset ℕ) (V : ℕ → ℕ)
    (hs : ∀ s ∈ S,0 < s)
    (hp : ∀ s ∈ S, ∀ p ∈ C s, p.Prime ∧ s < p ∧ p*s ≤ X) :
    ∑ s ∈ S, ((V s : ℝ) * ((C s).filter (fun p => V s < shiftLeast D (p*s))).card) ≤ shiftSumNat D X := by
  classical
  let G (s : ℕ) := (C s).filter (fun p => V s < shiftLeast D (p*s))
  let F := S.sigma G
  let idx (z : (s : ℕ) × ℕ) := z.2 * z.1
  have hspec (z : (s : ℕ) × ℕ) (hz : z ∈ F) :
      0 < z.1 ∧ z.2.Prime ∧ z.1 < z.2 ∧ z.2*z.1 ≤ X ∧ V z.1 < shiftLeast D (z.2*z.1) := by
    obtain ⟨h1,h2⟩ := mem_sigma.mp hz
    obtain ⟨h3,h4⟩ := mem_filter.mp h2
    obtain ⟨h5,h6,h7⟩ := hp _ h1 _ h3
    exact ⟨hs _ h1,h5,h6,h7,h4⟩
  have hinj : ∀ a ∈ F, ∀ b ∈ F, idx a = idx b → a = b := by
    rintro ⟨s,p⟩ ha ⟨s',p'⟩ hb he
    obtain ⟨h1,h2,h3,_⟩ := hspec _ ha
    obtain ⟨h4,h5,h6,_⟩ := hspec _ hb
    obtain ⟨rfl,rfl⟩ := recover_large_prime h2 h5 h1 h4 h3 h6 he
    rfl
  calc
    _ = ∑ s ∈ S, ∑ _p ∈ G s, (V s : ℝ) := by simp [G,mul_comm]
    _ = ∑ z ∈ F, (V z.1 : ℝ) := sum_sigma' _ _ _
    _ ≤ ∑ z ∈ F, (shiftLeast D (idx z) : ℝ) := by
      apply sum_le_sum
      intro z hz
      exact_mod_cast (hspec z hz).2.2.2.2.le
    _ = ∑ i ∈ F.image idx, (shiftLeast D (i) : ℝ) := (sum_image (f := fun i => (shiftLeast D (i) : ℝ)) hinj).symm
    _ ≤ _ := by
      unfold shiftSumNat
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.cast_nonneg _)
      intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact mem_Icc.mpr ⟨Nat.mul_pos (hspec z hz).2.1.pos (hspec z hz).1,(hspec z hz).2.2.2.1⟩

/-- Finite form of the prime-splitting lower bound for the original S_k(X).
The progression estimate concerns only the distribution of candidate primes. -/
theorem shift_split_lower {D : Finset ℕ} (h0 : 0 ∈ D) {H X : ℕ} (hD : ∀ d ∈ D,d<H) (S : Finset ℕ)
    (C : ℕ → Finset ℕ) (V P : ℕ → ℕ) (A : ℕ → ℝ)
    (hs : ∀ s ∈ S, Squarefree s ∧ ∀ l ∈ s.primeFactors,H ≤ l)
    (hP : ∀ s ∈ S,0 < P s) (hA : ∀ s ∈ S,0 ≤ A s)
    (hC : ∀ s ∈ S,∀ p ∈ C s,p.Prime ∧ s < p ∧ p*s ≤ X ∧ H ≤ p ∧ P s ≤ p)
    (hAP : ∀ s ∈ S,∀ z, z ∣ s → ∀ b : ℕ,b.Coprime z →
      (((C s).filter (fun p => p ≡ b [MOD z])).card : ℝ) ≤ A s / (z.totient : ℝ)) :
    ∑ s ∈ S, (V s : ℝ) * (((C s).card : ℝ) -
      (D.card : ℝ)^(s.primeFactors.card+1) * ((V s+H : ℕ)/(P s : ℝ)) * A s / (s.totient : ℝ))
        ≤ shiftSumNat D X := by
  apply le_trans _ (shiftSum_ge_good_prime_products (D := D) S C V (fun s h => Nat.pos_of_ne_zero (hs s h).1.ne_zero)
    (fun s h p hp => ⟨(hC s h p hp).1,(hC s h p hp).2.1,(hC s h p hp).2.2.1⟩))
  apply sum_le_sum
  intro s h
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let q : ↥s.primeFactors → ℕ := Subtype.val
  have hq (i : ↥s.primeFactors) : (q i).Prime := Nat.prime_of_mem_primeFactors i.property
  have he : ∏ i,q i = s := by
    change ∏ i : ↥s.primeFactors,(i : ℕ) = s
    exact (prod_coe_sort s.primeFactors (fun l => l)).trans (Nat.prod_primeFactors_of_squarefree (hs s h).1)
  have hc (p : ℕ) (hpC : p ∈ C s) :
      p.Prime ∧ H ≤ p ∧ P s ≤ p ∧ ∀ i,p.Coprime (q i) := by
    obtain ⟨hp,hlt,_,hkp,hlo⟩ := hC s h p hpC
    refine ⟨hp,hkp,hlo,fun i => (Nat.coprime_primes hp (hq i)).2 ?_⟩
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (hs s h).1.ne_zero) (Nat.dvd_of_mem_primeFactors i.property)
    change p ≠ (i : ℕ)
    omega
  have hb := bad_shift_primes_bound (V := V s) h0 hD q hq (fun _ _ hne => (Nat.coprime_primes (hq _) (hq _)).2 (fun heq => hne (Subtype.ext heq)))
    (fun i => (hs s h).2 i i.property) (C s) hc (hP s h) (A s) (hA s h)
    (fun z hd b hb => hAP s h z (by rwa [← he]) b hb)
  rw [he,Fintype.card_coe] at hb
  have hcount := filter_card_add_filter_neg_card_eq_card (s := C s) (fun p => shiftLeast D (p*s) ≤ V s)
  simp only [not_le] at hcount
  have hcount' := congrArg (Nat.cast : ℕ → ℝ) hcount
  push_cast at hcount'
  linarith

/-- Selberg supplies the progression bound for the very primes used in the
lower construction; Brun--Titchmarsh is not required as an external input. -/
theorem shift_split_sieved {D : Finset ℕ} (h0 : 0 ∈ D) {H X : ℕ} (hD : ∀ d ∈ D,d<H) (hX : (1 : ℝ) ≤ X) (S : Finset ℕ)
    (C : ℕ → Finset ℕ) (V P : ℕ → ℕ) (Y : ℕ → ℝ) (Z : ℝ)
    (hZ : 1 < Z) (hZX : Z ≤ (X : ℝ)^(1/100 : ℝ))
    (hs : ∀ s ∈ S,Squarefree s ∧ ∀ l ∈ s.primeFactors,H ≤ l)
    (hP : ∀ s ∈ S,0 < P s) (hY : ∀ s ∈ S, (X : ℝ)^(1/3 : ℝ) ≤ Y s / s)
    (hC : ∀ s ∈ S,∀ p ∈ C s,p.Prime ∧ s < p ∧ p*s ≤ X ∧ H ≤ p ∧ P s ≤ p ∧ Z < p ∧ (p : ℝ) ≤ Y s) :
    ∑ s ∈ S, (V s : ℝ) * (((C s).card : ℝ) -
      (D.card : ℝ)^(s.primeFactors.card+1) * ((V s+H : ℕ)/(P s : ℝ)) *
        (3 * Y s / Real.log Z) / (s.totient : ℝ)) ≤ shiftSumNat D X := by
  have hYs (s : ℕ) (h : s ∈ S) : 0 ≤ Y s := by
    have hss : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero (hs s h).1.ne_zero
    have hx := Real.rpow_pos_of_pos (zero_lt_one.trans_le hX) (1/3 : ℝ)
    exact ((lt_div_iff₀ hss).mp (hx.trans_le (hY s h))).le.trans' (by simp)
  apply shift_split_lower h0 hD S C V P (fun s => 3 * Y s / Real.log Z) hs hP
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

/-- All constants in the bad-prime subtraction, before Euler summation. -/
private theorem threshold_arithmetic {y g k f p L c lam n V gap : ℝ}
    (hy : 0 ≤ y) (hg : 0 < g) (hk : 0 < k) (hf : 0 < f) (hp : 0 < p) (hL : 0 < L)
    (hc : 0 < c) (hl : 0 < lam) (hcost : 24 * lam * k ≤ c)
    (hlo : y ≤ 2 * p) (hcount : c*y/L ≤ n)
    (hloV : (lam*f*y/g)/2 ≤ V) (hhiV : V+gap ≤ 2*(lam*f*y/g)) :
    c*lam/4/L * (f*y^2/g) ≤ V * (n - (g*k)*((V+gap)/p)*(3*y/L)/f) := by
  have hv : 0 ≤ V := (by positivity : 0 ≤ (lam*f*y/g)/2).trans hloV
  have he : (g*k)*((V+gap)/p)*(3*y/L)/f ≤ (c/2)*(y/L) := by
    calc
      _ ≤ (g*k)*(2*(lam*f*y/g)/p)*(3*y/L)/f := by gcongr
      _ = (6*lam*k)*(y/p)*(y/L) := by field_simp; ring
      _ ≤ ((6*lam*k)*2)*(y/L) := by
        gcongr
        exact (div_le_iff₀ hp).2 hlo
      _ ≤ _ := by gcongr; linarith
  have hrest : (c/2)*(y/L) ≤ n-(g*k)*((V+gap)/p)*(3*y/L)/f := by
    linarith [show c*y/L = 2*((c/2)*(y/L)) by ring]
  calc
    _ = ((lam*f*y/g)/2) * ((c/2)*(y/L)) := by ring
    _ ≤ _ := mul_le_mul hloV hrest (by positivity) hv

/-- Explicit lower bound in terms of the truncated Euler mass. The
cardinality input is an ordinary lower estimate for primes in the
candidate interval, independent of least starts or good-prime counts. -/
theorem shift_split_euler_mass {D : Finset ℕ} (h0 : 0 ∈ D) {H k X : ℕ} (hD : ∀ d ∈ D,d<H)
    (hcard : D.card = k) (hk : 0 < k) (hX : 1 < (X : ℝ)) (S : Finset ℕ)
    (C : ℕ → Finset ℕ) (P : ℕ → ℕ) (Z c lam : ℝ)
    (hZ : 1 < Z) (hZX : Z ≤ (X : ℝ)^(1/100 : ℝ))
    (hc : 0 < c) (hl : 0 < lam) (hcost : 24*lam*k ≤ c)
    (hs : ∀ s ∈ S,Squarefree s ∧ ∀ l ∈ s.primeFactors,H ≤ l)
    (hP : ∀ s ∈ S, 0 < P s ∧ (X : ℝ)/s ≤ 2*P s)
    (hY : ∀ s ∈ S,(X : ℝ)^(1/3 : ℝ) ≤ (X : ℝ)/s/s)
    (hC : ∀ s ∈ S,∀ p ∈ C s,p.Prime ∧ s < p ∧ p*s ≤ X ∧ H ≤ p ∧ P s ≤ p ∧ Z < p)
    (hcount : ∀ s ∈ S,c*((X : ℝ)/s)/Real.log Z ≤ ((C s).card : ℝ))
    (hsize : ∀ s ∈ S, (max H 2 : ℕ) ≤ lam*s.totient*((X : ℝ)/s)/(k : ℝ)^s.primeFactors.card) :
    c*lam/4*(X : ℝ)^2/Real.log Z *
      (∑ s ∈ S,(s.totient : ℝ) / ((s : ℝ)^2 * (k : ℝ)^s.primeFactors.card)) ≤ shiftSumNat D X := by
  let Y (s : ℕ) := (X : ℝ)/s
  let g (s : ℕ) := (k : ℝ)^s.primeFactors.card
  let cutoffVal (s : ℕ) := lam*s.totient*(Y s)/g s
  let V (s : ℕ) := ⌊cutoffVal s⌋₊
  have hnat (s : ℕ) (h : s ∈ S) : 0 < s := Nat.pos_of_ne_zero (hs s h).1.ne_zero
  have hb := shift_split_sieved h0 hD hX.le S C V P Y Z hZ hZX hs (fun s h => (hP s h).1) hY
    (fun s h p hp => by
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hC s h p hp
      refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,(le_div_iff₀ (by exact_mod_cast hnat s h : (0:ℝ)<s)).2 ?_⟩
      exact_mod_cast h₃)
  rw [hcard] at hb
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
  have hd : 0 ≤ cutoffVal s := div_nonneg (mul_nonneg (by positivity) hyd) hg.le
  have hV := Nat.floor_le hd
  have hd' := Nat.lt_floor_add_one (cutoffVal s)
  have hmax : ((max H 2 : ℕ) : ℝ) ≤ cutoffVal s := hsize s h
  have h2 : 2 ≤ cutoffVal s := le_trans (by exact_mod_cast (le_max_right H 2)) hmax
  have hkd : (H : ℝ) ≤ cutoffVal s := le_trans (by exact_mod_cast (le_max_left H 2)) hmax
  have he := threshold_arithmetic hyd hg hkr hf (by exact_mod_cast (hP s h).1) (Real.log_pos hZ)
    hc hl hcost (hP s h).2 (hcount s h)
    (show (cutoffVal s)/2 ≤ (V s : ℝ) by dsimp [V]; linarith) (show (V s : ℝ)+H ≤ 2*(cutoffVal s) by dsimp [V]; linarith)
  rw [pow_succ,Nat.cast_add]
  apply le_trans _ he
  dsimp [Y,g]
  exact le_of_eq (by ring)


/-- Cofactors up to the fourth root give the sieve its level of distribution
and leave every candidate prime larger than the cofactor. -/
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

/-- With the usual lower bound in ordinary dyadic prime intervals, the entire
prime construction gives the truncated Euler mass, uniformly over arbitrary
subfamilies of squarefree cofactors supported on primes larger than k. -/
theorem eventually_shiftSum_ge_truncated_mass {D : Finset ℕ} (h0 : 0 ∈ D) {H k : ℕ}
    (hD : ∀ d ∈ D,d<H) (hcard : D.card = k) (hk : 0 < k) (hkH : k ≤ H) {b : ℝ} (hb : 0 < b)
    (hprimes : ∀ᶠ Y : ℝ in Filter.atTop,
      b*Y/Real.log Y ≤ (((Ioc ⌊Y/2⌋₊ ⌊Y⌋₊).filter Nat.Prime).card : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop, ∀ S : Finset ℕ,
      (∀ s ∈ S, Squarefree s ∧ (s : ℝ) ≤ (X : ℝ)^(1/4 : ℝ) ∧ ∀ l ∈ s.primeFactors,H < l) →
      c*(X : ℝ)^2/Real.log X *
        (∑ s ∈ S,(s.totient : ℝ) / ((s : ℝ)^2 * (k : ℝ)^s.primeFactors.card)) ≤ shiftSumNat D X := by
  classical
  obtain ⟨Y₀,h₀⟩ := Filter.eventually_atTop.1 hprimes
  let a := b/100
  let lam := a/(24*(k : ℝ))
  have ha : 0 < a := div_pos hb (by norm_num)
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hl : 0 < lam := div_pos ha (by positivity)
  have hcost : 24*lam*(k : ℝ) ≤ a := by dsimp [lam]; exact le_of_eq (by field_simp; ring)
  refine ⟨100*(a*lam/4),by positivity,?_⟩
  have ht : Filter.Tendsto (fun X : ℕ => (X : ℝ)^(1/4 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), ht.eventually_ge_atTop (2 : ℝ),
    ht.eventually_ge_atTop (H : ℝ), ht.eventually_ge_atTop Y₀,
    ht.eventually_ge_atTop (((max H 2 : ℕ) : ℝ)/lam)] with X hXN h2 hK hR₀ hRlam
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
  have hbound := shift_split_euler_mass h0 hD hcard hk hx S C P Z a lam hz le_rfl ha hl hcost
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
      have hkR : (H : ℝ) ≤ p := (hK.trans (geo s h).1).trans hpR.le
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
      have hf : g ≤ (s.totient:ℝ) := by dsimp [g]; exact_mod_cast pow_card_primeFactors_le_totient (hS s h).1 (fun l hm => hkH.trans_lt ((hS s h).2.2 l hm))
      have h₁ := (div_le_iff₀ hl).1 (hRlam.trans (ybig s h))
      apply (le_div_iff₀ hg).2
      calc
        _ ≤ (y s*lam)*g := mul_le_mul_of_nonneg_right h₁ hg.le
        _ ≤ (y s*lam)*s.totient := mul_le_mul_of_nonneg_left hf (mul_nonneg (by linarith [y₁ s h]) hl.le)
        _ = _ := by ring)
  rw [hlog] at hbound
  convert hbound using 1
  ring


/-- Uniform, unconditional lower estimate from the truncated Euler mass for
arbitrary finite shift alphabets, with the prime cutoff independent of |D|. -/
theorem shiftSum_ge_truncated_mass {D : Finset ℕ} (h0 : 0 ∈ D) {H k : ℕ}
    (hD : ∀ d ∈ D,d<H) (hcard : D.card = k) (hk : 0 < k) (hkH : k ≤ H) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop, ∀ S : Finset ℕ,
      (∀ s ∈ S, Squarefree s ∧ (s : ℝ) ≤ (X : ℝ)^(1/4 : ℝ) ∧ ∀ l ∈ s.primeFactors,H < l) →
      c*(X : ℝ)^2/Real.log X *
        (∑ s ∈ S,(s.totient : ℝ) / ((s : ℝ)^2 * (k : ℝ)^s.primeFactors.card)) ≤ shiftSumNat D X :=
  eventually_shiftSum_ge_truncated_mass h0 hD hcard hk hkH
    (div_pos (Real.log_pos (by norm_num : (1:ℝ)<4)) (by norm_num)) dyadicPrimesReal_eventually_many

end
end Erdos394.ShiftLower
#print axioms Erdos394.ShiftLower.exists_ticket_of_small_shift
#print axioms Erdos394.ShiftLower.bad_shift_primes_bound
#print axioms Erdos394.ShiftLower.shiftSum_ge_good_prime_products
#print axioms Erdos394.ShiftLower.shift_split_sieved
#print axioms Erdos394.ShiftLower.shift_split_euler_mass
#print axioms Erdos394.ShiftLower.shiftSum_ge_truncated_mass

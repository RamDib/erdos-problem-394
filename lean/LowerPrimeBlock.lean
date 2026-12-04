import Erdos394
import SelbergNormalizer
import DyadicPrimeSupply
import Mathlib.Data.Nat.Totient

open Finset
open scoped BigOperators

namespace Erdos394.Lower
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Products of the small primes that agree or disagree with the large-prime shift. -/
def agree {k : ℕ} (q : I → ℕ) (a : I → Fin k) (j : Fin k) :=
  ∏ i ∈ (univ.filter fun i => a i = j), q i

def other {k : ℕ} (q : I → ℕ) (a : I → Fin k) (j : Fin k) :=
  ∏ i ∈ (univ.filter fun i => a i ≠ j), q i

omit [DecidableEq I] in
theorem agree_mul_other {k : ℕ} (q : I → ℕ) (a : I → Fin k) (j : Fin k) :
    agree q a j * other q a j = ∏ i, q i :=
  prod_filter_mul_prod_filter_not _ _ _

omit [Fintype I] in
private theorem modEq_prod {q : I → ℕ} (hpair : Pairwise fun i j => (q i).Coprime (q j))
    (T : Finset I) {x y : ℕ} (hh : ∀ i ∈ T, x ≡ y [MOD q i]) : x ≡ y [MOD ∏ i ∈ T,q i] := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert i T hi ih =>
    rw [prod_insert hi]
    have hc : (q i).Coprime (∏ j ∈ T, q j) := Nat.coprime_prod_right_iff.2
      (fun j hj => hpair (ne_of_mem_of_not_mem hj hi).symm)
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).1
    constructor
    · exact hh i (mem_insert_self _ _)
    · exact ih (fun j hj => hh j (mem_insert_of_mem hj))

/-- A witness in a fixed shift assignment and fixed positive multiplier. -/
def Ticket {k : ℕ} (q : I → ℕ) (a : I → Fin k) (j : Fin k) (w p : ℕ) : Prop :=
  ∃ v : ℕ, v + (j : ℕ) = p * (agree q a j * w) ∧ ∀ i, q i ∣ v + (a i : ℕ)

/-- Two primes with the same shifts and multiplier lie in one arithmetic progression.
Cancellation is valid because distinct shifts cannot both absorb the same small prime. -/
theorem ticket_modEq {k : ℕ} (q : I → ℕ) (hq : ∀ i,(q i).Prime)
    (hpair : Pairwise fun i j => (q i).Coprime (q j)) (hlarge : ∀ i, k ≤ q i)
    {a : I → Fin k} {j : Fin k} {w p p' : ℕ}
    (h : Ticket q a j w p) (h' : Ticket q a j w p') : p ≡ p' [MOD other q a j] := by
  obtain ⟨v,hv,ha⟩ := h
  obtain ⟨v',hv',ha'⟩ := h'
  apply modEq_prod hpair
  intro i hi
  have hn := (mem_filter.mp hi).2
  have hc : (q i).Coprime (agree q a j * w) := (hq i).coprime_iff_not_dvd.2 (by
    intro hh
    have hd : q i ∣ v + (j : ℕ) := hv ▸ hh.trans (dvd_mul_left _ _)
    exact hn (Fin.ext (index_eq_of_prime_dvd (hlarge i) (a i).isLt j.isLt (ha i) hd)))
  have he : v ≡ v' [MOD q i] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl (a i : ℕ))
    ((Nat.modEq_zero_iff_dvd.2 (ha i)).trans (Nat.modEq_zero_iff_dvd.2 (ha' i)).symm)
  exact Nat.ModEq.cancel_right_of_coprime hc (hv ▸ hv' ▸ he.add_right j)

private theorem exists_shift {k p v : ℕ} (hp : p.Prime) (hkp : k ≤ p) (hv : 0 < v)
    (h : p ∣ window k v) : ∃ j : Fin k, p ∣ v + (j : ℕ) := by
  obtain ⟨j,hj,_⟩ := prime_power_assignment (e := 1) hp (by decide) hkp hv (by simpa using h)
  exact ⟨⟨j,hj.1⟩,by simpa using hj.2⟩

/-- Every small least start actually furnishes a ticket; its multiplier is
bounded by the interval's lower endpoint and the product of agreeing primes. -/
theorem exists_ticket_of_small_start {k p V P : ℕ} (q : I → ℕ) (hq : ∀ i,(q i).Prime)
    (hpair : Pairwise fun i j => (q i).Coprime (q j)) (hlarge : ∀ i,k ≤ q i)
    (hk : 0 < k) (hp : p.Prime) (hkp : k ≤ p) (hc : ∀ i, p.Coprime (q i))
    (hP : 0 < P) (hlo : P ≤ p) (hbad : t k (p * ∏ i,q i) ≤ V) :
    ∃ (a : I → Fin k) (j : Fin k) (w : ℕ),
      w ∈ Icc 1 ((V+k)/P/agree q a j) ∧ Ticket q a j w p := by
  let s := ∏ i,q i
  let v := t k (p*s)
  have hs : 0 < s := prod_pos fun i _ => (hq i).pos
  obtain ⟨hv,hd⟩ := t_spec hk (Nat.mul_pos hp.pos hs)
  change p*s ∣ window k v at hd
  obtain ⟨j,hj⟩ := exists_shift hp hkp hv ((dvd_mul_right p s).trans hd)
  have he (i : I) : ∃ f : Fin k, q i ∣ v + (f : ℕ) :=
    exists_shift (hq i) (hlarge i) hv ((dvd_prod_of_mem q (mem_univ i)).trans ((dvd_mul_left s p).trans hd))
  choose a ha using he
  have hqj : agree q a j ∣ v+(j:ℕ) := Nat.modEq_zero_iff_dvd.1
    (modEq_prod hpair _ fun i hi => Nat.modEq_zero_iff_dvd.2
      (by simpa only [(mem_filter.mp hi).2] using ha i))
  have hc' : p.Coprime (agree q a j) := Nat.coprime_prod_right_iff.2 fun i _ => hc i
  obtain ⟨w,hw⟩ := hc'.mul_dvd_of_dvd_of_dvd hj hqj
  have hpos : 0 < agree q a j := prod_pos fun i _ => (hq i).pos
  refine ⟨a,j,w,mem_Icc.2 ⟨?_,?_⟩,⟨v,by simpa [Nat.mul_assoc] using hw,ha⟩⟩
  · by_contra! h
    have : w = 0 := by omega
    rw [this,mul_zero] at hw
    change 0 < v at hv
    omega
  · apply (Nat.le_div_iff_mul_le hpos).2
    apply (Nat.le_div_iff_mul_le hP).2
    calc
      w * agree q a j * P ≤ w * agree q a j * p := Nat.mul_le_mul_left _ hlo
      _ = v + (j : ℕ) := by rw [hw]; ac_rfl
      _ ≤ V+k := Nat.add_le_add hbad j.isLt.le


/-- The lower-bound union over all tickets, from an arbitrary finite
upper bound on prime counts in reduced residue classes of divisors of s.
No distributional estimate for least starts is assumed. -/
theorem bad_primes_bound {k V P : ℕ} (q : I → ℕ) (hq : ∀ i,(q i).Prime)
    (hpair : Pairwise fun i j => (q i).Coprime (q j)) (hlarge : ∀ i,k ≤ q i)
    (hk : 0 < k) (C : Finset ℕ) (hC : ∀ p ∈ C, p.Prime ∧ k ≤ p ∧ P ≤ p ∧ ∀ i,p.Coprime (q i))
    (hP : 0 < P) (A : ℝ) (hA : 0 ≤ A)
    (hAP : ∀ z, z ∣ ∏ i,q i → ∀ b : ℕ, b.Coprime z →
      ((C.filter (fun p => p ≡ b [MOD z])).card : ℝ) ≤ A / (z.totient : ℝ)) :
    ((C.filter (fun p => t k (p * ∏ i,q i) ≤ V)).card : ℝ) ≤
      (k : ℝ)^(Fintype.card I+1) * ((V+k : ℕ) / (P : ℝ)) * A / ((∏ i,q i).totient : ℝ) := by
  classical
  let s := ∏ i,q i
  let W (a : (I → Fin k) × Fin k) := Icc 1 ((V+k)/P/agree q a.1 a.2)
  let F (a : (I → Fin k) × Fin k) (w : ℕ) := C.filter (Ticket q a.1 a.2 w)
  let B := C.filter (fun p => t k (p*s) ≤ V)
  have hsub : B ⊆ univ.biUnion (fun a => (W a).biUnion (F a)) := by
    intro p hp
    obtain ⟨hpC,ht⟩ := mem_filter.mp hp
    obtain ⟨hp',hkp,hlo,hcop⟩ := hC p hpC
    obtain ⟨a,j,w,hw,hT⟩ := exists_ticket_of_small_start q hq hpair hlarge hk hp' hkp hcop hP hlo ht
    exact mem_biUnion.mpr ⟨(a,j),mem_univ _,mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hpC,hT⟩⟩⟩
  have hsum : (B.card : ℝ) ≤ ∑ a, ∑ w ∈ W a, ((F a w).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
  have hclass (a : (I → Fin k) × Fin k) (w : ℕ) :
      ((F a w).card : ℝ) ≤ A / ((other q a.1 a.2).totient : ℝ) := by
    by_cases he : (F a w).Nonempty
    · obtain ⟨b,hb⟩ := he
      obtain ⟨hbC,hbt⟩ := mem_filter.mp hb
      have hc : b.Coprime (other q a.1 a.2) := Nat.coprime_prod_right_iff.2 (fun i _ => (hC b hbC).2.2.2 i)
      have hdiv : other q a.1 a.2 ∣ s := by
        change other q a.1 a.2 ∣ ∏ i,q i
        rw [← agree_mul_other q a.1 a.2]
        exact dvd_mul_left _ _
      refine le_trans ?_ (hAP _ hdiv b hc)
      exact_mod_cast card_le_card (show F a w ⊆ C.filter (fun p => p ≡ b [MOD other q a.1 a.2]) from
        fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, ticket_modEq q hq hpair hlarge (mem_filter.mp hp).2 hbt⟩)
    · rw [not_nonempty_iff_eq_empty.mp he]
      simpa using (div_nonneg hA (Nat.cast_nonneg (other q a.1 a.2).totient))
  have htot (a : (I → Fin k) × Fin k) :
      s.totient ≤ agree q a.1 a.2 * (other q a.1 a.2).totient := by
    have hc : (agree q a.1 a.2).Coprime (other q a.1 a.2) := Nat.coprime_prod_left_iff.2
      (fun i hi => Nat.coprime_prod_right_iff.2 (fun j hj => hpair (fun he =>
        (mem_filter.mp hj).2 (he ▸ (mem_filter.mp hi).2))))
    change (∏ i,q i).totient ≤ _
    rw [← agree_mul_other q a.1 a.2, Nat.totient_mul hc]
    exact Nat.mul_le_mul_right _ (Nat.totient_le _)
  have hbound (a : (I → Fin k) × Fin k) :
      ∑ w ∈ W a, ((F a w).card : ℝ) ≤ ((V+k : ℕ)/(P : ℝ))*A / (s.totient : ℝ) := by
    let d := agree q a.1 a.2
    let z := other q a.1 a.2
    have hdN : 0 < d := prod_pos fun i _ => (hq i).pos
    have hzN : 0 < z := prod_pos fun i _ => (hq i).pos
    have hsN : 0 < s := prod_pos fun i _ => (hq i).pos
    have hd : (0 : ℝ) < d := by exact_mod_cast hdN
    have hz : (0 : ℝ) < z.totient := by exact_mod_cast Nat.totient_pos.mpr hzN
    have hs : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hsN
    have hc : (s.totient : ℝ) ≤ (d : ℝ) * z.totient := by exact_mod_cast htot a
    have hw : ((W a).card : ℝ) ≤ ((V+k : ℕ)/(P : ℝ))/(d : ℝ) := by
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
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  rw [pow_succ]
  ring

/-- The large prime is recovered uniquely from its product with a smaller
positive cofactor. -/
theorem recover_large_prime {p p' s s' : ℕ} (hp : p.Prime) (hp' : p'.Prime)
    (hs : 0 < s) (hs' : 0 < s') (hsp : s < p) (hsp' : s' < p')
    (he : p*s = p'*s') : p = p' ∧ s = s' := by
  by_cases hh : p = p'
  · subst p'
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hp.pos he⟩
  · have hd₁ : p ∣ p'*s' := he ▸ dvd_mul_right _ _
    have hd₂ : p' ∣ p*s := he.symm ▸ dvd_mul_right _ _
    have hds' := (hp.dvd_mul.mp hd₁).resolve_left (fun h => hh ((Nat.prime_dvd_prime_iff_eq hp hp').mp h))
    have hds := (hp'.dvd_mul.mp hd₂).resolve_left (fun h => hh (((Nat.prime_dvd_prime_iff_eq hp' hp).mp h).symm))
    have := Nat.le_of_dvd hs hds
    have := Nat.le_of_dvd hs' hds'
    omega

/-- Insert the good prime products in the actual defining sum of t, without
any multiplicity loss. -/
theorem sumT_ge_good_prime_products {k X : ℕ} (S : Finset ℕ) (C : ℕ → Finset ℕ) (V : ℕ → ℕ)
    (hs : ∀ s ∈ S,0 < s)
    (hp : ∀ s ∈ S, ∀ p ∈ C s, p.Prime ∧ s < p ∧ p*s ≤ X) :
    ∑ s ∈ S, ((V s : ℝ) * ((C s).filter (fun p => V s < t k (p*s))).card) ≤ sumT k X := by
  classical
  let G (s : ℕ) := (C s).filter (fun p => V s < t k (p*s))
  let F := S.sigma G
  let idx (z : (s : ℕ) × ℕ) := z.2 * z.1 - 1
  have hspec (z : (s : ℕ) × ℕ) (hz : z ∈ F) :
      0 < z.1 ∧ z.2.Prime ∧ z.1 < z.2 ∧ z.2*z.1 ≤ X ∧ V z.1 < t k (z.2*z.1) := by
    obtain ⟨h1,h2⟩ := mem_sigma.mp hz
    obtain ⟨h3,h4⟩ := mem_filter.mp h2
    obtain ⟨h5,h6,h7⟩ := hp _ h1 _ h3
    exact ⟨hs _ h1,h5,h6,h7,h4⟩
  have hidx (z : (s : ℕ) × ℕ) (hz : z ∈ F) : idx z + 1 = z.2 * z.1 := by
    obtain ⟨h1,h2,_⟩ := hspec z hz
    have := Nat.mul_pos h2.pos h1
    dsimp [idx]; omega
  have hinj : ∀ a ∈ F, ∀ b ∈ F, idx a = idx b → a = b := by
    rintro ⟨s,p⟩ ha ⟨s',p'⟩ hb he
    obtain ⟨h1,h2,h3,_⟩ := hspec _ ha
    obtain ⟨h4,h5,h6,_⟩ := hspec _ hb
    obtain ⟨rfl,rfl⟩ := recover_large_prime h2 h5 h1 h4 h3 h6 ((hidx _ ha).symm.trans ((congrArg (· + 1) he).trans (hidx _ hb)))
    rfl
  calc
    _ = ∑ s ∈ S, ∑ _p ∈ G s, (V s : ℝ) := by simp [G,mul_comm]
    _ = ∑ z ∈ F, (V z.1 : ℝ) := sum_sigma' _ _ _
    _ ≤ ∑ z ∈ F, (t k (idx z + 1) : ℝ) := by
      apply sum_le_sum
      intro z hz
      rw [hidx z hz]
      exact_mod_cast (hspec z hz).2.2.2.2.le
    _ = ∑ i ∈ F.image idx, (t k (i+1) : ℝ) := (sum_image (f := fun i => (t k (i+1) : ℝ)) hinj).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.cast_nonneg _)
      intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (by have := hidx z hz; have := (hspec z hz).2.2.2.1; omega)

/-- Finite form of the prime-splitting lower bound for the original S_k(X).
The progression estimate concerns only the distribution of candidate primes. -/
theorem prime_split_lower {k X : ℕ} (hk : 0 < k) (S : Finset ℕ)
    (C : ℕ → Finset ℕ) (V P : ℕ → ℕ) (A : ℕ → ℝ)
    (hs : ∀ s ∈ S, Squarefree s ∧ ∀ l ∈ s.primeFactors,k ≤ l)
    (hP : ∀ s ∈ S,0 < P s) (hA : ∀ s ∈ S,0 ≤ A s)
    (hC : ∀ s ∈ S,∀ p ∈ C s,p.Prime ∧ s < p ∧ p*s ≤ X ∧ k ≤ p ∧ P s ≤ p)
    (hAP : ∀ s ∈ S,∀ z, z ∣ s → ∀ b : ℕ,b.Coprime z →
      (((C s).filter (fun p => p ≡ b [MOD z])).card : ℝ) ≤ A s / (z.totient : ℝ)) :
    ∑ s ∈ S, (V s : ℝ) * (((C s).card : ℝ) -
      (k : ℝ)^(s.primeFactors.card+1) * ((V s+k : ℕ)/(P s : ℝ)) * A s / (s.totient : ℝ))
        ≤ sumT k X := by
  apply le_trans _ (sumT_ge_good_prime_products S C V (fun s h => Nat.pos_of_ne_zero (hs s h).1.ne_zero)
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
theorem prime_split_sieved {k X : ℕ} (hk : 0 < k) (hX : (1 : ℝ) ≤ X) (S : Finset ℕ)
    (C : ℕ → Finset ℕ) (V P : ℕ → ℕ) (Y : ℕ → ℝ) (Z : ℝ)
    (hZ : 1 < Z) (hZX : Z ≤ (X : ℝ)^(1/100 : ℝ))
    (hs : ∀ s ∈ S,Squarefree s ∧ ∀ l ∈ s.primeFactors,k ≤ l)
    (hP : ∀ s ∈ S,0 < P s) (hY : ∀ s ∈ S, (X : ℝ)^(1/3 : ℝ) ≤ Y s / s)
    (hC : ∀ s ∈ S,∀ p ∈ C s,p.Prime ∧ s < p ∧ p*s ≤ X ∧ k ≤ p ∧ P s ≤ p ∧ Z < p ∧ (p : ℝ) ≤ Y s) :
    ∑ s ∈ S, (V s : ℝ) * (((C s).card : ℝ) -
      (k : ℝ)^(s.primeFactors.card+1) * ((V s+k : ℕ)/(P s : ℝ)) *
        (3 * Y s / Real.log Z) / (s.totient : ℝ)) ≤ sumT k X := by
  have hYs (s : ℕ) (h : s ∈ S) : 0 ≤ Y s := by
    have hss : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero (hs s h).1.ne_zero
    have hx := Real.rpow_pos_of_pos (zero_lt_one.trans_le hX) (1/3 : ℝ)
    exact ((lt_div_iff₀ hss).mp (hx.trans_le (hY s h))).le.trans' (by simp)
  apply prime_split_lower hk S C V P (fun s => 3 * Y s / Real.log Z) hs hP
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
private theorem threshold_arithmetic {y g k f p L c lam n V : ℝ}
    (hy : 0 ≤ y) (hg : 0 < g) (hk : 0 < k) (hf : 0 < f) (hp : 0 < p) (hL : 0 < L)
    (hc : 0 < c) (hl : 0 < lam) (hcost : 24 * lam * k ≤ c)
    (hlo : y ≤ 2 * p) (hcount : c*y/L ≤ n)
    (hloV : (lam*f*y/g)/2 ≤ V) (hhiV : V+k ≤ 2*(lam*f*y/g)) :
    c*lam/4/L * (f*y^2/g) ≤ V * (n - (g*k)*((V+k)/p)*(3*y/L)/f) := by
  have hv : 0 ≤ V := (by positivity : 0 ≤ (lam*f*y/g)/2).trans hloV
  have he : (g*k)*((V+k)/p)*(3*y/L)/f ≤ (c/2)*(y/L) := by
    calc
      _ ≤ (g*k)*(2*(lam*f*y/g)/p)*(3*y/L)/f := by gcongr
      _ = (6*lam*k)*(y/p)*(y/L) := by field_simp; ring
      _ ≤ ((6*lam*k)*2)*(y/L) := by
        gcongr
        exact (div_le_iff₀ hp).2 hlo
      _ ≤ _ := by gcongr; linarith
  have hrest : (c/2)*(y/L) ≤ n-(g*k)*((V+k)/p)*(3*y/L)/f := by
    linarith [show c*y/L = 2*((c/2)*(y/L)) by ring]
  calc
    _ = ((lam*f*y/g)/2) * ((c/2)*(y/L)) := by ring
    _ ≤ _ := mul_le_mul hloV hrest (by positivity) hv

/-- Explicit lower bound in terms of the truncated Euler mass. The
cardinality input is an ordinary lower estimate for primes in the
candidate interval, independent of least starts or good-prime counts. -/
theorem prime_split_euler_mass {k X : ℕ} (hk : 0 < k) (hX : 1 < (X : ℝ)) (S : Finset ℕ)
    (C : ℕ → Finset ℕ) (P : ℕ → ℕ) (Z c lam : ℝ)
    (hZ : 1 < Z) (hZX : Z ≤ (X : ℝ)^(1/100 : ℝ))
    (hc : 0 < c) (hl : 0 < lam) (hcost : 24*lam*k ≤ c)
    (hs : ∀ s ∈ S,Squarefree s ∧ ∀ l ∈ s.primeFactors,k ≤ l)
    (hP : ∀ s ∈ S, 0 < P s ∧ (X : ℝ)/s ≤ 2*P s)
    (hY : ∀ s ∈ S,(X : ℝ)^(1/3 : ℝ) ≤ (X : ℝ)/s/s)
    (hC : ∀ s ∈ S,∀ p ∈ C s,p.Prime ∧ s < p ∧ p*s ≤ X ∧ k ≤ p ∧ P s ≤ p ∧ Z < p)
    (hcount : ∀ s ∈ S,c*((X : ℝ)/s)/Real.log Z ≤ ((C s).card : ℝ))
    (hsize : ∀ s ∈ S, (max k 2 : ℕ) ≤ lam*s.totient*((X : ℝ)/s)/(k : ℝ)^s.primeFactors.card) :
    c*lam/4*(X : ℝ)^2/Real.log Z *
      (∑ s ∈ S,(s.totient : ℝ) / ((s : ℝ)^2 * (k : ℝ)^s.primeFactors.card)) ≤ sumT k X := by
  let Y (s : ℕ) := (X : ℝ)/s
  let g (s : ℕ) := (k : ℝ)^s.primeFactors.card
  let D (s : ℕ) := lam*s.totient*(Y s)/g s
  let V (s : ℕ) := ⌊D s⌋₊
  have hnat (s : ℕ) (h : s ∈ S) : 0 < s := Nat.pos_of_ne_zero (hs s h).1.ne_zero
  have hb := prime_split_sieved hk hX.le S C V P Y Z hZ hZX hs (fun s h => (hP s h).1) hY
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
  have he := threshold_arithmetic hyd hg hkr hf (by exact_mod_cast (hP s h).1) (Real.log_pos hZ)
    hc hl hcost (hP s h).2 (hcount s h)
    (show (D s)/2 ≤ (V s : ℝ) by dsimp [V]; linarith) (show (V s : ℝ)+k ≤ 2*(D s) by dsimp [V]; linarith)
  rw [pow_succ,Nat.cast_add]
  apply le_trans _ he
  dsimp [Y,g]
  exact le_of_eq (by ring)


/-- Euler's totient pays for all the small-prime shift choices. -/
theorem pow_card_primeFactors_le_totient {k s : ℕ} (hs : Squarefree s)
    (h : ∀ l ∈ s.primeFactors,k < l) : k^s.primeFactors.card ≤ s.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul, ← Finset.prod_const]
  exact prod_le_prod' (fun l hl => by have := h l hl; omega)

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
theorem eventually_sumT_ge_truncated_mass {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : 0 < b)
    (hprimes : ∀ᶠ Y : ℝ in Filter.atTop,
      b*Y/Real.log Y ≤ (((Ioc ⌊Y/2⌋₊ ⌊Y⌋₊).filter Nat.Prime).card : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop, ∀ S : Finset ℕ,
      (∀ s ∈ S, Squarefree s ∧ (s : ℝ) ≤ (X : ℝ)^(1/4 : ℝ) ∧ ∀ l ∈ s.primeFactors,k < l) →
      c*(X : ℝ)^2/Real.log X *
        (∑ s ∈ S,(s.totient : ℝ) / ((s : ℝ)^2 * (k : ℝ)^s.primeFactors.card)) ≤ sumT k X := by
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
  have hbound := prime_split_euler_mass hk hx S C P Z a lam hz le_rfl ha hl hcost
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
  ring

/-- Unconditional lower reduction from the complete least-start sum to the
truncated positive Euler mass, using the proved dyadic supply of primes. -/
theorem sumT_ge_truncated_mass {k : ℕ} (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop, ∀ S : Finset ℕ,
      (∀ s ∈ S, Squarefree s ∧ (s : ℝ) ≤ (X : ℝ)^(1/4 : ℝ) ∧ ∀ l ∈ s.primeFactors,k < l) →
      c*(X : ℝ)^2/Real.log X *
        (∑ s ∈ S,(s.totient : ℝ) / ((s : ℝ)^2 * (k : ℝ)^s.primeFactors.card)) ≤ sumT k X :=
  eventually_sumT_ge_truncated_mass hk (div_pos (Real.log_pos (by norm_num : (1:ℝ)<4)) (by norm_num))
    dyadicPrimesReal_eventually_many


end
end Erdos394.Lower
#print axioms Erdos394.Lower.ticket_modEq
#print axioms Erdos394.Lower.exists_ticket_of_small_start
#print axioms Erdos394.Lower.bad_primes_bound
#print axioms Erdos394.Lower.recover_large_prime
#print axioms Erdos394.Lower.sumT_ge_good_prime_products
#print axioms Erdos394.Lower.prime_split_lower
#print axioms Erdos394.Lower.prime_split_sieved
#print axioms Erdos394.Lower.prime_split_euler_mass
#print axioms Erdos394.Lower.pow_card_primeFactors_le_totient
#print axioms Erdos394.Lower.eventually_sumT_ge_truncated_mass
#print axioms Erdos394.Lower.sumT_ge_truncated_mass

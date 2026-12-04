import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Erdős #394: checked arithmetic and analytic reductions

This file proves the finite arithmetic behind the CRT root construction, the
adaptive divisor step, the dyadic summation lemma, and the implications of the
sharp-order bounds. The sharp-order theorem is stated separately; the sieve,
the uniform unit-twist moment estimate and the Brun–Titchmarsh lower-bound
argument in the accompanying manuscript are not asserted as Lean theorems.
-/

open scoped BigOperators Topology
open Filter

namespace Erdos394
noncomputable section

/-- The product of the length-`k` window starting at `m`. -/
def window (k m : ℕ) : ℕ := ∏ i ∈ Finset.range k, (m + i)

@[simp] theorem window_zero (m : ℕ) : window 0 m = 1 := by simp [window]

@[simp] theorem window_succ (k m : ℕ) :
    window (k + 1) m = window k m * (m + k) := by
  simp [window, Finset.prod_range_succ]

@[simp] theorem window_two (m : ℕ) : window 2 m = m * (m + 1) := by
  rw [show 2 = Nat.succ 1 from rfl, window_succ]
  rw [show 1 = Nat.succ 0 from rfl, window_succ, window_zero, Nat.add_zero, one_mul]

theorem factor_dvd_window {k m i : ℕ} (hi : i < k) :
    m + i ∣ window k m := by
  exact Finset.dvd_prod_of_mem (fun j => m + j) (Finset.mem_range.mpr hi)

theorem window_pos {k m : ℕ} (hm : 0 < m) : 0 < window k m := by
  rw [window]
  exact Finset.prod_pos (fun i _ => by omega)

theorem exists_positive_start {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ n ∣ window k m := by
  refine ⟨n, hn, ?_⟩
  simpa using factor_dvd_window (m := n) (i := 0) hk

/-- The least positive start, with value zero only for the out-of-domain inputs
on which no positive start exists. -/
def t (k n : ℕ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, 0 < m ∧ n ∣ window k m then Nat.find h else 0

theorem t_spec {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    0 < t k n ∧ n ∣ window k (t k n) := by
  rw [t, dif_pos (exists_positive_start hk hn)]
  exact Nat.find_spec (exists_positive_start hk hn)

theorem t_le_of_dvd {k n m : ℕ} (hm : 0 < m) (hd : n ∣ window k m) :
    t k n ≤ m := by
  rw [t, dif_pos ⟨m, hm, hd⟩]
  exact Nat.find_min' _ ⟨hm, hd⟩

theorem t_le_modulus {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    t k n ≤ n := by
  apply t_le_of_dvd hn
  simpa using factor_dvd_window (m := n) (i := 0) hk

theorem t_succ_le {k n : ℕ} (hk : 0 < k) (hn : 0 < n) : t (k + 1) n ≤ t k n := by
  have ht := t_spec hk hn
  apply t_le_of_dvd ht.1
  exact ht.2.trans (window_succ k (t k n) ▸ dvd_mul_right _ _)

theorem window_factorization {p m k : ℕ} (hm : 0 < m) :
    (window k m).factorization p = ∑ i ∈ Finset.range k, (m + i).factorization p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [window_succ, Nat.factorization_mul (window_pos hm).ne' (by omega : m + k ≠ 0),
      Finsupp.add_apply, ih, Finset.sum_range_succ]

/-- For primes at least as large as the window length, no prime can divide two
different factors of the window. -/
theorem index_eq_of_prime_dvd {p m k i j : ℕ} (hkp : k ≤ p)
    (hi : i < k) (hj : j < k) (hpi : p ∣ m + i) (hpj : p ∣ m + j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hsub := Nat.dvd_sub hpj hpi
    have heq : m + j - (m + i) = j - i := by omega
    rw [heq] at hsub
    have hh := Nat.le_of_dvd (by omega : 0 < j - i) hsub
    omega
  · have hsub := Nat.dvd_sub hpi hpj
    have heq : m + i - (m + j) = i - j := by omega
    rw [heq] at hsub
    have hh := Nat.le_of_dvd (by omega : 0 < i - j) hsub
    omega

/-- Every nontrivial prime-power block supported at a prime `p ≥ k` is assigned
to exactly one individual factor. -/
theorem prime_power_assignment {p e k m : ℕ} (hp : p.Prime) (he : 0 < e)
    (hkp : k ≤ p) (hm : 0 < m) (hd : p ^ e ∣ window k m) :
    ∃! i : ℕ, i < k ∧ p ^ e ∣ m + i := by
  have hsum : e ≤ ∑ i ∈ Finset.range k, (m + i).factorization p := by
    rw [← window_factorization hm]
    exact (hp.pow_dvd_iff_le_factorization (window_pos hm).ne').mp hd
  have hex : ∃ i ∈ Finset.range k, 0 < (m + i).factorization p := by
    by_contra! hh
    have hz : ∑ i ∈ Finset.range k, (m + i).factorization p = 0 := by
      exact Finset.sum_eq_zero (fun i hi => Nat.eq_zero_of_le_zero (hh i hi))
    omega
  obtain ⟨i, hi, hpi⟩ := hex
  have hpmi : p ∣ m + i :=
    (hp.dvd_iff_one_le_factorization (by omega)).mpr hpi
  have heq : ∑ j ∈ Finset.range k, (m + j).factorization p = (m + i).factorization p := by
    refine Finset.sum_eq_single_of_mem i hi ?_
    intro j hj hji
    apply Nat.eq_zero_of_not_pos
    intro hpj
    have hpmj := (hp.dvd_iff_one_le_factorization (by omega : m + j ≠ 0)).mpr hpj
    exact hji (index_eq_of_prime_dvd hkp (Finset.mem_range.mp hj)
      (Finset.mem_range.mp hi) hpmj hpmi)
  rw [heq] at hsum
  have hdm := (hp.pow_dvd_iff_le_factorization (by omega : m + i ≠ 0)).mpr hsum
  refine ⟨i, ⟨Finset.mem_range.mp hi, hdm⟩, ?_⟩
  intro j hj
  exact index_eq_of_prime_dvd hkp hj.1 (Finset.mem_range.mp hi)
    ((dvd_pow_self p he.ne').trans hj.2) hpmi

/-- Exact least start for a single prime-power block when its base prime is
at least the window length. -/
theorem t_prime_power {p e k : ℕ} (hp : p.Prime) (he : 0 < e)
    (hk : 0 < k) (hkp : k ≤ p) : t k (p ^ e) = p ^ e + 1 - k := by
  have hQ : 0 < p ^ e := pow_pos hp.pos _
  have hpQ : p ≤ p ^ e := Nat.le_of_dvd hQ (dvd_pow_self p he.ne')
  apply le_antisymm
  · have hstart : 0 < p ^ e + 1 - k := by omega
    apply t_le_of_dvd hstart
    have hIndex : k - 1 < k := by omega
    have hF := factor_dvd_window (m := p ^ e + 1 - k) hIndex
    have hexact : p ^ e + 1 - k + (k - 1) = p ^ e := by omega
    simpa only [hexact] using hF
  · obtain ⟨htpos, htdiv⟩ := t_spec hk hQ
    obtain ⟨i, ⟨hi, hdi⟩, _⟩ := prime_power_assignment hp he hkp htpos htdiv
    have hle : p ^ e ≤ t k (p ^ e) + i :=
      Nat.le_of_dvd (by omega) hdi
    omega

/-- CRT construction of a valid window from assignments of pairwise coprime
blocks. If the least nonnegative representative is zero, use the full modulus. -/
theorem crt_positive_start {ι : Type*} (l : List ι) (q d : ι → ℕ) (k : ℕ)
    (hcop : l.Pairwise (fun i j => (q i).Coprime (q j)))
    (hbound : ∀ i ∈ l, d i < k ∧ d i < q i) :
    ∃ m : ℕ, 0 < m ∧ m ≤ (l.map q).prod ∧ (l.map q).prod ∣ window k m ∧
      ∀ i ∈ l, q i ∣ m + d i := by
  let a := fun i => q i - d i
  let N := (l.map q).prod
  let root := Nat.chineseRemainderOfList a q l hcop
  let m := if (root : ℕ) = 0 then N else root
  have hnq : ∀ i ∈ l, q i ≠ 0 := fun i hi => by have := (hbound i hi).2; omega
  have hroot : (root : ℕ) < N :=
    Nat.chineseRemainderOfList_lt_prod a q l hcop hnq
  have hN : 0 < N := by omega
  have hm : 0 < m ∧ m ≤ N := by
    dsimp only [m]
    split <;> omega
  have hlocal : ∀ i ∈ l, q i ∣ m + d i := by
    intro i hi
    have hqN : q i ∣ N := List.dvd_prod (List.mem_map.mpr ⟨i, hi, rfl⟩)
    have hmroot : m ≡ (root : ℕ) [MOD q i] := by
      dsimp only [m]
      split
      · rename_i hzero
        rw [hzero]
        exact Nat.modEq_zero_iff_dvd.mpr hqN
      · rfl
    have ha : a i + d i = q i := by
      dsimp [a]
      have := (hbound i hi).2
      omega
    have hma := (hmroot.trans (root.property i hi)).add_right (d i)
    exact (hma.dvd_iff (dvd_refl _)).mpr (by rw [ha])
  refine ⟨m, hm.1, hm.2, ?_, hlocal⟩
  apply Nat.modEq_zero_iff_dvd.mp
  apply (Nat.modEq_list_prod_iff' hcop).mpr
  exact fun i hi => Nat.modEq_zero_iff_dvd.mpr
    ((hlocal i hi).trans (factor_dvd_window (hbound i hi).1))

/-- With positive lengths and moduli, the mean in the problem sums exactly
over (1 ≤ n ≤ X). -/
def sumT (k X : ℕ) : ℝ := ∑ i ∈ Finset.range X, (t k (i + 1) : ℝ)

theorem sumT_nonneg (k X : ℕ) : 0 ≤ sumT k X := by
  exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Multiply the factors in a list in order, stopping at the first crossing.
Factors may repeat. Thus this also applies when the list contains prime powers
via repeated prime factors, as in the band's divisor selection. -/
theorem crossing_prefix (l : List ℕ) (a T z : ℕ) (ha : a ≤ T)
    (hf : ∀ q ∈ l, q ≤ z) (hcross : T < a * l.prod) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ T < a * l₁.prod ∧ a * l₁.prod ≤ T * z := by
  induction l generalizing a with
  | nil =>
    simp only [List.prod_nil, mul_one] at hcross
    omega
  | cons q l ih =>
    have hq : q ≤ z := hf q List.mem_cons_self
    by_cases hc : T < a * q
    · refine ⟨[q], l, rfl, ?_, ?_⟩
      · simpa using hc
      · simpa using Nat.mul_le_mul ha hq
    · have haq : a * q ≤ T := Nat.le_of_not_gt hc
      have hnext : T < (a * q) * l.prod := by
        simpa only [List.prod_cons, Nat.mul_assoc] using hcross
      obtain ⟨l₁, l₂, hh, hlt, hle⟩ := ih (a * q) haq
        (fun r hr => hf r (List.mem_cons_of_mem _ hr)) hnext
      refine ⟨q :: l₁, l₂, ?_, ?_, ?_⟩
      · rw [hh]; rfl
      · simpa only [List.prod_cons, Nat.mul_assoc] using hlt
      · simpa only [List.prod_cons, Nat.mul_assoc] using hle

theorem band_divisor (l : List ℕ) (T z : ℕ) (hT : 1 ≤ T)
    (hf : ∀ q ∈ l, q ≤ z) (hcross : T < l.prod) :
    ∃ d, d ∣ l.prod ∧ T < d ∧ d ≤ T * z := by
  obtain ⟨l₁, l₂, he, hlt, hle⟩ := crossing_prefix l 1 T z hT hf (by simpa using hcross)
  refine ⟨l₁.prod, ?_, by simpa using hlt, by simpa using hle⟩
  rw [he, List.prod_append]
  exact dvd_mul_right _ _

/-- Select the first successful cutoff in a finite list of cutoffs. Every
earlier stage fails, in particular the immediate predecessor when it exists. -/
theorem first_cutoff (s : ℕ → ℕ) (J T : ℕ) (h : s J ≤ T) :
    ∃ j ≤ J, s j ≤ T ∧ ∀ i < j, T < s i := by
  have hex : ∃ j, s j ≤ T := ⟨J, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex,
    fun i hi => Nat.lt_of_not_ge (Nat.find_min hex hi)⟩


/-- Full part of the modulus supported on primes at most `z`.  Repetitions
in the prime-factor list retain the exact prime-power multiplicities. -/
def smoothPart (n z : ℕ) : ℕ :=
  (n.primeFactorsList.filter (fun p => p ≤ z)).prod

/-- Complementary part of the modulus, supported on primes above `z`. -/
def roughPart (n z : ℕ) : ℕ :=
  (n.primeFactorsList.filter (fun p => z < p)).prod

/-- Portion in the band `(z,Z]`, including every copy of each selected prime. -/
def bandPart (n z Z : ℕ) : ℕ :=
  (n.primeFactorsList.filter (fun p => z < p ∧ p ≤ Z)).prod

theorem bandPart_mul_smoothPart {n z Z : ℕ} (h : z ≤ Z) :
    smoothPart n z * bandPart n z Z = smoothPart n Z := by
  unfold smoothPart bandPart
  generalize n.primeFactorsList = l
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases hs : p ≤ z
    · have hZ : p ≤ Z := hs.trans h
      have hb : ¬(z < p ∧ p ≤ Z) := fun h => (Nat.not_lt.mpr hs) h.1
      simp only [List.filter_cons, decide_eq_true_eq.mpr hs, decide_eq_true_eq.mpr hZ,
        decide_eq_false_iff_not.mpr hb, Bool.false_eq_true, ↓reduceIte, List.prod_cons,
        mul_assoc, ih]
    · by_cases hZ : p ≤ Z
      · simp only [List.filter_cons, decide_eq_false_iff_not.mpr hs, Bool.false_eq_true,
          ↓reduceIte, decide_eq_true_eq.mpr hZ, decide_eq_true_eq.mpr
            (show z < p ∧ p ≤ Z from ⟨by omega, hZ⟩), List.prod_cons]
        rw [mul_left_comm, ih]
      · have hb : ¬(z < p ∧ p ≤ Z) := fun h => hZ h.2
        simp only [List.filter_cons, decide_eq_false_iff_not.mpr hs,
          decide_eq_false_iff_not.mpr hZ, decide_eq_false_iff_not.mpr hb,
          Bool.false_eq_true, ↓reduceIte, ih]

theorem bandPart_dvd_roughPart (n z Z : ℕ) :
    bandPart n z Z ∣ roughPart n z := by
  unfold bandPart roughPart
  generalize n.primeFactorsList = l
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases hs : z < p
    · by_cases hZ : p ≤ Z
      · simpa [hs, hZ] using Nat.mul_dvd_mul_left p ih
      · simp only [List.filter_cons, hs, hZ, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, decide_true, List.prod_cons]
        exact ih.trans (dvd_mul_left _ _)
    · simpa [hs] using ih

/-- The key cutoff dichotomy: if the smooth part is small at the new cutoff
but too large at the previous one, a divisor in the intervening prime band
can be selected without discarding prime-power multiplicity. -/
theorem adaptive_band_case {n z Z T : ℕ} (hz : z ≤ Z) (hT : 1 ≤ T)
    (hnew : smoothPart n z ≤ T) (hold : T * T < smoothPart n Z) :
    ∃ d, d ∣ bandPart n z Z ∧ d ∣ roughPart n z ∧ T < d ∧ d ≤ T * Z := by
  have hband : T < bandPart n z Z := by
    by_contra! h
    have hh := Nat.mul_le_mul hnew h
    rw [bandPart_mul_smoothPart hz] at hh
    omega
  obtain ⟨d, hd, hdT, hdZ⟩ := band_divisor
    (n.primeFactorsList.filter (fun p => z < p ∧ p ≤ Z)) T Z hT
    (fun p hp => ((of_decide_eq_true (List.mem_filter.mp hp).2 : z < p ∧ p ≤ Z)).2) hband
  exact ⟨d, hd, hd.trans (bandPart_dvd_roughPart n z Z), hdT, hdZ⟩

/-- The rigidity behind the rank-deficient CRT tuples: a linear form
mapping a full grid of nonnegative digits containing zero back into the
digits is either zero or a coordinate projection. `d₀` and `M` are the
least positive and greatest digits. -/
theorem full_grid_projection_or_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Finset ℝ) (d₀ M : ℝ) (h0 : 0 ∈ D) (hd : d₀ ∈ D) (hM : M ∈ D)
    (hdpos : 0 < d₀) (hmin : ∀ d ∈ D, d = 0 ∨ d₀ ≤ d)
    (hmax : ∀ d ∈ D, d ≤ M)
    (A : ι → ℝ) (hA : ∀ x : ι → ℝ, (∀ i, x i ∈ D) → (∑ i, A i * x i) ∈ D) :
    (∀ i, A i = 0) ∨ ∃ i, A i = 1 ∧ ∀ j, j ≠ i → A j = 0 := by
  have hcoef : ∀ i, A i = 0 ∨ 1 ≤ A i := by
    intro i
    have hv : A i * d₀ ∈ D := by
      simpa only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using
        hA (fun j => if j = i then d₀ else 0) (fun j => by
          by_cases h : j = i <;> simp [h, hd, h0])
    rcases hmin _ hv with hw | hw
    · exact Or.inl ((mul_eq_zero.mp hw).resolve_right hdpos.ne')
    · right
      exact (le_mul_iff_one_le_left hdpos).mp hw
  have hnon : ∀ i, 0 ≤ A i := by
    intro i
    rcases hcoef i with hi | hi
    · rw [hi]
    · linarith
  have hMpos : 0 < M := hdpos.trans_le (hmax _ hd)
  have hsum : (∑ i, A i) ≤ 1 := by
    have hv := hmax _ (hA (fun _ => M) (fun _ => hM))
    rw [← Finset.sum_mul] at hv
    exact (mul_le_iff_le_one_left hMpos).mp hv
  by_cases hzero : ∀ i, A i = 0
  · exact Or.inl hzero
  · push_neg at hzero
    obtain ⟨i, hi⟩ := hzero
    have h₁ := (hcoef i).resolve_left hi
    have h₂ : A i ≤ 1 :=
      (Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i)).trans hsum
    have hEq := le_antisymm h₂ h₁
    refine Or.inr ⟨i, hEq, ?_⟩
    intro j hj
    have hij : i ≠ j := Ne.symm hj
    have hp : ∑ x ∈ ({i, j} : Finset ι), A x ≤ ∑ x, A x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hnon x)
    rw [Finset.sum_pair hij, hEq] at hp
    have hnj := hnon j
    linarith

/-- Numerical domination needed to sum the adaptive cutoff shells. -/
theorem shell_majorant {a c : ℝ} (ha : a ≤ 1) (hc : 0 < c) (j : ℕ) :
    ((2 : ℝ) ^ j) ^ a * Real.exp (-c * (2 : ℝ) ^ j) ≤
      (2 / c) * Real.exp (-c / 2) ^ j := by
  let z : ℝ := (2 : ℝ) ^ j
  have hz : 1 ≤ z := one_le_pow₀ (by norm_num)
  have jle : (j : ℝ) ≤ z := by
    dsimp [z]
    exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  have hza : z ^ a ≤ z := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hz ha
  have hc2 : 0 < c / 2 := by positivity
  have hexp : (c / 2) * z ≤ Real.exp ((c / 2) * z) := by
    linarith [Real.add_one_le_exp ((c / 2) * z)]
  have hzexp : z ≤ (2 / c) * Real.exp ((c / 2) * z) := by
    have := (le_div_iff₀ hc2).2 (show z * (c / 2) ≤ Real.exp ((c / 2) * z) by
      simpa only [mul_comm] using hexp)
    calc
      z ≤ Real.exp ((c / 2) * z) / (c / 2) := this
      _ = (2 / c) * Real.exp ((c / 2) * z) := by ring
  have hdecay : Real.exp (-(c / 2) * z) ≤ Real.exp (-(c / 2) * (j : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left jle (by linarith))
  change z ^ a * Real.exp (-c * z) ≤ _
  calc
    _ ≤ z * Real.exp (-c * z) := mul_le_mul_of_nonneg_right hza (by positivity)
    _ ≤ ((2 / c) * Real.exp ((c / 2) * z)) * Real.exp (-c * z) :=
      mul_le_mul_of_nonneg_right hzexp (by positivity)
    _ = (2 / c) * Real.exp (-(c / 2) * z) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (2 / c) * Real.exp (-(c / 2) * (j : ℝ)) :=
      mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = (2 / c) * Real.exp (-c / 2) ^ j := by
      rw [← Real.exp_nat_mul]
      congr 2
      ring

theorem shell_sum_bounded {a c : ℝ} (ha : a ≤ 1) (hc : 0 < c) (J : ℕ) :
    (∑ j ∈ Finset.range J, ((2 : ℝ) ^ j) ^ a * Real.exp (-c * (2 : ℝ) ^ j)) ≤
      (2 / c) * (1 - Real.exp (-c / 2))⁻¹ := by
  let r := Real.exp (-c / 2)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum :
      ∑ j ∈ Finset.range J, r ^ j ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range J)
      (fun j _ => pow_nonneg hr0 j)
  calc
    _ ≤ ∑ j ∈ Finset.range J, (2 / c) * r ^ j :=
      Finset.sum_le_sum (fun j _ => shell_majorant ha hc j)
    _ = (2 / c) * (∑ j ∈ Finset.range J, r ^ j) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Exponent in the matched-order scale. -/
def a (k : ℕ) : ℝ := 1 - (k : ℝ)⁻¹

def scale (k X : ℕ) : ℝ :=
  (X : ℝ) ^ (2 : ℕ) / Real.log (X : ℝ) ^ a k

/-- Exact formal target of the manuscript, not an assumed axiom or a proved
Lean result in this file. -/
def SharpOrder (k : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ X : ℕ in atTop, c * scale k X ≤ sumT k X ∧ sumT k X ≤ C * scale k X

def SharpOrderTarget : Prop := ∀ k : ℕ, 2 ≤ k → SharpOrder k

/-- Conditional reduction of the upper bound to quantitative shell estimates.
The shell estimates themselves require the uniform CRT mean and the sieve. -/
theorem upper_bound_of_shell_estimates (k : ℕ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ᶠ X : ℕ in atTop, ∃ (J : ℕ) (B : ℕ → ℝ),
      sumT k X = ∑ j ∈ Finset.range J, B j ∧
      ∀ j ∈ Finset.range J, B j ≤ (C * scale k X) *
        (((2 : ℝ) ^ j) ^ a k * Real.exp (-c * (2 : ℝ) ^ j))) :
    ∃ D : ℝ, ∀ᶠ X : ℕ in atTop, sumT k X ≤ D * scale k X := by
  let t := (2 / c) * (1 - Real.exp (-c / 2))⁻¹
  refine ⟨C * t, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with X hX h2
  obtain ⟨J, B, hsum, hB⟩ := hX
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hs : 0 ≤ scale k X := by
    dsimp [scale]
    exact div_nonneg (by positivity) (Real.rpow_nonneg hlog.le _)
  have ha : a k ≤ 1 := by
    unfold a
    have hnon : 0 ≤ (k : ℝ)⁻¹ := by positivity
    linarith
  rw [hsum]
  calc
    _ ≤ ∑ j ∈ Finset.range J, (C * scale k X) *
        (((2 : ℝ) ^ j) ^ a k * Real.exp (-c * (2 : ℝ) ^ j)) := Finset.sum_le_sum hB
    _ = (C * scale k X) *
        (∑ j ∈ Finset.range J, ((2 : ℝ) ^ j) ^ a k * Real.exp (-c * (2 : ℝ) ^ j)) :=
      (Finset.mul_sum ..).symm
    _ ≤ (C * scale k X) * t :=
      mul_le_mul_of_nonneg_left (shell_sum_bounded ha hc J) (mul_nonneg hC hs)
    _ = C * t * scale k X := by ring

def firstQuestion : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ X : ℕ in atTop, sumT 2 X ≤ C * ((X : ℝ) ^ (2 : ℕ) / Real.log (X : ℝ) ^ c)

open scoped Asymptotics in
def secondQuestion : Prop :=
  ∀ k : ℕ, 2 ≤ k → sumT (k + 1) =o[atTop] sumT k

theorem first_of_sharp_order (h : SharpOrder 2) : firstQuestion := by
  obtain ⟨_, C, _, hC, h⟩ := h
  refine ⟨1 / 2, C, by norm_num, hC, ?_⟩
  have ha : a 2 = 1 / 2 := by norm_num [a]
  simpa only [scale, ha] using h.mono (fun _ hx => hx.2)

/-- Given the sharp lower bound, no exponent strictly larger than one-half
can satisfy the first question. -/
theorem optimal_exponent_of_sharp_order (h : SharpOrder 2) {b : ℝ}
    (hb : 1 / 2 < b) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      sumT 2 X ≤ C * ((X : ℝ) ^ (2 : ℕ) / Real.log (X : ℝ) ^ b) := by
  rintro ⟨C, hC, hUpper⟩
  obtain ⟨c, _, hc, _, hLower⟩ := h
  let d : ℝ := b - 1 / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ (-d)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hd).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsmall : ∀ᶠ X : ℕ in atTop, Real.log (X : ℝ) ^ (-d) < c / C :=
    ht.eventually (gt_mem_nhds (by positivity))
  have himpossible : ∀ᶠ X : ℕ in atTop, False := by
    filter_upwards [hUpper, hLower, hsmall, eventually_ge_atTop (2 : ℕ)] with X hu hl hs hX
    have hp : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have ha : a 2 = 1 / 2 := by norm_num [a]
    have hscale : 0 < scale 2 X := by
      unfold scale
      exact div_pos (pow_pos (by exact_mod_cast (by omega : 0 < X)) _) (Real.rpow_pos_of_pos hp _)
    have heq : (X : ℝ) ^ (2 : ℕ) / Real.log (X : ℝ) ^ b =
        Real.log (X : ℝ) ^ (-d) * scale 2 X := by
      have hAdd : -d + -(1 / 2 : ℝ) = -b := by dsimp [d]; ring
      simp only [scale, ha, div_eq_mul_inv, ← Real.rpow_neg hp.le]
      rw [mul_left_comm, ← Real.rpow_add hp]
      congr 2
      simpa only [div_eq_mul_inv] using hAdd.symm
    have hmult : C * Real.log (X : ℝ) ^ (-d) < c := by
      simpa only [mul_comm] using (lt_div_iff₀ hC).mp hs
    rw [heq, ← mul_assoc] at hu
    exact (not_lt_of_ge (hl.1.trans hu)) (mul_lt_mul_of_pos_right hmult hscale)
  obtain ⟨X, hX⟩ := eventually_atTop.mp himpossible
  exact hX X le_rfl

theorem exponent_gap {k : ℕ} (hk : 0 < k) :
    a (k + 1) - a k = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
  have hn : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold a
  push_cast
  field_simp [hn, hn1]
  ring

theorem scale_factor {k X : ℕ} (hX : 1 < X) :
    scale (k + 1) X = Real.log (X : ℝ) ^ (-(a (k + 1) - a k)) * scale k X := by
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hh : -(a (k + 1) - a k) + -a k = -a (k + 1) := by ring
  unfold scale
  simp only [div_eq_mul_inv, ← Real.rpow_neg hl.le]
  rw [mul_left_comm, ← Real.rpow_add hl, hh]

open scoped Asymptotics in
theorem littleO_of_sharp_order {k : ℕ} (hk : 0 < k)
    (h : SharpOrder k) (hnext : SharpOrder (k + 1)) :
    sumT (k + 1) =o[atTop] sumT k := by
  obtain ⟨c, _, hc, _, hl⟩ := h
  obtain ⟨_, C, _, hC, hu⟩ := hnext
  let d := a (k + 1) - a k
  have hd : 0 < d := by
    dsimp [d]
    rw [exponent_gap hk]
    positivity
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ (-d)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hd).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine Asymptotics.isLittleO_iff.mpr (fun ε hε => ?_)
  have hf : ∀ᶠ X : ℕ in atTop, Real.log (X : ℝ) ^ (-d) < ε * c / C :=
    ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hl, hu, hf, eventually_ge_atTop (2 : ℕ)] with X hX hkX hfX h2
  rw [Real.norm_of_nonneg (sumT_nonneg (k + 1) X), Real.norm_of_nonneg (sumT_nonneg k X)]
  have hs : 0 ≤ scale k X := by
    have hp : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    exact div_nonneg (by positivity) (Real.rpow_nonneg hp.le _)
  have hmul : C * Real.log (X : ℝ) ^ (-d) ≤ ε * c := by
    exact le_of_lt (by simpa only [mul_comm] using (lt_div_iff₀ hC).mp hfX)
  calc
    _ ≤ C * scale (k + 1) X := hkX.2
    _ = (C * Real.log (X : ℝ) ^ (-d)) * scale k X := by
      rw [scale_factor (by omega), mul_assoc]
    _ ≤ (ε * c) * scale k X := mul_le_mul_of_nonneg_right hmul hs
    _ ≤ ε * sumT k X := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hX.1 hε.le

theorem qualitative_of_sharp_order (h : SharpOrderTarget) : firstQuestion ∧ secondQuestion := by
  refine ⟨first_of_sharp_order (h 2 le_rfl), ?_⟩
  intro k hk
  exact littleO_of_sharp_order (by omega) (h k hk) (h (k + 1) (by omega))

#print axioms prime_power_assignment
#print axioms t_prime_power
#print axioms crt_positive_start
#print axioms band_divisor
#print axioms adaptive_band_case
#print axioms full_grid_projection_or_zero
#print axioms upper_bound_of_shell_estimates
#print axioms qualitative_of_sharp_order
#print axioms optimal_exponent_of_sharp_order

end
end Erdos394

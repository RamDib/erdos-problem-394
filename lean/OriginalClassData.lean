import OriginalGrouped

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.CRTFourthMoment

variable {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq J]

omit [Fintype J] in
/-- The cardinality of the set of distinct prime divisors of a selected
group modulus is exactly the number of columns in that group. -/
theorem primeFactors_card_fiberModulus (g : I → Option J) (p e : I → ℕ)
    (hp : ∀ i, (p i).Prime) (he : ∀ i, 0 < e i)
    (hcop : Pairwise (fun i j => (p i ^ e i).Coprime (p j ^ e j))) (j : J) :
    (fiberModulus g (fun i => p i ^ e i) j).primeFactors.card =
      Fintype.card (groupFiber g (some j)) := by
  classical
  let B := groupFiber g (some j)
  let Q := fiberModulus g (fun i => p i ^ e i) j
  have hQ : 0 < Q := prod_pos fun i _ => pow_pos (hp i.val).pos _
  have hinj : Function.Injective (fun i : B => p i.val) := by
    intro i i' heq
    by_contra hi
    have hn : i.val ≠ i'.val := fun h => hi (Subtype.ext h)
    have h1 := dvd_pow_self (p i.val) (he i.val).ne'
    have h2 := dvd_pow_self (p i'.val) (he i'.val).ne'
    have hh : p i.val ∣ p i'.val ^ e i'.val := by
      change p i.val = p i'.val at heq
      rw [heq]
      exact h2
    have hd := Nat.dvd_gcd h1 hh
    rw [(hcop hn).gcd_eq_one] at hd
    exact (hp i.val).not_dvd_one hd
  have hset : Q.primeFactors = univ.image (fun i : B => p i.val) := by
    ext t
    constructor
    · intro ht
      obtain ⟨htp,hd,_⟩ := Nat.mem_primeFactors.mp ht
      obtain ⟨i,hi,hdiv⟩ := (htp.prime.dvd_finset_prod_iff _).mp hd
      exact mem_image.mpr ⟨i,hi,((Nat.prime_dvd_prime_iff_eq htp (hp i.val)).mp
        (htp.prime.dvd_of_dvd_pow hdiv)).symm⟩
    · intro ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      apply Nat.mem_primeFactors.mpr
      refine ⟨hp i.val,?_,hQ.ne'⟩
      exact (dvd_pow_self _ (he i.val).ne').trans
        (dvd_prod_of_mem (fun i : B => p i.val ^ e i.val) hi)
  change Q.primeFactors.card = _
  rw [hset,card_image_of_injective _ hinj,card_univ]

omit [Fintype I] in
/-- Selection exactly recovers the fiber of every chosen column pattern. -/
theorem classifyColumn_eq_some_iff [Fintype K] [DecidableEq K]
    (a : K → I → ℕ) (S : Finset (K → ℕ)) (v : ↥S) (i : I) :
    classifyColumn a S i = some v ↔ (fun k => a k i) = v.val := by
  unfold classifyColumn
  split
  next h =>
    constructor
    · intro he
      exact congrArg Subtype.val (Option.some.inj he)
    · intro he
      exact congrArg some (Subtype.ext he)
  next h =>
    constructor
    · simp
    · intro he
      exact (h (he ▸ v.property)).elim

/-- The prime-divisor count used in the factorial coupling bound is the
actual frequency of the selected pattern in the original row matrix. -/
theorem primeFactors_card_classifiedModulus [Fintype K] [DecidableEq K]
    (a : K → I → ℕ) (S : Finset (K → ℕ)) (v : ↥S) (p e : I → ℕ)
    (hp : ∀ i, (p i).Prime) (he : ∀ i, 0 < e i)
    (hcop : Pairwise (fun i j => (p i ^ e i).Coprime (p j ^ e j))) :
    (fiberModulus (classifyColumn a S) (fun i => p i ^ e i) v).primeFactors.card =
      (univ.filter (fun i : I => (fun k => a k i) = v.val)).card := by
  classical
  rw [primeFactors_card_fiberModulus _ _ _ hp he hcop]
  let equiv : groupFiber (classifyColumn a S) (some v) ≃
      ↥(univ.filter (fun i : I => (fun k => a k i) = v.val)) :=
    Equiv.subtypeEquivRight (fun i => by simp only [mem_filter,mem_univ,true_and]; exact classifyColumn_eq_some_iff a S v i)
  exact (Fintype.card_congr equiv).trans (Fintype.card_coe _)

omit [Fintype I] in
/-- Two different complete rows stay different after encoding selected
patterns by their digits and outside columns by their original digits. -/
theorem grouped_digits_injective [Fintype K] [DecidableEq K]
    (a : K → I → ℕ) (S : Finset (K → ℕ)) (ha : Function.Injective a) :
    Function.Injective (fun k =>
      ((fun v : ↥S => v.val k), (fun i : groupFiber (classifyColumn a S) none => a k i.val))) := by
  intro k k' he
  apply ha
  funext i
  cases h : classifyColumn a S i with
  | none => exact congrFun (congrArg Prod.snd he) ⟨i,h⟩
  | some v =>
    have heq := (classifyColumn_eq_some_iff a S v i).mp h
    exact (congrFun heq k).trans ((congrFun (congrArg Prod.fst he) v).trans (congrFun heq k').symm)

omit [Fintype I] in
/-- Complete nonzero rows stay nonzero under the same encoding. -/
theorem grouped_digits_nonzero [Fintype K] [DecidableEq K]
    (a : K → I → ℕ) (S : Finset (K → ℕ)) (k : K) (ha : a k ≠ 0) :
    ((fun v : ↥S => v.val k), (fun i : groupFiber (classifyColumn a S) none => a k i.val)) ≠ (0,0) := by
  intro he
  apply ha
  funext i
  cases h : classifyColumn a S i with
  | none => exact congrFun (congrArg Prod.snd he) ⟨i,h⟩
  | some v =>
    have heq := (classifyColumn_eq_some_iff a S v i).mp h
    exact (congrFun heq k).trans (congrFun (congrArg Prod.fst he) v)


/-- Uniform geometric error at any prescribed base b. The cutoff n may be
fixed independently of the number m of columns or the prime powers. -/
theorem phase_error_geometric (Q m d n : ℕ) {b : ℝ} (hb : 1 ≤ b) (hQ : 0 < Q)
    (hfreq : m ≤ d * Q.primeFactors.card) (hcut : 2 * b^d ≤ (n : ℝ) + 1) :
    unitPhaseError Q * b^m ≤ (2 * ((2 : ℝ)^n + 1)) * b^(d*n) := by
  let t := Q.primeFactors.card
  have hb0 := zero_le_one.trans hb
  have herr : 0 ≤ unitPhaseError Q := by unfold unitPhaseError; positivity
  have hmono : unitPhaseError Q * b^m ≤ unitPhaseError Q * b^(d*t) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hfreq) herr
  apply hmono.trans
  by_cases htn : n ≤ t
  · let c := 2 / ((n : ℝ) + 1)
    have hfrac : c * b^d ≤ 1 := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      exact hcut
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have he := unitPhaseError_le_factorial_tail Q n hQ htn
    have ht : d*t = d*n + d*(t-n) := by rw [← Nat.mul_add,Nat.add_sub_of_le htn]
    have hfac : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hA : 2*(2 : ℝ)^n / (n.factorial : ℝ) ≤ 2*((2 : ℝ)^n+1) := by
      apply (div_le_self (by positivity) hfac).trans
      linarith
    calc
      _ ≤ ((2*(2 : ℝ)^n / (n.factorial : ℝ)) * c^(t-n)) * b^(d*t) :=
        mul_le_mul_of_nonneg_right he (pow_nonneg hb0 _)
      _ = (2*(2 : ℝ)^n / (n.factorial : ℝ)) * b^(d*n) * (c*b^d)^(t-n) := by
        rw [ht,pow_add,pow_mul,mul_pow]; ring
      _ ≤ (2*(2 : ℝ)^n / (n.factorial : ℝ)) * b^(d*n) :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ (mul_nonneg hc (pow_nonneg hb0 _)) hfrac)
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (pow_nonneg hb0 _)
  · have htn' : t ≤ n := by omega
    have he := unitPhaseError_le_factorial Q hQ
    have hfac : 1 ≤ (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
    have hsmall : unitPhaseError Q ≤ 2*((2 : ℝ)^n+1) := by
      apply he.trans
      apply (div_le_self (by positivity) hfac).trans
      have hp := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) htn'
      change (2 : ℝ)^t+1 ≤ _
      linarith [pow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) n]
    exact mul_le_mul hsmall (pow_le_pow_right₀ hb (Nat.mul_le_mul_left _ htn')) (pow_nonneg hb0 _)
      (by positivity)


/-- For any prescribed integer base, the constant is chosen before the
modulus Q and the original dimension m. This is sufficient even after
summing all tuples and integrating the fourth-moment tail. -/
theorem phase_error_uniform_geometric (d b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q m : ℕ, 0 < Q → m ≤ d * Q.primeFactors.card →
      unitPhaseError Q ≤ C / (b : ℝ)^m := by
  let n := 2 * b^d
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hb0 : 0 < (b : ℝ) := by linarith
  have hcut : 2 * (b : ℝ)^d ≤ (n : ℝ) + 1 := by dsimp [n]; push_cast; linarith
  refine ⟨(2*((2 : ℝ)^n+1))*(b : ℝ)^(d*n), by positivity,?_⟩
  intro Q m hQ hf
  apply (le_div_iff₀ (pow_pos hb0 m)).2
  exact phase_error_geometric Q m d n hb' hQ hf hcut

end Erdos394.CRTFourthMoment
#print axioms Erdos394.CRTFourthMoment.primeFactors_card_fiberModulus
#print axioms Erdos394.CRTFourthMoment.classifyColumn_eq_some_iff
#print axioms Erdos394.CRTFourthMoment.primeFactors_card_classifiedModulus
#print axioms Erdos394.CRTFourthMoment.grouped_digits_injective
#print axioms Erdos394.CRTFourthMoment.grouped_digits_nonzero
#print axioms Erdos394.CRTFourthMoment.phase_error_geometric
#print axioms Erdos394.CRTFourthMoment.phase_error_uniform_geometric

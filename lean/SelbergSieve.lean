import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Finite algebra for the Selberg upper-bound sieve

The diagonalization holds on any finite divisor-closed support of positive naturals.
For the squarefree support `cutoffDivisors P z`, the explicit Möbius weights
achieve the minimum and give the finite counting bound `cutoff_count_le`.
That bound takes the uniform error for the pair counts as a hypothesis.
-/

open Finset
open scoped BigOperators

namespace Erdos394.Selberg

noncomputable section

/-- The sum of the normalized weights over multiples of l in the support. -/
def divisorTransform (D : Finset ℕ) (weights : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ d ∈ D.filter (fun d => l ∣ d), weights d / d

/-- Diagonalization of the least-common-multiple kernel. -/
theorem diagonalize (D : Finset ℕ) (weights : ℕ → ℝ)
    (positive : ∀ d ∈ D, 0 < d)
    (closed : ∀ {l d : ℕ}, d ∈ D → l ∣ d → l ∈ D) :
    (∑ d ∈ D, ∑ e ∈ D, weights d * weights e / (Nat.lcm d e : ℝ)) =
      ∑ l ∈ D, (Nat.totient l : ℝ) * divisorTransform D weights l ^ 2 := by
  classical
  have kernel (d e : ℕ) (hd : d ∈ D) (he : e ∈ D) :
      weights d * weights e / (Nat.lcm d e : ℝ) =
        (Nat.gcd d e : ℝ) * (weights d / d) * (weights e / e) := by
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (positive d hd).ne'
    have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (positive e he).ne'
    have hl0 : (Nat.lcm d e : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.lcm_pos (positive d hd) (positive e he)).ne'
    have hm : (Nat.gcd d e : ℝ) * (Nat.lcm d e : ℝ) = (d : ℝ) * e := by
      exact_mod_cast Nat.gcd_mul_lcm d e
    field_simp
    linear_combination -(weights d * weights e) * hm
  have divisors_eq (d e : ℕ) (hd : d ∈ D) :
      (Nat.gcd d e).divisors = D.filter (fun l => l ∣ d ∧ l ∣ e) := by
    ext l
    rw [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    have hg : Nat.gcd d e ≠ 0 := (Nat.gcd_pos_of_pos_left e (positive d hd)).ne'
    exact ⟨fun h => ⟨closed hd h.1.1, h.1⟩, fun h => ⟨h.2, hg⟩⟩
  let w (d : ℕ) : ℝ := weights d / d
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ l ∈ D,
        (Nat.totient l : ℝ) * (if l ∣ d then w d else 0) *
          (if l ∣ e then w e else 0) := by
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e he
      rw [kernel d e hd he]
      have hφ : (∑ l ∈ (Nat.gcd d e).divisors, (Nat.totient l : ℝ)) =
          (Nat.gcd d e : ℝ) := by exact_mod_cast Nat.sum_totient (Nat.gcd d e)
      rw [← hφ, divisors_eq d e hd, sum_mul, sum_mul, sum_filter]
      apply sum_congr rfl
      intro l _
      by_cases hld : l ∣ d <;> by_cases hle : l ∣ e <;> simp [hld, hle, w]
    _ = ∑ l ∈ D, ∑ d ∈ D, ∑ e ∈ D,
        (Nat.totient l : ℝ) * (if l ∣ d then w d else 0) *
          (if l ∣ e then w e else 0) := by
      conv_lhs =>
        enter [2, d]
        rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro l _
      simp only [divisorTransform, sum_filter, pow_two, mul_sum, sum_mul, w]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro e _
      ring

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta


private theorem sum_moebius_divisors (n : ℕ) :
    (∑ a ∈ n.divisors, (μ a : ℝ)) = if n = 1 then 1 else 0 := by
  have h : (∑ a ∈ n.divisors, μ a) = if n = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply (f := μ), ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  exact_mod_cast h

private theorem sum_moebius_interval (D : Finset ℕ)
    (closed : ∀ {a b : ℕ}, b ∈ D → a ∣ b → a ∈ D)
    {d l : ℕ} (hl : l ∈ D) (hl0 : l ≠ 0) (hdl : d ∣ l) :
    ∑ e ∈ D.filter (fun e => d ∣ e ∧ e ∣ l), (μ (l / e) : ℝ) =
      if d = l then 1 else 0 := by
  have hquot (e : ℕ) (hel : e ∣ l) : l / e ∣ l / d ↔ d ∣ e := by
    rw [Nat.dvd_div_iff_mul_dvd hdl, mul_comm d (l / e), ← Nat.dvd_div_iff_mul_dvd (Nat.div_dvd_of_dvd hel),
      Nat.div_div_self hel hl0]
  have hld0 : l / d ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hl0) hdl)
      (Nat.pos_of_dvd_of_pos hdl (Nat.pos_of_ne_zero hl0)))
  calc
    _ = ∑ a ∈ (l / d).divisors, (μ a : ℝ) := by
      refine sum_bij (fun e _ => l / e) ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨_, hde, hel⟩ := mem_filter.mp he
        exact Nat.mem_divisors.mpr ⟨(hquot e hel).mpr hde, hld0⟩
      · intro e he f hf hef
        have he' := (mem_filter.mp he).2.2
        have hf' := (mem_filter.mp hf).2.2
        change l / e = l / f at hef
        rw [← Nat.div_div_self he' hl0, hef, Nat.div_div_self hf' hl0]
      · intro a ha
        have ha' := (Nat.mem_divisors.mp ha).1
        have hal := ha'.trans (Nat.div_dvd_of_dvd hdl)
        have hdiv := Nat.div_dvd_of_dvd hal
        have hval := Nat.div_div_self hal hl0
        refine ⟨l / a, mem_filter.mpr ⟨closed hl hdiv, ?_, hdiv⟩, hval⟩
        exact (hquot _ hdiv).mp (hval.symm ▸ ha')
      · intro _ _
        rfl
    _ = _ := by
      have hone : l / d = 1 ↔ d = l := by
        constructor
        · intro hc
          have hm := Nat.div_mul_cancel hdl
          rwa [hc, one_mul] at hm
        · rintro rfl
          exact Nat.div_self (Nat.pos_of_ne_zero hl0)
      rw [sum_moebius_divisors, if_congr hone rfl rfl]

/-- Möbius inversion of the normalized weights over multiples. -/
def inverseWeights (D : Finset ℕ) (values : ℕ → ℝ) (d : ℕ) : ℝ :=
  d * ∑ l ∈ D.filter (fun l => d ∣ l), (μ (l / d) : ℝ) * values l

theorem divisorTransform_inverseWeights (D : Finset ℕ) (values : ℕ → ℝ)
    (positive : ∀ d ∈ D, 0 < d)
    (closed : ∀ {a b : ℕ}, b ∈ D → a ∣ b → a ∈ D)
    {d : ℕ} (hd : d ∈ D) :
    divisorTransform D (inverseWeights D values) d = values d := by
  classical
  unfold divisorTransform
  calc
    _ = ∑ e ∈ D, ∑ l ∈ D, if d ∣ e ∧ e ∣ l then (μ (l / e) : ℝ) * values l else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro e he
      by_cases hde : d ∣ e
      · have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (positive e he).ne'
        simp [hde, inverseWeights, mul_div_cancel_left₀ _ he0, sum_filter]
      · simp [hde]
    _ = ∑ l ∈ D, if d = l then values l else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro l hl
      by_cases hdl : d ∣ l
      · rw [← sum_filter, ← sum_mul, sum_moebius_interval D closed hl (positive l hl).ne' hdl]
        split_ifs <;> simp
      · have hneq : d ≠ l := fun h => hdl (h ▸ dvd_rfl)
        rw [if_neg hneq]
        exact sum_eq_zero (fun e _ => if_neg (fun h => hdl (h.1.trans h.2)))
    _ = values d := by
      simp [sum_ite_eq, hd]

/-- The sum G of the reciprocal totients on the support. -/
def normalizer (D : Finset ℕ) : ℝ :=
  ∑ l ∈ D, 1 / (Nat.totient l : ℝ)

theorem normalizer_pos (D : Finset ℕ) (h1 : 1 ∈ D)
    (positive : ∀ l ∈ D, 0 < l) : 0 < normalizer D := by
  unfold normalizer
  apply sum_pos
  · intro l hl
    exact one_div_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (positive l hl))
  · exact ⟨1, h1⟩

/-- Selberg's choice of diagonal coordinates when every support element is squarefree. -/
def optimalCoordinates (D : Finset ℕ) (l : ℕ) : ℝ :=
  (μ l : ℝ) / ((Nat.totient l : ℝ) * normalizer D)

/-- Explicit weights obtained by inverting the Selberg coordinates. -/
def optimalWeights (D : Finset ℕ) : ℕ → ℝ :=
  inverseWeights D (optimalCoordinates D)

theorem optimalWeights_one (D : Finset ℕ) (h1 : 1 ∈ D)
    (positive : ∀ l ∈ D, 0 < l)
    (squarefree : ∀ l ∈ D, Squarefree l) :
    optimalWeights D 1 = 1 := by
  have hG := (normalizer_pos D h1 positive).ne'
  have hfilter : D.filter (fun l => 1 ∣ l) = D := filter_true_of_mem (fun l _ => one_dvd l)
  simp only [optimalWeights, inverseWeights, Nat.cast_one, hfilter,
    Nat.div_one, one_mul, optimalCoordinates]
  calc
    _ = ∑ l ∈ D, (1 / (Nat.totient l : ℝ)) / normalizer D := by
      apply sum_congr rfl
      intro l hl
      have hφ : (Nat.totient l : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (positive l hl)).ne'
      have hμ : (μ l : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (squarefree l hl)
      field_simp
      nlinarith
    _ = 1 := by
      rw [← sum_div, ← normalizer, div_self hG]

theorem optimalWeights_quadratic (D : Finset ℕ) (h1 : 1 ∈ D)
    (positive : ∀ l ∈ D, 0 < l)
    (closed : ∀ {a b : ℕ}, b ∈ D → a ∣ b → a ∈ D)
    (squarefree : ∀ l ∈ D, Squarefree l) :
    (∑ d ∈ D, ∑ e ∈ D, optimalWeights D d * optimalWeights D e / (Nat.lcm d e : ℝ)) =
      1 / normalizer D := by
  have hG := (normalizer_pos D h1 positive).ne'
  rw [diagonalize D _ positive closed]
  calc
    _ = ∑ l ∈ D, (1 / (Nat.totient l : ℝ)) / normalizer D ^ 2 := by
      apply sum_congr rfl
      intro l hl
      rw [optimalWeights, divisorTransform_inverseWeights D _ positive closed hl, optimalCoordinates]
      have hφ : (Nat.totient l : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (positive l hl)).ne'
      have hμ : (μ l : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (squarefree l hl)
      rw [div_pow, hμ, mul_pow]
      field_simp
      ring
    _ = _ := by
      rw [← sum_div, ← normalizer]
      field_simp
      ring

/-- A normalized weight vector has quadratic energy at least the Selberg value. -/
theorem quadratic_ge (D : Finset ℕ) (weights : ℕ → ℝ) (h1 : weights 1 = 1)
    (hone : 1 ∈ D)
    (positive : ∀ l ∈ D, 0 < l)
    (closed : ∀ {a b : ℕ}, b ∈ D → a ∣ b → a ∈ D)
    (squarefree : ∀ l ∈ D, Squarefree l) :
    1 / normalizer D ≤
      ∑ d ∈ D, ∑ e ∈ D, weights d * weights e / (Nat.lcm d e : ℝ) := by
  have hlinear : (∑ l ∈ D, (μ l : ℝ) * divisorTransform D weights l) = 1 := by
    classical
    unfold divisorTransform
    simp only [mul_sum, sum_filter]
    simp_rw [mul_ite, mul_zero]
    rw [sum_comm]
    calc
      _ = ∑ d ∈ D, (∑ l ∈ d.divisors, (μ l : ℝ)) * (weights d / d) := by
        apply sum_congr rfl
        intro d hd
        have hD : D.filter (fun l => l ∣ d) = d.divisors := by
          ext l
          simp only [mem_filter, Nat.mem_divisors]
          exact ⟨fun hl => ⟨hl.2, (positive d hd).ne'⟩, fun hl => ⟨closed hd hl.1, hl.1⟩⟩
        rw [sum_mul, ← hD, sum_filter]
      _ = ∑ d ∈ D, if d = 1 then weights d / d else 0 := by
        apply sum_congr rfl
        intro d _
        rw [sum_moebius_divisors]
        split_ifs <;> simp
      _ = 1 := by simp [sum_ite_eq', hone, h1]
  have hpos (l : ℕ) (hl : l ∈ D) : 0 < (Nat.totient l : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (positive l hl)
  have hcs := sq_sum_div_le_sum_sq_div D
    (fun l => (μ l : ℝ) * divisorTransform D weights l)
    (g := fun l => 1 / (Nat.totient l : ℝ)) (fun l hl => one_div_pos.mpr (hpos l hl))
  rw [hlinear, one_pow, ← normalizer] at hcs
  rw [diagonalize D weights positive closed]
  refine hcs.trans_eq (sum_congr rfl ?_)
  intro l hl
  have hμ : (μ l : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (squarefree l hl)
  simp only [mul_pow, hμ, one_mul, one_div, div_inv_eq_mul, mul_comm]

/-- Pointwise bound for the weights, sufficient to bound the progression error. -/
theorem abs_optimalWeights_le (D : Finset ℕ) (h1 : 1 ∈ D)
    (positive : ∀ l ∈ D, 0 < l)
    (closed : ∀ {a b : ℕ}, b ∈ D → a ∣ b → a ∈ D)
    (squarefree : ∀ l ∈ D, Squarefree l)
    {d : ℕ} (hd : d ∈ D) : |optimalWeights D d| ≤ (d : ℝ) / Nat.totient d := by
  classical
  let multiples := D.filter (fun l => d ∣ l)
  have hG := normalizer_pos D h1 positive
  have hφ (l : ℕ) (hl : l ∈ D) : 0 < (Nat.totient l : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (positive l hl)
  have hsubset : multiples.image (fun l => l / d) ⊆ D := by
    intro a ha
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ha
    exact closed (mem_filter.mp hl).1 (Nat.div_dvd_of_dvd (mem_filter.mp hl).2)
  have hsum : (∑ l ∈ multiples, 1 / (Nat.totient (l / d) : ℝ)) ≤ normalizer D := by
    unfold normalizer
    calc
      _ = ∑ a ∈ multiples.image (fun l => l / d), 1 / (Nat.totient a : ℝ) := by
        symm
        apply sum_image
        intro a ha b hb hab
        calc
          a = a / d * d := (Nat.div_mul_cancel (mem_filter.mp ha).2).symm
          _ = b / d * d := by rw [hab]
          _ = b := Nat.div_mul_cancel (mem_filter.mp hb).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsubset (fun a _ _ => by positivity)
  have hterm (l : ℕ) (hl : l ∈ multiples) :
      |(μ (l / d) : ℝ) * optimalCoordinates D l| =
        (1 / (Nat.totient (l / d) : ℝ)) / ((Nat.totient d : ℝ) * normalizer D) := by
    obtain ⟨hlD, hdl⟩ := mem_filter.mp hl
    have hquot := Nat.div_dvd_of_dvd hdl
    have hqD := closed hlD hquot
    have hc : (l / d).Coprime d := by
      apply Nat.coprime_of_squarefree_mul
      rw [Nat.div_mul_cancel hdl]
      exact squarefree l hlD
    have hmul : (Nat.totient l : ℝ) = (Nat.totient (l / d) : ℝ) * Nat.totient d := by
      exact_mod_cast (Nat.div_mul_cancel hdl ▸ Nat.totient_mul hc)
    have habs (a : ℕ) (ha : a ∈ D) : |(μ a : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (squarefree a ha)
    rw [optimalCoordinates, abs_mul, abs_div, habs _ hqD, habs _ hlD, one_mul,
      abs_of_pos (mul_pos (hφ l hlD) hG), hmul]
    field_simp [(hφ d hd).ne', (hφ _ hqD).ne', hG.ne']
    ring
  change |(d : ℝ) * ∑ l ∈ multiples, (μ (l / d) : ℝ) * optimalCoordinates D l| ≤ _
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  calc
    _ ≤ (d : ℝ) * ∑ l ∈ multiples, |(μ (l / d) : ℝ) * optimalCoordinates D l| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg d)
    _ = (d : ℝ) * (∑ l ∈ multiples, 1 / (Nat.totient (l / d) : ℝ)) /
        ((Nat.totient d : ℝ) * normalizer D) := by
      rw [mul_div_assoc, sum_div]
      exact congrArg ((d : ℝ) * ·) (sum_congr rfl hterm)
    _ ≤ (d : ℝ) * normalizer D / ((Nat.totient d : ℝ) * normalizer D) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg d))
        (mul_pos (hφ d hd) hG).le
    _ = _ := by
      field_simp [(hφ d hd).ne', hG.ne']
      ring

/-- The divisor support in the manuscript, truncated at z. -/
def cutoffDivisors (P z : ℕ) : Finset ℕ :=
  P.divisors.filter (fun d => d ≤ z)

theorem one_mem_cutoffDivisors {P z : ℕ} (hP : P ≠ 0) (hz : 1 ≤ z) :
    1 ∈ cutoffDivisors P z :=
  mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hP, hz⟩

theorem positive_of_mem_cutoffDivisors {P z d : ℕ} (hd : d ∈ cutoffDivisors P z) :
    0 < d :=
  Nat.pos_of_mem_divisors (mem_filter.mp hd).1

theorem divisor_mem_cutoffDivisors {P z d l : ℕ}
    (hd : d ∈ cutoffDivisors P z) (hl : l ∣ d) : l ∈ cutoffDivisors P z := by
  obtain ⟨hdP, hdz⟩ := mem_filter.mp hd
  obtain ⟨hdP, hP⟩ := Nat.mem_divisors.mp hdP
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hl.trans hdP, hP⟩,
    (Nat.le_of_dvd (positive_of_mem_cutoffDivisors hd) hl).trans hdz⟩

theorem squarefree_of_mem_cutoffDivisors {P z l : ℕ} (hP : Squarefree P)
    (hl : l ∈ cutoffDivisors P z) : Squarefree l :=
  hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1)

/-- The squared total absolute mass of the manuscript weights is at most z⁴. -/
theorem cutoff_quadratic_error {P z : ℕ} (hP : Squarefree P) (hz : 1 ≤ z) :
    (∑ d ∈ cutoffDivisors P z, |optimalWeights (cutoffDivisors P z) d|) ^ 2 ≤
      (z : ℝ) ^ 4 := by
  let D := cutoffDivisors P z
  have hcard : D.card ≤ z := by
    calc
      D.card ≤ (Icc 1 z).card := by
        apply card_le_card
        intro d hd
        exact mem_Icc.mpr ⟨positive_of_mem_cutoffDivisors hd, (mem_filter.mp hd).2⟩
      _ = z := by simp
  have hsum : (∑ d ∈ D, |optimalWeights D d|) ≤ (z : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _d ∈ D, (z : ℝ) := by
        apply sum_le_sum
        intro d hd
        have hφ : (1 : ℝ) ≤ Nat.totient d := by
          exact_mod_cast Nat.totient_pos.mpr (positive_of_mem_cutoffDivisors hd)
        exact (abs_optimalWeights_le D (one_mem_cutoffDivisors hP.ne_zero hz)
          (fun _ => positive_of_mem_cutoffDivisors) (fun hd hl => divisor_mem_cutoffDivisors hd hl)
          (fun _ => squarefree_of_mem_cutoffDivisors hP) hd).trans
            ((div_le_self (Nat.cast_nonneg d) hφ).trans (by exact_mod_cast (mem_filter.mp hd).2))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, pow_two]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg z)
  calc
    _ ≤ ((z : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) hsum _
    _ = _ := by ring

/-- Finite Selberg bound from a uniform, absolute unit error for the pair counts.
The hypotheses are the arithmetic-progression counting input to the sieve. -/
theorem cutoff_count_le {P z : ℕ} (hP : Squarefree P) (hz : 1 ≤ z)
    (candidates sifted : Finset ℕ) (hsub : sifted ⊆ candidates) (mainScale : ℝ)
    (survives : ∀ v ∈ sifted, ∀ d ∈ cutoffDivisors P z, d ∣ v → d = 1)
    (pairError : ∀ d ∈ cutoffDivisors P z, ∀ e ∈ cutoffDivisors P z,
      |((candidates.filter (fun v => Nat.lcm d e ∣ v)).card : ℝ) -
        mainScale / (Nat.lcm d e : ℝ)| ≤ 1) :
    (sifted.card : ℝ) ≤ mainScale / normalizer (cutoffDivisors P z) + (z : ℝ) ^ 4 := by
  classical
  let D := cutoffDivisors P z
  let weights := optimalWeights D
  let contribution (v d : ℕ) : ℝ := if d ∣ v then weights d else 0
  have h1 : 1 ∈ D := one_mem_cutoffDivisors hP.ne_zero hz
  have hweight : weights 1 = 1 :=
    optimalWeights_one D h1 (fun _ => positive_of_mem_cutoffDivisors)
      (fun _ => squarefree_of_mem_cutoffDivisors hP)
  have hsurvive (v : ℕ) (hv : v ∈ sifted) :
      (∑ d ∈ D, contribution v d) = 1 := by
    calc
      _ = ∑ d ∈ D, if d = 1 then weights d else 0 := by
        apply sum_congr rfl
        intro d hd
        by_cases hd1 : d = 1
        · simp [contribution, hd1]
        · have hnd : ¬d ∣ v := fun h => hd1 (survives v hv d hd h)
          simp [contribution, hnd, hd1]
      _ = 1 := by simp [sum_ite_eq', h1, hweight]
  calc
    (sifted.card : ℝ) = ∑ v ∈ sifted, (∑ d ∈ D, contribution v d) ^ 2 := by
      symm
      calc
        _ = ∑ _v ∈ sifted, (1 : ℝ) := sum_congr rfl (fun v hv => by rw [hsurvive v hv, one_pow])
        _ = _ := by simp
    _ ≤ ∑ v ∈ candidates, (∑ d ∈ D, contribution v d) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ = ∑ d ∈ D, ∑ e ∈ D,
        weights d * weights e * ((candidates.filter (fun v => Nat.lcm d e ∣ v)).card : ℝ) := by
      simp only [pow_two, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      have hfilter : (∑ v ∈ candidates, contribution v e * contribution v d) =
          ∑ v ∈ candidates.filter (fun v => Nat.lcm d e ∣ v), weights d * weights e := by
        rw [sum_filter]
        apply sum_congr rfl
        intro v _
        by_cases hd : d ∣ v <;> by_cases he : e ∣ v <;>
          simp [contribution, Nat.lcm_dvd_iff, hd, he, mul_comm]
      rw [hfilter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ D, ∑ e ∈ D,
        (mainScale * (weights d * weights e / (Nat.lcm d e : ℝ)) +
          |weights d| * |weights e|) := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro e he
      let count : ℝ := (candidates.filter (fun v => Nat.lcm d e ∣ v)).card
      let denominator : ℝ := Nat.lcm d e
      have hle : weights d * weights e * (count - mainScale / denominator) ≤
          |weights d| * |weights e| := by
        calc
          _ ≤ |weights d * weights e * (count - mainScale / denominator)| := le_abs_self _
          _ = |weights d * weights e| * |count - mainScale / denominator| := abs_mul _ _
          _ ≤ |weights d * weights e| := by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (pairError d hd e he) (abs_nonneg (weights d * weights e))
          _ = _ := abs_mul _ _
      calc
        weights d * weights e * count =
          mainScale * (weights d * weights e / denominator) +
            weights d * weights e * (count - mainScale / denominator) := by ring
        _ ≤ _ := add_le_add_left hle _
    _ = mainScale / normalizer D + (∑ d ∈ D, |weights d|) ^ 2 := by
      have hmain : mainScale * (∑ d ∈ D, ∑ e ∈ D,
          weights d * weights e / (Nat.lcm d e : ℝ)) =
          ∑ d ∈ D, ∑ e ∈ D, mainScale * (weights d * weights e / (Nat.lcm d e : ℝ)) := by
        simp only [mul_sum]
      have hmass : (∑ d ∈ D, |weights d|) ^ 2 = ∑ d ∈ D, ∑ e ∈ D, |weights d| * |weights e| := by
        rw [pow_two, sum_mul]
        simp only [mul_sum]
      simp only [sum_add_distrib]
      rw [← hmain, ← hmass]
      rw [show (∑ d ∈ D, ∑ e ∈ D, weights d * weights e / (Nat.lcm d e : ℝ)) =
          1 / normalizer D from
        optimalWeights_quadratic D h1 (fun _ => positive_of_mem_cutoffDivisors)
          (fun hd hl => divisor_mem_cutoffDivisors hd hl) (fun _ => squarefree_of_mem_cutoffDivisors hP)]
      ring
    _ ≤ _ := add_le_add_left (cutoff_quadratic_error hP hz) _

end
end Erdos394.Selberg

#print axioms Erdos394.Selberg.diagonalize
#print axioms Erdos394.Selberg.divisorTransform_inverseWeights
#print axioms Erdos394.Selberg.optimalWeights_one
#print axioms Erdos394.Selberg.optimalWeights_quadratic
#print axioms Erdos394.Selberg.quadratic_ge
#print axioms Erdos394.Selberg.abs_optimalWeights_le
#print axioms Erdos394.Selberg.cutoff_quadratic_error
#print axioms Erdos394.Selberg.cutoff_count_le

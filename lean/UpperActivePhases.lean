import UpperTwistBridge

open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos394.UpperShell
open Erdos394.CRTFourthMoment
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Positive representative in (0,1], taking the value 1 at zero. -/
def positiveLift (x : UnitAddCircle) : ℝ := (AddCircle.equivIoc (1:ℝ) 0 x).val

def digitPhase (q : I → ℕ) (u : ∀ i, ↥(unitResidues (q i))) (b : I → ℕ) : UnitAddCircle :=
  ∑ i, b i • ((((u i).val : ℝ) / q i : ℝ) : UnitAddCircle)

private theorem quotient_phase {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    positiveLift (((n:ℝ) / Q : ℝ) : UnitAddCircle) = (positiveResidue Q n : ℝ)/Q := by
  have hQR : (0:ℝ) < Q := by exact_mod_cast hQ
  have hl : (positiveResidue Q n : ℝ)/Q ∈ Set.Ioc 0 (0+1:ℝ) := by
    have hp : 0 < positiveResidue Q n := by unfold positiveResidue; split <;> omega
    have hle : positiveResidue Q n ≤ Q := by unfold positiveResidue; split <;> first | omega | exact (Nat.mod_lt _ hQ).le
    exact ⟨div_pos (by exact_mod_cast hp) hQR,by simpa using (div_le_one hQR).mpr (by exact_mod_cast hle)⟩
  have hcast : ((n:ℝ)/Q : ℝ) = (n%Q:ℕ)/ (Q:ℝ) + (n/Q:ℕ) := by
    have hn : ((n%Q:ℕ):ℝ)+(Q:ℝ)*((n/Q:ℕ):ℝ) = n := by exact_mod_cast Nat.mod_add_div n Q
    field_simp
    linarith
  have hnzero (m : ℕ) : ((m:ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨(m:ℤ),by simp⟩
  have hz := hnzero (n/Q)
  have he : (((n:ℝ) / Q : ℝ) : UnitAddCircle) = (((positiveResidue Q n:ℝ)/Q : ℝ):UnitAddCircle) := by
    rw [hcast,AddCircle.coe_add,hz,add_zero]
    unfold positiveResidue
    split
    next h => simp [h,hQR.ne',AddCircle.coe_period]
    next _ => rfl
  have hh : AddCircle.equivIoc (1:ℝ) 0 (((n:ℝ)/Q : ℝ):UnitAddCircle) = ⟨_,hl⟩ :=
    (Equiv.apply_eq_iff_eq_symm_apply _).mpr he
  exact congrArg Subtype.val hh

theorem digitPhase_positiveLift (q : I → ℕ) (hq : ∀ i, 0 < q i)
    (u : ∀ i, ↥(unitResidues (q i))) (b : I → ℕ) :
    positiveLift (digitPhase q u b) =
      (positiveResidue (∏ i, q i) (digitNumerator q u b) : ℝ) / (∏ i, q i : ℕ) := by
  let Q := ∏ i, q i
  have hQ : 0 < Q := prod_pos (fun i _ => hq i)
  have hQR : (Q:ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have he : (digitNumerator q u b : ℝ)/(Q:ℝ) = ∑ i, (b i:ℝ)*((u i).val / (q i:ℝ)) := by
    unfold digitNumerator
    push_cast
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    have hc : (q i:ℝ)*(cofactor q i : ℝ) = (Q:ℝ) := by
      exact_mod_cast (mul_prod_erase _ q (mem_univ i))
    have hi : (q i : ℝ) ≠ 0 := by exact_mod_cast (hq i).ne'
    field_simp
    rw [← hc]
    ring
  rw [← quotient_phase hQ,digitPhase,he]
  congr 1
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  change _ = π _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change _ = (((b i:ℝ)*((u i).val / (q i:ℝ)) : ℝ) : UnitAddCircle)
  rw [← nsmul_eq_mul,AddCircle.coe_nsmul]

/-- Minimum of the positive circle lifts. Digits here live on active coordinates only. -/
def firstPhase (q : I → ℕ) (u : ∀ i, ↥(unitResidues (q i))) (L : Finset (I → ℕ))
    (hL : L.Nonempty) : ℝ := (L.image fun b => positiveLift (digitPhase q u b)).min' (hL.image _)

private def extendDigits (S : Finset I) (b : ↥S → ℕ) (i : I) : ℕ :=
  if h : i ∈ S then b ⟨i,h⟩ else 0

private theorem phase_extend (S : Finset I) (q : I → ℕ) (u : ∀ i, ↥(unitResidues (q i))) (b : ↥S → ℕ) :
    digitPhase q u (extendDigits S b) =
      digitPhase (fun i : ↥S => q i) (fun i => u i) b := by
  unfold digitPhase
  let F (i : I) := extendDigits S b i • ((((u i).val : ℝ) / q i : ℝ) : UnitAddCircle)
  have hz : ∀ i ∈ univ, i ∉ S → F i = 0 := by intro i _ hi; simp [F,extendDigits,hi]
  change (∑ i, F i) = _
  rw [← sum_subset (subset_univ S) hz, S.sum_subtype (fun _ => Iff.rfl) F]
  apply sum_congr rfl
  intro i _
  simp [F,extendDigits,i.property]

private theorem avg_fst {U A B : Type*} [Fintype U] [Fintype A] [Fintype B] [Nonempty B]
    (e : U ≃ A × B) (F : A → ℝ) :
    (∑ u, F (e u).1) / (Fintype.card U : ℝ) = (∑ a, F a) / (Fintype.card A : ℝ) := by
  let g (p : A × B) := F p.1
  have he := Equiv.sum_comp e g
  change (∑ u, g (e u)) / _ = _
  rw [he,Fintype.card_congr e,Fintype.card_prod,Fintype.sum_prod_type]
  simp only [g,sum_const,card_univ,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
  have hn : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm (Fintype.card B : ℝ)]
  exact mul_div_mul_right _ _ hn

private theorem mean_restrict (S : Finset I) (q : I → ℕ) (hq : ∀ i, 0 < q i)
    (F : (∀ i : ↥S, ↥(unitResidues (q i))) → ℝ) :
    (∑ u : (∀ i, ↥(unitResidues (q i))), F (fun i => u i)) / (Fintype.card (∀ i, ↥(unitResidues (q i))) : ℝ) =
      (∑ u, F u) / (Fintype.card (∀ i : ↥S, ↥(unitResidues (q i))) : ℝ) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun i => ↥(unitResidues (q i)))
  let Comp := ∀ i : {i // i ∉ S}, ↥(unitResidues (q i))
  have hne (i : I) : Nonempty ↥(unitResidues (q i)) := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_coe,unitResidues,← Nat.totient_eq_card_coprime]
    exact Nat.totient_pos.mpr (hq i)
  letI : Nonempty Comp := ⟨fun i => Classical.choice (hne i)⟩
  exact avg_fst (B := Comp) e F

/-- The arithmetic shell mean is bounded by the expectation in the original
independent unit-fraction model on the active coordinates, with all inactive
digit constraints set to zero. -/
theorem shellMean_le_active_phase {k : ℕ} (hk : 0 < k) (q : I → ℕ) [NeZero (∏ i, q i)]
    (hq : ∀ i, 0 < q i) (hpair : Pairwise fun i j => (q i).Coprime (q j)) (S : Finset I)
    (L : Finset (↥S → ℕ)) (hL : L.Nonempty) (hb : ∀ b ∈ L, ∀ i, b i < k) :
    shellMean k (∏ i, q i) ≤
      (∑ u : (∀ i : ↥S, ↥(unitResidues (q i))), firstPhase (fun i : ↥S => q i) u L hL) /
        (Fintype.card (∀ i : ↥S, ↥(unitResidues (q i))) : ℝ) := by
  classical
  let L' := L.image (extendDigits S)
  have hL' : L'.Nonempty := hL.image _
  have hB (b : I → ℕ) (h : b ∈ L') (i : I) : b i < k := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    by_cases hi : i ∈ S <;> simp [extendDigits,hi,hb v hv,hk]
  apply (shellMean_le_uniform_first hk q hq hpair L' hL' hB).trans
  rw [← mean_restrict S q hq (fun u => firstPhase (fun i : ↥S => q i) u L hL)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro u _
  have hm := min'_mem (L.image (fun b => positiveLift (digitPhase (fun i : ↥S => q i) (fun i => u i) b))) (hL.image _)
  obtain ⟨b,hbL,he⟩ := mem_image.mp hm
  change positiveLift _ = firstPhase _ _ L hL at he
  rw [←he,← phase_extend S q u b,digitPhase_positiveLift q hq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast min'_le _ _ (mem_image_of_mem (fun b => positiveResidue (∏ i, q i) (digitNumerator q u b))
    (mem_image_of_mem (extendDigits S) hbL))

/-- Uniform product on the finite unit spaces has atom mass exactly the
reciprocal of the cardinality, including empty local index sets. -/
theorem uniform_mean_eq_integral (q : I → ℕ) (G : (∀ i, ↥(unitResidues (q i))) → ℝ) :
    (∑ u, G u) / (Fintype.card (∀ i, ↥(unitResidues (q i))) : ℝ) =
      ∫ u, G u ∂MeasureTheory.Measure.pi (fun i => uniformUnitMeasure (q i)) := by
  classical
  let μ := MeasureTheory.Measure.pi (fun i => uniformUnitMeasure (q i))
  letI (i : I) : MeasureTheory.IsFiniteMeasure (uniformUnitMeasure (q i)) :=
    uniformUnitMeasure_isFinite _
  have hm (u : ∀ i, ↥(unitResidues (q i))) :
      μ.real {u} = (Fintype.card (∀ i, ↥(unitResidues (q i))) : ℝ)⁻¹ := by
    have he : ({u} : Set (∀ i, ↥(unitResidues (q i)))) = Set.univ.pi (fun i => {u i}) := by
      ext v
      simp only [Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,true_implies]
      exact ⟨fun h i => congrFun h i,funext⟩
    rw [MeasureTheory.measureReal_def,he]
    change ((MeasureTheory.Measure.pi _) _).toReal = _
    rw [MeasureTheory.Measure.pi_pi]
    simp only [uniformUnitMeasure,MeasureTheory.Measure.smul_apply,MeasureTheory.Measure.count_singleton,
      smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),ENNReal.toReal_ofReal (by positivity),
      Fintype.card_pi,Nat.cast_prod,← Finset.prod_inv_distrib]
    simp only [Fintype.card_coe,unitResidues,← Nat.totient_eq_card_coprime,one_div]
  rw [MeasureTheory.integral_fintype _ MeasureTheory.Integrable.of_finite]
  change _ = ∑ u, μ.real {u} • G u
  simp only [hm,smul_eq_mul,← mul_sum,div_eq_inv_mul]

/-- The full prime powers dividing the integer modulus s. -/
def primeBlock (s : ℕ) (p : ↥s.primeFactors) : ℕ := p.val ^ s.factorization p.val

def activeBlocks (k s : ℕ) : Finset ↥s.primeFactors := univ.filter (fun p => k ≤ p.val)

theorem card_activeBlocks (k s : ℕ) :
    (activeBlocks k s).card = (s.primeFactors.filter (k ≤ ·)).card := by
  classical
  apply card_bij (fun p _ => p.val)
  · intro p hp
    exact mem_filter.mpr ⟨p.property,(mem_filter.mp hp).2⟩
  · intro a _ b _ he
    exact Subtype.ext he
  · intro p hp
    obtain ⟨hs,hk⟩ := mem_filter.mp hp
    exact ⟨⟨p,hs⟩,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩

theorem shellMean_prime_active_integral {k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (L : Finset (↥(activeBlocks k s) → ℕ)) (hL : L.Nonempty) (hb : ∀ b ∈ L, ∀ i, b i < k) :
    shellMean k s ≤ ∫ u, firstPhase (fun i : ↥(activeBlocks k s) => primeBlock s i) u L hL
      ∂MeasureTheory.Measure.pi (fun i : ↥(activeBlocks k s) => uniformUnitMeasure (primeBlock s i)) := by
  classical
  let q := primeBlock s
  have hq (p : ↥s.primeFactors) : 0 < q p := pow_pos (Nat.prime_of_mem_primeFactors p.property).pos _
  have he : ∏ i, q i = s := by
    change (∏ i : ↥s.primeFactors, i.val ^ s.factorization i.val) = s
    rw [Finset.prod_coe_sort s.primeFactors (fun p => p ^ s.factorization p)]
    exact Nat.factorization_prod_pow_eq_self hs.ne'
  letI : NeZero (∏ i, q i) := ⟨by rw [he]; exact hs.ne'⟩
  have hpair : Pairwise fun i j => (q i).Coprime (q j) := by
    intro i j hij
    apply Nat.Coprime.pow
    have hi := Nat.prime_of_mem_primeFactors i.property
    have hj := Nat.prime_of_mem_primeFactors j.property
    apply hi.coprime_iff_not_dvd.mpr
    intro hd
    exact hij (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hi hj).mp hd))
  calc
    shellMean k s = shellMean k (∏ i, q i) := congrArg (shellMean k) he.symm
    _ ≤ _ := (shellMean_le_active_phase hk q hq hpair (activeBlocks k s) L hL hb).trans_eq
      (uniform_mean_eq_integral _ _)

end
end Erdos394.UpperShell
#print axioms Erdos394.UpperShell.digitPhase_positiveLift
#print axioms Erdos394.UpperShell.shellMean_le_active_phase
#print axioms Erdos394.UpperShell.uniform_mean_eq_integral
#print axioms Erdos394.UpperShell.shellMean_prime_active_integral

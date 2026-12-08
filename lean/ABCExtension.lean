import ShiftDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Conditional pointwise bounds, independent of the unconditional mean-order proof. -/

open Finset
namespace Erdos394.ABCSupplement

/-- Product of the distinct primes dividing a natural number. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The fixed-exponent abc bound. The usual abc hypothesis supplies such a
constant K for every 0 < u < 1, by raising the standard inequality to u. -/
def ABCAt (u K : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    ((a+b : ℕ) : ℝ)^u ≤ K * (rad (a*b*(a+b)) : ℝ)

/-- The usual natural-number abc statement, with the epsilon-dependent
constant quantified before the coprime pair. No assumption is installed. -/
def ABCHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ a b : ℕ,
    0 < a → 0 < b → Nat.Coprime a b →
    ((a+b:ℕ):ℝ) ≤ C * (rad (a*b*(a+b)):ℝ)^(1+ε)

/-- Convert the usual abc statement to the normalization used below. -/
theorem abcAt_of_abc (habc : ABCHypothesis) {u : ℝ} (hu : 0 < u) (h1 : u < 1) :
    ∃ K : ℝ, 0 < K ∧ ABCAt u K := by
  have he : 0 < u⁻¹ - 1 := by
    rw [sub_pos]
    exact (one_lt_inv₀ hu).mpr h1
  obtain ⟨C,hC,h⟩ := habc _ he
  refine ⟨C^u,Real.rpow_pos_of_pos hC _,?_⟩
  intro a b ha hb hc
  have h' := Real.rpow_le_rpow (by positivity) (h _ _ ha hb hc) hu.le
  rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul (by positivity),
    show (1+(u⁻¹-1))*u=1 by field_simp] at h'
  simpa only [Real.rpow_one] using h'

theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos (fun _ hp => Nat.pos_of_mem_primeFactors hp)

private theorem rad_mul_le (m v : ℕ) (hm : 0 < m) (hv : 0 < v) :
    rad (m*v) ≤ rad m * rad v := by
  have hd : rad (m*v) ∣ rad m * rad v := by
    refine ⟨∏ p ∈ m.primeFactors ∩ v.primeFactors, p, ?_⟩
    simpa [rad, Nat.primeFactors_mul hm.ne' hv.ne'] using
      (Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := v.primeFactors) (f := fun p : ℕ => p)).symm
  exact Nat.le_of_dvd (Nat.mul_pos (rad_pos _) (rad_pos _)) hd

/-- Radical budget for a multiple: no coprimality is required. -/
theorem rad_cofactor {M W : ℕ} (hW : 0 < W) (hd : M ∣ W) :
    rad W * M ≤ rad M * W := by
  obtain ⟨v,rfl⟩ := hd
  have hm : 0 < M := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) hW
  have hv : 0 < v := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hW
  have h := (rad_mul_le M v hm hv).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v)))
  calc
    rad (M*v) * M ≤ (rad M * v) * M := Nat.mul_le_mul_right _ h
    _ = rad M * (M*v) := by ring

/-- Exact difference obstruction for the two-consecutive-integers polynomial. -/
theorem quadratic_difference_dvd {M x t : ℕ} (ht : 1 ≤ t)
    (hx : M ∣ x*(x+1)) (hy : M ∣ (x+t)*(x+t+1)) :
    M ∣ t*(t^2-1) := by
  have hxs : (M : ℤ) ∣ (x : ℤ)*(x+1) := by exact_mod_cast hx
  have hys : (M : ℤ) ∣ ((x:ℤ)+t)*(x+t+1) := by exact_mod_cast hy
  have hs : 1 ≤ t^2 := by nlinarith
  apply Int.natCast_dvd_natCast.mp
  push_cast [Int.natCast_sub hs]
  have eqn : (t:ℤ)*(t^2-1) =
       (t-2*(x:ℤ)-1)*(((x:ℤ)+t)*(x+t+1)) +
       (2*(x:ℤ)+3*t+1)*((x:ℤ)*(x+1)) := by ring
  rw [eqn]
  exact dvd_add (dvd_mul_of_dvd_right hys _) (dvd_mul_of_dvd_right hxs _)

/-- Assuming abc at u, any gap t ≥ 2 between two roots satisfies a
pointwise lower bound. The distance 1 really can occur. -/
theorem quadratic_gap_of_abc {u K : ℝ} (habc : ABCAt u K) (hK : 0 ≤ K)
    {M x t : ℕ} (ht : 2 ≤ t)
    (hx : M ∣ x*(x+1)) (hy : M ∣ (x+t)*(x+t+1)) :
    (M : ℝ) ≤ K * (rad M : ℝ) * (t : ℝ)^(3-2*u) := by
  have ht' : 0 < t := by omega
  have hs : 1 < t^2 := by nlinarith
  have hv : 0 < t^2-1 := by omega
  have hb := habc 1 (t^2-1) (by decide) hv (Nat.coprime_one_left _)
  have hsum : 1+(t^2-1) = t^2 := by omega
  rw [hsum, one_mul] at hb
  have hr : rad ((t^2-1)*t^2) = rad (t*(t^2-1)) := by
    simp [rad, Nat.primeFactors_mul hv.ne' (pow_ne_zero _ ht'.ne'),
      Nat.primeFactors_mul ht'.ne' hv.ne', Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0),
      Finset.union_comm]
  rw [hr] at hb
  have hW := rad_cofactor (Nat.mul_pos ht' hv) (quadratic_difference_dvd (by omega) hx hy)
  have hWR : ((rad (t*(t^2-1)):ℕ):ℝ) * M ≤ (rad M : ℝ) * ((t*(t^2-1):ℕ):ℝ) := by
    exact_mod_cast hW
  have htr : 0 < (t:ℝ) := by exact_mod_cast ht'
  have htr2 : (t:ℝ)^ (2*u) = ((t^2 : ℕ):ℝ)^u := by
    rw [Real.rpow_mul htr.le]; norm_cast
  have hV : ((t*(t^2-1):ℕ):ℝ) ≤ (t:ℝ)^3 := by
    push_cast [Nat.cast_sub hs.le]
    nlinarith
  rw [Real.rpow_sub htr]
  rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos htr _)]
  calc
    (M:ℝ)*(t:ℝ)^(2*u) ≤ (M:ℝ)*(K*(rad (t*(t^2-1)):ℝ)) := by
      rw [htr2]; exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = K * ((rad (t*(t^2-1)):ℝ)*M) := by ring
    _ ≤ K * ((rad M : ℝ)*((t*(t^2-1):ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left hWR hK
    _ ≤ K * ((rad M : ℝ)*(t:ℝ)^3) := by gcongr
    _ = (K * (rad M : ℝ)) * (t:ℝ)^(3:ℝ) := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring

/-- For every modulus N+1 the distance 1 does occur. -/
theorem consecutive_roots (N : ℕ) :
    N+1 ∣ N*(N+1) ∧ N+1 ∣ (N+1)*(N+1+1) :=
  ⟨dvd_mul_left _ _,dvd_mul_right _ _⟩

/-- Every triple of roots in a short interval is ruled out by a single
quantitative criterion. Unlike pairwise spacing, there is no exceptional case. -/
theorem three_roots_span_of_abc {u K : ℝ} (habc : ABCAt u K) (hK : 0 ≤ K)
    {M x y z : ℕ} (hxy : x < y) (hyz : y < z)
    (hx : M ∣ x*(x+1)) (_hy : M ∣ y*(y+1)) (hz : M ∣ z*(z+1)) :
    (M : ℝ) ≤ K * (rad M : ℝ) * ((z-x:ℕ):ℝ)^(3-2*u) := by
  have e : x+(z-x) = z := by omega
  apply quadratic_gap_of_abc habc hK (x := x) (t := z-x) (by omega) hx
  simpa only [e] using hz

private theorem rad_triple_le {a b c W : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hW : 0 < W)
    (hA : a ∣ W) (hC : c ∣ W) :
    rad (a*b*c) ≤ b * rad W := by
  have hsub : (a*c).primeFactors ⊆ W.primeFactors := by
    rw [Nat.primeFactors_mul ha.ne' hc.ne']
    exact Finset.union_subset (Nat.primeFactors_mono hA hW.ne')
      (Nat.primeFactors_mono hC hW.ne')
  have hd : rad (a*c) ∣ rad W := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [show a*b*c=b*(a*c) by ring]
  exact (rad_mul_le b (a*c) hb (Nat.mul_pos ha hc)).trans
    (Nat.mul_le_mul (Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd b))
      (Nat.le_of_dvd (rad_pos W) hd))

/-- Any two factors a prescribed distance apart inside a positive multiple W
give a uniform conditional constraint; their gcd is not assumed to be one. -/
theorem two_divisor_cofactor_bound {u K : ℝ} (habc : ABCAt u K)
    (hu : u ≤ 1) (hK : 0 ≤ K) {s h W M : ℕ} (hs : 0 < s) (hh : 0 < h)
    (hW : 0 < W) (hM : M ∣ W) (hA : s ∣ W) (hC : s+h ∣ W) :
    (M:ℝ) * ((s+h:ℕ):ℝ)^u ≤ K * (h:ℝ) * (rad M : ℝ) * W := by
  let g := s.gcd h
  let a := s/g
  let b := h/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hs
  have hgs : g ∣ s := Nat.gcd_dvd_left _ _
  have hgh : g ∣ h := Nat.gcd_dvd_right _ _
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hs hgs) hg
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hh hgh) hg
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have has : a*g=s := Nat.div_mul_cancel hgs
  have hbh : b*g=h := Nat.div_mul_cancel hgh
  have hc : (a+b)*g=s+h := by rw [add_mul,has,hbh]
  have hda : a ∣ W := (show a ∣ s from ⟨g,has.symm⟩).trans hA
  have hdc : a+b ∣ W := (show a+b ∣ s+h from ⟨g,hc.symm⟩).trans hC
  have hrad := rad_triple_le ha hb (Nat.add_pos_left ha b) hW hda hdc
  have hradr : (rad (a*b*(a+b)):ℝ) ≤ (b:ℝ)*(rad W:ℝ) := by exact_mod_cast hrad
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hgU : (g:ℝ)^u ≤ g := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hg1 hu)
  have hbnd : ((s+h:ℕ):ℝ)^u ≤ K*(h:ℝ)*(rad W : ℝ) := by
    calc
      ((s+h:ℕ):ℝ)^u = (((a+b:ℕ):ℝ)^u) * (g:ℝ)^u := by
        rw [← hc, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ (K * (rad (a*b*(a+b)):ℝ)) * (g:ℝ) := by
        exact mul_le_mul (habc _ _ ha hb hab) hgU (by positivity) (by positivity)
      _ ≤ (K * ((b:ℝ)*(rad W:ℝ))) * (g:ℝ) := by gcongr
      _ = K*(h:ℝ)*(rad W:ℝ) := by rw [← hbh, Nat.cast_mul]; ring
  have hradW : (rad W:ℝ)*M ≤ (rad M:ℝ)*W := by exact_mod_cast rad_cofactor hW hM
  calc
    (M:ℝ) * ((s+h:ℕ):ℝ)^u ≤ (M:ℝ)*(K*h*(rad W:ℝ)) := by gcongr
    _ = (K*(h:ℝ))*((rad W:ℝ)*M) := by ring
    _ ≤ (K*(h:ℝ))*((rad M:ℝ)*W) := by gcongr
    _ = _ := by ring

/-- The exact difference obstruction also holds at arbitrary step h, even
when h has prime factors in common with M. -/
theorem step_difference_dvd {M x t h : ℕ} (ht : h ≤ t)
    (hx : M ∣ x*(x+h)) (hy : M ∣ (x+t)*(x+t+h)) :
    M ∣ t*(t^2-h^2) := by
  have hxs : (M:ℤ) ∣ (x:ℤ)*(x+h) := by exact_mod_cast hx
  have hys : (M:ℤ) ∣ ((x:ℤ)+t)*(x+t+h) := by exact_mod_cast hy
  have hs : h^2 ≤ t^2 := Nat.pow_le_pow_left ht _
  apply Int.natCast_dvd_natCast.mp
  push_cast [Int.natCast_sub hs]
  have eqn : (t:ℤ)*(t^2-h^2) =
       (t-2*(x:ℤ)-h)*(((x:ℤ)+t)*(x+t+h)) +
       (2*(x:ℤ)+3*t+h)*((x:ℤ)*(x+h)) := by ring
  rw [eqn]
  exact dvd_add (dvd_mul_of_dvd_right hys _) (dvd_mul_of_dvd_right hxs _)

/-- Uniform in the shift h; the loss h² comes from reducing the possibly
nonprimitive sum h² + (t²-h²) = t². -/
theorem step_gap_of_abc {u K : ℝ} (habc : ABCAt u K) (hu : u ≤ 1)
    (hK : 0 ≤ K) {M x t h : ℕ} (hh : 0 < h) (ht : h < t)
    (hx : M ∣ x*(x+h)) (hy : M ∣ (x+t)*(x+t+h)) :
    (M:ℝ) ≤ K*(h:ℝ)^2*(rad M:ℝ)*(t:ℝ)^(3-2*u) := by
  have ht' : 0 < t := hh.trans ht
  have hs : h^2 < t^2 := by nlinarith
  let v := t^2-h^2
  have hv : 0 < v := Nat.sub_pos_of_lt hs
  have he : v+h^2 = t^2 := Nat.sub_add_cancel hs.le
  have hr : rad (v*t^2) = rad (t*v) := by
    simp [rad, Nat.primeFactors_mul hv.ne' (pow_ne_zero _ ht'.ne'),
      Nat.primeFactors_mul ht'.ne' hv.ne', Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0),
      Finset.union_comm]
  have hW : 0 < v*t^2 := Nat.mul_pos hv (pow_pos ht' _)
  have hb := two_divisor_cofactor_bound habc hu hK hv (pow_pos hh 2)
    hW (dvd_refl _) (dvd_mul_right v (t^2)) (by rw [he]; exact dvd_mul_left (t^2) v)
  rw [he] at hb
  have hWR0 : (0:ℝ) < (v*t^2:ℕ) := by exact_mod_cast hW
  rw [mul_comm ((v*t^2:ℕ):ℝ)] at hb
  have hb := le_of_mul_le_mul_right hb hWR0
  rw [hr] at hb
  have hrad := rad_cofactor (Nat.mul_pos ht' hv) (step_difference_dvd ht.le hx hy)
  have hradR : (rad (t*v):ℝ)*(M:ℝ) ≤ (rad M:ℝ)*((t*v:ℕ):ℝ) := by exact_mod_cast hrad
  have htr : 0 < (t:ℝ) := by exact_mod_cast ht'
  have htr2 : (t:ℝ)^(2*u) = ((t^2:ℕ):ℝ)^u := by
    rw [Real.rpow_mul htr.le]; norm_cast
  have hV : ((t*v:ℕ):ℝ) ≤ (t:ℝ)^3 := by
    dsimp [v]; push_cast [Nat.cast_sub hs.le]
    nlinarith [mul_nonneg htr.le (sq_nonneg (h:ℝ))]
  rw [Real.rpow_sub htr, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos htr _)]
  calc
    (M:ℝ)*(t:ℝ)^(2*u) ≤ (M:ℝ)*(K*((h^2:ℕ):ℝ)*(rad (t*v):ℝ)) := by
      rw [htr2]; exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (K*(h:ℝ)^2)*((rad (t*v):ℝ)*M) := by push_cast; ring
    _ ≤ (K*(h:ℝ)^2)*((rad M:ℝ)*((t*v:ℕ):ℝ)) := by gcongr
    _ ≤ (K*(h:ℝ)^2)*((rad M:ℝ)*(t:ℝ)^3) := by gcongr
    _ = _ := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring

/-- The pair d,e may be chosen separately for each pattern and each
modulus. This is an estimate on each admissible root, not an average. -/
theorem shift_pair_of_abc {u K : ℝ} (habc : ABCAt u K) (hu : u ≤ 1)
    (hK : 0 ≤ K) {D : Finset ℕ} {d e x M : ℕ} (hd : d ∈ D)
    (he : e ∈ D) (hde : d < e) (hx : 0 < x) (hM : M ∣ shiftWindow D x) :
    (M:ℝ)*((x+e:ℕ):ℝ)^u ≤ K*((e-d:ℕ):ℝ)*(rad M:ℝ)*shiftWindow D x := by
  have hE : x+d+(e-d) = x+e := by omega
  have hW : 0 < shiftWindow D x := Finset.prod_pos (fun _ _ => by omega)
  have hh := two_divisor_cofactor_bound habc hu hK (s := x+d) (h := e-d)
    (Nat.add_pos_left hx _) (by omega) hW hM (shift_factor_dvd hd x)
    (hE ▸ shift_factor_dvd he x)
  simpa only [hE] using hh

/-- A varying-shift span bound for the least positive root. No implied
constant here depends on the shift set, the span, or the modulus. -/
theorem shiftLeast_span_of_abc {u K : ℝ} (habc : ABCAt u K) (hu : u ≤ 1)
    (hK : 0 ≤ K) {D : Finset ℕ} {H M : ℕ} (h0 : 0 ∈ D)
    (hH : H ∈ D) (hpos : 0 < H) (hmax : ∀ d ∈ D, d ≤ H) (hM : 0 < M) :
    (M:ℝ) ≤ K*(H:ℝ)*(rad M:ℝ)*(((shiftLeast D M + H:ℕ):ℝ)^(D.card-u)) := by
  let x := shiftLeast D M
  have hx : 0 < x := shiftLeast_pos h0 hM
  have hdM : M ∣ shiftWindow D x := shiftLeast_dvd h0 hM
  have hb := shift_pair_of_abc habc hu hK h0 hH hpos hx hdM
  simp only [Nat.sub_zero] at hb
  have hW : shiftWindow D x ≤ (x+H)^D.card := by
    calc
      shiftWindow D x ≤ ∏ _ ∈ D, (x+H) :=
        Finset.prod_le_prod (fun _ _ => by omega) (fun d hd => Nat.add_le_add_left (hmax d hd) x)
      _ = _ := by simp
  have hWR : (shiftWindow D x:ℝ) ≤ ((x+H:ℕ):ℝ)^D.card := by exact_mod_cast hW
  have hxr : 0 < ((x+H:ℕ):ℝ) := by exact_mod_cast Nat.add_pos_left hx H
  change (M:ℝ) ≤ K*(H:ℝ)*(rad M:ℝ)*(((x+H:ℕ):ℝ)^(D.card-u))
  rw [Real.rpow_sub hxr, Real.rpow_natCast, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hxr _)]
  exact hb.trans (mul_le_mul_of_nonneg_left hWR (by positivity))

/-- Necessary condition for an exact product with a complementary factor g.
There is no restriction on shared primes of f and g. -/
theorem exact_product_of_abc {u K : ℝ} (habc : ABCAt u K)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hK : 0 ≤ K)
    {D : Finset ℕ} {H x f g : ℕ} (h0 : 0 ∈ D) (hH : H ∈ D) (hpos : 0 < H)
    (hmax : ∀ d ∈ D, d ≤ H) (hx : 0 < x) (hf : 0 < f)
    (heq : shiftWindow D x = f*g) :
    ((f*g:ℕ):ℝ)^u ≤ (K*(H:ℝ)*(rad f:ℝ)*g)^D.card := by
  have hdiv : f ∣ shiftWindow D x := ⟨g,heq⟩
  have hb := shift_pair_of_abc habc hu1 hK h0 hH hpos hx hdiv
  rw [Nat.sub_zero,heq,Nat.cast_mul] at hb
  have hfr : 0 < (f:ℝ) := by exact_mod_cast hf
  have hfactor : ((x+H:ℕ):ℝ)^u ≤ K*(H:ℝ)*(rad f:ℝ)*g := by
    apply le_of_mul_le_mul_left (a := (f:ℝ)) _ hfr
    calc
      _ ≤ K*(H:ℝ)*(rad f:ℝ)*((f:ℝ)*g) := hb
      _ = _ := by ring
  have hprod : f*g ≤ (x+H)^D.card := by
    rw [← heq]
    calc
      shiftWindow D x ≤ ∏ _ ∈ D, (x+H) :=
        Finset.prod_le_prod (fun _ _ => by omega) (fun d hd => Nat.add_le_add_left (hmax d hd) x)
      _ = _ := by simp
  have hpr : ((f*g:ℕ):ℝ) ≤ ((x+H:ℕ):ℝ)^D.card := by exact_mod_cast hprod
  calc
    ((f*g:ℕ):ℝ)^u ≤ (((x+H:ℕ):ℝ)^D.card)^u := Real.rpow_le_rpow (by positivity) hpr hu
    _ = (((x+H:ℕ):ℝ)^u)^D.card := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hfactor D.card

open Filter in
/-- An eventual obstruction implies finiteness even when the pattern, its
span, its cardinality and the cofactor all vary with n. -/
theorem eventual_no_exact_product_of_abc (habc : ABCHypothesis)
    {u : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (D : ℕ → Finset ℕ) (H f g : ℕ → ℕ)
    (h0 : ∀ n, 0 ∈ D n) (hH : ∀ n, H n ∈ D n) (hpos : ∀ n, 0 < H n)
    (hmax : ∀ n d, d ∈ D n → d ≤ H n) (hf : ∀ n, 0 < f n)
    (hgrowth : ∀ C : ℝ, 0 < C → ∀ᶠ n in atTop,
      (C*(H n:ℝ)*(rad (f n):ℝ)*(g n:ℝ))^(D n).card < ((f n*g n:ℕ):ℝ)^u) :
    ∀ᶠ n in atTop, ¬ ∃ x : ℕ, 0 < x ∧ shiftWindow (D n) x = f n*g n := by
  obtain ⟨K,hK,h⟩ := abcAt_of_abc habc hu hu1
  filter_upwards [hgrowth K hK] with n hn
  rintro ⟨x,hx,he⟩
  exact (not_lt_of_ge (exact_product_of_abc h hu.le hu1.le hK.le (h0 n) (hH n)
    (hpos n) (hmax n) hx (hf n) he)) hn

private theorem window_prepend (k m : ℕ) : window (k+1) m = m * window k (m+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [window_succ (k+1) m, ih, window_succ k (m+1)]
    rw [show m + (k+1) = m+1+k by omega, mul_assoc]

/-- Increasing the length strictly decreases the first start until it reaches one. -/
theorem adjacent_start_strict {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (hx : 1 < t (k+1) M) : t (k+1) M < t k M := by
  let y := t k M
  have hxy : t (k+1) M ≤ y := t_succ_le hk hM
  have hy : 1 < y := hx.trans_le hxy
  have hyS := (t_spec hk hM).2
  have he : y-1+1=y := by omega
  have hnew : M ∣ window (k+1) (y-1) := by
    rw [window_prepend,he]
    exact dvd_mul_of_dvd_right hyS _
  exact lt_of_le_of_lt (t_le_of_dvd (by omega : 0 < y-1) hnew) (by omega : y-1 < y)

/-- When two admissible starts for lengths k+1 and k are separated by
d>k, their difference induces a root of the doubled window. -/
theorem doubled_window_gap_dvd {k M x y : ℕ} (hk : 0 < k) (hxy : x+k < y)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ M → k+1 ≤ p)
    (hx : 0 < x) (hA : M ∣ window (k+1) x) (hB : M ∣ window k y) :
    M ∣ window (2*k) (y-x-k) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  by_cases he : e=0
  · simp [he]
  have hpM := (dvd_pow_self p he).trans hpe
  have hkp := hrough p hp hpM
  obtain ⟨a,⟨ha,hpa⟩,_⟩ := prime_power_assignment hp (Nat.pos_of_ne_zero he) hkp hx (hpe.trans hA)
  obtain ⟨b,⟨hb,hpb⟩,_⟩ := prime_power_assignment hp (Nat.pos_of_ne_zero he)
    (by omega : k ≤ p) (by omega : 0 < y) (hpe.trans hB)
  have heq : y+b-(x+a) = y-x-k+(k+b-a) := by omega
  have hsub := Nat.dvd_sub hpb hpa
  rw [heq] at hsub
  exact hsub.trans (factor_dvd_window (k := 2*k) (m := y-x-k) (i := k+b-a) (by omega))

/-- For rough moduli, the difference between two adjacent-width first hits
is either one, or at least k plus the first hit at twice the shorter width.
This assertion is unconditional. -/
theorem adjacent_start_gap {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (hmin : 1 < t (k+1) M) (hrough : ∀ p : ℕ, p.Prime → p ∣ M → 2*k ≤ p) :
    t k M = t (k+1) M + 1 ∨ k + t (2*k) M ≤ t k M - t (k+1) M := by
  let x := t (k+1) M
  let y := t k M
  have hxy : x < y := adjacent_start_strict hk hM hmin
  have hx : 0 < x := (t_spec (by omega : 0 < k+1) hM).1
  have hy : 0 < y := (t_spec hk hM).1
  have hA : M ∣ window (k+1) x := (t_spec (by omega : 0 < k+1) hM).2
  have hB : M ∣ window k y := (t_spec hk hM).2
  by_cases hclose : y ≤ x+k
  · left
    have hnew : M ∣ window k (x+1) := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p e hp hpe
      by_cases he : e=0
      · simp [he]
      have hpM := (dvd_pow_self p he).trans hpe
      have hkp := hrough p hp hpM
      obtain ⟨a,⟨ha,hpa⟩,_⟩ := prime_power_assignment hp (Nat.pos_of_ne_zero he)
        (by omega : k+1 ≤ p) hx (hpe.trans hA)
      obtain ⟨b,⟨hb,hpb⟩,_⟩ := prime_power_assignment hp (Nat.pos_of_ne_zero he)
        (by omega : k ≤ p) hy (hpe.trans hB)
      have heq : x+(y-x+b) = y+b := by omega
      have hl : p ∣ x+a := (dvd_pow_self p he).trans hpa
      have hr : p ∣ x+(y-x+b) := heq ▸ (dvd_pow_self p he).trans hpb
      have hmatch := index_eq_of_prime_dvd (k := 2*k) hkp (by omega : a < 2*k)
        (by omega : y-x+b < 2*k) hl hr
      have he' : x+1+(a-1) = x+a := by omega
      apply dvd_trans _ (factor_dvd_window (k := k) (m := x+1) (i := a-1) (by omega))
      simpa only [he'] using hpa
    have hle : y ≤ x+1 := t_le_of_dvd (by omega) hnew
    change y=x+1
    omega
  · right
    have hpow := doubled_window_gap_dvd hk (by omega : x+k<y)
      (fun p hp hpM => by have := hrough p hp hpM; omega) hx hA hB
    have hle := t_le_of_dvd (by omega : 0 < y-x-k) hpow
    change k+t (2*k) M ≤ y-x
    omega

set_option maxHeartbeats 1100000 in
/-- A degree-eight polynomial identity supplies the radical estimate for four
consecutive factors directly from ordinary abc; no general polynomial abc
statement is assumed. The argument works even when M is not rough. -/
theorem four_window_gap_of_abc {u K : ℝ} (habc : ABCAt u K) (hu : 0 < u)
    (hu1 : u ≤ 1) (hK : 0 ≤ K) {M s : ℕ} (hM : M ∣ window 4 (s+1)) :
    (M:ℝ) ≤ 432*K*(rad M:ℝ)*((s+3:ℕ):ℝ)^(9-8*u) := by
  let z := s+3
  let q := (s^2+6*s+4)^2+2
  let V := (s+1)*(s+2)*(s+3)*(s+4)
  let E := (s+5)*q
  let A := (s+3)^2*(s+1)^3*(s+5)^3
  let B := (s+2)^2*(s+4)^2*q
  have hz : 0 < z := by dsimp [z]; omega
  have hV : 0 < V := by dsimp [V]; positivity
  have hE : 0 < E := by dsimp [E,q]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B,q]; positivity
  have eAB : A+27 = B := by dsimp [A,B,q]; ring
  have heV : window 4 (s+1) = V := by
    dsimp [V]; norm_num [window,Finset.prod_range_succ]
  have hdV : M ∣ V := heV ▸ hM
  have hdAB : A*B ∣ (V*E)^3 := by
    refine ⟨(s+2)*(s+3)*(s+4)*q^2,?_⟩
    dsimp [A,B,V,E]; ring
  have hsub := Nat.primeFactors_mono hdAB (pow_ne_zero _ (Nat.mul_pos hV hE).ne')
  rw [Nat.primeFactors_pow _ (by decide : (3:ℕ)≠0)] at hsub
  have hrad1 : rad (A*B) ∣ rad (V*E) := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hr : rad (A*B) ≤ rad V * E :=
    (Nat.le_of_dvd (rad_pos _) hrad1).trans ((rad_mul_le V E hV hE).trans
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd hE (Nat.prod_primeFactors_dvd E))))
  have hr' : (rad (A*B):ℝ) ≤ (rad V:ℝ)*(E:ℝ) := by exact_mod_cast hr
  have hb := two_divisor_cofactor_bound habc hu1 hK hA (by decide : 0 < 27)
    (Nat.mul_pos hA hB) (dvd_refl (A*B)) (dvd_mul_right A B)
    (by rw [eAB]; exact dvd_mul_left B A)
  rw [eAB, mul_comm ((A*B:ℕ):ℝ)] at hb
  have hABr : (0:ℝ) < (A*B:ℕ) := by exact_mod_cast Nat.mul_pos hA hB
  have hb := le_of_mul_le_mul_right hb hABr
  have h8 : z^8 ≤ 8*B := by
    dsimp [z,B,q]; ring_nf; omega
  have h5 : E ≤ 2*z^5 := by dsimp [z,E,q]; ring_nf; omega
  have h4 : V ≤ z^4 := by dsimp [z,V]; ring_nf; omega
  have h8r : (z:ℝ)^8 ≤ 8*(B:ℝ) := by exact_mod_cast h8
  have h5r : (E:ℝ) ≤ 2*(z:ℝ)^5 := by exact_mod_cast h5
  have h4r : (V:ℝ) ≤ (z:ℝ)^4 := by exact_mod_cast h4
  have hzr : 0 < (z:ℝ) := by exact_mod_cast hz
  have h8u : (8:ℝ)^u ≤ 8 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤8) hu1
  have hz8u : (z:ℝ)^(8*u) ≤ (8:ℝ)*((B:ℝ)^u) := by
    calc
      (z:ℝ)^(8*u) = ((z:ℝ)^8)^u := by
        rw [show (8:ℝ)=((8:ℕ):ℝ) by norm_num, Real.rpow_mul hzr.le, Real.rpow_natCast]
      _ ≤ (8*(B:ℝ))^u := Real.rpow_le_rpow (by positivity) h8r hu.le
      _ ≤ _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; gcongr
  have hbudget : ((rad V:ℕ):ℝ)*(M:ℝ) ≤ (rad M:ℝ)*(V:ℝ) := by
    exact_mod_cast rad_cofactor hV hdV
  change (M:ℝ) ≤ 432*K*(rad M:ℝ)*(z:ℝ)^(9-8*u)
  rw [Real.rpow_sub hzr, ← mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos hzr _)]
  norm_cast at hb
  calc
    (M:ℝ)*(z:ℝ)^(8*u) ≤ M*(8*((B:ℝ)^u)) := by gcongr
    _ ≤ (M:ℝ)*(8*(K*27*(rad (A*B):ℝ))) := by gcongr
    _ ≤ (M:ℝ)*(8*(K*27*((rad V:ℝ)*E))) := by gcongr
    _ = (8*27*K*(E:ℝ))*((rad V:ℝ)*M) := by ring
    _ ≤ (8*27*K*(E:ℝ))*((rad M:ℝ)*V) := by gcongr
    _ ≤ (8*27*K*(2*(z:ℝ)^5))*((rad M:ℝ)*(z:ℝ)^4) := by gcongr
    _ = _ := by
      rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring

/-- A direct conditional consequence for the two- and three-term functions
of problem 394. The exceptional unit jump is the only small alternative. -/
theorem two_three_gap_of_abc {u K : ℝ} (habc : ABCAt u K) (hu : 0 < u)
    (hu1 : u ≤ 1) (hK : 0 ≤ K) {M : ℕ} (hM : 0 < M) (hmin : 1 < t 3 M)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ M → 4 ≤ p) :
    t 2 M = t 3 M + 1 ∨ (M:ℝ) ≤ 432*K*(rad M:ℝ)*((t 2 M-t 3 M:ℕ):ℝ)^(9-8*u) := by
  have h := adjacent_start_gap (k:=2) (by decide) hM hmin hrough
  rcases h with h|h
  · exact Or.inl h
  · right
    have hpos : 0 < t 4 M := (t_spec (by decide) hM).1
    have hdiff : t 3 M + 2 < t 2 M := by change 2+t 4 M ≤ t 2 M-t 3 M at h; omega
    have hd := doubled_window_gap_dvd (k:=2) (by decide) hdiff
      (fun p hp hpM => by have := hrough p hp hpM; omega)
      (t_spec (by decide : 0 < 3) hM).1 (t_spec (by decide : 0 < 3) hM).2
      (t_spec (by decide : 0 < 2) hM).2
    let s := (t 2 M - t 3 M)-3
    have hs : s+1 = (t 2 M-t 3 M)-2 := by dsimp [s]; omega
    have hs' : s+3 = t 2 M-t 3 M := by dsimp [s]; omega
    have h4 : M ∣ window 4 (s+1) := by simpa only [hs] using hd
    simpa only [hs'] using four_window_gap_of_abc habc hu hu1 hK h4

/-- The difference of roots of the 3-window and 2-window induces a 4-window
root at gap minus two. This exact identity also handles the small prime blocks. -/
theorem two_three_difference_dvd {M x s : ℕ}
    (hx : M ∣ window 3 x) (hy : M ∣ window 2 (x+(s+3))) :
    M ∣ window 4 (s+1) := by
  have ex : window 3 x = x*(x+1)*(x+2) := by
    norm_num [window,Finset.prod_range_succ]
  have ev : window 4 (s+1) = (s+1)*(s+2)*(s+3)*(s+4) := by
    norm_num [window,Finset.prod_range_succ]
  rw [ex] at hx
  rw [window_two] at hy
  have hxs : (M:ℤ) ∣ (x:ℤ)*(x+1)*(x+2) := by exact_mod_cast hx
  let y : ℤ := (x:ℤ)+s+3
  have hys : (M:ℤ) ∣ y*(y+1) := by
    dsimp [y]
    rw [show (x:ℤ)+s+3 = (x:ℤ)+(s+3) by ring]
    exact_mod_cast hy
  rw [ev]
  apply Int.natCast_dvd_natCast.mp
  push_cast
  have e : ((s:ℤ)+1)*(s+2)*(s+3)*(s+4) =
      ((x:ℤ)-4*y-1)*((x:ℤ)*(x+1)*(x+2)) +
      (6*(x:ℤ)^2-4*x*y+10*x+y^2-3*y+2)*(y*(y+1)) := by
    dsimp [y]; ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right hxs _) (dvd_mul_of_dvd_right hys _)

/-- Quantified conclusion for the actual difference of first starts, for
all moduli. No assumptions on prime factors or on the radical size. -/
theorem two_three_gap_all_moduli (habc : ABCHypothesis) {η : ℝ}
    (hη : 0 < η) (hη' : η < 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 0 < M →
      t 2 M-t 3 M ≤ 2 ∨
      (M:ℝ) ≤ C*(rad M:ℝ)*((t 2 M-t 3 M:ℕ):ℝ)^(1+η) := by
  let u : ℝ := 1-η/8
  have hu : 0 < u := by dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  obtain ⟨K,hK,h⟩ := abcAt_of_abc habc hu hu1
  refine ⟨432*K,by positivity,?_⟩
  intro M hM
  by_cases hd : t 2 M - t 3 M ≤ 2
  · exact Or.inl hd
  · right
    let s := t 2 M-t 3 M-3
    have hs : s+3 = t 2 M-t 3 M := by dsimp [s]; omega
    have hx := (t_spec (by decide : 0<3) hM).2
    have he : t 3 M+(s+3) = t 2 M := by omega
    have hy : M ∣ window 2 (t 3 M+(s+3)) := by
      rw [he]; exact (t_spec (by decide : 0<2) hM).2
    have hi := four_window_gap_of_abc h hu hu1.le hK.le (two_three_difference_dvd hx hy)
    simpa only [hs,show 9-8*u=1+η by dsimp [u]; ring] using hi

#print axioms two_three_difference_dvd
#print axioms two_three_gap_all_moduli

#print axioms four_window_gap_of_abc
#print axioms two_three_gap_of_abc

#print axioms adjacent_start_gap
#print axioms doubled_window_gap_dvd
#print axioms abcAt_of_abc
#print axioms quadratic_difference_dvd
#print axioms quadratic_gap_of_abc
#print axioms three_roots_span_of_abc
#print axioms step_difference_dvd
#print axioms step_gap_of_abc
#print axioms exact_product_of_abc
#print axioms eventual_no_exact_product_of_abc
#print axioms shift_pair_of_abc
#print axioms shiftLeast_span_of_abc

end Erdos394.ABCSupplement

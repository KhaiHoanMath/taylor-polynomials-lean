import TaylorGalois.Binomial
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The discriminant of binomial sections

A scaled version of the argument of Section 4. Evaluation at zero and
at the inverse scaling factor eliminates both products over roots.
The final identity uses mathlib's Sylvester-matrix discriminant.
-/

noncomputable section
namespace TaylorGalois.Binomial

open Polynomial

variable {K : Type*} [Field K] {s t : K} {n : ℕ}

/-- Product of the derivatives at the roots for the differential equation
satisfied by a binomial section in the variable `tX`. -/
theorem prod_derivatives {p : K[X]} (hdeg : p.natDegree = n) (hn : 0 < n)
    (hs : s + n ≠ 0) (ht : t ≠ 0) (h0 : p.eval 0 = 1) (hspl : p.Splits)
    (hd : (1 - C t * X) * derivative p - C (s*t) * p =
      C (-(s+n) * t * p.leadingCoeff) * X^n) :
    (p.roots.map p.derivative.eval).prod = s * (s + n)^(n-1) * t^n := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt (hdeg.symm ▸ hn)
  have hcard : p.roots.card = n := hspl.natDegree_eq_card_roots.symm.trans hdeg
  have hprod0 : (-1 : K)^n * p.leadingCoeff * p.roots.prod = 1 := by
    rw [← hdeg, ← hspl.coeff_zero_eq_leadingCoeff_mul_prod_roots, coeff_zero_eq_eval_zero, h0]
  have hprod1 : s * (p.roots.map (fun x => 1 - t*x)).prod = s + n := by
    have h := congrArg (eval t⁻¹) hd
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_inv_cancel₀ ht, sub_self,
      zero_mul, zero_sub, eval_pow, neg_mul, neg_inj, hspl.eval_eq_prod_roots t⁻¹] at h
    have hx : (fun x : K => 1 - t*x) = (fun x : K => t * (t⁻¹ - x)) := by
      funext x
      rw [mul_sub, mul_inv_cancel₀ ht]
    rw [hx, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard]
    apply mul_left_cancel₀ (mul_ne_zero ht (leadingCoeff_ne_zero.mpr hp))
    rw [inv_pow, ← div_eq_mul_inv] at h
    have hclear := (eq_div_iff (pow_ne_zero n ht)).mp h
    linear_combination hclear
  have hprod : (p.roots.map (fun x => 1 - t * x)).prod *
      (p.roots.map p.derivative.eval).prod = ((s+n) * t)^n := by
    calc
      _ = (p.roots.map (fun x => (1 - t * x) * p.derivative.eval x)).prod :=
        Multiset.prod_map_mul.symm
      _ = (p.roots.map (fun x => (-((s+n) * t * p.leadingCoeff)) * x^n)).prod := by
        apply congrArg Multiset.prod
        apply Multiset.map_congr rfl
        intro x hx
        have hx0 : p.eval x = 0 := (mem_roots hp).mp hx
        have h := congrArg (eval x) hd
        simpa only [eval_sub, eval_one, eval_mul, eval_C, eval_X, hx0, mul_zero, sub_zero,
          eval_pow, neg_mul] using h
      _ = ((s+n) * t * ((-1 : K)^n * p.leadingCoeff * p.roots.prod))^n := by
        have hpar : ((-1 : K)^n)^n = (-1 : K)^n := by
          rcases Nat.even_or_odd n with he | ho
          · simp [he.neg_one_pow]
          · simp [ho.neg_one_pow]
        rw [neg_eq_neg_one_mul ((s+n) * t * p.leadingCoeff)]
        simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
          Multiset.prod_map_pow, Multiset.map_id', hcard, mul_pow, hpar]
        ring
      _ = _ := by rw [hprod0, mul_one]
  apply mul_left_cancel₀ hs
  calc
    _ = (s * (p.roots.map (fun x => 1 - t * x)).prod) *
        (p.roots.map p.derivative.eval).prod := by rw [hprod1]
    _ = s * ((s+n) * t)^n := by rw [mul_assoc, hprod]
    _ = _ := by
      rw [mul_pow, show (s + n)^n = (s + n) * (s + n)^(n-1) by
        rw [← pow_succ', Nat.sub_add_cancel hn]]
      ring

/-- Compute the discriminant directly from the scaled differential equation.
The splitting field is internal to the proof. -/
theorem discr_of_differential {p : K[X]} (hdeg : p.natDegree = n) (hn : 2 ≤ n)
    (hs : s + n ≠ 0) (ht : t ≠ 0) (h0 : p.eval 0 = 1)
    (hd : (1 - C t * X) * derivative p - C (s*t) * p =
      C (-(s+n) * t * p.leadingCoeff) * X^n) :
    p.discr = (-1 : K)^(n*(n-1)/2) * s * (s+n)^(n-1) * t^n * p.leadingCoeff^(n-2) := by
  let E := p.SplittingField
  let j := algebraMap K E
  let q := p.map j
  have hqdeg : q.natDegree = n := (natDegree_map_eq_of_injective j.injective p).trans hdeg
  have hq0 : q.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero, h0, map_one]
  have hqd : (1 - C (j t) * X) * derivative q - C (j s * j t) * q =
      C (-(j s + n) * j t * q.leadingCoeff) * X^n := by
    have h := congrArg (Polynomial.map j) hd
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, map_C, map_X,
      Polynomial.map_pow, ← derivative_map, map_mul j, map_neg j, map_add j, map_natCast j] at h
    simpa only [q, leadingCoeff_map_of_injective j.injective] using h
  have hjs : j s + n ≠ 0 := by
    rw [← map_natCast j, ← map_add]
    simpa only [map_zero] using j.injective.ne hs
  have hjt : j t ≠ 0 := by simpa only [map_zero] using j.injective.ne ht
  have hspl : q.Splits := SplittingField.splits p
  have hprod := prod_derivatives hqdeg (by omega) hjs hjt hq0 hspl hqd
  have hr : p.resultant p.derivative p.natDegree (p.natDegree-1) =
      p.leadingCoeff^(n-1) * (s * (s+n)^(n-1) * t^n) := by
    apply j.injective
    rw [← resultant_map_map, ← derivative_map, hdeg, ← hqdeg,
      resultant_eq_prod_eval _ _ _ (natDegree_derivative_le q) hspl, hprod]
    simp only [hqdeg, q, leadingCoeff_map_of_injective j.injective,
      map_mul, map_add, map_pow, map_natCast]
  have hpos : 0 < p.natDegree := by omega
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos), hdeg] at hr
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hpos)
  have hsg : ((-1 : K) ^ (n * (n-1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hl :
    (-1 : K)^(n*(n-1)/2) * p.leadingCoeff ≠ 0)
  rw [hr, show p.leadingCoeff^(n-1) = p.leadingCoeff^(n-2) * p.leadingCoeff by
    rw [← pow_succ, show n-2+1=n-1 by omega]]
  linear_combination -(p.leadingCoeff * s * (s+n)^(n-1) * t^n * p.leadingCoeff^(n-2)) * hsg

variable [CharZero K]

theorem discr_scaled (hs : Admissible s) (ht : t ≠ 0) (hn : 2 ≤ n) :
    (scaled s t n).discr = (-1 : K)^(n*(n-1)/2) * s * (s+n)^(n-1) *
      t^n * (b s n * t^n)^(n-2) := by
  have hd := differential_scaled s t n
  rw [← leadingCoeff_scaled hs ht] at hd
  rw [discr_of_differential (natDegree_scaled hs ht n) hn (hs n) ht
    (eval_zero_scaled s t n) hd, leadingCoeff_scaled hs ht]

/-- Binomial discriminant formula of Section 4 in all degrees at least two. -/
theorem discr_B (hs : Admissible s) (hn : 2 ≤ n) :
    (B s n).discr = (-1 : K)^(n*(n-1)/2) * s * (s+n)^(n-1) * b s n^(n-2) := by
  simpa using discr_scaled hs one_ne_zero hn

omit [CharZero K] in
private theorem isSquare_mul_cancel {x y : K} (hy : IsSquare y) (hy0 : y ≠ 0) :
    IsSquare (x * y) ↔ IsSquare x := by
  refine ⟨?_, fun hx => hx.mul hy⟩
  rintro ⟨z, hz⟩
  obtain ⟨w, hw⟩ := hy
  refine ⟨z / w, ?_⟩
  rw [div_mul_div_comm, ← hw, ← hz, mul_div_cancel_right₀ _ hy0]

omit [CharZero K] in
private theorem sign_exponent (hn : 2 ≤ n) (he : Even n) :
    (-1 : K)^(n*(n-1)/2) = (-1 : K)^(n/2) := by
  have ho : Odd (n - 1) := by
    obtain ⟨r, hr⟩ := he
    exact ⟨r-1, by omega⟩
  have hmul : n * (n - 1) / 2 = (n - 1) * (n / 2) := by
    rw [← Nat.mul_div_assoc _ he.two_dvd, mul_comm (n-1)]
  rw [hmul, pow_mul, ho.neg_one_pow]

/-- A nonzero change of scale does not change the discriminant class. -/
theorem isSquare_discr_scaled_iff (hs : Admissible s) (ht : t ≠ 0)
    (hn : 2 ≤ n) (he : Even n) :
    IsSquare (scaled s t n).discr ↔ IsSquare ((-1 : K)^(n/2) * s * (s+n)) := by
  have he' : Even (n-2) := by
    obtain ⟨r, hr⟩ := he
    exact ⟨r-1, by omega⟩
  rw [discr_scaled hs ht hn, sign_exponent hn he,
    isSquare_mul_cancel (he'.isSquare_pow _) (pow_ne_zero _
      (mul_ne_zero (b_ne_zero hs n) (pow_ne_zero _ ht))),
    isSquare_mul_cancel (he.isSquare_pow _) (pow_ne_zero _ ht)]
  rw [show n-1=n-2+1 by omega, pow_succ', ← mul_assoc,
    isSquare_mul_cancel (he'.isSquare_pow _) (pow_ne_zero _ (hs n))]

theorem isSquare_discr_B_iff (hs : Admissible s) (hn : 2 ≤ n) (he : Even n) :
    IsSquare (B s n).discr ↔ IsSquare ((-1 : K)^(n/2) * s * (s+n)) := by
  simpa using isSquare_discr_scaled_iff hs one_ne_zero hn he

theorem isSquare_discr_central_iff (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    IsSquare (central K n).discr ↔ IsSquare ((-1 : K)^(n/2) * (2 * n + 1)) := by
  rw [central_eq_scaled, isSquare_discr_scaled_iff (admissible_half K) (by norm_num) hn he]
  rw [show (-1 : K)^(n/2) * (1/2) * (1/2 + n) =
      ((-1 : K)^(n/2) * (2 * n + 1)) * ((1/2) * (1/2)) by ring]
  exact isSquare_mul_cancel ⟨1/2, rfl⟩ (by norm_num)

/-- A nonintegral rational parameter is admissible in every field of characteristic zero. -/
theorem admissible_rat (K : Type*) [Field K] [CharZero K] {a : ℤ} {d : ℕ}
    (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a) : Admissible ((a : K) / d) := by
  intro j hj
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h : (a : K) + d * (j : K) = 0 := by
    field_simp at hj
    simpa [mul_comm] using hj
  have he : a + (d : ℤ) * (j : ℤ) = 0 := by exact_mod_cast h
  exact ha ⟨-(j : ℤ), by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left he⟩

/-- The integer affine discriminant class in Theorem C, with the square
test taken inside the specified characteristic-zero field. -/
theorem isSquare_discr_rat_iff (K : Type*) [Field K] [CharZero K] {a : ℤ} {d n : ℕ}
    (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a) (hn : 2 ≤ n) (he : Even n) :
    IsSquare (B ((a : K) / d) n).discr ↔
      IsSquare ((-1 : K)^(n/2) * a * ((a : K) + d * (n : K))) := by
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [isSquare_discr_B_iff (admissible_rat K hd ha) hn he]
  rw [show (-1 : K)^(n/2) * ((a : K) / d) * ((a : K) / d + n) =
    ((-1 : K)^(n/2) * a * ((a : K) + d * (n : K))) * ((d : K)⁻¹ * (d : K)⁻¹)
    by field_simp]
  exact isSquare_mul_cancel ⟨(d : K)⁻¹, rfl⟩
    (mul_ne_zero (inv_ne_zero hd') (inv_ne_zero hd'))

/-- For every positive nonintegral rational parameter there are arbitrarily large
degrees with square discriminant over every characteristic-zero field.
The progression uses `a + dn = a(1 + 2dk)²` at `n = 4ak(1 + dk)`. -/
theorem unbounded_square_discr (K : Type*) [Field K] [CharZero K]
    {a d : ℕ} (ha : 0 < a) (hd : d ≠ 0) (had : ¬d ∣ a) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ 4 ∣ n ∧ IsSquare (B ((a : K) / d) n).discr := by
  let k := N+2
  let m := a * k * (1 + d*k)
  let n := 4 * m
  have hk : N+2 ≤ n := calc
    k ≤ a * k := Nat.le_mul_of_pos_left _ ha
    _ ≤ m := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ n := Nat.le_mul_of_pos_left _ (by decide)
  have hn : 2 ≤ n := by omega
  have h4 : 4 ∣ n := ⟨m, rfl⟩
  have he : Even n := ⟨2*m, by unfold n; omega⟩
  have he' : Even (n/2) := ⟨m, by unfold n; omega⟩
  have had' : ¬(d : ℤ) ∣ (a : ℤ) := mt Int.natCast_dvd_natCast.mp had
  refine ⟨n, by omega, hn, h4, ?_⟩
  have h := isSquare_discr_rat_iff K hd had' hn he
  rw [Int.cast_natCast, he'.neg_one_pow, one_mul] at h
  apply h.mpr
  refine ⟨(a : K) * (1 + 2 * d * (k : K)), ?_⟩
  unfold n m
  push_cast
  ring

end TaylorGalois.Binomial

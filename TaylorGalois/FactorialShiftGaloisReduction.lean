import TaylorGalois.FactorialShiftGaloisPolynomial
import TaylorGalois.SchurExponential.Discriminant
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Prime reduction of shifted exponential sections

If n+s=k*p+r and s≤k*p, the integral monic section reduces to
X^(k*p-s) times the ordinary monic exponential section of degree r.
Over a field every nonzero root is simple, and for r<p the zero
multiplicity is exactly k*p-s.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace TaylorGalois.Mittag
open Polynomial Finset SchurTruncatedExponential
open scoped BigOperators Classical

theorem schG_coeff_desc (R : Type*) [CommRing R] (r j : ℕ) :
    (schG R r).coeff j =
      if j ≤ r then (r.descFactorial (r-j) : R) else 0 := by
  have hc : (schG R r).coeff j =
      if j ≤ r then ((r.factorial/j.factorial : ℕ) : R) else 0 := by
    simp [schG,finsetSum_coeff,coeff_C_mul_X_pow,mem_range]
  rw [hc]
  by_cases hj : j ≤ r
  · rw [if_pos hj,if_pos hj,Nat.descFactorial_eq_div (Nat.sub_le r j),Nat.sub_sub_self hj]
  · simp only [if_neg hj]

theorem schG_monic (R : Type*) [CommRing R] (r : ℕ) : (schG R r).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one r
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [schG_coeff_desc,if_neg (by omega)]
  · simp [schG_coeff_desc]

theorem cast_descFactorial_eq_of_cast_eq (R : Type*) [CommRing R]
    {a b d : ℕ} (h : (a : R) = b) :
    (a.descFactorial d : R) = (b.descFactorial d : R) := by
  rw [← descPochhammer_eval_eq_descFactorial R a d,
    ← descPochhammer_eval_eq_descFactorial R b d,h]

theorem shiftedExpIntegral_reduction (R : Type*) [CommRing R]
    {p : ℕ} [CharP R p] {s n k r : ℕ}
    (hs : s ≤ k*p) (hN : n+s = k*p+r) :
    (shiftedExpIntegral s n).map (Int.castRingHom R) =
      X^(k*p-s) * schG R r := by
  have hcast : ((n+s : ℕ) : R) = (r : R) := by
    rw [hN,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero R p,mul_zero,zero_add]
  have hnr : n = (k*p-s)+r := by omega
  ext j
  rw [shiftedExpIntegral_map_coeff,coeff_X_pow_mul']
  by_cases hj : j ≤ n
  · rw [if_pos hj,cast_descFactorial_eq_of_cast_eq R hcast]
    by_cases ht : k*p-s ≤ j
    · rw [if_pos ht,schG_coeff_desc,if_pos (by omega : j-(k*p-s) ≤ r)]
      rw [show n-j = r-(j-(k*p-s)) by omega]
    · rw [if_neg ht,Nat.descFactorial_of_lt (by omega : r < n-j),Nat.cast_zero]
  · rw [if_neg hj,if_pos (by omega : k*p-s ≤ j),schG_coeff_desc,
      if_neg (by omega : ¬j-(k*p-s) ≤ r)]

theorem shiftedExpIntegral_reduction_one (R : Type*) [CommRing R]
    {p : ℕ} [CharP R p] {s n r : ℕ}
    (hs : s < p) (hN : n+s = p+r) :
    (shiftedExpIntegral s n).map (Int.castRingHom R) =
      X^(p-s) * schG R r := by
  simpa only [one_mul] using shiftedExpIntegral_reduction R
    (k := 1) (by simpa only [one_mul] using hs.le) (by simpa only [one_mul] using hN)

/-- At any nonzero root the derivative is exactly minus its n-th power. -/
theorem shiftedExpIntegral_eval_derivative_at_nonzero_root
    (K : Type*) [Field K] {p : ℕ} [CharP K p] {s n k r : ℕ}
    (hs : s ≤ k*p) (hN : n+s = k*p+r) {a : K} (ha : a ≠ 0)
    (hroot : ((shiftedExpIntegral s n).map (Int.castRingHom K)).IsRoot a) :
    (((shiftedExpIntegral s n).map (Int.castRingHom K)).derivative).eval a = -(a^n) := by
  have hG : (schG K r).eval a = 0 := by
    have hh := hroot
    rw [IsRoot.def,shiftedExpIntegral_reduction K hs hN,eval_mul,eval_pow,eval_X] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ ha)
  rw [shiftedExpIntegral_reduction K hs hN,derivative_mul]
  simp only [eval_add,eval_mul,hG,mul_zero,zero_add,sch_derivative_G,
    eval_sub,eval_pow,eval_X,zero_sub,mul_neg]
  rw [← pow_add,show k*p-s+r = n by omega]

theorem shiftedExpIntegral_derivative_ne_zero_at_nonzero_root
    (K : Type*) [Field K] {p : ℕ} [CharP K p] {s n k r : ℕ}
    (hs : s ≤ k*p) (hN : n+s = k*p+r) {a : K} (ha : a ≠ 0)
    (hroot : ((shiftedExpIntegral s n).map (Int.castRingHom K)).IsRoot a) :
    (((shiftedExpIntegral s n).map (Int.castRingHom K)).derivative).eval a ≠ 0 := by
  rw [shiftedExpIntegral_eval_derivative_at_nonzero_root K hs hN ha hroot]
  exact neg_ne_zero.mpr (pow_ne_zero _ ha)

theorem shiftedExpIntegral_nonzero_rootMultiplicity_le_one
    (K : Type*) [Field K] {p : ℕ} [CharP K p] {s n k r : ℕ}
    (hs : s ≤ k*p) (hN : n+s = k*p+r) {a : K} (ha : a ≠ 0) :
    ((shiftedExpIntegral s n).map (Int.castRingHom K)).rootMultiplicity a ≤ 1 := by
  by_contra! hbad
  obtain ⟨hroot,hder⟩ := (one_lt_rootMultiplicity_iff_isRoot
    (shiftedExpIntegral_map_monic K s n).ne_zero).mp hbad
  exact shiftedExpIntegral_derivative_ne_zero_at_nonzero_root K hs hN ha hroot hder

theorem shiftedExpIntegral_zero_rootMultiplicity
    (K : Type*) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {s n k r : ℕ} (hs : s ≤ k*p) (hN : n+s = k*p+r) (hr : r < p) :
    ((shiftedExpIntegral s n).map (Int.castRingHom K)).rootMultiplicity 0 = k*p-s := by
  have hG0 : (schG K r).eval 0 ≠ 0 := by
    rw [sch_eval_zero_G]
    intro hz
    have hd := (CharP.cast_eq_zero_iff K p r.factorial).mp hz
    exact hr.not_ge ((Fact.out : p.Prime).dvd_factorial.mp hd)
  have hG : schG K r ≠ 0 := by
    intro hz
    apply hG0
    rw [hz,eval_zero]
  have hm : (schG K r).rootMultiplicity 0 = 0 := rootMultiplicity_eq_zero hG0
  rw [shiftedExpIntegral_reduction K hs hN,mul_comm]
  have hh := rootMultiplicity_mul_X_sub_C_pow (p := schG K r)
    (a := (0 : K)) (n := k*p-s) hG
  simpa only [map_zero,sub_zero,hm,zero_add] using hh

end TaylorGalois.Mittag

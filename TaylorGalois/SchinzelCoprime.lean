import Mathlib.Algebra.Polynomial.UnitTrinomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.NormNum.Basic
import Lean.Elab.Tactic.Omega

/-!
# Coprimality of a signed quotient and its mirror

The argument is purely algebraic. A common root of the numerator
and its mirror has both its A-th and k-th powers equal to one.
Coprimality of A and k forces the root to be one; the derivative
of the numerator excludes one from the quotient in degrees A ≥ 3.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Schinzel
open Polynomial

theorem signedNumerator_mirror {R : Type*} [CommRing R] [IsDomain R]
    {A k : ℕ} (hk : 0 < k) (hkA : k < A) :
    (X^A - C (2 : R)*X^k + 1).mirror = X^A - C (2 : R)*X^(A-k) + 1 := by
  have he (i : ℕ) : (X^A - C (2 : R)*X^i + 1) =
      Polynomial.trinomial 0 i A 1 (-2) 1 := by
    simp only [Polynomial.trinomial, pow_zero, C_1, one_mul, mul_one, map_neg]
    ring
  rw [he k, Polynomial.trinomial_mirror hk hkA one_ne_zero one_ne_zero]
  simpa only [Nat.add_zero] using (he (A-k)).symm

theorem signedNumerator_common_root_eq_one
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {A k : ℕ} (hkA : k < A) (hc : A.Coprime k) {z : R}
    (h : z^A - 2*z^k + 1 = 0)
    (hm : z^A - 2*z^(A-k) + 1 = 0) : z = 1 := by
  have h1 : z^A + 1 = 2*z^k := by
    calc
      z^A + 1 = (z^A - 2*z^k + 1) + 2*z^k := by ring
      _ = 2*z^k := by rw [h, zero_add]
  have h2 : z^A + 1 = 2*z^(A-k) := by
    calc
      z^A + 1 = (z^A - 2*z^(A-k) + 1) + 2*z^(A-k) := by ring
      _ = 2*z^(A-k) := by rw [hm, zero_add]
  have hp : (2 : R)*z^k = 2*z^(A-k) := h1.symm.trans h2
  have he : z^k = z^(A-k) := mul_left_cancel₀ two_ne_zero hp
  have hs : z^k*z^k = z^A := by
    calc
      z^k*z^k = z^k*z^(A-k) := by rw [he]
      _ = z^A := by rw [← pow_add, show k + (A-k) = A by omega]
  have hh : (z^k-1)^2 = 0 := by
    calc
      (z^k-1)^2 = z^k*z^k - 2*z^k + 1 := by ring
      _ = 0 := by rw [hs, h]
  have hk1 : z^k = 1 := by
    have hz : (z^k-1)*(z^k-1) = 0 := by simpa only [pow_two] using hh
    rcases mul_eq_zero.mp hz with hz | hz <;> exact sub_eq_zero.mp hz
  have hA1 : z^A = 1 := by rw [← hs, hk1, one_mul]
  have hg : z^(A.gcd k) = 1 := pow_gcd_eq_one.mpr ⟨hA1, hk1⟩
  simpa only [hc.gcd_eq_one, pow_one] using hg

theorem signedQuotient_eval_one {A k : ℕ} {f : ℤ[X]}
    (hf : f * (X-1) = X^A - C 2*X^k + 1) :
    f.eval 1 = (A : ℤ) - 2*k := by
  have h := congrArg (fun p : ℤ[X] => p.derivative.eval 1) hf
  simpa [derivative_mul, derivative_X_pow] using h

theorem signedQuotient_eval_one_ne_zero {A k : ℕ} {f : ℤ[X]}
    (hA : 3 ≤ A) (hc : A.Coprime k)
    (hf : f * (X-1) = X^A - C 2*X^k + 1) : f.eval 1 ≠ 0 := by
  rw [signedQuotient_eval_one hf]
  intro he
  have he' : (A : ℤ) = 2*k := sub_eq_zero.mp he
  have heN : A = 2*k := Int.ofNat_inj.mp (by simpa using he')
  have hg := hc.symm.gcd_eq_one
  rw [heN, Nat.gcd_eq_left (dvd_mul_left k 2)] at hg
  omega

theorem signedQuotient_coeff_zero {A k : ℕ} {f : ℤ[X]}
    (hk : 0 < k) (hkA : k < A)
    (hf : f * (X-1) = X^A - C 2*X^k + 1) : f.coeff 0 = -1 := by
  have h : -(f.coeff 0) = 1 := by
    simpa [coeff_zero_eq_eval_zero, hk.ne', (hk.trans hkA).ne'] using congrArg (fun p : ℤ[X] => p.eval 0) hf
  exact neg_eq_iff_eq_neg.mp h

theorem signedQuotient_no_common_root
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Algebra ℤ R]
    {A k : ℕ} {f : ℤ[X]} (hA : 3 ≤ A) (hk : 0 < k) (hkA : k < A)
    (hc : A.Coprime k) (hf : f * (X-1) = X^A - C 2*X^k + 1)
    (z : R) : ¬(aeval z f = 0 ∧ aeval z f.mirror = 0) := by
  rintro ⟨hz, hzm⟩
  have h := congrArg (aeval z) hf
  have hm := congrArg (aeval z) (congrArg Polynomial.mirror hf)
  rw [mirror_mul_of_domain, signedNumerator_mirror hk hkA] at hm
  simp only [map_mul, map_add, map_sub, map_pow, aeval_X, map_one,
    map_ofNat, hz, hzm, zero_mul] at h hm
  have hz1 : z = 1 := signedNumerator_common_root_eq_one hkA hc h.symm hm.symm
  subst z
  have he : aeval (1 : R) f = (algebraMap ℤ R) (f.eval 1) := by
    change f.eval₂ (algebraMap ℤ R) 1 = _
    rw [← map_one (algebraMap ℤ R), eval₂_at_apply]
  rw [he] at hz
  have hzero : f.eval 1 = 0 := (algebraMap ℤ R).injective_int (by simpa using hz)
  exact signedQuotient_eval_one_ne_zero hA hc hf hzero

theorem signedQuotient_isRelPrime_mirror
    {A k : ℕ} {f : ℤ[X]} (hA : 3 ≤ A) (hk : 0 < k) (hkA : k < A)
    (hc : A.Coprime k) (hf : f * (X-1) = X^A - C 2*X^k + 1) :
    IsRelPrime f f.mirror := by
  have hfq : f.map (Int.castRingHom ℚ) ≠ 0 := by
    intro hzero
    have hzero' := congrArg (fun p : ℚ[X] => p.coeff 0) hzero
    simp [signedQuotient_coeff_zero hk hkA hf] at hzero'
  have hq : IsRelPrime (f.map (Int.castRingHom ℚ))
      (f.mirror.map (Int.castRingHom ℚ)) := by
    intro q hqf hqm
    by_contra hqu
    have hq0 : q ≠ 0 := by
      intro hq0
      subst q
      exact hfq (zero_dvd_iff.mp hqf)
    obtain ⟨p, hpi, hpq⟩ := WfDvdMonoid.exists_irreducible_factor hqu hq0
    have : Fact (Irreducible p) := ⟨hpi⟩
    have : CharZero (AdjoinRoot p) := algebraRat.charZero (AdjoinRoot p)
    have he (g : ℤ[X]) :
        aeval (AdjoinRoot.root p) (g.map (Int.castRingHom ℚ)) =
          aeval (AdjoinRoot.root p) g := by
      change (g.map (Int.castRingHom ℚ)).eval₂
        (algebraMap ℚ (AdjoinRoot p)) (AdjoinRoot.root p) =
        g.eval₂ (algebraMap ℤ (AdjoinRoot p)) (AdjoinRoot.root p)
      rw [eval₂_map, show (algebraMap ℚ (AdjoinRoot p)).comp (Int.castRingHom ℚ) =
        algebraMap ℤ (AdjoinRoot p) from Subsingleton.elim _ _]
    apply signedQuotient_no_common_root hA hk hkA hc hf (AdjoinRoot.root p)
    constructor
    · rw [← he f, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact hpq.trans hqf
    · rw [← he f.mirror, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact hpq.trans hqm
  intro q hqf hqm
  have hu : IsUnit (q.map (Int.castRingHom ℚ)) :=
    hq (Polynomial.map_dvd _ hqf) (Polynomial.map_dvd _ hqm)
  have hd : q.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]
    exact natDegree_eq_zero_of_isUnit hu
  have h0 : q.coeff 0 ∣ (-1 : ℤ) := by
    rw [← signedQuotient_coeff_zero hk hkA hf]
    obtain ⟨g, hg⟩ := hqf
    rw [hg, mul_coeff_zero]
    exact dvd_mul_right _ _
  have hunit : IsUnit (q.coeff 0) := isUnit_of_dvd_one (by simpa using h0)
  rw [eq_C_of_natDegree_eq_zero hd]
  exact isUnit_C.mpr hunit

end TaylorGalois.Schinzel

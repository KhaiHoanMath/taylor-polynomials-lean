import TaylorGalois.LargeGapRigidity
import TaylorGalois.TailPrime

/-!
# Removing the cyclotomic factor

A polynomial with integral coefficients, constant coefficient one, and all
complex roots in the open unit disk is relatively prime to its mirror.
The reciprocal-product classification therefore gives irreducibility after
removing the factor `X^d-1` from the positive-family numerator.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.LargeGap
open Polynomial

theorem isUnit_mirror_iff (p : ℤ[X]) : IsUnit p.mirror ↔ IsUnit p := by
  have h (q : ℤ[X]) (hq : IsUnit q.mirror) : IsUnit q := by
    have hd := natDegree_eq_zero_of_isUnit hq
    rw [mirror_natDegree] at hd
    have he := eq_C_of_natDegree_eq_zero hd
    rw [he, mirror_C] at hq
    rwa [he]
  exact ⟨h p, fun hp => h p.mirror (by simpa only [mirror_mirror] using hp)⟩

theorem irreducible_mirror_iff (p : ℤ[X]) : Irreducible p.mirror ↔ Irreducible p := by
  have h (q : ℤ[X]) (hq : Irreducible q.mirror) : Irreducible q := by
    refine ⟨fun hu => hq.not_isUnit ((isUnit_mirror_iff q).mpr hu), ?_⟩
    intro a b hab
    have hm := congrArg Polynomial.mirror hab
    rw [mirror_mul_of_domain] at hm
    exact (hq.isUnit_or_isUnit hm).imp (isUnit_mirror_iff a).mp (isUnit_mirror_iff b).mp
  exact ⟨h p, fun hp => h p.mirror (by simpa only [mirror_mirror] using hp)⟩

theorem isRelPrime_mirror_of_disk {p : ℤ[X]} (h0 : p.coeff 0 = 1)
    (hr : ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ < 1) :
    IsRelPrime p p.mirror := by
  intro q hqp hqm
  have hq0 : IsUnit (q.coeff 0) := by
    apply isUnit_of_dvd_one
    rw [← h0]
    obtain ⟨r, hr⟩ := hqp
    rw [hr, mul_coeff_zero]
    exact dvd_mul_right _ _
  have hqt : q.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hq0.ne_zero)
  have hqd : q.mirror ∣ p := by
    obtain ⟨r, hr⟩ := hqm
    refine ⟨r.mirror, ?_⟩
    have h := congrArg Polynomial.mirror hr
    simpa only [mirror_mirror, mirror_mul_of_domain] using h
  have hl : IsUnit q.mirror.leadingCoeff := by
    rw [mirror_leadingCoeff, trailingCoeff, hqt]
    exact hq0
  exact (isUnit_mirror_iff q).mp (Tail.unit_factor h0 hr hqd hl)

theorem mirror_X_pow_sub_one {d : ℕ} (hd : 0 < d) :
    (X^d-1 : ℤ[X]).mirror = -(X^d-1) := by
  have ht : (X^d-1 : ℤ[X]).natTrailingDegree = 0 := by
    apply natTrailingDegree_eq_zero.mpr
    right
    simp only [coeff_sub, coeff_X_pow, if_neg hd.ne, coeff_one_zero, zero_sub]
    norm_num
  have hdeg : (X^d-1 : ℤ[X]).natDegree = d := by
    simpa only [C_1] using (natDegree_X_pow_sub_C (n := d) (r := (1:ℤ)))
  rw [mirror, ht, pow_zero, mul_one, reverse, hdeg, reflect_sub,
    reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero, reflect_one]
  ring

theorem quotient_mate_rigid {p : ℤ[X]} {N : ℤ} {k A d : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hA : 8*k < A) (hd : 0 < d)
    (hp : p*(X^d-1) = numerator N k A)
    {g : ℤ[X]} (hg : p*p.mirror = g*g.mirror) :
    g = p ∨ g = -p ∨ g = p.mirror ∨ g = -p.mirror := by
  have hmul := Schinzel.mate_mul hg (X^d-1)
  rw [hp] at hmul
  have hn : (X^d-1 : ℤ[X]) ≠ 0 := by
    intro h
    have he := congrArg (fun f : ℤ[X] => f.coeff 0) h
    simp only [coeff_sub, coeff_X_pow, if_neg hd.ne, coeff_one_zero,
      zero_sub, coeff_zero] at he
    norm_num at he
  rcases numerator_mate_rigid hN hk hA hmul with h | h | h | h
  · left
    apply mul_right_cancel₀ hn
    rwa [hp]
  · right; left
    apply mul_right_cancel₀ hn
    rwa [neg_mul, hp]
  · right; right; right
    apply mul_right_cancel₀ hn
    rw [← hp, mirror_mul_of_domain, mirror_X_pow_sub_one hd, mul_neg, ← neg_mul] at h
    exact h
  · right; right; left
    apply mul_right_cancel₀ hn
    rw [← hp, mirror_mul_of_domain, mirror_X_pow_sub_one hd, mul_neg, neg_neg] at h
    exact h

/-- The core is irreducible once its numerator has a gap greater than `8*k`. -/
theorem irreducible_mirror_of_disk {p : ℤ[X]} {N : ℤ} {k A d : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hA : 8*k < A) (hd : 0 < d)
    (h0 : p.coeff 0 = 1) (hdeg : 0 < p.natDegree)
    (hr : ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ < 1)
    (hp : p.mirror*(X^d-1) = numerator N k A) : Irreducible p.mirror := by
  apply irreducible_of_mirror
  · intro hu
    have hz := natDegree_eq_zero_of_isUnit hu
    rw [mirror_natDegree] at hz
    omega
  · intro g hg
    exact quotient_mate_rigid hN hk hA hd hp hg
  · simpa only [mirror_mirror] using (isRelPrime_mirror_of_disk h0 hr).symm

end TaylorGalois.LargeGap

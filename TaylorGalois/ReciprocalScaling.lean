import TaylorGalois.ReciprocalPlaces

/-!
# Restriction of the order at a possibly ramified place

The ramification factor is the order of p. This version works also in
splitting fields, where the order of p can be strictly greater than one.
-/

open NumberField IsDedekindDomain WithZero
namespace TaylorGalois.Reciprocal

variable {K : Type*} [Field K] [NumberField K] {p : ℕ}

theorem order_p_pos (P : HeightOneSpectrum (𝓞 K)) (hp : p.Prime)
    (hP : ∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m) :
    0 < (orderOfValuation (P.valuation K)).val (p : K) := by
  have h₀ := P.intValuation_ne_zero (p : 𝓞 K) (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hl := (P.intValuation_lt_one_iff_mem (p : 𝓞 K)).mpr ((hP p).mpr (dvd_refl p))
  have hla := (log_lt_log h₀ one_ne_zero).mpr hl
  rw [log_one] at hla
  change 0 < -(P.valuation K (p : K)).log
  rw [← map_natCast (algebraMap (𝓞 K) K) p, P.valuation_of_algebraMap]
  omega

private theorem scaled_nat (P : HeightOneSpectrum (𝓞 K)) (hp : p.Prime)
    (hP : ∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m)
    {m : ℕ} (hm : m ≠ 0) :
    let v := orderOfValuation (P.valuation K)
    v.val m = v.val (p : K) * padicValRat p m := by
  let : Fact p.Prime := ⟨hp⟩
  let v := orderOfValuation (P.valuation K)
  obtain ⟨e, d, hd, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hd₀ : d ≠ 0 := fun he => hd (by rw [he]; exact dvd_zero _)
  have hvd : v.val d = 0 := by
    change -(P.valuation K (d : K)).log = 0
    rw [← map_natCast (algebraMap (𝓞 K) K) d,
      (P.valuation_eq_one_iff_notMem (K := K)).mpr (mt (hP d).mp hd), log_one, neg_zero]
  have hvp : v.val ((p : K)^e) = v.val p * e := by
    change -(P.valuation K ((p : K)^e)).log = -(P.valuation K (p : K)).log * e
    rw [map_pow, log_pow, Int.nsmul_eq_mul, ← mul_neg, mul_comm]
  change v.val m = v.val p * padicValRat p m
  rw [he, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    v.mul (pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)) (Nat.cast_ne_zero.mpr hd₀),
    hvp, hvd, padicValRat.mul (pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero))
      (Nat.cast_ne_zero.mpr hd₀), padicValRat.pow, padicValRat.self hp.one_lt,
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd]
  simp

/-- An order on a number field restricts to the ramification index times
the normalized p-adic order on nonzero rational numbers. -/
theorem scaled_order (K : Type*) [Field K] [NumberField K] {p : ℕ}
    (P : HeightOneSpectrum (𝓞 K)) (hp : p.Prime)
    (hP : ∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m) :
    let v := orderOfValuation (P.valuation K)
    ∀ x : ℚ, x ≠ 0 → v.val x = v.val (p : K) * padicValRat p x := by
  let : Fact p.Prime := ⟨hp⟩
  let v := orderOfValuation (P.valuation K)
  have hv : ∀ m : ℕ, m ≠ 0 → v.val m = v.val p * padicValRat p m :=
    fun _ hm => scaled_nat P hp hP hm
  have hvi : ∀ m : ℤ, m ≠ 0 → v.val m = v.val p * padicValRat p m := by
    intro m hm
    have h := hv m.natAbs (Int.natAbs_ne_zero.mpr hm)
    rcases Int.natAbs_eq m with e | e
    · rw [e, Int.cast_natCast, Int.cast_natCast]
      exact h
    · rw [e, Int.cast_neg, Int.cast_neg, v.neg, padicValRat.neg,
        Int.cast_natCast, Int.cast_natCast]
      exact h
  change ∀ x : ℚ, x ≠ 0 → v.val x = v.val p * padicValRat p x
  intro x hx
  have e : (x : K) * x.den = (x.num : K) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr x.den_ne_zero)]
  have e' : x * x.den = (x.num : ℚ) :=
    (eq_div_iff (Nat.cast_ne_zero.mpr x.den_ne_zero)).mp (Rat.num_div_den x).symm
  have h := v.mul (Rat.cast_ne_zero.mpr hx) (Nat.cast_ne_zero.mpr x.den_ne_zero)
  have h' := padicValRat.mul (p := p) hx (Nat.cast_ne_zero.mpr x.den_ne_zero)
  rw [e, hvi _ (Rat.num_ne_zero.mpr hx), hv _ x.den_ne_zero] at h
  rw [e'] at h'
  rw [h', mul_add] at h
  exact (add_right_cancel h).symm

end TaylorGalois.Reciprocal

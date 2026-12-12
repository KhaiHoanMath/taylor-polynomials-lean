import TaylorGalois.Reciprocal
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-!
# Extension to unramified number fields

We express unramifiedness at a prime through nonmembership of the rational
prime in the square of every prime ideal. Going up produces a place above
each rational prime. Its integer order restricts to the rational p-adic
order when that prime is unramified.
-/

open NumberField IsDedekindDomain WithZero Polynomial
namespace TaylorGalois.Reciprocal

variable {K : Type*} [Field K]

/-- Read the discrete valuation multiplicatively encoded in mathlib as an
additive order on nonzero elements. -/
noncomputable def orderOfValuation (v : Valuation K ℤᵐ⁰) : DiscreteOrder K where
  val x := -(v x).log
  mul := by
    intro x y hx hy
    rw [map_mul, log_mul (v.ne_zero_iff.mpr hx) (v.ne_zero_iff.mpr hy)]
    omega
  neg := by intro x; rw [v.map_neg]
  add := by
    intro x y hxy
    by_cases hx : x = 0
    · rw [hx, zero_add]; exact min_le_right _ _
    by_cases hy : y = 0
    · rw [hy, add_zero]; exact min_le_left _ _
    rcases v.map_add' x y with he | he
    · exact le_trans (min_le_left _ _) (neg_le_neg
        ((log_le_log (v.ne_zero_iff.mpr hxy) (v.ne_zero_iff.mpr hx)).mpr he))
    · exact le_trans (min_le_right _ _) (neg_le_neg
        ((log_le_log (v.ne_zero_iff.mpr hxy) (v.ne_zero_iff.mpr hy)).mpr he))

/-- A direct ideal-theoretic expression of the bound `n ≥ R_F` for n positive. -/
def UnramifiedAbove (K : Type*) [Field K] [NumberField K] (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → n < p → ∀ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∉ P.asIdeal ^ 2

variable [NumberField K] {p n : ℕ}

theorem prime_above (K : Type*) [Field K] [NumberField K] (hp : p.Prime) :
    ∃ P : HeightOneSpectrum (𝓞 K), ∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : I.IsPrime := (Ideal.span_singleton_prime hpn).mpr (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨J, hJ, hc⟩ := I.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := 𝓞 K) (by
      intro z hz
      change (z : 𝓞 K) = 0 at hz
      rw [Int.cast_eq_zero.mp hz]
      exact I.zero_mem)
  have hm : ∀ m : ℕ, (m : 𝓞 K) ∈ J ↔ p ∣ m := by
    intro m
    rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton]
    change (m : 𝓞 K) ∈ J ↔ (m : ℤ) ∈ I
    rw [← hc, Ideal.mem_comap, map_natCast]
  have hn : J ≠ ⊥ := by
    intro h
    have ht := (hm p).mpr (dvd_refl p)
    rw [h, Ideal.mem_bot] at ht
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) ht
  exact ⟨⟨J, hJ, hn⟩, hm⟩

private theorem val_p (P : HeightOneSpectrum (𝓞 K)) (hp : p.Prime)
    (h₁ : (p : 𝓞 K) ∈ P.asIdeal) (h₂ : (p : 𝓞 K) ∉ P.asIdeal ^ 2) :
    (orderOfValuation (P.valuation K)).val p = 1 := by
  have h₀ := P.intValuation_ne_zero (p : 𝓞 K) (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hl := (P.intValuation_lt_one_iff_mem (p : 𝓞 K)).mpr h₁
  have hr := lt_of_not_ge (mt (P.intValuation_le_pow_iff_mem (p : 𝓞 K) 2).mp h₂)
  have hla := (log_lt_log h₀ one_ne_zero).mpr hl
  have hra := (log_lt_log exp_ne_zero h₀).mpr hr
  rw [log_one] at hla
  rw [log_exp] at hra
  change -(P.valuation K (p : K)).log = 1
  rw [← map_natCast (algebraMap (𝓞 K) K) p, P.valuation_of_algebraMap]
  omega

private theorem val_nat (P : HeightOneSpectrum (𝓞 K)) (hp : p.Prime)
    (hP : ∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m) (h₂ : (p : 𝓞 K) ∉ P.asIdeal ^ 2)
    {m : ℕ} (hm : m ≠ 0) :
    (orderOfValuation (P.valuation K)).val m = padicValRat p m := by
  let : Fact p.Prime := ⟨hp⟩
  let v := orderOfValuation (P.valuation K)
  obtain ⟨e, d, hd, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hd₀ : d ≠ 0 := fun he => hd (by rw [he]; exact dvd_zero _)
  have hvd : v.val d = 0 := by
    change -(P.valuation K (d : K)).log = 0
    rw [← map_natCast (algebraMap (𝓞 K) K) d,
      (P.valuation_eq_one_iff_notMem (K := K)).mpr (mt (hP d).mp hd), log_one, neg_zero]
  have hvp : v.val ((p : K)^e) = e := by
    have hpp := val_p P hp ((hP p).mpr (dvd_refl _)) h₂
    change -(P.valuation K (p : K)).log = 1 at hpp
    change -(P.valuation K ((p : K)^e)).log = e
    rw [map_pow, log_pow, Int.nsmul_eq_mul, ← mul_neg, hpp, mul_one]
  change v.val m = _
  rw [he, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    v.mul (pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)) (Nat.cast_ne_zero.mpr hd₀),
    hvp, hvd, padicValRat.mul (pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero))
      (Nat.cast_ne_zero.mpr hd₀), padicValRat.pow, padicValRat.self hp.one_lt,
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd]
  simp

/-- At each unramified prime there is a discrete order agreeing with the
normalized rational p-adic order on every nonzero rational. -/
theorem exists_order (K : Type*) [Field K] [NumberField K] (hp : p.Prime)
    (hu : ∀ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∉ P.asIdeal ^ 2) :
    ∃ v : DiscreteOrder K, ∀ x : ℚ, x ≠ 0 → v.val x = padicValRat p x := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := prime_above K hp
  let v := orderOfValuation (P.valuation K)
  have hv : ∀ m : ℕ, m ≠ 0 → v.val m = padicValRat p m :=
    fun _ hm => val_nat P hp hP (hu P) hm
  have hvi : ∀ m : ℤ, m ≠ 0 → v.val m = padicValRat p m := by
    intro m hm
    have h := hv m.natAbs (Int.natAbs_ne_zero.mpr hm)
    rcases Int.natAbs_eq m with e | e
    · rw [e, Int.cast_natCast, Int.cast_natCast]
      exact h
    · rw [e, Int.cast_neg, Int.cast_neg, v.neg, padicValRat.neg,
        Int.cast_natCast, Int.cast_natCast]
      exact h
  refine ⟨v, ?_⟩
  intro x hx
  have e : (x : K) * x.den = (x.num : K) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr x.den_ne_zero)]
  have e' : x * x.den = (x.num : ℚ) :=
    (eq_div_iff (Nat.cast_ne_zero.mpr x.den_ne_zero)).mp (Rat.num_div_den x).symm
  have h := v.mul (Rat.cast_ne_zero.mpr hx) (Nat.cast_ne_zero.mpr x.den_ne_zero)
  have h' := padicValRat.mul (p := p) hx (Nat.cast_ne_zero.mpr x.den_ne_zero)
  rw [e, hvi _ (Rat.num_ne_zero.mpr hx), hv _ x.den_ne_zero] at h
  rw [e'] at h'
  omega

end TaylorGalois.Reciprocal

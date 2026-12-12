import TaylorGalois.InertiaPrimeNorm
import TaylorGalois.MarksFieldReduction
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Basic

/-!
# Coefficients of the logarithmic derivative of the Dedekind zeta function

Group each pair consisting of a prime ideal and a positive exponent by
the norm of the corresponding power. For a fixed integer, no prime ideal
can occur with two different exponents. All the ideals lie over the same
rational prime. Hence the fundamental identity for ramification and
residue degrees gives the sharp majorant by the field degree times Λ.
-/

open NumberField IsDedekindDomain ArithmeticFunction Finset
open scoped Classical

namespace TaylorGalois.PrimeZeta
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n p : ℕ}

/-- The integer indexed by a pair. Using the successor gives precisely the
positive powers while allowing a series indexed by natural numbers. -/
def normPower (z : HeightOneSpectrum (𝓞 K) × ℕ) : ℕ :=
  z.1.asIdeal.absNorm ^ (z.2+1)

abbrev NormFiber (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  {z : HeightOneSpectrum (𝓞 K) × ℕ // normPower z = n}

/-- Coefficient of the negative logarithmic derivative at the integer n. -/
def logCoeff (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑' z : NormFiber K n, Real.log z.1.1.asIdeal.absNorm

private theorem norm_ge_two (v : HeightOneSpectrum (𝓞 K)) :
    2 ≤ v.asIdeal.absNorm := by
  obtain ⟨f,hf,_,hp,he⟩ := below_spec v
  rw [he]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' _)

theorem logCoeff_nonneg (K : Type*) [Field K] [NumberField K] :
    0 ≤ logCoeff K := by
  intro n
  apply tsum_nonneg
  intro z
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ z.1.1.asIdeal.absNorm by
    have := norm_ge_two z.1.1; omega))

theorem fiber_below (z : NormFiber K n) : below z.1.1 = n.minFac := by
  obtain ⟨f,hf,_,hp,he⟩ := below_spec z.1.1
  have h := congrArg Nat.minFac z.property
  rw [normPower, he, ← pow_mul, hp.pow_minFac (by positivity)] at h
  exact h

private theorem fiber_prime (z : NormFiber K n) : n.minFac.Prime := by
  rw [← fiber_below z]
  exact below_prime _

private theorem fiber_liesOver (z : NormFiber K n) :
    z.1.1.asIdeal.LiesOver (Ideal.span {(n.minFac:ℤ)}) := by
  obtain ⟨_,_,hm,_⟩ := below_spec z.1.1
  rw [fiber_below z] at hm
  exact ⟨(Places.over_span (fiber_prime z) _ hm).symm⟩

private def overMap (z : NormFiber K n) :
    (Ideal.span {(n.minFac:ℤ)}).primesOver (𝓞 K) :=
  ⟨z.1.1.asIdeal, z.1.1.isPrime, fiber_liesOver z⟩

private theorem overMap_inj : Function.Injective (overMap (K:=K) (n:=n)) := by
  rintro ⟨⟨u,k⟩,hu⟩ ⟨⟨v,j⟩,hv⟩ h
  have he : u = v := HeightOneSpectrum.ext (congrArg Subtype.val h)
  subst v
  have hm : k+1 = j+1 := Nat.pow_right_injective (norm_ge_two u) (hu.trans hv.symm)
  have hk : k = j := by omega
  subst j
  rfl

private theorem log_term (z : NormFiber K n) :
    Real.log z.1.1.asIdeal.absNorm = (z.1.1.asIdeal.inertiaDeg ℤ : ℝ) * vonMangoldt n := by
  have : z.1.1.asIdeal.LiesOver (Ideal.span {(n.minFac:ℤ)}) := fiber_liesOver z
  have hpow : n.minFac ^ z.1.1.asIdeal.inertiaDeg ℤ = z.1.1.asIdeal.absNorm := by
    simpa using Ideal.natAbs_pow_inertiaDeg (n.minFac:ℤ) z.1.1.asIdeal
  have hv : vonMangoldt n = Real.log n.minFac := by
    obtain ⟨f,hf,_,hp,he⟩ := below_spec z.1.1
    have h := congrArg (fun i => vonMangoldt i) z.property
    change vonMangoldt (normPower z.1) = vonMangoldt n at h
    rw [normPower, he, ← pow_mul, vonMangoldt_apply_pow (by positivity),
      vonMangoldt_apply_prime hp, fiber_below z] at h
    exact h.symm
  rw [← hpow,Nat.cast_pow,Real.log_pow,hv]

private theorem inertia_bound [Fintype (NormFiber K n)]
    [(Ideal.span {(n.minFac:ℤ)}).IsMaximal] :
    ∑ z : NormFiber K n, z.1.1.asIdeal.inertiaDeg ℤ ≤ Module.finrank ℚ K := by
  let P := Ideal.span {(n.minFac:ℤ)}
  rw [← RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank P]
  let e : NormFiber K n → P.primesOver (𝓞 K) := overMap
  calc
    _ = ∑ z ∈ Finset.univ.image e, z.1.inertiaDeg ℤ := by
      rw [Finset.sum_image (Function.Injective.injOn (show Function.Injective e from overMap_inj))]
      rfl
    _ ≤ ∑ z : P.primesOver (𝓞 K), z.1.inertiaDeg ℤ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro Q _
      have : Q.1.IsPrime := Q.2.1
      exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)

/-- The residue degrees of the contributing prime ideals sum to at most
the extension degree, even at ramified primes. -/
theorem logCoeff_le (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    logCoeff K n ≤ (Module.finrank ℚ K : ℝ) * vonMangoldt n := by
  rcases isEmpty_or_nonempty (NormFiber K n) with h | hz
  · rw [logCoeff, tsum_empty]
    exact mul_nonneg (by positivity) vonMangoldt_nonneg
  have hp := fiber_prime hz.some
  let P := Ideal.span {(n.minFac:ℤ)}
  have hpn : (n.minFac:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hP : P.IsPrime := (Ideal.span_singleton_prime hpn).mpr (Nat.prime_iff_prime_int.mp hp)
  have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
    (Submodule.span_singleton_eq_bot.mp.mt hpn) hP
  have : Finite (NormFiber K n) := Finite.of_injective _ (overMap_inj (K:=K) (n:=n))
  let : Fintype (NormFiber K n) := Fintype.ofFinite _
  unfold logCoeff
  rw [tsum_fintype]
  simp_rw [log_term]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast inertia_bound (K:=K) (n:=n))
    vonMangoldt_nonneg

@[simp] theorem logCoeff_zero (K : Type*) [Field K] [NumberField K] : logCoeff K 0 = 0 :=
  le_antisymm (by simpa using logCoeff_le K 0) (logCoeff_nonneg K 0)

private theorem exponent_zero (hp : p.Prime) (z : NormFiber K p) : z.1.2 = 0 := by
  have h : (z.1.1.asIdeal.absNorm ^ (z.1.2 + 1)).Prime := by
    change (normPower z.1).Prime
    rw [z.property]; exact hp
  have hm := h.eq_one_of_pow
  omega

private theorem norm_eq (hp : p.Prime) (z : NormFiber K p) : z.1.1.asIdeal.absNorm = p := by
  have h := z.property
  rw [normPower, exponent_zero hp z, zero_add, pow_one] at h
  exact h

private def primeEquiv (K : Type) [Field K] [NumberField K] (hp : p.Prime) :
    NormFiber K p ≃ Marks.PrimesOfNorm K p where
  toFun z := ⟨z.1.1,norm_eq hp z⟩
  invFun v := ⟨(v.1,0),by simpa [normPower] using v.property⟩
  left_inv z := Subtype.ext (Prod.ext rfl (exponent_zero hp z).symm)
  right_inv _ := rfl

/-- The terms at rational primes count exactly the degree-one primes above them. -/
theorem logCoeff_prime (K : Type) [Field K] [NumberField K] (hp : p.Prime) :
    logCoeff K p = (Nat.card (Marks.PrimesOfNorm K p) : ℝ) * Real.log p := by
  have he : (fun z : NormFiber K p => Real.log z.1.1.asIdeal.absNorm) =
      (fun _ : NormFiber K p => Real.log p) := by
    funext z
    rw [norm_eq hp z]
  rw [logCoeff, he, tsum_const, nsmul_eq_mul, Nat.card_congr (primeEquiv K hp)]

/-- Regroup the absolutely convergent sum over prime powers as a Dirichlet series. -/
theorem logCoeff_hasSum (s : ℂ) (hs : Summable (fun z : HeightOneSpectrum (𝓞 K) × ℕ =>
    (Real.log z.1.asIdeal.absNorm : ℂ) * ((z.1.asIdeal.absNorm : ℂ)^(-s)) ^ (z.2+1))) :
    HasSum (fun n ↦ LSeries.term (fun n ↦ (logCoeff K n : ℂ)) s n)
      (∑' v : HeightOneSpectrum (𝓞 K), ∑' m : ℕ, (Real.log v.asIdeal.absNorm : ℂ) *
        ((v.asIdeal.absNorm : ℂ)^(-s)) ^ (m+1)) := by
  rw [← hs.tsum_prod]
  apply (hs.hasSum.tsum_fiberwise normPower).congr_fun
  intro n
  change LSeries.term _ _ n = ∑' z : NormFiber K n, (Real.log z.1.1.asIdeal.absNorm : ℂ) *
    ((z.1.1.asIdeal.absNorm : ℂ)^(-s)) ^ (z.1.2+1)
  rw [LSeries.term_def₀ (f:=fun m => (logCoeff K m : ℂ)) (by simp), logCoeff, Complex.ofReal_tsum,
    ← tsum_mul_right]
  apply tsum_congr
  intro z
  have he : (n:ℂ)^(-s) = ((z.1.1.asIdeal.absNorm:ℂ)^(-s))^(z.1.2+1) := by
    have e : (n:ℂ) = (z.1.1.asIdeal.absNorm:ℂ)^(z.1.2+1) := by
      exact_mod_cast (show n = z.1.1.asIdeal.absNorm ^ (z.1.2+1) from z.property.symm)
    rw [e, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  rw [he]

end
end TaylorGalois.PrimeZeta

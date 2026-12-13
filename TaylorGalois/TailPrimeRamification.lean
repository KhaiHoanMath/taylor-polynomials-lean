import TaylorGalois.TailTotalRamification

/-!
# A ramified prime from an integral element of prime norm

If the norm of α has absolute value p, then (α) is a prime ideal.
An identity α^m u = p, with u outside that prime, determines its
ramification index exactly. This does not require a monogenic ring
of integers or a local factorization theorem.
-/

noncomputable section
namespace TaylorGalois.Tail
open NumberField Module

variable {K : Type*} [Field K] [NumberField K]

/-- Prime norm and a local unit identify the exact ramification index. -/
theorem ramification_of_prime_norm (α : 𝓞 K) {p m : ℕ} (hp : p.Prime)
    (hN : (Algebra.norm ℤ α).natAbs = p) (u : 𝓞 K)
    (hu : u ∉ Ideal.span {α}) (he : α^m*u = p) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ α ∈ P ∧ (p : 𝓞 K) ∈ P ∧
      P.ramificationIdx ℤ = m := by
  let P : Ideal (𝓞 K) := Ideal.span {α}
  have hNP : P.absNorm = p := by simpa only [P, Ideal.absNorm_span_singleton] using hN
  have hpP : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm
    (by rw [hNP]; exact (Nat.irreducible_iff_nat_prime _).mpr hp)
  let : P.IsPrime := hpP
  have hp_mem : (p : 𝓞 K) ∈ P := by simpa [hNP] using Ideal.absNorm_mem P
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hNP
    exact hp.ne_zero hNP.symm
  have hprime : Prime P := Ideal.prime_of_isPrime hP0 hpP
  have heq : P^m * Ideal.span {u} = Ideal.span {(p : 𝓞 K)} := by
    rw [show P = Ideal.span {α} from rfl, Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton, he]
  have hunit : emultiplicity P (Ideal.span {u}) = 0 := by
    apply emultiplicity_eq_zero.mpr
    intro h
    exact hu ((Ideal.dvd_iff_le.mp h) (Ideal.subset_span (Set.mem_singleton u)))
  let q : Ideal ℤ := Ideal.span {(p : ℤ)}
  let : P.LiesOver q := ⟨(Places.over_span hp P hp_mem).symm⟩
  have hmap : q.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    simp [q, Ideal.map_span]
  have hq0 : q.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [hmap]
    exact Submodule.span_singleton_eq_bot.mp.mt (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨P, hpP, Ideal.subset_span (Set.mem_singleton α), hp_mem, ?_⟩
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity q P hq0, hmap, ← heq]
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [emultiplicity_mul hprime, hunit, add_zero, emultiplicity_pow_self_of_prime hprime]

end TaylorGalois.Tail

import TaylorGalois.TailPrimeRamification

/-!
# Residue degree one at a prime-norm element

The distinguished ramified prime keeps its norm and residue degree.
These data are needed when summing local different exponents.
-/

noncomputable section
namespace TaylorGalois.Tail
open NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem inertia_degree_one_of_prime_norm {p : ℕ} (hp : p.Prime)
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hN : P.absNorm = p) :
    P.inertiaDeg ℤ = 1 := by
  let : P.IsPrime := hP
  have hpP : (p : 𝓞 K) ∈ P := by simpa [hN] using Ideal.absNorm_mem P
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨(Places.over_span hp P hpP).symm⟩
  have he := Ideal.natAbs_pow_inertiaDeg (p : ℤ) P
  have he' : p ^ P.inertiaDeg ℤ = p ^ 1 := by simpa [hN] using he
  exact Nat.pow_right_injective hp.two_le he'

theorem ramification_of_prime_norm_full (α : 𝓞 K) {p m : ℕ} (hp : p.Prime)
    (hN : (Algebra.norm ℤ α).natAbs = p) (u : 𝓞 K)
    (hu : u ∉ Ideal.span {α}) (he : α^m*u = p) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ α ∈ P ∧ (p : 𝓞 K) ∈ P ∧
      P.ramificationIdx ℤ = m ∧ P.absNorm = p ∧ P.inertiaDeg ℤ = 1 := by
  obtain ⟨P, hP, hα, hpP, heP⟩ := ramification_of_prime_norm α hp hN u hu he
  let J : Ideal (𝓞 K) := Ideal.span {α}
  have hNJ : J.absNorm = p := by simpa only [J, Ideal.absNorm_span_singleton] using hN
  have hJ : J.IsPrime := Ideal.isPrime_of_irreducible_absNorm
    (by rw [hNJ]; exact (Nat.irreducible_iff_nat_prime _).mpr hp)
  have hJ0 : J ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hNJ
    exact hp.ne_zero hNJ.symm
  let : J.IsPrime := hJ
  have hJP : J = P := (hJ.isMaximal hJ0).eq_of_le hP.ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα))
  have hNP : P.absNorm = p := hJP ▸ hNJ
  exact ⟨P, hP, hα, hpP, heP, hNP, inertia_degree_one_of_prime_norm hp P hP hNP⟩

end TaylorGalois.Tail

import TaylorGalois.TailDiscriminantTower
import TaylorGalois.TailMinkowskiQuadratic
import TaylorGalois.NormalPlaces

/-!
# Excluding the quadratic field at the discriminant boundary

If a number field contains a square root of minus one, every prime
above two ramifies. The identity `(i - 1)^2 * i = 2` proves this
directly in the ring of integers. Consequently an index-one prime
above two excludes the quadratic exception in the nonstrict
discriminant bound for a subfield.
-/

noncomputable section
namespace TaylorGalois.Tail

open NumberField Module

/-- The elementary ideal-square obstruction at two. -/
theorem two_mem_sq_of_sq_eq_neg_one {R : Type*} [CommRing R]
    (i : R) (hi : i^2 = -1) (P : Ideal R) [hP : P.IsPrime]
    (h2 : (2 : R) ∈ P) : (2 : R) ∈ P^2 := by
  have hm : (i-1)^2 ∈ P := by
    have he : (i-1)^2 = -(2*i) := by linear_combination hi
    rw [he]
    exact P.neg_mem (P.mul_mem_right i h2)
  have h1 : i-1 ∈ P := hP.mem_of_pow_mem 2 hm
  have hsq : (i-1)^2 ∈ P^2 := Ideal.pow_mem_pow h1 2
  have he : (i-1)^2*i = 2 := by linear_combination (i-2)*hi
  rw [← he]
  exact (P^2).mul_mem_right i hsq

variable {K : Type*} [Field K] [NumberField K]

/-- Every dyadic prime ramifies in a number field containing a square
root of minus one. No quadratic-degree hypothesis is needed. -/
theorem ramificationIdx_ne_one_of_sq_eq_neg_one (i : K) (hi : i^2 = -1)
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : (2 : 𝓞 K) ∈ P) :
    P.ramificationIdx ℤ ≠ 1 := by
  have hint : IsIntegral ℤ i := IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [hi]; exact (isIntegral_one : IsIntegral ℤ (1 : K)).neg)
  let j : 𝓞 K := ⟨i,hint⟩
  have hj : j^2 = -1 := by
    apply Subtype.ext
    exact hi
  exact (Places.ramifies_iff Nat.prime_two P hP).mpr
    (two_mem_sq_of_sq_eq_neg_one j hj P hP)

/-- The nonstrict discriminant bound suffices when a dyadic prime of
the subfield has ramification index one. The only possible nontrivial
borderline field would contain a square root of minus one. -/
theorem subfield_degree_one_of_discr_le_of_unramified
    (E : Type*) [Field E] [NumberField E] [Algebra E K]
    (pb : PowerBasis ℚ K) (hi : IsIntegral ℤ pb.gen)
    (he : ∃ e : ℕ, (NumberField.discr E).natAbs = 2^e)
    (hv : padicValRat 2 (minpoly ℚ pb.gen).discr ≤ finrank ℚ K)
    (P : Ideal (𝓞 E)) [P.IsPrime] (hP : (2 : 𝓞 E) ∈ P)
    (hu : P.ramificationIdx ℤ = 1) : finrank ℚ E = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e,he⟩ := he
  have hd := field_discr_pow_dvd (K := K) E
  rw [he, ← pow_mul] at hd
  have hle := (padicValNat_dvd_iff_le
    (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))).mp hd
  have hpol := integral_powerBasis_valuation pb hi 2
  have ht := Module.finrank_mul_finrank ℚ E K
  have hs : 0 < finrank E K := Module.finrank_pos
  have hbound : e ≤ finrank ℚ E := by
    have hle' : e * finrank E K ≤ finrank ℚ K := by
      exact_mod_cast (show ((e * finrank E K : ℕ) : ℤ) ≤ finrank ℚ K from
        (by exact_mod_cast hle : ((e * finrank E K : ℕ) : ℤ) ≤
          padicValNat 2 (NumberField.discr K).natAbs).trans (hpol.trans hv))
    rw [← ht] at hle'
    exact Nat.le_of_mul_le_mul_right hle' hs
  by_contra hn
  have hr : 1 < finrank ℚ E := by
    have hp : 0 < finrank ℚ E := Module.finrank_pos
    omega
  obtain ⟨_,_,i,hi,_⟩ := two_power_quadratic E (by rw [he]) hbound hr
  exact ramificationIdx_ne_one_of_sq_eq_neg_one i hi P hP hu

end TaylorGalois.Tail

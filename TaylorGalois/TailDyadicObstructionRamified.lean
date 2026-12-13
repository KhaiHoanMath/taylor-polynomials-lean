import TaylorGalois.TailDyadicObstruction

/-!
# Excluding the quadratic boundary using larger ramification

At the nonstrict discriminant bound, a nontrivial subfield supported
at two would have discriminant minus four. The relative different
then has odd norm, so every dyadic prime is unramified in the relative
extension. Its absolute ramification index is therefore at most two.
A dyadic prime of larger ramification excludes this last case.
-/

noncomputable section
namespace TaylorGalois.Tail

open NumberField Module IsDedekindDomain
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- An absolute ramification index is at most the field degree. -/
theorem ramificationIdx_le_degree (P : Ideal (𝓞 K)) [P.IsPrime] :
    P.ramificationIdx ℤ ≤ finrank ℚ K := by
  let p := P.under ℤ
  let : Fintype (p.primesOver (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) p).fintype
  let Q : p.primesOver (𝓞 K) := ⟨P, inferInstance, inferInstance⟩
  calc
    P.ramificationIdx ℤ ≤ P.ramificationIdx ℤ * P.inertiaDeg ℤ :=
      Nat.le_mul_of_pos_right _ (P.inertiaDeg_pos ℤ)
    _ ≤ ∑ Q : p.primesOver (𝓞 K), Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ :=
      Finset.single_le_sum (f := fun Q : p.primesOver (𝓞 K) =>
        Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
    _ = finrank ℚ K := by
      rw [Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]

/-- A prime over two has even absolute norm. -/
theorem two_dvd_absNorm (P : Ideal (𝓞 K)) [P.IsPrime] (hP : (2 : 𝓞 K) ∈ P) :
    2 ∣ P.absNorm := by
  let : P.LiesOver (Ideal.span {(2 : ℤ)}) := ⟨(Places.over_span Nat.prime_two P hP).symm⟩
  rw [← Ideal.pow_inertiaDeg 2 P]
  exact dvd_pow_self _ (P.inertiaDeg_pos ℤ).ne'

attribute [local instance] FractionRing.liftAlgebra in
/-- The nonstrict discriminant bound forces a subfield supported at
two to be rational if the upper field has a dyadic prime of absolute
ramification index greater than two. -/
theorem subfield_degree_one_of_discr_le_of_large_ramification
    (E : Type*) [Field E] [NumberField E] [Algebra E K]
    (pb : PowerBasis ℚ K) (hi : IsIntegral ℤ pb.gen)
    (he : ∃ e : ℕ, (NumberField.discr E).natAbs = 2^e)
    (hv : padicValRat 2 (minpoly ℚ pb.gen).discr ≤ finrank ℚ K)
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : (2 : 𝓞 K) ∈ P)
    (hlarge : 2 < P.ramificationIdx ℤ) : finrank ℚ E = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e,he⟩ := he
  have hd := field_discr_pow_dvd (K := K) E
  rw [he, ← pow_mul] at hd
  have hle := (padicValNat_dvd_iff_le
    (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))).mp hd
  have hpol := (integral_powerBasis_valuation pb hi 2).trans hv
  have ht := Module.finrank_mul_finrank ℚ E K
  have hs : 0 < finrank E K := Module.finrank_pos
  have hbound : e ≤ finrank ℚ E := by
    have hle' : e * finrank E K ≤ finrank ℚ K := by
      exact_mod_cast (show ((e * finrank E K : ℕ) : ℤ) ≤ finrank ℚ K from
        (by exact_mod_cast hle : ((e * finrank E K : ℕ) : ℤ) ≤
          padicValNat 2 (NumberField.discr K).natAbs).trans hpol)
    rw [← ht] at hle'
    exact Nat.le_of_mul_le_mul_right hle' hs
  by_contra hn
  have hr : 1 < finrank ℚ E := by
    have hp : 0 < finrank ℚ E := Module.finrank_pos
    omega
  obtain ⟨hE,hdisc,_⟩ := two_power_quadratic E (by rw [he]) hbound hr
  let D := Ideal.absNorm (differentIdeal (𝓞 E) (𝓞 K))
  have htower : (NumberField.discr K).natAbs = D * 2^(2 * finrank E K) := by
    rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      E (𝓞 E) K (𝓞 K), hdisc]
    change D * 4 ^ finrank E K = D * 2 ^ (2 * finrank E K)
    rw [pow_mul]
    rfl
  have hD0 : D ≠ 0 := by
    intro h
    rw [h, zero_mul] at htower
    exact (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)) htower
  have htv : padicValNat 2 (NumberField.discr K).natAbs =
      padicValNat 2 D + 2 * finrank E K := by
    rw [htower, padicValNat.mul hD0 (pow_ne_zero _ (by decide)),
      padicValNat.pow, padicValNat.self (by decide), mul_one]
  have hDv : padicValNat 2 D = 0 := by
    have hpol' : padicValNat 2 (NumberField.discr K).natAbs ≤ finrank ℚ K := by
      exact_mod_cast hpol
    rw [hE] at ht
    omega
  have hD : ¬ 2 ∣ D := by
    intro h
    have hpos := one_le_padicValNat_of_dvd hD0 h
    omega
  have hu : Algebra.IsUnramifiedAt (𝓞 E) P := by
    apply not_dvd_differentIdeal_iff.mp
    intro h
    exact hD ((two_dvd_absNorm P hP).trans
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h)))
  have heP : P.ramificationIdx (𝓞 E) = 1 := Ideal.ramificationIdx_eq_one_iff.mpr hu
  let Q := P.under (𝓞 E)
  have heQ : P.ramificationIdx ℤ = Q.ramificationIdx ℤ := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) Q P, heP, mul_one]
  have hQ := ramificationIdx_le_degree Q
  rw [hE, ← heQ] at hQ
  omega

end TaylorGalois.Tail

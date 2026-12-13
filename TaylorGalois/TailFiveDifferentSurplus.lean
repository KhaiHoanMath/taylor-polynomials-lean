import TaylorGalois.TailFiveLocalDifferent
import TaylorGalois.TailDiscriminantLocalSum
import TaylorGalois.TailLocalDifferentBudget
import TaylorGalois.TailPositiveRootPrime

/-!
# The field-discriminant surplus for the multiplier-four family

The long local factor has residue degree one and is tame at five when
five divides the index and the section is irreducible. All remaining
local degrees total `k-1`, so the field-discriminant exponent is at most
the degree plus `k^2`, uniformly in the section degree and root label.
-/

noncomputable section
namespace TaylorGalois.Tail
open NumberField Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

theorem field_discr_five_surplus (K : Type) [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hpP : (5 : 𝓞 K) ∈ P)
    {k : ℕ} (hk : 1 ≤ k)
    (hlarge : P.ramificationIdx ℤ+k=Module.finrank ℚ K+1)
    (hf : P.inertiaDeg ℤ=1) (htame : ¬5 ∣ P.ramificationIdx ℤ) :
    padicValNat 5 (NumberField.discr K).natAbs ≤ Module.finrank ℚ K+k^2 := by
  let q : Ideal ℤ := Ideal.span {(5 : ℤ)}
  have hq0 : q ≠ ⊥ := by simp [q]
  let : q.IsPrime := (Ideal.span_singleton_prime (by norm_num : (5 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5))
  let : q.IsMaximal := (inferInstance : q.IsPrime).isMaximal hq0
  let T := IsDedekindDomain.primesOverFinset q (𝓞 K)
  have hPT : P ∈ T := (IsDedekindDomain.mem_primesOverFinset_iff hq0 (𝓞 K)).mpr
    ⟨hP, ⟨(Places.over_span (by decide : Nat.Prime 5) P hpP).symm⟩⟩
  have hδP := local_different_five_bound K P hPT
  rw [padicValNat.eq_zero_of_not_dvd htame, mul_zero, add_zero] at hδP
  have hpos (Q : Ideal (𝓞 K)) (hQ : Q ∈ T) : 0 < Q.inertiaDeg ℤ := by
    let : Q.IsPrime := ((IsDedekindDomain.mem_primesOverFinset_iff hq0 (𝓞 K)).mp hQ).1
    exact Q.inertiaDeg_pos ℤ
  have h := different_sum_of_large_tame_factor 5 T
    (fun Q => Q.ramificationIdx ℤ) (fun Q => Q.inertiaDeg ℤ)
    (fun Q => (normalizedFactors (differentIdeal ℤ (𝓞 K))).count Q) P
    hPT hk hlarge hf hpos (ramification_inertia_finset_sum (by decide : Nat.Prime 5)) hδP
    (fun Q hQ _ => local_different_five_bound K Q hQ)
  rw [field_discriminant_valuation_sum (by decide : Nat.Prime 5)]
  exact h

theorem positive_four_field_discr_five_surplus (K : Type) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (hi : IsIntegral ℤ pb.gen) {k n : ℕ}
    (hk : 0 < k) (hn : k ≤ n) (hc : k.Coprime (n+1)) (h5 : 5 ∣ k)
    (hmin : minpoly ℚ pb.gen=(positive 4 k n).reverse) :
    padicValNat 5 (NumberField.discr K).natAbs ≤ Module.finrank ℚ K+k^2 := by
  obtain ⟨P,hP,hpP,heP,_,hfP⟩ :=
    positive_root_prime_data pb hi (by decide : (4+1).Prime) hk hn hmin
  have hKdeg : Module.finrank ℚ K=n := by
    rw [pb.finrank, ←pb.natDegree_minpoly, hmin, reverse_positive_degree 4 hk hn]
  have htame : ¬5 ∣ P.ramificationIdx ℤ := by
    rw [heP]
    intro hm
    have hA : 5 ∣ n+1 := by
      simpa only [Nat.sub_add_cancel (by omega : k ≤ n+1)] using dvd_add hm h5
    have hd := Nat.dvd_gcd h5 hA
    rw [hc.gcd_eq_one] at hd
    norm_num at hd
  have hpP' : (5 : 𝓞 K) ∈ P := by
    norm_num at hpP
    exact hpP
  exact field_discr_five_surplus K P hP hpP' (by omega)
    (by rw [heP, hKdeg]; omega) hfP htame

end TaylorGalois.Tail

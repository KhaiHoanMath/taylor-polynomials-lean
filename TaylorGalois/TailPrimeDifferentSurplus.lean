import TaylorGalois.TailLocalDifferent
import TaylorGalois.TailDiscriminantLocalSum
import TaylorGalois.TailLocalDifferentBudget
import TaylorGalois.TailPrimePowerRootPrime

/-! Actual field-discriminant budgets at every rational prime. -/

noncomputable section
namespace TaylorGalois.Tail
open NumberField Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

theorem field_discr_prime_surplus {p : ℕ} (hp : p.Prime)
    (K : Type) [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hpP : (p : 𝓞 K) ∈ P)
    {k : ℕ} (hk : 1 ≤ k)
    (hlarge : P.ramificationIdx ℤ+k=Module.finrank ℚ K+1)
    (hf : P.inertiaDeg ℤ=1) (htame : ¬p ∣ P.ramificationIdx ℤ) :
    padicValNat p (NumberField.discr K).natAbs ≤ Module.finrank ℚ K+k^2 := by
  let q : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hq0 : q ≠ ⊥ := by
    simp only [q,ne_eq,Ideal.span_singleton_eq_bot,Nat.cast_eq_zero]
    exact hp.ne_zero
  let : q.IsPrime := (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)
  let : q.IsMaximal := (inferInstance : q.IsPrime).isMaximal hq0
  let T := IsDedekindDomain.primesOverFinset q (𝓞 K)
  have hPT : P ∈ T := (IsDedekindDomain.mem_primesOverFinset_iff hq0 (𝓞 K)).mpr
    ⟨hP, ⟨(Places.over_span hp P hpP).symm⟩⟩
  have hδP := local_different_bound hp K P hPT
  rw [padicValNat.eq_zero_of_not_dvd htame, mul_zero, add_zero] at hδP
  have hpos (Q : Ideal (𝓞 K)) (hQ : Q ∈ T) : 0 < Q.inertiaDeg ℤ := by
    let : Q.IsPrime := ((IsDedekindDomain.mem_primesOverFinset_iff hq0 (𝓞 K)).mp hQ).1
    exact Q.inertiaDeg_pos ℤ
  have h := different_sum_of_large_tame_factor p T
    (fun Q => Q.ramificationIdx ℤ) (fun Q => Q.inertiaDeg ℤ)
    (fun Q => (normalizedFactors (differentIdeal ℤ (𝓞 K))).count Q) P
    hPT hk hlarge hf hpos (ramification_inertia_finset_sum hp) hδP
    (fun Q hQ _ => local_different_bound hp K Q hQ)
  rw [field_discriminant_valuation_sum hp]
  exact h

/-- The prime-power positive family has only a bounded surplus at a prime
that divides the change index, once the long factor exceeds half the degree. -/
theorem positive_prime_power_field_discr_surplus {p N e k n : ℕ}
    (K : Type) [Field K] [NumberField K] (pb : PowerBasis ℚ K)
    (hi : IsIntegral ℤ pb.gen) (hp : p.Prime) (he : 0 < e)
    (hM : N+1=p^e) (hk : 0 < k) (hn : k ≤ n)
    (hc : k.Coprime (n+1)) (hme : (n+1-k).Coprime e)
    (hlong : n < 2*(n+1-k)) (hpk : p ∣ k)
    (hmin : minpoly ℚ pb.gen=(positive N k n).reverse) :
    padicValNat p (NumberField.discr K).natAbs ≤ Module.finrank ℚ K+k^2 := by
  obtain ⟨P,hP,hpP,heP,hfP⟩ := positive_prime_power_root_prime_data
    pb hi hp he hM hk hn hme hlong hmin
  have hKdeg : Module.finrank ℚ K=n := by
    rw [pb.finrank, ←pb.natDegree_minpoly, hmin, reverse_positive_degree N hk hn]
  have htame : ¬p ∣ P.ramificationIdx ℤ := by
    rw [heP]
    intro hm
    have hA : p ∣ n+1 := by
      simpa only [Nat.sub_add_cancel (by omega : k ≤ n+1)] using dvd_add hm hpk
    have hd := Nat.dvd_gcd hpk hA
    rw [hc.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  exact field_discr_prime_surplus hp K P hP hpP (by omega)
    (by rw [heP,hKdeg]; omega) hfP htame

end TaylorGalois.Tail

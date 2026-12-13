import TaylorGalois.TailPrimeReduction

/-!
# Reduction at a prime final coefficient

The multiplier-two reduction arguments extend to every prime final
coefficient.  When the multiplier is a power of two greater than one, all other
odd primes give inertia identities or transpositions, and reduction
modulo two is separable in the coprime degrees.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField Polynomial Finset MulAction Equiv
open scoped Classical

theorem integral_reverse_trinomial_map (N : ℕ) {k n : ℕ} (hn : k ≤ n)
    (F : Type*) [Field F] :
    ((integral N k n).reverse.map (algebraMap ℤ F)) * (X-1) =
      X^(n+1) + C (N : F)*X^(n+1-k) - C ((N : F)+1) := by
  simpa using congrArg (Polynomial.map (algebraMap ℤ F)) (integral_reverse_trinomial N hn)

theorem positive_even_mod_two {N k n : ℕ} (hN : Even N) (hn : k ≤ n)
    (F : Type*) [Field F] [CharP F 2] :
    ((integral N k n).reverse.map (algebraMap ℤ F)) * (X-1) = X^(n+1)-1 := by
  rw [integral_reverse_trinomial_map N hn F]
  have hN0 : (N : F) = 0 := (CharP.cast_eq_zero_iff F 2 N).mpr (even_iff_two_dvd.mp hN)
  rw [hN0, C_0, zero_mul, add_zero, zero_add, C_1]

theorem positive_prime_mod {N k n : ℕ} (hn : k ≤ n)
    (F : Type*) [Field F] [CharP F (N+1)] :
    ((integral N k n).reverse.map (algebraMap ℤ F)) * (X-1) =
      X^(n+1-k)*(X^k-1) := by
  rw [integral_reverse_trinomial_map N hn F]
  have hM : (N : F)+1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using CharP.cast_eq_zero F (N+1)
  have hN : (N : F) = -1 := by linear_combination hM
  rw [hM, C_0, sub_zero, hN, map_neg, C_1, neg_one_mul]
  have he : (X : F[X])^(n+1) = X^(n+1-k)*X^k := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [he]
  ring

theorem positive_even_mod_two_separable {N k n : ℕ} (hN : Even N)
    (hn : k ≤ n) (hA : Odd (n+1)) (F : Type*) [Field F] [CharP F 2] :
    ((integral N k n).reverse.map (algebraMap ℤ F)).Separable := by
  have hs : (X^(n+1)-1 : F[X]).Separable := by
    simpa only [C_1] using
      (separable_X_pow_sub_C' 2 (n+1) (1 : F) hA.not_two_dvd_nat one_ne_zero)
  exact hs.of_dvd ⟨X-1, (positive_even_mod_two hN hn F).symm⟩

theorem positive_prime_mod_simple_minus_one {N k n : ℕ} (hp : (N+1).Prime)
    (hp2 : N+1 ≠ 2) (hk : 0 < k) (hke : Even k) (hpk : ¬(N+1) ∣ k) (hn : k ≤ n)
    (F : Type*) [Field F] [CharP F (N+1)] :
    ((integral N k n).reverse.map (algebraMap ℤ F)).rootMultiplicity (-1) = 1 := by
  let q := (integral N k n).reverse.map (algebraMap ℤ F)
  have hq : q ≠ 0 := map_monic_ne_zero (integral_reverse_monic N hk hn)
  have hs : (X^k-1 : F[X]).Separable := by
    simpa only [C_1] using (separable_X_pow_sub_C' (N+1) k (1 : F) hpk one_ne_zero)
  have hr : (X^k-1 : F[X]).IsRoot (-1) := by
    simp [IsRoot.def, hke.neg_one_pow]
  have hmult : (X^k-1 : F[X]).rootMultiplicity (-1) = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hs (-1))
      ((rootMultiplicity_pos hs.ne_zero).mpr hr)
  have htwo : (2 : F) ≠ 0 := (CharP.cast_eq_zero_iff F (N+1) 2).not.mpr (by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hlin : ¬(X-1 : F[X]).IsRoot (-1) := by
    intro h
    have he : (-1 : F)-1 = 0 := by simpa only [IsRoot.def, eval_sub, eval_X, eval_one] using h
    exact htwo (by linear_combination -he)
  have hpow : ¬(X^(n+1-k) : F[X]).IsRoot (-1) := by simp [IsRoot.def]
  have he := congrArg (fun f : F[X] => f.rootMultiplicity (-1)) (positive_prime_mod (N := N) hn F)
  rw [rootMultiplicity_mul (mul_ne_zero hq (by simpa using X_sub_C_ne_zero (1 : F))),
    rootMultiplicity_eq_zero hlin, add_zero,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hs.ne_zero),
    rootMultiplicity_eq_zero hpow, zero_add, hmult] at he
  exact he

/-- A simple root at minus one gives an inertia-fixed root over every prime
above the odd prime final coefficient. -/
theorem positive_prime_inertia_fixed_root {N k n : ℕ} (hp : (N+1).Prime)
    (hp2 : N+1 ≠ 2) (hk : 0 < k) (hke : Even k) (hpk : ¬(N+1) ∣ k) (hn : k ≤ n)
    {L : Type*} [Field L] [NumberField L]
    [Fact (((ThreeTerm.overQ (integral N k n).reverse).map (algebraMap ℚ L)).Splits)]
    (hs : (ThreeTerm.overQ (integral N k n).reverse).Separable)
    (P : Ideal (𝓞 L)) [P.IsMaximal] (hP : ((N+1 : ℕ) : 𝓞 L) ∈ P) :
    ∃ β : (ThreeTerm.overQ (integral N k n).reverse).rootSet L,
      ∀ σ ∈ P.inertia Gal(L/ℚ), σ (β : L) = β := by
  let F := 𝓞 L ⧸ P
  let : Field F := Ideal.Quotient.field P
  let ρ : 𝓞 L →+* F := Ideal.Quotient.mk P
  have : CharP F (N+1) := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast ρ (N+1), Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  exact inertia_fixed_root_of_simple_reduction (integral_reverse_monic N hk hn) hs P (-1)
    (positive_prime_mod_simple_minus_one hp hp2 hk hke hpk hn F)

/-- For an even multiplier with no odd prime divisors, all inertia away
from the prime final coefficient acts by identities or transpositions. -/
theorem positive_power_two_inertia_swaps {N k n : ℕ} (hpN : (N+1).Prime)
    (hNpow : ∃ a : ℕ, N = 2^a) (hNe : Even N)
    (hk : 0 < k) (hke : Even k) (hn : k ≤ n) (hc : k.Coprime (n+1))
    (hs : (ThreeTerm.overQ (integral N k n).reverse).Separable) :
    InertiaSwapsAway (ThreeTerm.overQ (integral N k n).reverse) (N+1) := by
  let f := (integral N k n).reverse
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  have hm : f.Monic := integral_reverse_monic N hk hn
  have hA : Odd (n+1) := Nat.coprime_two_left.mp (hc.of_dvd_left (even_iff_two_dvd.mp hke))
  intro σ hσ
  obtain ⟨p, hp, hpM, P, hP, hpP, hi⟩ := hσ
  have hP0 : P ≠ ⊥ := fun he =>
    (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.mem_bot.mp (he ▸ hpP))
  let : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
  apply inertia_action_of_image P ?_ σ hi
  by_cases hp2 : p = 2
  · subst p
    let F := 𝓞 L ⧸ P
    let : Field F := Ideal.Quotient.field P
    let ρ : 𝓞 L →+* F := Ideal.Quotient.mk P
    have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
      rw [← map_natCast ρ (2 : ℕ), Ideal.Quotient.eq_zero_iff_mem]
      exact hpP)
    exact ThreeTerm.inertia_of_reduction hm hs P ρ
      (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
      (atMostOneDouble_of_separable (positive_even_mod_two_separable hNe hn hA F))
  · have hpa : ¬(p : ℤ) ∣ (N : ℤ) := by
      intro h
      have h' : p ∣ N := by exact_mod_cast h
      obtain ⟨a, ha⟩ := hNpow
      rw [ha] at h'
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h'))
    have hpb : ¬(p : ℤ) ∣ (-((N : ℤ)+1)) := by
      intro h
      have h' : p ∣ N+1 := by exact_mod_cast (Int.dvd_neg.mp h)
      exact hpM ((Nat.prime_dvd_prime_iff_eq hp hpN).mp h')
    have hd : f ∣ X^(n+1) + C (N : ℤ)*X^(n+1-k) + C (-((N : ℤ)+1)) := by
      refine ⟨X-1, ?_⟩
      simpa [f, sub_eq_add_neg] using (integral_reverse_trinomial N hn).symm
    exact ThreeTerm.inertia hm hs (by omega : 0 < n+1-k) (by omega : n+1-k < n+1)
      ((Nat.coprime_self_sub_right (by omega)).mpr hc.symm) hd P hp hpP hpa hpb

end TaylorGalois.Tail

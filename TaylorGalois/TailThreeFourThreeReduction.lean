import TaylorGalois.TailPrimeReduction

/-!
# The additional prime three in the multiplier-three family

When three does not divide the numerator degree, the reduction at three
divides `X^(n+1)-1` and is separable. Combining this prime with the ordinary
trinomial criterion makes every inertia permutation away from two an
identity or a transposition.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField Polynomial MulAction Equiv
open scoped Classical

theorem positive_three_mod_three {k n : ℕ} (hn : k ≤ n)
    (F : Type*) [Field F] [CharP F 3] :
    ((integral 3 k n).reverse.map (algebraMap ℤ F))*(X-1) = X^(n+1)-1 := by
  have h := congrArg (Polynomial.map (algebraMap ℤ F)) (integral_reverse_trinomial 3 hn)
  have h3 : (3 : F[X]) = 0 := CharP.cast_eq_zero F[X] 3
  have h4 : (4 : F[X]) = 1 := by
    calc (4 : F[X]) = 3+1 := by ring
      _ = 1 := by rw [h3,zero_add]
  simpa [h3,h4] using h

theorem positive_three_mod_three_separable {k n : ℕ} (hn : k ≤ n)
    (hA : ¬ 3 ∣ n+1) (F : Type*) [Field F] [CharP F 3] :
    ((integral 3 k n).reverse.map (algebraMap ℤ F)).Separable := by
  have hs : (X^(n+1)-1 : F[X]).Separable := by
    simpa only [C_1] using separable_X_pow_sub_C' 3 (n+1) (1 : F) hA one_ne_zero
  exact hs.of_dvd ⟨X-1,(positive_three_mod_three hn F).symm⟩

theorem positive_three_inertia_swaps_away_two {k n : ℕ} (hk : 0 < k)
    (hn : k ≤ n) (hc : k.Coprime (n+1)) (hA : ¬ 3 ∣ n+1)
    (hs : (ThreeTerm.overQ (integral 3 k n).reverse).Separable) :
    InertiaSwapsAway (ThreeTerm.overQ (integral 3 k n).reverse) 2 := by
  let f := (integral 3 k n).reverse
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  have hm : f.Monic := integral_reverse_monic 3 hk hn
  intro σ hσ
  obtain ⟨p,hp,hp2,P,hP,hpP,hi⟩ := hσ
  have hP0 : P ≠ ⊥ := fun he =>
    (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.mem_bot.mp (he ▸ hpP))
  let : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
  apply inertia_action_of_image P ?_ σ hi
  by_cases hp3 : p = 3
  · subst p
    let F := 𝓞 L ⧸ P
    let : Field F := Ideal.Quotient.field P
    let ρ : 𝓞 L →+* F := Ideal.Quotient.mk P
    have : CharP F 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by
      rw [← map_natCast ρ (3 : ℕ),Ideal.Quotient.eq_zero_iff_mem]
      exact hpP)
    exact ThreeTerm.inertia_of_reduction hm hs P ρ
      (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
      (atMostOneDouble_of_separable (positive_three_mod_three_separable hn hA F))
  · have hpa : ¬ (p : ℤ) ∣ (3 : ℤ) := by
      intro h
      have h' : p ∣ 3 := by exact_mod_cast h
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h')
    have hpb : ¬ (p : ℤ) ∣ (-4 : ℤ) := by
      intro h
      have h' : p ∣ 2^2 := by exact_mod_cast Int.dvd_neg.mp h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h'))
    have hd : f ∣ X^(n+1)+C (3 : ℤ)*X^(n+1-k)+C (-4 : ℤ) := by
      refine ⟨X-1,?_⟩
      simpa [f,sub_eq_add_neg] using (integral_reverse_trinomial 3 hn).symm
    exact ThreeTerm.inertia hm hs (by omega : 0 < n+1-k) (by omega : n+1-k < n+1)
      ((Nat.coprime_self_sub_right (by omega)).mpr hc.symm) hd P hp hpP hpa hpb

end TaylorGalois.Tail

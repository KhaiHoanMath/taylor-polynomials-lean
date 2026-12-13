import TaylorGalois.TailPrimeReductionGeneral
import TaylorGalois.TailTwoPrimeComplexCriterion

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField Polynomial Finset MulAction Equiv
open scoped Classical

/-- When the multiplier is supported at two and three, inertia away
from the final-coefficient prime and three acts by identities or transpositions. -/
theorem positive_two_prime_power_inertia_swaps {N k n p e : ℕ}
    (hp : p.Prime) (hM : N+1=p^e)
    (hNdiv : ∀r : ℕ,r.Prime → r≠2 → r≠3 → ¬r∣N)
    (hNe : Even N ∨ p=2)
    (hk : 0 < k) (hke : Even k) (hn : k ≤ n) (hc : k.Coprime (n+1))
    (hs : (ThreeTerm.overQ (integral N k n).reverse).Separable) :
    InertiaSwapsAwayTwo (ThreeTerm.overQ (integral N k n).reverse) p 3 := by
  let f := (integral N k n).reverse
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  have hm : f.Monic := integral_reverse_monic N hk hn
  have hA : Odd (n+1) := Nat.coprime_two_left.mp (hc.of_dvd_left (even_iff_two_dvd.mp hke))
  intro σ hσ
  obtain ⟨r, hr, hrp, hr3, P, hP, hrP, hi⟩ := hσ
  have hP0 : P ≠ ⊥ := fun he =>
    (Nat.cast_ne_zero.mpr hr.ne_zero) (Ideal.mem_bot.mp (he ▸ hrP))
  let : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
  apply inertia_action_of_image P ?_ σ hi
  by_cases hr2 : r = 2
  · subst r
    have hEven : Even N := hNe.resolve_right (fun he=>hrp he.symm)
    let F := 𝓞 L ⧸ P
    let : Field F := Ideal.Quotient.field P
    let ρ : 𝓞 L →+* F := Ideal.Quotient.mk P
    have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
      rw [← map_natCast ρ (2 : ℕ), Ideal.Quotient.eq_zero_iff_mem]
      exact hrP)
    exact ThreeTerm.inertia_of_reduction hm hs P ρ
      (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
      (atMostOneDouble_of_separable (positive_even_mod_two_separable hEven hn hA F))
  · have hpa : ¬(r : ℤ) ∣ (N : ℤ) := by
      intro h
      have h' : r ∣ N := by exact_mod_cast h
      exact hNdiv r hr hr2 hr3 h'
    have hpb : ¬(r : ℤ) ∣ (-((N : ℤ)+1)) := by
      intro h
      have h' : r ∣ N+1 := by exact_mod_cast (Int.dvd_neg.mp h)
      rw [hM] at h'
      exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h'))
    have hd : f ∣ X^(n+1) + C (N : ℤ)*X^(n+1-k) + C (-((N : ℤ)+1)) := by
      refine ⟨X-1, ?_⟩
      simpa [f, sub_eq_add_neg] using (integral_reverse_trinomial N hn).symm
    exact ThreeTerm.inertia hm hs (by omega : 0 < n+1-k) (by omega : n+1-k < n+1)
      ((Nat.coprime_self_sub_right (by omega)).mpr hc.symm) hd P hr hrP hpa hpb

end TaylorGalois.Tail

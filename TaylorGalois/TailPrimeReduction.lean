import TaylorGalois.TailPositiveSymmetric
import TaylorGalois.TailPrimeOrbitCriterion
import TaylorGalois.TailSimpleInertia

/-!
# Reduction and inertia for the multiplier two

The reversed section reduces to a divisor of `X^(n+1)-1` modulo two.
Modulo three it is a divisor of `X^(n+1-k)(X^k-1)`, and `-1` is a
simple reduced root when `k` is even and not divisible by three.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField Polynomial Finset MulAction Equiv
open scoped Classical

theorem integral_reverse_monic (N : ℕ) {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (integral N k n).reverse.Monic := by
  apply monic_of_injective (algebraMap ℤ ℚ).injective_int
  change (ThreeTerm.overQ (integral N k n).reverse).Monic
  rw [integral_reverse_map]
  exact reverse_positive_monic N hk hn

/-- The integral reverse trinomial identity, before reduction at a prime. -/
theorem integral_reverse_trinomial (N : ℕ) {k n : ℕ} (hn : k ≤ n) :
    (integral N k n).reverse * (X-1) =
      X^(n+1) + C (N : ℤ)*X^(n+1-k) - C ((N : ℤ)+1) := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [Polynomial.map_mul, show Polynomial.map (algebraMap ℤ ℚ) (integral N k n).reverse =
    (positive N k n).reverse from integral_reverse_map N k n]
  simp only [Polynomial.map_sub, map_X, Polynomial.map_one]
  rw [reverse_positive_identity N hn]
  simp [threeTerm]
  ring

theorem positive_two_mod_two {k n : ℕ} (hn : k ≤ n)
    (F : Type*) [Field F] [CharP F 2] :
    ((integral 2 k n).reverse.map (algebraMap ℤ F)) * (X-1) =
      X^(n+1)-1 := by
  have h := congrArg (Polynomial.map (algebraMap ℤ F)) (integral_reverse_trinomial 2 hn)
  have h2 : (2 : F[X]) = 0 := CharP.cast_eq_zero F[X] 2
  have h3 : (3 : F[X]) = 1 := by
    calc (3 : F[X]) = 2+1 := by ring
      _ = 1 := by rw [h2, zero_add]
  simpa [h2, h3] using h

theorem positive_two_mod_three {k n : ℕ} (hn : k ≤ n)
    (F : Type*) [Field F] [CharP F 3] :
    ((integral 2 k n).reverse.map (algebraMap ℤ F)) * (X-1) =
      X^(n+1-k)*(X^k-1) := by
  have h := congrArg (Polynomial.map (algebraMap ℤ F)) (integral_reverse_trinomial 2 hn)
  have h3 : (3 : F[X]) = 0 := CharP.cast_eq_zero F[X] 3
  have h2 : (2 : F[X]) = -1 := by linear_combination h3
  calc
    _ = (X^(n+1) - X^(n+1-k) : F[X]) := by simpa [h2, h3, sub_eq_add_neg] using h
    _ = X^(n+1-k)*(X^k-1) := by
      have he : (X : F[X])^(n+1) = X^(n+1-k)*X^k := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [he]
      ring

theorem positive_two_mod_two_separable {k n : ℕ} (hn : k ≤ n) (hA : Odd (n+1))
    (F : Type*) [Field F] [CharP F 2] :
    ((integral 2 k n).reverse.map (algebraMap ℤ F)).Separable := by
  have hs : (X^(n+1)-1 : F[X]).Separable := by
    simpa only [C_1] using
      (separable_X_pow_sub_C' 2 (n+1) (1 : F) hA.not_two_dvd_nat one_ne_zero)
  exact hs.of_dvd ⟨X-1, (positive_two_mod_two hn F).symm⟩

theorem positive_two_mod_three_simple {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h3k : ¬3 ∣ k) (hn : k ≤ n)
    (F : Type*) [Field F] [CharP F 3] :
    ((integral 2 k n).reverse.map (algebraMap ℤ F)).rootMultiplicity (-1) = 1 := by
  let q := (integral 2 k n).reverse.map (algebraMap ℤ F)
  have hq : q ≠ 0 := map_monic_ne_zero (integral_reverse_monic 2 hk hn)
  have hs : (X^k-1 : F[X]).Separable := by
    simpa only [C_1] using (separable_X_pow_sub_C' 3 k (1 : F) h3k one_ne_zero)
  have hr : (X^k-1 : F[X]).IsRoot (-1) := by
    simp [IsRoot.def, hke.neg_one_pow]
  have hmult : (X^k-1 : F[X]).rootMultiplicity (-1) = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hs (-1))
      ((rootMultiplicity_pos hs.ne_zero).mpr hr)
  have htwo : (2 : F) ≠ 0 := (CharP.cast_eq_zero_iff F 3 2).not.mpr (by decide)
  have hlin : ¬(X-1 : F[X]).IsRoot (-1) := by
    intro h
    have he : (-1 : F)-1 = 0 := by simpa only [IsRoot.def, eval_sub, eval_X, eval_one] using h
    exact htwo (by linear_combination -he)
  have hpow : ¬(X^(n+1-k) : F[X]).IsRoot (-1) := by
    simp [IsRoot.def]
  have he := congrArg (fun f : F[X] => f.rootMultiplicity (-1)) (positive_two_mod_three hn F)
  rw [rootMultiplicity_mul (mul_ne_zero hq (by simpa using X_sub_C_ne_zero (1 : F))),
    rootMultiplicity_eq_zero hlin, add_zero,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hs.ne_zero),
    rootMultiplicity_eq_zero hpow, zero_add, hmult] at he
  exact he

/-- Every prime above three fixes a root under the stated parity and
coprimality hypotheses on the change index. -/
theorem positive_two_inertia_fixed_root {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h3k : ¬3 ∣ k) (hn : k ≤ n)
    {L : Type*} [Field L] [NumberField L]
    [Fact (((ThreeTerm.overQ (integral 2 k n).reverse).map (algebraMap ℚ L)).Splits)]
    (hs : (ThreeTerm.overQ (integral 2 k n).reverse).Separable)
    (P : Ideal (𝓞 L)) [P.IsMaximal] (hP : (3 : 𝓞 L) ∈ P) :
    ∃ β : (ThreeTerm.overQ (integral 2 k n).reverse).rootSet L,
      ∀ σ ∈ P.inertia Gal(L/ℚ), σ (β : L) = β := by
  let F := 𝓞 L ⧸ P
  let : Field F := Ideal.Quotient.field P
  let ρ : 𝓞 L →+* F := Ideal.Quotient.mk P
  have : CharP F 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr (by
    rw [← map_natCast ρ (3 : ℕ), Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  exact inertia_fixed_root_of_simple_reduction (integral_reverse_monic 2 hk hn) hs P (-1)
    (positive_two_mod_three_simple hk hke h3k hn F)

/-- Away from three, every inertia element is the identity or a
transposition on the roots of the reversed multiplier-two section. -/
theorem positive_two_inertia_swaps_away_three {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (hn : k ≤ n) (hc : k.Coprime (n+1))
    (hs : (ThreeTerm.overQ (integral 2 k n).reverse).Separable) :
    InertiaSwapsAway (ThreeTerm.overQ (integral 2 k n).reverse) 3 := by
  let f := (integral 2 k n).reverse
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  have hm : f.Monic := integral_reverse_monic 2 hk hn
  have hA : Odd (n+1) := Nat.coprime_two_left.mp (hc.of_dvd_left (even_iff_two_dvd.mp hke))
  intro σ hσ
  obtain ⟨p, hp, hp3, P, hP, hpP, hi⟩ := hσ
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
      (atMostOneDouble_of_separable (positive_two_mod_two_separable hn hA F))
  · have hpa : ¬(p : ℤ) ∣ (2 : ℤ) := by
      intro h
      have h' : p ∣ 2 := by exact_mod_cast h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
    have hpb : ¬(p : ℤ) ∣ (-3 : ℤ) := by
      intro h
      have h' : p ∣ 3 := by exact_mod_cast (Int.dvd_neg.mp h)
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h')
    have hd : f ∣ X^(n+1) + C (2 : ℤ)*X^(n+1-k) + C (-3 : ℤ) := by
      refine ⟨X-1, ?_⟩
      simpa [f, sub_eq_add_neg] using (integral_reverse_trinomial 2 hn).symm
    exact ThreeTerm.inertia hm hs (by omega : 0 < n+1-k) (by omega : n+1-k < n+1)
      ((Nat.coprime_self_sub_right (by omega)).mpr hc.symm) hd P hp hpP hpa hpb

end TaylorGalois.Tail

import TaylorGalois.TailInertiaFibers
import TaylorGalois.TailPrimeReductionGeneral

/-!
# An invariant fiber of prime-power size at every odd prime final divisor

For an even change index, minus one is a nonidentity residue root.
Its multiplicity is exactly the prime-power part of the index. The
corresponding labels give the invariant fiber used in the large-block
obstruction, including indices divisible by arbitrary prime powers.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField Polynomial Finset MulAction
open scoped Classical

theorem positive_divisor_mod {N k n p : ℕ} (hN : p ∣ N+1) (hn : k ≤ n)
    (F : Type*) [Field F] [CharP F p] :
    ((integral N k n).reverse.map (algebraMap ℤ F))*(X-1) =
      X^(n+1-k)*(X^k-1) := by
  rw [integral_reverse_trinomial_map N hn F]
  have hM : (N : F)+1 = 0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using (CharP.cast_eq_zero_iff F p (N+1)).mpr hN
  have hN' : (N : F) = -1 := by linear_combination hM
  rw [hM,C_0,sub_zero,hN',map_neg,C_1,neg_one_mul]
  have he : (X : F[X])^(n+1) = X^(n+1-k)*X^k := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [he]
  ring

theorem X_pow_sub_one_multiplicity_minus_one {p k : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 0 < k) (hke : Even k)
    (F : Type*) [Field F] [CharP F p] :
    (X^k-1 : F[X]).rootMultiplicity (-1) = p^(padicValNat p k) := by
  let : Fact p.Prime := ⟨hp⟩
  let a := padicValNat p k
  let t := k/p^a
  have he : t*p^a = k := Nat.div_mul_cancel pow_padicValNat_dvd
  have ht0 : t ≠ 0 := by intro h; rw [h,zero_mul] at he; omega
  have hpt : ¬p ∣ t := by
    intro h
    have hv : padicValNat p t = 0 := by
      dsimp only [t,a]
      rw [padicValNat.div_pow pow_padicValNat_dvd,Nat.sub_self]
    exact (dvd_iff_padicValNat_ne_zero ht0).mp h hv
  have hte : Even t := by
    have hh : Even (t*p^a) := he.symm ▸ hke
    exact (Nat.even_mul.mp hh).resolve_right
      (Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two hp2).pow)
  have hs : (X^t-1 : F[X]).Separable := by
    simpa only [C_1] using separable_X_pow_sub_C' p t (1 : F) hpt one_ne_zero
  have hr : (X^t-1 : F[X]).IsRoot (-1) := by simp [IsRoot.def,hte.neg_one_pow]
  have hmult : (X^t-1 : F[X]).rootMultiplicity (-1) = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hs (-1))
      ((rootMultiplicity_pos hs.ne_zero).mpr hr)
  have hpow : (X^k-1 : F[X]) = (X^t-1)^(p^a) := by
    rw [← he,pow_mul]
    simpa only [one_pow] using (sub_pow_char_pow (X^t : F[X]) 1 a).symm
  rw [hpow,rootMultiplicity_pow_eq hs.ne_zero,hmult,mul_one]

theorem positive_prime_divisor_multiplicity_minus_one {N k n p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hN : p ∣ N+1)
    (hk : 0 < k) (hke : Even k) (hn : k ≤ n)
    (F : Type*) [Field F] [CharP F p] :
    ((integral N k n).reverse.map (algebraMap ℤ F)).rootMultiplicity (-1) =
      p^(padicValNat p k) := by
  let q := (integral N k n).reverse.map (algebraMap ℤ F)
  have hq : q ≠ 0 := map_monic_ne_zero (integral_reverse_monic N hk hn)
  have htwo : (2 : F) ≠ 0 := (CharP.cast_eq_zero_iff F p 2).not.mpr (by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hlin : ¬(X-1 : F[X]).IsRoot (-1) := by
    intro h
    have he : (-1 : F)-1 = 0 := by
      simpa only [IsRoot.def,eval_sub,eval_X,eval_one] using h
    exact htwo (by linear_combination -he)
  have hpow : ¬(X^(n+1-k) : F[X]).IsRoot (-1) := by simp [IsRoot.def]
  have hXk : (X^k-1 : F[X]) ≠ 0 := by
    simpa only [C_1] using X_pow_sub_C_ne_zero hk (1 : F)
  have he := congrArg (fun f : F[X] => f.rootMultiplicity (-1)) (positive_divisor_mod hN hn F)
  rw [rootMultiplicity_mul (mul_ne_zero hq (by simpa using X_sub_C_ne_zero (1 : F))),
    rootMultiplicity_eq_zero hlin,add_zero,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hXk),
    rootMultiplicity_eq_zero hpow,zero_add,
    X_pow_sub_one_multiplicity_minus_one hp hp2 hk hke F] at he
  exact he

theorem positive_prime_divisor_inertia_fiber {N k n p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hN : p ∣ N+1)
    (hk : 0 < k) (hke : Even k) (hn : k ≤ n)
    {K : Type*} [Field K] [NumberField K]
    [Fact (((ThreeTerm.overQ (integral N k n).reverse).map (algebraMap ℚ K)).Splits)]
    (hs : (ThreeTerm.overQ (integral N k n).reverse).Separable)
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : (p : 𝓞 K) ∈ P) :
    ∃ S : Set ((ThreeTerm.overQ (integral N k n).reverse).rootSet K),
      IsFixedBlock (P.inertia Gal(K/ℚ)) S ∧ S.ncard = p^(padicValNat p k) := by
  let F := 𝓞 K ⧸ P
  let : Field F := Ideal.Quotient.field P
  let ρ : 𝓞 K →+* F := Ideal.Quotient.mk P
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast ρ p,Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  obtain ⟨S,hS,hc⟩ := inertia_reduction_fiber (integral_reverse_monic N hk hn) hs P (-1)
  exact ⟨S,hS,hc.trans
    (positive_prime_divisor_multiplicity_minus_one hp hp2 hN hk hke hn F)⟩

/-- The reduction fiber is nonempty and has cardinality coprime to the
long ramified degree, including indices divisible by the residue prime. -/
theorem positive_prime_divisor_inertia_coprime_fiber {N k n p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hN : p ∣ N+1)
    (hk : 0 < k) (hke : Even k) (hn : k ≤ n) (hc : k.Coprime (n+1))
    {K : Type*} [Field K] [NumberField K]
    [Fact (((ThreeTerm.overQ (integral N k n).reverse).map (algebraMap ℚ K)).Splits)]
    (hs : (ThreeTerm.overQ (integral N k n).reverse).Separable)
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : (p : 𝓞 K) ∈ P) :
    ∃ S : Set ((ThreeTerm.overQ (integral N k n).reverse).rootSet K),
      IsFixedBlock (P.inertia Gal(K/ℚ)) S ∧ 0 < S.ncard ∧ (n+1-k).Coprime S.ncard := by
  obtain ⟨S,hS,hcard⟩ := positive_prime_divisor_inertia_fiber hp hp2 hN hk hke hn hs P hP
  refine ⟨S,hS,?_,?_⟩
  · rw [hcard]
    exact pow_pos hp.pos _
  · rw [hcard]
    by_cases hpk : p ∣ k
    · exact (((Nat.coprime_sub_self_left (by omega : k ≤ n+1)).mpr hc.symm).of_dvd_right
        hpk).pow_right _
    · rw [padicValNat.eq_zero_of_not_dvd hpk,pow_zero]
      exact Nat.coprime_one_right _

end TaylorGalois.Tail

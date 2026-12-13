import TaylorGalois.TailThreeFourOrbits
import TaylorGalois.TailPrimeMultiplicity
import TaylorGalois.TailPrimeOrbitGeneral

/-!
# The long inertia orbit at a prime-power final coefficient

The root equation gives order `e/m`. Its reduced denominator divides
the actual inertia orbit length. Reduction contains exactly `m` roots
above zero, so they form one orbit whenever `m` and `e` are coprime.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial Finset IsDedekindDomain Reciprocal MulAction
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
theorem positive_integral_root_relation {N k n : ℕ} (hn : k ≤ n)
    (α : 𝓞 K)
    (ha : (((integral N k n).reverse).map (algebraMap ℤ K)).IsRoot (α : K)) :
    α^(n+1-k)*(α^k+(N : 𝓞 K)) = N+1 := by
  apply RingOfIntegers.coe_injective
  have h := congrArg (fun p : ℤ[X] => (p.map (algebraMap ℤ K)).eval (α : K))
    (integral_reverse_trinomial N hn)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
    eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_one,
    IsRoot.def.mp ha, zero_mul] at h
  simp only [map_mul, map_pow, map_add, map_natCast, map_one]
  have he : (α : K)^(n+1-k)*(α : K)^k = (α : K)^(n+1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  push_cast at h
  linear_combination he - h

theorem positive_prime_power_root_order {N k n p e : ℕ}
    (hp : p.Prime) (he : 0 < e) (hM : N+1=p^e) (hk : 0 < k) (hn : k ≤ n)
    (α : 𝓞 K)
    (ha : (((integral N k n).reverse).map (algebraMap ℤ K)).IsRoot (α : K))
    (P : HeightOneSpectrum (𝓞 K)) (hP : (p : 𝓞 K) ∈ P.asIdeal)
    (hα : α ∈ P.asIdeal) :
    (n+1-k : ℕ)*(orderOfValuation (P.valuation K)).val (α : K) =
      (e : ℤ)*(orderOfValuation (P.valuation K)).val (p : K) := by
  let v := orderOfValuation (P.valuation K)
  have hrel := positive_integral_root_relation hn α ha
  have hα0 : α ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : n+1-k ≠ 0), zero_mul] at hrel
    exact (Nat.cast_ne_zero.mpr (by omega : N+1 ≠ 0)) (by simpa using hrel.symm)
  have hMmem : (N+1 : 𝓞 K) ∈ P.asIdeal := by
    rw [← Nat.cast_add_one, hM, Nat.cast_pow]
    exact P.asIdeal.pow_mem_of_mem hP e he
  have hu : α^k+(N : 𝓞 K) ∉ P.asIdeal := by
    intro hh
    have hN : (N : 𝓞 K) ∈ P.asIdeal := by
      simpa only [add_sub_cancel_left] using
        P.asIdeal.sub_mem hh (P.asIdeal.pow_mem_of_mem hα k hk)
    have h1 : (1 : 𝓞 K) ∈ P.asIdeal := by simpa using P.asIdeal.sub_mem hMmem hN
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one P.asIdeal).mpr h1)
  have hu0 : α^k+(N : 𝓞 K) ≠ 0 := by intro hh; exact hu (hh ▸ P.asIdeal.zero_mem)
  have hαK : (algebraMap (𝓞 K) K) α ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr hα0
  have hvu : v.val ((α : K)^k+(N : K)) = 0 := by
    simpa only [map_add, map_pow, map_natCast] using order_eq_zero_of_not_mem P hu
  have hvM : v.val ((N : K)+1) = (e : ℤ)*v.val (p : K) := by
    have hc : (N : K)+1 = (p : K)^e := by exact_mod_cast hM
    rw [hc, v.pow_eq (Nat.cast_ne_zero.mpr hp.ne_zero)]
  have hh := congrArg (fun x : 𝓞 K => v.val (x : K)) hrel
  simp only [map_mul, map_pow, map_add, map_natCast, map_one] at hh
  rw [v.mul (pow_ne_zero _ hαK)
    (by exact_mod_cast hu0), v.pow_eq hαK, hvu, add_zero, hvM] at hh
  exact hh

theorem positive_prime_divisor_zero_multiplicity {N k n p : ℕ}
    (hN : p ∣ N+1) (hk : 0 < k) (hn : k ≤ n)
    (F : Type*) [Field F] [CharP F p] :
    ((integral N k n).reverse.map (algebraMap ℤ F)).rootMultiplicity 0 = n+1-k := by
  have hq : ((integral N k n).reverse.map (algebraMap ℤ F)) ≠ 0 :=
    map_monic_ne_zero (integral_reverse_monic N hk hn)
  have hXk : (X^k-1 : F[X]) ≠ 0 := by
    simpa only [C_1] using X_pow_sub_C_ne_zero hk (1 : F)
  have hh := congrArg (fun f : F[X] => f.rootMultiplicity 0) (positive_divisor_mod hN hn F)
  have hlin : ¬ (X-1 : F[X]).IsRoot 0 := by simp [IsRoot.def]
  have hnon : ¬ (X^k-1 : F[X]).IsRoot 0 := by simp [IsRoot.def, hk.ne']
  rw [rootMultiplicity_mul (mul_ne_zero hq (by simpa using X_sub_C_ne_zero (1 : F))),
    rootMultiplicity_eq_zero hlin, add_zero,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hXk),
    rootMultiplicity_eq_zero hnon, add_zero] at hh
  exact hh.trans (by simpa only [C_0, sub_zero] using
    rootMultiplicity_X_sub_C_pow (0 : F) (n+1-k))

theorem positive_prime_power_reduction_count {N k n p e : ℕ}
    (hp : p.Prime) (he : 0 < e) (hM : N+1=p^e) (hk : 0 < k) (hn : k ≤ n)
    (hs : (ThreeTerm.overQ (integral N k n).reverse).Separable)
    (hK : ((ThreeTerm.overQ (integral N k n).reverse).map (algebraMap ℚ K)).Splits)
    (P : HeightOneSpectrum (𝓞 K)) (hP : (p : 𝓞 K) ∈ P.asIdeal) :
    (univ.filter fun β : (ThreeTerm.overQ (integral N k n).reverse).rootSet K =>
      ThreeTerm.integralRoot (integral_reverse_monic N hk hn) β ∈ P.asIdeal).card = n+1-k := by
  let F := 𝓞 K ⧸ P.asIdeal
  let : Field F := Ideal.Quotient.field P.asIdeal
  let : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk P.asIdeal) p, Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  have hdiv : p ∣ N+1 := hM ▸ dvd_pow_self p he.ne'
  have hfac := ThreeFour.integral_root_reduction_factor (integral_reverse_monic N hk hn) hs hK P
  have hc := fiber_card hfac (0 : F)
  rw [positive_prime_divisor_zero_multiplicity hdiv hk hn F] at hc
  convert hc using 1
  congr 1
  ext β
  simp only [mem_filter, mem_univ, true_and]
  exact Ideal.Quotient.eq_zero_iff_mem.symm.trans eq_comm

theorem positive_prime_power_long_orbit [IsGalois ℚ K] {N k n p e : ℕ}
    (hp : p.Prime) (he : 0 < e) (hM : N+1=p^e) (hk : 0 < k) (hn : k ≤ n)
    (hc : (n+1-k).Coprime e)
    (hs : (ThreeTerm.overQ (integral N k n).reverse).Separable)
    (hK : ((ThreeTerm.overQ (integral N k n).reverse).map (algebraMap ℚ K)).Splits)
    (P : HeightOneSpectrum (𝓞 K)) (hP : (p : 𝓞 K) ∈ P.asIdeal)
    (β : (ThreeTerm.overQ (integral N k n).reverse).rootSet K)
    (hβ : ThreeTerm.integralRoot (integral_reverse_monic N hk hn) β ∈ P.asIdeal) :
    (orbit (P.asIdeal.inertia Gal(K/ℚ)) β).ncard = n+1-k := by
  let hm := integral_reverse_monic N hk hn
  have hsub : orbit (P.asIdeal.inertia Gal(K/ℚ)) β ⊆
      {γ | ThreeTerm.integralRoot hm γ ∈ P.asIdeal} := by
    rintro γ ⟨σ,rfl⟩
    change ThreeTerm.integralRoot hm ((σ : Gal(K/ℚ)) • β) ∈ P.asIdeal
    rw [ThreeFour.integralRoot_smul]
    have h := P.asIdeal.add_mem (σ.property (ThreeTerm.integralRoot hm β)) hβ
    simpa only [sub_add_cancel] using h
  have hv := positive_prime_power_root_order hp he hM hk hn (ThreeTerm.integralRoot hm β)
    (ThreeFour.root_label_eval hm β) P hP hβ
  have hd := inertia_orbit_dvd_of_order hp hc P hP (β : K) (0 : ℚ)
    (by simpa only [map_zero, sub_zero, ThreeFour.integralRoot_val] using hv)
  rw [← root_orbit_card_eq (f := ThreeTerm.overQ (integral N k n).reverse) _ β] at hd
  apply le_antisymm
  · apply (Set.ncard_le_ncard hsub).trans_eq
    rw [ThreeFour.ncard_pred, positive_prime_power_reduction_count hp he hM hk hn hs hK P hP]
  · exact Nat.le_of_dvd ((Set.ncard_pos).mpr ⟨β,mem_orbit_self β⟩) hd

theorem positive_prime_power_inertia_orbit {N k n p e : ℕ}
    (hp : p.Prime) (he : 0 < e) (hM : N+1=p^e) (hk : 0 < k) (hn : k ≤ n)
    (hc : (n+1-k).Coprime e)
    (hs : (ThreeTerm.overQ (integral N k n).reverse).Separable) :
    InertiaOrbitLength (ThreeTerm.overQ (integral N k n).reverse) p (n+1-k) := by
  let q := ThreeTerm.overQ (integral N k n).reverse
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Normal ℚ L := SplittingField.instNormal q
  let : IsGalois ℚ L := ⟨⟩
  obtain ⟨P,hP⟩ := prime_above L hp
  have hpP : (p : 𝓞 L) ∈ P.asIdeal := (hP p).mpr dvd_rfl
  have hcount := positive_prime_power_reduction_count hp he hM hk hn hs (SplittingField.splits q) P hpP
  obtain ⟨β,hβ⟩ := card_pos.mp (hcount.symm ▸ (by omega : 0 < n+1-k))
  exact ⟨β,P.asIdeal,P.isPrime,hpP,positive_prime_power_long_orbit hp he hM hk hn hc hs
    (SplittingField.splits q) P hpP β (mem_filter.mp hβ).2⟩

end TaylorGalois.Tail

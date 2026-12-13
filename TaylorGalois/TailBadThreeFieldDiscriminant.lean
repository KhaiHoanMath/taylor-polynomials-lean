import TaylorGalois.TailBadThreeInertia
import TaylorGalois.TailBadThreeDerivative
import TaylorGalois.TailDifferentWitness
import TaylorGalois.TailLocalDifferent
import TaylorGalois.TailPrimeThreeSurplusCriterion

/-!
# The field-discriminant exponent at the coefficient prime three

For a multiplier divisible by three but not by nine, the derivative of
the trinomial gives a prime times a local unit, except at a reduced
root of multiplicity two. That exceptional fiber is tame. Summing the
actual local different exponents therefore costs at most the field
degree, including when the integral power order is not maximal.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial Finset IntermediateField UniqueFactorizationMonoid
open scoped Classical

theorem positive_bad_three_root_field_discr_bound
    {N k n : ℕ} (hN : 3 ∣ N) (h9N : ¬9 ∣ N) (hk : 0 < k) (hn : k ≤ n)
    (hc : (n+1).Coprime k) (ho : Odd (n+1))
    (hs : (ThreeTerm.overQ (integral N k n).reverse).Separable) :
    RootFieldDiscrBound (ThreeTerm.overQ (integral N k n).reverse) 3 0 := by
  let f := (integral N k n).reverse
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Normal ℚ L := SplittingField.instNormal q
  let : IsGalois ℚ L := ⟨⟩
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  have hm : f.Monic := integral_reverse_monic N hk hn
  intro β
  let K := ℚ⟮(β : L)⟯
  let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis
    (IsIntegral.of_finite ℚ (β : L))
  have hi : IsIntegral ℤ pb.gen := by
    apply (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
    exact (ThreeTerm.integralRoot hm β).property
  let α : 𝓞 K := ⟨pb.gen,hi⟩
  have hαgen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K α} = ⊤ :=
    pb.adjoin_gen_eq_top
  have hαmap : algebraMap (𝓞 K) (𝓞 L) α = ThreeTerm.integralRoot hm β := by
    apply RingOfIntegers.coe_injective
    rfl
  have hroot : aeval α f = 0 := by
    apply RingOfIntegers.coe_injective
    rw [← aeval_algebraMap_apply,map_zero]
    change aeval pb.gen f = 0
    apply (algebraMap K L).injective
    rw [← aeval_algebraMap_apply,map_zero]
    change aeval (β : L) f = 0
    rw [← aeval_map_algebraMap ℚ]
    exact (mem_rootSet.mp β.property).2
  let R : ℤ[X] := X^(n+1)+C (N:ℤ)*X^(n+1-k)-C (N+1:ℤ)
  have hR : aeval α R = 0 := by
    rw [show R = f*(X-1) from (integral_reverse_trinomial N hn).symm,
      map_mul,hroot,zero_mul]
  have hrel : α^(n+1)+(N:𝓞 K)*α^(n+1-k) = (N:𝓞 K)+1 := by
    simpa only [R,map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C,
      map_natCast,map_add,map_one,sub_eq_zero] using hR
  have hdifferent : aeval α R.derivative ∈ differentIdeal ℤ (𝓞 K) :=
    aeval_derivative_mem_different_of_root α hαgen R hR
  have hq0 : (Ideal.span {(3:ℤ)} : Ideal ℤ) ≠ ⊥ := by simp
  let : (Ideal.span {(3:ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (3:ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_three)
  let : (Ideal.span {(3:ℤ)} : Ideal ℤ).IsMaximal :=
    (inferInstance : (Ideal.span {(3:ℤ)} : Ideal ℤ).IsPrime).isMaximal hq0
  let T := IsDedekindDomain.primesOverFinset (Ideal.span {(3:ℤ)}) (𝓞 K)
  have hlocal (P : Ideal (𝓞 K)) (hPT : P ∈ T) :
      (normalizedFactors (differentIdeal ℤ (𝓞 K))).count P ≤ P.ramificationIdx ℤ := by
    have hPdata := (IsDedekindDomain.mem_primesOverFinset_iff hq0 (𝓞 K)).mp hPT
    let : P.IsPrime := hPdata.1
    let : P.LiesOver (Ideal.span {(3:ℤ)}) := hPdata.2
    have hpP : (3:𝓞 K) ∈ P := by
      simpa only [map_ofNat] using
        (Ideal.mem_of_liesOver P (Ideal.span {(3:ℤ)}) (3:ℤ)).mp
          (Ideal.mem_span_singleton_self _)
    have hNmem : (N:𝓞 K) ∈ P := by
      obtain ⟨a,ha⟩ := hN
      have heq : (N:𝓞 K) = (3:𝓞 K)*(a:𝓞 K) := by exact_mod_cast ha
      rw [heq]
      exact P.mul_mem_right _ hpP
    have hαnot : α ∉ P := by
      intro hαP
      have hMmem : (N:𝓞 K)+1 ∈ P := by
        rw [←hrel]
        exact P.add_mem (P.pow_mem_of_mem hαP (n+1) (by omega))
          (P.mul_mem_left _ (P.pow_mem_of_mem hαP (n+1-k) (by omega)))
      have h1 : (1:𝓞 K) ∈ P := by simpa using P.sub_mem hMmem hNmem
      exact hPdata.1.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
    by_cases h3A : 3 ∣ n+1
    · let u : 𝓞 K := α^(n-k)*((((n+1)/3:ℕ):𝓞 K)*α^k+
        ((N/3:ℕ):𝓞 K)*(n+1-k:ℕ))
      have hder : aeval α R.derivative = (3:𝓞 K)*u :=
        positive_trinomial_aeval_derivative_three α hn hN h3A
      by_cases hu : u ∈ P
      · have hP0 : P ≠ ⊥ := by
          intro h
          have hz : (3:𝓞 K) = 0 := Ideal.mem_bot.mp (h ▸ hpP)
          norm_num at hz
        let : P.IsMaximal := hPdata.1.isMaximal hP0
        obtain ⟨J,hJ,hJP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
          (S := 𝓞 L) P
        let : J.IsMaximal := hJ
        let : J.LiesOver P := hJP
        have hpJ : (3:𝓞 L) ∈ J := by
          simpa only [map_ofNat] using (Ideal.mem_of_liesOver J P (3:𝓞 K)).mp hpP
        have huJ := (Ideal.mem_of_liesOver J P u).mp hu
        dsimp only [u] at huJ
        simp only [map_mul,map_pow,map_add,map_natCast,hαmap] at huJ
        have he := bad_three_ramification_le_two hN h9N hk hn hc ho h3A hs J hpJ β huJ
        rw [←J.over_def P] at he
        have htame : ¬3 ∣ P.ramificationIdx ℤ := by
          intro h
          have hle := Nat.le_of_dvd (P.ramificationIdx_pos ℤ) h
          omega
        have hd := local_different_bound Nat.prime_three K P hPT
        rw [padicValNat.eq_zero_of_not_dvd htame,mul_zero,add_zero] at hd
        exact hd.trans (Nat.sub_le _ _)
      · exact different_count_le_ramification_of_derivative
          Nat.prime_three P hPdata.1 hpP α hαgen R hR u hu hder
    · have hAnot : (n+1:𝓞 K) ∉ P := by
        intro hA
        apply h3A
        apply Int.natCast_dvd_natCast.mp
        apply Ideal.mem_span_singleton.mp
        rw [←Places.over_span Nat.prime_three P hpP]
        simpa only [Ideal.mem_under,map_natCast,map_add,map_one,
          Nat.cast_add,Nat.cast_one] using hA
      have hdnot : aeval α R.derivative ∉ P := by
        intro hd
        rw [show aeval α R.derivative =
          (n+1:𝓞 K)*α^n+(N:𝓞 K)*(n+1-k:ℕ)*α^(n-k) from
            positive_trinomial_aeval_derivative α hn] at hd
        have hsecond : (N:𝓞 K)*(n+1-k:ℕ)*α^(n-k) ∈ P :=
          P.mul_mem_right _ (P.mul_mem_right _ hNmem)
        have hfirst : (n+1:𝓞 K)*α^n ∈ P := by simpa using P.sub_mem hd hsecond
        exact (hPdata.1.mem_or_mem hfirst).elim hAnot
          (fun h => hαnot (hPdata.1.mem_of_pow_mem n h))
      exact different_count_le_ramification_of_witness Nat.prime_three P hPdata.1 hpP
        (aeval α R.derivative) hdnot (Ideal.mul_mem_left _ _ hdifferent)
  change padicValNat 3 (NumberField.discr K).natAbs ≤ Module.finrank ℚ K+0
  rw [Nat.add_zero,field_discriminant_valuation_sum Nat.prime_three]
  calc
    _ ≤ ∑ P ∈ T, P.ramificationIdx ℤ*P.inertiaDeg ℤ :=
      Finset.sum_le_sum (fun P hP => Nat.mul_le_mul_right _ (hlocal P hP))
    _ = Module.finrank ℚ K := ramification_inertia_finset_sum Nat.prime_three

end TaylorGalois.Tail

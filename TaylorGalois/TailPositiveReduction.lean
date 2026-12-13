import TaylorGalois.TailPositiveSymmetric
import TaylorGalois.TailDyadicObstructionCriterion

/-!
# A dyadic inertia-fixed root for odd change indices greater than one

Modulo two the reversed positive section is X^m times a geometric
sum of odd length k. The geometric factor is nonconstant and
separable. A simple reduced root has exactly one integral root label
above it, so the entire inertia group fixes that root.
-/

noncomputable section
namespace TaylorGalois.Tail
open NumberField Polynomial Finset
open scoped Classical

private def geomOver (R : Type*) [Semiring R] (k : ℕ) : R[X] :=
  ∑ i ∈ range k, X^i

private theorem geomOver_coeff (R : Type*) [Semiring R] (k i : ℕ) :
    (geomOver R k).coeff i = if i < k then 1 else 0 := by
  simp [geomOver, finsetSum_coeff, coeff_X_pow]

private theorem geomOver_degree (R : Type*) [Semiring R] [Nontrivial R] {k : ℕ}
    (hk : 0 < k) : (geomOver R k).natDegree = k-1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by
      rw [geomOver_coeff, if_neg (by omega)])
  · rw [geomOver_coeff, if_pos (by omega)]
    exact one_ne_zero

/-- An integral geometric-sum expression for the reversed section. -/
theorem positive_reverse_integral {k n : ℕ} (hn : k ≤ n) :
    (integral 1 k n).reverse =
      C (2 : ℤ)*(∑ i ∈ range (n+1-k), (X : ℤ[X])^i) +
        X^(n+1-k)*(∑ i ∈ range k, (X : ℤ[X])^i) := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [show (Polynomial.map (algebraMap ℤ ℚ) (integral 1 k n).reverse) =
    ThreeTerm.overQ (integral 1 k n).reverse from rfl, integral_reverse_map,
    reverse_positive 1 hn]
  norm_num [geom,Polynomial.map_sum,Polynomial.map_pow,C_ofNat]
  ring

/-- The reduction formula is proved for the integral polynomial. -/
theorem positive_reverse_mod_two {k n : ℕ} (hn : k ≤ n)
    (F : Type*) [Field F] [CharP F 2] :
    (integral 1 k n).reverse.map (algebraMap ℤ F) =
      X^(n+1-k) * ∑ i ∈ range k, (X : F[X])^i := by
  have he : (integral 1 k n).reverse =
      C (2 : ℤ)*geomOver ℤ (n+1-k) + X^(n+1-k)*geomOver ℤ k := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [show (Polynomial.map (algebraMap ℤ ℚ) (integral 1 k n).reverse) =
      ThreeTerm.overQ (integral 1 k n).reverse from rfl, integral_reverse_map,
      reverse_positive 1 hn]
    norm_num [geomOver,geom,Polynomial.map_sum,Polynomial.map_pow,C_ofNat]
    ring
  rw [he]
  simp [geomOver,Polynomial.map_sum,Polynomial.map_pow,
    show (2 : F[X]) = 0 from CharP.cast_eq_zero _ 2]

/-- In any splitting number field, any prime above two fixes at least
one root when k is odd and greater than one. -/
theorem positive_inertia_fixed_root {k n : ℕ} (hk : Odd k) (hk1 : 1 < k) (hn : k ≤ n)
    {L : Type*} [Field L] [NumberField L]
    [hL : Fact (((ThreeTerm.overQ (integral 1 k n).reverse).map (algebraMap ℚ L)).Splits)]
    (hs : (ThreeTerm.overQ (integral 1 k n).reverse).Separable)
    (P : Ideal (𝓞 L)) [P.IsMaximal] (hP : (2 : 𝓞 L) ∈ P) :
    ∃ β : (ThreeTerm.overQ (integral 1 k n).reverse).rootSet L,
      ∀ σ ∈ P.inertia Gal(L/ℚ), σ (β : L) = β := by
  let f := (integral 1 k n).reverse
  let F := 𝓞 L ⧸ P
  let _ := Ideal.Quotient.field P
  let ρ : 𝓞 L →+* F := Ideal.Quotient.mk P
  have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    rw [← map_natCast ρ (2 : ℕ),Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  have hm : f.Monic := by
    apply monic_of_injective (algebraMap ℤ ℚ).injective_int
    change (ThreeTerm.overQ f).Monic
    rw [show ThreeTerm.overQ f = (positive 1 k n).reverse from integral_reverse_map 1 k n]
    exact reverse_positive_monic 1 hk.pos hn
  let r : (ThreeTerm.overQ f).rootSet L → F := fun i => ρ (ThreeTerm.integralRoot hm i)
  have hfac : f.map (algebraMap ℤ F) = ∏ i, (X-C (r i)) := by
    have ha : ρ.comp (algebraMap ℤ (𝓞 L)) = algebraMap ℤ F := by ext; simp
    rw [← ha,← Polynomial.map_map,ThreeTerm.integral_factor hm hs hL.out,Polynomial.map_prod]
    simp only [Polynomial.map_sub,map_X,map_C,r]
  have hred : f.map (algebraMap ℤ F) = X^(n+1-k)*geomOver F k :=
    positive_reverse_mod_two hn F
  have hnon : f.map (algebraMap ℤ F) ≠ 0 := map_monic_ne_zero hm
  have hsplit : (f.map (algebraMap ℤ F)).Splits := by
    rw [hfac]
    exact Splits.prod (fun i _ => by simpa [sub_eq_add_neg] using Splits.X_add_C (-r i))
  have hgsplit : (geomOver F k).Splits := hsplit.of_dvd hnon (by
    rw [hred]
    exact dvd_mul_left _ _)
  have hgdeg : (geomOver F k).natDegree = k-1 := geomOver_degree F hk.pos
  obtain ⟨x,hx⟩ := hgsplit.exists_eval_eq_zero (degree_ne_of_natDegree_ne (p := geomOver F k) (n := 0)
    (by rw [hgdeg]; omega))
  have hg0 : geomOver F k ≠ 0 := by
    intro h
    have h := congrArg (fun f : F[X] => f.coeff 0) h
    rw [geomOver_coeff,if_pos hk.pos,coeff_zero] at h
    exact one_ne_zero h
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, ← coeff_zero_eq_eval_zero, geomOver_coeff, if_pos hk.pos] at hx
    exact one_ne_zero hx
  have hgsep : (geomOver F k).Separable := by
    apply (separable_X_pow_sub_C' 2 k (1 : F) hk.not_two_dvd_nat one_ne_zero).of_dvd
    refine ⟨X-1,?_⟩
    simpa [geomOver] using (geom_sum_mul (X : F[X]) k).symm
  have hmult : (f.map (algebraMap ℤ F)).rootMultiplicity x = 1 := by
    rw [hred,rootMultiplicity_mul (hred ▸ hnon),rootMultiplicity_eq_zero (by
      simp [IsRoot.def,hx0]),zero_add]
    exact le_antisymm (rootMultiplicity_le_one_of_separable hgsep x)
      ((rootMultiplicity_pos hg0).mpr hx)
  have hcard : #(univ.filter fun i => x = r i) = 1 := by rw [fiber_card hfac,hmult]
  obtain ⟨β,hβ⟩ := card_pos.mp (by omega : 0 < #(univ.filter fun i => x = r i))
  have hβr : x = r β := (mem_filter.mp hβ).2
  refine ⟨β,?_⟩
  intro σ hσ
  have hρ : r ((Transfer.act (ThreeTerm.overQ f) L σ) β) = r β := by
    have hi : ThreeTerm.integralRoot hm ((Transfer.act (ThreeTerm.overQ f) L σ) β) =
        σ • ThreeTerm.integralRoot hm β :=
      RingOfIntegers.ext (Gal.galActionHom_restrict (ThreeTerm.overQ f) L σ β)
    unfold r
    rw [hi]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hσ _))
  have heq : (Transfer.act (ThreeTerm.overQ f) L σ) β = β :=
    card_le_one.mp hcard.le _ (by simp [hρ,hβr]) _ hβ
  exact (Gal.galActionHom_restrict (ThreeTerm.overQ f) L σ β).symm.trans
    (congrArg Subtype.val heq)

/-- The inertia-fixed root required by the nonstrict discriminant criterion. -/
theorem positive_dyadic_fixed_root {k n : ℕ} (hk : Odd k) (hk1 : 1 < k) (hn : k ≤ n)
    (hs : (ThreeTerm.overQ (integral 1 k n).reverse).Separable) :
    DyadicFixedRoot (ThreeTerm.overQ (integral 1 k n).reverse) := by
  let q := ThreeTerm.overQ (integral 1 k n).reverse
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have : I.IsPrime := (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp Nat.prime_two)
  obtain ⟨⟨P,hP,hPI⟩⟩ := (inferInstance : Nonempty (I.primesOver (𝓞 L)))
  have htwo : (2 : 𝓞 L) ∈ P := by
    have hi : (2 : ℤ) ∈ I := Ideal.subset_span (by simp)
    rw [P.over_def I,Ideal.mem_under] at hi
    simpa using hi
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at htwo
    norm_num at htwo
  have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
  obtain ⟨β,hβ⟩ := positive_inertia_fixed_root hk hk1 hn hs P htwo
  exact ⟨β,P,hP,htwo,hβ⟩

end TaylorGalois.Tail

import TaylorGalois.Ramification
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.FieldTheory.Normal.Closure

/-!
# Unramifiedness and normal closure

An inertia group fixes an unramified subfield pointwise. Applying the
result to every embedding of the ground field into its normal closure
shows that the latter is unramified too.
-/

namespace TaylorGalois.Places
open NumberField IsDedekindDomain IntermediateField

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    {p : ℕ}

theorem finite_residue {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R]
    (P : Ideal R) [hP : P.IsPrime] (hn : P ≠ ⊥) : Finite P.ResidueField := by
  have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hn hP
  have : Finite (R ⧸ P) := P.finiteQuotientOfFreeOfNeBot hn
  exact Finite.of_surjective _ P.bijective_algebraMap_quotient_residueField.surjective

theorem absolute_card [IsGalois ℚ K] (J : Ideal (𝓞 K)) [J.IsPrime]
    (hJ : J.under ℤ ≠ ⊥) :
    Nat.card (J.inertia Gal(K/ℚ)) = J.ramificationIdx ℤ := by
  have : Finite (J.under ℤ).ResidueField := finite_residue _ hJ
  rw [Ideal.card_inertia_eq_ramificationIdxIn (J.under ℤ),
    Ideal.ramificationIdxIn_eq_ramificationIdx (J.under ℤ) J Gal(K/ℚ)]

theorem relative_card [Algebra F K] [IsGalois F K] (J : Ideal (𝓞 K)) [J.IsPrime]
    (hJ : J.under (𝓞 F) ≠ ⊥) :
    Nat.card (J.inertia Gal(K/F)) = J.ramificationIdx (𝓞 F) := by
  have : Finite (J.under (𝓞 F)).ResidueField := finite_residue _ hJ
  rw [Ideal.card_inertia_eq_ramificationIdxIn (J.under (𝓞 F)),
    Ideal.ramificationIdxIn_eq_ramificationIdx (J.under (𝓞 F)) J Gal(K/F)]

omit [NumberField K] in
theorem over_span (hp : p.Prime) (J : Ideal (𝓞 K)) [J.IsPrime] (hJ : (p : 𝓞 K) ∈ J) :
    J.under ℤ = Ideal.span {(p : ℤ)} := by
  have hpn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hI : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hpn).mpr (Nat.prime_iff_prime_int.mp hp)
  have hm := Ring.DimensionLEOne.maximalOfPrime
    (Submodule.span_singleton_eq_bot.mp.mt hpn) hI
  symm
  apply hm.eq_of_le (Ideal.IsPrime.ne_top (inferInstance : (J.under ℤ).IsPrime))
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under, map_natCast]
  exact hJ

theorem ramifies_iff (hp : p.Prime) (J : Ideal (𝓞 K)) [J.IsPrime] (hJ : (p : 𝓞 K) ∈ J) :
    J.ramificationIdx ℤ ≠ 1 ↔ (p : 𝓞 K) ∈ J ^ 2 := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : J.LiesOver I := ⟨(over_span hp J hJ).symm⟩
  have hI : I ≠ ⊥ := Submodule.span_singleton_eq_bot.mp.mt (by exact_mod_cast hp.ne_zero)
  have he : I.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    simp [I, Ideal.map_span]
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx I J hI,
    Ideal.ramificationIdx'_ne_one_iff (Ideal.map_le_of_le_comap (J.over_def I).le),
    he, Ideal.span_singleton_le_iff_mem]

theorem fixes [Algebra F K] [IsGalois ℚ K] (hp : p.Prime)
    (hu : ∀ P : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ P.asIdeal ^ 2)
    (J : Ideal (𝓞 K)) [J.IsPrime] (hJ : (p : 𝓞 K) ∈ J)
    (σ : Gal(K/ℚ)) (hσ : σ ∈ J.inertia Gal(K/ℚ)) (x : F) :
    σ (algebraMap F K x) = algebraMap F K x := by
  have : IsGalois F K := IsGalois.tower_top_of_isGalois ℚ F K
  let Q := J.under (𝓞 F)
  have hpQ : (p : 𝓞 F) ∈ Q := by
    rw [show Q = J.under (𝓞 F) from rfl, Ideal.mem_under, map_natCast]
    exact hJ
  have hQ : Q ≠ ⊥ := fun he =>
    (Nat.cast_ne_zero.mpr hp.ne_zero) (Ideal.mem_bot.mp (he ▸ hpQ))
  have hi : Q.ramificationIdx ℤ = 1 :=
    by_contra fun hc => hu ⟨Q, inferInstance, hQ⟩ ((ramifies_iff hp Q hpQ).mp hc)
  have h0 : J.under ℤ ≠ ⊥ := by
    rw [over_span hp J hJ]
    exact Submodule.span_singleton_eq_bot.mp.mt (by exact_mod_cast hp.ne_zero)
  let res : Gal(K/F) →* Gal(K/ℚ) := AlgEquiv.restrictScalarsHom ℚ
  have hsub : (J.inertia Gal(K/F)).map res ≤ J.inertia Gal(K/ℚ) := by
    rintro _ ⟨τ,hτ,rfl⟩
    exact hτ
  have he : (J.inertia Gal(K/F)).map res = J.inertia Gal(K/ℚ) := by
    apply Subgroup.eq_of_le_of_card_ge hsub
    rw [Subgroup.card_map_of_injective (show Function.Injective res from
      AlgEquiv.restrictScalars_injective ℚ), absolute_card J h0,
      relative_card J hQ, Ideal.ramificationIdx_tower (R := ℤ) Q J, hi, one_mul]
  rw [← he] at hσ
  obtain ⟨τ,_,rfl⟩ := hσ
  exact τ.commutes x

/-- If p is unramified in F it stays unramified in the normal closure.
The hypothesis refers to every prime above p, including the conjugates. -/
theorem unramified_normalClosure [IsNormalClosure ℚ F K] (hp : p.Prime)
    (hu : ∀ P : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ P.asIdeal ^ 2) :
    ∀ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∉ P.asIdeal ^ 2 := by
  have : Normal ℚ K := IsNormalClosure.normal (K := F)
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  intro P hP
  let J := P.asIdeal
  have hJ : (p : 𝓞 K) ∈ J := Ideal.pow_le_self (by decide : 2 ≠ 0) hP
  have h0 : J.under ℤ ≠ ⊥ := by
    rw [over_span hp J hJ]
    exact Submodule.span_singleton_eq_bot.mp.mt (by exact_mod_cast hp.ne_zero)
  have hcl : normalClosure ℚ F K = ⊤ :=
    (Algebra.IsAlgebraic.isNormalClosure_iff.mp (inferInstance : IsNormalClosure ℚ F K)).2
  have hf : normalClosure ℚ F K ≤ fixedField (J.inertia Gal(K/ℚ)) := by
    apply normalClosure_le_iff.mpr
    intro i y hy
    obtain ⟨x,rfl⟩ := hy
    rw [mem_fixedField_iff]
    intro σ hσ
    let : Algebra F K := i.toRingHom.toAlgebra
    exact fixes hp hu J hJ σ hσ x
  rw [hcl] at hf
  have he : J.inertia Gal(K/ℚ) = ⊥ := by
    apply eq_bot_iff.mpr
    intro σ hσ
    rw [Subgroup.mem_bot]
    ext x
    exact (mem_fixedField_iff _ x).mp (hf (show x ∈ (⊤ : IntermediateField ℚ K) from trivial)) σ hσ
  have h := absolute_card J h0
  rw [he, Subgroup.card_bot] at h
  exact (ramifies_iff hp J hJ).mpr hP h.symm

theorem unramified_above [IsNormalClosure ℚ F K] {n : ℕ}
    (hF : Reciprocal.UnramifiedAbove F n) : Reciprocal.UnramifiedAbove K n :=
  fun p hp hn => unramified_normalClosure hp (hF p hp hn)

end TaylorGalois.Places

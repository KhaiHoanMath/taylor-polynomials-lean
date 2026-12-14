/-
Copyright (c) 2026 Naganori Yamaguchi. All rights reserved.
Released under Apache 2.0 license as described in the file verification/shift_hensel/LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)

Adapted to this project's pinned Lean and Mathlib from NYLL revision
62bbd45d58434d117905b0afd54fd487db8dd101, files
ValuedFieldTheory/Valuation/Henselian/{StandardEtaleLifting,EtaleLifting,CoprimeFactorLifting}.
-/
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing

/-! # Coprime Hensel factor lifting for the shifted discriminant argument -/

noncomputable section
set_option Elab.async false

namespace TaylorGalois.Mittag.Hensel

variable {R : Type*} [CommRing R] {I : Ideal R} [HenselianRing R I]

/-- A point of a standard étale algebra modulo a Henselian ideal lifts to
a point over the original ring. -/
theorem exists_standardEtale_lift
    (P : StandardEtalePair R) (σ : P.Ring →ₐ[R] R ⧸ I) :
    ∃ τ : P.Ring →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp τ = σ := by
  let q : R →ₐ[R] R ⧸ I := Ideal.Quotient.mkₐ R I
  have hσ : P.HasMap (σ P.X) := P.hasMap_X.map σ
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (σ P.X)
  change q a₀ = σ P.X at ha₀
  have hroot : P.f.eval a₀ ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (Polynomial.aeval a₀ P.f) = 0
    rw [← Polynomial.aeval_algHom_apply, ha₀]
    exact hσ.1
  have hsimple : IsUnit (Ideal.Quotient.mk I (P.f.derivative.eval a₀)) := by
    change IsUnit (q (Polynomial.aeval a₀ P.f.derivative))
    rw [← Polynomial.aeval_algHom_apply, ha₀]
    exact StandardEtalePair.HasMap.isUnit_derivative_f P hσ
  obtain ⟨a, ha, hacongr⟩ := HenselianRing.is_henselian P.f P.monic_f a₀ hroot hsimple
  have hqa : q a = σ P.X := by
    exact (Ideal.Quotient.eq.mpr hacongr).trans ha₀
  have hdenom : IsUnit (Polynomial.aeval a P.g) := by
    let : IsLocalHom (Ideal.Quotient.mk I) :=
      isLocalHom_of_le_jacobson_bot I HenselianRing.jac
    apply IsUnit.of_map (Ideal.Quotient.mk I)
    change IsUnit (q (Polynomial.aeval a P.g))
    rw [← Polynomial.aeval_algHom_apply, hqa]
    exact hσ.2
  have haP : P.HasMap a := ⟨ha, hdenom⟩
  refine ⟨P.lift a haP, ?_⟩
  apply P.hom_ext
  rw [AlgHom.comp_apply, P.lift_X]
  exact hqa

/-- A residue point of an algebra admitting a standard étale presentation
lifts over a Henselian pair. -/
theorem exists_isStandardEtale_lift
    {S : Type*} [CommRing S] [Algebra R S] [Algebra.IsStandardEtale R S]
    (σ : S →ₐ[R] R ⧸ I) :
    ∃ τ : S →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp τ = σ := by
  let P : StandardEtalePresentation R S :=
    Classical.choice (inferInstance : Nonempty (StandardEtalePresentation R S))
  obtain ⟨τ, hτ⟩ := exists_standardEtale_lift P.P
    (σ.comp P.equivRing.symm.toAlgHom)
  refine ⟨τ.comp P.equivRing.toAlgHom, ?_⟩
  apply AlgHom.ext
  intro s
  change Ideal.Quotient.mk I (τ (P.equivRing s)) = σ s
  calc
    Ideal.Quotient.mk I (τ (P.equivRing s)) =
        σ (P.equivRing.symm (P.equivRing s)) := DFunLike.congr_fun hτ (P.equivRing s)
    _ = σ s := congrArg σ (P.equivRing.symm_apply_apply s)

end TaylorGalois.Mittag.Hensel

namespace TaylorGalois.Mittag.Hensel

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {I : Ideal R} [I.IsMaximal] [HenselianRing R I] [Algebra.Etale R S]

/-- A residue point of an etale algebra over a Henselian local pair lifts
to an actual point over the base ring. -/
theorem exists_etale_lift (σ : S →ₐ[R] R ⧸ I) :
    ∃ τ : S →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp τ = σ := by
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  let Q : Ideal S := RingHom.ker σ.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime σ.toRingHom
  obtain ⟨s, hs, hstandard⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
  have : Algebra.IsStandardEtale R (Localization.Away s) := hstandard
  have hsunit : IsUnit (σ s) := isUnit_iff_ne_zero.mpr (show σ s ≠ 0 from hs)
  let σloc : Localization.Away s →ₐ[R] R ⧸ I :=
    IsLocalization.Away.liftAlgHom (f := σ) s hsunit
  obtain ⟨τloc, hτloc⟩ := exists_isStandardEtale_lift σloc
  refine ⟨τloc.comp (IsScalarTower.toAlgHom R S (Localization.Away s)), ?_⟩
  apply AlgHom.ext
  intro x
  have hx := congrArg (fun f : Localization.Away s →ₐ[R] R ⧸ I =>
    f (algebraMap S (Localization.Away s) x)) hτloc
  change Ideal.Quotient.mk I (τloc (algebraMap S (Localization.Away s) x)) = σ x
  exact hx.trans (IsLocalization.Away.lift_eq s hsunit x)

end TaylorGalois.Mittag.Hensel

namespace TaylorGalois.Mittag.Hensel

open Polynomial

variable {R : Type*} [CommRing R] {I : Ideal R} [I.IsMaximal] [HenselianRing R I]

/-- A coprime monic factorization modulo a maximal Henselian ideal lifts to
a coprime monic factorization over the base ring with the same degrees. -/
theorem exists_coprime_factor_lift
    (f : R[X]) (gbar hbar : (R ⧸ I)[X])
    (hf : f.Monic) (hgbar : gbar.Monic) (hhbar : hbar.Monic)
    (hfac : f.map (Ideal.Quotient.mk I) = gbar * hbar)
    (hcop : IsCoprime gbar hbar) :
    ∃ g h : R[X], g.Monic ∧ h.Monic ∧ f = g * h ∧
      g.natDegree = gbar.natDegree ∧ h.natDegree = hbar.natDegree ∧
      g.map (Ideal.Quotient.mk I) = gbar ∧ h.map (Ideal.Quotient.mk I) = hbar ∧
      IsCoprime g h := by
  have : Nontrivial (R ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsMaximal.ne_top (inferInstance : I.IsMaximal))
  have hn : f.natDegree = gbar.natDegree + hbar.natDegree := by
    calc
      f.natDegree = (f.map (Ideal.Quotient.mk I)).natDegree :=
        (hf.natDegree_map (Ideal.Quotient.mk I)).symm
      _ = gbar.natDegree + hbar.natDegree := by
        rw [hfac, hgbar.natDegree_mul hhbar]
  let p : MonicDegreeEq R f.natDegree := MonicDegreeEq.mk f hf rfl
  let g₀ : MonicDegreeEq (R ⧸ I) gbar.natDegree := MonicDegreeEq.mk gbar hgbar rfl
  let h₀ : MonicDegreeEq (R ⧸ I) hbar.natDegree := MonicDegreeEq.mk hbar hhbar rfl
  let c : { q : MonicDegreeEq (R ⧸ I) gbar.natDegree ×
      MonicDegreeEq (R ⧸ I) hbar.natDegree //
      q.1.1 * q.2.1 = p.1.map (algebraMap R (R ⧸ I)) ∧ IsCoprime q.1.1 q.2.1 } :=
    ⟨(g₀, h₀), hfac.symm, hcop⟩
  let σ : UniversalCoprimeFactorizationRing gbar.natDegree hbar.natDegree hn p →ₐ[R]
      R ⧸ I :=
    (UniversalCoprimeFactorizationRing.homEquiv (R ⧸ I)
      gbar.natDegree hbar.natDegree hn p).symm c
  obtain ⟨τ, hτ⟩ := exists_etale_lift σ
  let factors := UniversalCoprimeFactorizationRing.homEquiv R
    gbar.natDegree hbar.natDegree hn p τ
  have hres : (UniversalCoprimeFactorizationRing.homEquiv (R ⧸ I)
      gbar.natDegree hbar.natDegree hn p ((Ideal.Quotient.mkₐ R I).comp τ)).1 = c.1 := by
    rw [hτ]
    exact congrArg Subtype.val
      ((UniversalCoprimeFactorizationRing.homEquiv (R ⧸ I)
        gbar.natDegree hbar.natDegree hn p).apply_symm_apply c)
  have hg : factors.1.1.1.map (Ideal.Quotient.mk I) = gbar := by
    have heq := UniversalCoprimeFactorizationRing.homEquiv_comp_fst R
      gbar.natDegree hbar.natDegree hn p τ (Ideal.Quotient.mkₐ R I)
    have hfst := congrArg (fun q => q.1.1) hres
    rw [heq] at hfst
    exact hfst
  have hh : factors.1.2.1.map (Ideal.Quotient.mk I) = hbar := by
    have heq := UniversalCoprimeFactorizationRing.homEquiv_comp_snd R
      gbar.natDegree hbar.natDegree hn p τ (Ideal.Quotient.mkₐ R I)
    have hsnd := congrArg (fun q => q.2.1) hres
    rw [heq] at hsnd
    exact hsnd
  refine ⟨factors.1.1.1, factors.1.2.1, factors.1.1.monic, factors.1.2.monic,
    ?_, ?_, ?_, hg, hh, factors.2.2⟩
  · simpa only [Algebra.algebraMap_self, Polynomial.map_id, p, MonicDegreeEq.mk_coe]
      using factors.2.1.symm
  · exact ((factors.1.1.monic.natDegree_map (Ideal.Quotient.mk I)).symm).trans
      (congrArg Polynomial.natDegree hg)
  · exact ((factors.1.2.monic.natDegree_map (Ideal.Quotient.mk I)).symm).trans
      (congrArg Polynomial.natDegree hh)

end TaylorGalois.Mittag.Hensel

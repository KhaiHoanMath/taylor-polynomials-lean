import TaylorGalois.RandomJointDivisors
import Mathlib.Data.ZMod.QuotientRing

/-!
# Uniform weak mixing for simultaneous polynomial congruences

The same coefficient is shared by all residue fields. Chinese remainders
identify the product of its scalar characters with one character modulo
the product of the pairwise coprime moduli. A positive interval law has a
strict Fourier gap for this finite cyclic group. Every nontrivial tuple
of quotient characters contracts at least once in each block whose
length bounds all quotient degrees.

The resulting joint discrepancy bound is β^(n/D), uniformly in all monic
quotient polynomials with unit constant coefficients and degree at most D.
No independence of the reductions is assumed.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

section CRT
variable {I : Type*} [Fintype I] (q : I → ℕ)
    (hc : Pairwise fun i j => (q i).Coprime (q j))
    {R : I → Type*} [∀ i, AddCommGroup (R i)] [∀ i, Module (ZMod (q i)) (R i)]

/-- A tuple of scalar characters is one character modulo the product modulus. -/
def crtScalarCharacter (ψ : ∀ i, AddChar (R i) ℂ) (x : ∀ i, R i) :
    AddChar (ZMod (∏ i, q i)) ℂ :=
  (productCharacter fun i => scalarCharacter (P := q i) (ψ i) (x i)).compAddMonoidHom
    (ZMod.prodEquivPi q hc).toAddMonoidHom

theorem crtScalarCharacter_natCast (ψ : ∀ i, AddChar (R i) ℂ) (x : ∀ i, R i) (a : ℕ) :
    crtScalarCharacter q hc ψ x (a : ZMod (∏ i, q i)) = ∏ i, ψ i (a • x i) := by
  change (∏ i, ψ i (((ZMod.prodEquivPi q hc) (a : ZMod (∏ i, q i))) i • x i)) = _
  rw [map_natCast]
  simp only [Pi.natCast_apply, Nat.cast_smul_eq_nsmul]

/-- Surjectivity in Chinese remainders prevents cancellation between distinct moduli. -/
theorem crtScalarCharacter_ne_zero (ψ : ∀ i, AddChar (R i) ℂ) (x : ∀ i, R i)
    (hx : ∃ i, ψ i (x i) ≠ 1) : crtScalarCharacter q hc ψ x ≠ 0 := by
  intro he
  have hprod : productCharacter (fun i => scalarCharacter (P := q i) (ψ i) (x i)) = 0 := by
    ext y
    obtain ⟨a,rfl⟩ := (ZMod.prodEquivPi q hc).surjective y
    exact DFunLike.congr_fun he a
  have htuple : (fun i => scalarCharacter (P := q i) (ψ i) (x i)) = 0 :=
    productCharacter_injective (hprod.trans productCharacter_zero.symm)
  obtain ⟨i,hi⟩ := hx
  exact scalarCharacter_ne_zero (P := q i) (ψ i) hi (congrFun htuple i)

include hc in
/-- A scalar gap modulo the product modulus controls a joint character factor. -/
theorem joint_scalar_transform_bound {L : ℕ} {p : Fin L → ℝ} {β : ℝ}
    (hgap : ∀ χ : AddChar (ZMod (∏ i, q i)) ℂ, χ ≠ 0 →
      ‖coefficientTransform p (residueLetter (P := ∏ i, q i)) χ‖ ≤ β)
    (ψ : ∀ i, AddChar (R i) ℂ) (x : ∀ i, R i) (hx : ∃ i, ψ i (x i) ≠ 1) :
    ‖∑ a : Fin L, (p a : ℂ) * ∏ i, ψ i ((a.val+1) • x i)‖ ≤ β := by
  have hh := hgap (crtScalarCharacter q hc ψ x) (crtScalarCharacter_ne_zero q hc ψ x hx)
  simpa only [coefficientTransform, residueLetter, crtScalarCharacter_natCast] using hh

end CRT

section Quotients
variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, NeZero (q i)]
    (hc : Pairwise fun i j => (q i).Coprime (q j))
    {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    {β : ℝ} (hβ : 0 ≤ β)
    (hgap : ∀ χ : AddChar (ZMod (∏ i, q i)) ℂ, χ ≠ 0 →
      ‖coefficientTransform p (residueLetter (P := ∏ i, q i)) χ‖ ≤ β)
    (f : ∀ i, (ZMod (q i))[X]) (hf : ∀ i, (f i).Monic)
    (h0 : ∀ i, IsUnit ((f i).coeff 0))
    {D : ℕ} (hd : ∀ i, (f i).natDegree ≤ D)

include hc hp hs hβ hgap hf h0 hd

/-- Any nontrivial tuple of quotient characters contracts once per D coefficients. -/
theorem joint_character_product_le (ψ : ∀ i, AddChar (AdjoinRoot (f i)) ℂ)
    (hψ : ψ ≠ 0) (n : ℕ) :
    (∏ j : Fin n, ‖∑ a : Fin L, (p a : ℂ) *
      ∏ i, ψ i ((a.val+1) • (AdjoinRoot.root (f i))^j.val)‖) ≤ β^(n/D) := by
  let : ∀ i, Fintype (AdjoinRoot (f i)) := fun i =>
    Module.fintypeOfFintype (AdjoinRoot.powerBasis' (hf i)).basis
  let v : ℕ → ℝ := fun j => ‖∑ a : Fin L, (p a : ℂ) *
    ∏ i, ψ i ((a.val+1) • (AdjoinRoot.root (f i))^j)‖
  have hnontrivial : ∃ i, ψ i ≠ 0 := by
    by_contra! hall
    exact hψ (funext hall)
  obtain ⟨i,hi⟩ := hnontrivial
  have hv0 (j : ℕ) : 0 ≤ v j := norm_nonneg _
  have hv1 (j : ℕ) : v j ≤ 1 := by
    simpa only [v, coefficientTransform, productCharacter_apply] using
      coefficientTransform_norm_le_one hp hs
        (fun (a : Fin L) i => (a.val+1) • (AdjoinRoot.root (f i))^j) (productCharacter ψ)
  have hvblock (r : ℕ) : ∃ j < D, v (r*D+j) ≤ β := by
    obtain ⟨j,hj⟩ := polynomial_quotient_character_block (hf i) (h0 i) (ψ i) hi (r*D)
    refine ⟨j.val, j.isLt.trans_le (hd i), ?_⟩
    exact joint_scalar_transform_bound q hc hgap ψ
      (fun k => (AdjoinRoot.root (f k))^(r*D+j.val)) ⟨i,hj⟩
  change (∏ j : Fin n, v j.val) ≤ β^(n/D)
  rw [Fin.prod_univ_eq_prod_range v n]
  exact product_range_le_pow_div v D n hβ hv0 hv1 hvblock

/-- Joint polynomial remainder discrepancy, with an explicit supplied scalar Fourier gap. -/
theorem jointRemainderProbability_discrepancy_le_of_gap (n : ℕ)
    (C : ∀ i, (ZMod (q i))[X]) :
    |jointRemainderProbability q p n f C - (∏ i, (q i : ℝ)^(f i).natDegree)⁻¹| ≤
      β^(n/D) := by
  let : ∀ i, Fintype (AdjoinRoot (f i)) := fun i =>
    Module.fintypeOfFintype (AdjoinRoot.powerBasis' (hf i)).basis
  have hh : |sumProbability (fun _ : Fin n => p)
      (fun j a i => (a.val+1) • (AdjoinRoot.root (f i))^j.val)
      (fun i => AdjoinRoot.mk (f i) (C i) - (AdjoinRoot.root (f i))^n) -
        (Fintype.card (∀ i, AdjoinRoot (f i)) : ℝ)⁻¹| ≤ β^(n/D) := by
    apply sumProbability_discrepancy_le_of_transform_bound (fun _ => hs) _ _
      (pow_nonneg hβ _)
    intro χ hχ
    let ψ := productCharacterEquiv.symm χ
    have he : productCharacter ψ = χ := productCharacterEquiv.apply_symm_apply χ
    have hψ : ψ ≠ 0 := by
      intro hz
      exact hχ (he.symm.trans (hz ▸ productCharacter_zero))
    rw [← he]
    simpa only [coefficientTransform, productCharacter_apply] using
      joint_character_product_le q hc hp hs hβ hgap f hf h0 hd ψ hψ n
  rw [card_jointQuotient q f hf, Nat.cast_prod] at hh
  simpa only [jointRemainderProbability_eq_sumProbability, Nat.cast_pow] using hh

end Quotients

/-- A positive coefficient law gives one strict contraction for every nontrivial joint
character product, uniformly in all quotient tuples and all common degree bounds. -/
theorem positive_law_joint_character_mixing {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, NeZero (q i)]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hL : 2 ≤ L)
    {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧
      ∀ (f : ∀ i, (ZMod (q i))[X]), (∀ i, (f i).Monic) →
        (∀ i, IsUnit ((f i).coeff 0)) → ∀ (D : ℕ), (∀ i, (f i).natDegree ≤ D) →
          ∀ (ψ : ∀ i, AddChar (AdjoinRoot (f i)) ℂ), ψ ≠ 0 → ∀ n : ℕ,
            (∏ j : Fin n, ‖∑ a : Fin L, (p a : ℂ) *
              ∏ i, ψ i ((a.val+1) • (AdjoinRoot.root (f i))^j.val)‖) ≤ β^(n/D) := by
  let : NeZero (∏ i, q i) := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (q i))⟩
  obtain ⟨β,hβ,hβ1,hgap⟩ := exists_residue_spectral_gap (P := ∏ i, q i) hL hp hs
  exact ⟨β,hβ,hβ1,fun f hf h0 D hd ψ hψ n =>
    joint_character_product_le q hc (fun a => (hp a).le) hs hβ hgap f hf h0 hd ψ hψ n⟩

/-- Every positive interval law has one strict contraction constant for all simultaneous
quotients of all degree bounds. Pairwise coprime moduli are the sole CRT hypothesis. -/
theorem positive_law_joint_remainder_mixing {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, NeZero (q i)]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hL : 2 ≤ L)
    {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧
      ∀ (f : ∀ i, (ZMod (q i))[X]), (∀ i, (f i).Monic) →
        (∀ i, IsUnit ((f i).coeff 0)) → ∀ (D : ℕ), (∀ i, (f i).natDegree ≤ D) →
          ∀ (n : ℕ) (C : ∀ i, (ZMod (q i))[X]),
            |jointRemainderProbability q p n f C -
              (∏ i, (q i : ℝ)^(f i).natDegree)⁻¹| ≤ β^(n/D) := by
  let : NeZero (∏ i, q i) := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (q i))⟩
  obtain ⟨β,hβ,hβ1,hgap⟩ := exists_residue_spectral_gap (P := ∏ i, q i) hL hp hs
  exact ⟨β,hβ,hβ1,fun f hf h0 D hd n C =>
    jointRemainderProbability_discrepancy_le_of_gap q hc (fun a => (hp a).le) hs
      hβ hgap f hf h0 hd n C⟩

end TaylorGalois.RandomPolynomial

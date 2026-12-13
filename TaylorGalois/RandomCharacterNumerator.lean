import TaylorGalois.RandomReciprocalRecurrence
import TaylorGalois.RandomJointPhases
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Quotient characters are reciprocal-series numerators

For a monic polynomial H over F_q, the characters of F_q[X]/(H) are in
bijection with numerators of degree less than deg H. The character in the
X^j direction has precisely the (j+1)-st reciprocal-series coefficient as
its scalar Fourier phase. The construction follows the polynomial
recurrence satisfied by the residue class of X.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators PowerSeries Classical

section Scalar
variable {q : ℕ} [NeZero q] {R : Type*} [AddCommGroup R] [Module (ZMod q) R]

/-- Scalar restriction is additive in the vector direction. -/
def scalarCharacterAddHom (ψ : AddChar R ℂ) : R →+ AddChar (ZMod q) ℂ where
  toFun := scalarCharacter ψ
  map_zero' := by ext a; simp
  map_add' x y := by
    ext a
    simp only [scalarCharacter_apply,smul_add,AddChar.map_add_eq_mul,AddChar.add_apply]

/-- The phase of a quotient character is an additive residue-valued map. -/
def scalarPhaseAddHom (ψ : AddChar R ℂ) : R →+ ZMod q :=
  AddChar.zmodAddEquiv.symm.toAddMonoidHom.comp (scalarCharacterAddHom ψ)

@[simp] theorem scalarPhaseAddHom_apply (ψ : AddChar R ℂ) (x : R) :
    scalarPhaseAddHom (q := q) ψ x = scalarPhase ψ x := rfl

/-- Since every scalar is an integer residue, the phase map is linear. -/
def scalarPhaseLinear (ψ : AddChar R ℂ) : R →ₗ[ZMod q] ZMod q where
  toAddHom := (scalarPhaseAddHom (q := q) ψ).toAddHom
  map_smul' a x := by
    change scalarPhaseAddHom (q := q) ψ (a • x) = a • scalarPhaseAddHom (q := q) ψ x
    rw [← ZMod.natCast_zmod_val a,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,map_nsmul]

@[simp] theorem scalarPhaseLinear_apply (ψ : AddChar R ℂ) (x : R) :
    scalarPhaseLinear (q := q) ψ x = scalarPhase ψ x := rfl

@[simp] theorem scalarPhase_zero (x : R) : scalarPhase (q := q) (0 : AddChar R ℂ) x = 0 := by
  have hz : scalarCharacter (P := q) (0 : AddChar R ℂ) x = 0 := by
    ext a
    simp
  simp only [scalarPhase,hz,map_zero]

/-- The phase maps determine the original characters. -/
theorem scalarPhaseLinear_injective : Function.Injective (scalarPhaseLinear (q := q) (R := R)) := by
  intro ψ χ h
  ext x
  have hx : scalarPhase (q := q) ψ x = scalarPhase χ x := DFunLike.congr_fun h x
  have hψ := scalarPhase_apply (q := q) ψ x 1
  rw [hx] at hψ
  simpa only [one_nsmul] using hψ.trans (scalarPhase_apply (q := q) χ x 1).symm

end Scalar

section Cardinality
variable {K : Type*} [Field K] [Fintype K]

/-- Proper numerators are a finite coefficient vector space. -/
instance degreeLTFintype (d : ℕ) : Fintype (degreeLT K d) :=
  Fintype.ofEquiv (Fin d → K) (degreeLTEquiv K d).symm.toEquiv

theorem card_degreeLT (d : ℕ) : Fintype.card (degreeLT K d) = (Fintype.card K)^d := by
  simpa only [Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_congr (degreeLTEquiv K d).toEquiv

end Cardinality

section Numerator
variable {q : ℕ} [Fact q.Prime] (H : (ZMod q)[X])

/-- The quotient relation supplies the full phase recurrence. -/
theorem scalarPhase_root_recurrence (ψ : AddChar (AdjoinRoot H) ℂ) (m : ℕ) :
    ∑ i ∈ range (H.natDegree+1), H.coeff i *
      scalarPhase (q := q) ψ ((AdjoinRoot.root H)^(m+i)) = 0 := by
  let ℓ := scalarPhaseLinear (q := q) ψ
  have hz : (∑ i ∈ range (H.natDegree+1),
      H.coeff i • (AdjoinRoot.root H)^(m+i)) = 0 := by
    calc
      _ = (AdjoinRoot.root H)^m *
          ∑ i ∈ range (H.natDegree+1), H.coeff i • (AdjoinRoot.root H)^i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [pow_add,mul_smul_comm]
      _ = (AdjoinRoot.root H)^m * aeval (AdjoinRoot.root H) H := by rw [aeval_eq_sum_range]
      _ = 0 := by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,mul_zero]
  have h := congrArg ℓ hz
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero,ℓ,scalarPhaseLinear_apply] using h

/-- The proper numerator assigned to a quotient character. -/
def characterNumerator (ψ : AddChar (AdjoinRoot H) ℂ) : degreeLT (ZMod q) H.natDegree :=
  ⟨recurrenceNumerator H.natDegree H
    (fun j => scalarPhase (q := q) ψ ((AdjoinRoot.root H)^j)),
   mem_degreeLT.mpr (recurrenceNumerator_degree _ _ _)⟩

@[simp] theorem characterNumerator_zero : characterNumerator H 0 = 0 := by
  apply Subtype.ext
  have hz : PowerSeries.mk (fun _ : ℕ => (0 : ZMod q)) = 0 := by ext; simp
  simp only [characterNumerator,recurrenceNumerator,scalarPhase_zero,hz,mul_zero,map_zero,
    reflect_zero,ZeroMemClass.coe_zero]

/-- The full expansion of the assigned numerator gives every character phase. -/
theorem characterNumerator_coeff (hH : H.Monic) (ψ : AddChar (AdjoinRoot H) ℂ) (j : ℕ) :
    PowerSeries.coeff (j+1) (reciprocalSeries H.natDegree (characterNumerator H ψ) H) =
      scalarPhase (q := q) ψ ((AdjoinRoot.root H)^j) :=
  recurrenceNumerator_coeff hH rfl _ (scalarPhase_root_recurrence H ψ) j

theorem characterNumerator_injective (hH : H.Monic) :
    Function.Injective (characterNumerator H) := by
  intro ψ χ h
  apply scalarPhaseLinear_injective (q := q)
  apply (AdjoinRoot.powerBasis' hH).basis.ext
  intro i
  rw [(AdjoinRoot.powerBasis' hH).basis_eq_pow]
  change scalarPhase (q := q) ψ ((AdjoinRoot.root H)^i.val) =
    scalarPhase χ ((AdjoinRoot.root H)^i.val)
  rw [← characterNumerator_coeff H hH ψ,← characterNumerator_coeff H hH χ,h]

/-- Every proper numerator occurs, by injectivity and equal finite cardinalities. -/
theorem characterNumerator_bijective (hH : H.Monic) :
    Function.Bijective (characterNumerator H) := by
  let : Fintype (AdjoinRoot H) := Module.fintypeOfFintype (AdjoinRoot.powerBasis' hH).basis
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨characterNumerator_injective H hH,by
    rw [AddChar.card_eq,card_adjoinRoot hH,card_degreeLT,ZMod.card]⟩

/-- The exact quotient-character / proper-numerator correspondence. -/
def characterNumeratorEquiv (hH : H.Monic) :
    AddChar (AdjoinRoot H) ℂ ≃ degreeLT (ZMod q) H.natDegree :=
  Equiv.ofBijective (characterNumerator H) (characterNumerator_bijective H hH)

/-- In the inverse parametrization, the phase is the prescribed reciprocal coefficient. -/
theorem characterNumeratorEquiv_symm_coeff (hH : H.Monic)
    (G : degreeLT (ZMod q) H.natDegree) (j : ℕ) :
    scalarPhase (q := q) ((characterNumeratorEquiv H hH).symm G)
      ((AdjoinRoot.root H)^j) = PowerSeries.coeff (j+1) (reciprocalSeries H.natDegree G H) := by
  rw [← characterNumerator_coeff H hH]
  have he : characterNumerator H ((characterNumeratorEquiv H hH).symm G) = G :=
    (characterNumeratorEquiv H hH).apply_symm_apply G
  rw [he]

end Numerator
end TaylorGalois.RandomPolynomial

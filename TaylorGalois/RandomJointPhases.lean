import TaylorGalois.RandomJointDivisors
import TaylorGalois.RandomFourierLargeSieve

/-!
# Scalar Fourier phases of joint polynomial congruences

Every quotient character gives a scalar character in each power direction.
The finite ZMod character equivalence identifies it with a unique residue.
This converts the exact joint divisor formula to the same interval Fourier
transform used in the four-prime Farey average. The identification of these
residues with reciprocal-series coefficients is a further step.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

/-- Evaluation of the standard ZMod character parametrization on an integer. -/
theorem zmodAddEquiv_natCast {q : ℕ} [NeZero q] (r : ZMod q) (m : ℕ) :
    AddChar.zmodAddEquiv r (m : ZMod q) =
      Fourier26.wave (2*Real.pi*(m : ℝ)*((r.val : ℝ)/q)) := by
  rw [AddChar.zmodAddEquiv_apply]
  change ((AddChar.zmod q r (m : ZMod q)) : ℂ) = _
  have hr : r = ((r.val : ℤ) : ZMod q) := by simp
  have hm : (m : ZMod q) = ((m : ℤ) : ZMod q) := by simp
  conv_lhs => rw [hr,hm,AddChar.zmod_intCast,Circle.coe_exp]
  unfold Fourier26.wave
  congr 1
  push_cast
  ring

/-- The unique residue parametrizing a character in a specified scalar direction. -/
def scalarPhase {q : ℕ} [NeZero q] {R : Type*} [AddCommGroup R]
    [Module (ZMod q) R] (ψ : AddChar R ℂ) (x : R) : ZMod q :=
  AddChar.zmodAddEquiv.symm (scalarCharacter ψ x)

/-- Multiples of a vector have the expected exponential character phase. -/
theorem scalarPhase_apply {q : ℕ} [NeZero q] {R : Type*} [AddCommGroup R]
    [Module (ZMod q) R] (ψ : AddChar R ℂ) (x : R) (m : ℕ) :
    ψ (m • x) = Fourier26.wave
      (2*Real.pi*(m : ℝ)*(((scalarPhase (q := q) ψ x).val : ℝ)/q)) := by
  have h := DFunLike.congr_fun
    (AddChar.zmodAddEquiv.apply_symm_apply (scalarCharacter (P := q) ψ x)) (m : ZMod q)
  rw [zmodAddEquiv_natCast,scalarCharacter_apply,Nat.cast_smul_eq_nsmul] at h
  exact h.symm

private theorem wave_sum {I : Type*} (s : Finset I) (x : I → ℝ) :
    Fourier26.wave (∑ i ∈ s, x i) = ∏ i ∈ s, Fourier26.wave (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [Fourier26.wave]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,Fourier26.wave_add,ih]

/-- A coefficient shared by all the quotient rings has one Fourier factor whose
argument is the sum of its coordinate phases. -/
theorem joint_coefficientTransform {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, NeZero (q i)]
    {R : I → Type*} [∀ i, AddCommGroup (R i)] [∀ i, Module (ZMod (q i)) (R i)]
    (p : Fin L → ℝ) (ψ : ∀ i, AddChar (R i) ℂ) (x : ∀ i, R i) :
    (∑ a : Fin L, (p a : ℂ) * ∏ i, ψ i ((a.val+1) • x i)) =
      intervalFourier p (∑ i, ((scalarPhase (q := q i) (ψ i) (x i)).val : ℝ)/q i) := by
  unfold intervalFourier
  apply sum_congr rfl
  intro a _
  congr 1
  calc
    (∏ i, ψ i ((a.val+1) • x i)) =
        ∏ i, Fourier26.wave (2*Real.pi*(a.val+1 : ℝ)*
          (((scalarPhase (q := q i) (ψ i) (x i)).val : ℝ)/q i)) := by
      apply prod_congr rfl
      intro i _
      simpa only [Nat.cast_add,Nat.cast_one] using
        scalarPhase_apply (q := q i) (ψ i) (x i) (a.val+1)
    _ = _ := by rw [mul_sum,wave_sum]

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, NeZero (q i)]
    (f : ∀ i, (ZMod (q i))[X]) [∀ i, Fintype (AdjoinRoot (f i))]

/-- Exact simultaneous divisor identity with the existing interval Fourier transform. -/
theorem jointRemainderProbability_intervalFourier (hf : ∀ i, (f i).Monic)
    (p : Fin L → ℝ) (n : ℕ) (C : ∀ i, (ZMod (q i))[X]) :
    (jointRemainderProbability q p n f C : ℂ) =
      (∏ i, (q i : ℂ)^(f i).natDegree)⁻¹ *
        ∑ ψ : ∀ i, AddChar (AdjoinRoot (f i)) ℂ,
          (∏ i, ψ i ((AdjoinRoot.root (f i))^n - AdjoinRoot.mk (f i) (C i))) *
            ∏ j : Fin n, intervalFourier p
              (∑ i, ((scalarPhase (q := q i) (ψ i) ((AdjoinRoot.root (f i))^j.val)).val : ℝ)/q i) := by
  rw [jointRemainderProbability_fourier q f hf]
  simp_rw [joint_coefficientTransform q]

/-- The joint divisor discrepancy is bounded by the nontrivial scalar-phase Fourier sum. -/
theorem jointRemainderProbability_interval_discrepancy (hf : ∀ i, (f i).Monic)
    {p : Fin L → ℝ} (hs : ∑ a, p a = 1) (n : ℕ)
    (C : ∀ i, (ZMod (q i))[X]) :
    |jointRemainderProbability q p n f C - (∏ i, (q i : ℝ)^(f i).natDegree)⁻¹| ≤
      (∏ i, (q i : ℝ)^(f i).natDegree)⁻¹ *
        ∑ ψ ∈ (univ : Finset (∀ i, AddChar (AdjoinRoot (f i)) ℂ)).erase 0,
          ∏ j : Fin n, ‖intervalFourier p
            (∑ i, ((scalarPhase (q := q i) (ψ i) ((AdjoinRoot.root (f i))^j.val)).val : ℝ)/q i)‖ := by
  have h := jointRemainderProbability_discrepancy_le q f hf hs n C
  simpa only [joint_coefficientTransform q] using h

end TaylorGalois.RandomPolynomial

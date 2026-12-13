import TaylorGalois.RandomFiniteFourier
import Mathlib.Analysis.Convex.StrictCombination
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Algebra.Module.End

/-!
# A strict Fourier gap for every positive interval law

A positive law on at least two consecutive integers has a strict spectral
gap modulo every fixed positive integer. The same gap controls its images
along every cyclic direction in a Z/PZ module. This supplies a genuine
contraction constant for the polynomial-quotient mixing estimate; no
random-polynomial irreducibility hypothesis is used.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Finset
open scoped BigOperators

variable {P L : ℕ} [NeZero P]

/-- Positive letters, reduced modulo P. -/
def residueLetter (a : Fin L) : ZMod P := (a.val+1 : ℕ)

theorem nontrivial_character_one {ψ : AddChar (ZMod P) ℂ} (hψ : ψ ≠ 0) :
    ψ 1 ≠ 1 := by
  intro h
  apply hψ
  ext a
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective a
  simpa only [nsmul_one,h,one_pow,AddChar.zero_apply] using ψ.map_nsmul_eq_pow n 1

theorem character_one_ne_two {ψ : AddChar (ZMod P) ℂ} (hψ : ψ ≠ 0) :
    ψ 1 ≠ ψ 2 := by
  intro h
  have h0 : ψ 1 ≠ 0 := by
    intro hz
    have hh := ψ.norm_apply (1 : ZMod P)
    rw [hz,norm_zero] at hh
    exact zero_ne_one hh
  apply nontrivial_character_one hψ
  apply mul_left_cancel₀ h0
  calc
    ψ 1 * ψ 1 = ψ (1+1) := (ψ.map_add_eq_mul 1 1).symm
    _ = ψ 1 := by simpa only [one_add_one_eq_two] using h.symm
    _ = ψ 1 * 1 := (mul_one _).symm

/-- Strict convexity detects the two distinct phases at the first two letters. -/
theorem residueTransform_lt_one (hL : 2 ≤ L) {p : Fin L → ℝ}
    (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (ψ : AddChar (ZMod P) ℂ) (hψ : ψ ≠ 0) :
    ‖coefficientTransform p (residueLetter (P := P)) ψ‖ < 1 := by
  let i : Fin L := ⟨0,by omega⟩
  let j : Fin L := ⟨1,by omega⟩
  have hij : ψ (residueLetter i) ≠ ψ (residueLetter j) := by
    simpa [residueLetter,i,j] using character_one_ne_two hψ
  have h := norm_sum_lt_of_strictConvexSpace
    (t := (univ : Finset (Fin L))) (w := p) (z := fun a => ψ (residueLetter a))
    (fun a _ => (hp a).le) hs (mem_univ i) (mem_univ j) hij
    (hp i).ne' (hp j).ne' (fun a _ => (ψ.norm_apply _).le)
  simpa only [coefficientTransform,Complex.real_smul] using h

/-- Finitely many characters turn the pointwise strict inequality into a common gap. -/
theorem exists_residue_spectral_gap (hL : 2 ≤ L) {p : Fin L → ℝ}
    (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ ∀ ψ : AddChar (ZMod P) ℂ, ψ ≠ 0 →
      ‖coefficientTransform p (residueLetter (P := P)) ψ‖ ≤ β := by
  classical
  let f := fun ψ : AddChar (ZMod P) ℂ =>
    if ψ = 0 then (0 : ℝ) else ‖coefficientTransform p (residueLetter (P := P)) ψ‖
  obtain ⟨ψ,hmem,hmax⟩ := exists_max_image univ f univ_nonempty
  refine ⟨f ψ,?_,?_,?_⟩
  · dsimp [f]
    split
    · exact le_rfl
    · exact norm_nonneg _
  · dsimp [f]
    split
    · exact zero_lt_one
    · exact residueTransform_lt_one hL hp hs ψ ‹ψ ≠ 0›
  · intro χ hχ
    simpa only [f,if_neg hχ] using hmax χ (mem_univ χ)

/-- Pull a character back along the scalar multiples of one vector. -/
def scalarCharacter {R : Type*} [AddCommGroup R] [Module (ZMod P) R]
    (ψ : AddChar R ℂ) (x : R) : AddChar (ZMod P) ℂ :=
  ψ.compAddMonoidHom ((smulAddHom (ZMod P) R).flip x)

omit [NeZero P] in
@[simp] theorem scalarCharacter_apply {R : Type*} [AddCommGroup R] [Module (ZMod P) R]
    (ψ : AddChar R ℂ) (x : R) (a : ZMod P) : scalarCharacter ψ x a = ψ (a • x) := rfl

omit [NeZero P] in
theorem scalarCharacter_ne_zero {R : Type*} [AddCommGroup R] [Module (ZMod P) R]
    (ψ : AddChar R ℂ) {x : R} (hx : ψ x ≠ 1) : scalarCharacter (P := P) ψ x ≠ 0 := by
  intro h
  have he := congrArg (fun χ : AddChar (ZMod P) ℂ => χ 1) h
  exact hx (by simpa using he)

omit [NeZero P] in
/-- The scalar Fourier bound is unchanged when the letters multiply a vector. -/
theorem scalar_transform_bound {p : Fin L → ℝ} {β : ℝ}
    (hβ : ∀ χ : AddChar (ZMod P) ℂ, χ ≠ 0 →
      ‖coefficientTransform p (residueLetter (P := P)) χ‖ ≤ β)
    {R : Type*} [AddCommGroup R] [Module (ZMod P) R]
    (ψ : AddChar R ℂ) {x : R} (hx : ψ x ≠ 1) :
    ‖coefficientTransform p (fun a : Fin L => (a.val+1) • x) ψ‖ ≤ β := by
  have h := hβ (scalarCharacter ψ x) (scalarCharacter_ne_zero (P := P) ψ hx)
  simpa only [coefficientTransform,residueLetter,scalarCharacter_apply,
    Nat.cast_smul_eq_nsmul] using h

end TaylorGalois.RandomPolynomial

import TaylorGalois.AutomaticEndpointRational
import TaylorGalois.PrescribeCodes
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# An executable exact solver for the endpoint systems

The algorithm searches simultaneously for a rational solution and a rational
dual obstruction. Linear separation proves that one of these certificates
exists, so the search terminates. The returned Boolean is proved equivalent
to solvability. This is a total exact algorithm; no efficiency bound is
asserted for the enumeration.
-/

open Finset Matrix
open scoped Classical

namespace TaylorGalois.Automatic.LinearDecision

variable {m n : ℕ}

theorem dual_coordinates (f : (Fin m → ℚ) →ₗ[ℚ] ℚ) (v : Fin m → ℚ) :
    (fun i => f (Pi.single i 1)) ⬝ᵥ v = f v := by
  calc
    _ = ∑ i, f (Pi.single i (v i)) := by
      apply sum_congr rfl
      intro i _
      rw [show Pi.single i (v i) = v i • Pi.single i (1 : ℚ) by
        rw [← Pi.single_smul]; simp]
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = f v := by rw [← map_sum, Finset.univ_sum_single]

/-- A finite rational system either has a solution or a dual certificate
which vanishes on every column and is nonzero on the right hand side. -/
theorem solution_or_obstruction (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (∃ x : Fin n → ℚ, A *ᵥ x = b) ∨
      ∃ y : Fin m → ℚ, y ᵥ* A = 0 ∧ y ⬝ᵥ b ≠ 0 := by
  classical
  by_cases hb : b ∈ LinearMap.range A.mulVecLin
  · exact Or.inl hb
  obtain ⟨f, hfb, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb inferInstance
  let y : Fin m → ℚ := fun i => f (Pi.single i 1)
  have hz (x : Fin n → ℚ) : f (A *ᵥ x) = 0 := by
    have hm : f (A *ᵥ x) ∈ (LinearMap.range A.mulVecLin).map f :=
      Submodule.mem_map.mpr ⟨A *ᵥ x, ⟨x, rfl⟩, rfl⟩
    simpa only [hf, Submodule.mem_bot] using hm
  refine Or.inr ⟨y, ?_, ?_⟩
  · funext j
    have he := hz (Pi.single j 1)
    rw [← dual_coordinates, dotProduct_mulVec, dotProduct_single_one] at he
    exact he
  · exact (dual_coordinates f b).symm ▸ hfb

def Certificate (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (c : (Fin n → ℚ) ⊕ (Fin m → ℚ)) : Prop :=
  match c with
  | .inl x => A *ᵥ x = b
  | .inr y => y ᵥ* A = 0 ∧ y ⬝ᵥ b ≠ 0

instance (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    DecidablePred (Certificate A b) := fun c => by
  cases c <;> unfold Certificate <;> infer_instance

theorem exists_certificate (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    ∃ c, Certificate A b c := by
  rcases solution_or_obstruction A b with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact ⟨.inl x, hx⟩
  · exact ⟨.inr y, hy⟩

/-- A terminating certificate search over exact rational vectors. -/
def solve (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    {c // Certificate A b c} :=
  Prescription.Effective.search (Certificate A b) (exists_certificate A b)

/-- Decide solvability of the finite rational linear system. -/
def solvable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Bool :=
  match (solve A b).val with
  | .inl _ => true
  | .inr _ => false

theorem obstruction_not_solution (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {y : Fin m → ℚ} (hy : y ᵥ* A = 0 ∧ y ⬝ᵥ b ≠ 0) :
    ¬∃ x : Fin n → ℚ, A *ᵥ x = b := by
  rintro ⟨x, hx⟩
  apply hy.2
  rw [← hx, dotProduct_mulVec, hy.1, zero_dotProduct]

theorem solvable_eq_true_iff (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    solvable A b = true ↔ ∃ x : Fin n → ℚ, A *ᵥ x = b := by
  have hc := (solve A b).property
  unfold solvable
  cases he : (solve A b).val with
  | inl x =>
    have hx : A *ᵥ x = b := by simpa [he, Certificate] using hc
    exact ⟨fun _ => ⟨x, hx⟩, fun _ => rfl⟩
  | inr y =>
    have hy : y ᵥ* A = 0 ∧ y ⬝ᵥ b ≠ 0 := by simpa [he, Certificate] using hc
    simp [obstruction_not_solution A b hy]

end TaylorGalois.Automatic.LinearDecision

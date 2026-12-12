import TaylorGalois.PrescribeModel
import TaylorGalois.PrescribeMorse

/-!
# Checking the Morse conditions by polynomial arithmetic

A stage certificate records an integral primitive element by its
minimal polynomial and all roots and critical points by rational
polynomials in that primitive element. Equality reduces to division.
-/

namespace TaylorGalois.Prescription.Effective

open Polynomial Specialization TaylorGalois.Hutchinson.Morse

abbrev Coords (d : ℕ) := (i : Fin d) → Fin (d-i.val) → ℚ[X]

abbrev StagePacket (d : ℕ) := ℤ[X] × Coords d × Coords d

def morseTest (a : ℕ → ℚ) (d : ℕ) (M : ℚ[X]) (x y : Coords d) : Prop :=
  ((∀ i j, same M (compose (oldPoly a d i) (x i j)) (rat 0)) ∧
    (∀ i j i' j', same M (x i j) (x i' j') → i=i' ∧ j.val=j'.val)) ∧
  ((∀ i j, same M (compose (deriveP (nextPoly a d i)) (y i j)) (rat 0)) ∧
    (∀ i j i' j', same M (compose (nextPoly a d i) (y i j))
        (compose (nextPoly a d i') (y i' j')) → i=i' ∧ j.val=j'.val))

instance (a : ℕ → ℚ) (d : ℕ) (M : ℚ[X]) (x y : Coords d) :
    Decidable (morseTest a d M x y) := by
  unfold morseTest
  infer_instance

variable {a : ℕ → ℚ} {d : ℕ} {M : ℚ[X]} {α : Qbar}

theorem Model.morse_iff (h : Model M α) (x y : Coords d) :
    morseTest a d M x y ↔ MorseLabels a d
      (fun i j => aeval α (x i j)) (fun i j => aeval α (y i j)) := by
  simp only [morseTest,MorseLabels,h.root_iff]
  simp only [deriveP_eq,h.same_iff,compose_eq,aeval_comp]

def validStage (a : ℕ → ℚ) (d : ℕ) (c : StagePacket d) :=
  irreducibleTest c.1 = true ∧ morseTest a d (liftInt c.1) c.2.1 c.2.2

instance (a : ℕ → ℚ) (d : ℕ) (c : StagePacket d) : Decidable (validStage a d c) := by
  unfold validStage
  infer_instance

theorem validStage_sound (ha : ∀ i ≤ d, 0 < a i) (c : StagePacket d)
    (hc : validStage a d c) : Stage d a := by
  obtain ⟨α,h⟩ := model_of_pass hc.1
  exact (stage_iff ha).mpr ⟨_,_,(h.morse_iff _ _).mp hc.2⟩

theorem validStage_complete (ha : ∀ i ≤ d, 0 < a i) (hs : Stage d a) :
    ∃ c, validStage a d c := by
  obtain ⟨x,y,hxy⟩ := (stage_iff ha).mp hs
  let z (i : Fin d) (j : Fin (d-i.val) × Bool) := if j.2 then x i j.1 else y i j.1
  obtain ⟨P,α,e,hp,h,he,-⟩ := model_exists_family z
  refine ⟨⟨P,(fun i j => e i (j,true)),(fun i j => e i (j,false))⟩,hp,?_⟩
  apply (h.morse_iff _ _).mpr
  simpa only [he,z,if_true,Bool.false_eq_true,if_false] using hxy

end TaylorGalois.Prescription.Effective

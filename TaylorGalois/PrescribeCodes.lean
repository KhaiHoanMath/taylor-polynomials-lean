import TaylorGalois.PrescribeDivision
import Mathlib.Logic.Encodable.Pi

/-!
# Finite codes and total unbounded search

Each polynomial is coded by a list of coefficients. Finite packets
of polynomials are coded using the encodings of dependent products.
A proof of existence suffices to run the verified search.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial Finset

variable {R : Type} [CommRing R] [DecidableEq R]

def coeffList (p : R[X]) := List.ofFn (fun i : Fin (p.natDegree+1) => p.coeff i.val)

def fromList (s : List R) := build s.length (fun i => s[i]?.getD 0)

theorem fromList_coeffList (f : R[X]) : fromList (coeffList f) = f := by
  ext i
  rw [fromList,build_coeff,coeffList,List.length_ofFn,List.getElem?_ofFn]
  split
  · simp_all
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

scoped instance [Encodable R] : Encodable R[X] :=
  Encodable.ofLeftInverse coeffList fromList fromList_coeffList

scoped instance {n : ℕ} (F : Option (Fin n) → Type) [∀ i, Encodable (F i)] :
    Encodable ((i : Option (Fin n)) → F i) :=
  Encodable.ofEquiv _ Equiv.piOptionEquivProd

/-- Evaluate a finite product of coded polynomials. -/
def finProduct {n : ℕ} (f : Fin n → R[X]) : R[X] :=
  polyProd (fun j => if h : j < n then f ⟨j,h⟩ else rat 1) n

@[simp] theorem finProduct_eq {n : ℕ} (f : Fin n → R[X]) :
    finProduct f = ∏ j, f j := by
  rw [finProduct,polyProd_eq,prod_fin_eq_prod_range]
  simp only [rat_eq,map_one]

/-- Search the natural-number codes for an object passing a decidable test. -/
def search {A : Type} [Encodable A] (P : A → Prop) [DecidablePred P]
    (h : ∃ a, P a) : {a // P a} := by
  let good : ℕ → Prop := fun i =>
    match Encodable.decode (α := A) i with
    | some a => P a
    | none => False
  let : DecidablePred good := fun i => by
    unfold good
    split <;> infer_instance
  have hex : ∃ i, good i := by
    obtain ⟨a,ha⟩ := h
    exact ⟨Encodable.encode a,by simpa [good,Encodable.encodek] using ha⟩
  let i := Nat.find hex
  have hi : good i := Nat.find_spec hex
  unfold good at hi
  match hd : Encodable.decode (α := A) i with
  | some a => exact ⟨a,by simpa [hd] using hi⟩
  | none => exact False.elim (by simp [hd] at hi)

end TaylorGalois.Prescription.Effective

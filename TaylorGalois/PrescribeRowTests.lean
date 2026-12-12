import TaylorGalois.PrescribeModel

/-!
# Machine-checkable transposition data

One row contains the old roots and the other rows contain the new
segment roots. A positive u excludes the distinguished rational root
of the first new row. Each transposition certificate gives an image of
the generator, which must satisfy the same minimal equation.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial Finset Specialization Equiv

def segmentCode (a : ℕ → ℚ) (r d : ℕ) :=
  polySum (fun j => mono j (a (r+j))) (d+1)

@[simp] theorem segmentCode_eq (a : ℕ → ℚ) (r d : ℕ) :
    segmentCode a r d = segment a r d := by
  simp only [segmentCode,polySum_eq,mono_eq,segment,C_mul_X_pow_eq_monomial]

def oldCode (a : ℕ → ℚ) (n : ℕ) :=
  times (polyProd (fun s => polyProd (fun r => segmentCode a r (s-r)) s) (n+1))
    (mono 1 1)

@[simp] theorem oldCode_eq (a : ℕ → ℚ) (n : ℕ) : oldCode a n = oldProduct a n := by
  simp [oldCode,oldProduct]

def rowCode (a : ℕ → ℚ) (n : ℕ) : Option (Fin n) → ℚ[X]
  | none => oldCode a n
  | some i => segmentCode a i.val (n+1-i.val)

abbrev Slot (a : ℕ → ℚ) (n : ℕ) (i : Option (Fin n)) :=
  Fin (rowCode a n i).natDegree

abbrev Values (a : ℕ → ℚ) (n : ℕ) (A : Type) :=
  (i : Option (Fin n)) → Slot a n i → A

abbrev Moves (a : ℕ → ℚ) (n : ℕ) :=
  (i : Fin n) → Slot a n (some i) → Slot a n (some i) → ℚ[X]

variable {a : ℕ → ℚ} {n u : ℕ} {M : ℚ[X]} {α : Qbar}

theorem rowCode_ne (ha : ∀ i ≤ n+1, 0 < a i) (i : Option (Fin n)) :
    rowCode a n i ≠ 0 := by
  cases i with
  | none =>
    rw [rowCode,oldCode_eq]
    exact ne_zero_of_natDegree_gt (oldProduct_positive (fun i hi => ha i hi.le))
  | some i =>
    rw [rowCode,segmentCode_eq]
    exact ne_zero_of_natDegree_gt (n := 0) (by
      rw [degree_segment (ha _ (by omega)).ne']
      omega)

def allowedCode (u : ℕ) (i : Option (Fin n)) (M z : ℚ[X]) : Prop :=
  ∀ j, i = some j → j.val = 0 → ¬ same M z (rat (-(u:ℚ)))

instance (u : ℕ) (i : Option (Fin n)) (M z : ℚ[X]) : Decidable (allowedCode u i M z) := by
  unfold allowedCode
  infer_instance

theorem Model.active_iff (h : Model M α) (ha : ∀ i ≤ n+1, 0 < a i)
    (e : Values a n ℚ[X]) (he : ∀ i, listingTest M (rowCode a n i) (e i))
    (i : Option (Fin n)) (z : Qbar) :
    active a n u i z ↔ ∃ j, allowedCode u i M (e i j) ∧ z = aeval α (e i j) := by
  have he₁ : active a n u i z ↔ Root (rowCode a n i) z ∧
      ∀ j, i = some j → j.val = 0 → z ≠ -(u:Qbar) := by
    cases i <;> simp [active,rowCode]
  have hl := (h.listingTest_iff _ _).mp (he i)
  rw [he₁,hl.root_iff (rowCode_ne ha i)]
  simp only [allowedCode,h.same_iff,rat_eq,map_neg,map_natCast]
  constructor
  · rintro ⟨⟨j,rfl⟩,hj⟩
    exact ⟨j,hj,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,rfl⟩,hj⟩

def moveTest (e : Values a n ℚ[X]) (u : ℕ) (M : ℚ[X]) (i : Fin n) (x y b : ℚ[X]) :=
  same M (compose M b) (rat 0) ∧
  ∀ j l, allowedCode u j M (e j l) →
    same M (compose (e j l) b) (if j = some i then swapCode M x y (e j l) else e j l)

instance (e : Values a n ℚ[X]) (u : ℕ) (M : ℚ[X]) (i : Fin n) (x y b : ℚ[X]) :
    Decidable (moveTest e u M i x y b) := by
  unfold moveTest
  infer_instance

def allMoves (e : Values a n ℚ[X]) (u : ℕ) (M : ℚ[X]) (w : Moves a n) :=
  ∀ i j k, allowedCode u (some i) M (e (some i) j) →
    allowedCode u (some i) M (e (some i) k) →
    moveTest e u M i (e (some i) j) (e (some i) k) (w i j k)

instance (e : Values a n ℚ[X]) (u : ℕ) (M : ℚ[X]) (w : Moves a n) :
    Decidable (allMoves e u M w) := by
  unfold allMoves
  infer_instance

end TaylorGalois.Prescription.Effective

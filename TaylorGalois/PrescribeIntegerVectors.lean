import TaylorGalois.PrescribeIntegerDiv
import TaylorGalois.PrescribeIntegerBound

/-!
# Enumeration of possible integral monic divisors

The constant coefficient is chosen first, so a failed scalar divisibility
test prunes the corresponding branch before any of its other coefficients
are enumerated. Higher coefficients are built recursively.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial

/-- Test every vector, one coordinate at a time. -/
def allVectors (m : ℕ) : (k : ℕ) → ((Fin k → Fin m) → Bool) → Bool
  | 0, test => test Fin.elim0
  | k + 1, test => decide (∀ j : Fin m,
      allVectors m k (fun v => test (Fin.cons (α := fun _ => Fin m) j v)) = true)

theorem allVectors_iff (m k : ℕ) (test : (Fin k → Fin m) → Bool) :
    allVectors m k test = true ↔ ∀ v, test v = true := by
  induction k with
  | zero =>
    rw [allVectors]
    refine ⟨fun h v => ?_, fun h => h _⟩
    rw [show v = Fin.elim0 by funext i; exact i.elim0]
    exact h
  | succ k ih =>
    simp only [allVectors, decide_eq_true_eq, ih]
    refine ⟨fun h v => ?_, fun h j v => h _⟩
    simpa only [Fin.cons_self_tail] using h (v 0) (Fin.tail v)

/-- Degree `k + 1`, leading coefficient one, constant term `c`. -/
def monicCandidate (k B : ℕ) (c : ℤ) (v : Fin k → Fin (2 * B + 1)) : ℤ[X] :=
  build (k + 2) fun i =>
    if i = 0 then c
    else if h : i - 1 < k then ((v ⟨i - 1, h⟩).val : ℤ) - B else 1

theorem monicCandidate_spec (k B : ℕ) (c : ℤ) (v : Fin k → Fin (2 * B + 1)) :
    (monicCandidate k B c v).Monic ∧ (monicCandidate k B c v).natDegree = k + 1 := by
  have hl : (monicCandidate k B c v).natDegree ≤ k + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [monicCandidate, build_coeff, if_neg (by omega)]
  have hh : (monicCandidate k B c v).coeff (k + 1) = 1 := by
    simp [monicCandidate, build_coeff]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hl hh,
    natDegree_eq_of_le_of_coeff_ne_zero hl (by rw [hh]; decide)⟩

/-- Every bounded monic polynomial occurs among the candidates. -/
theorem exists_monicCandidate {Q : ℤ[X]} {k B : ℕ} (hQ : Q.Monic)
    (hd : Q.natDegree = k + 1) (hb : ∀ i, (Q.coeff i).natAbs ≤ B) :
    ∃ v, monicCandidate k B (Q.coeff 0) v = Q := by
  let v : Fin k → Fin (2 * B + 1) := fun j =>
    ⟨(Q.coeff (j.val + 1) + (B : ℤ)).toNat, by have := hb (j.val + 1); omega⟩
  refine ⟨v, ?_⟩
  ext i
  rw [monicCandidate, build_coeff]
  split
  · rename_i hi
    split
    · subst i; rfl
    · rename_i h0
      split
      · have hh : i - 1 + 1 = i := by omega
        simp only [v, hh]
        have := hb i
        omega
      · have he : i = Q.natDegree := by omega
        rw [he, hQ.coeff_natDegree]
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- A divisor's constant coefficient divides the input constant coefficient.
When the latter is zero the general root bound is used instead. -/
def constantBound (P : ℤ[X]) (B : ℕ) : ℕ :=
  if P.coeff 0 = 0 then B else (P.coeff 0).natAbs

theorem constantBound_spec {P Q : ℤ[X]} {B : ℕ} (hd : Q ∣ P)
    (hb : (Q.coeff 0).natAbs ≤ B) :
    (Q.coeff 0).natAbs ≤ constantBound P B ∧ Q.coeff 0 ∣ P.coeff 0 := by
  have h : Q.coeff 0 ∣ P.coeff 0 := by
    obtain ⟨R, rfl⟩ := hd
    rw [mul_coeff_zero]
    exact dvd_mul_right _ _
  refine ⟨?_, h⟩
  unfold constantBound
  split
  · exact hb
  · rename_i h0
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (Int.natAbs_dvd_natAbs.mpr h)

end TaylorGalois.Prescription.Effective

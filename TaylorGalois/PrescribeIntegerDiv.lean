import TaylorGalois.PrescribeArithmetic

/-!
# Executable divisibility by a nonconstant monic polynomial

Each step subtracts one shifted multiple of the divisor, eliminating
the leading coefficient. Truncating the output to the previous degree
is justified by the degree descent lemma for monic division.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial

/-- Subtract the leading multiple of `Q` from `P`. -/
def cancelTop (P Q : ℤ[X]) : ℤ[X] :=
  let k := P.natDegree - Q.natDegree
  build P.natDegree fun i =>
    P.coeff i - if k ≤ i then Q.coeff (i - k) * P.leadingCoeff else 0

theorem cancelTop_eq {P Q : ℤ[X]} (hP : P ≠ 0) (hQ : Q.Monic)
    (hd : Q.natDegree ≤ P.natDegree) :
    cancelTop P Q = P - Q * (C P.leadingCoeff * X ^ (P.natDegree - Q.natDegree)) := by
  have hh : Q.degree ≤ P.degree := by
    rw [degree_eq_natDegree hP]
    exact degree_le_of_natDegree_le hd
  have h := div_wf_lemma ⟨hh, hP⟩ hQ
  ext i
  simp only [cancelTop, build_coeff]
  by_cases hi : i < P.natDegree
  · rw [if_pos hi, coeff_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C]
  rw [if_neg hi]
  exact (coeff_eq_zero_of_degree_lt (h.trans_le
    (degree_le_of_natDegree_le (Nat.le_of_not_gt hi)))).symm

/-- The recursion budget is a bound on the degree of the current dividend. -/
def monicDividesAux (Q : ℤ[X]) : ℕ → ℤ[X] → Bool
  | 0, P => decide (P.leadingCoeff = 0)
  | n + 1, P =>
    if P.leadingCoeff = 0 then true
    else if Q.natDegree ≤ P.natDegree then monicDividesAux Q n (cancelTop P Q)
    else false

theorem monicDividesAux_iff {Q : ℤ[X]} (hQ : Q.Monic) (hq : 0 < Q.natDegree)
    (n : ℕ) (P : ℤ[X]) (hn : P.natDegree ≤ n) : monicDividesAux Q n P = true ↔ Q ∣ P := by
  induction n generalizing P with
  | zero =>
    rw [monicDividesAux, decide_eq_true_eq, leadingCoeff_eq_zero]
    refine ⟨fun h => h.symm ▸ dvd_zero Q, fun hd => ?_⟩
    by_contra hP
    exact (hq.trans_le (natDegree_le_of_dvd hd hP)).not_ge hn
  | succ n ih =>
    rw [monicDividesAux]
    by_cases hP : P = 0
    · simp [hP]
    rw [if_neg (leadingCoeff_eq_zero.not.mpr hP)]
    split
    · rename_i hd
      have hh : Q.degree ≤ P.degree := by
        rw [degree_eq_natDegree hP]
        exact degree_le_of_natDegree_le hd
      have hlt : (cancelTop P Q).degree < P.degree := by
        rw [cancelTop_eq hP hQ hd]
        exact div_wf_lemma ⟨hh, hP⟩ hQ
      have hn' : (cancelTop P Q).natDegree ≤ n := by
        by_cases he : cancelTop P Q = 0
        · simp [he]
        have := natDegree_lt_natDegree he hlt
        omega
      rw [ih _ hn', cancelTop_eq hP hQ hd, dvd_sub_left (dvd_mul_right _ _)]
    · rename_i hd
      simp only [Bool.false_eq_true, false_iff]
      exact fun h => hd (natDegree_le_of_dvd h hP)

/-- Trial division for a positive-degree monic divisor. -/
def monicDivides (Q P : ℤ[X]) : Bool := monicDividesAux Q P.natDegree P

theorem monicDivides_iff {P Q : ℤ[X]} (hQ : Q.Monic) (hq : 0 < Q.natDegree) :
    monicDivides Q P = true ↔ Q ∣ P :=
  monicDividesAux_iff hQ hq _ _ le_rfl

end TaylorGalois.Prescription.Effective

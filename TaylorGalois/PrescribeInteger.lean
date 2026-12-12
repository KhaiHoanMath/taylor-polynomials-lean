import TaylorGalois.PrescribeIntegerVectors

/-!
# An executable test for irreducibility of monic integer polynomials

Gauss's lemma reduces the question over the rationals to the existence
of a monic integral divisor of positive degree at most half the degree
of the input. The search uses an explicit coefficient bound and
computable monic long division. It returns false on nonmonic inputs.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial Finset

/-- All trial divisions by monic factors of degree `k + 1` fail. -/
def rejectsDegree (P : ℤ[X]) (k : ℕ) : Bool :=
  let B := factorBound P (k + 1)
  let T := constantBound P B
  decide (∀ i : Fin (2 * T + 1), ((i.val : ℤ) - T) ∣ P.coeff 0 →
    allVectors (2 * B + 1) k (fun v =>
      !(monicDivides (monicCandidate k B ((i.val : ℤ) - T) v) P)) = true)

theorem rejectsDegree_iff {P : ℤ[X]} (hP : P.Monic) (k : ℕ) :
    rejectsDegree P k = true ↔
      ∀ Q : ℤ[X], Q.Monic → Q.natDegree = k + 1 → ¬Q ∣ P := by
  let B := factorBound P (k + 1)
  let T := constantBound P B
  simp only [rejectsDegree, decide_eq_true_eq, allVectors_iff, Bool.not_eq_true']
  constructor
  · intro hall Q hQ hd hdvd
    have hb (i : ℕ) : (Q.coeff i).natAbs ≤ B := by
      unfold B
      rw [← hd]
      exact monic_factor_bound hP hQ hdvd i
    obtain ⟨hc, hcd⟩ := constantBound_spec hdvd (hb 0)
    let i : Fin (2 * T + 1) := ⟨(Q.coeff 0 + (T : ℤ)).toNat, by change _ ≤ T at hc; omega⟩
    have hi : (i.val : ℤ) - T = Q.coeff 0 := by
      change _ ≤ T at hc
      simp only [i]
      omega
    obtain ⟨v, hv⟩ := exists_monicCandidate hQ hd hb
    have hn := hall i (by rw [hi]; exact hcd) v
    change monicDivides (monicCandidate k B ((i.val : ℤ) - T) v) P = false at hn
    rw [hi, hv, (monicDivides_iff hQ (by omega)).mpr hdvd] at hn
    contradiction
  · intro hall i _ v
    obtain ⟨hQ, hd⟩ := monicCandidate_spec k B ((i.val : ℤ) - T) v
    rw [← Bool.not_eq_true, monicDivides_iff hQ (by omega)]
    exact hall _ hQ hd

/-- A total Boolean test. It accepts exactly those monic inputs that are
irreducible over the rationals. -/
def irreducibleTest (P : ℤ[X]) : Bool :=
  decide (P.leadingCoeff = 1 ∧ P.natDegree ≠ 0 ∧
    ∀ k : Fin (P.natDegree / 2), rejectsDegree P k.val = true)

theorem irreducibleTest_iff (P : ℤ[X]) :
    irreducibleTest P = true ↔ P.Monic ∧ Irreducible (P.map (algebraMap ℤ ℚ)) := by
  rw [irreducibleTest, decide_eq_true_eq]
  change (P.Monic ∧ _) ↔ P.Monic ∧ _
  refine and_congr_right fun hP => ?_
  by_cases hp1 : P = 1
  · simp [hp1]
  rw [← hP.isPrimitive.irreducible_iff_irreducible_map_fraction_map,
    hP.irreducible_iff_lt_natDegree_lt hp1, and_iff_right (hP.natDegree_eq_zero.not.mpr hp1)]
  constructor
  · intro hall Q hQ hm
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hm
    exact (rejectsDegree_iff hP _).mp (hall ⟨Q.natDegree - 1, by omega⟩) Q hQ
      (Nat.sub_add_cancel hl).symm
  · intro hall k
    refine (rejectsDegree_iff hP k.val).mpr fun Q hQ heq => ?_
    exact hall Q hQ (mem_Ioc.mpr (by omega))

end TaylorGalois.Prescription.Effective

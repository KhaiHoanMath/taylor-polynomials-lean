import TaylorGalois.FactorialShiftDiscriminantHensel
import TaylorGalois.FactorialShiftGaloisReduction
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Actual p-adic factors of the shifted exponential section

The prime reduction lifts to a monic factorization over the p-adic integers.
The two factors have the exact degrees and reductions specified by the
Newton polygon. This is an actual factorization, with no factor-lifting
assumption in the theorem statement.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial SchurTruncatedExponential

private theorem schG_coprime_X (K : Type*) [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {r : ℕ} (hr : r < p) :
    IsCoprime (X : K[X]) (schG K r) := by
  apply (irreducible_X.coprime_iff_not_dvd).mpr
  rw [X_dvd_iff]
  rw [coeff_zero_eq_eval_zero, sch_eval_zero_G]
  intro h
  exact hr.not_ge ((Fact.out : p.Prime).dvd_factorial.mp
    ((CharP.cast_eq_zero_iff K p r.factorial).mp h))

theorem shiftedExpIntegral_padic_factors {p s n k r : ℕ} [Fact p.Prime]
    (hs : s ≤ k*p) (hN : n+s = k*p+r) (hr : r < p) :
    ∃ g h : ℤ_[p][X], g.Monic ∧ h.Monic ∧
      (shiftedExpIntegral s n).map (Int.castRingHom ℤ_[p]) = g*h ∧
      g.natDegree = k*p-s ∧ h.natDegree = r ∧
      g.map PadicInt.toZMod = X^(k*p-s) ∧
      h.map PadicInt.toZMod = schG (ZMod p) r ∧ IsCoprime g h := by
  let κ := IsLocalRing.ResidueField ℤ_[p]
  let e : κ ≃+* ZMod p := PadicInt.residueField
  let : CharP κ p := charP_of_injective_ringHom (f:=e.symm.toRingHom) e.symm.injective p
  let P := (shiftedExpIntegral s n).map (Int.castRingHom ℤ_[p])
  have hred : P.map (IsLocalRing.residue ℤ_[p]) =
      X^(k*p-s)*schG κ r := by
    rw [show P = (shiftedExpIntegral s n).map (Int.castRingHom ℤ_[p]) from rfl,
      Polynomial.map_map]
    have hcomp : (IsLocalRing.residue ℤ_[p]).comp (Int.castRingHom ℤ_[p]) =
        Int.castRingHom κ := by ext z; simp
    rw [hcomp]
    exact shiftedExpIntegral_reduction κ hs hN
  have hGmon := schG_monic κ r
  have hdegG : (schG κ r).natDegree = r := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      simp only [schG_coeff_desc,if_neg (by omega : ¬j≤r)]
    · simp only [schG_coeff_desc,le_refl,if_true,Nat.sub_self,
        Nat.descFactorial_zero,Nat.cast_one,ne_eq,one_ne_zero,not_false_eq_true]
  obtain ⟨g,h,hg,hh,hP,hgd,hhd,hgmap,hhmap,hcop⟩ :=
    Hensel.exists_coprime_factor_lift P (X^(k*p-s)) (schG κ r)
      (shiftedExpIntegral_map_monic ℤ_[p] s n) (monic_X_pow _) hGmon hred
      (schG_coprime_X κ hr).pow_left
  refine ⟨g,h,hg,hh,hP,?_,?_,?_,?_,hcop⟩
  · simpa only [natDegree_X_pow] using hgd
  · exact hhd.trans hdegG
  · change g.map (IsLocalRing.residue ℤ_[p]) = X^(k*p-s) at hgmap
    calc
      g.map PadicInt.toZMod = (g.map (IsLocalRing.residue ℤ_[p])).map e.toRingHom := by
        rw [Polynomial.map_map]
        congr 1
      _ = X^(k*p-s) := by rw [hgmap]; simp
  · change h.map (IsLocalRing.residue ℤ_[p]) = schG κ r at hhmap
    calc
      h.map PadicInt.toZMod = (h.map (IsLocalRing.residue ℤ_[p])).map e.toRingHom := by
        rw [Polynomial.map_map]
        congr 1
      _ = schG (ZMod p) r := by
        rw [hhmap]
        ext j
        simp only [coeff_map,schG_coeff_desc]
        split_ifs
        · exact map_natCast e.toRingHom _
        · exact map_zero e.toRingHom

end TaylorGalois.Mittag

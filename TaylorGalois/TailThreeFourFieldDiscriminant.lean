import TaylorGalois.TailThreeFourIntegral
import TaylorGalois.TailThreeFourDiscriminant
import TaylorGalois.TailIntegralFamilyDiscriminant

/-!
# The dyadic field-discriminant bound for change index four

Replacing the last `(n-2)/2` powers by integral vectors divided by two
removes `n-2` powers of two from the polynomial discriminant. The
remaining field-discriminant exponent is at most `n-1`.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open Polynomial NumberField Module
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem positive_three_four_field_discr (pb : PowerBasis ℚ K)
    (hi : IsIntegral ℤ pb.gen) {N u n : ℕ} (hu : Odd u)
    (hN : N+1 = 4*u) (hn : 4 ≤ n) (he : Even n)
    (hmin : minpoly ℚ pb.gen = (positive N 4 n).reverse) :
    (padicValNat 2 (NumberField.discr K).natAbs : ℤ) ≤ (n : ℤ)-1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f := (integral N 4 n).reverse
  let m := n+1-4
  let r := (n+2)/2
  let T : ℚ[X] := (X-1)^2
  have hn4 : 4 ≤ n := by omega
  have hq : f.map (algebraMap ℤ ℚ) = (positive N 4 n).reverse :=
    integral_reverse_map N 4 n
  have hdim : pb.dim = n := by
    rw [← pb.natDegree_minpoly,hmin,reverse_positive_degree N (by decide) hn4]
  have hm : Odd m := by
    obtain ⟨a,ha⟩ := he
    exact ⟨a-2, by dsimp [m]; omega⟩
  have hf : f*(X-1) = X^(m+4)+C (4*(u : ℤ)-1)*X^m-C (4*(u : ℤ)) := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
      Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one,Polynomial.map_C,hq]
    have hNq : (N : ℚ)+1 = 4*(u : ℚ) := by exact_mod_cast hN
    have hNz : (N : ℚ) = 4*(u : ℚ)-1 := by linarith
    rw [reverse_positive_identity N hn4]
    simp only [threeTerm,show m+4=n+1 by dsimp [m];omega,m]
    push_cast
    rw [hNq,hNz]
    norm_num only [Int.cast_ofNat,Nat.cast_ofNat,map_ofNat,map_neg]
    ring
  let α : 𝓞 K := ⟨pb.gen,hi⟩
  have ha : (f.map (algebraMap ℤ K)).IsRoot (α : K) := by
    have hmap : (f.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K) =
        f.map (algebraMap ℤ K) := by
      rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq ℤ ℚ K]
    rw [IsRoot,←hmap,hq,←hmin,eval_map_algebraMap]
    exact minpoly.aeval ℚ pb.gen
  have hT : T.Monic := by
    simpa only [T,C_1] using (monic_X_sub_C (1 : ℚ)).pow 2
  have hTdeg : T.natDegree = 2 := by
    rw [show T = (X-C (1 : ℚ))^2 by simp [T],natDegree_pow,natDegree_X_sub_C]
  have hr : r ≤ pb.dim := by dsimp [r];omega
  have hs : T.natDegree ≤ r := by rw [hTdeg];dsimp [r];omega
  have hfamily : ∀ i, IsIntegral ℤ (shiftedPowerFamily pb r T 2 i) := by
    intro i
    dsimp [shiftedPowerFamily]
    split_ifs with hir
    · exact hi.pow i.val
    · rw [hTdeg]
      have hi' : m ≤ 2*(i.val-2) := by dsimp [m,r] at *;omega
      have h := ThreeFour.half_monomial_integral (by exact_mod_cast hu)
        (by exact_mod_cast hu.pos) hm hf α ha hi'
      change IsIntegral ℤ (pb.gen^(i.val-2)*(pb.gen-1)^2/2) at h
      simpa only [T,map_pow,map_sub,aeval_X,map_one,map_ofNat] using h
  have hF := shiftedPowerFamily_discr pb hT hs hr (2 : ℚ)
  have hdisc := positive_three_four_discr hu hN hn he
  have hF0 : Algebra.discr ℚ (shiftedPowerFamily pb r T 2) ≠ 0 := by
    rw [hF,hmin]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero (by norm_num)))) hdisc.1
  have hv : padicValRat 2 (Algebra.discr ℚ (shiftedPowerFamily pb r T 2)) =
      (n : ℤ)-1 := by
    rw [hF,hmin,padicValRat.mul
      (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero (by norm_num)))) hdisc.1,
      padicValRat.pow,padicValRat.pow,padicValRat.inv,hdisc.2]
    have vtwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
    rw [vtwo,hdim]
    have he' : 2*r=n+2 := by
      obtain ⟨a,ha⟩ := he
      dsimp [r]
      omega
    have hr' : r ≤ n := by omega
    have hcast : ((n-r : ℕ) : ℤ) = (n : ℤ)-(r : ℤ) := Nat.cast_sub hr'
    rw [hcast]
    have hez : 2*(r : ℤ)=(n : ℤ)+2 := by exact_mod_cast he'
    norm_num only
    omega
  exact (integral_family_valuation pb.basis _ hfamily hF0 2).trans_eq hv

end TaylorGalois.Tail

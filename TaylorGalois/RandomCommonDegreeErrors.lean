import TaylorGalois.RandomCommonDegreeCover
import TaylorGalois.RandomSmoothFibers
import TaylorGalois.RandomPrimeSlices
import TaylorGalois.RandomDiscrepancyFibers

/-! # Actual summed error of the common-degree smooth sieve

The algebraic fiber estimate applies to the actual monic modulus tuples
used in the Brun expansion. It costs `T^(2r)*2^(2v)` times the actual
averaged discrepancy, uniformly for each truncation order.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical
variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

abbrev CommonDegreeFamily (ℓ s : ℕ) (k : I → ℕ) (T : ℕ) :=
  ∀ i, SmoothRoughDivisor (ZMod (q i)) ℓ s (k i) T

def commonDegreeModulus {ℓ s T : ℕ} {k : I → ℕ}
    (e : CommonDegreeFamily q ℓ s k T) : ∀ i, (ZMod (q i))[X] :=
  fun i => smoothRoughModulus (ZMod (q i)) (e i)

def commonDegreeSieveModulus {ℓ s T : ℕ} {k : I → ℕ}
    (e : CommonDegreeFamily q ℓ s k T) (J : Finset (PrimeAtom q ℓ)) :
    ∀ i, (ZMod (q i))[X] :=
  fun i => commonDegreeModulus q e i*tupleProduct (primeAtom q ℓ) J i

theorem commonDegree_sieve_fiber_card {ℓ s T v h : ℕ} {k : I → ℕ}
    (hh : h ≤ 2*v) (H : ∀ i, (ZMod (q i))[X]) :
    ((univ : Finset (CommonDegreeFamily q ℓ s k T ×
        ↥((univ : Finset (PrimeAtom q ℓ)).powersetCard h))).filter
      (fun a => commonDegreeSieveModulus q a.1 a.2.val=H)).card ≤
      T^(2*Fintype.card I)*2^(2*v) := by
  let A := CommonDegreeFamily q ℓ s k T × ↥((univ : Finset (PrimeAtom q ℓ)).powersetCard h)
  let S := fun i => unitPrimePolynomialsUpTo (ZMod (q i)) ℓ
  let B : A → ∀ i, (ZMod (q i))[X] := fun a i => (a.1 i).1.val.val.2.val
  let D : A → ∀ i, (ZMod (q i))[X] := fun a i => (a.1 i).2.1.val
  let R : A → ∀ i, (ZMod (q i))[X] := fun a i => (a.1 i).2.2.val.val
  let J : A → ∀ i, Finset (ZMod (q i))[X] := fun a => primeAtomSlice q ℓ a.2.val
  have hinj : Function.Injective (fun a : A => (B a,D a,R a,J a)) := by
    intro a b hab
    have hb := congrArg Prod.fst hab
    have hd := congrArg (fun x => x.2.1) hab
    have hr := congrArg (fun x => x.2.2.1) hab
    have hj := congrArg (fun x => x.2.2.2) hab
    apply Prod.ext
    · funext i
      exact smoothRoughDivisor_ext (ZMod (q i)) (congrFun hb i) (congrFun hd i) (congrFun hr i)
    · apply Subtype.ext
      exact primeAtomSlice_injective q ℓ hj
  have hbound := smooth_sieve_fiber_card S
    (fun i P hP => ⟨((mem_unitPrimePolynomialsUpTo _ ℓ P).mp hP).1,
      ((mem_unitPrimePolynomialsUpTo _ ℓ P).mp hP).2.2.1⟩) B D R J
    (fun a i => (a.1 i).1.val.val.2.property.1)
    (fun a i => (mem_monicDivisors_iff (a.1 i).1.val.val.2.property.1).mp
      (a.1 i).2.1.property)
    (fun a i => (a.1 i).2.2.val.property.1)
    (fun a i => (a.1 i).1.val.property)
    (fun a i => (a.1 i).2.2.property.2)
    (fun a i => primeAtomSlice_subset q ℓ a.2.val i)
    T (2*v) (fun a i => (a.1 i).1.property)
    (fun a => by
      dsimp only [J]
      rw [primeAtomSlice_card_sum,(mem_powersetCard.mp a.2.property).2]
      exact hh) hinj H
  have hout (a : A) : commonDegreeSieveModulus q a.1 a.2.val =
      (fun i => B a i*R a i*(∏ P ∈ J a i,P)) := by
    funext i
    dsimp only [commonDegreeSieveModulus,commonDegreeModulus,smoothRoughModulus,B,R,J]
    rw [primeAtomSlice_product]
  calc
    _ = ((univ : Finset A).filter (fun a =>
        (fun i => B a i*R a i*(∏ P ∈ J a i,P)) = H)).card := by
      apply congrArg Finset.card
      apply Finset.ext
      intro a
      simp only [mem_filter,mem_univ,true_and,hout]
    _ ≤ _ := hbound

theorem commonDegree_sieve_error_le (p : Fin L → ℝ) (n m : ℕ)
    {ℓ s T v h : ℕ} (k : I → ℕ) (hh : h ≤ 2*v)
    (hm : ∀ i, s+k i+2*v*ℓ ≤ m) :
    (∑ e : CommonDegreeFamily q ℓ s k T,
      ∑ J ∈ (univ : Finset (PrimeAtom q ℓ)).powersetCard h,
        |jointRemainderProbability q p n (commonDegreeSieveModulus q e J) 0 -
          (degreeNorm q (fun i => (commonDegreeSieveModulus q e J i).natDegree))⁻¹|) ≤
      (T:ℝ)^(2*Fintype.card I)*2^(2*v)*jointBoundedDiscrepancy q p n m := by
  let A := CommonDegreeFamily q ℓ s k T × ↥((univ : Finset (PrimeAtom q ℓ)).powersetCard h)
  let M : A → ∀ i, (ZMod (q i))[X] := fun a => commonDegreeSieveModulus q a.1 a.2.val
  have hM (a : A) (i : I) : (M a i).Monic :=
    (smoothRoughModulus_monic _ (a.1 i)).mul
      (tupleProduct_monic _ (primeAtom_monic q ℓ) a.2.val i)
  have h0 (a : A) (i : I) : (M a i).coeff 0 ≠ 0 := by
    rw [show M a i = smoothRoughModulus _ (a.1 i)*tupleProduct (primeAtom q ℓ) a.2.val i from rfl,
      mul_coeff_zero]
    exact mul_ne_zero (smoothRoughModulus_const_ne_zero _ (a.1 i))
      (tupleProduct_const_ne_zero _ (primeAtom_const_ne_zero q ℓ) a.2.val i)
  have hd (a : A) (i : I) : (M a i).natDegree ≤ m := by
    rw [show M a i = smoothRoughModulus _ (a.1 i)*tupleProduct (primeAtom q ℓ) a.2.val i from rfl,
      natDegree_mul (smoothRoughModulus_monic _ (a.1 i)).ne_zero
        (tupleProduct_monic _ (primeAtom_monic q ℓ) a.2.val i).ne_zero]
    have hprod := tupleProduct_degree_le (primeAtom q ℓ) (primeAtom_monic q ℓ)
      (primeAtom_degree_le q ℓ) a.2.val i
    have hcard : a.2.val.card=h := (mem_powersetCard.mp a.2.property).2
    have hmul := Nat.mul_le_mul_right ℓ hh
    have hdeg := smoothRoughModulus_degree_le _ (a.1 i)
    rw [hcard] at hprod
    have hbudget := hm i
    omega
  have herr := sum_divisor_errors_le_discrepancy_of_fibers q p n m
    (T^(2*Fintype.card I)*2^(2*v)) M hM h0 hd
    (fun H => commonDegree_sieve_fiber_card q hh H)
  calc
    _ = ∑ a : A, |jointRemainderProbability q p n (M a) 0 -
        (degreeNorm q (fun i => (M a i).natDegree))⁻¹| := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro e _
      exact (sum_coe_sort ((univ : Finset (PrimeAtom q ℓ)).powersetCard h)
        (fun J => |jointRemainderProbability q p n (commonDegreeSieveModulus q e J) 0 -
          (degreeNorm q (fun i => (commonDegreeSieveModulus q e J i).natDegree))⁻¹|)).symm
    _ ≤ _ := by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using herr

end TaylorGalois.RandomPolynomial

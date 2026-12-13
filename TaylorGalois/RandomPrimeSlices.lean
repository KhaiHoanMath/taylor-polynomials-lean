import TaylorGalois.RandomPrimeAtoms

/-!
# Coordinate slices of a prime-atom sieve subset

A subset of the disjoint prime-atom family corresponds to one prime set
in each residue field. Its total cardinality and tuple product are
preserved exactly, so the global Brun sieve fits the smooth-fiber bound.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] (q : I → ℕ) [∀ i, Fact (q i).Prime] (ℓ : ℕ)

def primeAtomFiber (J : Finset (PrimeAtom q ℓ)) (i : I) :
    Finset (unitPrimePolynomialsUpTo (ZMod (q i)) ℓ) :=
  univ.filter (fun P => (⟨i,P⟩ : PrimeAtom q ℓ) ∈ J)

def primeAtomSlice (J : Finset (PrimeAtom q ℓ)) (i : I) : Finset (ZMod (q i))[X] :=
  (primeAtomFiber q ℓ J i).image Subtype.val

omit [Fintype I] in
theorem primeAtomSlice_subset (J : Finset (PrimeAtom q ℓ)) (i : I) :
    primeAtomSlice q ℓ J i ⊆ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ := by
  intro P hP
  obtain ⟨Q,_,rfl⟩ := mem_image.mp hP
  exact Q.property

omit [Fintype I] in
theorem mem_primeAtomSlice (J : Finset (PrimeAtom q ℓ)) (i : I)
    (P : unitPrimePolynomialsUpTo (ZMod (q i)) ℓ) :
    P.val ∈ primeAtomSlice q ℓ J i ↔ (⟨i,P⟩ : PrimeAtom q ℓ) ∈ J := by
  constructor
  · intro h
    obtain ⟨Q,hQ,he⟩ := mem_image.mp h
    have hqp : Q=P := Subtype.ext he
    subst Q
    exact (mem_filter.mp hQ).2
  · intro h
    exact mem_image.mpr ⟨P,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem primeAtom_sigma_fibers (J : Finset (PrimeAtom q ℓ)) :
    (univ.sigma (primeAtomFiber q ℓ J)) = J := by
  ext a
  rcases a with ⟨i,P⟩
  simp only [mem_sigma,mem_univ,primeAtomFiber,mem_filter,true_and]

theorem primeAtomSlice_card_sum (J : Finset (PrimeAtom q ℓ)) :
    (∑ i, (primeAtomSlice q ℓ J i).card) = J.card := by
  calc
    _ = ∑ i, (primeAtomFiber q ℓ J i).card :=
      sum_congr rfl (fun i _ => card_image_of_injective _ Subtype.val_injective)
    _ = (univ.sigma (primeAtomFiber q ℓ J)).card := (card_sigma _ _).symm
    _ = _ := by rw [primeAtom_sigma_fibers]

theorem primeAtomSlice_product (J : Finset (PrimeAtom q ℓ)) (i : I) :
    tupleProduct (primeAtom q ℓ) J i = ∏ P ∈ primeAtomSlice q ℓ J i,P := by
  unfold tupleProduct
  conv_lhs => rw [← primeAtom_sigma_fibers q ℓ J]
  rw [prod_sigma,prod_eq_single i]
  · simp only [primeAtom,Pi.mulSingle_eq_same]
    symm
    exact prod_image (s := primeAtomFiber q ℓ J i) (g := Subtype.val)
      (f := fun P : (ZMod (q i))[X] => P) (fun P _ Q _ h => Subtype.ext h)
  · intro j _ hji
    simp only [primeAtom,Pi.mulSingle_eq_of_ne hji.symm,prod_const_one]
  · simp

omit [Fintype I] in
theorem primeAtomSlice_injective : Function.Injective (primeAtomSlice q ℓ) := by
  intro J H h
  ext a
  rcases a with ⟨i,P⟩
  rw [← mem_primeAtomSlice q ℓ J i P,← mem_primeAtomSlice q ℓ H i P,congrFun h i]

end TaylorGalois.RandomPolynomial

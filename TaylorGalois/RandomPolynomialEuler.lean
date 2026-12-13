import TaylorGalois.RandomPrimePolynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Field.GeomSum

/-!
# A finite Euler-product bound over a finite field

Unique factorization embeds every monic polynomial of degree at most m
into a finite box of prime-factor exponents.  Summing reciprocal norms
over that box gives the elementary Euler-product bound in Bary-Soroker,
Koukoulopoulos and Kozma, Lemma 8.3.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

variable (K : Type*) [Field K] [Fintype K]

abbrev BoundedMonic (m : ℕ) := Σ d : Fin (m+1), MonicDegree K d.val

omit [Fintype K] in
theorem boundedMonic_val_injective (m : ℕ) :
    Function.Injective (fun A : BoundedMonic K m => A.2.val) := by
  rintro ⟨d,P⟩ ⟨e,Q⟩ h
  have hd : d = e := Fin.ext (P.property.2.symm.trans ((congrArg natDegree h).trans Q.property.2))
  subst e
  congr 1
  exact Subtype.ext h

def monicPolynomialsUpTo (m : ℕ) : Finset K[X] :=
  univ.image (fun A : BoundedMonic K m => A.2.val)

@[simp] theorem mem_monicPolynomialsUpTo (m : ℕ) (P : K[X]) :
    P ∈ monicPolynomialsUpTo K m ↔ P.Monic ∧ P.natDegree ≤ m := by
  constructor
  · intro h
    obtain ⟨A,_,rfl⟩ := mem_image.mp h
    exact ⟨A.2.property.1,A.2.property.2.le.trans (Nat.le_of_lt_succ A.1.isLt)⟩
  · rintro ⟨hm,hd⟩
    exact mem_image.mpr ⟨⟨⟨P.natDegree,Nat.lt_succ_of_le hd⟩,⟨P,hm,rfl⟩⟩,mem_univ _,rfl⟩

def primePolynomialsUpTo (m : ℕ) : Finset K[X] :=
  (monicPolynomialsUpTo K m).filter Irreducible

@[simp] theorem mem_primePolynomialsUpTo (m : ℕ) (P : K[X]) :
    P ∈ primePolynomialsUpTo K m ↔ P.Monic ∧ P.natDegree ≤ m ∧ Irreducible P := by
  simp only [primePolynomialsUpTo,mem_filter,mem_monicPolynomialsUpTo,and_assoc]

omit [Fintype K] in
theorem monic_prod_normalizedFactors {P : K[X]} (hP : P.Monic) :
    (normalizedFactors P).prod = P := by
  simpa only [hP.leadingCoeff,map_one,one_mul] using leadingCoeff_mul_prod_normalizedFactors P

omit [Fintype K] in
theorem normalizedFactors_card_le_degree {P : K[X]} (hP : P.Monic) :
    (normalizedFactors P).card ≤ P.natDegree := by
  have hd : P.natDegree = ((normalizedFactors P).map natDegree).sum := by
    calc
      _ = (normalizedFactors P).prod.natDegree := congrArg natDegree (monic_prod_normalizedFactors K hP).symm
      _ = _ := natDegree_multiset_prod _ (zero_notMem_normalizedFactors P)
  rw [hd]
  simpa using Multiset.sum_map_le_sum_map (fun _ : K[X] => (1 : ℕ)) natDegree
    (fun F hF => (irreducible_of_normalized_factor F hF).natDegree_pos)

theorem normalizedFactors_subset_primesUpTo {P : K[X]} (hP : P.Monic)
    {m : ℕ} (hm : P.natDegree ≤ m) :
    (normalizedFactors P).toFinset ⊆ primePolynomialsUpTo K m := by
  intro F hF
  have hh := (Polynomial.mem_normalizedFactors_iff hP.ne_zero).mp (Multiset.mem_toFinset.mp hF)
  exact (mem_primePolynomialsUpTo K m F).mpr
    ⟨hh.2.1,(natDegree_le_of_dvd hh.2.2 hP.ne_zero).trans hm,hh.1⟩

def factorExponentBox (m : ℕ) (P : BoundedMonic K m) :
    primePolynomialsUpTo K m → Fin (m+1) :=
  fun F => ⟨(normalizedFactors P.2.val).count F.val,
    Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans
      ((normalizedFactors_card_le_degree K P.2.property.1).trans
        (P.2.property.2.le.trans (Nat.le_of_lt_succ P.1.isLt))))⟩

theorem factorExponentBox_prod (m : ℕ) (P : BoundedMonic K m) :
    (∏ F : primePolynomialsUpTo K m, F.val ^ (factorExponentBox K m P F).val) = P.2.val := by
  dsimp only [factorExponentBox]
  calc
    _ = ∏ F ∈ primePolynomialsUpTo K m, F^(normalizedFactors P.2.val).count F :=
      prod_coe_sort _ _
    _ = P.2.val := by
      rw [← prod_multiset_count_of_subset (normalizedFactors P.2.val)
    (primePolynomialsUpTo K m) (normalizedFactors_subset_primesUpTo K P.2.property.1
      (P.2.property.2.le.trans (Nat.le_of_lt_succ P.1.isLt)))]
      exact monic_prod_normalizedFactors K P.2.property.1

theorem factorExponentBox_injective (m : ℕ) :
    Function.Injective (factorExponentBox K m) := by
  intro P Q h
  apply boundedMonic_val_injective K m
  change P.2.val = Q.2.val
  rw [← factorExponentBox_prod K m P,← factorExponentBox_prod K m Q]
  apply prod_congr rfl
  intro F _
  rw [h]

end TaylorGalois.RandomPolynomial

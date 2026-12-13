import TaylorGalois.RandomReducedFractions
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Real.Basic

/-!
# The upper prime-polynomial estimate

The monic irreducibles of degree d over a finite field have disjoint
irreducible factors and their product divides X^(q^d)-X. Comparing degrees
proves d*pi_q(d) <= q^d, the upper bound in Proposition 8.1 of
Bary-Soroker, Koukoulopoulos and Kozma, *Irreducibility of random
polynomials: general measures*, https://arxiv.org/abs/2007.14567.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable (K : Type*) [Field K] [Fintype K]

/-- The finite set of monic irreducible polynomials of a specified degree. -/
def primePolynomials (d : ℕ) : Finset (MonicDegree K d) :=
  univ.filter fun f => Irreducible f.val

@[simp] theorem mem_primePolynomials {d : ℕ} (f : MonicDegree K d) :
    f ∈ primePolynomials K d ↔ Irreducible f.val := by
  simp [primePolynomials]

/-- The number of monic irreducibles of degree d. -/
def primePolynomialCount (d : ℕ) : ℕ := (primePolynomials K d).card

theorem primePolynomials_pairwise_coprime (d : ℕ) :
    (primePolynomials K d : Set (MonicDegree K d)).Pairwise
      (fun f g => IsCoprime f.val g.val) := by
  intro f hf g _ hne
  rcases (mem_primePolynomials K f |>.mp hf).isCoprime_or_dvd g.val with hc | hd
  · exact hc
  · have he : g.val = f.val := eq_of_monic_of_dvd_of_natDegree_le
      f.property.1 g.property.1 hd (by rw [f.property.2,g.property.2])
    exact (hne (Subtype.ext he.symm)).elim

/-- All the degree-d prime polynomials divide the same Frobenius polynomial. -/
theorem primePolynomials_prod_dvd (d : ℕ) :
    (∏ f ∈ primePolynomials K d, f.val) ∣ X^(Fintype.card K)^d-X := by
  apply Finset.prod_dvd_of_coprime (primePolynomials_pairwise_coprime K d)
  intro f hf
  have hi := (mem_primePolynomials K f).mp hf
  simpa only [Nat.card_eq_fintype_card,f.property.2] using
    (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)).mp
      (by rw [f.property.2])

/-- The elementary upper prime-polynomial theorem, with no asymptotic input. -/
theorem primePolynomialCount_mul_degree_le (d : ℕ) :
    primePolynomialCount K d * d ≤ Fintype.card K ^ d := by
  by_cases hd : d = 0
  · simp [hd]
  have ht := natDegree_le_of_dvd (primePolynomials_prod_dvd K d)
    (FiniteField.X_pow_card_pow_sub_X_ne_zero K hd Fintype.one_lt_card)
  rw [natDegree_prod_of_monic _ _ (fun f _ => f.property.1),
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq K hd Fintype.one_lt_card] at ht
  have he : (∑ f ∈ primePolynomials K d, f.val.natDegree) =
      primePolynomialCount K d * d := by
    calc
      _ = ∑ _f ∈ primePolynomials K d, d := sum_congr rfl (fun f _ => f.property.2)
      _ = _ := by simp [primePolynomialCount]
  rwa [he] at ht

/-- The normalized sum of reciprocal norms of degree-d prime polynomials. -/
theorem sum_primePolynomial_reciprocal_le {d : ℕ} (hd : 0 < d) :
    (∑ _f ∈ primePolynomials K d, (Fintype.card K : ℝ)⁻¹^d) ≤ 1/(d : ℝ) := by
  rw [sum_const,nsmul_eq_mul,inv_pow]
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hc : (primePolynomialCount K d : ℝ) * d ≤ (Fintype.card K : ℝ)^d := by
    exact_mod_cast primePolynomialCount_mul_degree_le K d
  have he : ((primePolynomials K d).card : ℝ)*((Fintype.card K : ℝ)^d)⁻¹*d =
      ((primePolynomialCount K d : ℝ)*d)/((Fintype.card K : ℝ)^d) := by
    simp only [primePolynomialCount,div_eq_mul_inv]
    ring
  rw [he]
  exact (div_le_one (pow_pos hq d)).mpr hc

end TaylorGalois.RandomPolynomial

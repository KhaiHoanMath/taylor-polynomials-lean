import TaylorGalois.RandomDiscrepancyFamily
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Products of coprime polynomial divisor tuples

Distinct subsets of pairwise coprime nonconstant divisor tuples give distinct
joint polynomial moduli. This supplies the injectivity needed when the Brun
sieve error is bounded by the actual averaged discrepancy.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

section Algebra
variable {I A : Type*} {K : I → Type*} [∀ i, Field (K i)]

def tupleProduct (F : A → ∀ i, (K i)[X]) (s : Finset A) : ∀ i, (K i)[X] :=
  fun i => ∏ a ∈ s, F a i

theorem tupleProduct_monic (F : A → ∀ i, (K i)[X])
    (hF : ∀ a i, (F a i).Monic) (s : Finset A) (i : I) :
    (tupleProduct F s i).Monic := monic_prod_of_monic _ _ (fun a _ => hF a i)

theorem tupleProduct_const_ne_zero (F : A → ∀ i, (K i)[X])
    (hF : ∀ a i, (F a i).coeff 0 ≠ 0) (s : Finset A) (i : I) :
    (tupleProduct F s i).coeff 0 ≠ 0 := by
  rw [tupleProduct,coeff_zero_prod]
  exact prod_ne_zero_iff.mpr fun a _ => hF a i

theorem tupleProduct_degree_le (F : A → ∀ i, (K i)[X])
    (hF : ∀ a i, (F a i).Monic) {ℓ : ℕ} (hℓ : ∀ a i, (F a i).natDegree ≤ ℓ)
    (s : Finset A) (i : I) : (tupleProduct F s i).natDegree ≤ s.card*ℓ := by
  rw [tupleProduct,natDegree_prod_of_monic _ _ (fun a _ => hF a i)]
  calc
    _ ≤ ∑ _a ∈ s, ℓ := sum_le_sum fun a _ => hℓ a i
    _ = _ := by simp

theorem tupleProduct_dvd_iff (F : A → ∀ i, (K i)[X])
    (hc : Pairwise fun a b => ∀ i, IsCoprime (F a i) (F b i))
    (s : Finset A) (D : ∀ i, (K i)[X]) :
    (∀ i, tupleProduct F s i ∣ D i) ↔ ∀ a ∈ s, ∀ i, F a i ∣ D i := by
  constructor
  · intro hd a ha i
    exact (dvd_prod_of_mem (fun b => F b i) ha).trans (hd i)
  · intro hd i
    exact Finset.prod_dvd_of_coprime
      (fun a _ b _ hab => hc hab i) (fun a ha => hd a ha i)

theorem tupleProduct_injective (F : A → ∀ i, (K i)[X])
    (hc : Pairwise fun a b => ∀ i, IsCoprime (F a i) (F b i))
    (hn : ∀ a, ∃ i, 0 < (F a i).natDegree) : Function.Injective (tupleProduct F) := by
  have hsub {s t : Finset A} (he : tupleProduct F s = tupleProduct F t) : s ⊆ t := by
    intro a ha
    by_contra hat
    obtain ⟨i,hi⟩ := hn a
    have hd : F a i ∣ tupleProduct F t i := by
      rw [← he]
      exact dvd_prod_of_mem (fun b => F b i) ha
    have hcp : IsCoprime (F a i) (tupleProduct F t i) :=
      IsCoprime.prod_right fun b hb => hc (fun hab : a = b => hat (hab.symm ▸ hb)) i
    have hz := natDegree_eq_zero_of_isUnit (hcp.isUnit_of_dvd hd)
    omega
  intro s t he
  exact Subset.antisymm (hsub he) (hsub he.symm)

/-- A common prefactor may be canceled before testing a product of coprime factors. -/
theorem tupleProduct_prefactor_dvd_iff (F : A → ∀ i, (K i)[X])
    (hc : Pairwise fun a b => ∀ i, IsCoprime (F a i) (F b i))
    (D R : ∀ i, (K i)[X]) (hD : ∀ i, D i ≠ 0) (s : Finset A) :
    (∀ i, D i*tupleProduct F s i ∣ R i) ↔
      (∀ i, D i ∣ R i) ∧ ∀ a ∈ s, ∀ i, D i*F a i ∣ R i := by
  constructor
  · intro h
    refine ⟨fun i => (dvd_mul_right _ _).trans (h i),?_⟩
    intro a ha i
    exact (mul_dvd_mul_left _ (dvd_prod_of_mem (fun b => F b i) ha)).trans (h i)
  · rintro ⟨hd,ha⟩ i
    obtain ⟨r,hr⟩ := hd i
    rw [hr,mul_dvd_mul_iff_left (hD i)]
    apply Finset.prod_dvd_of_coprime (fun a _ b _ hab => hc hab i)
    intro a has
    have hh := ha a has i
    rwa [hr,mul_dvd_mul_iff_left (hD i)] at hh

end Algebra

section Norm
variable {I A : Type*} [Fintype I] (q : I → ℕ) [∀ i, Fact (q i).Prime]

theorem degreeNorm_tuple_mul (D G : ∀ i, (ZMod (q i))[X])
    (hD : ∀ i, (D i).Monic) (hG : ∀ i, (G i).Monic) :
    degreeNorm q (fun i => (D i*G i).natDegree) =
      degreeNorm q (fun i => (D i).natDegree)*degreeNorm q (fun i => (G i).natDegree) := by
  unfold degreeNorm
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only []
  rw [natDegree_mul (hD i).ne_zero (hG i).ne_zero,pow_add]

theorem degreeNorm_tupleProduct (F : A → ∀ i, (ZMod (q i))[X])
    (hF : ∀ a i, (F a i).Monic) (s : Finset A) :
    degreeNorm q (fun i => (tupleProduct F s i).natDegree) =
      ∏ a ∈ s, degreeNorm q (fun i => (F a i).natDegree) := by
  unfold degreeNorm
  calc
    _ = ∏ i, ∏ a ∈ s, (q i : ℝ)^(F a i).natDegree := by
      apply prod_congr rfl
      intro i _
      simp only [tupleProduct]
      rw [natDegree_prod_of_monic _ _ (fun a _ => hF a i),
        prod_pow_eq_pow_sum]
    _ = _ := Finset.prod_comm

theorem degreeNorm_inv_le_one (d : I → ℕ) : (degreeNorm q d)⁻¹ ≤ 1 := by
  apply inv_le_one_of_one_le₀
  apply one_le_prod
  intro i _
  exact one_le_pow₀ (by exact_mod_cast (Fact.out : (q i).Prime).one_lt.le)

end Norm
end TaylorGalois.RandomPolynomial

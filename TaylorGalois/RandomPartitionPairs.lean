import TaylorGalois.RandomDivisorUnion
import TaylorGalois.RandomFactorPartition
import TaylorGalois.RandomPrimePolynomial

/-!
# Two prescribed parts of a polynomial factorization

The finite set of distinct products of two monic prime polynomials gives
a union bound with one averaged discrepancy error. Products of a prime
with itself are included, so the estimate retains repeated factor degrees.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

theorem pair_le_map_iff {A B : Type*} (f : A → B) (s : Multiset A) (k l : B) :
    ({k,l} : Multiset B) ≤ s.map f ↔
      ∃ P Q : A, ({P,Q} : Multiset A) ≤ s ∧ f P = k ∧ f Q = l := by
  constructor
  · intro h
    have hk : k ∈ s.map f := Multiset.mem_of_le h (by simp)
    obtain ⟨P,hP,hPk⟩ := Multiset.mem_map.mp hk
    have h' := h
    rw [← Multiset.cons_erase hP, Multiset.map_cons, hPk] at h'
    have hl : l ∈ (s.erase P).map f := by
      exact Multiset.mem_of_le ((Multiset.cons_le_cons_iff k).mp h') (by simp)
    obtain ⟨Q,hQ,hQl⟩ := Multiset.mem_map.mp hl
    refine ⟨P,Q,?_,hPk,hQl⟩
    rw [← Multiset.cons_erase hP]
    exact Multiset.cons_le_cons P (Multiset.singleton_le.mpr hQ)
  · rintro ⟨P,Q,hPQ,hPk,hQl⟩
    simpa [hPk, hQl] using
      Multiset.map_le_map (f := f) hPQ

variable (K : Type*) [Field K] [Fintype K]

def primePairProducts (k l : ℕ) : Finset K[X] :=
  ((primePolynomials K k) ×ˢ (primePolynomials K l)).image
    (fun z => z.1.val * z.2.val)

theorem primePairProducts_monic {k l : ℕ} {D : K[X]}
    (hD : D ∈ primePairProducts K k l) : D.Monic := by
  obtain ⟨⟨P,Q⟩,_,rfl⟩ := mem_image.mp hD
  exact P.property.1.mul Q.property.1

theorem primePairProducts_degree {k l : ℕ} {D : K[X]}
    (hD : D ∈ primePairProducts K k l) : D.natDegree = k+l := by
  obtain ⟨⟨P,Q⟩,_,rfl⟩ := mem_image.mp hD
  rw [P.property.1.natDegree_mul Q.property.1, P.property.2, Q.property.2]

omit [Fintype K] in
theorem prime_coeff_zero_ne_of_degree {P : K[X]} (hP : Irreducible P)
    (hm : P.Monic) (hd : 2 ≤ P.natDegree) : P.coeff 0 ≠ 0 := by
  intro h0
  have he : (X : K[X]) = P := eq_of_monic_of_associated monic_X hm
    (irreducible_X.associated_of_dvd hP (X_dvd_iff.mpr h0))
  rw [← he, natDegree_X] at hd
  omega

theorem primePairProducts_coeff_zero {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {D : K[X]} (hD : D ∈ primePairProducts K k l) : D.coeff 0 ≠ 0 := by
  obtain ⟨⟨P,Q⟩,hPQ,rfl⟩ := mem_image.mp hD
  obtain ⟨hP,hQ⟩ := mem_product.mp hPQ
  rw [mul_coeff_zero]
  exact mul_ne_zero
    (prime_coeff_zero_ne_of_degree K ((mem_primePolynomials K P).mp hP)
      P.property.1 (by rwa [P.property.2]))
    (prime_coeff_zero_ne_of_degree K ((mem_primePolynomials K Q).mp hQ)
      Q.property.1 (by rwa [Q.property.2]))

theorem exists_primePairProduct_of_parts {f : K[X]} (hf : f.Monic) {k l : ℕ}
    (hparts : ({k,l} : Multiset ℕ) ≤ (normalizedFactors f).map Polynomial.natDegree) :
    ∃ D ∈ primePairProducts K k l, D ∣ f := by
  obtain ⟨P,Q,hPQ,hPk,hQl⟩ :=
    (pair_le_map_iff Polynomial.natDegree (normalizedFactors f) k l).mp hparts
  have hP := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
    (Multiset.mem_of_le hPQ (by simp : P ∈ ({P,Q} : Multiset K[X])))
  have hQ := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
    (Multiset.mem_of_le hPQ (by simp : Q ∈ ({P,Q} : Multiset K[X])))
  refine ⟨P*Q,?_,?_⟩
  · exact mem_image.mpr ⟨(⟨P,hP.2.1,hPk⟩,⟨Q,hQ.2.1,hQl⟩),
      mem_product.mpr ⟨(mem_primePolynomials K _).mpr hP.1,
        (mem_primePolynomials K _).mpr hQ.1⟩,rfl⟩
  · have hd := Multiset.prod_dvd_prod_of_le hPQ
    simpa [prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self] using hd

theorem sum_primePairProducts_reciprocal_le {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (∑ D ∈ primePairProducts K k l, (Fintype.card K : ℝ)⁻¹^D.natDegree) ≤
      1 / ((k : ℝ)*l) := by
  have himage := sum_image_le_of_nonneg (s := (primePolynomials K k) ×ˢ (primePolynomials K l))
    (g := fun z => z.1.val*z.2.val)
    (f := fun D : K[X] => (Fintype.card K : ℝ)⁻¹^D.natDegree)
    (fun _ _ => by positivity)
  calc
    _ ≤ ∑ z ∈ (primePolynomials K k) ×ˢ (primePolynomials K l),
        (Fintype.card K : ℝ)⁻¹^(z.1.val*z.2.val).natDegree := himage
    _ = (∑ _P ∈ primePolynomials K k, (Fintype.card K : ℝ)⁻¹^k) *
        (∑ _Q ∈ primePolynomials K l, (Fintype.card K : ℝ)⁻¹^l) := by
      rw [sum_product, sum_mul_sum]
      apply sum_congr rfl
      intro P _
      apply sum_congr rfl
      intro Q _
      rw [P.property.1.natDegree_mul Q.property.1, P.property.2, Q.property.2, pow_add]
    _ ≤ (1/(k : ℝ))*(1/(l : ℝ)) := mul_le_mul
      (sum_primePolynomial_reciprocal_le K hk) (sum_primePolynomial_reciprocal_le K hl)
      (sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = _ := by ring

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

/-- Actual pair-part probabilities, including repeated factors, are bounded
by `1/(k*l)` plus one averaged discrepancy. -/
theorem polynomial_pair_parts_mass_le {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m : ℕ) (i : I) {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hkl : k+l ≤ m) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ({k,l} : Multiset ℕ) ≤
        factorPartition (monicPolynomial (R := ZMod (q i)) a)) ≤
      1 / ((k : ℝ)*l) + jointBoundedDiscrepancy q p n m := by
  let S := primePairProducts (ZMod (q i)) k l
  have hu := coordinate_divisor_union_mass_le q hp n m i (fun D : S => D.val)
    (fun D => primePairProducts_monic _ D.property)
    (fun D => primePairProducts_coeff_zero _ hk hl D.property)
    (fun D => (primePairProducts_degree _ D.property).le.trans hkl)
    Subtype.val_injective
  have hc : eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ({k,l} : Multiset ℕ) ≤ factorPartition (monicPolynomial (R := ZMod (q i)) a)) ≤
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∃ D : S, D.val ∣ monicPolynomial (R := ZMod (q i)) a) := by
    apply eventMass_mono (vectorMass_nonneg (fun _ a => hp a))
    intro a ha
    change ({k,l} : Multiset ℕ) ≤
      (normalizedFactors (monicPolynomial (R := ZMod (q i)) a)).map Polynomial.natDegree at ha
    have ha' : ({k,l} : Multiset ℕ) ≤
        (normalizedFactors (monicPolynomial (R := ZMod (q i)) a)).map Polynomial.natDegree := ha
    obtain ⟨D,hD,hd⟩ := exists_primePairProduct_of_parts (ZMod (q i))
      (k := k) (l := l) (monicPolynomial_monic a) (by
        convert ha' using 1
        congr
        exact Subsingleton.elim _ _)
    exact ⟨⟨D,hD⟩,hd⟩
  apply (hc.trans hu).trans
  apply add_le_add _ le_rfl
  have he : (∑ D : S, (q i : ℝ)⁻¹^D.val.natDegree) =
      ∑ D ∈ S, (q i : ℝ)⁻¹^D.natDegree :=
    sum_coe_sort S (fun D : (ZMod (q i))[X] => (q i : ℝ)⁻¹^D.natDegree)
  rw [he]
  simpa only [S, ZMod.card] using sum_primePairProducts_reciprocal_le
    (ZMod (q i)) (by omega : 0<k) (by omega : 0<l)

end TaylorGalois.RandomPolynomial

import TaylorGalois.RandomPrimeHarmonic

/-!
# A logarithmic truncation for simultaneous prime avoidance

The actual coefficient-vector probability is bounded by the Euler product
with degree expenditure 2*v*ell per residue field. The sufficient order
condition is logarithmic in ell, using the prime-polynomial harmonic sum.
This is the finite upper-bound-sieve input corresponding to Section 8 of
Bary-Soroker--Koukoulopoulos--Kozma (2023).
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 500000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

/-- A genuine probability estimate for D dividing the sampled polynomial
while every residual reduction avoids all unit-constant primes up to ell. -/
theorem joint_small_prime_avoidance_log {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ v : ℕ) (D : ∀ i, (ZMod (q i))[X])
    (hD : ∀ i, (D i).Monic) (hD0 : ∀ i, (D i).coeff 0 ≠ 0)
    (hm : ∀ i, (D i).natDegree+(2*v)*ℓ ≤ m)
    (hv : (6 : ℝ)*Fintype.card I*(1+Real.log ℓ) ≤ 2*v+1) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => (∀ i, D i ∣ monicPolynomial a) ∧
        ∀ i F, F ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ →
          ¬ D i*F ∣ monicPolynomial a) ≤
      2*(degreeNorm q (fun i => (D i).natDegree))⁻¹ *
        (2/(ℓ+1 : ℝ))^(Fintype.card I) +
        (2*v+1 : ℝ)*jointBoundedDiscrepancy q p n m := by
  have horder : 6*(∑ a : PrimeAtom q ℓ,
      (degreeNorm q (fun i => (primeAtom q ℓ a i).natDegree))⁻¹) ≤ 2*v+1 := by
    have hh := mul_le_mul_of_nonneg_left (sum_primeAtom_reciprocal_le_log q ℓ) (by norm_num : (0 : ℝ) ≤ 6)
    exact hh.trans (by simpa only [mul_assoc] using hv)
  have hb := joint_polynomial_euler_sieve q hp n m ℓ v D hD hD0 (primeAtom q ℓ)
    (primeAtom_monic q ℓ) (primeAtom_const_ne_zero q ℓ) (primeAtom_coprime q ℓ)
    (primeAtom_nonconstant q ℓ) (primeAtom_degree_le q ℓ) hm univ horder
  calc
    _ ≤ eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => (∀ i, D i ∣ monicPolynomial a) ∧
          ∀ b ∈ (univ : Finset (PrimeAtom q ℓ)),
            ¬ ∀ i, D i*primeAtom q ℓ b i ∣ monicPolynomial a) := by
      apply eventMass_mono (vectorMass_nonneg (fun _ j => hp j))
      intro a ha
      refine ⟨ha.1,?_⟩
      rintro ⟨i,F⟩ _ hh
      apply ha.2 i F.val F.property
      simpa only [primeAtom,Pi.mulSingle_eq_same] using hh i
    _ ≤ _ := hb
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (primeAtom_euler_le q ℓ)
      (mul_nonneg (by norm_num) (inv_nonneg.mpr (degreeNorm_pos q _).le))) le_rfl

end TaylorGalois.RandomPolynomial

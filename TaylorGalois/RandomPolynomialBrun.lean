import TaylorGalois.RandomDivisorSieve
import TaylorGalois.RandomBrunEuler

/-!
# An explicit Euler-product upper-bound sieve for sampled polynomials

This is the finite upper-bound sieve used in the factor-anatomy stage of
Bary-Soroker, Koukoulopoulos and Kozma, Section 8.  The truncation is global
over all residue coordinates.  Its error is an explicit multiple of the
actual averaged divisor discrepancy, not a separate sieve assumption.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 300000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {I A : Type*} [Fintype I] [Fintype A] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

omit [Fintype A] in
theorem degreeNorm_inv_le_half (d : I → ℕ) (hd : ∃ i, 0 < d i) :
    (degreeNorm q d)⁻¹ ≤ 1/2 := by
  obtain ⟨i,hi⟩ := hd
  have hq (j : I) : (1 : ℝ) ≤ q j := by
    exact_mod_cast (Fact.out : (q j).Prime).one_lt.le
  have h2 : (2 : ℝ) ≤ degreeNorm q d := by
    calc
      _ ≤ (q i : ℝ) := by exact_mod_cast (Fact.out : (q i).Prime).two_le
      _ ≤ (q i : ℝ)^d i := le_self_pow₀ (hq i) hi.ne'
      _ = ∏ j ∈ ({i} : Finset I), (q j : ℝ)^d j := (prod_singleton _ _).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le (subset_univ _)
        (fun j _ => (zero_le_one.trans (one_le_pow₀ (hq j))))
        (fun j _ _ => one_le_pow₀ (hq j))
  simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2

/-- The actual finite probability of a specified divisor whose residual
factor avoids a coprime family.  The order condition controls the omitted
Brun term, leaving twice the Euler product and the actual Δ error. -/
theorem joint_polynomial_euler_sieve {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ v : ℕ) (D : ∀ i, (ZMod (q i))[X])
    (hD : ∀ i, (D i).Monic) (hD0 : ∀ i, (D i).coeff 0 ≠ 0)
    (F : A → ∀ i, (ZMod (q i))[X]) (hF : ∀ a i, (F a i).Monic)
    (hF0 : ∀ a i, (F a i).coeff 0 ≠ 0)
    (hc : Pairwise fun a b => ∀ i, IsCoprime (F a i) (F b i))
    (hn : ∀ a, ∃ i, 0 < (F a i).natDegree)
    (hℓ : ∀ a i, (F a i).natDegree ≤ ℓ)
    (hm : ∀ i, (D i).natDegree+(2*v)*ℓ ≤ m) (s : Finset A)
    (hv : 6*(∑ b ∈ s, (degreeNorm q (fun i => (F b i).natDegree))⁻¹) ≤ 2*v+1) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => (∀ i, D i ∣ monicPolynomial a) ∧
        ∀ b ∈ s, ¬ ∀ i, D i*F b i ∣ monicPolynomial a) ≤
      2*(degreeNorm q (fun i => (D i).natDegree))⁻¹ *
        (∏ b ∈ s, (1-(degreeNorm q (fun i => (F b i).natDegree))⁻¹)) +
        (2*v+1 : ℝ)*jointBoundedDiscrepancy q p n m := by
  have hb := joint_polynomial_brun_upper q hp n m ℓ v D hD hD0 F hF hF0 hc hn hℓ hm s
  have he := elementaryWeight_le_euler s
    (fun b => (inv_pos.mpr (degreeNorm_pos q _)).le)
    (fun b => degreeNorm_inv_le_half q _ (hn b)) (2*v+1) (by exact_mod_cast hv)
  calc
    _ ≤ _ := hb
    _ ≤ (degreeNorm q (fun i => (D i).natDegree))⁻¹ *
        ((∏ b ∈ s, (1-(degreeNorm q (fun i => (F b i).natDegree))⁻¹)) +
          (∏ b ∈ s, (1-(degreeNorm q (fun i => (F b i).natDegree))⁻¹))) +
        (2*v+1 : ℝ)*jointBoundedDiscrepancy q p n m :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
        (inv_nonneg.mpr (degreeNorm_pos q _).le)) le_rfl
    _ = _ := by ring

end TaylorGalois.RandomPolynomial

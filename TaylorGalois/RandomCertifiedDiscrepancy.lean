import TaylorGalois.RandomLinearDiscrepancy
import TaylorGalois.FourierLaw
import TaylorGalois.FourierUniform

/-!
# Certified interval laws with rapid averaged divisor discrepancy decay

The four moduli are the concrete primes 2, 3, 5, and 7.  The existing exact
Fourier certificates discharge the analytic hypotheses: a positive law exists
for every alphabet length at least 26, and the uniform law works from 35.
These are discrepancy results, with no Galois-group conclusion assumed.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 300000
namespace TaylorGalois.RandomPolynomial
open Filter Finset
open scoped Topology BigOperators

/-- The four concrete reduction primes used by the certified coefficient laws. -/
def certifiedPrimes : Fin 4 → ℕ := ![2,3,5,7]

instance certifiedPrimes_prime (i : Fin 4) : Fact (certifiedPrimes i).Prime := by
  refine ⟨?_⟩
  fin_cases i <;> decide

theorem certifiedPrimes_coprime : Pairwise fun i j =>
    (certifiedPrimes i).Coprime (certifiedPrimes j) := by
  unfold Pairwise
  decide

theorem certifiedPrimes_product : ∏ i, certifiedPrimes i = 210 := by decide

/-- A positive interval law on every alphabet of at least 26 letters has rapid
averaged joint discrepancy decay beyond half the polynomial degree. -/
theorem exists_positive_law_linear_discrepancy {L : ℕ} (hL : 26 ≤ L) :
    ∃ p : Fin L → ℝ, (∀ a, 0 < p a) ∧ (∑ a, p a = 1) ∧
      (∀ k : ℕ, Tendsto (fun n : ℕ => (n : ℝ)^k *
        jointBoundedDiscrepancy certifiedPrimes p n (n/2+n/2000)) atTop (𝓝 0)) ∧
      (∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
        jointBoundedDiscrepancy certifiedPrimes p n (n/2+n/2000) ≤ K/(n : ℝ)^k) := by
  obtain ⟨p,hp,hs,h⟩ := Fourier26.exists_law hL
  refine ⟨p,hp,hs,?_,?_⟩
  · intro k
    exact positive_law_fourPrime_linear_discrepancy_rapid certifiedPrimes
      certifiedPrimes_coprime certifiedPrimes_product (by omega) hp hs h k
  · intro k
    exact positive_law_fourPrime_linear_discrepancy_bound certifiedPrimes
      certifiedPrimes_coprime certifiedPrimes_product (by omega) hp hs h k

/-- The uniform interval law has every polynomial discrepancy decay rate once
the alphabet has at least 35 letters. -/
theorem uniform_law_linear_discrepancy_rapid {L : ℕ} (hL : 35 ≤ L) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^k *
      jointBoundedDiscrepancy certifiedPrimes (fun _ : Fin L => (L : ℝ)⁻¹)
        n (n/2+n/2000)) atTop (𝓝 0) := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hs : ∑ _ : Fin L, (L : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  exact positive_law_fourPrime_linear_discrepancy_rapid certifiedPrimes
    certifiedPrimes_coprime certifiedPrimes_product (by omega)
    (fun _ => inv_pos.mpr hpos) hs (Fourier26.Uniform.fourierTest hL) k

/-- Uniform inverse-polynomial bounds for the certified uniform laws. -/
theorem uniform_law_linear_discrepancy_bound {L : ℕ} (hL : 35 ≤ L) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      jointBoundedDiscrepancy certifiedPrimes (fun _ : Fin L => (L : ℝ)⁻¹)
        n (n/2+n/2000) ≤ K/(n : ℝ)^k := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hs : ∑ _ : Fin L, (L : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  exact positive_law_fourPrime_linear_discrepancy_bound certifiedPrimes
    certifiedPrimes_coprime certifiedPrimes_product (by omega)
    (fun _ => inv_pos.mpr hpos) hs (Fourier26.Uniform.fourierTest hL) k

end TaylorGalois.RandomPolynomial

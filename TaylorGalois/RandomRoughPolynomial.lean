import TaylorGalois.RandomSmallPrimeSieve
import TaylorGalois.RandomCertifiedDiscrepancy

/-!
# A genuine four-field roughness probability bound

For a positive law satisfying the certified Fourier condition, the probability
that all four reductions avoid every unit-constant irreducible polynomial of
degree at most floor(sqrt(n/96)) is O(n^-2). This follows from the finite
upper-bound sieve and the already proved actual averaged discrepancy decay.
The event concerns finite-field factors; it is not rational irreducibility.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 500000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {L : ℕ} (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]

def jointRoughMass (p : Fin L → ℝ) (n ℓ : ℕ) : ℝ :=
  eventMass (vectorMass (fun _ : Fin n => p))
    (fun a => ∀ i F, F ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ →
      ¬ F ∣ monicPolynomial a)

/-- A complete inverse-square estimate for simultaneous finite-field roughness. -/
theorem positive_law_joint_roughness_bound
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 96 ≤ n →
      jointRoughMass q p n (Nat.sqrt (n/96)) ≤ C/(n : ℝ)^2 := by
  obtain ⟨K,hK,hbound⟩ := positive_law_fourPrime_half_discrepancy_bound q hc hprod hL hp hs h 3
  refine ⟨32*96^2+50*K,by positivity,?_⟩
  intro n hn
  let b := Nat.sqrt (n/96)
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by positivity
  have hb1 : 1 ≤ b := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (by decide : 0 < 96)).mpr (by simpa using hn))
  have hb2 : b^2 ≤ n/96 := Nat.sqrt_le' (n/96)
  have h96 : 96*b^2 ≤ n := by
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by decide : 0 < 96)).mp hb2
  have hbudget : 24*(b+1)*b ≤ n/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    nlinarith
  have hbN : b ≤ n := (Nat.sqrt_le_self (n/96)).trans (Nat.div_le_self n 96)
  have hbR : (b : ℝ) ≤ n := by exact_mod_cast hbN
  have hcoef : (24*(b+1)+1 : ℝ) ≤ 50*n := by nlinarith
  have huN : n < 96*(b+1)^2 := by
    have hh := (Nat.div_lt_iff_lt_mul (by decide : 0 < 96)).mp (Nat.lt_succ_sqrt' (n/96))
    simpa only [Nat.mul_comm] using hh
  have hu : (n : ℝ) ≤ 96*(b+1 : ℝ)^2 := by exact_mod_cast huN.le
  have hu2 := pow_le_pow_left₀ (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hu 2
  have hm : 2*(2/(b+1 : ℝ))^4 ≤ (32*96^2)/(n : ℝ)^2 := by
    have hb0 : (0 : ℝ) < b+1 := by positivity
    have he : 2*(2/(b+1 : ℝ))^4 = 32/(b+1 : ℝ)^4 := by rw [div_pow]; ring
    rw [he]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [hu2]
  have herr : (24*(b+1)+1 : ℝ)*jointBoundedDiscrepancy q p n (n/2) ≤
      (50*K)/(n : ℝ)^2 := by
    calc
      _ ≤ (50*n)*(K/(n : ℝ)^3) :=
        mul_le_mul hcoef (hbound n hn1) (jointBoundedDiscrepancy_nonneg q p n (n/2)) (by positivity)
      _ = _ := by field_simp [hn0.ne']
  have hsieve := joint_small_prime_avoidance_explicit q (fun a => (hp a).le)
    n (n/2) b (fun _ => 1) (fun _ => monic_one) (fun _ => by simp)
    (fun _ => by simpa using hbudget)
  have hh : jointRoughMass q p n b ≤ 2*(2/(b+1 : ℝ))^4 +
      (24*(b+1)+1 : ℝ)*jointBoundedDiscrepancy q p n (n/2) := by
    norm_num [degreeNorm] at hsieve
    simpa only [jointRoughMass,mem_unitPrimePolynomialsUpTo,and_imp] using hsieve
  exact hh.trans ((add_le_add hm herr).trans_eq (by ring))

/-- The exact 26-letter certificate supplies an actual inverse-square roughness law. -/
theorem exists_positive_law_roughness {L : ℕ} (hL : 26 ≤ L) :
    ∃ p : Fin L → ℝ, (∀ a, 0 < p a) ∧ (∑ a, p a = 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 96 ≤ n →
        jointRoughMass certifiedPrimes p n (Nat.sqrt (n/96)) ≤ C/(n : ℝ)^2 := by
  obtain ⟨p,hp,hs,h⟩ := Fourier26.exists_law hL
  exact ⟨p,hp,hs,positive_law_joint_roughness_bound certifiedPrimes
    certifiedPrimes_coprime certifiedPrimes_product (by omega) hp hs h⟩

/-- The uniform law has the same concrete finite-field roughness rate from 35 letters. -/
theorem uniform_law_roughness_bound {L : ℕ} (hL : 35 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 96 ≤ n →
      jointRoughMass certifiedPrimes (fun _ : Fin L => (L : ℝ)⁻¹)
        n (Nat.sqrt (n/96)) ≤ C/(n : ℝ)^2 := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hs : ∑ _ : Fin L, (L : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  exact positive_law_joint_roughness_bound certifiedPrimes
    certifiedPrimes_coprime certifiedPrimes_product (by omega)
    (fun _ => inv_pos.mpr hpos) hs (Fourier26.Uniform.fourierTest hL)

end TaylorGalois.RandomPolynomial

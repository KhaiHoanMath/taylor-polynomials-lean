import TaylorGalois.RandomCommonDegreeErrors
import TaylorGalois.RandomBrunFamily
import TaylorGalois.RandomPrimeHarmonic

/-!
# A finite common-factor-degree sieve with actual averaged error

This is the finite core of BSK Lemma 9.4. On the event that every selected
smooth part has degree at most `s` and at most `T` monic divisors, an actual
unit-constant common factor degree is rare. The full Euler product is
retained, and the only error is the actual averaged divisor discrepancy.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical
variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

def jointPrimeEuler (ℓ : ℕ) : ℝ :=
  ∏ i, ∏ P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ,
    (1-(q i : ℝ)⁻¹^P.natDegree)

theorem jointPrimeEuler_nonneg (ℓ : ℕ) : 0 ≤ jointPrimeEuler q ℓ := by
  apply prod_nonneg
  intro i _
  apply prod_nonneg
  intro P _
  apply sub_nonneg.mpr
  apply pow_le_one₀ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : (q i).Prime).one_lt.le)

theorem jointPrimeEuler_eq_atoms (ℓ : ℕ) :
    jointPrimeEuler q ℓ =
      ∏ a : PrimeAtom q ℓ,(1-(degreeNorm q (fun i => (primeAtom q ℓ a i).natDegree))⁻¹) := by
  simp only [primeAtom_degreeNorm,← inv_pow]
  rw [Fintype.prod_sigma]
  apply prod_congr rfl
  intro i _
  exact (prod_coe_sort (unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
    (fun P : (ZMod (q i))[X] => 1-(q i : ℝ)⁻¹^P.natDegree)).symm

theorem jointPrimeEuler_le (ℓ : ℕ) :
    jointPrimeEuler q ℓ ≤ (2/(ℓ+1 : ℝ))^Fintype.card I := by
  rw [jointPrimeEuler_eq_atoms]
  exact primeAtom_euler_le q ℓ

/-- A completely finite form of the common-degree estimate. It assumes
only nonnegative coefficient weights, explicit degree/order inequalities,
and the regularity conditions inside the event itself. No mixing or
factor-degree probability hypothesis is present. -/
theorem regularCommonDegree_mass_le {p : Fin L → ℝ} (hp : ∀ x, 0 ≤ p x)
    (n m ℓ s T v : ℕ) (k : I → ℕ)
    (hk : ∀ i, s+2*v*ℓ ≤ k i)
    (hm : ∀ i, s+k i+2*v*ℓ ≤ m)
    (hv : (6:ℝ)*Fintype.card I*(1+Real.log ℓ) ≤ 2*v+1) :
    eventMass (vectorMass (fun _ : Fin n => p)) (regularCommonDegreeEvent q ℓ s T k) ≤
      (2:ℝ)^(Fintype.card I+1)*(T:ℝ)^Fintype.card I*jointPrimeEuler q ℓ +
        (2*v+1 : ℝ)*(T:ℝ)^(2*Fintype.card I)*2^(2*v)*jointBoundedDiscrepancy q p n m := by
  let A := CommonDegreeFamily q ℓ s k T
  let c : A → ℝ := fun e => (degreeNorm q (fun i => (commonDegreeModulus q e i).natDegree))⁻¹
  let E := jointPrimeEuler q ℓ
  let err : A → Finset (PrimeAtom q ℓ) → ℝ := fun e J =>
    |jointRemainderProbability q p n (commonDegreeSieveModulus q e J) 0 -
      (degreeNorm q (fun i => (commonDegreeSieveModulus q e J i).natDegree))⁻¹|
  let event : A → (Fin n → Fin L) → Prop := fun e a =>
    (∀ i, commonDegreeModulus q e i ∣ monicPolynomial a) ∧
      ∀ i P, P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ →
        ¬commonDegreeModulus q e i*P ∣ monicPolynomial a
  have hE : 0 ≤ E := jointPrimeEuler_nonneg q ℓ
  have horder : 6*(∑ a : PrimeAtom q ℓ,
      (degreeNorm q (fun i => (primeAtom q ℓ a i).natDegree))⁻¹) ≤ 2*v+1 := by
    have hh := mul_le_mul_of_nonneg_left (sum_primeAtom_reciprocal_le_log q ℓ)
      (by norm_num : (0:ℝ) ≤ 6)
    exact hh.trans (by simpa only [mul_assoc] using hv)
  have hsingle (i : I) : 6*(∑ P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ,
      (q i : ℝ)⁻¹^P.natDegree) ≤ 2*v+1 := by
    let : Nonempty I := ⟨i⟩
    have hc : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
    have hl : 0 ≤ 1+Real.log ℓ := by positivity
    have hh := sum_unitPrime_reciprocal_le_log (ZMod (q i)) ℓ
    rw [ZMod.card] at hh
    have hh' := mul_le_mul_of_nonneg_right hc hl
    nlinarith
  have hmain : (∑ e : A,c e) ≤ (2:ℝ)^Fintype.card I*(T:ℝ)^Fintype.card I :=
    joint_smoothRough_reciprocal_sum_le q k hk hsingle
  have hrow (e : A) : eventMass (vectorMass (fun _ : Fin n => p)) (event e) ≤
      2*c e*E + ∑ h ∈ range (2*v+1), ∑ J ∈ (univ : Finset (PrimeAtom q ℓ)).powersetCard h,err e J := by
    have hb := joint_polynomial_brun_individual_errors q hp n v (commonDegreeModulus q e)
      (fun i => smoothRoughModulus_monic _ (e i)) (primeAtom q ℓ) (primeAtom_monic q ℓ)
      (primeAtom_coprime q ℓ) (primeAtom_nonconstant q ℓ) univ horder
    rw [← jointPrimeEuler_eq_atoms] at hb
    apply le_trans _ hb
    apply eventMass_mono (vectorMass_nonneg (fun _ x => hp x))
    intro a ha
    refine ⟨ha.1,?_⟩
    rintro ⟨i,P⟩ _ hP
    exact ha.2 i P.val P.property (by
      simpa only [primeAtom,Pi.mulSingle_eq_same] using hP i)
  have herr (h : ℕ) (hh : h ∈ range (2*v+1)) :
      (∑ e : A,∑ J ∈ (univ : Finset (PrimeAtom q ℓ)).powersetCard h,err e J) ≤
        (T:ℝ)^(2*Fintype.card I)*2^(2*v)*jointBoundedDiscrepancy q p n m :=
    commonDegree_sieve_error_le q p n m k (by have := mem_range.mp hh; omega) hm
  calc
    _ ≤ ∑ e : A,eventMass (vectorMass (fun _ : Fin n => p)) (event e) :=
      regularCommonDegree_mass_le_sum q hp ℓ s T k
    _ ≤ ∑ e : A,(2*c e*E +
        ∑ h ∈ range (2*v+1),∑ J ∈ (univ : Finset (PrimeAtom q ℓ)).powersetCard h,err e J) :=
      sum_le_sum (fun e _ => hrow e)
    _ = (2*E)*(∑ e : A,c e) +
        ∑ h ∈ range (2*v+1),∑ e : A,
          ∑ J ∈ (univ : Finset (PrimeAtom q ℓ)).powersetCard h,err e J := by
      rw [sum_add_distrib,sum_comm]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl (fun e _ => by ring)
    _ ≤ (2*E)*((2:ℝ)^Fintype.card I*(T:ℝ)^Fintype.card I) +
        ∑ _h ∈ range (2*v+1),
          (T:ℝ)^(2*Fintype.card I)*2^(2*v)*jointBoundedDiscrepancy q p n m :=
      add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity)) (sum_le_sum herr)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_succ]
      dsimp only [E]
      ring

end TaylorGalois.RandomPolynomial

import TaylorGalois.RandomMultiplicityNorm
import TaylorGalois.RandomPrimeSquareSum
import TaylorGalois.RandomDivisorUnion

/-!
# An actual probability tail for repeated small prime factors

Excess prime multiplicity at least 2t produces a square divisor with t
prime factors. Distinct square divisors contribute one averaged error Δ;
their reciprocal norms have total at most (3/4)^t. This supplies a genuine
finite upper-tail estimate, with no independence between reductions.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

theorem monic_square_injective {K : Type*} [Field K] {f g : K[X]}
    (hf : f.Monic) (hg : g.Monic) (he : f^2=g^2) : f=g := by
  have hh := congrArg normalizedFactors he
  rw [normalizedFactors_pow, normalizedFactors_pow] at hh
  have hn : normalizedFactors f = normalizedFactors g := by
    apply Multiset.ext.mpr
    intro P
    have hp := congrArg (Multiset.count P) hh
    simp only [two_nsmul, Multiset.count_add] at hp
    omega
  rw [← monic_prod_normalizedFactors K hf, ← monic_prod_normalizedFactors K hg, hn]

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

theorem repeated_prime_factor_tail {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ t : ℕ) (hm : 2*ℓ*t ≤ m) (i : I) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => 2*t ≤ repeatedPrimeCount
        (factorPart (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
          (monicPolynomial a))) ≤
      (3/4 : ℝ)^t + jointBoundedDiscrepancy q p n m := by
  let K := ZMod (q i)
  let S := unitPrimePolynomialsUpTo K ℓ
  let A := MultiplicityMonic K S (ℓ*t) t
  let D : A → K[X] := fun B => B.val.val.2.val^2
  have hD (B : A) : (D B).Monic := B.val.val.2.property.1.pow 2
  have h0 (B : A) : (D B).coeff 0 ≠ 0 := by
    have hb : B.val.val.2.val.coeff 0 ≠ 0 := by
      rw [← B.val.property]
      exact factorPart_const_ne_zero _ _ (fun P hP _ =>
        ((mem_unitPrimePolynomialsUpTo K ℓ P).mp hP).2.2.2)
    simpa only [D,pow_two,mul_coeff_zero] using mul_ne_zero hb hb
  have hd (B : A) : (D B).natDegree ≤ m := by
    have hb := B.val.val.2.property.2.le.trans (Nat.le_of_lt_succ B.val.val.1.isLt)
    dsimp only [D]
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left 2 hb).trans (by simpa only [Nat.mul_assoc] using hm)
  have hi : Function.Injective D := by
    intro B C h
    apply Subtype.ext
    apply Subtype.ext
    apply boundedMonic_val_injective K (ℓ*t)
    exact monic_square_injective B.val.val.2.property.1 C.val.val.2.property.1 h
  have hcover (a : Fin n → Fin L)
      (ha : 2*t ≤ repeatedPrimeCount
        (factorPart (fun P => P ∈ S) (monicPolynomial (R := K) a))) :
      ∃ B : A, D B ∣ monicPolynomial a := by
    obtain ⟨F,hF,hFd,hFt,hFdeg,hFS⟩ := repeatedPrimeCount_square_witness
      (fun P => P ∈ S) (monicPolynomial_monic a)
      (fun P hP _ => ((mem_unitPrimePolynomialsUpTo K ℓ P).mp hP).2.1) ha
    let B : A := ⟨⟨⟨⟨F.natDegree,Nat.lt_succ_of_le hFdeg⟩,⟨F,hF,rfl⟩⟩,hFS⟩,hFt⟩
    exact ⟨B,hFd⟩
  have hmass := eventMass_mono (w := vectorMass (fun _ : Fin n => p))
    (vectorMass_nonneg (fun _ a => hp a)) hcover
  have hu := coordinate_divisor_union_mass_le q hp n m i D hD h0 hd hi
  have hs : (∑ B : A, ((q i : ℝ)⁻¹^2)^B.val.val.2.val.natDegree) ≤
      (∑ P ∈ S, ((q i : ℝ)⁻¹^2)^P.natDegree)^t := by
    exact sum_fixedMultiplicity_weight_le K S
      (fun P hP => ((mem_unitPrimePolynomialsUpTo K ℓ P).mp hP).1)
      (ℓ*t) t (r := (q i : ℝ)⁻¹^2) (sq_nonneg ((q i : ℝ)⁻¹))
  have hweight : (∑ B : A, (q i : ℝ)⁻¹^(D B).natDegree) =
      ∑ B : A, ((q i : ℝ)⁻¹^2)^B.val.val.2.val.natDegree := by
    apply sum_congr rfl
    intro B _
    dsimp only [D]
    rw [natDegree_pow, pow_mul]
  have hprime : (∑ P ∈ S, ((q i : ℝ)⁻¹^2)^P.natDegree) ≤ 3/4 := by
    have hh := sum_unitPrime_reciprocal_square_le K ℓ
    simpa only [K,S,ZMod.card,← pow_mul,Nat.mul_comm] using hh
  have hsum : (∑ B : A, (q i : ℝ)⁻¹^(D B).natDegree) ≤ (3/4 : ℝ)^t := by
    rw [hweight]
    have hbase : 0 ≤ ∑ P ∈ S, ((q i : ℝ)⁻¹^2)^P.natDegree :=
      sum_nonneg (fun P _ => pow_nonneg (sq_nonneg ((q i : ℝ)⁻¹)) P.natDegree)
    exact hs.trans (pow_le_pow_left₀ hbase hprime t)
  exact hmass.trans (hu.trans (add_le_add hsum le_rfl))

end TaylorGalois.RandomPolynomial

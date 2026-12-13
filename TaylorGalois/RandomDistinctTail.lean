import TaylorGalois.RandomMultiplicityWitness
import TaylorGalois.RandomFactorCountTail

/-!
# The actual number of distinct smooth prime factors

The normalized-factor count agrees exactly with the finite prime-divisor
events. Applying the checked binomial-moment estimate in one coordinate
retains the sharp mean 1+log ℓ and still uses the joint discrepancy Δ.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

theorem distinctPrimeCount_factorPart_eq {K : Type*} [Field K]
    (S : Finset K[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    {f : K[X]} (hf : f.Monic) :
    distinctPrimeCount (factorPart (fun P => P ∈ S) f) =
      ((univ : Finset S).filter (fun P => P.val ∣ f)).card := by
  have he : (((univ : Finset S).filter (fun P => P.val ∣ f)).image Subtype.val) =
      (normalizedFactors (factorPart (fun P => P ∈ S) f)).toFinset := by
    ext P
    simp only [mem_image,mem_filter,mem_univ,true_and,Multiset.mem_toFinset,
      normalizedFactors_factorPart,Multiset.mem_filter]
    constructor
    · rintro ⟨Q,hQ,rfl⟩
      exact ⟨(Polynomial.mem_normalizedFactors_iff hf.ne_zero).mpr
        ⟨(hS Q.val Q.property).2,(hS Q.val Q.property).1,hQ⟩,Q.property⟩
    · rintro ⟨hP,hPS⟩
      exact ⟨⟨P,hPS⟩,((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp hP).2.2,rfl⟩
  rw [distinctPrimeCount,← he,card_image_of_injective _ Subtype.val_injective]

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

theorem coordinate_distinct_prime_tail {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ K k : ℕ) (hk : k ≤ K) (hm : k*ℓ ≤ m) (i : I)
    {θ : ℝ} (hθ : 0 ≤ θ) (hmean : 1+Real.log ℓ ≤ θ*(K+1-k : ℕ)) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => K ≤ distinctPrimeCount
        (factorPart (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
          (monicPolynomial a))) ≤
      θ^k+jointBoundedDiscrepancy q p n m := by
  let S := unitPrimePolynomialsUpTo (ZMod (q i)) ℓ
  let F : S → ∀ j, (ZMod (q j))[X] := fun P => primeAtom q ℓ ⟨i,P⟩
  have hF (P : S) (j : I) : (F P j).Monic := primeAtom_monic q ℓ ⟨i,P⟩ j
  have hF0 (P : S) (j : I) : (F P j).coeff 0 ≠ 0 := primeAtom_const_ne_zero q ℓ ⟨i,P⟩ j
  have hc : Pairwise fun P Q : S => ∀ j, IsCoprime (F P j) (F Q j) := by
    intro P Q hpq
    apply primeAtom_coprime q ℓ
    intro he
    exact hpq (eq_of_heq (Sigma.mk.inj he).2)
  have hn (P : S) : ∃ j, 0 < (F P j).natDegree := primeAtom_nonconstant q ℓ ⟨i,P⟩
  have hd (P : S) (j : I) : (F P j).natDegree ≤ ℓ := primeAtom_degree_le q ℓ ⟨i,P⟩ j
  have hsum : (∑ P : S, (degreeNorm q (fun j => (F P j).natDegree))⁻¹) ≤
      1+Real.log ℓ := by
    have he : (∑ P : S, (degreeNorm q (fun j => (F P j).natDegree))⁻¹) =
        ∑ P ∈ S, (q i : ℝ)⁻¹^P.natDegree := by
      calc
        _ = ∑ P : S, (q i : ℝ)⁻¹^P.val.natDegree :=
          sum_congr rfl (fun P _ => by
            dsimp only [F]
            rw [primeAtom_degreeNorm,inv_pow])
        _ = _ := sum_coe_sort S (fun P => (q i : ℝ)⁻¹^P.natDegree)
    rw [he]
    simpa only [ZMod.card,S] using sum_unitPrime_reciprocal_le_log (ZMod (q i)) ℓ
  have hcount (a : Fin n → Fin L) :
      ((univ : Finset S).filter (fun P => ∀ j, F P j ∣ monicPolynomial a)).card =
        distinctPrimeCount (factorPart (fun P => P ∈ S) (monicPolynomial a)) := by
    rw [distinctPrimeCount_factorPart_eq S
      (fun P hP => let hh := (mem_unitPrimePolynomialsUpTo (ZMod (q i)) ℓ P).mp hP
        ⟨hh.1,hh.2.2.1⟩) (monicPolynomial_monic a)]
    congr 1
    ext P
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro hh
      simpa only [F,primeAtom,Pi.mulSingle_eq_same] using hh i
    · intro hh j
      by_cases hji : j=i
      · subst j; simpa only [F,primeAtom,Pi.mulSingle_eq_same] using hh
      · simp [F,primeAtom,Pi.mulSingle_eq_of_ne hji]
  have hh := polynomial_factor_count_geometric_tail q hp n m ℓ K k hk F hF hF0 hc hn hd hm
    univ hθ (hsum.trans hmean)
  have he : eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => K ≤ ((univ : Finset S).filter
        (fun P => ∀ j, F P j ∣ monicPolynomial a)).card) =
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => K ≤ distinctPrimeCount (factorPart (fun P => P ∈ S) (monicPolynomial a))) := by
    congr 1
    funext a
    exact propext (by rw [hcount])
  rw [he] at hh
  exact hh

end TaylorGalois.RandomPolynomial

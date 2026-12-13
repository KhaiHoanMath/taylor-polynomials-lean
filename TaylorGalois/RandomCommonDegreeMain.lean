import TaylorGalois.RandomUniformRough
import TaylorGalois.RandomSmoothEuler
import TaylorGalois.RandomDivisorCount
import TaylorGalois.RandomDivisorProducts

/-!
# Reciprocal-norm main term for the common-degree smooth sieve

A divisor is written as a smooth divisor `D'` of the whole smooth part `B`,
and a rough polynomial `R` of the complementary degree. Exact uniform
rough-polynomial counting retains an Euler product; the smooth reciprocal
sum cancels that product. The resulting bound is `2*T` per field, where
`T` bounds the number of divisors of `B`. No factor-degree probability
estimate is assumed.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

variable (K : Type*) [Field K] [Fintype K]

abbrev RestrictedSmoothMonic (S : Finset K[X]) (s T : ℕ) :=
  {B : SmoothMonic K S s // (monicDivisors B.val.2.val).card ≤ T}


instance (priority := 1100) restrictedSmoothMonicFintype (S : Finset K[X]) (s T : ℕ) :
    Fintype (RestrictedSmoothMonic K S s T) :=
  @Subtype.fintype (SmoothMonic K S s)
    (fun B => (monicDivisors B.val.2.val).card ≤ T) (Classical.decPred _) inferInstance

abbrev UnitRoughMonic (S : Finset K[X]) (j : ℕ) :=
  {R : MonicDegree K j // R.val.coeff 0 ≠ 0 ∧ factorPart (fun P => P ∈ S) R.val = 1}


instance (priority := 1100) unitRoughMonicFintype (S : Finset K[X]) (j : ℕ) :
    Fintype (UnitRoughMonic K S j) :=
  @Subtype.fintype (MonicDegree K j)
    (fun R => R.val.coeff 0 ≠ 0 ∧ factorPart (fun P => P ∈ S) R.val = 1)
    (Classical.decPred _) inferInstance

abbrev SmoothRoughDivisor (ℓ s k T : ℕ) :=
  Σ B : RestrictedSmoothMonic K (unitPrimePolynomialsUpTo K ℓ) s T,
    Σ D : ↥(monicDivisors B.val.val.2.val),
      UnitRoughMonic K (unitPrimePolynomialsUpTo K ℓ) (k-D.val.natDegree)


instance (priority := 1100) smoothRoughDivisorFintype (ℓ s k T : ℕ) :
    Fintype (SmoothRoughDivisor K ℓ s k T) := by
  unfold SmoothRoughDivisor
  infer_instance

def smoothRoughModulus {ℓ s k T : ℕ} (e : SmoothRoughDivisor K ℓ s k T) : K[X] :=
  e.1.val.val.2.val * e.2.2.val.val

omit [Fintype K] in
theorem factorPart_eq_one_iff_avoids {S : Finset K[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) {R : K[X]} (hR : R.Monic) :
    factorPart (fun P => P ∈ S) R = 1 ↔ ∀ P ∈ S, ¬P ∣ R := by
  rw [factorPart_eq_one_iff]
  constructor
  · intro h P hP hd
    exact h P ((Polynomial.mem_normalizedFactors_iff hR.ne_zero).mpr
      ⟨(hS P hP).2,(hS P hP).1,hd⟩) hP
  · intro h P hP hPS
    exact h P hPS ((Polynomial.mem_normalizedFactors_iff hR.ne_zero).mp hP).2.2

theorem unitRoughMonic_reciprocal_sum_le {ℓ j v : ℕ}
    (hj : 2*v*ℓ ≤ j)
    (hv : 6*(∑ P ∈ unitPrimePolynomialsUpTo K ℓ,
      (Fintype.card K : ℝ)⁻¹^P.natDegree) ≤ 2*v+1) :
    (∑ R : UnitRoughMonic K (unitPrimePolynomialsUpTo K ℓ) j,
      (Fintype.card K : ℝ)⁻¹^R.val.val.natDegree) ≤
      2*∏ P ∈ unitPrimePolynomialsUpTo K ℓ,
        (1-(Fintype.card K : ℝ)⁻¹^P.natDegree) := by
  let S := unitPrimePolynomialsUpTo K ℓ
  let U := UnitRoughMonic K S j
  let e : U → MonicDegree K j := Subtype.val
  have hei : Function.Injective e := Subtype.val_injective
  have hs : univ.image e ⊆ (univ : Finset (MonicDegree K j)).filter
      (fun R => ∀ P ∈ S, ¬P ∣ R.val) := by
    intro R hR
    obtain ⟨R,_,rfl⟩ := mem_image.mp hR
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact (factorPart_eq_one_iff_avoids K (fun P hP =>
      ⟨((mem_unitPrimePolynomialsUpTo K ℓ P).mp hP).1,
       ((mem_unitPrimePolynomialsUpTo K ℓ P).mp hP).2.2.1⟩) R.val.property.1).mp R.property.2
  calc
    _ = ∑ _R : U, (Fintype.card K : ℝ)⁻¹^j :=
      sum_congr rfl (fun R _ => by rw [R.val.property.2])
    _ = ∑ _R ∈ univ.image e, (Fintype.card K : ℝ)⁻¹^j := by
      rw [sum_image (fun a _ b _ he => hei he)]
    _ ≤ ∑ _R ∈ (univ : Finset (MonicDegree K j)).filter
        (fun R => ∀ P ∈ S, ¬P ∣ R.val), (Fintype.card K : ℝ)⁻¹^j :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ _ := uniform_monic_rough_reciprocal hj hv

/-- The precise reciprocal sum needed before the outer Euler factor in
BSK Lemma 9.4. The smooth factor retains all multiplicities. -/
theorem smoothRoughDivisor_reciprocal_sum_le {ℓ s k T v : ℕ}
    (hk : s+2*v*ℓ ≤ k)
    (hv : 6*(∑ P ∈ unitPrimePolynomialsUpTo K ℓ,
      (Fintype.card K : ℝ)⁻¹^P.natDegree) ≤ 2*v+1) :
    (∑ e : SmoothRoughDivisor K ℓ s k T,
      (Fintype.card K : ℝ)⁻¹^(smoothRoughModulus K e).natDegree) ≤ 2*T := by
  let S := unitPrimePolynomialsUpTo K ℓ
  let r : ℝ := (Fintype.card K : ℝ)⁻¹
  let E : ℝ := ∏ P ∈ S,(1-r^P.natDegree)
  let W : SmoothMonic K S s → ℝ := fun B => r^B.val.2.val.natDegree
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := (inv_lt_one_of_one_lt₀ (by exact_mod_cast Fintype.one_lt_card)).le
  have hE : 0 ≤ E := prod_nonneg (fun P _ => sub_nonneg.mpr (pow_le_one₀ hr hr1))
  have hW (B : SmoothMonic K S s) : 0 ≤ W B := pow_nonneg hr _
  have hinner (B : RestrictedSmoothMonic K S s T)
      (D : ↥(monicDivisors B.val.val.2.val)) :
      (∑ R : UnitRoughMonic K S (k-D.val.natDegree),
        r^(B.val.val.2.val*R.val.val).natDegree) ≤ W B.val*(2*E) := by
    have hB := B.val.val.2.property.1
    have hD := (mem_monicDivisors_iff hB).mp D.property
    have hd : D.val.natDegree ≤ s :=
      (natDegree_le_of_dvd hD.2 hB.ne_zero).trans
        (B.val.val.2.property.2.le.trans (Nat.le_of_lt_succ B.val.val.1.isLt))
    calc
      _ = W B.val * ∑ R : UnitRoughMonic K S (k-D.val.natDegree), r^R.val.val.natDegree := by
        rw [mul_sum]
        apply sum_congr rfl
        intro R _
        rw [natDegree_mul hB.ne_zero R.val.property.1.ne_zero,pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (unitRoughMonic_reciprocal_sum_le K (by omega) hv) (hW B.val)
  have hBsum (B : RestrictedSmoothMonic K S s T) :
      (∑ D : ↥(monicDivisors B.val.val.2.val),
        ∑ R : UnitRoughMonic K S (k-D.val.natDegree),
          r^(B.val.val.2.val*R.val.val).natDegree) ≤ (2*T*E)*W B.val := by
    calc
      _ ≤ ∑ _D : ↥(monicDivisors B.val.val.2.val), W B.val*(2*E) :=
        sum_le_sum (fun D _ => hinner B D)
      _ = ((monicDivisors B.val.val.2.val).card : ℝ)*(W B.val*(2*E)) := by
        rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
      _ ≤ (T:ℝ)*(W B.val*(2*E)) := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr B.property) (mul_nonneg (hW B.val) (mul_nonneg (by norm_num) hE))
      _ = _ := by ring
  have hrestrict : (∑ B : RestrictedSmoothMonic K S s T,W B.val) ≤
      ∑ B : SmoothMonic K S s,W B := by
    let e : RestrictedSmoothMonic K S s T → SmoothMonic K S s := Subtype.val
    calc
      _ = ∑ B ∈ univ.image e,W B := by
        rw [sum_image (fun _ _ _ _ he => Subtype.val_injective he)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun B _ _ => hW B)
  have hcancel : E*(∑ B : SmoothMonic K S s,W B) ≤ 1 :=
    smoothMonic_reciprocal_euler_cancellation K S (fun P hP =>
      ⟨((mem_unitPrimePolynomialsUpTo K ℓ P).mp hP).1,
       ((mem_unitPrimePolynomialsUpTo K ℓ P).mp hP).2.2.1⟩) s
  change (∑ e : SmoothRoughDivisor K ℓ s k T, r^(smoothRoughModulus K e).natDegree) ≤ _
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ B : RestrictedSmoothMonic K S s T,
        ∑ D : ↥(monicDivisors B.val.val.2.val),
          ∑ R : UnitRoughMonic K S (k-D.val.natDegree),
            r^(B.val.val.2.val*R.val.val).natDegree := by
      apply sum_congr rfl
      intro B _
      rw [Fintype.sum_sigma]
      rfl
    _ ≤ ∑ B : RestrictedSmoothMonic K S s T,(2*T*E)*W B.val :=
      sum_le_sum (fun B _ => hBsum B)
    _ = (2*T*E)*(∑ B : RestrictedSmoothMonic K S s T,W B.val) := by rw [mul_sum]
    _ ≤ (2*T*E)*(∑ B : SmoothMonic K S s,W B) :=
      mul_le_mul_of_nonneg_left hrestrict (by positivity)
    _ = (2*T)*(E*(∑ B : SmoothMonic K S s,W B)) := by ring
    _ ≤ (2*T)*1 := mul_le_mul_of_nonneg_left hcancel (by positivity)
    _ = _ := mul_one _

theorem smoothRoughModulus_monic {ℓ s k T : ℕ} (e : SmoothRoughDivisor K ℓ s k T) :
    (smoothRoughModulus K e).Monic := e.1.val.val.2.property.1.mul e.2.2.val.property.1

theorem smoothRoughModulus_const_ne_zero {ℓ s k T : ℕ}
    (e : SmoothRoughDivisor K ℓ s k T) : (smoothRoughModulus K e).coeff 0 ≠ 0 := by
  have hB : e.1.val.val.2.val.coeff 0 ≠ 0 := by
    rw [← e.1.val.property]
    exact factorPart_const_ne_zero _ _ (fun P hP _ =>
      ((mem_unitPrimePolynomialsUpTo K ℓ P).mp hP).2.2.2)
  rw [smoothRoughModulus,mul_coeff_zero]
  exact mul_ne_zero hB e.2.2.property.1

theorem smoothRoughModulus_degree_le {ℓ s k T : ℕ}
    (e : SmoothRoughDivisor K ℓ s k T) : (smoothRoughModulus K e).natDegree ≤ s+k := by
  rw [smoothRoughModulus,natDegree_mul e.1.val.val.2.property.1.ne_zero
    e.2.2.val.property.1.ne_zero,e.2.2.val.property.2]
  exact Nat.add_le_add (e.1.val.val.2.property.2.le.trans
    (Nat.le_of_lt_succ e.1.val.val.1.isLt)) (Nat.sub_le _ _)

variable {I : Type*} [Fintype I] (q : I → ℕ) [∀ i, Fact (q i).Prime]

/-- The finite simultaneous main-term sum, with all coordinates sharing
one degree cutoff but with arbitrary prescribed degree vector. -/
theorem joint_smoothRough_reciprocal_sum_le {ℓ s T v : ℕ} (k : I → ℕ)
    (hk : ∀ i, s+2*v*ℓ ≤ k i)
    (hv : ∀ i, 6*(∑ P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ,
      (q i : ℝ)⁻¹^P.natDegree) ≤ 2*v+1) :
    (∑ e : ∀ i, SmoothRoughDivisor (ZMod (q i)) ℓ s (k i) T,
      (degreeNorm q (fun i => (smoothRoughModulus (ZMod (q i)) (e i)).natDegree))⁻¹) ≤
      (2:ℝ)^Fintype.card I*(T:ℝ)^Fintype.card I := by
  calc
    _ = ∑ e : ∀ i, SmoothRoughDivisor (ZMod (q i)) ℓ s (k i) T,
        ∏ i, (q i : ℝ)⁻¹^(smoothRoughModulus (ZMod (q i)) (e i)).natDegree := by
      apply sum_congr rfl
      intro e _
      simp only [degreeNorm,prod_inv_distrib,inv_pow]
    _ = ∏ i, ∑ e : SmoothRoughDivisor (ZMod (q i)) ℓ s (k i) T,
        (q i : ℝ)⁻¹^(smoothRoughModulus (ZMod (q i)) e).natDegree :=
      (Fintype.prod_sum (fun i (e : SmoothRoughDivisor (ZMod (q i)) ℓ s (k i) T) =>
        (q i : ℝ)⁻¹^(smoothRoughModulus (ZMod (q i)) e).natDegree)).symm
    _ ≤ ∏ _i : I, (2*T : ℝ) := by
      apply prod_le_prod
      · intro i _
        exact sum_nonneg (fun e _ => by positivity)
      · intro i _
        have hh := smoothRoughDivisor_reciprocal_sum_le (ZMod (q i)) (T:=T) (hk i)
          (by simpa only [ZMod.card] using hv i)
        simpa only [ZMod.card] using hh
    _ = _ := by rw [prod_const,card_univ,mul_pow]

end TaylorGalois.RandomPolynomial

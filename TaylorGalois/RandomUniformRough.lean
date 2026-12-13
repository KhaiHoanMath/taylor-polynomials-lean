import TaylorGalois.RandomMonicMultiples
import TaylorGalois.RandomBrunEuler
import TaylorGalois.RandomUnitPrimeEuler
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The full Euler-product roughness bound for uniform monic polynomials

Every intersection appearing in the finite Brun sieve is counted exactly
by multiplication by a fixed monic divisor. Thus there is no discrepancy
error. The full Euler product is retained, so it can cancel the reciprocal
smooth-polynomial sum in the factor-anatomy argument.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 500000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {K I : Type*} [Field K] [Fintype K] [Fintype I]

theorem uniform_monic_coprime_avoidance
    (F : I → K[X]) (hF : ∀ i, (F i).Monic)
    (hc : Pairwise fun i k => IsCoprime (F i) (F k))
    (hpos : ∀ i, 0 < (F i).natDegree)
    {j ℓ v : ℕ} (hℓ : ∀ i, (F i).natDegree ≤ ℓ)
    (hj : 2*v*ℓ ≤ j)
    (hv : 6*(∑ i, (Fintype.card K : ℝ)⁻¹^(F i).natDegree) ≤ 2*v+1) :
    eventMass (fun _R : MonicDegree K j => (Fintype.card K : ℝ)⁻¹^j)
      (fun R => ∀ i, ¬ F i ∣ R.val) ≤
      2*∏ i, (1-(Fintype.card K : ℝ)⁻¹^(F i).natDegree) := by
  let r : ℝ := (Fintype.card K : ℝ)⁻¹
  let t : I → ℝ := fun i => r^(F i).natDegree
  let w : MonicDegree K j → ℝ := fun _ => r^j
  let E : I → MonicDegree K j → Prop := fun i R => F i ∣ R.val
  have hq : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hr : 0 ≤ r := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hrhalf : r ≤ 1/2 := by
    simpa only [r,one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 2) hq
  have ht (i : I) : 0 ≤ t i := pow_nonneg hr _
  have hthalf (i : I) : t i ≤ 1/2 := by
    calc
      _ ≤ r^1 := pow_le_pow_of_le_one hr (by linarith) (hpos i)
      _ ≤ _ := by simpa using hrhalf
  have ht1 (i : I) : t i ≤ 1 := (hthalf i).trans (by norm_num)
  have hw (R : MonicDegree K j) : 0 ≤ w R := pow_nonneg hr _
  have hprod (J : Finset I) (R : MonicDegree K j) :
      (∀ i ∈ J, E i R) ↔ (∏ i ∈ J,F i) ∣ R.val := by
    constructor
    · exact Finset.prod_dvd_of_coprime (hc.set_pairwise _)
    · intro h i hi
      exact (dvd_prod_of_mem F hi).trans h
  have hintersection (k : ℕ) (hk : k ∈ range (2*v+1))
      (J : Finset I) (hJ : J ∈ (univ : Finset I).powersetCard k) :
      eventMass w (fun R => ∀ i ∈ J,E i R) = ∏ i ∈ J,t i := by
    have hD : (∏ i ∈ J,F i).Monic := monic_prod_of_monic J F (fun i _ => hF i)
    have hdeg : (∏ i ∈ J,F i).natDegree = ∑ i ∈ J,(F i).natDegree :=
      natDegree_prod_of_monic J F (fun i _ => hF i)
    have hj' : (∏ i ∈ J,F i).natDegree ≤ j := by
      calc
        _ = ∑ i ∈ J,(F i).natDegree := hdeg
        _ ≤ ∑ _i ∈ J,ℓ := sum_le_sum (fun i _ => hℓ i)
        _ = k*ℓ := by rw [sum_const,(mem_powersetCard.mp hJ).2]; simp
        _ ≤ 2*v*ℓ := Nat.mul_le_mul_right _ (by have := mem_range.mp hk; omega)
        _ ≤ _ := hj
    calc
      _ = eventMass w (fun R => (∏ i ∈ J,F i) ∣ R.val) := by
        congr 1
        funext R
        exact propext (hprod J R)
      _ = r^(∏ i ∈ J,F i).natDegree := uniform_monic_divisor_mass hD hj'
      _ = _ := by rw [hdeg,← prod_pow_eq_pow_sum]
  have hb := brun_upper hw ht ht1 (by norm_num : (0:ℝ) ≤ 1) univ E v
  have herr : (∑ k ∈ range (2*v+1), ∑ J ∈ (univ : Finset I).powersetCard k,
      |eventMass w (fun R => ∀ i ∈ J,E i R)-1*(∏ i ∈ J,t i)|) = 0 := by
    apply sum_eq_zero
    intro k hk
    apply sum_eq_zero
    intro J hJ
    rw [hintersection k hk J hJ,one_mul,sub_self,abs_zero]
  rw [herr,add_zero,one_mul] at hb
  have he := elementaryWeight_le_euler (univ : Finset I) ht hthalf (2*v+1)
    (by simpa only [t,r,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hv)
  have hb' : eventMass w (fun R => ∀ i, ¬E i R) ≤
      (∏ i,(1-t i))+elementaryWeight univ t (2*v+1) := by
    simpa only [mem_univ,forall_const] using hb
  change eventMass w (fun R => ∀ i, ¬E i R) ≤ 2*∏ i,(1-t i)
  linarith only [hb',he]

/-- Uniform monic polynomials with no nonzero-constant irreducible factor
of degree at most `ℓ`. The complete Euler product survives the bound. -/
theorem uniform_monic_rough_reciprocal {j ℓ v : ℕ}
    (hj : 2*v*ℓ ≤ j)
    (hv : 6*(∑ P ∈ unitPrimePolynomialsUpTo K ℓ,
      (Fintype.card K : ℝ)⁻¹^P.natDegree) ≤ 2*v+1) :
    (∑ R : MonicDegree K j with (∀ P ∈ unitPrimePolynomialsUpTo K ℓ, ¬P ∣ R.val),
      (Fintype.card K : ℝ)⁻¹^j) ≤
      2*∏ P ∈ unitPrimePolynomialsUpTo K ℓ,
        (1-(Fintype.card K : ℝ)⁻¹^P.natDegree) := by
  let S := unitPrimePolynomialsUpTo K ℓ
  have hm (P : S) : P.val.Monic := (mem_unitPrimePolynomialsUpTo K ℓ P.val).mp P.property |>.1
  have hi (P : S) : Irreducible P.val :=
    (mem_unitPrimePolynomialsUpTo K ℓ P.val).mp P.property |>.2.2.1
  have hd (P : S) : P.val.natDegree ≤ ℓ :=
    (mem_unitPrimePolynomialsUpTo K ℓ P.val).mp P.property |>.2.1
  have hc : Pairwise fun P Q : S => IsCoprime P.val Q.val := by
    intro P Q hne
    rcases (hi P).isCoprime_or_dvd Q.val with h | h
    · exact h
    · exact (hne (Subtype.ext (eq_of_monic_of_associated (hm P) (hm Q)
        ((hi P).associated_of_dvd (hi Q) h)))).elim
  have hv' : 6*(∑ P : S,(Fintype.card K : ℝ)⁻¹^P.val.natDegree) ≤ 2*v+1 := by
    rw [sum_coe_sort S (fun P : K[X] => (Fintype.card K : ℝ)⁻¹^P.natDegree)]
    exact hv
  have hh := uniform_monic_coprime_avoidance (fun P : S => P.val) hm hc
    (fun P => (hi P).natDegree_pos) hd hj hv'
  rw [prod_coe_sort S (fun P : K[X] => (1-(Fintype.card K : ℝ)⁻¹^P.natDegree))] at hh
  have he : (fun R : MonicDegree K j => ∀ P : S, ¬P.val ∣ R.val) =
      (fun R => ∀ P ∈ S, ¬P ∣ R.val) := by
    funext R
    exact propext ⟨fun h P hP => h ⟨P,hP⟩,fun h P => h P.val P.property⟩
  rw [he,eventMass] at hh
  rw [sum_filter]
  convert hh using 1
  apply sum_congr rfl
  intro R _
  split_ifs <;> rfl

end TaylorGalois.RandomPolynomial

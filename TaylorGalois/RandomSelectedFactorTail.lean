import TaylorGalois.RandomThinnedSieve
import TaylorGalois.RandomDivisorSieve

/-!
# Lower tails for selected coprime polynomial factors

The thinned Brun bound applies to the actual common coefficient vector in
all residue fields. Injectivity of products of coprime factors charges each
intersection discrepancy at most once at each truncation order.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {I A : Type*} [Fintype I] [Fintype A] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

omit [Fintype A] in
theorem polynomial_intersection_errors_le (p : Fin L → ℝ)
    (n m ℓ k : ℕ) (F : A → ∀ i, (ZMod (q i))[X])
    (hF : ∀ a i, (F a i).Monic) (hF0 : ∀ a i, (F a i).coeff 0 ≠ 0)
    (hc : Pairwise fun a b => ∀ i, IsCoprime (F a i) (F b i))
    (hn : ∀ a, ∃ i, 0 < (F a i).natDegree)
    (hℓ : ∀ a i, (F a i).natDegree ≤ ℓ) (hm : k * ℓ ≤ m) (s : Finset A) :
    (∑ J ∈ s.powersetCard k,
      |eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∀ b ∈ J, ∀ i, F b i ∣ monicPolynomial a) -
        ∏ b ∈ J, (degreeNorm q (fun i => (F b i).natDegree))⁻¹|) ≤
      jointBoundedDiscrepancy q p n m := by
  let G : s.powersetCard k → ∀ i, (ZMod (q i))[X] := fun J => tupleProduct F J.val
  have hG (J : s.powersetCard k) (i : I) : (G J i).Monic :=
    tupleProduct_monic F hF J.val i
  have hG0 (J : s.powersetCard k) (i : I) : (G J i).coeff 0 ≠ 0 :=
    tupleProduct_const_ne_zero F hF0 J.val i
  have hGd (J : s.powersetCard k) (i : I) : (G J i).natDegree ≤ m := by
    have hh := tupleProduct_degree_le F hF hℓ J.val i
    rw [(mem_powersetCard.mp J.property).2] at hh
    exact hh.trans hm
  have hGi : Function.Injective G := by
    intro J H he
    exact Subtype.ext (tupleProduct_injective F hc hn he)
  have herr := sum_divisor_errors_le_discrepancy q p n m G hG hG0 hGd hGi
  have hevent (J : Finset A) :
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∀ b ∈ J, ∀ i, F b i ∣ monicPolynomial a) =
      jointRemainderProbability q p n (tupleProduct F J) 0 := by
    rw [jointRemainderProbability_zero_eq_eventMass]
    congr 1
    funext a
    exact propext (tupleProduct_dvd_iff F hc J
      (fun i => monicPolynomial (R := ZMod (q i)) a)).symm
  have hnorm (J : Finset A) :
      (degreeNorm q (fun i => (tupleProduct F J i).natDegree))⁻¹ =
        ∏ b ∈ J, (degreeNorm q (fun i => (F b i).natDegree))⁻¹ := by
    rw [degreeNorm_tupleProduct q F hF J, ← prod_inv_distrib]
  calc
    _ = ∑ J : s.powersetCard k,
        |jointRemainderProbability q p n (G J) 0 -
          (degreeNorm q (fun i => (G J i).natDegree))⁻¹| := by
      rw [← sum_coe_sort]
      apply sum_congr rfl
      intro J _
      rw [hevent, ← hnorm]
    _ ≤ _ := herr

/-- The number of selected coprime factors has an exponential lower tail.
The mean is the sum of their reciprocal norms. Its error is bounded by the
already defined averaged discrepancy of the actual polynomial law. -/
theorem polynomial_selected_factor_lower_tail {p : Fin L → ℝ}
    (hp : ∀ a, 0 ≤ p a) (n m ℓ v : ℕ)
    (F : A → ∀ i, (ZMod (q i))[X])
    (hF : ∀ a i, (F a i).Monic) (hF0 : ∀ a i, (F a i).coeff 0 ≠ 0)
    (hc : Pairwise fun a b => ∀ i, IsCoprime (F a i) (F b i))
    (hn : ∀ a, ∃ i, 0 < (F a i).natDegree)
    (hℓ : ∀ a i, (F a i).natDegree ≤ ℓ) (hm : (2 * v) * ℓ ≤ m)
    (s : Finset A)
    (hv : 3 * (∑ b ∈ s, (degreeNorm q (fun i => (F b i).natDegree))⁻¹) ≤
      2 * v + 1) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ((s.filter (fun b => ∀ i, F b i ∣ monicPolynomial a)).card : ℝ) ≤
        (∑ b ∈ s, (degreeNorm q (fun i => (F b i).natDegree))⁻¹) / 4) ≤
      2 * Real.exp (-(∑ b ∈ s, (degreeNorm q (fun i => (F b i).natDegree))⁻¹) / 4) +
        Real.exp ((∑ b ∈ s, (degreeNorm q (fun i => (F b i).natDegree))⁻¹) / 4) *
          (2 * v + 1 : ℕ) * jointBoundedDiscrepancy q p n m := by
  have hb := count_lower_tail_le_brun
    (w := vectorMass (fun _ : Fin n => p)) (vectorMass_nonneg (fun _ a => hp a))
    (fun b => inv_nonneg.mpr (degreeNorm_pos q _).le)
    (fun b => degreeNorm_inv_le_one q _) s
    (fun b a => ∀ i, F b i ∣ monicPolynomial a) v hv
  have herr : (∑ k ∈ range (2 * v + 1), ∑ J ∈ s.powersetCard k,
      |eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∀ b ∈ J, ∀ i, F b i ∣ monicPolynomial a) -
        ∏ b ∈ J, (degreeNorm q (fun i => (F b i).natDegree))⁻¹|) ≤
      (2 * v + 1 : ℕ) * jointBoundedDiscrepancy q p n m := by
    calc
      _ ≤ ∑ _k ∈ range (2 * v + 1), jointBoundedDiscrepancy q p n m := by
        apply sum_le_sum
        intro k hk
        apply polynomial_intersection_errors_le q p n m ℓ k F hF hF0 hc hn hℓ
        exact (Nat.mul_le_mul_right ℓ (Nat.le_of_lt_succ (mem_range.mp hk))).trans hm
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]
  have hfinal := hb.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr (Real.exp_pos _).le))
  simp only [← mul_assoc] at hfinal
  convert hfinal using 1 <;> congr
  funext a
  apply congrArg (fun k : ℕ => (k : ℝ) ≤
    (∑ b ∈ s, (degreeNorm q (fun i => (F b i).natDegree))⁻¹) / 4)
  apply congrArg Finset.card
  ext b
  simp only [mem_filter]

end TaylorGalois.RandomPolynomial

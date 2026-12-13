import TaylorGalois.RandomDivisorSieve
import TaylorGalois.RandomBrunEuler

/-!
# Factor-count moments controlled by the actual discrepancy

The kth binomial moment of the number of coprime divisor tuples is the
sum of their kth intersection probabilities. Distinct products embed
into the actual discrepancy sum, so the entire moment error costs one Δ.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

theorem eventMass_count_ge_le_moment {Ω A : Type*} [Fintype Ω] [Fintype A]
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (s : Finset A) (E : A → Ω → Prop) (k : ℕ) :
    eventMass w (fun x => k ≤ (s.filter (fun b => E b x)).card) ≤
      intersectionMoment w s E k := by
  rw [intersectionMoment_eq_choose]
  apply sum_le_sum
  intro x _
  by_cases hx : k ≤ (s.filter (fun b => E b x)).card
  · simp only [if_pos hx]
    exact le_mul_of_one_le_right (hw x)
      (by exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hx))
  · simp only [if_neg hx]
    exact mul_nonneg (hw x) (Nat.cast_nonneg _)

variable {I A : Type*} [Fintype I] [Fintype A] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

omit [Fintype A] in
theorem polynomial_intersectionMoment_le {p : Fin L → ℝ}
    (n m ℓ k : ℕ) (F : A → ∀ i, (ZMod (q i))[X])
    (hF : ∀ a i, (F a i).Monic) (hF0 : ∀ a i, (F a i).coeff 0 ≠ 0)
    (hc : Pairwise fun a b => ∀ i, IsCoprime (F a i) (F b i))
    (hn : ∀ a, ∃ i, 0 < (F a i).natDegree)
    (hℓ : ∀ a i, (F a i).natDegree ≤ ℓ) (hm : k*ℓ ≤ m) (s : Finset A) :
    intersectionMoment (vectorMass (fun _ : Fin n => p)) s
      (fun b a => ∀ i, F b i ∣ monicPolynomial a) k ≤
      elementaryWeight s (fun b => (degreeNorm q (fun i => (F b i).natDegree))⁻¹) k +
        jointBoundedDiscrepancy q p n m := by
  let G : s.powersetCard k → ∀ i, (ZMod (q i))[X] := fun J => tupleProduct F J.val
  have hG (J : s.powersetCard k) (i : I) : (G J i).Monic := tupleProduct_monic F hF J.val i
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
    rw [degreeNorm_tupleProduct q F hF J,← prod_inv_distrib]
  calc
    _ = ∑ J : s.powersetCard k, jointRemainderProbability q p n (G J) 0 := by
      unfold intersectionMoment
      rw [← sum_coe_sort]
      apply sum_congr rfl
      intro J _
      exact hevent J.val
    _ ≤ ∑ J : s.powersetCard k,
        ((degreeNorm q (fun i => (G J i).natDegree))⁻¹ +
          |jointRemainderProbability q p n (G J) 0-
            (degreeNorm q (fun i => (G J i).natDegree))⁻¹|) := by
      apply sum_le_sum
      intro J _
      linarith [le_abs_self (jointRemainderProbability q p n (G J) 0-
        (degreeNorm q (fun i => (G J i).natDegree))⁻¹)]
    _ = elementaryWeight s (fun b => (degreeNorm q (fun i => (F b i).natDegree))⁻¹) k +
        ∑ J : s.powersetCard k,
          |jointRemainderProbability q p n (G J) 0-
            (degreeNorm q (fun i => (G J i).natDegree))⁻¹| := by
      rw [sum_add_distrib]
      congr 1
      unfold elementaryWeight
      calc
        _ = ∑ J : s.powersetCard k,
            ∏ b ∈ J.val, (degreeNorm q (fun i => (F b i).natDegree))⁻¹ :=
          sum_congr rfl (fun J _ => hnorm J.val)
        _ = _ := sum_coe_sort (s.powersetCard k)
          (fun J : Finset A => ∏ b ∈ J, (degreeNorm q (fun i => (F b i).natDegree))⁻¹)
    _ ≤ _ := add_le_add le_rfl herr

/-- A quantitative upper tail for the number of distinct coprime factors. -/
theorem polynomial_factor_count_tail {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ k : ℕ) (F : A → ∀ i, (ZMod (q i))[X])
    (hF : ∀ a i, (F a i).Monic) (hF0 : ∀ a i, (F a i).coeff 0 ≠ 0)
    (hc : Pairwise fun a b => ∀ i, IsCoprime (F a i) (F b i))
    (hn : ∀ a, ∃ i, 0 < (F a i).natDegree)
    (hℓ : ∀ a i, (F a i).natDegree ≤ ℓ) (hm : k*ℓ ≤ m) (s : Finset A) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => k ≤ (s.filter (fun b => ∀ i, F b i ∣ monicPolynomial a)).card) ≤
      Real.exp (2*∑ b ∈ s, (degreeNorm q (fun i => (F b i).natDegree))⁻¹)/(2 : ℝ)^k +
        jointBoundedDiscrepancy q p n m := by
  have he := elementaryWeight_exp_bound s
    (fun b => (inv_pos.mpr (degreeNorm_pos q (fun i => (F b i).natDegree))).le) k
  have he' : elementaryWeight s
      (fun b => (degreeNorm q (fun i => (F b i).natDegree))⁻¹) k ≤
      Real.exp (2*∑ b ∈ s, (degreeNorm q (fun i => (F b i).natDegree))⁻¹)/(2 : ℝ)^k := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2^k)).mpr
    exact (mul_comm _ _).le.trans he
  have htail := eventMass_count_ge_le_moment
    (w := vectorMass (fun _ : Fin n => p)) (vectorMass_nonneg (fun _ a => hp a)) s
    (fun b a => ∀ i, F b i ∣ monicPolynomial a) k
  have hmoment := polynomial_intersectionMoment_le (p := p) q n m ℓ k F hF hF0 hc hn hℓ hm s
  convert htail.trans (hmoment.trans (add_le_add he' le_rfl)) using 1 <;> congr
  funext a
  apply congrArg (fun c : ℕ => k ≤ c)
  apply congrArg Finset.card
  ext b
  simp only [mem_filter]

end TaylorGalois.RandomPolynomial

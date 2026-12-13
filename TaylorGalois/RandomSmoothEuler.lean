import TaylorGalois.RandomSmoothPart
import TaylorGalois.RandomPolynomialEulerBound

/-!
# Finite smooth-polynomial Euler cancellation

The reciprocal-norm sum of smooth monic polynomials is bounded by the
inverse Euler product over the permitted primes.  Multiplying by that
Euler product gives a bound of one, uniformly in the degree cutoff.
This is the cancellation needed when the smooth parts are summed in the
common-factor-degree sieve (Bary-Soroker--Koukoulopoulos--Kozma, Lemma 9.4).
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

variable (K : Type*) [Field K] [Fintype K]

abbrev SmoothMonic (s : Finset K[X]) (m : ℕ) :=
  {P : BoundedMonic K m // factorPart (fun F => F ∈ s) P.2.val = P.2.val}

instance (priority := 1100) smoothMonicFintype (s : Finset K[X]) (m : ℕ) :
    Fintype (SmoothMonic K s m) :=
  @Subtype.fintype (BoundedMonic K m)
    (fun P => factorPart (fun F => F ∈ s) P.2.val = P.2.val)
    (Classical.decPred _) inferInstance

def smoothExponentBox (s : Finset K[X]) (m : ℕ) (P : SmoothMonic K s m) :
    s → Fin (m+1) :=
  fun F => ⟨(normalizedFactors P.val.2.val).count F.val,
    Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans
      ((normalizedFactors_card_le_degree K P.val.2.property.1).trans
        (P.val.2.property.2.le.trans (Nat.le_of_lt_succ P.val.1.isLt))))⟩

omit [Fintype K] in
theorem smoothExponentBox_prod (s : Finset K[X]) (m : ℕ) (P : SmoothMonic K s m) :
    (∏ F : s, F.val ^ (smoothExponentBox K s m P F).val) = P.val.2.val := by
  have hs : (normalizedFactors P.val.2.val).toFinset ⊆ s := by
    intro F hF
    exact (factorPart_eq_self_iff (fun F => F ∈ s) P.val.2.property.1).mp
      P.property F (Multiset.mem_toFinset.mp hF)
  dsimp only [smoothExponentBox]
  calc
    _ = ∏ F ∈ s, F^(normalizedFactors P.val.2.val).count F := prod_coe_sort _ _
    _ = P.val.2.val := by
      rw [← prod_multiset_count_of_subset _ s hs]
      exact monic_prod_normalizedFactors K P.val.2.property.1

omit [Fintype K] in
theorem smoothExponentBox_injective (s : Finset K[X]) (m : ℕ) :
    Function.Injective (smoothExponentBox K s m) := by
  intro P Q h
  apply Subtype.ext
  apply boundedMonic_val_injective K m
  change P.val.2.val = Q.val.2.val
  rw [← smoothExponentBox_prod K s m P, ← smoothExponentBox_prod K s m Q]
  exact prod_congr rfl (fun F _ => by rw [h])

omit [Fintype K] in
theorem smoothExponentBox_weight (s : Finset K[X])
    (hs : ∀ F ∈ s, F.Monic) (m : ℕ) (P : SmoothMonic K s m) (r : ℝ) :
    r^P.val.2.val.natDegree =
      ∏ F : s, (r^F.val.natDegree)^(smoothExponentBox K s m P F).val := by
  have hd := congrArg natDegree (smoothExponentBox_prod K s m P)
  rw [natDegree_prod_of_monic _ _ (fun F _ => (hs F.val F.property).pow _)] at hd
  simp only [natDegree_pow] at hd
  rw [← hd, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl (fun F _ => by rw [Nat.mul_comm, pow_mul])

/-- An arbitrary nonnegative degree weight, before the geometric-series bound. -/
theorem sum_smoothMonic_weight_le (s : Finset K[X])
    (hs : ∀ F ∈ s, F.Monic) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ P : SmoothMonic K s m, r^P.val.2.val.natDegree) ≤
      ∏ F : s, ∑ e : Fin (m+1), (r^F.val.natDegree)^e.val := by
  let W : (s → Fin (m+1)) → ℝ := fun e => ∏ F, (r^F.val.natDegree)^(e F).val
  have hW (e : s → Fin (m+1)) : 0 ≤ W e :=
    prod_nonneg fun F _ => pow_nonneg (pow_nonneg hr _) _
  have he := smoothExponentBox_injective K s m
  calc
    _ = ∑ P : SmoothMonic K s m, W (smoothExponentBox K s m P) :=
      sum_congr rfl (fun P _ => smoothExponentBox_weight K s hs m P r)
    _ = ∑ e ∈ univ.image (smoothExponentBox K s m), W e := by
      rw [sum_image (fun P _ Q _ h => he h)]
    _ ≤ ∑ e : s → Fin (m+1), W e :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hW e)
    _ = _ := by
      dsimp only [W]
      exact (Fintype.prod_sum (fun (F : s) (e : Fin (m+1)) =>
        (r^F.val.natDegree)^e.val)).symm

private theorem geom_sum_mul_le_one {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    (1-r) * (∑ e : Fin (m+1), r^e.val) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range, mul_comm, geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hr _)

/-- The full smooth reciprocal sum cancels one full Euler product. -/
theorem smoothMonic_euler_cancellation (s : Finset K[X])
    (hs : ∀ F ∈ s, F.Monic ∧ Irreducible F) (m : ℕ)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    (∏ F ∈ s, (1-r^F.natDegree)) *
      (∑ P : SmoothMonic K s m, r^P.val.2.val.natDegree) ≤ 1 := by
  have hF (F : s) : 0 ≤ 1-r^F.val.natDegree :=
    sub_nonneg.mpr (pow_le_one₀ hr hr1.le)
  have hp : 0 ≤ ∏ F : s, (1-r^F.val.natDegree) := prod_nonneg (fun F _ => hF F)
  have he : (∏ F : s, (1-r^F.val.natDegree)) =
      ∏ F ∈ s, (1-r^F.natDegree) := prod_coe_sort s (fun F : K[X] => 1-r^F.natDegree)
  rw [← he]
  calc
    _ ≤ (∏ F : s, (1-r^F.val.natDegree)) *
        ∏ F : s, ∑ e : Fin (m+1), (r^F.val.natDegree)^e.val :=
      mul_le_mul_of_nonneg_left (sum_smoothMonic_weight_le K s
        (fun F hF => (hs F hF).1) m hr) hp
    _ = ∏ F : s, (1-r^F.val.natDegree) *
        (∑ e : Fin (m+1), (r^F.val.natDegree)^e.val) := (prod_mul_distrib).symm
    _ ≤ ∏ _F : s, (1 : ℝ) := by
      apply prod_le_prod
      · intro F _
        exact mul_nonneg (hF F) (sum_nonneg (fun e _ => pow_nonneg (pow_nonneg hr _) _))
      · intro F _
        exact geom_sum_mul_le_one (pow_nonneg hr _) m
    _ = 1 := by simp

theorem smoothMonic_reciprocal_euler_cancellation (s : Finset K[X])
    (hs : ∀ F ∈ s, F.Monic ∧ Irreducible F) (m : ℕ) :
    (∏ F ∈ s, (1-(Fintype.card K : ℝ)⁻¹^F.natDegree)) *
      (∑ P : SmoothMonic K s m, (Fintype.card K : ℝ)⁻¹^P.val.2.val.natDegree) ≤ 1 := by
  apply smoothMonic_euler_cancellation K s hs m (by positivity)
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast Fintype.one_lt_card)

end TaylorGalois.RandomPolynomial

import TaylorGalois.RandomSmoothEuler

/-!
# A finite Rankin bound for the actual smooth-part degree

A large smooth part has a divisor in a short degree interval. The degree
weight is tilted from q⁻¹ to r, and the finite Euler cancellation bounds
the tilted sum. The resulting probability inequality has one actual
averaged-discrepancy error and an explicit, finite Euler product.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable (K : Type*) [Field K] [Fintype K]

abbrev SmoothHighMonic (s : Finset K[X]) (m u : ℕ) :=
  {P : SmoothMonic K s m // u ≤ P.val.2.val.natDegree}

instance (priority := 1100) smoothHighMonicFintype (s : Finset K[X]) (m u : ℕ) :
    Fintype (SmoothHighMonic K s m u) :=
  @Subtype.fintype (SmoothMonic K s m) (fun P => u ≤ P.val.2.val.natDegree)
    (Classical.decPred _) inferInstance

theorem sum_smoothHighMonic_weight_le (s : Finset K[X])
    (hs : ∀ P ∈ s, P.Monic ∧ Irreducible P) (m u : ℕ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hr1 : r < 1) (har : a ≤ r) :
    (∑ P : SmoothHighMonic K s m u, a^P.val.val.2.val.natDegree) ≤
      (a/r)^u / (∏ P ∈ s, (1-r^P.natDegree)) := by
  let C : ℝ := ∏ P ∈ s, (1-r^P.natDegree)
  have hC : 0 < C := prod_pos (fun P hP => sub_pos.mpr
    (pow_lt_one₀ hr.le hr1 (hs P hP).2.natDegree_pos.ne'))
  have hsmooth : (∑ P : SmoothMonic K s m, r^P.val.2.val.natDegree) ≤ 1/C := by
    apply (le_div_iff₀ hC).mpr
    simpa only [C,mul_comm] using smoothMonic_euler_cancellation K s hs m hr.le hr1
  have hratio : 0 ≤ a/r := div_nonneg ha hr.le
  have hratio1 : a/r ≤ 1 := (div_le_one hr).mpr har
  have hsubset : (∑ P : SmoothHighMonic K s m u, r^P.val.val.2.val.natDegree) ≤
      ∑ P : SmoothMonic K s m, r^P.val.2.val.natDegree := by
    calc
      _ = ∑ P ∈ (univ : Finset (SmoothHighMonic K s m u)).image Subtype.val,
          r^P.val.2.val.natDegree := by rw [sum_image (fun _ _ _ _ h => Subtype.ext h)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun P _ _ => pow_nonneg hr.le _)
  calc
    _ ≤ ∑ P : SmoothHighMonic K s m u, (a/r)^u * r^P.val.val.2.val.natDegree := by
      apply sum_le_sum
      intro P _
      calc
        _ = (a/r)^P.val.val.2.val.natDegree * r^P.val.val.2.val.natDegree := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hratio hratio1 P.property) (pow_nonneg hr.le _)
    _ = (a/r)^u * ∑ P : SmoothHighMonic K s m u, r^P.val.val.2.val.natDegree := by rw [mul_sum]
    _ ≤ (a/r)^u * (1/C) := mul_le_mul_of_nonneg_left (hsubset.trans hsmooth) (pow_nonneg hratio _)
    _ = _ := by simp only [C,div_eq_mul_inv,one_mul]

end TaylorGalois.RandomPolynomial

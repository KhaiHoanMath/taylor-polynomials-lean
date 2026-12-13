import TaylorGalois.SieveBiasSmall
import TaylorGalois.SieveRobustCube
import TaylorGalois.CountFieldSieveLocal

/-!
# The weighted quadratic-character estimate

The reciprocal-root count needs the sum of `1 / sqrt |d|`, rather
than only the number of signed squarefree classes. A bounded number
of classes below `(1 + log₂ n)^6`, together with cubic amplification
above that cutoff, gives a uniform bound for this sum.

The character tests may fail independently for each class. A mean
at least one half suffices; in particular the 19/20 proportion in
the manuscript is covered. The argument uses the finite divisor
weight already proved in `SieveWeightedMoment`, without assuming
a large-sieve or Brun--Titchmarsh theorem.
-/

namespace TaylorGalois.Sieve
open Finset Filter

/-- The weight supplied by a quadratic parametrization of the degrees. -/
noncomputable def classWeight (d : ℤ) : ℝ := 1 / Real.sqrt d.natAbs

theorem classWeight_nonneg (d : ℤ) : 0 ≤ classWeight d := by
  unfold classWeight
  positivity

theorem classWeight_le_one {d : ℤ} (hd : d ≠ 0) : classWeight d ≤ 1 := by
  have h : (1 : ℝ) ≤ Real.sqrt d.natAbs := by
    apply Real.le_sqrt_of_sq_le
    norm_num only [one_pow]
    exact_mod_cast (show 1 ≤ d.natAbs from Int.natAbs_pos.mpr hd)
  unfold classWeight
  exact (div_le_one (by linarith)).mpr h

theorem classWeight_le_inv {d : ℤ} {L : ℕ} (hL : 0 < L)
    (hd : L^2 ≤ d.natAbs) : classWeight d ≤ 1 / (L : ℝ) := by
  have h : (L : ℝ) ≤ Real.sqrt d.natAbs := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hd
  exact one_div_le_one_div_of_le (by positivity) h

/-- The finite weighted estimate, with the small and large classes
separated at a square cutoff. No character input is needed here. -/
theorem weighted_classes_of_counts {D : Finset ℤ} {L C H : ℕ} (hL : 0 < L)
    (hd : ∀ d ∈ D, d ≠ 0)
    (hsmall : (D.filter fun d => d.natAbs ≤ L^2).card ≤ C)
    (hcard : D.card ≤ H*L) :
    (∑ d ∈ D, classWeight d) ≤ (C : ℝ) + H := by
  classical
  let U := D.filter fun d => d.natAbs ≤ L^2
  let V := D.filter fun d => ¬ d.natAbs ≤ L^2
  have hU : (∑ d ∈ U, classWeight d) ≤ C := by
    calc
      _ ≤ ∑ _ ∈ U, (1 : ℝ) := sum_le_sum fun d hm =>
        classWeight_le_one (hd d (mem_filter.mp hm).1)
      _ = (U.card : ℝ) := by simp
      _ ≤ C := by exact_mod_cast hsmall
  have hV : (∑ d ∈ V, classWeight d) ≤ H := by
    calc
      _ ≤ ∑ _ ∈ V, 1 / (L : ℝ) := sum_le_sum fun d hm =>
        classWeight_le_inv hL (le_of_not_ge (mem_filter.mp hm).2)
      _ = (V.card : ℝ) / L := by simp [div_eq_mul_inv]
      _ ≤ (↑(H*L : ℕ) : ℝ) / L := by
        have hvc : V.card ≤ H*L := (card_filter_le _ _).trans hcard
        exact div_le_div_of_nonneg_right (by exact_mod_cast hvc) (by positivity)
      _ = H := by rw [Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity)]
  have he : (∑ d ∈ U, classWeight d) + ∑ d ∈ V, classWeight d =
      ∑ d ∈ D, classWeight d := sum_filter_add_sum_filter_not _ _ _
  rw [← he]
  exact add_le_add hU hV

/-- A uniform bounded weighted mass of signed squarefree classes with
positive character bias on an arbitrary sufficiently large prime set. -/
theorem weighted_classes_bias (A B K : ℕ) :
    ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ B*n) →
      n ≤ K*(Nat.log 2 n+1)*P.card → ∀ D : Finset ℤ,
      (∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ A*n) →
      (∀ d ∈ D, (P.card : ℤ) ≤ 2 * ∑ p ∈ P, chi d p) →
      (∑ d ∈ D, classWeight d) ≤ c := by
  obtain ⟨C,hsmall⟩ := small_classes_bias B K
  let H := 768*((B+1)*K)^3
  refine ⟨C+H, ?_⟩
  filter_upwards [hsmall, eventually_cube (8*A) K, eventually_gt_atTop 0]
    with n hs hc hn
  intro P hp hk D hd ht
  have hcube : 12288*(A*n)^2 ≤ P.card^3 := by
    have h := hc P.card hk
    convert h using 1; ring
  have hcard : D.card ≤ H*(Nat.log 2 n+1)^3 := by
    have h := robust_class_bound hn (fun p hm => ⟨(hp p hm).1,(hp p hm).2.2⟩)
      hd ht hk hcube
    simpa only [H, mul_pow, ← mul_assoc] using h
  have hsmall' : (D.filter fun d => d.natAbs ≤ ((Nat.log 2 n+1)^3)^2).card ≤ C := by
    apply hs P hp hk
    · intro d hm
      obtain ⟨hm,hle⟩ := mem_filter.mp hm
      exact ⟨(hd d hm).1, by simpa only [← pow_mul] using hle⟩
    · exact fun d hm => ht d (mem_filter.mp hm).1
  have hw := weighted_classes_of_counts (by positivity : 0 < (Nat.log 2 n+1)^3)
    (fun d hm => (hd d hm).1.ne_zero) hsmall' hcard
  simpa only [Nat.cast_add] using hw

/-- Passing 19/20 of the tests gives more than the bias required by
the weighted and cubic arguments. The set of failed primes may
depend on the class. -/
theorem character_bias_of_tests {P : Finset ℕ} {d : ℤ}
    (h : 19*P.card ≤ 20*(P.filter fun p => chi d p = 1).card) :
    (P.card : ℤ) ≤ 2 * ∑ p ∈ P, chi d p := by
  let U := P.filter fun p => chi d p = 1
  let V := P.filter fun p => ¬ chi d p = 1
  have hU : (∑ p ∈ U, chi d p) = (U.card : ℤ) := by
    have he : ∀ p ∈ U, chi d p = 1 := fun p hp => (mem_filter.mp hp).2
    rw [sum_congr rfl he]
    simp
  have hV : -(V.card : ℤ) ≤ ∑ p ∈ V, chi d p := by
    calc
      _ = ∑ _ ∈ V, (-1 : ℤ) := by simp
      _ ≤ _ := sum_le_sum fun p _ => (abs_le.mp (chi_abs d p)).1
  have hc : (U.card : ℤ) + V.card = P.card := by
    exact_mod_cast (card_filter_add_card_filter_not (fun p => chi d p = 1) (s := P))
  have hs : (∑ p ∈ U, chi d p) + ∑ p ∈ V, chi d p = ∑ p ∈ P, chi d p :=
    sum_filter_add_sum_filter_not _ _ _
  have hh : 19*(P.card : ℤ) ≤ 20*U.card := by exact_mod_cast h
  omega

/-- The two bounds in the manuscript's quadratic-test lemma. The
prime-number input is the explicit lower bound for the size of `P`;
both constants are independent of the set of square classes. -/
theorem quadratic_tests (A B K : ℕ) :
    ∃ C H : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ B*n) →
      n ≤ K*(Nat.log 2 n+1)*P.card → ∀ D : Finset ℤ,
      (∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ A*n) →
      (∀ d ∈ D, 19*P.card ≤ 20*(P.filter fun p => chi d p = 1).card) →
      D.card ≤ H*(Nat.log 2 n+1)^3 ∧ (∑ d ∈ D, classWeight d) ≤ C := by
  obtain ⟨C,hw⟩ := weighted_classes_bias A B K
  refine ⟨C,768*((B+1)*K)^3,?_⟩
  filter_upwards [hw, eventually_cube (8*A) K, eventually_gt_atTop 0]
    with n hweight hc hn
  intro P hp hk D hd ht
  have hb : ∀ d ∈ D, (P.card : ℤ) ≤ 2 * ∑ p ∈ P, chi d p :=
    fun d hm => character_bias_of_tests (ht d hm)
  refine ⟨?_,hweight P hp hk D hd hb⟩
  have hcube : 12288*(A*n)^2 ≤ P.card^3 := by
    have h := hc P.card hk
    convert h using 1; ring
  have h := robust_class_bound hn (fun p hm => ⟨(hp p hm).1,(hp p hm).2.2⟩)
    hd hb hk hcube
  simpa only [mul_pow, ← mul_assoc] using h

end TaylorGalois.Sieve

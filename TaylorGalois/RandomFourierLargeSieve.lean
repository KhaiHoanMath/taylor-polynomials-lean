import TaylorGalois.RandomLargeSieve
import TaylorGalois.FourierLaw
import Mathlib.Algebra.Field.ZMod

/-!
# The Fourier-test input to the polynomial large sieve

The manuscript's concrete four-prime Fourier test supplies the coordinate
bounds in the finite large-sieve inequality. For every prime divisor q
of 210, arbitrary complementary rational shifts, and every denominator
degree d, the normalized sum of 2d Fourier factors over reduced proper
fractions is at most (199/200)^(2d).

This is a proved single-prime averaging step toward the simultaneous
four-prime estimate. It is not the factor-degree or Galois-group sieve.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Finset Polynomial Real
open scoped BigOperators Classical

/-- The Fourier transform of a finite positive-integer alphabet law. -/
def intervalFourier {L : ℕ} (p : Fin L → ℝ) (x : ℝ) : ℂ :=
  ∑ j : Fin L, (p j : ℂ) * Fourier26.wave (2*π*(j.val+1 : ℝ)*x)

theorem intervalFourier_norm_le_one {L : ℕ} {p : Fin L → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) (x : ℝ) :
    ‖intervalFourier p x‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _),
    Fourier26.norm_wave,mul_one] using (le_of_eq hs)

private theorem sum_zmod_val {q : ℕ} [NeZero q] (f : ℕ → ℝ) :
    (∑ a : ZMod q, f a.val) = ∑ k ∈ range q, f k := by
  apply sum_bij (fun a _ => a.val)
  · intro a _
    exact mem_range.mpr a.val_lt
  · intro a _ b _ h
    exact ZMod.val_injective q h
  · intro k hk
    refine ⟨(k : ZMod q),mem_univ _,?_⟩
    exact ZMod.val_natCast_of_lt (mem_range.mp hk)
  · intro a _
    rfl

/-- The concrete Fourier test bounds every complementary shifted coordinate sum. -/
theorem fourPrime_coordinate_sum {L q r : ℕ} [NeZero q] {p : Fin L → ℝ}
    (h : Fourier26.FourierTest p) (hqr : q*r = 210) (hq : 1 < q) (l : ℤ) :
    (∑ a : ZMod q, ‖intervalFourier p ((a.val : ℝ)/q+(l : ℝ)/r)‖) ≤
      (199/200 : ℝ)*Real.sqrt q := by
  rw [sum_zmod_val (fun k => ‖intervalFourier p ((k : ℝ)/q+(l : ℝ)/r)‖)]
  exact (h q r hqr hq l).le

/-- The actual Fourier test supplies the weights in the polynomial large sieve. -/
theorem fourPrime_farey_L1 {L q r : ℕ} [Fact q.Prime] {p : Fin L → ℝ}
    (h : Fourier26.FourierTest p) (hqr : q*r = 210) (d m : ℕ) (hm : m ≤ 2*d)
    (l : ℕ → ℤ) :
    (∑ u : FareyPair (ZMod q) d, ∏ j ∈ range m,
      ‖intervalFourier p
        (((PowerSeries.coeff (j+1) (reciprocalSeries d u.val.1 u.val.2)).val : ℝ)/q+
          (l j : ℝ)/r)‖) ≤
      (q : ℝ)^(2*d-m) * ((199/200 : ℝ)*Real.sqrt q)^m := by
  simpa only [ZMod.card] using
    polynomial_large_sieve_of_sum_le d m hm
      (fun j (x : ZMod q) => ‖intervalFourier p ((x.val : ℝ)/q+(l j : ℝ)/r)‖)
      (fun _ _ _ => norm_nonneg _)
      (fun j _ => fourPrime_coordinate_sum h hqr (Fact.out : q.Prime).one_lt (l j))

/-- At length 2d the normalized average decays geometrically in the denominator degree. -/
theorem fourPrime_farey_normalized {L q r : ℕ} [Fact q.Prime] {p : Fin L → ℝ}
    (h : Fourier26.FourierTest p) (hqr : q*r = 210) (d : ℕ) (l : ℕ → ℤ) :
    (∑ u : FareyPair (ZMod q) d, ∏ j ∈ range (2*d),
      ‖intervalFourier p
        (((PowerSeries.coeff (j+1) (reciprocalSeries d u.val.1 u.val.2)).val : ℝ)/q+
          (l j : ℝ)/r)‖) / (q : ℝ)^d ≤ (199/200 : ℝ)^(2*d) := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  apply (div_le_iff₀ (pow_pos hq d)).mpr
  have ht := fourPrime_farey_L1 h hqr d (2*d) le_rfl l
  have he : ((199/200 : ℝ)*Real.sqrt q)^(2*d) =
      (199/200 : ℝ)^(2*d) * (q : ℝ)^d := by
    rw [mul_pow,pow_mul (Real.sqrt q) 2 d,Real.sq_sqrt (Nat.cast_nonneg q)]
  simpa only [Nat.sub_self,pow_zero,one_mul,he] using ht

/-- Extra Fourier factors can only improve the single-prime averaged estimate. -/
theorem fourPrime_farey_normalized_long {L q r : ℕ} [Fact q.Prime] {p : Fin L → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (h : Fourier26.FourierTest p) (hqr : q*r = 210) (d n : ℕ) (hn : 2*d ≤ n)
    (l : ℕ → ℤ) :
    (∑ u : FareyPair (ZMod q) d, ∏ j ∈ range n,
      ‖intervalFourier p
        (((PowerSeries.coeff (j+1) (reciprocalSeries d u.val.1 u.val.2)).val : ℝ)/q+
          (l j : ℝ)/r)‖) / (q : ℝ)^d ≤ (199/200 : ℝ)^(2*d) := by
  have hq : 0 ≤ (q : ℝ)^d := pow_nonneg (Nat.cast_nonneg q) d
  apply le_trans _ (fourPrime_farey_normalized h hqr d l)
  apply div_le_div_of_nonneg_right _ hq
  apply sum_le_sum
  intro u _
  apply prod_le_prod_of_subset_of_le_one (range_mono hn) (fun _ _ => norm_nonneg _)
  exact fun _ _ _ => intervalFourier_norm_le_one hp hs _

end TaylorGalois.RandomPolynomial

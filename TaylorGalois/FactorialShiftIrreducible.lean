import TaylorGalois.FactorialShiftDensity
import TaylorGalois.FactorialShiftPrimeSupply
import TaylorGalois.FrequencyTransfer

/-!
# Density-one irreducibility for every fixed factorial shift

The proof combines the local Newton obstruction, an eventual additive
prime-factor strengthening, and the quantitative smooth-number estimate.
This closes the irreducibility part of the fixed-shift exponential
argument without assuming Hanson's stronger uniform numerical theorem.
It does not assert a symmetric Galois group.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Finset Filter Topology Frequency
open scoped Classical

/-- Every reducible section of a fixed factorial shift, in sufficiently
large degree, has a nonconstant factor of bounded degree. -/
theorem shifted_reducible_eventually_bounded_factor (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ¬Irreducible (shiftedExpSection s n) →
      hasBoundedFactor s (4*s+300) n := by
  have hsupply := (tendsto_add_atTop_nat s).eventually
    (Factorial.eventually_prime_factor_above_shift s)
  filter_upwards [hsupply,eventually_gt_atTop 0] with n hprime hn hi
  have hd : (shiftedExpSection s n).natDegree=n :=
    sectionPoly_degree_of_top (by norm_num)
  have hf : shiftedExpSection s n ≠ 0 := fun h => by simp [h] at hd; omega
  obtain ⟨g,hg,hk,hk2⟩ := exists_small_factor_of_not_irreducible hf (by omega) hi
  rw [hd] at hk2
  have hsmall : g.natDegree < 4*s+300 := by
    by_contra! hlarge
    obtain ⟨p,hp,hpk,hpd⟩ := hprime g.natDegree hlarge (by omega)
    have H := shifted_factor_tail_primes hg hk hp hpd
    omega
  exact ⟨g,hg,hk,hsmall.le⟩

/-- The reducible degrees of every fixed factorial shift have density
zero. The assertion includes shift zero as well as every positive shift. -/
theorem shifted_reducible_frequency_zero (s : ℕ) :
    Tendsto (freq {n | ¬Irreducible (shiftedExpSection s n)}) atTop (𝓝 0) := by
  apply Factorial.frequency_zero_of_eventually_shifted_smooth
    (s := s) (K := (4*s+300)+s+1)
  filter_upwards [shifted_reducible_eventually_bounded_factor s] with n hn hi
  exact bounded_factor_shift_smooth (hn hi)

/-- Density-one irreducibility of the actual rational sections
`sum_{j=0}^n X^j/(j+s)!`, for every fixed natural shift `s`. -/
theorem shifted_irreducible_frequency_one (s : ℕ) :
    Tendsto (freq {n | Irreducible (shiftedExpSection s n)}) atTop (𝓝 1) := by
  let T : Set ℕ := {n | ¬Irreducible (shiftedExpSection s n)}
  have ht : Tendsto (freq T) atTop (𝓝 0) := shifted_reducible_frequency_zero s
  have hp : Tendsto (proportion T) atTop (𝓝 0) := by
    simpa only [sub_sub_cancel,sub_zero] using ht.sub
      (tendsto_freq_proportion (S := T) (B := T) (Eventually.of_forall fun _ => Iff.rfl))
  have hc : Tendsto (proportion Tᶜ) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n => 1-proportion T n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (proportion_compl T hn).symm
  apply tendsto_of_error (tendsto_freq_proportion (B := Tᶜ) ?_) hc
  exact Eventually.of_forall fun n => by simp [T]

end TaylorGalois.Mittag

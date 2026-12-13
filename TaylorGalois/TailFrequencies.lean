import TaylorGalois.TailReduction
import TaylorGalois.TailSigned

/-!
# Totient frequencies for the two trinomial families (§6)

The density for irreducibility is unconditional for prime final
coefficient. To give the Galois group frequencies we state precisely
the remaining input for the coprime degrees.
-/

noncomputable section
namespace TaylorGalois.Tail

open Frequency Filter Topology

theorem prime_final_density {N k : ℕ} (hN : (N+1).Prime) (hk : 0 < k) :
    Tendsto (freq {n | Irreducible (positive N k n)}) atTop
      (𝓝 ((k.totient : ℝ) / k)) := by
  refine tendsto_of_error (tendsto_freq_sub_of_eventuallyEq ?_) (coprime_density hk)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact positive_irreducible_iff hN hk hn

/-- The positive case includes the family with coefficient change from 1 to 2. -/
theorem positive_frequency {N k : ℕ} (hk : 0 < k)
    (hs : ∀ᶠ n in atTop, k.Coprime (n+1) → Means.symmetric (positive N k n)) :
    let f := positive N k
    Tendsto (triple (Means.S f) (Means.A f) (Means.O f)) atTop
      (𝓝 ((k.totient : ℝ) / k, 0, 1 - (k.totient : ℝ) / k)) :=
  frequency (a := 1) (b := N+1) (by positivity) hk hs

/-- It suffices to verify symmetry after the degree-six exceptions. -/
theorem signed_frequency {k : ℕ} (hk : 0 < k)
    (hs : ∀ n ≥ k, 6 < n → k.Coprime (n+1) → Means.symmetric (signed k n)) :
    let f := signed k
    Tendsto (triple (Means.S f) (Means.A f) (Means.O f)) atTop
      (𝓝 ((k.totient : ℝ) / k, 0, 1 - (k.totient : ℝ) / k)) := by
  apply frequency (a := -1) (b := 1) one_ne_zero hk
  filter_upwards [eventually_ge_atTop k, eventually_gt_atTop 6] with n hn h₆
  exact hs n hn h₆

end TaylorGalois.Tail

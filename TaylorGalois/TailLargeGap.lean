import TaylorGalois.LargeGapDisk
import TaylorGalois.TailIrreducibleCore

/-!
# Eventual noncyclotomic irreducibility for every positive multiplier

For every `N > 0` and `k > 0`, the complete noncyclotomic factor is
irreducible once `n+1 > 8*k`.  Consequently the positive Taylor section is
irreducible exactly in the coprime degrees beyond that explicit cutoff, and
its irreducibility density is `φ(k)/k`.

These are irreducibility statements.  They do not assert a symmetric Galois
group for an arbitrary multiplier.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open Polynomial Filter Frequency Topology

/-- An integral model of the section after removal of all cyclotomic factors. -/
def integralReduced (N k n : ℕ) : ℤ[X] :=
  let d := k.gcd (n+1)
  expand ℤ d (integral N (k/d) ((n+1)/d-1))

theorem integralReduced_map (N k n : ℕ) :
    (integralReduced N k n).map (Int.castRingHom ℚ) = reduced N k n := by
  simp only [integralReduced, reduced, map_expand, integral_map]

private theorem reduced_indices {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    let d := k.gcd (n+1)
    0 < d ∧ 0 < k/d ∧ k/d ≤ (n+1)/d-1 := by
  let d := k.gcd (n+1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hk
  have ha : (n+1)/d*d = n+1 := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hb : k/d*d = k := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hkd : 0 < k/d := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left ..)) hd
  have hlt : k/d < (n+1)/d := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le d)
    omega
  change 0 < d ∧ 0 < k/d ∧ k/d ≤ (n+1)/d-1
  exact ⟨hd, hkd, by omega⟩

theorem integralReduced_zero (N : ℕ) {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (integralReduced N k n).coeff 0 = 1 := by
  obtain ⟨hd, hkd, _⟩ := reduced_indices hk hn
  simpa [integralReduced, integral_coeff, hkd] using
    coeff_expand_mul hd (integral N (k/(k.gcd (n+1))) ((n+1)/(k.gcd (n+1))-1)) 0

theorem integralReduced_degree (N : ℕ) {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (integralReduced N k n).natDegree = n+1-k.gcd (n+1) := by
  obtain ⟨_, _, hkn⟩ := reduced_indices hk hn
  rw [integralReduced, natDegree_expand, integral_degree N hkn,
    Nat.sub_mul, Nat.div_mul_cancel (Nat.gcd_dvd_right ..), one_mul]

theorem integralReduced_degree_pos (N : ℕ) {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    0 < (integralReduced N k n).natDegree := by
  obtain ⟨hd, hkd, hkn⟩ := reduced_indices hk hn
  rw [integralReduced, natDegree_expand, integral_degree N hkn]
  exact Nat.mul_pos (by omega) hd

theorem integralReduced_root {N k n : ℕ} (hN : 0 < N) (hk : 0 < k) (hn : k ≤ n)
    (z : ℂ) (hz : ((integralReduced N k n).map (Int.castRingHom ℂ)).IsRoot z) :
    ‖z‖ < 1 := by
  have he : (integralReduced N k n).map (Int.castRingHom ℂ) =
      (reduced N k n).map (algebraMap ℚ ℂ) := by
    rw [← integralReduced_map, Polynomial.map_map]
    congr 1
  exact reduced_root hN hk hn z (he ▸ hz)

theorem integralReduced_mirror_map (N : ℕ) {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (integralReduced N k n).mirror.map (Int.castRingHom ℚ) = core N k n := by
  have ht : (integralReduced N k n).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (by rw [integralReduced_zero N hk hn]; exact one_ne_zero))
  rw [mirror, ht, pow_zero, mul_one, core, ← integralReduced_map]
  ext i
  rw [coeff_map, coeff_reverse, coeff_reverse,
    natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int, coeff_map]

theorem integralReduced_numerator (N : ℕ) {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (integralReduced N k n).mirror * (X^(k.gcd (n+1))-1) =
      LargeGap.numerator (N : ℤ) k (n+1) := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
  rw [LargeGap.numerator_eq (N : ℤ) (by omega : k ≤ n+1)]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_pow, map_X, Polynomial.map_one, integralReduced_mirror_map N hk hn]
  rw [core_identity N hk hn]
  simp

/-- The complete integral noncyclotomic factor is irreducible after the
uniform cutoff `n+1 > 8*k`. -/
theorem integralReduced_irreducible_large_gap {N k n : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hgap : 8*k < n+1) :
    Irreducible (integralReduced N k n) := by
  have hn : k ≤ n := by omega
  apply (LargeGap.irreducible_mirror_iff _).mp
  apply LargeGap.irreducible_mirror_of_disk (N := (N : ℤ)) (k := k) (A := n+1)
    (d := k.gcd (n+1)) (by exact_mod_cast hN) hk hgap
    (Nat.gcd_pos_of_pos_left _ hk) (integralReduced_zero N hk hn)
    (integralReduced_degree_pos N hk hn)
    (integralReduced_root hN hk hn) (integralReduced_numerator N hk hn)

/-- Removing the entire cyclotomic part leaves an irreducible rational
polynomial for every positive multiplier once `n+1 > 8*k`. -/
theorem reduced_irreducible_large_gap {N k n : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hgap : 8*k < n+1) :
    Irreducible (reduced N k n) := by
  have hn : k ≤ n := by omega
  have hp : (integralReduced N k n).IsPrimitive := by
    intro r hr
    apply isUnit_of_dvd_one
    rw [← integralReduced_zero N hk hn]
    exact (C_dvd_iff_dvd_coeff r (integralReduced N k n)).mp hr 0
  rw [← integralReduced_map]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp
    (integralReduced_irreducible_large_gap hN hk hgap)

/-- The manuscript's noncyclotomic core is eventually irreducible, with an
explicit cutoff independent of the positive multiplier. -/
theorem core_irreducible_large_gap {N k n : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hgap : 8*k < n+1) :
    Irreducible (core N k n) :=
  core_irreducible hk (by omega) (reduced_irreducible_large_gap hN hk hgap)

/-- Beyond the explicit cutoff, coprimality is the only obstruction to
irreducibility of the full positive section. -/
theorem positive_large_gap_iff {N k n : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hgap : 8*k < n+1) :
    Irreducible (positive N k n) ↔ k.Coprime (n+1) := by
  have hn : k ≤ n := by omega
  refine ⟨fun hi => by_contra fun hc => positive_reducible N hk hn hc hi, ?_⟩
  intro hc
  rw [← reduced_eq_positive N hk hn hc]
  exact reduced_irreducible_large_gap hN hk hgap

theorem core_eventually_irreducible {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    ∀ᶠ n in atTop, Irreducible (core N k n) := by
  filter_upwards [eventually_ge_atTop (8*k)] with n hn
  exact core_irreducible_large_gap hN hk (by omega)

theorem positive_eventually_irreducible_iff {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    ∀ᶠ n in atTop, Irreducible (positive N k n) ↔ k.Coprime (n+1) := by
  filter_upwards [eventually_ge_atTop (8*k)] with n hn
  exact positive_large_gap_iff hN hk (by omega)

/-- The irreducibility density for every positive integer multiplier. -/
theorem positive_irreducible_density {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    Tendsto (freq {n | Irreducible (positive N k n)}) atTop
      (𝓝 ((k.totient : ℝ) / k)) := by
  exact tendsto_of_error (tendsto_freq_sub_of_eventuallyEq
    (positive_eventually_irreducible_iff hN hk)) (coprime_density hk)

end TaylorGalois.Tail

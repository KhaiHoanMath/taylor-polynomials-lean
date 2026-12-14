import TaylorGalois.FactorialLeadingBound
import TaylorGalois.FactorialShiftPrimeSupply
import TaylorGalois.FactorialAffineSmoothDensity
import TaylorGalois.FrequencyTransfer

/-!
# Density-one irreducibility for fixed factorial progressions

For fixed `m>0`, shift `s`, and leading-multiplier bound `B`, every row
may choose its internal integer coefficients independently and may set
them to zero. A unit constant multiplier and a nonzero leading multiplier
bounded by `B` suffice for density-one irreducibility. In particular,
both Mittag--Leffler families have density-one rational irreducibility.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Finset Filter Topology Frequency
open scoped Classical

variable {m s B n M : ℕ} {b : ℕ → ℤ}

theorem bounded_factor_affine_smooth (hm : 0 < m) (h0 : (b 0).natAbs=1)
    (hb : b n ≠ 0) (hB : (b n).natAbs ≤ B) {g : ℚ[X]}
    (hg : g ∣ sectionPoly m s n b) (hk : 0 < g.natDegree) (hM : g.natDegree ≤ M) :
    m*n+s ∈ Nat.smoothNumbers (m*M+s+B+1) := by
  apply Nat.mem_smoothNumbers'.mpr
  intro p hp hpd
  by_contra! hpK
  have hmk : m*g.natDegree ≤ m*M := Nat.mul_le_mul_left m hM
  have H := factor_top_prime_dvd hp hm h0 hb hg hk (by omega) hpd
  have H' := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) H
  omega

/-- At large degrees, any reducible row has a nonconstant factor whose
degree is bounded independently of the row and degree. -/
theorem general_reducible_eventually_bounded_factor (hm : 0 < m)
    (b : ℕ → ℕ → ℤ) (h0 : ∀ n, (b n 0).natAbs=1)
    (hb : ∀ n, b n n ≠ 0) (hB : ∀ n, (b n n).natAbs ≤ B) :
    ∀ᶠ n : ℕ in atTop, ¬Irreducible (sectionPoly m s n (b n)) →
      ∃ g : ℚ[X], g ∣ sectionPoly m s n (b n) ∧ 0 < g.natDegree ∧
        g.natDegree ≤ 4*(s+B)+300 := by
  have htop : Tendsto (fun n : ℕ => m*n+s) atTop atTop :=
    (tendsto_add_atTop_nat s).comp (tendsto_id.const_mul_atTop' hm)
  have hsupply := htop.eventually (Factorial.eventually_prime_factor_above_shift (s+B))
  filter_upwards [hsupply,eventually_gt_atTop 0] with n hprime hn hi
  have hd := sectionPoly_degree_of_top (m := m) (s := s) (hb n)
  have hf : sectionPoly m s n (b n) ≠ 0 := fun h => by simp [h] at hd; omega
  obtain ⟨g,hg,hk,hk2⟩ := exists_small_factor_of_not_irreducible hf (by omega) hi
  rw [hd] at hk2
  have hsmall : m*g.natDegree < 4*(s+B)+300 := by
    by_contra! hlarge
    have h2 : 2*(m*g.natDegree) ≤ m*n+s := by nlinarith
    obtain ⟨p,hp,hpk,hpd⟩ := hprime (m*g.natDegree) hlarge h2
    have H := factor_tail_prime_power_dvd hp hm (h0 n) (hb n) hg hk
      (by omega) (r := 1) (by simpa only [pow_one] using hpd)
    have H' : p ≤ (b n n).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (hb n))
      (by simpa only [pow_one] using H)
    have := hB n
    omega
  exact ⟨g,hg,hk,(Nat.le_mul_of_pos_left g.natDegree hm).trans hsmall.le⟩

/-- Density zero of reducibility for every fixed factorial progression.
The leading coefficients may vary with the row; internal integers are
unrestricted. -/
theorem general_reducible_frequency_zero (hm : 0 < m)
    (b : ℕ → ℕ → ℤ) (h0 : ∀ n, (b n 0).natAbs=1)
    (hb : ∀ n, b n n ≠ 0) (hB : ∀ n, (b n n).natAbs ≤ B) :
    Tendsto (freq {n | ¬Irreducible (sectionPoly m s n (b n))}) atTop (𝓝 0) := by
  apply Factorial.frequency_zero_of_eventually_affine_smooth (m := m) (s := s)
    (K := m*(4*(s+B)+300)+s+B+1) hm
  filter_upwards [general_reducible_eventually_bounded_factor (s := s) hm b h0 hb hB]
    with n hn hi
  obtain ⟨g,hg,hk,hM⟩ := hn hi
  exact bounded_factor_affine_smooth hm (h0 n) (hb n) (hB n) hg hk hM

/-- Density-one irreducibility for fixed `m>0,s,B`, uniformly over all
integer coefficient rows with unit constants and bounded nonzero tops. -/
theorem general_irreducible_frequency_one (hm : 0 < m)
    (b : ℕ → ℕ → ℤ) (h0 : ∀ n, (b n 0).natAbs=1)
    (hb : ∀ n, b n n ≠ 0) (hB : ∀ n, (b n n).natAbs ≤ B) :
    Tendsto (freq {n | Irreducible (sectionPoly m s n (b n))}) atTop (𝓝 1) := by
  let T : Set ℕ := {n | ¬Irreducible (sectionPoly m s n (b n))}
  have ht : Tendsto (freq T) atTop (𝓝 0) := general_reducible_frequency_zero hm b h0 hb hB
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

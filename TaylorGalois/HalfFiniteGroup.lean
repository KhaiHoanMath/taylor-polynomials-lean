import TaylorGalois.HalfFiniteCertificates
import TaylorGalois.InertiaCentral
import TaylorGalois.PrimeSupplyThreshold

/-!
# The reduced half-integral cutoff on the initial finite range

The kernel-checked prime bands supply two primes for irreducibility and
a coprime interior inertia index for alternating containment. This proves
the reduced half-integral threshold for every degree below 3000, with an
arbitrary allowed odd numerator, coefficient row, and number field.
The corresponding analytic prime estimates for larger degrees are not
asserted here.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Polynomial

variable {a : ℤ} {n p j : ℕ} {u : ℕ → ℚ}

theorem half_witness_of_equation (hn : 100 ≤ n) (hp : p.Prime)
    (hl : 3 * n < 2 * p) (hj : 2 ≤ j) (hk : j ≤ n)
    (he : a + 2 * (j : ℤ) = p) : Witness a 2 n p j := by
  refine ⟨hp, by omega, ?_, by omega, hk, 1, ?_, by simpa using he⟩
  · rw [Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega)
  · intro hd
    rw [Int.natCast_dvd] at hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by simp; omega) hd

theorem half_witness_in_window (ha : a.natAbs.Coprime 2)
    (hn : 100 ≤ n) (habs : 100 * a.natAbs ≤ n) (hp : p.Prime)
    (hl : 3 * n < 2 * p) (hu : 100 * p + 1000 ≤ 199 * n) :
    ∃ j : ℕ, Witness a 2 n p j ∧ n < 2 * j ∧ (p : ℤ) = a + 2 * j := by
  have hnd := nonintegral ha (by decide : 2 ≤ 2)
  have hodd := hp.eq_two_or_odd
  let j := ((p : ℤ) - a).toNat / 2
  have he : (p : ℤ) = a + 2 * j := by unfold j; omega
  exact ⟨j, half_witness_of_equation hn hp hl (by omega) (by omega) he.symm, by omega, he⟩

/-- Every allowed shifted half-row has the full group conclusions on
`100 ≤ n < 3000`. Only primes strictly above `3*n/2` are used. -/
theorem half_group_finite (F : Type*) [Field F] [NumberField F]
    (ha : a.natAbs.Coprime 2) (hn : 100 ≤ n) (hn' : n < 3000)
    (habs : 100 * a.natAbs ≤ n) (hF : UnramifiedAbove F n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → 3 * n < 2 * p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  obtain ⟨p, q, hp, hq, hpq, hl, hh⟩ := Primes.HalfFinite.two_primes n hn hn'
  obtain ⟨j, wp, hj, he⟩ := half_witness_in_window ha hn habs hp hl (by omega)
  have hlq : 3 * n < 2 * q := by omega
  obtain ⟨k, wq, hk, heq⟩ := half_witness_in_window ha hn habs hq hlq hh
  have hi : Irreducible ((row a 2 n u).map (Rat.castHom F)) :=
    row_irreducible_field F wp wq (by omega) (by omega)
      (hF p hp wp.large) (hF q hq wq.large) hu (hv p hp hl) (hv q hq hlq)
  obtain ⟨p', j', hp', hl', hj', hk', hcop, he'⟩ := Primes.HalfFinite.coprime_index
    (nonintegral ha (by decide : 2 ≤ 2)) hn hn' habs
  have w := half_witness_of_equation hn hp' hl' hj' (by omega) he'
  refine ⟨hi, Inertia.large_of_cycles hi ?_ hj' hk' hcop ?_⟩
  · rw [natDegree_map, w.degree hu]
  · exact Inertia.witness_cycles w hu (hv p' hp' hl') (hF p' hp' w.large)

end TaylorGalois.Reciprocal

namespace TaylorGalois.PrimeSupply
open Reciprocal

variable (F : Type*) [Field F] [NumberField F]

/-- The reduced half-integral threshold from the appendix. -/
noncomputable def halfThreshold (a : ℤ) (C : ℝ) : ℕ :=
  ⌈max (100 * (a.natAbs : ℝ)) (max (2 * C) (ramificationBound F))⌉₊

theorem halfThreshold_spec {a : ℤ} {C : ℝ} {n : ℕ}
    (hn : halfThreshold F a C ≤ n) :
    100 * a.natAbs ≤ n ∧ 2 * C ≤ n ∧ UnramifiedAbove F n := by
  rw [halfThreshold, Nat.ceil_le, max_le_iff, max_le_iff] at hn
  obtain ⟨ha, hC, hR⟩ := hn
  have hR' : ramificationBound F ≤ n := by exact_mod_cast hR
  exact ⟨by exact_mod_cast ha, hC,
    fun p hp hpn ↦ (ramificationBound_spec F).2 p hp (hR'.trans_lt hpn)⟩

end TaylorGalois.PrimeSupply

namespace TaylorGalois.Reciprocal
open PrimeSupply

/-- The appendix's reduced cutoff is sufficient throughout the initial
finite range. The margin may be any nonnegative real number. -/
theorem half_group_of_reduced_threshold_finite (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {C : ℝ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (_hC : 0 ≤ C)
    (hn : halfThreshold F a C ≤ n) (hn' : n < 3000)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → (n : ℝ) + C < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  obtain ⟨habs, hC', hF⟩ := halfThreshold_spec F hn
  have ha' : a ≠ 0 := fun hz ↦ nonintegral ha (by decide) (hz.symm ▸ dvd_zero _)
  have hpos := Int.natAbs_pos.mpr ha'
  apply half_group_finite F ha (by omega) hn' habs hF hu
  intro p hp hl
  have hl' : (3 : ℝ) * n < 2 * p := by exact_mod_cast hl
  exact hv p hp (by linarith)

end TaylorGalois.Reciprocal

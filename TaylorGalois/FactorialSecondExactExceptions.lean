import TaylorGalois.FactorialSecondEventual
import TaylorGalois.FactorialExceptionalFactors
import TaylorGalois.FactorialMittagEven
import TaylorGalois.FactorialSharpPrimeSupply

/-!
# Shifted irreducibility outside the exact exceptional set

For every positive step, all sufficiently large sections outside the
manuscript's odd-part/six-part exceptional set are irreducible. In
particular, even steps and unit multipliers have only finitely many
reducible sections, including the previously missing step two.

The final theorem also discharges the numerical prime-supply input for
steps two and three at cutoff fifty. That geometric theorem retains its
explicit irreducibility hypothesis; it does not assert the general sharp
Allen--Filaseta irreducibility cutoff.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag
open Polynomial Finset Filter Topology Central
open scoped Classical

/-- The actual exceptional set suffices for eventual irreducibility at
every positive step, including steps one and two. -/
theorem second_bounded_eventually_irreducible_off_exception {m B : ℕ} (hm : 0 < m)
    (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded B (b n)) :
    ∀ᶠ n : ℕ in atTop, ¬exceptional m B n →
      Irreducible (sectionPoly m 1 n (b n)) := by
  let M := m*(4*(1+B)+300)
  filter_upwards [general_reducible_eventually_bounded_factor (s := 1) hm b
      (fun n => (hb n).constant) (fun n => (hb n).nonzero n) (fun n => (hb n).bound n),
    eventually_ge_atTop (B*M.factorial+M+1)] with n hfac hn
  intro he
  by_contra hi
  obtain ⟨g,hg,hk,hM⟩ := hfac hi
  have hK : 3 ≤ m*g.natDegree := second_factor_expanded_degree_ge_three hm
    (by omega) (hb n).constant ((hb n).nonzero n) ((hb n).bound n) he hg hk
  have hKM : m*g.natDegree ≤ M := Nat.mul_le_mul_left m hM
  have H := second_factor_block_bound (hb n) hm hg hk hK
  have hprod : (b n n).natAbs*(m*g.natDegree-1).factorial ≤ B*M.factorial :=
    Nat.mul_le_mul ((hb n).bound n) (Nat.factorial_le (by omega))
  have hnn : n ≤ m*n+1 := (Nat.le_mul_of_pos_left n hm).trans (Nat.le_add_right _ _)
  omega

/-- Eventual alternating containment outside the exact exceptional set,
uniform over all bounded coefficient rows, for every fixed number field. -/
theorem second_bounded_eventually_alternating_off_exception
    (F : Type*) [Field F] [NumberField F] {m B : ℕ} (hm : 2 ≤ m)
    (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded B (b n)) :
    ∀ᶠ n : ℕ in atTop, ¬exceptional m B n →
      alt ((sectionPoly m 1 n (b n)).map (algebraMap ℚ F)) ≤
        image ((sectionPoly m 1 n (b n)).map (algebraMap ℚ F)) := by
  filter_upwards [second_bounded_eventually_irreducible_off_exception (by omega : 0 < m) b hb,
    second_eventually_alternating_of_irreducible F hm b hb] with n hi ha
  exact fun he => ha (hi he)

/-- With unit multipliers and even positive step, the exceptional set is
eventually empty; every sufficiently large section is irreducible. -/
theorem second_unit_even_eventually_irreducible {m : ℕ} (hm : 0 < m) (he : Even m)
    (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded 1 (b n)) :
    ∀ᶠ n : ℕ in atTop, Irreducible (sectionPoly m 1 n (b n)) := by
  filter_upwards [second_bounded_eventually_irreducible_off_exception hm b hb,
    eventually_gt_atTop 8] with n hi hn
  exact hi (even_step_not_exceptional he (hn.trans_le (Nat.le_mul_of_pos_left n hm)))

/-- This includes step two: every sufficiently large section with unit
multipliers contains the alternating group over the fixed number field. -/
theorem second_unit_even_eventually_alternating (F : Type*) [Field F] [NumberField F]
    {m : ℕ} (hm : 2 ≤ m) (he : Even m)
    (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded 1 (b n)) :
    ∀ᶠ n : ℕ in atTop,
      alt ((sectionPoly m 1 n (b n)).map (algebraMap ℚ F)) ≤
        image ((sectionPoly m 1 n (b n)).map (algebraMap ℚ F)) := by
  filter_upwards [second_unit_even_eventually_irreducible (by omega : 0 < m) he b hb,
    second_eventually_alternating_of_irreducible F hm b hb] with n hi ha
  exact ha hi

/-- For steps two and three, Nagura's fully proved theorem discharges
the internal-edge prime window at the manuscript's exact cutoff fifty. -/
theorem second_alternating_field_small_step (F : Type*) [Field F] [NumberField F]
    {m n B : ℕ} {b : ℕ → ℤ} (hb : Bounded B b) (hm : 2 ≤ m) (hm3 : m ≤ 3)
    (hn : 50 ≤ n) (hmn : 4*m+1 ≤ n) (hBn : 2*B ≤ n)
    (hF : Factorial.baseBound F ≤ n) (hi : Irreducible (sectionPoly m 1 n b)) :
    alt ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 1 n b).map (algebraMap ℚ F)) := by
  obtain ⟨p,hp,hBp,hmp,hl,hu,hsq,hclose⟩ := second_small_step_prime hm hm3 hn hmn hBn
  exact second_alternating_field_of_prime F hb hm hp hBp hmp hl hu hsq hclose hF hi

end TaylorGalois.Mittag

import TaylorGalois.Binomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# The two degree-six reduction certificates of Section 4

Each certificate gives the factorization over the residue field with
irreducible factors of degrees 1, 2, and 3. Distinct degrees ensure the
irreducible factors are pairwise nonassociate.
-/

noncomputable section
namespace TaylorGalois.Binomial

open Polynomial Finset

variable {K : Type*} [Field K]

private theorem small_irreducible {p : K[X]} (hl : 2 ≤ p.natDegree)
    (hr : p.natDegree ≤ 3) (h : ∀ x : K, p.eval x ≠ 0) : Irreducible p := by
  have hpos : 0 < p.natDegree := by omega
  rw [irreducible_iff_lt_natDegree_lt (ne_zero_of_natDegree_gt hpos)
    (not_isUnit_of_natDegree_pos _ hpos)]
  intro q hm hq hd
  rw [Finset.mem_Ioc] at hq
  rw [hm.eq_X_add_C (show q.natDegree = 1 by omega), ← sub_neg_eq_add, ← C_neg] at hd
  exact h _ (dvd_iff_isRoot.mp hd)

private def quad (b c : K) := C (1 : K) * X ^ 2 + C b * X + C c
private def cube (b c d : K) := C (1 : K) * X ^ 3 + C b * X ^ 2 + C c * X + C d

/-- Squarefree factorization type `(1,2,3)` with a leading unit. -/
def Type123 (p : K[X]) : Prop :=
  ∃ a : K, a ≠ 0 ∧ ∃ f g h : K[X], p = C a * f * g * h ∧
    f.natDegree = 1 ∧ g.natDegree = 2 ∧ h.natDegree = 3 ∧
    Irreducible f ∧ Irreducible g ∧ Irreducible h

private theorem type123_of_factors {p : K[X]} {a x b c d e f : K} (ha : a ≠ 0)
    (heq : p = C a * (X - C x) * quad b c * cube d e f)
    (hq : ∀ y : K, y^2 + b * y + c ≠ 0)
    (hc : ∀ y : K, y^3 + d * y^2 + e * y + f ≠ 0) :
    Type123 p := by
  have h2 : (quad b c).natDegree = 2 := natDegree_quadratic one_ne_zero
  have h3 : (cube d e f).natDegree = 3 := natDegree_cubic one_ne_zero
  refine ⟨a, ha, _, _, _, heq, natDegree_X_sub_C x, h2, h3,
    irreducible_of_degree_eq_one (degree_X_sub_C x), ?_, ?_⟩
  · refine small_irreducible (by omega) (by omega) ?_
    simpa [quad] using hq
  · refine small_irreducible (by omega) (by omega) ?_
    simpa [cube] using hc

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem central_six_mod_five : Type123 (central (ZMod 5) 6) := by
  refine type123_of_factors (a := 4) (x := 1) (b := 0) (c := 3) (d := 4) (e := 1)
    (f := 2) (by decide) ?_ (by decide) (by decide)
  have h5 : (5 : (ZMod 5)[X]) = 0 := by
    simpa only [C_ofNat, map_zero] using
      congrArg (C : ZMod 5 →+* (ZMod 5)[X]) (show (5 : ZMod 5) = 0 by decide)
  norm_num [central, Finset.sum_range_succ, quad, cube, C_ofNat,
    show Nat.centralBinom 0 = 1 by decide, show Nat.centralBinom 1 = 2 by decide,
    show Nat.centralBinom 2 = 6 by decide, show Nat.centralBinom 3 = 20 by decide,
    show Nat.centralBinom 4 = 70 by decide, show Nat.centralBinom 5 = 252 by decide,
    show Nat.centralBinom 6 = 924 by decide]
  linear_combination (184*X^6 + 48*X^5 + 14*X^4 - 4*X^3 + 10*X^2 - 2*X + 5) * h5

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- The coefficientwise reduction of `13H₆` modulo 17. -/
theorem half_six_mod_seventeen : Type123
    (∑ j ∈ range 7, C ((13 : ZMod 17) / (2 * (j : ZMod 17) + 1)) * X^j) := by
  refine type123_of_factors (a := 1) (x := -4) (b := 12) (c := 8) (d := 13) (e := 0)
    (f := 2) (by decide) ?_ (by decide) (by decide)
  have h17 : (17 : (ZMod 17)[X]) = 0 := by
    simpa only [C_ofNat, map_zero] using
      congrArg (C : ZMod 17 →+* (ZMod 17)[X]) (show (17 : ZMod 17) = 0 by decide)
  norm_num [Finset.sum_range_succ, quad, cube, C_ofNat,
    show (13 : ZMod 17) / 3 = 10 from
      (div_eq_iff (show (3 : ZMod 17) ≠ 0 by decide)).mpr (by decide),
    show (13 : ZMod 17) / 5 = 6 from
      (div_eq_iff (show (5 : ZMod 17) ≠ 0 by decide)).mpr (by decide),
    show (13 : ZMod 17) / 7 = 14 from
      (div_eq_iff (show (7 : ZMod 17) ≠ 0 by decide)).mpr (by decide),
    show (13 : ZMod 17) / 9 = 9 from
      (div_eq_iff (show (9 : ZMod 17) ≠ 0 by decide)).mpr (by decide),
    show (13 : ZMod 17) / 11 = 12 from
      (div_eq_iff (show (11 : ZMod 17) ≠ 0 by decide)).mpr (by decide),
    show (13 : ZMod 17) / 13 = 1 from
      (div_eq_iff (show (13 : ZMod 17) ≠ 0 by decide)).mpr (by decide)]
  linear_combination -(X^5 + 15*X^4 + 44*X^3 + 26*X^2 + 6*X + 3) * h17

end TaylorGalois.Binomial

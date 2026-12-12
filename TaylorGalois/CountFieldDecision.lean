import TaylorGalois.CountFieldEnumerate
import TaylorGalois.InertiaAll
import TaylorGalois.InertiaMain

/-!
# Deciding the square tests and eventual symmetry in Theorems C and D

A numerical approximation to the leading constant does not by itself
decide whether the constant vanishes. Test the numerators of its
nonnegative summands instead. The multiplication table of the same
integral basis also suffices for the square test in a single degree.
-/

namespace TaylorGalois.Binomial.CountField.Enumeration
open NumberField Module Finset Filter Central PrimeSupply Reciprocal

variable {d : ℕ} {a : ℤ} {b n : ℕ}

/-- True if every residue count in the leading coefficient is zero. -/
def vanishes (m : Table d) (a : ℤ) (b : ℕ) : Bool :=
  decide (∀ k ∈ enumerate m, residueCount a b (reindex a k) = 0)

/-- Select the alternating branch of Theorem C. Taking a=1 and b=2
selects the corresponding branch of Theorem D. -/
def alternatingTest (m : Table d) (a : ℤ) (b n : ℕ) : Bool :=
  decide (Even n) && isSquare m ((-1:ℤ)^(n/2) * a * (a + b * (n:ℤ)))

variable {F : Type*} [Field F] [NumberField F] (β : Basis (Fin d) ℤ (𝓞 F))
  {m : Table d} (hm : m = table β)

include hm

theorem vanishes_iff (ha : a ≠ 0) (hb : 0 < b) :
    vanishes m a b = true ↔ constant F a b = 0 := by
  rw [hm,vanishes,decide_eq_true_eq,enumerate_eq,leading_formula F ha]
  have hc : 0 < (1:ℝ) / (4*√(b:ℝ)) := by positivity
  rw [mul_eq_zero, or_iff_right hc.ne',sum_eq_zero_iff_of_nonneg (by intros; positivity)]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have hd : 0 < part (a.natAbs*k.2) := Nat.pos_of_ne_zero
    (part_spec (Nat.mul_pos (Int.natAbs_pos.mpr ha)
      (Nat.pos_of_ne_zero (mem_classes.mp hk).2.2.1.ne_zero))).1.ne_zero
  have hp : 0 < √(part (a.natAbs*k.2):ℝ) := by positivity
  simp [div_eq_zero_iff,hp.ne']

theorem eventual_symmetry_iff (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    vanishes m a b = true ↔ ∀ᶠ n in atTop, image (B ((a:F)/b) n) = ⊤ := by
  have ha0 : a ≠ 0 := fun h => nonintegral ha hb (by rw [h]; exact dvd_zero _)
  exact (vanishes_iff β hm ha0 (by omega)).trans
    (zero_iff_eventually_symmetric ha hb (lowerBound F ha hb))

theorem alternatingTest_iff (a : ℤ) (b n : ℕ) :
    alternatingTest m a b n = true ↔ criterion F a b n := by
  rw [hm,alternatingTest,Bool.and_eq_true,decide_eq_true_eq,isSquare_iff,criterion]
  push_cast
  rfl

theorem binomial_group (ha : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : threshold F a b 0 ≤ n) :
    let f := B ((a:F)/b) n
    image f = if alternatingTest m a b n then alt f else ⊤ := by
  obtain ⟨_,hA,hS⟩ := group_at_threshold F ha hb hn
  dsimp only
  have h := alternatingTest_iff β hm a b n
  split
  · exact hA.mpr (h.mp ‹_›)
  · exact hS.mpr (mt h.mpr ‹_›)

theorem central_group (hn : ramificationBound F ≤ n) :
    image (central F n) = if alternatingTest m 1 2 n then alt (central F n) else ⊤ := by
  have h : alternatingTest m 1 2 n = true ↔ fieldTest F n := by
    rw [alternatingTest_iff β hm,criterion,fieldTest]
    norm_num [add_comm]
  obtain ⟨hA,hS⟩ := field_of_ramificationBound F hn
  split
  · exact hA (h.mp ‹_›)
  · exact hS (mt h.mpr ‹_›)

end TaylorGalois.Binomial.CountField.Enumeration

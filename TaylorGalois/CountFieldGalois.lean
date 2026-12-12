import TaylorGalois.CountFieldOdd
import TaylorGalois.CountFieldDensity
import TaylorGalois.TwoMeans

/-!
# Binomial discriminants, Galois counts and frequencies

The square-discriminant count is unconditional. For the exceptional group
count, the only additional input is eventual alternating containment.
The same input gives both directions of the group classification, the
criterion for eventual symmetry, and the three limiting frequencies.
-/

namespace TaylorGalois.Binomial.CountField

open Filter Topology Polynomial Reciprocal PrimeSupply Central Frequency
open scoped Classical

noncomputable section
variable {F : Type*} [Field F] [NumberField F]
  {a : ℤ} {d n : ℕ}

/-- The square test before imposing a positivity threshold on the affine numerator. -/
def criterion (F : Type*) [Field F] (a : ℤ) (d n : ℕ) : Prop :=
  Even n ∧ IsSquare ((-1:F)^(n/2) * a * ((a:F) + d*(n:F)))

theorem square_discr_iff (F : Type*) [Field F] [NumberField F]
    (ha : a.natAbs.Coprime d) (hd : 2 ≤ d) (hn : bound a d 0 ≤ n)
    (hu : UnramifiedAbove F n) :
    IsSquare (B ((a:F)/d) n).discr ↔ criterion F a d n := by
  rcases Nat.even_or_odd n with he | ho
  · rw [isSquare_discr_rat_iff F (by omega) (nonintegral ha hd)
      (by unfold bound at hn; omega) he, criterion, and_iff_right he]
  · exact iff_of_false (odd_nonsquare_of_bound F ha hd hn hu ho)
      (fun h => (Nat.not_even_iff_odd.mpr ho) h.1)

/-- No subgroup assumption enters the discriminant estimate. -/
theorem sqrtCount_discr (F : Type*) [Field F] [NumberField F]
    (ha : a.natAbs.Coprime d) (hd : 2 ≤ d) :
    SqrtCount (fun n => IsSquare (B ((a:F)/d) n).discr) (constant F a d) := by
  have ha0 : a ≠ 0 := fun h => nonintegral ha hd (by rw [h]; exact dvd_zero _)
  apply (sqrtCount_test F ha0 (show 0 < d by omega)).congr
  filter_upwards [eventually_ge_atTop (bound a d 0), eventually_unramifiedAbove F,
    eventually_gt_atTop a.natAbs] with n hn hu hna
  have hp : 0 < a + d*(n:ℤ) := by
    have hd' := Nat.mul_le_mul_right n hd
    rw [← Int.natCast_mul]
    omega
  rw [square_discr_iff F ha hd hn hu, test, criterion, and_iff_right hp]

/-- Noncontainment of an odd permutation in the alternating subgroup. -/
theorem alt_ne_top {K : Type*} [Field K] (f : K[X]) (hs : f.Separable)
    (hn : 2 ≤ f.natDegree) : alt f ≠ ⊤ := by
  have he : Fintype.card (f.rootSet f.SplittingField) = f.natDegree :=
    card_rootSet_eq_natDegree hs (SplittingField.splits f)
  have : Nontrivial (f.rootSet f.SplittingField) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  intro h
  have hi := Subgroup.index_eq_one.mpr h
  rw [alt, alternatingGroup.index_eq_two] at hi
  contradiction

/-- Both directions of the group classification in Theorem C, valid also
for an odd degree. -/
theorem classification (ha : a.natAbs.Coprime d) (hd : 2 ≤ d) (hn : bound a d 0 ≤ n)
    (hu : UnramifiedAbove F n) (hg : alt (B ((a:F)/d) n) ≤ image (B ((a:F)/d) n)) :
    let f := B ((a:F)/d) n
    (image f = alt f ↔ criterion F a d n) ∧ (image f = ⊤ ↔ ¬ criterion F a d n) := by
  intro f
  have hs := admissible_rat F (by omega) (nonintegral ha hd)
  have hsep := separable_B hs n
  have hn' : 2 ≤ f.natDegree := by
    rw [show f = B ((a:F)/d) n from rfl,natDegree_B hs]
    unfold bound at hn
    omega
  have hne := alt_ne_top f hsep hn'
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have h := Sign.galois_image_of_alternating_containment
    (E := f.SplittingField) f hsep (by omega) hg
  rw [← square_discr_iff F ha hd hn hu]
  refine ⟨⟨fun he => (image_le_alt_iff f hsep (by omega)).mp he.le, h.1⟩, ⟨?_, h.2⟩⟩
  intro ht hsq
  exact hne ((show image f = alt f from h.1 hsq).symm.trans ht)

/-- The exceptional event counted in Theorem C, in the splitting field over `F`. -/
def exceptional (F : Type*) [Field F] (a : ℤ) (d n : ℕ) : Prop :=
  image (B ((a:F)/d) n) ≠ ⊤

/-- The sole group-theoretic input to the asymptotic results. -/
def LowerBound (F : Type*) [Field F] (a : ℤ) (d : ℕ) : Prop :=
  ∀ᶠ n in atTop, alt (B ((a:F)/d) n) ≤ image (B ((a:F)/d) n)

theorem eventually_classification (ha : a.natAbs.Coprime d) (hd : 2 ≤ d)
    (hg : LowerBound F a d) :
    ∀ᶠ n in atTop, (image (B ((a:F)/d) n) = alt (B ((a:F)/d) n) ↔ criterion F a d n) ∧
      (image (B ((a:F)/d) n) = ⊤ ↔ ¬ criterion F a d n) := by
  filter_upwards [hg, eventually_ge_atTop (bound a d 0), eventually_unramifiedAbove F]
    with n hg' hn hu
  exact classification ha hd hn hu hg'

theorem sqrtCount_exceptional (ha : a.natAbs.Coprime d) (hd : 2 ≤ d)
    (hg : LowerBound F a d) :
    SqrtCount (exceptional F a d) (constant F a d) := by
  apply (sqrtCount_discr F ha hd).congr
  filter_upwards [eventually_classification ha hd hg,
    eventually_ge_atTop (bound a d 0), eventually_unramifiedAbove F] with n hc hn hu
  rw [square_discr_iff F ha hd hn hu, exceptional, ne_eq, hc.2, not_not]

theorem zero_iff_eventually_symmetric (ha : a.natAbs.Coprime d) (hd : 2 ≤ d)
    (hg : LowerBound F a d) :
    constant F a d = 0 ↔ ∀ᶠ n in atTop, image (B ((a:F)/d) n) = ⊤ := by
  simpa only [exceptional,ne_eq,not_not] using
    (sqrtCount_exceptional ha hd hg).zero_iff (constant_nonneg F a d)

theorem triple_limit (ha : a.natAbs.Coprime d) (hd : 2 ≤ d) (hg : LowerBound F a d) :
    let f := B ((a:F)/d)
    Tendsto (triple (Means.S f) (Means.A f) (Means.O f)) atTop (𝓝 (1,0,0)) := by
  intro f
  have hs (n : ℕ) : (f n).Separable :=
    separable_B (admissible_rat F (by omega) (nonintegral ha hd)) n
  apply (sqrtCount_exceptional ha hd hg).triple
  · apply Eventually.of_forall
    intro n
    change (f n).Separable ∧ image (f n) = ⊤ ↔ ¬image (f n) ≠ ⊤
    simp [hs]
  · filter_upwards [eventually_classification ha hd hg] with n hc
    change image (B ((a:F)/d) n) ≠ ⊤ ↔ (f n).Separable ∧
      image (B ((a:F)/d) n) = alt (B ((a:F)/d) n)
    rw [and_iff_right (hs n), ne_eq, hc.2, not_not, hc.1]
  · filter_upwards [eventually_classification ha hd hg] with n hc
    change ¬¬(((f n).Separable ∧ image (B ((a:F)/d) n) = ⊤) ∨
      ((f n).Separable ∧ image (B ((a:F)/d) n) = alt (B ((a:F)/d) n)))
    rw [not_not, and_iff_right (hs n), and_iff_right (hs n), hc.2, hc.1]
    exact (Classical.em _).symm

/-- Group-theoretic and asymptotic conclusions, with the real cutoff version
of the bounded remainder. -/
theorem theoremC_of_lowerBound (ha : a.natAbs.Coprime d) (hd : 2 ≤ d)
    (hg : LowerBound F a d) :
    let f := B ((a:F)/d)
    let c := constant F a d
    (∀ᶠ n in atTop, (image (f n) = alt (f n) ↔ criterion F a d n) ∧
      (image (f n) = ⊤ ↔ ¬ criterion F a d n)) ∧
    0 ≤ c ∧
    ((fun X : ℝ => (count (exceptional F a d) ⌊X⌋₊ : ℝ) - c*√X) =O[atTop] (fun _ => (1:ℝ))) ∧
    (c = 0 ↔ ∀ᶠ n in atTop, image (f n) = ⊤) ∧
    (0 < a → 0 < c) ∧
    Tendsto (triple (Means.S f) (Means.A f) (Means.O f)) atTop (𝓝 (1,0,0)) := by
  exact ⟨eventually_classification ha hd hg, constant_nonneg F a d,
    (sqrtCount_exceptional ha hd hg).isBigO_real, zero_iff_eventually_symmetric ha hd hg,
    fun h => constant_pos F h (by omega), triple_limit ha hd hg⟩

end
end TaylorGalois.Binomial.CountField

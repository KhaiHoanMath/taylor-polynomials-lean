import TaylorGalois.FactorialLeadingBound
import TaylorGalois.FactorialBlockDeletion
import TaylorGalois.FactorialBoundedFrequency

/-!
# Explicit eventual irreducibility for arbitrary bounded multipliers

An elementary prime-power deletion bound gives a larger explicit cutoff
than the sharp Filaseta theorem used in the manuscript. No irreducibility
or prime-supply hypothesis remains in these eventual results.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Finset Filter Topology Frequency Central
open scoped Classical

variable {m n B : ℕ} {b : ℕ → ℤ}

/-- An elementary explicit cutoff; no sharp product estimate is used. -/
def firstElementaryCutoff (B : ℕ) : ℕ := B*(B-2).factorial+B-1

/-- A proper factor bounds the first term of its final factorial block. -/
theorem first_factor_block_bound (hm : 0 < m) (h0 : (b 0).natAbs=1)
    (hb : b n ≠ 0) {g : ℚ[X]} (hg : g ∣ sectionPoly m 0 n b)
    (hk : 0 < g.natDegree) (hk2 : 2*g.natDegree ≤ n) :
    m*n-m*g.natDegree+1 ≤ (b n).natAbs*(m*g.natDegree-1).factorial := by
  apply Factorial.factorial_block_bound (Nat.mul_pos hm hk)
    (Nat.mul_le_mul_left m (by omega)) (Int.natAbs_pos.mpr hb)
  intro p r hp hpk hpr
  exact factor_tail_prime_power_dvd hp hm h0 hb hg hk
    (by simpa only [Nat.add_zero] using hpk)
    (by simpa only [Nat.add_zero] using hpr)

/-- Every first-family section above an explicit factorial cutoff is
irreducible. Internal integer multipliers may be arbitrary, including zero. -/
theorem first_irreducible_of_factorial_cutoff (hm : 0 < m) (hn : 0 < n)
    (h0 : (b 0).natAbs=1) (hb : b n ≠ 0) (hB : (b n).natAbs ≤ B)
    (hN : firstElementaryCutoff B ≤ m*n) : Irreducible (sectionPoly m 0 n b) := by
  by_contra hi
  have hd := sectionPoly_degree_of_top (m := m) (s := 0) hb
  have hf : sectionPoly m 0 n b ≠ 0 := fun h => by simp [h] at hd; omega
  obtain ⟨g,hg,hk,hk2⟩ := exists_small_factor_of_not_irreducible hf (by omega) hi
  rw [hd] at hk2
  have hsmall := first_factor_degree_lt_leading hm h0 hb hg hk hk2
  have hblock := first_factor_block_bound hm h0 hb hg hk hk2
  have hK : 0 < m*g.natDegree := Nat.mul_pos hm hk
  have hfact : (m*g.natDegree-1).factorial ≤ (B-2).factorial :=
    Nat.factorial_le (by omega)
  have hprod : (b n).natAbs*(m*g.natDegree-1).factorial ≤ B*(B-2).factorial :=
    Nat.mul_le_mul hB hfact
  unfold firstElementaryCutoff at hN
  omega

/-- Uniform eventual irreducibility for all bounded rows in the first
Mittag--Leffler family, at an explicit non-sharp cutoff. -/
theorem first_bounded_eventually_irreducible (hm : 0 < m)
    (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded B (b n)) :
    ∀ᶠ n : ℕ in atTop, Irreducible (sectionPoly m 0 n (b n)) := by
  filter_upwards [eventually_ge_atTop (firstElementaryCutoff B),eventually_gt_atTop 0] with n hN hn
  exact first_irreducible_of_factorial_cutoff hm hn (hb n).constant
    ((hb n).nonzero n) ((hb n).bound n)
    (hN.trans (Nat.le_mul_of_pos_left n hm))

/-- Alternating containment over a fixed number field after an explicit
cutoff, with no remaining irreducibility hypothesis. -/
theorem first_bounded_alternating_of_factorial_cutoff (F : Type*) [Field F] [NumberField F]
    (hb : Bounded B b) (hm : 0 < m) (hn : 50 ≤ n) (hmn : 4*m ≤ n)
    (hBn : 2*B ≤ n) (hF : Factorial.baseBound F ≤ n)
    (hN : firstElementaryCutoff B ≤ m*n) :
    alt ((sectionPoly m 0 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 0 n b).map (algebraMap ℚ F)) :=
  first_alternating_field F hb hm hn hmn hBn hF
    (first_irreducible_of_factorial_cutoff hm (by omega) hb.constant (hb.nonzero n) (hb.bound n) hN)

/-- The elementary cutoff is already below the manuscript's base cutoff
for all multiplier bounds at most five. -/
theorem firstElementaryCutoff_le_fifty (hB : B ≤ 5) : firstElementaryCutoff B ≤ 50 := by
  have hfac := Nat.factorial_le (show B-2 ≤ 3 by omega)
  norm_num at hfac
  have hprod : B*(B-2).factorial ≤ 5*6 := Nat.mul_le_mul hB hfac
  unfold firstElementaryCutoff
  omega

/-- The manuscript's full stated first-family cutoff is proved for all
bounded integer multipliers with bound at most five. -/
theorem first_bounded_alternating_bound_le_five (F : Type*) [Field F] [NumberField F]
    (hb : Bounded B b) (hB : B ≤ 5) (hm : 0 < m) (hn : 50 ≤ n)
    (hmn : 4*m ≤ n) (hBn : 2*B ≤ n) (hF : Factorial.baseBound F ≤ n) :
    alt ((sectionPoly m 0 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 0 n b).map (algebraMap ℚ F)) :=
  first_bounded_alternating_of_factorial_cutoff F hb hm hn hmn hBn hF
    ((firstElementaryCutoff_le_fifty hB).trans (hn.trans (Nat.le_mul_of_pos_left n hm)))

/-- The manuscript's first-family cutoff also holds whenever the
coefficient bound is at most the step, with no restriction on that bound. -/
theorem first_bounded_alternating_bound_le_step (F : Type*) [Field F] [NumberField F]
    (hb : Bounded B b) (hB : B ≤ m) (hm : 0 < m) (hn : 50 ≤ n)
    (hmn : 4*m ≤ n) (hBn : 2*B ≤ n) (hF : Factorial.baseBound F ≤ n) :
    alt ((sectionPoly m 0 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 0 n b).map (algebraMap ℚ F)) :=
  first_alternating_field F hb hm hn hmn hBn hF
    (first_irreducible_of_leading_le_step hm (by omega) hb.constant (hb.nonzero n)
      ((hb.bound n).trans hB))

/-- Eventual alternating containment over every fixed number field for
arbitrary bounded rows of the first family. -/
theorem first_bounded_eventually_alternating (F : Type*) [Field F] [NumberField F]
    (hm : 0 < m) (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded B (b n)) :
    ∀ᶠ n : ℕ in atTop,
      alt ((sectionPoly m 0 n (b n)).map (algebraMap ℚ F)) ≤
        image ((sectionPoly m 0 n (b n)).map (algebraMap ℚ F)) := by
  filter_upwards [first_bounded_eventually_irreducible hm b hb,
    eventually_ge_atTop 50,eventually_ge_atTop (4*m),eventually_ge_atTop (2*B),
    eventually_ge_atTop (Factorial.baseBound F)] with n hi hn hmn hBn hF
  exact first_alternating_field F (hb n) hm hn hmn hBn hF hi

/-- The actual root-permutation group is eventually symmetric or
alternating for arbitrary bounded rows in the first family. -/
theorem first_bounded_eventually_not_other (F : Type*) [Field F] [NumberField F]
    (hm : 0 < m) (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded B (b n)) :
    ∀ᶠ n : ℕ in atTop, n ∉ Means.O (fun n =>
      (sectionPoly m 0 n (b n)).map (algebraMap ℚ F)) := by
  filter_upwards [first_bounded_eventually_irreducible hm b hb,
    first_bounded_eventually_alternating F hm b hb,eventually_gt_atTop 0] with n hi ha hn
  let f := (sectionPoly m 0 n (b n)).map (algebraMap ℚ F)
  have hs : f.Separable := hi.separable.map
  have hd : 0 < f.natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective,sectionPoly_degree (hb n).nonzero]
    exact hn
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have H := Sign.galois_image_of_alternating_containment (E := f.SplittingField) f hs hd ha
  change ¬¬(Means.symmetric f ∨ Means.alternating f)
  apply not_not.mpr
  by_cases he : IsSquare f.discr
  · exact Or.inr ⟨hs,H.1 he⟩
  · exact Or.inl ⟨hs,H.2 he⟩

end TaylorGalois.Mittag

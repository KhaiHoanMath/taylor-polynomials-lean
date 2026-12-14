import TaylorGalois.FactorialLeadingBound
import TaylorGalois.FactorialSmoothDensity
import TaylorGalois.FactorialMittagAlternating
import TaylorGalois.TwoMeans

/-!
# Density-one irreducibility for bounded first-family multipliers

All degree rows may choose their integer multipliers independently.
Reducible positive degrees are smooth, so there are at most a constant
times `sqrt N` of them up to `N`. The existing Newton-edge and Jordan
argument then gives other-frequency zero over every fixed number field.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Finset Filter Topology Frequency Central
open scoped Classical

variable {m B : ℕ}

/-- Explicit reducibility count using only a unit constant multiplier and
a uniform bound on the nonzero leading multipliers. -/
theorem first_reducible_count (hm : 0 < m) (b : ℕ → ℕ → ℤ)
    (h0 : ∀ n, (b n 0).natAbs=1) (hb : ∀ n, b n n ≠ 0)
    (hB : ∀ n, (b n n).natAbs ≤ B) (N : ℕ) :
    ((Icc 1 N).filter (fun n => ¬Irreducible (sectionPoly m 0 n (b n)))).card ≤
      2^(B+1).primesBelow.card*N.sqrt := by
  classical
  refine le_trans ?_ (Nat.smoothNumbersUpTo_card_le N (B+1))
  apply card_le_card
  intro n hn
  simp only [mem_filter,mem_Icc] at hn
  exact Nat.mem_smoothNumbersUpTo.mpr ⟨hn.1.2,
    first_reducible_degree_smooth hm hn.1.1 (h0 n) (hb n) (hB n) hn.2⟩

/-- The reducible sections have frequency zero, without any bounds on
internal multipliers. Only the end multipliers enter this assertion. -/
theorem first_reducible_frequency_zero (hm : 0 < m) (b : ℕ → ℕ → ℤ)
    (h0 : ∀ n, (b n 0).natAbs=1) (hb : ∀ n, b n n ≠ 0)
    (hB : ∀ n, (b n n).natAbs ≤ B) :
    Tendsto (freq {n | ¬Irreducible (sectionPoly m 0 n (b n))}) atTop (𝓝 0) := by
  apply Factorial.frequency_zero_of_eventually_shifted_smooth (s := 0) (K := B+1)
  filter_upwards [eventually_gt_atTop 0] with n hn hi
  simpa only [Nat.add_zero] using first_reducible_degree_smooth hm hn (h0 n) (hb n) (hB n) hi

/-- Density-one irreducibility for every positive step and every bounded
choice of nonzero leading multipliers, with arbitrary internal coefficients. -/
theorem first_irreducible_frequency_one (hm : 0 < m) (b : ℕ → ℕ → ℤ)
    (h0 : ∀ n, (b n 0).natAbs=1) (hb : ∀ n, b n n ≠ 0)
    (hB : ∀ n, (b n n).natAbs ≤ B) :
    Tendsto (freq {n | Irreducible (sectionPoly m 0 n (b n))}) atTop (𝓝 1) := by
  let T : Set ℕ := {n | ¬Irreducible (sectionPoly m 0 n (b n))}
  have ht : Tendsto (freq T) atTop (𝓝 0) := first_reducible_frequency_zero hm b h0 hb hB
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
  apply Eventually.of_forall
  intro n
  simp [T]

/-- The complete first-family other-frequency conclusion for arbitrary
bounded nonzero integer multipliers and every fixed number field. -/
theorem first_bounded_other_frequency_zero (F : Type*) [Field F] [NumberField F]
    (hm : 0 < m) (b : ℕ → ℕ → ℤ) (hb : ∀ n, Bounded B (b n)) :
    Tendsto (freq (Means.O (fun n =>
      (sectionPoly m 0 n (b n)).map (algebraMap ℚ F)))) atTop (𝓝 0) := by
  apply Factorial.frequency_zero_of_eventually_shifted_smooth (s := 0) (K := B+1)
  filter_upwards [eventually_ge_atTop 50,eventually_ge_atTop (4*m),
    eventually_ge_atTop (2*B),eventually_ge_atTop (Factorial.baseBound F)] with n hn hmn hBn hF ho
  have hirr : ¬Irreducible (sectionPoly m 0 n (b n)) := by
    intro hi
    have ha := first_alternating_field F (hb n) hm hn hmn hBn hF hi
    let f := (sectionPoly m 0 n (b n)).map (algebraMap ℚ F)
    have hs : f.Separable := hi.separable.map
    have hd : 0 < f.natDegree := by
      rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective,sectionPoly_degree (hb n).nonzero]
      omega
    let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
    have H := Sign.galois_image_of_alternating_containment (E := f.SplittingField) f hs hd ha
    change ¬(Means.symmetric f ∨ Means.alternating f) at ho
    apply ho
    by_cases he : IsSquare f.discr
    · exact Or.inr ⟨hs,H.1 he⟩
    · exact Or.inl ⟨hs,H.2 he⟩
  simpa only [Nat.add_zero] using first_reducible_degree_smooth hm (by omega)
    (hb n).constant ((hb n).nonzero n) ((hb n).bound n) hirr

end TaylorGalois.Mittag

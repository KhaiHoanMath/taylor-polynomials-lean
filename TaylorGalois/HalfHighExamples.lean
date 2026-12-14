import TaylorGalois.HalfHighClassification

/-!
# Rational rows using the full half-integral margin

The examples use arbitrary rows of bounded rational height and an explicit
degree-dependent affine row. They include the first degree of the analytic
range `2^80` and odd degrees beyond it, so the positive-margin endpoint is
exercised in the former infinite gap rather than only in the finite cover.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Polynomial Central

/-- Over the rationals the ramification bound is automatic, so the
bounded-height endpoint starts at precisely `100*|a|`. -/
theorem half_rational_group_of_bounded_weights
    {a : ℤ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (habs : 100 * a.natAbs ≤ n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hsize : ∀ i ≤ n,
      2 * (u i).num.natAbs ≤ 3 * n ∧ 2 * (u i).den ≤ 3 * n) :
    Irreducible (row a 2 n u) ∧ alt (row a 2 n u) ≤ image (row a 2 n u) ∧
      (Odd n → image (row a 2 n u) = ⊤) := by
  have ha0 : a ≠ 0 := fun hz =>
    nonintegral ha (by decide : 2 ≤ 2) (hz.symm ▸ dvd_zero _)
  have hapos := Int.natAbs_pos.mpr ha0
  have hR : ramificationBound ℚ ≤ n :=
    (ramificationBound_le ℚ (by decide) (Inertia.unramified_rat 1)).trans (by omega)
  let P (f : ℚ[X]) := Irreducible f ∧ alt f ≤ image f ∧
    (Odd n → image f = ⊤)
  have hmap : (row a 2 n u).map (Rat.castHom ℚ) = row a 2 n u := by
    simp only [Rat.castHom_rat, Polynomial.map_id]
  exact Eq.mp (congrArg P hmap)
    (half_group_of_bounded_rational_weights ℚ ha habs hR hu hsize)

/-- The explicit row has coefficients `(i + floor(n/2))/(1+2*i)`.
Its weights can be larger than `n`, while they remain within the complete
maximal-margin theorem. -/
noncomputable def affineHighRow (n : ℕ) : ℚ[X] :=
  row 1 2 n (fun i => ((i + n / 2 : ℕ) : ℚ))

/-- An unbounded family at the maximal margin: every degree from 100 is
irreducible with alternating containment, and every odd degree from 100
has the full symmetric group. -/
theorem affineHighRow_group {n : ℕ} (hn : 100 ≤ n) :
    Irreducible (affineHighRow n) ∧ alt (affineHighRow n) ≤ image (affineHighRow n) ∧
      (Odd n → image (affineHighRow n) = ⊤) := by
  apply half_rational_group_of_bounded_weights (a := 1) (by decide)
    (by simpa using hn)
  · intro i _
    exact_mod_cast (show i + n / 2 ≠ 0 by omega)
  · intro i hi
    simp only [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
    omega

/-- The gluing boundary itself is included; its degree is composite. -/
example : Irreducible (affineHighRow (2^80)) ∧
    alt (affineHighRow (2^80)) ≤ image (affineHighRow (2^80)) :=
  ⟨(affineHighRow_group (by decide : 100 ≤ 2^80)).1,
    (affineHighRow_group (by decide : 100 ≤ 2^80)).2.1⟩

/-- Every odd degree in an infinite subfamily beyond the gluing boundary
has the full symmetric group. -/
example (k : ℕ) : image (affineHighRow (2^80 + 2*k + 1)) = ⊤ :=
  (affineHighRow_group (by omega : 100 ≤ 2^80 + 2*k + 1)).2.2
    ⟨2^79 + k, by norm_num; omega⟩

/-- Reciprocal half-integral sections with a shifted factorial power in
the coefficient denominator. -/
noncomputable def shiftedFactorialHalfRow (a : ℤ) (t r n : ℕ) : ℚ[X] :=
  row a 2 n (fun i => 1 / (((t + i).factorial : ℚ) ^ r))

/-- The original `2*C` margin gives the cutoff `2*t` for a factorial
shift `t`, uniformly in its power `r`. The shift may grow with the degree
up to `n/2`; it need not be fixed in advance. -/
theorem shiftedFactorialHalfRow_group
    (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {t r n : ℕ}
    (ha : a.natAbs.Coprime 2) (habs : 100 * a.natAbs ≤ n)
    (ht : 2 * t ≤ n) (hF : ramificationBound F ≤ n) :
    let g := (shiftedFactorialHalfRow a t r n).map (Rat.castHom F)
    Irreducible g ∧ alt g ≤ image g ∧ (Odd n → image g = ⊤) := by
  apply half_group_of_reduced_threshold F (C := (t : ℝ)) ha (by positivity)
  · rw [halfThreshold, Nat.ceil_le, max_le_iff, max_le_iff]
    exact ⟨by exact_mod_cast habs, by exact_mod_cast ht, by exact_mod_cast hF⟩
  · intro i _
    positivity
  · intro p hp hpn i hi
    have : Fact p.Prime := ⟨hp⟩
    have hpn' : n + t < p := by exact_mod_cast hpn
    have hfac : ¬p ∣ (t + i).factorial :=
      mt hp.dvd_factorial.mp (show ¬p ≤ t + i by omega)
    simp [one_div, padicValRat.inv, padicValRat.pow, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd hfac]

/-- A factorial shift in the former infinite positive-margin gap, with
an arbitrary power of the factorial denominator. -/
example (r : ℕ) : image (shiftedFactorialHalfRow 1 (2^79) r (2^80 + 1)) = ⊤ := by
  have hR : ramificationBound ℚ ≤ 2^80 + 1 :=
    (ramificationBound_le ℚ (by decide) (Inertia.unramified_rat 1)).trans (by decide)
  have h := shiftedFactorialHalfRow_group ℚ (a := 1) (t := 2^79) (r := r)
    (n := 2^80 + 1) (by decide) (by norm_num) (by decide) hR
  let P (f : ℚ[X]) := image f = ⊤
  have hmap :
      (shiftedFactorialHalfRow 1 (2^79) r (2^80 + 1)).map (Rat.castHom ℚ) =
        shiftedFactorialHalfRow 1 (2^79) r (2^80 + 1) := by
    simp only [Rat.castHom_rat, Polynomial.map_id]
  exact Eq.mp (congrArg P hmap)
    (h.2.2 (show Odd (2^80 + 1) from ⟨2^79, by norm_num⟩))

end TaylorGalois.Reciprocal

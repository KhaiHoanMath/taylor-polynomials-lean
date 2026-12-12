import TaylorGalois.CountFieldSieveLocal
import TaylorGalois.EdgeClassLocal
import TaylorGalois.BaseChange

/-!
# Theorem B on one interval with a common supply of primes

For an exceptional row the alternating lower bound forces its discriminant
to be a square over the number field. One of the finitely many rational
twists then has square discriminant over ℚ. At an odd witness index in an
even degree, the local calculation gives the square test. The amplified
character bound counts the degrees uniformly in the rational coefficients.
-/

namespace TaylorGalois.Sieve
open Finset Filter Polynomial Reciprocal
open scoped Classical

variable {F : Type*} [Field F] [NumberField F]
  {a : ℤ} {b m : ℕ} {P : Finset ℕ}

theorem discriminant_twist {g : ℚ[X]}
    (hi : Irreducible (g.map (Rat.castHom F)))
    (ha : Central.alt (g.map (Rat.castHom F)) ≤ Central.image (g.map (Rat.castHom F)))
    (hx : Central.image (g.map (Rat.castHom F)) ≠ ⊤) :
    ∃ δ ∈ twists F, IsSquare ((δ:ℚ)*g.discr) := by
  let f := g.map (Rat.castHom F)
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have hs : IsSquare (g.map (Rat.castHom F)).discr := by
    by_contra h
    exact hx ((Sign.galois_image_of_alternating_containment
      (E := f.SplittingField) f hi.separable hi.natDegree_pos ha).2 h)
  have hd := hi.natDegree_pos
  rw [natDegree_map] at hd
  rw [discr_map_field _ _ hd] at hs
  exact exists_twist hs

/-- A nonsymmetric row passes the local square tests for one common
twist at every prime in the list. -/
theorem tests_of_exception {u : ℕ → ℚ} (hm : (twists F).sup Int.natAbs ≤ m)
    (hu : ∀ i ≤ m, u i ≠ 0)
    (hg : let f := (row a b m u).map (Rat.castHom F)
          Irreducible f ∧ Central.alt f ≤ Central.image f ∧ (Odd m → Central.image f = ⊤))
    (hw : ∀ p ∈ P, ∃ j, Witness a b m p j ∧ Odd j ∧ ∀ i ≤ m, padicValRat p (u i) = 0)
    (hx : Central.image ((row a b m u).map (Rat.castHom F)) ≠ ⊤) :
    ∃ δ ∈ twists F, Tests a δ b P m := by
  obtain ⟨hi,ha,ho⟩ := hg
  have he := (Nat.even_or_odd m).resolve_right (fun h => hx (ho h))
  obtain ⟨δ,hδ,hsq⟩ := discriminant_twist hi ha hx
  refine ⟨δ,hδ,?_⟩
  intro p hp
  obtain ⟨j,w,hj,hv⟩ := hw p hp
  have hsmall : δ.natAbs < p := ((le_sup hδ).trans hm).trans_lt w.large
  have hunit : ¬ (p:ℤ) ∣ δ := by
    rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (mem_twists.mp hδ).1.ne_zero) hsmall
  exact ⟨j,w,w.local_square hu hv hj he hunit hsq⟩

/-- The uniform estimate on an arbitrary set of degrees between `n` and
`2n`. In particular the coefficients may vary independently with the degree. -/
theorem row_set (F : Type*) [Field F] [NumberField F]
    (ha : a ≠ 0) (hb : b ≠ 0) (B K : ℕ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ B*n) →
      n ≤ K*(Nat.log 2 n+1)*P.card → ∀ I : Finset ℕ, I ⊆ Icc n (2*n) →
      ∀ u : ℕ → ℕ → ℚ, (∀ m ∈ I, ∀ i ≤ m, u m i ≠ 0) →
      (∀ m ∈ I, let f := (row a b m (u m)).map (Rat.castHom F)
        Irreducible f ∧ Central.alt f ≤ Central.image f ∧ (Odd m → Central.image f = ⊤)) →
      (∀ m ∈ I, ∀ p ∈ P, ∃ j, Witness a b m p j ∧ Odd j ∧
        ∀ i ≤ m, padicValRat p (u m i) = 0) →
      (I.filter (fun m => Central.image ((row a b m (u m)).map (Rat.castHom F)) ≠ ⊤)).card ≤
        testConstant (twists F) a b B K * (Nat.log 2 n+1)^3 * n.sqrt := by
  have hT : ∀ δ ∈ twists F, δ ≠ 0 := fun _ hδ => (mem_twists.mp hδ).1.ne_zero
  filter_upwards [eventual_local_bound hT ha hb B K, eventually_ge_atTop 2,
    eventually_ge_atTop ((twists F).sup Int.natAbs)] with n hc hn ht
  intro P hp hk I hI u hu hg hw
  apply hc P hp hk
  · intro m hm
    obtain ⟨hl,hr⟩ := mem_Icc.mp (hI (mem_filter.mp hm).1)
    exact ⟨hn.trans hl,hr⟩
  · intro m hm
    obtain ⟨hm,hx⟩ := mem_filter.mp hm
    exact tests_of_exception (ht.trans (mem_Icc.mp (hI hm)).1) (hu m hm) (hg m hm) (hw m hm) hx

/-- The exceptional count in each short interval, uniform in the common
test primes and in every coefficient row satisfying the unit conditions. -/
theorem row_window (F : Type*) [Field F] [NumberField F]
    (ha : a ≠ 0) (hb : b ≠ 0) (B K L : ℕ) :
    ∃ c : ℕ, ∀ᶠ n in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ B*n) →
      n ≤ K*(Nat.log 2 n+1)*P.card → ∀ u : ℕ → ℕ → ℚ,
      (∀ m ∈ Icc n (n+n/L), ∀ i ≤ m, u m i ≠ 0) →
      (∀ m ∈ Icc n (n+n/L), let f := (row a b m (u m)).map (Rat.castHom F)
        Irreducible f ∧ Central.alt f ≤ Central.image f ∧ (Odd m → Central.image f = ⊤)) →
      (∀ m ∈ Icc n (n+n/L), ∀ p ∈ P, ∃ j, Witness a b m p j ∧ Odd j ∧
        ∀ i ≤ m, padicValRat p (u m i) = 0) →
      ((Icc n (n+n/L)).filter
        (fun m => Central.image ((row a b m (u m)).map (Rat.castHom F)) ≠ ⊤)).card ≤
        c * (Nat.log 2 n+1)^3 * n.sqrt := by
  refine ⟨testConstant (twists F) a b B K, ?_⟩
  filter_upwards [row_set F ha hb B K] with n hs
  intro P hp hk
  refine hs P hp hk _ ?_
  exact Icc_subset_Icc le_rfl (by have := Nat.div_le_self n L; omega)

end TaylorGalois.Sieve

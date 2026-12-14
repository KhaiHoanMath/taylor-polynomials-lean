import TaylorGalois.FactorialShiftGaloisLongCycle
import TaylorGalois.FactorialShiftGaloisIrreducible
import TaylorGalois.FactorialShiftGaloisPrimitive
import TaylorGalois.FactorialShiftGaloisPrimeSupply
import TaylorGalois.FactorialShiftGaloisScaling
import TaylorGalois.PermutationGalois
import TaylorGalois.TwoMeans

/-! # Actual Galois groups for fixed positive factorial shifts -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open NumberField Polynomial Central MulAction Equiv Filter Tail.ThreeTerm
open scoped Classical Topology

theorem shifted_group_of_prime_windows {s n q p : ℕ} (hs : 0 < s)
    (H : ShiftedGaloisPrimeWindows s n q p)
    (hi : Irreducible (shiftedExpSection s n)) :
    alt (shiftedExpSection s n) ≤ image (shiftedExpSection s n) ∧
      (Odd s → image (shiftedExpSection s n) = ⊤) := by
  let f := overQ (shiftedExpIntegral s n)
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  have hi' : Irreducible f := (shifted_integral_irreducible_iff s n).mpr hi
  let : IsPretransitive (image f) (f.rootSet f.SplittingField) :=
    gal_range_pretransitive f hi'
  have hcard : Nat.card (f.rootSet f.SplittingField) = n := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree hi'.separable (SplittingField.splits f)).trans
      (shiftedExpIntegral_map_natDegree ℚ s n)
  let ρ := toPermHom Gal(f.SplittingField/ℚ) (f.rootSet f.SplittingField)
  have hrange (σ : Gal(f.SplittingField/ℚ)) : ρ σ ∈ image f := by
    refine ⟨Gal.restrict f f.SplittingField σ, ?_⟩
    apply Equiv.Perm.ext
    intro x
    apply Subtype.ext
    exact Gal.galActionHom_restrict f f.SplittingField σ x
  obtain ⟨σ,hσ,hσcard⟩ := shifted_prime_cycle H.q_prime hs H.q_above_shift
    H.q_lower H.q_upper H.q_square hi.separable
  obtain ⟨τ,hτ,hτcard⟩ := shifted_long_cycle H.p_prime hs H.p_above_shift
    H.p_lower H.p_upper H.p_square H.long_nontrivial hi.separable
  change (ρ σ).support.card = q at hσcard
  change (ρ τ).support.card = p-s at hτcard
  have hqprime : (ρ σ).support.card.Prime := by simpa only [hσcard] using H.q_prime
  have hthird : Nat.card (f.rootSet f.SplittingField) < 3*(ρ σ).support.card := by
    simpa only [hcard,hσcard] using H.q_third
  have hfixed : (ρ σ).support.card+3 ≤ Nat.card (f.rootSet f.SplittingField) := by
    simpa only [hcard,hσcard] using H.q_fixed
  have hhalf : Nat.card (f.rootSet f.SplittingField) < 2*(ρ τ).support.card := by
    simpa only [hcard,hτcard] using H.long_half
  have hproper : (ρ τ).support.card < Nat.card (f.rootSet f.SplittingField) := by
    simpa only [hcard,hτcard] using H.long_proper
  have ha : alt f ≤ image f := alternating_of_prime_and_long_cycle
    (hrange σ) hσ hqprime hthird hfixed (hrange τ) hτ hhalf hproper
  have hn5 : 5 ≤ n := by have := H.q_prime.two_le; have := H.q_fixed; omega
  refine ⟨shifted_alternating_of_integral hi.separable hn5 ha, ?_⟩
  intro hodd
  have hpodd : Odd p := H.p_prime.odd_of_ne_two (by
    have := H.long_nontrivial; omega)
  have heven : Even (ρ τ).support.card := by
    rw [hτcard]
    exact Nat.Odd.sub_odd hpodd hodd
  have ht : image f = ⊤ := symmetric_of_prime_and_long_even_cycle
    (hrange σ) hσ hqprime hthird hfixed (hrange τ) hτ hhalf hproper heven
  exact shifted_symmetric_of_integral hi.separable ht

/-- Alternating containment for every sufficiently large irreducible
section of a fixed positive factorial shift. -/
theorem shifted_eventually_alternating_of_irreducible {s : ℕ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, Irreducible (shiftedExpSection s n) →
      alt (shiftedExpSection s n) ≤ image (shiftedExpSection s n) := by
  filter_upwards [eventually_shifted_galois_prime_windows s] with n hn hi
  obtain ⟨q,p,H⟩ := hn
  exact (shifted_group_of_prime_windows hs H hi).1

/-- For an odd shift, the actual long cycle is an odd permutation. -/
theorem shifted_eventually_symmetric_of_irreducible {s : ℕ} (hs : Odd s) :
    ∀ᶠ n : ℕ in atTop, Irreducible (shiftedExpSection s n) →
      Means.symmetric (shiftedExpSection s n) := by
  have hspos : 0 < s := by obtain ⟨k,hk⟩ := hs; omega
  filter_upwards [eventually_shifted_galois_prime_windows s] with n hn hi
  obtain ⟨q,p,H⟩ := hn
  exact ⟨hi.separable,(shifted_group_of_prime_windows hspos H hi).2 hs⟩

end TaylorGalois.Mittag

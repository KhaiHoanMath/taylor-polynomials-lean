import TaylorGalois.InertiaRoot
import TaylorGalois.PermutationGalois

/-!
# The coprime two-cycle criterion in a splitting field

The arithmetic condition gcd(j,n) = 1 allows us to extract each cycle
separately. In an irreducible group the shorter of the two gives the
alternating lower bound. Odd degree also gives the full symmetric group.
-/

open Polynomial NumberField IsDedekindDomain Equiv Equiv.Perm MulAction
open TaylorGalois.Reciprocal TaylorGalois.Central
open scoped Classical

namespace TaylorGalois.Inertia

/-- The base field of rational numbers is unramified at every prime. -/
theorem unramified_rat (n : ℕ) : UnramifiedAbove ℚ n := by
  intro p hp _ P hm
  have hpP : (p : 𝓞 ℚ) ∈ P.asIdeal := Ideal.pow_le_self (by decide : 2 ≠ 0) hm
  have hram := (Places.ramifies_iff hp P.asIdeal hpP).mpr hm
  have hP : P.asIdeal.under ℤ ≠ ⊥ := by
    rw [Places.over_span hp P.asIdeal hpP]
    exact Submodule.span_singleton_eq_bot.mp.mt (by exact_mod_cast hp.ne_zero)
  have hgal : IsGalois ℚ ℚ := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let A : Algebra ℚ ℚ := DivisionRing.toRatAlgebra
  have hA : A = Algebra.id ℚ := Subsingleton.elim _ _
  have : IsGalois ℚ ℚ := by rw [hA]; exact hgal
  have : Subsingleton Gal(ℚ/ℚ) := by
    rw [hA]
    exact ⟨fun σ τ => AlgEquiv.ext fun x => (σ.commutes x).trans (τ.commutes x).symm⟩
  exact hram ((Places.absolute_card P.asIdeal hP).symm.trans Nat.card_unique)

variable {F : Type*} [Field F] [CharZero F] {g : F[X]} {n j : ℕ}

theorem alternating_of_cycles (hi : Irreducible g) (hd : g.natDegree = n)
    (hj : 2 ≤ j) (hk : j+2 ≤ n) (hcop : j.Coprime n)
    (hcycles : ∃ σ ∈ image g, σ.cycleType = part j + part (n-j)) :
    alt g ≤ image g := by
  let : Fact ((g.map (algebraMap F g.SplittingField)).Splits) := ⟨SplittingField.splits g⟩
  have : IsPretransitive (image g) (g.rootSet g.SplittingField) :=
    gal_range_pretransitive (E := g.SplittingField) g hi
  have hn : Nat.card (g.rootSet g.SplittingField) = n := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hi.separable (SplittingField.splits g), hd]
  obtain ⟨σ, hσ, hc⟩ := hcycles
  rw [part, part, if_pos (by omega), if_pos (by omega)] at hc
  have hcop' : (n-j).Coprime j := (Nat.coprime_sub_self_left (by omega)).mpr hcop.symm
  rcases lt_trichotomy (n-j) j with h|h|h
  · exact alternating_of_coprime_two_cycles hσ (hc.trans (add_comm _ _)) hcop' h (by omega)
  · have hdvd : j ∣ n-j := h.symm ▸ dvd_refl j
    have he := Nat.eq_one_of_dvd_coprimes hcop' hdvd (dvd_refl j)
    omega
  · exact alternating_of_coprime_two_cycles hσ hc hcop'.symm h (by omega)

/-- The odd-degree sign argument requires only an interior index. -/
theorem sign_of_interior {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} (h : σ.cycleType = part j + part (n-j))
    (hj : 0 < j) (hk : j < n) (ho : Odd n) : sign σ = -1 := by
  rw [sign_of_cycleType, h]
  apply Odd.neg_one_pow
  obtain ⟨a, ha⟩ := ho
  unfold part
  split <;> split <;> simp only [Multiset.sum_add, Multiset.card_add,
    Multiset.sum_singleton, Multiset.card_singleton, Multiset.sum_zero,
    Multiset.card_zero, zero_add, add_zero] <;>
    first | exact ⟨a, by omega⟩ | exact ⟨a+1, by omega⟩

theorem large_of_cycles (hi : Irreducible g) (hd : g.natDegree = n)
    (hj : 2 ≤ j) (hk : j+2 ≤ n) (hcop : j.Coprime n)
    (hcycles : ∃ σ ∈ image g, σ.cycleType = part j + part (n-j)) :
    alt g ≤ image g ∧ (Odd n → image g = ⊤) := by
  have ha := alternating_of_cycles hi hd hj hk hcop hcycles
  refine ⟨ha, fun ho => ?_⟩
  obtain ⟨σ,hσ,hc⟩ := hcycles
  exact symmetric_of_alternating_of_odd ha hσ (sign_of_interior hc (by omega) (by omega) ho)

end TaylorGalois.Inertia

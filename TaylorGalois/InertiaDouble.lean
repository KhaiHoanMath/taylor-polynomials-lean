import TaylorGalois.InertiaWindow
import TaylorGalois.PrimeSupplyShort
import TaylorGalois.Commutator
import TaylorGalois.SekiOrbit

/-!
# Combining two numerical tests for alternating containment

One test excludes every possible factorization of the degree into
a block size and a block count, which forces double transitivity.
The other gives a short support by taking a power. Both tests are
preserved under enlarging the set of available indices.
-/

open Polynomial MulAction Equiv Equiv.Perm
open TaylorGalois.Reciprocal TaylorGalois.Primes TaylorGalois.Central
open scoped Classical

namespace TaylorGalois.Inertia

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
  {n : ℕ}

/-- A collection of indices satisfying both numerical tests. -/
structure Tests (J : ℕ → Prop) (n : ℕ) : Prop where
  short : ∃ j : ℕ, 4*(n-j)+7 ≤ n ∧ j+2 ≤ n ∧ ¬ (n-j) ∣ n ∧ J j
  avoiding : ∀ m r : ℕ, 2 ≤ m → m ≤ r → m*r = n →
    ∃ j : ℕ, 2 ≤ j ∧ j+2 ≤ n ∧ ¬ m ∣ j ∧ ¬ r ∣ j ∧ J j

theorem Tests.mono {J K : ℕ → Prop} (h : Tests J n) (e : ∀ j, J j → K j) :
    Tests K n := by
  constructor
  · obtain ⟨j,hs,hk,hd,hj⟩ := h.short
    exact ⟨j,hs,hk,hd,e _ hj⟩
  · intro m r hm hmr he
    obtain ⟨j,hj,hk,h₁,h₂,hi⟩ := h.avoiding m r hm hmr he
    exact ⟨j,hj,hk,h₁,h₂,e _ hi⟩

abbrev Types (G : Subgroup (Perm α)) (n : ℕ) : Prop :=
  Tests (fun j => ∃ σ ∈ G, σ.cycleType = part j + part (n-j)) n

abbrev Indices (a : ℤ) (b C n : ℕ) : Prop :=
  Tests (fun j => ∃ p, Witness a b n p j ∧ n+C < p) n

/-- Arithmetic input for the central sections and all admissible half rows. -/
theorem WindowCycles.types (hw : WindowCycles G n) (hn : 10000000 ≤ n) : Types G n := by
  refine ⟨?_,hw.avoiding hn⟩
  obtain ⟨j,hp,hs,hk,hd⟩ := avoid_divisor hn
  exact ⟨j,hs,hk,hd,hw j hp (by omega) hk⟩

theorem Types.interior (h : Types G n) :
    ∃ j : ℕ, 2 ≤ j ∧ j+2 ≤ n ∧ ∃ σ ∈ G, σ.cycleType = part j + part (n-j) := by
  obtain ⟨j,hs,hk,_,hj⟩ := h.short
  exact ⟨j,by omega,hk,hj⟩

theorem Types.double [IsPretransitive G α] (h : Types G n) (hc : Nat.card α = n)
    (hn : 4 ≤ n) : IsMultiplyPretransitive G α 2 :=
  double_of_types hc hn h.interior h.avoiding

theorem Types.alternating [IsPretransitive G α] (h : Types G n) (hc : Nat.card α = n)
    (hn : 40 ≤ n) : alternatingGroup α ≤ G := by
  obtain ⟨j,hs,hk,hd,hj⟩ := h.short
  obtain ⟨σ,hσ,hne,he⟩ := small_support (by omega : 2 ≤ j) hk hd hj
  exact alternating_of_small_support (h.double hc (by omega)) (by omega) hσ hne (by omega)

theorem Types.large_image {F : Type*} [Field F] [CharZero F] {g : F[X]}
    (h : Types (image g) n) (hi : Irreducible g) (hd : g.natDegree = n) (hn : 40 ≤ n) :
    alt g ≤ image g ∧ (Odd n → image g = ⊤) := by
  let : Fact ((g.map (algebraMap F g.SplittingField)).Splits) := ⟨SplittingField.splits g⟩
  have : IsPretransitive (image g) (g.rootSet g.SplittingField) :=
    gal_range_pretransitive (E := g.SplittingField) g hi
  have hc : Nat.card (g.rootSet g.SplittingField) = n := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hi.separable (SplittingField.splits g), hd]
  have ha := h.alternating hc hn
  refine ⟨ha,fun ho => ?_⟩
  obtain ⟨j,hj,hk,σ,hσ,he⟩ := h.interior
  exact symmetric_of_alternating_of_odd ha hσ (sign_of_interior he (by omega) (by omega) ho)

variable {F : Type*} [Field F] [NumberField F] {a : ℤ} {b C : ℕ}

theorem Indices.row (h : Indices a b C n) (hF : UnramifiedAbove F n) {u : ℕ → ℚ}
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n + C < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    Types (image ((Reciprocal.row a b n u).map (Rat.castHom F))) n := by
  apply Tests.mono h
  rintro j ⟨p,w,hp⟩
  exact witness_cycles w hu (hv p w.prime hp) (hF p w.prime w.large)

theorem Indices.binomial (h : Indices a b C n) (hF : UnramifiedAbove F n)
    (hd : b ≠ 0) (ha : ¬ (b : ℤ) ∣ a) :
    Types (image (Binomial.B ((a:F)/b) n)) n := by
  apply Tests.mono h
  rintro j ⟨p,w,_⟩
  exact binomial_cycles hd ha w (hF p w.prime w.large)

end TaylorGalois.Inertia

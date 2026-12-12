import TaylorGalois.Seki
import TaylorGalois.CatFrobTransfer

/-!
# Reversal preserves the Galois action on the nonzero roots

In the algebraic closure a root of a polynomial and its reciprocal have
the same stabilizer. Thus the original and the reversed polynomial give
actions with identical kernels. For the Catalan sections both actions
have exactly n letters, so fullness of either image implies fullness of
the other.
-/

open Polynomial
open scoped Classical

namespace TaylorGalois.Transfer

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem mem_reverse_iff (f : F[X]) {x : E} (hx : x ≠ 0) :
    x⁻¹ ∈ f.reverse.rootSet E ↔ x ∈ f.rootSet E := by
  let : Invertible x := invertibleOfNonzero hx
  rw [mem_rootSet, mem_rootSet, ne_eq, reverse_eq_zero, aeval_def, aeval_def,
    ← invOf_eq_inv, eval₂_reverse_eq_zero_iff]

theorem ker_reverse (f : F[X]) (E : Type*) [Field E] [Algebra F E]
    [Fact ((f.map (algebraMap F E)).Splits)]
    [Fact ((f.reverse.map (algebraMap F E)).Splits)] :
    (act f.reverse E).ker = (act f E).ker := by
  ext σ
  rw [ker_iff, ker_iff]
  constructor
  · intro h x hx
    by_cases hz : x = 0
    · simp [hz]
    apply inv_injective
    rw [← map_inv₀]
    exact h _ ((mem_reverse_iff f hz).mpr hx)
  · intro h x hx
    by_cases hz : x = 0
    · simp [hz]
    apply inv_injective
    rw [← map_inv₀]
    exact h _ ((mem_reverse_iff f (inv_ne_zero hz)).mp (by rwa [inv_inv]))

theorem card_Gal_reverse (f : F[X]) : Nat.card f.reverse.Gal = Nat.card f.Gal := by
  let E := AlgebraicClosure F
  let : Fact ((f.map (algebraMap F E)).Splits) := ⟨IsAlgClosed.splits _⟩
  let : Fact ((f.reverse.map (algebraMap F E)).Splits) := ⟨IsAlgClosed.splits _⟩
  rw [← card_act f.reverse E, ← card_act f E, ← Subgroup.index_ker, ker_reverse,
    Subgroup.index_ker]

end TaylorGalois.Transfer

namespace TaylorGalois.Catalan
open Central Transfer

theorem map_P {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (P R n).map φ = P S n := by
  simp [P, Polynomial.map_sum]

variable (F : Type*) [Field F] [CharZero F] {n : ℕ}

theorem natDegree_P_field (n : ℕ) : (P F n).natDegree = n := by
  rw [← map_P (algebraMap ℚ F), natDegree_map, natDegree_P]

theorem separable_P_field (hn : 1 ≤ n) : (P F n).Separable := by
  rw [← map_P (algebraMap ℚ F)]
  exact (irreducible_P hn).separable.map

theorem separable_Q_field (hn : 1 ≤ n) : (Q F n).Separable := by
  rw [← map_Q (algebraMap ℚ F)]
  exact (irreducible_Q hn).separable.map

theorem symmetric_P_iff_Q (hn : 1 ≤ n) (hs : (Q F n).Separable) :
    image (P F n) = ⊤ ↔ image (Q F n) = ⊤ := by
  rw [symmetric_iff _ (separable_P_field F hn), symmetric_iff _ hs, natDegree_P_field,
    (Q_monic n).2, ← reverse_Q, card_Gal_reverse]

theorem symmetric_P_of_Q (hn : 1 ≤ n) (hs : (Q F n).Separable)
    (h : image (Q F n) = ⊤) : image (P F n) = ⊤ :=
  (symmetric_P_iff_Q F hn hs).mpr h

end TaylorGalois.Catalan

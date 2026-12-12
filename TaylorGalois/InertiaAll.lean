import TaylorGalois.InertiaDouble
import TaylorGalois.CentralTransfer
import TaylorGalois.PrimeSupplyThreshold
import TaylorGalois.CountFieldGalois

/-!
# Theorem D in every degree

For large degrees the elementary double-transitivity and small-support
arguments apply directly to the Galois image over the ground field.
The certified finite interval already contains the other degrees.
-/

open Polynomial
open TaylorGalois.Reciprocal TaylorGalois.Binomial TaylorGalois.Inertia
open TaylorGalois.PrimeSupply
open scoped Classical

namespace TaylorGalois.Central

variable {n : ℕ}

theorem alternating_large (F : Type*) [Field F] [NumberField F]
    (hn : 10000000 ≤ n) (hF : UnramifiedAbove F n) :
    alt (central F n) ≤ image (central F n) :=
  (((central_window hn hF).types hn).large_image (central_irreducible_field F (by omega) hF)
    (natDegree_central F n) (by omega)).1

/-- The rational group classification of Theorem D, in every positive degree. -/
theorem exact_all (hn : 1 ≤ n) : ExactGroup n := by
  rcases le_total n 10000000 with h|h
  · exact certified hn h
  exact classification (by omega) (alternating_large ℚ h (unramified_rat n))

/-- The number-field classification of Theorem D. -/
theorem field_all (F : Type*) [Field F] [NumberField F]
    (hn : 1 ≤ n) (hF : UnramifiedAbove F n) : FieldGroup F n := by
  rcases le_total n 10000000 with h|h
  · exact certified_unramified F hn h hF
  exact field_of_lower F (by omega) (fun _ => hF) (alternating_large F h hF)

theorem field_of_ramificationBound (F : Type*) [Field F] [NumberField F]
    (hn : ramificationBound F ≤ n) : FieldGroup F n :=
  field_all F ((ramificationBound_spec F).1.trans hn)
    fun p hp hl => (ramificationBound_spec F).2 p hp (hn.trans_lt hl)

/-- Both directions of the rational classification above degree one. -/
theorem exact_iff (hn : 2 ≤ n) :
    (image (central ℚ n) = alt (central ℚ n) ↔ Exceptional n) ∧
    (image (central ℚ n) = ⊤ ↔ ¬ Exceptional n) := by
  have hg := exact_all (show 1 ≤ n by omega)
  have hne := CountField.alt_ne_top _ (separable_central ℚ n)
    (by rwa [natDegree_central])
  refine ⟨⟨fun h => (sign_iff hn).mp h.le,hg.1⟩,⟨?_,hg.2⟩⟩
  exact fun h he => hne ((hg.1 he).symm.trans h)

open Finset in
/-- Exact count of the exceptional permutation groups. -/
theorem count_alternating_all (X : ℕ) :
    ((Icc 3 X).filter (fun n => image (central ℚ n) = alt (central ℚ n))).card =
      (Nat.sqrt (2*X+1) - 1)/2 := by
  rw [← count X]
  congr 1
  exact filter_congr fun n hn => (exact_iff (le_trans (by decide : 2 ≤ 3)
    (mem_Icc.mp hn).1)).1

/-- Uniform half-integral row result, with no restrictions on the degree
beyond the cutoff and unramifiedness. -/
theorem half_all_large (F : Type*) [Field F] [NumberField F]
    (hn : 10000000 ≤ n) (hF : UnramifiedAbove F n) (u : ℕ → ℚ)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    let f := (row 1 2 n u).map (Rat.castHom F)
    Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) := by
  have hi := half_irreducible_field F (by omega : 1 ≤ n) hF u hu hv
  rw [half_map] at hi
  have hd : ((row 1 2 n u).map (Rat.castHom F)).natDegree = n := by
    obtain ⟨j,hp,hl,hu',_⟩ := Primes.avoid_divisor hn
    have w := half_witness (by omega : 2 ≤ n) hp (by omega) (by omega)
    rw [natDegree_map, w.degree hu]
  exact ⟨hi,((half_window hn hF hu hv).types hn).large_image hi hd (by omega)⟩

end TaylorGalois.Central

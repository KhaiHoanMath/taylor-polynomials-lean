import TaylorGalois.InertiaGroups
import TaylorGalois.InertiaBinomial
import TaylorGalois.PrimeSupplyPrime
import TaylorGalois.PrimeSupplyRough
import TaylorGalois.PrimeSupplyThreshold
import TaylorGalois.CountFieldGalois

/-!
# Galois images in prime degrees and degrees with a coprime witness

The prime supply gives the required inertia element uniformly for all
admissible multipliers, under an arithmetic condition on the degree.
We use the real threshold in the statement of the paper.
-/

open Polynomial
open TaylorGalois.Reciprocal TaylorGalois.PrimeSupply TaylorGalois.Central
open TaylorGalois.Inertia
open scoped Classical

namespace TaylorGalois

variable (F : Type*) [Field F] [NumberField F]
  {a : ℤ} {b C n : ℕ} {u : ℕ → ℚ}

private theorem interior_index (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b C ≤ n) (hdeg : n.Prime ∨ Rough b n) :
    ∃ p j : ℕ, Witness a b n p j ∧ n+C < p ∧ 2 ≤ j ∧ j+2 ≤ n ∧ j.Coprime n :=
  hdeg.elim (prime_degree h hb hn) (rough_degree h hb hn)

/-- Theorem B in degrees with a coprime interior witness. -/
theorem Reciprocal.row_group_of_index
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    (hF : UnramifiedAbove F n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n + C < p → ∀ i ≤ n, padicValRat p (u i) = 0)
    (hw : ∃ p j : ℕ, Witness a b n p j ∧ n+C < p ∧ 2 ≤ j ∧ j+2 ≤ n ∧ j.Coprime n) :
    let f := (row a b n u).map (Rat.castHom F)
    Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) := by
  have hi := row_irreducible_field_of_bound F h hb hn hF hu hv
  obtain ⟨p,j,w,hp,hj,hk,hcop⟩ := hw
  have hd : ((row a b n u).map (Rat.castHom F)).natDegree = n := by
    rw [natDegree_map, w.degree hu]
  exact ⟨hi, large_of_cycles hi hd hj hk hcop
    (witness_cycles w hu (hv p w.prime hp) (hF p w.prime w.large))⟩

/-- In particular this proves all the group assertions of Theorem B in
prime degrees above the stated threshold. -/
theorem Reciprocal.row_group_of_threshold {C : ℝ} (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hC : 0 ≤ C) (hn : threshold F a b C ≤ n) (hdeg : n.Prime ∨ Rough b n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → (n:ℝ) + C < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    let f := (row a b n u).map (Rat.castHom F)
    Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) := by
  obtain ⟨hn',hF⟩ := threshold_spec F hb hC hn
  refine row_group_of_index F h hb hn' hF hu ?_ (interior_index h hb hn' hdeg)
  intro p hp hl
  have hreal : (n : ℝ) + ⌊C⌋₊ + 1 ≤ p := by exact_mod_cast hl
  exact hv p hp (by linarith [Nat.lt_floor_add_one C])

namespace Binomial

/-- Classification from Theorem C with either sign of the parameter,
assuming a coprime inertia index. -/
theorem group_of_index (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b 0 ≤ n)
    (hF : UnramifiedAbove F n)
    (hw : ∃ p j : ℕ, Witness a b n p j ∧ n+0 < p ∧ 2 ≤ j ∧ j+2 ≤ n ∧ j.Coprime n) :
    let f := B ((a:F)/b) n
    Irreducible f ∧ (image f = alt f ↔ CountField.criterion F a b n) ∧
      (image f = ⊤ ↔ ¬ CountField.criterion F a b n) := by
  have hi := irreducible_B_field_of_bound F h hb hn hF
  obtain ⟨p,j,w,_,hj,hk,hcop⟩ := hw
  have ha := nonintegral h hb
  have hd : b ≠ 0 := by omega
  have hdeg := natDegree_B (admissible_rat F hd ha) n
  have hcycles := binomial_cycles hd ha w (hF p w.prime w.large)
  exact ⟨hi, CountField.classification h hb hn hF
    (alternating_of_cycles hi hdeg hj hk hcop hcycles)⟩

/-- The binomial group classification in prime and rough degrees. -/
theorem group_of_threshold (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : threshold F a b 0 ≤ n) (hdeg : n.Prime ∨ Rough b n) :
    let f := B ((a:F)/b) n
    Irreducible f ∧ (image f = alt f ↔ CountField.criterion F a b n) ∧
      (image f = ⊤ ↔ ¬ CountField.criterion F a b n) := by
  obtain ⟨hn',hF⟩ := threshold_spec F hb le_rfl hn
  rw [Nat.floor_zero] at hn'
  exact group_of_index F h hb hn' hF (interior_index h hb hn' hdeg)

end Binomial

end TaylorGalois

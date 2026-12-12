import TaylorGalois.InertiaPrimitive
import TaylorGalois.InertiaCentral
import TaylorGalois.PrimeSupplyCentral

/-!
# Permutation consequences of the central-binomial prime window

A transitive group containing the inertia elements from the whole window
is primitive. An index near the top of the window additionally supplies
a nonidentity element with small support, even if the two lengths have a
common factor.
-/

open Polynomial MulAction Equiv Equiv.Perm
open TaylorGalois.Reciprocal TaylorGalois.Binomial TaylorGalois.Central
open TaylorGalois.Primes
open scoped Classical

namespace TaylorGalois.Inertia

variable {α : Type*} [Fintype α] [DecidableEq α] {n j : ℕ} {G : Subgroup (Perm α)}

/-- All two-cycle elements needed for the half-integral sections. -/
def WindowCycles (G : Subgroup (Perm α)) (n : ℕ) : Prop :=
  ∀ j : ℕ, (2*j+1).Prime → n < 2*j → j+2 ≤ n →
    ∃ σ ∈ G, σ.cycleType = part j + part (n-j)

/-- Kill the longer cycle by taking the j-th power. The other cycle
retains every point of its support whenever its length does not divide n. -/
theorem small_support (hj : 2 ≤ j) (hk : j+2 ≤ n) (hnd : ¬ (n-j) ∣ n)
    (hw : ∃ σ ∈ G, σ.cycleType = part j + part (n-j)) :
    ∃ σ ∈ G, σ ≠ 1 ∧ σ.support.card = n-j := by
  obtain ⟨σ,hσ,he⟩ := hw
  rw [part, part, if_pos (by omega), if_pos (by omega)] at he
  obtain ⟨τ,v,rfl,hd,hc,hs⟩ := mem_cycleType_iff.mp
    (show j ∈ σ.cycleType from by rw [he]; simp)
  rw [hd.cycleType_mul, hc.cycleType, hs, add_right_inj] at he
  have hv : v.IsCycle := card_cycleType_eq_one.mp (by rw [he]; simp)
  rw [hv.cycleType, Multiset.singleton_inj] at he
  have hτ : τ^j = 1 := by rw [← hs, ← hc.orderOf, pow_orderOf_eq_one]
  have hm := G.pow_mem hσ j
  rw [hd.commute.mul_pow, hτ, one_mul] at hm
  have hnv : ¬orderOf v ∣ j := by
    rw [hv.orderOf, he]
    intro h
    exact hnd (by simpa only [Nat.sub_add_cancel (show j ≤ n by omega)]
      using dvd_add (dvd_refl (n-j)) h)
  exact ⟨v^j,hm,mt orderOf_dvd_iff_pow_eq_one.mpr hnv,
    by rw [hv.support_pow_eq_iff.mpr hnv, he]⟩

theorem WindowCycles.avoiding (hw : WindowCycles G n) (hn : 10000000 ≤ n)
    (m r : ℕ) (hm : 2 ≤ m) (hmr : m ≤ r) (he : m*r = n) :
    ∃ j : ℕ, 2 ≤ j ∧ j+2 ≤ n ∧ ¬ m ∣ j ∧ ¬ r ∣ j ∧
      ∃ σ ∈ G, σ.cycleType = part j + part (n-j) := by
  obtain ⟨j,hp,hl,hu,hmj,hrj⟩ := avoid_central hn hm hmr he
  exact ⟨j,by omega,hu,hmj,hrj,hw j hp hl hu⟩

theorem WindowCycles.interior (hw : WindowCycles G n) (hn : 10000000 ≤ n) :
    ∃ j : ℕ, 2 ≤ j ∧ j+2 ≤ n ∧ ∃ σ ∈ G, σ.cycleType = part j + part (n-j) := by
  obtain ⟨j,hp,hl,hu,-⟩ := avoid_central_large hn
  have : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  exact ⟨j,by omega,by omega,hw j hp hl (by omega)⟩

theorem WindowCycles.primitive [IsPretransitive G α] (hw : WindowCycles G n)
    (hn : 10000000 ≤ n) (hc : Nat.card α = n) : IsPreprimitive G α :=
  primitive_of_types hc (hw.avoiding hn)

theorem WindowCycles.alternating_of_muller [IsPretransitive G α] (hw : WindowCycles G n)
    (hn : 10000000 ≤ n) (hc : Nat.card α = n) (hclass : MullerAlternatives G) :
    alternatingGroup α ≤ G := by
  obtain ⟨j,hp,hl,hu,hsq⟩ := avoid_central_large hn
  have : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  exact alternating_of_long_type (hw.primitive hn hc) hclass hc (by omega) hl hu hsq
    (hw j hp hl (by omega))

variable {F : Type*} [Field F] [NumberField F]

theorem central_window (hn : 10000000 ≤ n) (hF : UnramifiedAbove F n) :
    WindowCycles (image (central F n)) n := by
  intro j hp hl hu
  have hcycle := central_cycles (by omega : 2 ≤ n) hp (by omega) (by omega)
    (hF _ hp (by omega))
  rwa [show (2*j+1)/2 = j by omega] at hcycle

theorem half_window (hn : 10000000 ≤ n) (hF : UnramifiedAbove F n)
    {u : ℕ → ℚ} (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    WindowCycles (image ((row 1 2 n u).map (Rat.castHom F))) n := by
  intro j hp hl hj
  have w := half_witness (by omega : 2 ≤ n) hp (by omega) (by omega)
  rw [show (2*j+1)/2 = j by omega] at w
  exact witness_cycles w hu (hv _ hp (by omega)) (hF _ hp (by omega))

theorem central_primitive (hn : 10000000 ≤ n) (hF : UnramifiedAbove F n) :
    let f := central F n
    IsPreprimitive (image f) (f.rootSet f.SplittingField) :=
  primitive_image (central_irreducible_field F (by omega) hF) (natDegree_central F n)
    ((central_window hn hF).avoiding hn)

end TaylorGalois.Inertia

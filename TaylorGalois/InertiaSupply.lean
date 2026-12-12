import TaylorGalois.InertiaResults
import TaylorGalois.InertiaThird
import TaylorGalois.PrimeSupplyWide
import TaylorGalois.PrimeSupplyMid
import TaylorGalois.SekiFive

/-!
# The two arithmetic tests for Galois images of rational sections

The short-cycle estimate holds in every denominator. To handle the
double-transitivity test we use separate progression estimates for
the small denominators.
-/

open TaylorGalois.Reciprocal TaylorGalois.Inertia

namespace TaylorGalois.PrimeSupply

variable {a : ℤ} {b C n m r : ℕ}

/-- An interior witness with nondividing short cycle in every denominator. -/
theorem terminal_any (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b C ≤ n) :
    ∃ p j : ℕ, Witness a b n p j ∧ n+C<p ∧ 4*(n-j)+7 ≤ n ∧ j+2 ≤ n ∧ ¬(n-j) ∣ n := by
  by_cases h7 : 7 ≤ b
  · exact avoid_short_large_base h h7 hn
  by_cases h5 : b = 5
  · subst b
    exact terminal_five h hn
  exact terminal_small h (by omega) hn

theorem indices_of_block (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    (hw : ∀ {m r : ℕ}, 2 ≤ m → m ≤ r → m*r = n →
      ∃ p j : ℕ, Witness a b n p j ∧ n+C<p ∧ 2≤j ∧ j+2≤n ∧ ¬m ∣ j ∧ ¬r ∣ j) :
    Indices a b C n := by
  constructor
  · obtain ⟨p,j,w,hp,hs,hk,hd⟩ := terminal_any h hb hn
    exact ⟨j,hs,hk,hd,p,w,hp⟩
  · intro m r hm hmr he
    obtain ⟨p,j,w,hp,hj,hk,hmj,hrj⟩ := hw hm hmr he
    exact ⟨j,hj,hk,hmj,hrj,p,w,hp⟩

theorem indices_two (h : a.natAbs.Coprime 2) (hn : bound a 2 C ≤ n) : Indices a 2 C n :=
  indices_of_block h (by decide) hn (Primes.Shift.avoid_block_two h hn)

theorem indices_large (h : a.natAbs.Coprime b) (hb : 7 ≤ b) (hn : bound a b C ≤ n) :
    Indices a b C n :=
  indices_of_block h (by omega) hn (avoid_block_large_base h hb hn)

/-- The remaining small block obstruction for intermediate denominators
only has to be checked at multiples of two and three. -/
theorem indices_mid (h : a.natAbs.Coprime b) (hb : 4 ≤ b) (hb' : b ≤ 6)
    (hn : bound a b C ≤ n)
    (hw : ∀ {m r : ℕ}, 2 ∣ m ∨ 3 ∣ m → n/r ≤ n.sqrt →
      ∃ p j : ℕ, Witness a b n p j ∧ n+C<p ∧ 2≤j ∧ j+2≤n ∧ ¬m ∣ j ∧ ¬r ∣ j) :
    Indices a b C n := by
  apply indices_of_block h (by omega) hn
  intro m r hm hmr he
  by_cases hd : 2 ∣ m ∨ 3 ∣ m
  · apply hw hd
    have hs : m ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left m hmr).trans_eq he)
    rw [← he, Nat.mul_div_cancel _ (by omega : 0 < r), he]
    exact hs
  have hc : m.Coprime 6 :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ m)).symm).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬ 3 ∣ m)).symm)
  exact avoid_mid_block h hb hb' hn (by omega) hc hmr he

end TaylorGalois.PrimeSupply

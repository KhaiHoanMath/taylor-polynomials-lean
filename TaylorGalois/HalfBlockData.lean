import TaylorGalois.HalfBlockArithmetic
import Mathlib.Order.Interval.Finset.Nat

/-!
# The finite data interface for the middle half-integral range

The data consist of ordinary prime certificates, disjoint pairs with
2,3-smooth differences, and short prime windows. Every numerical field
is checked in Lean; the interface contains no analytic hypothesis.
-/

namespace TaylorGalois.Primes.HalfBlock
open Finset

/-- The common window used for the factor-pair tests. -/
def InWindow (L U lo s ρ p : ℕ) : Prop :=
  p.Prime ∧ 3*U < 2*p ∧ 100*p+1000 ≤ 199*L ∧
    p % 12 = ρ ∧ lo ≤ p ∧ p < lo+36*s

/-- A finite collection of smooth prime pairs in one residue class. -/
structure PairData (L U w ρ : ℕ) where
  s : ℕ
  lo : ℕ
  pairs : Finset (ℕ × ℕ)
  positive : 0 < s
  square : s*s ≤ L
  count : w+3 ≤ pairs.card
  separated : Separated pairs
  valid : ∀ x ∈ pairs, InWindow L U lo s ρ x.1 ∧ InWindow L U lo s ρ x.2 ∧
    ∃ e f : ℕ, x.1+2^e*3^f = x.2

theorem PairData.endpoint_valid {L U w ρ : ℕ} (D : PairData L U w ρ)
    {p : ℕ} (hp : p ∈ endpoints D.pairs) : InWindow L U D.lo D.s ρ p := by
  rcases mem_union.mp hp with h | h
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact (D.valid x hx).1
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact (D.valid x hx).2.1

/-- A separate common prime window supplies the short-cycle test. -/
structure ShortData (L U w : ℕ) where
  primes : Finset ℕ
  count : w+4 ≤ primes.card
  valid : ∀ p ∈ primes, p.Prime ∧ 31*U < 20*p ∧ 4*p ≤ 7*L

/-- All finite prime data for one closed interval of section degrees. -/
structure DegreeBlock (L U : ℕ) where
  w : ℕ
  two : 2 ≤ w
  budget : U < 100*(w+1)^2
  short : ShortData L U w
  one : PairData L U w 1
  five : PairData L U w 5
  seven : PairData L U w 7
  eleven : PairData L U w 11

theorem DegreeBlock.for_residue {L U : ℕ} (D : DegreeBlock L U) (a : ℤ) :
    Nonempty (PairData L U D.w (residue a)) := by
  rcases residue_mem a with h | h | h | h
  · rw [h]; exact ⟨D.one⟩
  · rw [h]; exact ⟨D.five⟩
  · rw [h]; exact ⟨D.seven⟩
  · rw [h]; exact ⟨D.eleven⟩

/-- Four quotient values account for every exceptional short-cycle index. -/
theorem card_short_divisors_le_four {a : ℤ} {n : ℕ} {S : Finset ℕ} {j : ℕ → ℕ}
    (hn : n ≠ 0) (hind : ∀ p ∈ S, a+2*(j p : ℤ) = p)
    (hwin : ∀ p ∈ S, j p < n ∧ 4*(n-j p) < n ∧ n < 9*(n-j p)) :
    (S.filter fun p ↦ (n-j p) ∣ n).card ≤ 4 := by
  let T := S.filter fun p ↦ (n-j p) ∣ n
  have hmap (p : ℕ) (hp : p ∈ T) : n/(n-j p) ∈ Icc 5 8 := by
    obtain ⟨hpS, hd⟩ := mem_filter.mp hp
    have h := hwin p hpS
    have hup : n/(n-j p) < 9 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < n-j p)).mpr h.2.2
    have hlo : 4 < n/(n-j p) := by
      by_contra h'
      have hle : n/(n-j p) ≤ 4 := by omega
      have hm := Nat.mul_le_mul_right (n-j p) hle
      rw [Nat.div_mul_cancel hd] at hm
      omega
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p ↦ n/(n-j p)) T := by
    intro p hp q hq he
    dsimp only at he
    obtain ⟨hpS, hpd⟩ := mem_filter.mp hp
    obtain ⟨hqS, hqd⟩ := mem_filter.mp hq
    have hpw := hwin p hpS
    have hqw := hwin q hqS
    have hpdiv := Nat.div_div_self hpd hn
    have hqdiv := Nat.div_div_self hqd hn
    rw [he] at hpdiv
    have hj : j p = j q := by omega
    have hpe := hind p hpS
    have hqe := hind q hqS
    omega
  simpa using card_le_card_of_injOn (fun p ↦ n/(n-j p)) hmap hinj

end TaylorGalois.Primes.HalfBlock

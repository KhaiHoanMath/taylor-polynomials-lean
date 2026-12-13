import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The rational obstruction in Corollary 4.10

The possible nonprincipal characters left by the lower-half test have
one of six denominators. Four are excluded by coprimality. For the two
remaining denominators the signed linear expression cannot be a negative
square, already modulo eight.
-/

namespace TaylorGalois.Extremal

/-- The signed linear discriminant class before base extension. -/
def numerator (a : ℤ) (b n : ℕ) : ℤ :=
  (-1 : ℤ)^(n/2) * a * (a + (b : ℤ) * n)

/-- The pairs in the table just before Corollary 4.10. -/
def second (b : ℕ) (d : ℤ) : Prop :=
  (b = 2 ∧ d = -1) ∨ (b = 3 ∧ d = -3) ∨ (b = 4 ∧ d = -2) ∨
  (b = 6 ∧ d = -1) ∨ (b = 10 ∧ d = -5) ∨ (b = 12 ∧ d = -6)

variable {a d : ℤ} {b n t : ℕ}

theorem coprime_numerator (ha : a.natAbs.Coprime b) (n : ℕ) :
    IsCoprime (numerator a b n) (b:ℤ) := by
  have h : IsCoprime a (b:ℤ) :=
    ha.isCoprime.of_isCoprime_of_dvd_left Int.dvd_natAbs_self
  have h1 : IsCoprime (-1:ℤ) (b:ℤ) := ⟨-1,0,by ring⟩
  exact (h1.pow_left.mul_left h).mul_left (h.add_mul_left_left n)

private theorem eight :
    ∀ x y : ZMod 8, (2*x+1)^2 ≠ -(y^2) ∧ -((2*x+1) * (2*x+1+4)) ≠ -(y^2) := by
  decide

/-- Simultaneous treatment of both denominators 2 and 6, and more
generally of every denominator congruent to 2 modulo 4. -/
theorem not_negative_square (ha : a.natAbs.Coprime b) (hb : b % 4 = 2)
    (hn : Even n) (t : ℕ) : numerator a b n ≠ -(t:ℤ)^2 := by
  obtain ⟨x,hx⟩ := Int.natAbs_odd.mp (Nat.coprime_two_right.mp
    (ha.of_dvd_right (show 2 ∣ b by omega)))
  obtain ⟨r,hr⟩ : ∃ r : ℕ, b = 4*r+2 := ⟨b/4,by omega⟩
  have hen := Nat.even_iff.mp hn
  have he : (8:ZMod 8) = 0 := by decide
  intro h
  unfold numerator at h
  rcases Nat.even_or_odd (n/2) with hp|hp
  · rw [hp.neg_one_pow, one_mul, hx] at h
    have hp' := Nat.even_iff.mp hp
    obtain ⟨k,hk⟩ : ∃ k : ℕ, n = 4*k := ⟨n/4, by omega⟩
    have hm := congrArg (Int.cast : ℤ → ZMod 8) h
    rw [hr,hk] at hm
    push_cast at hm
    apply (eight x t).1
    linear_combination hm - (2*x+1)*(2*r+1)*k * he
  · rw [hp.neg_one_pow, neg_one_mul, hx] at h
    have hp' := Nat.odd_iff.mp hp
    obtain ⟨k,hk⟩ : ∃ k : ℕ, n = 4*k+2 := ⟨n/4, by omega⟩
    have hm := congrArg (Int.cast : ℤ → ZMod 8) h
    rw [hr,hk] at hm
    push_cast at hm
    apply (eight x t).2
    linear_combination hm + (2*x+1)*(2*r*k+r+k) * he

/-- Exclusion of every second class in a row with trivial field twist. -/
theorem no_second (ha : a.natAbs.Coprime b) (hn : Even n) (hs : second b d)
    (he : numerator a b n = d * (t:ℤ)^2) : False := by
  have hneg (hb : b % 4 = 2) (hd : d = -1) : False :=
    not_negative_square ha hb hn t (by simpa [hd] using he)
  have hunit (hdiv : d ∣ (b:ℤ)) : d = 1 ∨ d = -1 :=
    Int.isUnit_iff.mp (((coprime_numerator ha n).of_isCoprime_of_dvd_left
      (show d ∣ numerator a b n from ⟨_,he⟩)).isUnit_of_dvd hdiv)
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hneg rfl rfl
  · exact (by decide : ¬((-3:ℤ) = 1 ∨ (-3:ℤ) = -1)) (hunit (by decide))
  · exact (by decide : ¬((-2:ℤ) = 1 ∨ (-2:ℤ) = -1)) (hunit (by decide))
  · exact hneg rfl rfl
  · exact (by decide : ¬((-5:ℤ) = 1 ∨ (-5:ℤ) = -1)) (hunit (by decide))
  · exact (by decide : ¬((-6:ℤ) = 1 ∨ (-6:ℤ) = -1)) (hunit (by decide))

end TaylorGalois.Extremal

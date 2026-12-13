import TaylorGalois.PolylogDerivativeProduct
import TaylorGalois.PolylogSections
import TaylorGalois.BaseChange

/-!
# The rational discriminant at primes larger than n/3

This proves the valuation formula of Proposition 4.24 for both prime
intervals. It applies to any nonzero rational constant term which is
a unit at the test prime.
-/

open Polynomial NumberField
namespace TaylorGalois.Polylog
open Reciprocal

variable {c : ℚ} {p q k n : ℕ}

/-- Either p is the only positive multiple in [1,n] or the two
multiples are p and 2p. In the second case we require k ≥ 2. -/
structure Test (c : ℚ) (k n p q : ℕ) : Prop where
  prime : p.Prime
  pos : 0 < k
  pk : k < p
  right : q < n
  next : n < q+p
  cases : q=p ∨ (q=2*p ∧ 2 ≤ k)
  constant : padicValRat p c = 0

namespace Test

variable (w : Test c k n p q)
include w

private theorem nat_order {i : ℕ} (hi : i ≤ n) (h₀ : i ≠ 0) :
    padicValRat p (i:ℚ) = if i=p ∨ i=q then 1 else 0 := by
  have hp := w.prime
  have : Fact p.Prime := ⟨hp⟩
  split
  · rename_i h
    rcases h with rfl|rfl
    · exact padicValRat.self hp.one_lt
    rcases w.cases with h|⟨h,hk⟩
    · rw [h,padicValRat.self hp.one_lt]
    have hn : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := w.pk; omega)
    rw [h,Nat.cast_mul,padicValRat.mul (Nat.cast_ne_zero.mpr (by decide))
      (Nat.cast_ne_zero.mpr hp.ne_zero), padicValRat.self hp.one_lt,padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd hn]
    simp
  · rename_i h
    have hnd : ¬p ∣ i := by
      rintro ⟨a,ha⟩
      have hn := w.next
      rcases w.cases with hq|⟨hq,_⟩
      · have h₂ : a < 2 := by
          by_contra! hg
          have := Nat.mul_le_mul_left p hg
          omega
        rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> omega
      · have h₃ : a < 3 := by
          by_contra! hg
          have := Nat.mul_le_mul_left p hg
          omega
        rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hnd,Nat.cast_zero]

theorem toShape (hc : c ≠ 0) {K : Type*} [Field K] (φ : ℚ →+* K)
    (v : DiscreteOrder K) {e : ℤ} (he : 0 < e)
    (hv : ∀ z : ℚ, z ≠ 0 → v.val (φ z) = e * padicValRat p z) :
    Shape v ((L c k n).map φ) p q k n e := by
  have : Fact p.Prime := ⟨w.prime⟩
  refine ⟨w.pk,w.pos,w.prime,he,w.cases,w.right,
    (natDegree_map_eq_of_injective φ.injective _).trans (degree hc k n),?_,?_,?_⟩
  · intro i hi
    rw [coeff_map,map_ne_zero_iff φ φ.injective]
    exact coeff_ne hc hi
  · intro i hi
    rw [coeff_map,hv _ (coeff_ne hc hi),coeff_L,if_pos hi]
    by_cases h : i = 0
    · have hp := w.prime.pos
      have hq := w.cases
      rw [if_pos h,w.constant,mul_zero,if_neg (by omega : ¬(i=p ∨ i=q))]
    rw [if_neg h,padicValRat.inv,padicValRat.pow,w.nat_order hi h]
    split <;> ring
  · intro i hi hn
    rw [← map_natCast φ,hv _ (Nat.cast_ne_zero.mpr hn),w.nat_order hi hn]
    split <;> ring

/-- Formula for the rational valuation, with q equal to p or 2p. -/
theorem discriminant (hc : c ≠ 0) :
    (L c k n).discr ≠ 0 ∧
    padicValRat p (L c k n).discr =
      -(k:ℤ)*((n:ℤ)-1) - ((k:ℤ)-1)*((q:ℤ)-p) := by
  let f := L c k n
  let K := f.SplittingField
  let φ := algebraMap ℚ K
  have : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨P,hP⟩ := prime_above K w.prime
  let v := orderOfValuation (P.valuation K)
  let e := v.val (p : K)
  have he : 0 < e := order_p_pos P w.prime hP
  have hv : ∀ z : ℚ, z ≠ 0 → v.val (φ z) = e * padicValRat p z :=
    scaled_order K P w.prime hP
  have hs : (f.map φ).Splits := SplittingField.splits f
  obtain ⟨h₀,hd⟩ := (w.toShape hc φ v he hv).discriminant_order hs
  have hn : 0 < (L c k n).natDegree := by rw [degree hc]; have := w.right; omega
  rw [discr_map_field φ _ hn, map_ne_zero_iff φ φ.injective] at h₀
  rw [discr_map_field φ _ hn,hv _ h₀] at hd
  exact ⟨h₀,mul_left_cancel₀ he.ne' hd⟩

end Test
end TaylorGalois.Polylog

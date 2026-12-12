import TaylorGalois.EdgeClassOrder
import TaylorGalois.ReciprocalSieve
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Descending a rational square to the prime field

Congruence of a rational square to an integer forces the reduced denominator to
be prime to p. Clearing that denominator and removing the even powers gives the
explicit edge class of the character sieve.
-/

namespace TaylorGalois.Reciprocal.Edge

variable {K : Type*} [Field K] {v : DiscreteOrder K} {p n j : ℕ} [hp : Fact p.Prime]

private theorem divisible_of_reduction {a b : ℤ} (h : (pOrder p).Red (a : ℚ) (b : ℚ)) :
    (p:ℤ) ∣ a-b := by
  by_contra hn
  have hne : a-b ≠ 0 := by
    intro hz
    exact hn (by rw [hz]; exact dvd_zero _)
  have hq : (a:ℚ) - b ≠ 0 := by rw [← Int.cast_sub]; exact Int.cast_ne_zero.mpr hne
  have hv : 0 < padicValRat p ((a:ℚ) - b) := h hq
  rw [← Int.cast_sub, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hn] at hv
  simp at hv

/-- Reduce a rational square known to be congruent to an integer. -/
theorem square_mod {r : ℚ} {D : ℤ} (h : (pOrder p).Red (r^2) (D : ℚ)) :
    ∃ y : ZMod p, (D : ZMod p) = y^2 := by
  let d := (r.den : ℤ)
  have hc : (pOrder p).Red ((r.num^2 : ℤ) : ℚ) ((D*d^2 : ℤ) : ℚ) := by
    have he : ((r.num^2 : ℤ) : ℚ) = r^2 * ((d^2 : ℤ) : ℚ) := by
      rw [Int.cast_pow, Int.cast_pow, ← mul_pow]
      unfold d
      have hh : r * r.den = (r.num : ℚ) :=
        (eq_div_iff (Nat.cast_ne_zero.mpr r.den_ne_zero)).mp (Rat.num_div_den r).symm
      rw [Int.cast_natCast, hh]
    rw [he]
    exact h.mul_int (DiscreteOrder.Red.refl _ _)
  have hdvd := divisible_of_reduction hc
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  rw [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_pow, sub_eq_zero] at hz
  have hd : (d : ZMod p) ≠ 0 := by
    intro hzero
    have hn : (r.num : ZMod p) = 0 := by
      rw [hzero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hz
      exact Classical.byContradiction fun hne => (pow_ne_zero 2 hne) hz
    have h₁ : p ∣ r.num.natAbs := Int.natCast_dvd.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hn)
    have h₂ : p ∣ r.den := Int.natCast_dvd_natCast.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp.out,h₁,h₂⟩) r.reduced
  exact ⟨r.num / (d : ZMod p), by rw [div_pow, hz, mul_div_cancel_right₀ _ (pow_ne_zero 2 hd)]⟩

/-- Restrict the congruence to the rational subfield before reducing mod p. -/
theorem square_mod_of_scaled (φ : ℚ →+* K) {e : ℤ} (he : 0 < e)
    (hv : ∀ r : ℚ, r ≠ 0 → v.val (φ r) = e * padicValRat p r)
    {r : ℚ} {D : ℤ} (h : v.Red (φ (r^2)) (D : K)) :
    ∃ y : ZMod p, (D : ZMod p) = y^2 := by
  apply square_mod (p := p) (r := r)
  intro hne
  have hz := (map_ne_zero_iff φ φ.injective).mpr hne
  have ht : 0 < v.val (φ (r^2 - (D:ℚ))) := by
    rw [map_sub, map_intCast] at hz ⊢
    exact h hz
  rw [hv _ hne] at ht
  exact pos_of_mul_pos_right ht he.le

/-- Odd horizontal lengths leave exactly the edge class after removing squares. -/
theorem remove_even_powers {δ : ℤ} (hδ : ¬(p : ℤ) ∣ δ) (hl : n < p) (hj : Odd j)
    (hk : Odd (n-j)) (h : ∃ y : ZMod p,
      ((δ * (-1)^(n/2) * ((j:ℤ)^j * (-((n-j:ℕ):ℤ))^(n-j)) : ℤ) : ZMod p) = y^2) :
    ∃ z : ZMod p, z ≠ 0 ∧ (δ:ZMod p) * (edgeClass n j : ZMod p) = z^2 := by
  let k := n-j
  have hkj : j+k = n := by have := hk.pos; unfold k; omega
  have hn : 2 ≤ n := by have := hj.pos; have := hk.pos; omega
  have hjp : (j : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hj.pos (by omega)
  have hkp : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk.pos (by omega)
  obtain ⟨s,hs⟩ := hj
  obtain ⟨t,ht⟩ := show Odd k from hk
  let w : ZMod p := (j:ZMod p)^s * (k:ZMod p)^t
  have hw : w ≠ 0 := mul_ne_zero (pow_ne_zero s hjp) (pow_ne_zero t hkp)
  have hj' : (j:ZMod p)^j = j * ((j:ZMod p)^s)^2 := by
    conv_lhs => arg 2; rw [hs]
    rw [pow_succ', mul_comm 2, pow_mul]
  have hk' : (-(k:ZMod p))^k = -(k:ZMod p) * ((k:ZMod p)^t)^2 := by
    conv_lhs => arg 2; rw [ht]
    rw [pow_succ', mul_comm 2, pow_mul, sq, sq]
    rw [← pow_add, ← pow_add, show t+t = 2*t by omega, pow_mul, pow_mul, neg_sq]
  have hsign : (-1 : ZMod p)^(n/2) = (-1 : ZMod p)^(n/2-1) * (-1) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hkcast : (n:ℤ)-j = (k:ℤ) := by omega
  have he : (edgeClass n j : ZMod p) = (-1 : ZMod p)^(n/2-1) * j * k := by
    rw [edgeClass, hkcast, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, Int.cast_natCast]
  obtain ⟨y, hy⟩ := h
  have hy' : (δ : ZMod p) * (edgeClass n j : ZMod p) * w^2 = y^2 := by
    rw [← hy, he]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    change _ = (δ:ZMod p) * (-1)^(n/2) * ((j:ZMod p)^j * (-(k:ZMod p))^k)
    rw [hj', hk', hsign]
    unfold w
    ring
  have hh : (δ : ZMod p) * (edgeClass n j : ZMod p) = (y/w)^2 := by
    rw [div_pow, ← hy', mul_div_cancel_right₀ _ (pow_ne_zero 2 hw)]
  refine ⟨y/w, ?_, hh⟩
  have hδ' : (δ : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hδ
  have hne : (δ : ZMod p) * (edgeClass n j : ZMod p) ≠ 0 := by
    rw [he]
    exact mul_ne_zero hδ' (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hjp) hkp)
  intro hz
  exact hne (by rw [hh, hz, zero_pow (by decide : 2 ≠ 0)])

end TaylorGalois.Reciprocal.Edge

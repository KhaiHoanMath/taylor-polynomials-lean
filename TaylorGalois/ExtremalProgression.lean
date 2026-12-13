import TaylorGalois.ExtremalTable
import TaylorGalois.PrimeSupplyRows

/-!
# Odd-indexed witnesses in every lower-half progression

A positive translate of a+b is used to avoid quotients with negative
numerators when choosing a representative of the unit h modulo q.
-/

namespace TaylorGalois.Extremal
open Reciprocal

def scale (a : ℤ) (b : ℕ) : ℕ := if Odd (a + b : ℤ) then 1 else 2
def modulus (a : ℤ) (b : ℕ) : ℕ := if Odd (a + b : ℤ) then 2*b else b
def representative (a : ℤ) (b : ℕ) : ℕ :=
  (a + b + 2 * (b:ℤ) * a.natAbs).toNat / scale a b

variable {a : ℤ} {b n p u : ℕ}

theorem scale_pos (a : ℤ) (b : ℕ) : 0 < scale a b := by
  unfold scale
  split <;> decide

theorem scale_mul (a : ℤ) (b : ℕ) : scale a b * modulus a b = 2*b := by
  unfold scale modulus
  split <;> simp

theorem modulus_cases (ha : a.natAbs.Coprime b) :
    (modulus a b = b ∧ Odd b) ∨ modulus a b = 2*b := by
  unfold modulus
  split
  · exact .inr rfl
  · rename_i h
    refine .inl ⟨rfl,?_⟩
    by_contra hn
    have hb := Nat.not_odd_iff_even.mp hn
    have hx := Int.natAbs_odd.mp (Nat.coprime_two_right.mp
      (ha.of_dvd_right (even_iff_two_dvd.mp hb)))
    rw [Int.odd_iff] at hx h
    rw [Nat.even_iff] at hb
    omega

theorem modulus_ge (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) : 3 ≤ modulus a b := by
  rcases modulus_cases ha with ⟨h,ho⟩|h
  · rw [Nat.odd_iff] at ho
    omega
  · omega

theorem representative_spec (hb : 2 ≤ b) :
    (scale a b:ℤ) * representative a b = a + b + 2*(b:ℤ) * a.natAbs := by
  have ht := Nat.mul_le_mul_right a.natAbs hb
  have hp : 0 ≤ a + b + 2*(b:ℤ) * a.natAbs := by
    rw [mul_assoc,← Int.natCast_mul]
    omega
  unfold representative scale
  split
  · simp only [Nat.cast_one,one_mul,Nat.div_one,Int.toNat_of_nonneg hp]
  · rename_i hn
    rw [Int.odd_iff] at hn
    rw [mul_assoc 2 (b:ℤ), ← Int.natCast_mul b a.natAbs] at hp ⊢
    rw [Nat.cast_ofNat]
    omega

theorem representative_coprime (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    (representative a b).Coprime (modulus a b) := by
  have h : IsCoprime a (b:ℤ) :=
    ha.isCoprime.of_isCoprime_of_dvd_left Int.dvd_natAbs_self
  have h' := h.add_mul_left_left (1 + 2*a.natAbs)
  rw [show a + (b:ℤ) * (1 + 2 * a.natAbs) =
      (scale a b:ℤ) * representative a b by rw [representative_spec hb]; ring] at h'
  have hc := h'.of_mul_left_right.natCoprime
  unfold modulus
  split
  · rename_i ho
    have hr := representative_spec (a := a) hb
    rw [scale,if_pos ho,Nat.cast_one,one_mul,mul_assoc 2 (b:ℤ)] at hr
    rw [Int.odd_iff] at ho
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).mul_right hc
  · exact hc

/-- Every point in a tested progression gives a genuine odd witness
of valuation one for the reciprocal row. -/
theorem witness_of_residue (hb : 2 ≤ b) (hn : 2*a.natAbs < n) (hb' : b ≤ n)
    (hu : 0 < u) (hu' : 2*u < modulus a b) (hp : p.Prime)
    (hnp : n < p) (hub : 2*b*p < (2*b+1)*n)
    (hr : u*p ≡ representative a b [MOD modulus a b]) :
    ∃ j : ℕ, Witness a b n p j ∧ Odd j := by
  let k := scale a b * u
  have hk : 0 < k := Nat.mul_pos (scale_pos _ _) hu
  have hkb : k < b := by
    have h := Nat.mul_lt_mul_of_pos_left hu' (scale_pos a b)
    rw [scale_mul,mul_left_comm] at h
    unfold k
    omega
  have hcon : (representative a b:ℤ) ≡ (u:ℤ)*p [ZMOD (modulus a b:ℤ)] := by
    rw [← Int.natCast_mul]
    exact (Int.natCast_modEq_iff).mpr hr.symm
  obtain ⟨s,hs⟩ := Int.modEq_iff_dvd.mp hcon
  have hprod : (scale a b:ℤ) * modulus a b = 2*(b:ℤ) := by exact_mod_cast scale_mul a b
  have hmul : (k:ℤ) * p = a + (b:ℤ) * (2*(s+a.natAbs)+1) := by
    unfold k
    rw [Nat.cast_mul]
    linear_combination (scale a b:ℤ)*hs + representative_spec (a := a) hb + s*hprod
  let i := 2*(s+a.natAbs)+1
  have hip : 0 < (b:ℤ)*i := by
    have ht := Nat.le_mul_of_pos_left p hk
    change (k:ℤ)*p = a + (b:ℤ)*i at hmul
    rw [← Int.natCast_mul] at hmul
    omega
  have him : (b:ℤ)*i < (b:ℤ)*n := by
    have ht := Nat.mul_le_mul_right p hkb
    rw [Nat.succ_mul] at ht
    rw [mul_assoc,add_mul,one_mul,mul_assoc] at hub
    change (k:ℤ)*p = a + (b:ℤ)*i at hmul
    rw [← Int.natCast_mul] at hmul
    rw [← Int.natCast_mul]
    omega
  have h₁ : 0 < i := pos_of_mul_pos_right hip (by omega)
  have h₂ : i < n := lt_of_mul_lt_mul_left him (by omega)
  refine ⟨i.toNat, ⟨hp,hnp, ?_,by omega,by omega, k, ?_, ?_⟩, ?_⟩
  · exact mt Int.natCast_dvd_natCast.mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · exact mt Int.natCast_dvd_natCast.mp (Nat.not_dvd_of_pos_of_lt hk (by omega))
  · rw [Int.toNat_of_nonneg h₁.le]
    exact hmul.symm
  · rw [Nat.odd_iff]
    unfold i at *
    omega

end TaylorGalois.Extremal

import TaylorGalois.InertiaShiftBounds
import TaylorGalois.ReciprocalRow
import TaylorGalois.PrimeSupply

/-!
# Odd witness indices for denominator two

Choose the reduced class modulo four opposite to the numerator. The
corresponding index `(p-a)/2` is odd. Two short endpoint intervals can
be discarded by bounding their prime products by binomial coefficients.
-/

namespace TaylorGalois.PrimeSupply
open Nat Finset Reciprocal Filter Primes

/-- A weighted binomial estimate for an endpoint interval of length t. -/
private theorem endpoint_two {t m : ℕ} (hm : m ≤ 256*t) :
    m.choose t ≤ 2^(10*t) := by
  apply (Nat.choose_le_choose t hm).trans
  have hh := Nat.pow_le_pow_left
    (show (255+1)^256 ≤ 2^10*255^255 by decide +kernel) t
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hh
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by decide : 0 < 255) (255*t))
  refine le_trans ?_ hh
  rw [Nat.choose_symm (show t ≤ 256*t by omega) |>.symm,
    show 256*t-t = 255*t by omega, add_pow, mul_comm]
  simp only [one_pow, mul_one, Nat.cast_id]
  exact single_le_sum (f := fun i => 255^i * (256*t).choose i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

/-- Both reduced classes modulo four retain a large product in the interior. -/
theorem interior_four {n r : ℕ} (hn : 2^80 ≤ n) (hr : r = 1 ∨ r = 3) :
    ∃ S : Finset ℕ, 2^(n/1024) < ∏ p ∈ S, p ∧
      ∀ p ∈ S, p.Prime ∧ n + (n+127)/128 < p ∧ p + (n+127)/128 ≤ 2*n ∧ p%4 = r := by
  let t := (n+127)/128
  let A := (window n).filter fun p => p%4 = r
  let B := A.filter fun p => ¬ p ≤ n+t
  let S := B.filter fun p => ¬ 2*n < p+t
  have hu (p : ℕ) (hp : p ∈ A) : p.Prime ∧ n+1 < p ∧ p ≤ 2*n ∧ p%4 = r := by
    obtain ⟨h,hres⟩ := mem_filter.mp hp
    obtain ⟨hint,hpr⟩ := mem_filter.mp h
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hint
    exact ⟨hpr,hl,hh,hres⟩
  refine ⟨S, ?_, ?_⟩
  · have h₁ : (∏ p ∈ A.filter (fun p => p ≤ n+t), p) ≤ 2^(10*t) := by
      refine le_trans (subset_choose (show t ≤ n+t by omega) ?_) (endpoint_two (by unfold t; omega))
      intro p hp
      obtain ⟨hp',hh⟩ := mem_filter.mp hp
      obtain ⟨hpr,hl,_,_⟩ := hu p hp'
      exact ⟨hpr,by unfold t; omega,by omega,hh⟩
    have h₂ : (∏ p ∈ B.filter (fun p => 2*n < p+t), p) ≤ 2^(10*t) := by
      refine le_trans (subset_choose (show t ≤ 2*n by unfold t; omega) ?_)
        (endpoint_two (by unfold t; omega))
      intro p hp
      obtain ⟨hp',hl⟩ := mem_filter.mp hp
      obtain ⟨hpr,hh,hh',_⟩ := hu p (mem_filter.mp hp').1
      exact ⟨hpr,by unfold t; omega,by omega,hh'⟩
    have hb : 2^(193*n/1000) < ∏ p ∈ A, p :=
      Shift.product_residues hn (d := 4) (Or.inr rfl) hr
    by_contra! h
    have h₃ : (∏ p ∈ B, p) ≤ 2^(10*t) * 2^(n/1024) := by
      rw [← prod_filter_mul_prod_filter_not B (fun p => 2*n < p+t)]
      exact Nat.mul_le_mul h₂ h
    apply hb.not_ge
    rw [← prod_filter_mul_prod_filter_not A (fun p => p ≤ n+t)]
    refine (Nat.mul_le_mul h₁ h₃).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold t; omega)
  · intro p hp
    obtain ⟨hb,hh⟩ := mem_filter.mp hp
    obtain ⟨ha,hl⟩ := mem_filter.mp hb
    obtain ⟨hpr,_,_,hres⟩ := hu p ha
    exact ⟨hpr,not_le.mp hl,not_lt.mp hh,hres⟩

/-- Prime product version of the odd-index witness assertion at denominator two. -/
theorem odd_witnesses_two {a : ℤ} (h : a.natAbs.Coprime 2) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, 2^(n/1024) < ∏ p ∈ S, p ∧
      ∀ p ∈ S, n+C+n/200 < p ∧ ∃ j : ℕ, Witness a 2 n p j ∧ Odd j := by
  filter_upwards [eventually_ge_atTop (2^80), eventually_ge_atTop (1000*C),
    eventually_ge_atTop (128*a.natAbs)] with n hn hC ha
  let r := if a%4 = 1 then 3 else 1
  have hr : r = 1 ∨ r = 3 := by unfold r; split <;> omega
  obtain ⟨S,hprod,hS⟩ := interior_four hn hr
  refine ⟨S,hprod,?_⟩
  intro p hp
  obtain ⟨hpr,hl,hu,hres⟩ := hS p hp
  have hodd := Nat.odd_iff.mp h.odd_of_right
  let j := ((p:ℤ)-a).toNat/2
  have he : (p:ℤ) = a + 2*j := by unfold j r at *; split at hres <;> omega
  have hj : Odd j := by
    rw [Nat.odd_iff]
    unfold r at hres
    split at hres <;> omega
  refine ⟨by omega,j,⟨hpr,by omega,?_,hj.pos,by omega,1,?_,by push_cast; omega⟩,hj⟩
  · rw [Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  · rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by simp; omega)

end TaylorGalois.PrimeSupply

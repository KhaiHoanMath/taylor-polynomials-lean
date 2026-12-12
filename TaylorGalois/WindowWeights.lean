import TaylorGalois.WindowCharacter
import TaylorGalois.WindowDivisors

/-!
# Cancellation of the first quotients

We multiply the character-weighted factorial ratios at six or four
scales, chosen so that the signed weight is 1 at quotient 1 and 0
at the following eight quotients.
-/

namespace TaylorGalois.Primes.Bias
open Nat

structure Ratio where
  a : ℕ
  b : ℕ
  ha : 0 < a
  hb : 0 < b

namespace Ratio

def inv (x : Ratio) : Ratio := ⟨x.b,x.a,x.hb,x.ha⟩
def prod (x y : Ratio) : Ratio := ⟨x.a*y.a,x.b*y.b,Nat.mul_pos x.ha y.ha,Nat.mul_pos x.hb y.hb⟩

def v (p : ℕ) (x : Ratio) : ℤ := (x.a.factorization p : ℤ) - x.b.factorization p

theorem v_inv (p : ℕ) (x : Ratio) : v p x.inv = -v p x := by simp [v,inv]
theorem v_prod (p : ℕ) (x y : Ratio) : v p (x.prod y) = v p x + v p y := by
  simp only [v,prod, factorization_mul x.ha.ne' y.ha.ne', factorization_mul x.hb.ne' y.hb.ne',
    Finsupp.add_apply]
  omega


def Close (x : Ratio) (k : ℕ) := x.a ≤ x.b * k ∧ x.b ≤ x.a * k
theorem Close.inv {x : Ratio} {k : ℕ} (h : x.Close k) : x.inv.Close k := h.symm
theorem Close.prod {x y : Ratio} {j k : ℕ} (h : x.Close j) (g : y.Close k) :
    (x.prod y).Close (j*k) := by
  constructor
  · exact (Nat.mul_le_mul h.1 g.1).trans_eq (mul_mul_mul_comm _ _ _ _)
  · exact (Nat.mul_le_mul h.2 g.2).trans_eq (mul_mul_mul_comm _ _ _ _)

end Ratio

def base (d N : ℕ) : Ratio := ⟨_,_,side_pos d 1 N,side_pos d (d-1) N⟩

def weight (d N : ℕ) : Ratio :=
  if d = 4 then
    ((((base d N).prod (base d (N/2)).inv).prod (base d (N/3))).prod
      ((base d (N/5)).inv.prod (base d (N/6)).inv)).prod (base d (N/7))
  else
    ((base d N).prod (base d (N/4)).inv).prod
      ((base d (N/5)).prod (base d (N/7)).inv)

def kernel (d t : ℕ) : ℤ :=
  if d = 4 then pulse d t - pulse d (t/2) + pulse d (t/3) -
    pulse d (t/5) - pulse d (t/6) + pulse d (t/7)
  else pulse d t - pulse d (t/4) + pulse d (t/5) - pulse d (t/7)


variable {d : ℕ} (hd : d = 3 ∨ d = 4)
include hd

theorem base_close {M N : ℕ} (h : M ≤ N) : (base d M).Close (N+1) := by
  have hi := interlace hd M
  have hs : pulse d M = 0 ∨ pulse d M = 1 := by unfold pulse; split <;> simp
  rcases hs with he|he
  · obtain ⟨h1,h2⟩ := hi.2 he
    exact ⟨h1.trans (Nat.le_mul_of_pos_right _ (by omega)),
      h2.trans (Nat.mul_le_mul_left _ (by omega))⟩
  · obtain ⟨h1,h2⟩ := hi.1 he
    exact ⟨h2.trans (Nat.mul_le_mul_left _ (by omega)),
      h1.trans (Nat.le_mul_of_pos_right _ (by omega))⟩

theorem weight_close (N : ℕ) : (weight d N).Close ((N+1)^6) := by
  have b := fun j => base_close hd (Nat.div_le_self N j)
  have a := base_close hd (le_refl N)
  unfold weight
  split
  · convert (((a.prod (b 2).inv).prod (b 3)).prod ((b 5).inv.prod (b 6).inv)).prod
      (b 7) using 1
    ring
  · have hh := (a.prod (b 4).inv).prod ((b 5).prod (b 7).inv)
    have hl : (N+1)*(N+1)*((N+1)*(N+1)) ≤ (N+1)^6 := by
      rw [← sq, ← sq, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    exact ⟨hh.1.trans (Nat.mul_le_mul_left _ hl), hh.2.trans (Nat.mul_le_mul_left _ hl)⟩


theorem v_bound {p : ℕ} (hp : p.Prime) (N : ℕ) :
    -6 * (log p N : ℤ) ≤ Ratio.v p (weight d N) ∧
    Ratio.v p (weight d N) ≤ 6 * (log p N : ℤ) := by
  have h {M : ℕ} (hm : M ≤ N) :
      -(log p N : ℤ) ≤ Ratio.v p (base d M) ∧ Ratio.v p (base d M) ≤ log p N := by
    change _ ≤ delta d p M ∧ delta d p M ≤ _
    have := delta_bound hd hp M
    have := log_mono_right (b := p) hm
    omega
  have h1 := h (le_refl _)
  have h2 := h (Nat.div_le_self N 2)
  have h3 := h (Nat.div_le_self N 3)
  have h4 := h (Nat.div_le_self N 4)
  have h5 := h (Nat.div_le_self N 5)
  have h6 := h (Nat.div_le_self N 6)
  have h7 := h (Nat.div_le_self N 7)
  unfold weight
  split <;> simp only [Ratio.v_prod, Ratio.v_inv] <;> omega

theorem v_large {p N : ℕ} (hp : p.Prime) (hs : N < p^2) :
    Ratio.v p (weight d N) = chi d p * kernel d (N/p) := by
  have a : Ratio.v p (base d N) = chi d p * pulse d (N/p) := delta_single hd hp hs
  have b (j : ℕ) : Ratio.v p (base d (N/j)) = chi d p * pulse d (N/p/j) := by
    rw [swap_div N p j]
    exact delta_single hd hp ((Nat.div_le_self N j).trans_lt hs)
  unfold weight kernel
  split <;> simp only [Ratio.v_prod, Ratio.v_inv, a, b] <;> ring


private theorem low_values : ∀ t : Fin 107,
    (t.val = 1 → kernel d t.val = 1) ∧
    (t.val ≠ 1 → t.val < 10 → kernel d t.val = 0) ∧
    -2 ≤ kernel d t.val ∧ kernel d t.val ≤ 2 := by
  rcases hd with rfl|rfl <;> decide +kernel

theorem kernel_one : kernel d 1 = 1 := (low_values hd ⟨1,by decide⟩).1 rfl

theorem kernel_control (t : ℕ) (ht : t ≠ 1) :
    (t < 10 → kernel d t = 0) ∧ (t < 107 → -2 ≤ kernel d t ∧ kernel d t ≤ 2) ∧
    -3 ≤ kernel d t ∧ kernel d t ≤ 3 := by
  have h (j : ℕ) : 0 ≤ pulse d j ∧ pulse d j ≤ 1 := by
    unfold pulse; split <;> simp
  refine ⟨fun h => (low_values hd ⟨t,by omega⟩).2.1 ht h,
    fun h => (low_values hd ⟨t,h⟩).2.2, ?_⟩
  have := h t
  have := h (t/2)
  have := h (t/3)
  have := h (t/4)
  have := h (t/5)
  have := h (t/6)
  have := h (t/7)
  unfold kernel
  split <;> omega

end TaylorGalois.Primes.Bias


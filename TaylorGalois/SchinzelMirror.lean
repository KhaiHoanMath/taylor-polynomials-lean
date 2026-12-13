import Mathlib.Algebra.Polynomial.UnitTrinomial
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring.Basic
import Lean.Elab.Tactic.Omega

/-!
# Reciprocal-product mates in Schinzel's argument

Equations (2)--(7), page 292, of A. Schinzel,
*Solution d'un problème de K. Zarankiewicz sur les suites de puissances
consécutives de nombres irrationnels*, Colloquium Math. 9 (1962), 291--296,
https://matwbn.icm.edu.pl/ksiazki/cm/cm9/cm9138.pdf.
See also the correction, Colloquium Math. 12 (1964), 289,
DOI 10.4064/cm-12-2-289.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Schinzel
open Polynomial Finset

def numerator (A k : ℕ) : ℤ[X] := X^A - C 2 * X^k + 1

theorem numerator_eq_trinomial (A k : ℕ) :
    numerator A k = trinomial 0 k A (1 : ℤ) (-2) 1 := by
  simp only [numerator, trinomial_def, pow_zero, C_1, one_mul, mul_one, map_neg,
    C_ofNat]
  ring

theorem numerator_degree {A k : ℕ} (hk : 0 < k) (hA : k < A) :
    (numerator A k).natDegree = A := by
  rw [numerator_eq_trinomial]
  exact trinomial_natDegree hk hA one_ne_zero

theorem numerator_trailing {A k : ℕ} (hk : 0 < k) (hA : k < A) :
    (numerator A k).natTrailingDegree = 0 := by
  rw [numerator_eq_trinomial]
  exact trinomial_natTrailingDegree hk hA one_ne_zero

theorem numerator_monic {A k : ℕ} (hk : 0 < k) (hA : k < A) :
    (numerator A k).Monic := by
  rw [numerator_eq_trinomial]
  exact trinomial_monic hk hA

theorem numerator_zero {A k : ℕ} (hk : 0 < k) (hA : k < A) :
    (numerator A k).coeff 0 = 1 := by
  rw [numerator_eq_trinomial]
  exact trinomial_trailing_coeff' hk hA

theorem numerator_eval_one (A k : ℕ) : (numerator A k).eval 1 = 0 := by
  simp [numerator]

theorem numerator_mirror {A k : ℕ} (hk : 0 < k) (hA : k < A) :
    (numerator A k).mirror = numerator A (A-k) := by
  rw [numerator_eq_trinomial, trinomial_mirror hk hA one_ne_zero one_ne_zero,
    Nat.add_zero, ← numerator_eq_trinomial]

theorem numerator_sqsum {A k : ℕ} (hk : 0 < k) (hA : k < A) :
    (numerator A k).sum (fun _ a => a^2) = 6 := by
  rw [numerator_eq_trinomial, sum_def,
    trinomial_support hk hA (by norm_num) (by norm_num) (by norm_num)]
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton, trinomial_trailing_coeff' hk hA,
    trinomial_middle_coeff hk hA, trinomial_leading_coeff' hk hA]
  norm_num

theorem mate_degree {f g : ℤ[X]} (h : f*f.mirror = g*g.mirror) :
    f.natDegree = g.natDegree := by
  have hh := congrArg Polynomial.natDegree h
  simp only [natDegree_mul_mirror] at hh
  omega

theorem mate_trailing {f g : ℤ[X]} (h : f*f.mirror = g*g.mirror) :
    f.natTrailingDegree = g.natTrailingDegree := by
  have hh := congrArg Polynomial.natTrailingDegree h
  simp only [natTrailingDegree_mul_mirror] at hh
  omega

theorem mate_sqsum {f g : ℤ[X]} (h : f*f.mirror = g*g.mirror) :
    f.sum (fun _ a => a^2) = g.sum (fun _ a => a^2) := by
  rw [← coeff_mul_mirror, ← coeff_mul_mirror, h, mate_degree h, mate_trailing h]

theorem mate_mul {f g : ℤ[X]} (h : f*f.mirror = g*g.mirror) (r : ℤ[X]) :
    (f*r)*(f*r).mirror = (g*r)*(g*r).mirror := by
  simp only [mirror_mul_of_domain]
  calc (f*r)*(f.mirror*r.mirror) = (f*f.mirror)*(r*r.mirror) := by ring
    _ = (g*g.mirror)*(r*r.mirror) := by rw [h]
    _ = (g*r)*(g.mirror*r.mirror) := by ring

theorem mate_neg (H : ℤ[X]) : (-H)*(-H).mirror = H*H.mirror := by
  rw [mirror_neg, neg_mul_neg]

/-- Normalize a reciprocal-product mate so both endpoint coefficients are one. -/
theorem normalized_mate {A k : ℕ} (hk : 0 < k) (hA : k < A)
    {H : ℤ[X]} (h : (numerator A k)*(numerator A k).mirror = H*H.mirror) :
    ∃ G : ℤ[X], (G = H ∨ G = -H) ∧ G.Monic ∧ G.coeff 0 = 1 ∧
      G.natDegree = A ∧ G.eval 1 = 0 ∧ G.sum (fun _ a => a^2) = 6 ∧
      (numerator A k)*(numerator A k).mirror = G*G.mirror := by
  have hd : H.natDegree = A := (mate_degree h).symm.trans (numerator_degree hk hA)
  have ht : H.natTrailingDegree = 0 :=
    (mate_trailing h).symm.trans (numerator_trailing hk hA)
  have he : H.leadingCoeff * H.coeff 0 = 1 := by
    have hh := congrArg Polynomial.leadingCoeff h
    simp only [leadingCoeff_mul, mirror_leadingCoeff] at hh
    rw [(numerator_monic hk hA).leadingCoeff,
      show (numerator A k).trailingCoeff = 1 from by
        rw [trailingCoeff, numerator_trailing hk hA, numerator_zero hk hA],
      one_mul, trailingCoeff, ht] at hh
    exact hh.symm
  have hv : H.eval 1 = 0 := by
    have hh := congrArg (fun p : ℤ[X] => p.eval 1) h
    simp only [eval_mul, mirror_eval_one, numerator_eval_one, zero_mul] at hh
    exact mul_self_eq_zero.mp hh.symm
  have hn : H.sum (fun _ a => a^2) = 6 :=
    (mate_sqsum h).symm.trans (numerator_sqsum hk hA)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' he with ⟨hl, h0⟩ | ⟨hl, h0⟩
  · exact ⟨H, Or.inl rfl, hl, h0, hd, hv, hn, h⟩
  · refine ⟨-H, Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Monic, leadingCoeff_neg, hl, neg_neg]
    · simp only [coeff_neg, h0, neg_neg]
    · simpa only [natDegree_neg] using hd
    · simp only [eval_neg, hv, neg_zero]
    · exact (mate_sqsum (mate_neg H)).trans hn
    · rw [mate_neg]
      exact h

theorem numerator_product {A j : ℕ} (hj : j ≤ A) :
    numerator A j * numerator A (A-j) =
      (X^A + 1 : ℤ[X])^2 + 4*X^A -
        C 2 * (X^A+1) * (X^j+X^(A-j)) := by
  have hx : (X : ℤ[X])^j * X^(A-j) = X^A := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  calc numerator A j * numerator A (A-j) =
      (X^A + 1 : ℤ[X])^2 + 4*(X^j*X^(A-j)) -
        C 2 * (X^A+1) * (X^j+X^(A-j)) := by
          simp only [numerator, C_ofNat]
          ring
    _ = _ := by rw [hx]

/-- Two normalized trinomial mates have middle exponents equal up to reflection. -/
theorem trinomial_mate {A j k : ℕ} (hj : 0 < j) (hjA : j < A)
    (hk : 0 < k) (hkA : k < A)
    (h : numerator A j * (numerator A j).mirror =
      numerator A k * (numerator A k).mirror) : j = k ∨ j = A-k := by
  rw [numerator_mirror hj hjA, numerator_mirror hk hkA,
    numerator_product hjA.le, numerator_product hkA.le] at h
  have hmul : (C 2 * (X^A+1) * (X^j+X^(A-j)) : ℤ[X]) =
      C 2 * (X^A+1) * (X^k+X^(A-k)) := by
    apply neg_injective
    exact add_left_cancel (show
      ((X^A+1)^2 + 4*X^A) + -(C 2 * (X^A+1) * (X^j+X^(A-j))) =
      ((X^A+1)^2 + 4*X^A) + -(C 2 * (X^A+1) * (X^k+X^(A-k))) from by
        simpa only [sub_eq_add_neg] using h)
  have hne : (C 2 * (X^A+1) : ℤ[X]) ≠ 0 := by
    apply mul_ne_zero
    · norm_num
    · intro hz
      have h0 := congrArg (fun p : ℤ[X] => p.coeff 0) hz
      have hA0 : A ≠ 0 := by omega
      simp [coeff_X_pow, Ne.symm hA0] at h0
  have heq : (X^j + X^(A-j) : ℤ[X]) = X^k + X^(A-k) :=
    mul_left_cancel₀ hne hmul
  have heq' : C (1 : ℤ) * X^j + C 1 * X^(A-j) =
      C 1 * X^k + C 1 * X^(A-k) := by simpa using heq
  rcases (binomial_eq_binomial (by norm_num : (1 : ℤ) ≠ 0)
      (by norm_num : (1 : ℤ) ≠ 0)).mp heq' with h | h | h
  · exact Or.inl h.1
  · exact Or.inr h.2.1
  · norm_num at h

end TaylorGalois.Schinzel

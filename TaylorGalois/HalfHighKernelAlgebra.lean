import TaylorGalois.WindowWeights
import TaylorGalois.WindowHighVal

/-!
# Finite signed factorial kernels

The arithmetic in this file is independent of the numerical certificates.
A list of integer coefficients describes a product of positive rational
ratios. Its valuation is the corresponding linear combination, and crossed
power bounds compose without division.
-/

namespace TaylorGalois.Primes.Bias.Ratio
open Nat

def one : Ratio := ⟨1,1,by decide,by decide⟩

def pow (x : Ratio) (k : ℕ) : Ratio :=
  ⟨x.a^k,x.b^k,Nat.pow_pos x.ha,Nat.pow_pos x.hb⟩

def signedPow (x : Ratio) (z : ℤ) : Ratio :=
  (x.pow z.toNat).prod (x.inv.pow (-z).toNat)

theorem v_one (p : ℕ) : v p one = 0 := by simp [v,one]

theorem v_pow (p : ℕ) (x : Ratio) (k : ℕ) : v p (x.pow k) = k*v p x := by
  simp only [v,pow,factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.cast_mul]
  ring

theorem v_signedPow (p : ℕ) (x : Ratio) (z : ℤ) :
    v p (x.signedPow z) = z*v p x := by
  rw [signedPow,v_prod,v_pow,v_pow,v_inv]
  have hz : (z.toNat:ℤ)-((-z).toNat:ℤ)=z := by omega
  calc
    _ = ((z.toNat:ℤ)-((-z).toNat:ℤ))*v p x := by ring
    _ = _ := by rw [hz]

/-- A crossed lower estimate, retaining both positive and negative bits. -/
def Budget (x : Ratio) (L U P : ℕ) : Prop := 2^L*x.b ≤ 2^U*x.a*P

theorem Budget.one : one.Budget 0 0 1 := by
  change 1 ≤ 1
  omega

theorem Budget.prod {x y : Ratio} {L U P L' U' P' : ℕ}
    (h : x.Budget L U P) (h' : y.Budget L' U' P') :
    (x.prod y).Budget (L+L') (U+U') (P*P') := by
  have hh := Nat.mul_le_mul h h'
  simpa only [Budget,Ratio.prod,pow_add,mul_mul_mul_comm,mul_assoc,mul_left_comm,mul_comm] using hh

theorem Budget.pow {x : Ratio} {L U P : ℕ} (h : x.Budget L U P) (k : ℕ) :
    (x.pow k).Budget (k*L) (k*U) (P^k) := by
  have hh := Nat.pow_le_pow_left h k
  simpa only [Budget,Ratio.pow,mul_pow,← pow_mul,mul_comm k L,mul_comm k U] using hh

theorem Budget.mono_cost {x : Ratio} {L U P P' : ℕ}
    (h : x.Budget L U P) (hP : P ≤ P') : x.Budget L U P' :=
  h.trans (Nat.mul_le_mul_left _ hP)

theorem budget_signedPow {x : Ratio} {L U P : ℕ}
    (hL : x.Budget L 0 P) (hU : x.inv.Budget 0 U P) (z : ℤ) :
    (x.signedPow z).Budget (z.toNat*L) ((-z).toNat*U) (P^z.natAbs) := by
  have h := (hL.pow z.toNat).prod (hU.pow (-z).toNat)
  have hz : z.toNat+(-z).toNat = z.natAbs := by omega
  simpa only [signedPow,mul_zero,zero_add,add_zero,← pow_add,hz] using h

end TaylorGalois.Primes.Bias.Ratio

namespace TaylorGalois.Primes.HalfHigh
open Nat Finset Bias

abbrev Weights := List (ℕ × ℤ)

def linear (w : Weights) (f : ℕ → ℤ) : ℤ :=
  (w.map (fun v => v.2*f v.1)).sum

def positive (w : Weights) : ℕ := (w.map (fun v => v.2.toNat)).sum
def negative (w : Weights) : ℕ := (w.map (fun v => (-v.2).toNat)).sum
def norm (w : Weights) : ℕ := (w.map (fun v => v.2.natAbs)).sum

def combine (f : ℕ → Ratio) (w : Weights) : Ratio :=
  w.foldr (fun v R => ((f v.1).signedPow v.2).prod R) Ratio.one

theorem combine_v (f : ℕ → Ratio) (w : Weights) (p : ℕ) :
    Ratio.v p (combine f w) = linear w (fun i => Ratio.v p (f i)) := by
  induction w with
  | nil => simp [combine,linear,Ratio.v_one]
  | cons v w ih =>
    simp only [combine,List.foldr_cons,Ratio.v_prod,Ratio.v_signedPow]
    change _ + Ratio.v p (combine f w) = _
    rw [ih]
    simp [linear]

theorem linear_le_positive (w : Weights) (f : ℕ → ℤ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : linear w f ≤ positive w := by
  induction w with
  | nil => simp [linear,positive]
  | cons v w ih =>
    have h : v.2*f v.1 ≤ (v.2.toNat:ℤ) := by
      by_cases hv : 0 ≤ v.2
      · have := mul_le_mul_of_nonneg_left (hf v.1).2 hv
        omega
      · have := mul_nonpos_of_nonpos_of_nonneg (by omega : v.2 ≤ 0) (hf v.1).1
        omega
    simpa [linear,positive] using add_le_add h ih

theorem negative_le_linear (w : Weights) (f : ℕ → ℤ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : -(negative w:ℤ) ≤ linear w f := by
  induction w with
  | nil => simp [linear,negative]
  | cons v w ih =>
    have h : -((-v.2).toNat:ℤ) ≤ v.2*f v.1 := by
      by_cases hv : 0 ≤ v.2
      · have := mul_nonneg hv (hf v.1).1
        omega
      · have := mul_le_mul_of_nonneg_left (hf v.1).2 (show 0 ≤ -v.2 by omega)
        have hz : ((-v.2).toNat:ℤ) = -v.2 := Int.toNat_of_nonneg (by omega)
        rw [hz]
        nlinarith
    change -(((-v.2).toNat+negative w:ℕ):ℤ) ≤ v.2*f v.1+linear w f
    rw [Nat.cast_add]
    linarith

theorem linear_bound (w : Weights) (f : ℕ → ℤ) {B : ℕ}
    (hf : ∀ i, -(B:ℤ) ≤ f i ∧ f i ≤ B) :
    -(norm w:ℤ)*B ≤ linear w f ∧ linear w f ≤ (norm w:ℤ)*B := by
  induction w with
  | nil => simp [linear,norm]
  | cons v w ih =>
    have h : -(v.2.natAbs:ℤ)*B ≤ v.2*f v.1 ∧
        v.2*f v.1 ≤ (v.2.natAbs:ℤ)*B := by
      have hf' : |f v.1| ≤ B := abs_le.mpr (hf v.1)
      have hh : |v.2*f v.1| ≤ (v.2.natAbs:ℤ)*B := by
        rw [abs_mul,← Int.abs_eq_natAbs]
        exact mul_le_mul_of_nonneg_left hf' (abs_nonneg v.2)
      simpa only [neg_mul] using abs_le.mp hh
    constructor
    · change -((v.2.natAbs+norm w:ℕ):ℤ)*B ≤ v.2*f v.1+linear w f
      rw [Nat.cast_add]
      nlinarith only [h.1,ih.1]
    · change v.2*f v.1+linear w f ≤ ((v.2.natAbs+norm w:ℕ):ℤ)*B
      rw [Nat.cast_add]
      nlinarith only [h.2,ih.2]

def lowerBits (w : Weights) (f : ℕ → ℕ) : ℕ :=
  (w.map (fun v => v.2.toNat*f v.1)).sum

def upperBits (w : Weights) (f : ℕ → ℕ) : ℕ :=
  (w.map (fun v => (-v.2).toNat*f v.1)).sum

theorem combine_budget (f : ℕ → Ratio) (w : Weights) (L U : ℕ → ℕ) (P : ℕ)
    (hL : ∀ i, (f i).Budget (L i) 0 P)
    (hU : ∀ i, (f i).inv.Budget 0 (U i) P) :
    (combine f w).Budget (lowerBits w L) (upperBits w U) (P^norm w) := by
  induction w with
  | nil => simpa [combine,lowerBits,upperBits,norm] using Ratio.Budget.one
  | cons v w ih =>
    have h := (Ratio.budget_signedPow (hL v.1) (hU v.1) v.2).prod ih
    simpa [combine,lowerBits,upperBits,norm,pow_add] using h

end TaylorGalois.Primes.HalfHigh

import TaylorGalois.HalfHighKernelRatios

/-! # Exact rational rates of the integer kernel certificates -/

namespace TaylorGalois.Primes.HalfHigh
open Nat

def positiveRate (w : Weights) : ℚ :=
  (w.map (fun v => (v.2.toNat:ℚ)/v.1)).sum

def negativeRate (w : Weights) : ℚ :=
  (w.map (fun v => ((-v.2).toNat:ℚ)/v.1)).sum

def envelopeRate (e : List (ℕ × ℕ)) : ℚ :=
  (e.map (fun v => (v.2:ℚ)/v.1)).sum

def coefficientRate (A : KernelData) : ℚ :=
  (1328/1000)*positiveRate A.chebyshev -
    (1331/1000)*negativeRate A.chebyshev - (160/100)*envelopeRate A.errors

theorem nat_div_rat_lower (N j : ℕ) (hj : 0 < j) :
    (N:ℚ)/j-1 ≤ (N/j:ℕ) := by
  have h : (N:ℚ) < (j:ℚ)*((N/j:ℕ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ N hj
  have hj' : (0:ℚ) < j := by exact_mod_cast hj
  have hh : (N:ℚ)/j ≤ (N/j:ℕ)+1 :=
    (div_le_iff₀ hj').mpr (by nlinarith)
  linarith

theorem nat_div_rat_upper (N j : ℕ) (hj : 0 < j) :
    (N/j:ℕ) ≤ (N:ℚ)/j := by
  apply (le_div_iff₀ (show (0:ℚ) < j by exact_mod_cast hj)).mpr
  exact_mod_cast Nat.div_mul_le_self N j

theorem low_floor_rate (N j : ℕ) (hj : 0 < j) :
    (1328/1000:ℚ)*((N:ℚ)/j) ≤ (1328*(N/j)/1000:ℕ)+3 := by
  have h₁ := nat_div_rat_lower N j hj
  have h₂ := nat_div_rat_lower (1328*(N/j)) 1000 (by decide)
  push_cast at h₂
  norm_num at h₂
  nlinarith only [h₁,h₂]

theorem upper_floor_rate (a N j : ℕ) (hj : 0 < j) :
    (a*(N/j)/1000:ℕ) ≤ ((a:ℚ)/1000)*((N:ℚ)/j) := by
  have h₁ := nat_div_rat_upper N j hj
  have h₂ := nat_div_rat_upper (a*(N/j)) 1000 (by decide)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℚ) ≤ a/1000 by positivity)
  push_cast at h₂
  nlinarith only [h₂,h₃]

theorem lowerBits_rate (w : Weights) (N : ℕ) (hw : ∀ v ∈ w, 0 < v.1) :
    (1328/1000:ℚ)*N*positiveRate w ≤
      (lowerBits w (fun j => 1328*(N/j)/1000):ℚ)+3*positive w := by
  induction w with
  | nil => simp [positiveRate,lowerBits,positive]
  | cons v w ih =>
    have hh := mul_le_mul_of_nonneg_left (low_floor_rate N v.1 (hw v (by simp)))
      (Nat.cast_nonneg (α:=ℚ) v.2.toNat)
    have ht := ih (fun u hu => hw u (by simp [hu]))
    calc
      _ = (v.2.toNat:ℚ)*((1328/1000:ℚ)*((N:ℚ)/v.1)) +
          (1328/1000:ℚ)*N*positiveRate w := by
        simp only [positiveRate,List.map_cons,List.sum_cons]
        ring
      _ ≤ (v.2.toNat:ℚ)*((1328*(N/v.1)/1000:ℕ)+3) +
          ((lowerBits w (fun j => 1328*(N/j)/1000):ℚ)+3*positive w) :=
        add_le_add hh ht
      _ = _ := by
        simp only [lowerBits,positive,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul]
        ring

theorem upperBits_rate (w : Weights) (N : ℕ) (hw : ∀ v ∈ w, 0 < v.1) :
    (upperBits w (fun j => 1331*(N/j)/1000):ℚ) ≤
      (1331/1000:ℚ)*N*negativeRate w := by
  induction w with
  | nil => simp [negativeRate,upperBits]
  | cons v w ih =>
    have hh := mul_le_mul_of_nonneg_left (upper_floor_rate 1331 N v.1 (hw v (by simp)))
      (Nat.cast_nonneg (α:=ℚ) (-v.2).toNat)
    have ht := ih (fun u hu => hw u (by simp [hu]))
    calc
      _ = ((-v.2).toNat:ℚ)*(1331*(N/v.1)/1000:ℕ) +
          (upperBits w (fun j => 1331*(N/j)/1000):ℚ) := by
        simp only [upperBits,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul]
      _ ≤ ((-v.2).toNat:ℚ)*((1331/1000:ℚ)*((N:ℚ)/v.1)) +
          (1331/1000:ℚ)*N*negativeRate w := add_le_add hh ht
      _ = _ := by
        simp only [negativeRate,List.map_cons,List.sum_cons]
        ring

theorem positive_le_norm (w : Weights) : positive w ≤ norm w := by
  induction w with
  | nil => simp [positive,norm]
  | cons v w ih =>
    change v.2.toNat+positive w ≤ v.2.natAbs+norm w
    have hv : v.2.toNat ≤ v.2.natAbs := by omega
    omega

end TaylorGalois.Primes.HalfHigh

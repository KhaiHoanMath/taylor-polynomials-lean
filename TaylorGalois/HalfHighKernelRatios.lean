import TaylorGalois.HalfHighKernelCertificate
import TaylorGalois.HalfHighChebyshevVal

/-! # The rational products represented by the finite kernels -/

namespace TaylorGalois.Primes.HalfHigh
open Nat Finset Bias

def chiSign (d : ℕ) (s : Bool) (p : ℕ) : ℤ :=
  if s then chi d p else -chi d p

def charRatio (d : ℕ) (s : Bool) (N j : ℕ) : Ratio :=
  if s then base d (N/j) else (base d (N/j)).inv

def kernelRatio (A : KernelData) (s : Bool) (N : ℕ) : Ratio :=
  (combine (fun j => cheb (N/j)) A.chebyshev).prod
    (combine (charRatio A.modulus s N) A.character)

def kernelNorm (A : KernelData) : ℕ := norm A.chebyshev + norm A.character
def lowExponent (A : KernelData) (N : ℕ) : ℕ :=
  lowerBits A.chebyshev (fun j => 1328*(N/j)/1000)
def highExponent (A : KernelData) (N : ℕ) : ℕ :=
  upperBits A.chebyshev (fun j => 1331*(N/j)/1000)

theorem linear_mul (w : Weights) (f : ℕ → ℤ) (a : ℤ) :
    linear w (fun j => a*f j) = a*linear w f := by
  induction w with
  | nil => simp [linear]
  | cons v w ih =>
    change v.2*(a*f v.1)+linear w (fun j => a*f j) = a*(v.2*f v.1+linear w f)
    rw [ih]
    ring

theorem charRatio_v_large {d p N : ℕ} (hd : d = 3 ∨ d = 4) (hp : p.Prime)
    (hN : N < p^2) (s : Bool) (j : ℕ) :
    Ratio.v p (charRatio d s N j) = chiSign d s p * pulse d (N/p/j) := by
  have h : Ratio.v p (base d (N/j)) = chi d p*pulse d (N/p/j) := by
    rw [swap_div N p j]
    exact delta_single hd hp ((Nat.div_le_self N j).trans_lt hN)
  cases s <;> simp [charRatio,chiSign,Ratio.v_inv,h]

theorem kernelRatio_v_large {A : KernelData} {p N : ℕ}
    (hd : A.modulus = 3 ∨ A.modulus = 4) (hp : p.Prime)
    (hN : N < p^2) (s : Bool) :
    Ratio.v p (kernelRatio A s N) = chebKernel A.chebyshev (N/p) +
      chiSign A.modulus s p*charKernel A.modulus A.character (N/p) := by
  rw [kernelRatio,Ratio.v_prod,combine_v,combine_v]
  have hC : (fun j => Ratio.v p (cheb (N/j))) =
      (fun j => High.slope (N/p/j)) := by
    funext j
    rw [cheb_v_large hp ((Nat.div_le_self N j).trans_lt hN),swap_div N j p]
  have hD : (fun j => Ratio.v p (charRatio A.modulus s N j)) =
      (fun j => chiSign A.modulus s p*pulse A.modulus (N/p/j)) := by
    funext j
    exact charRatio_v_large hd hp hN s j
  rw [hC,hD,linear_mul]
  rfl

theorem kernelRatio_v_bound {A : KernelData} {p : ℕ}
    (hd : A.modulus = 3 ∨ A.modulus = 4) (hp : p.Prime) (s : Bool) (N : ℕ) :
    Ratio.v p (kernelRatio A s N) ≤ (kernelNorm A:ℤ)*log p N := by
  rw [kernelRatio,Ratio.v_prod,combine_v,combine_v]
  have hC := (linear_bound A.chebyshev (fun j => Ratio.v p (cheb (N/j)))
    (B := log p N) (fun j => by
      have h := cheb_v_bound hp (N/j)
      have hlog := log_mono_right (b:=p) (Nat.div_le_self N j)
      constructor <;> omega)).2
  have hD := (linear_bound A.character (fun j => Ratio.v p (charRatio A.modulus s N j))
    (B := log p N) (fun j => by
      have h := delta_bound hd hp (N/j)
      have hlog := log_mono_right (b:=p) (Nat.div_le_self N j)
      have hv : Ratio.v p (base A.modulus (N/j)) = delta A.modulus p (N/j) := rfl
      cases s <;> simp only [charRatio,Bool.false_eq_true,↓reduceIte,Ratio.v_inv,hv] <;>
        constructor <;> omega)).2
  unfold kernelNorm
  push_cast
  nlinarith only [hC,hD]

theorem charRatio_close {d N : ℕ} (hd : d = 3 ∨ d = 4) (s : Bool) (j : ℕ) :
    (charRatio d s N j).Close (N+1) := by
  have h := base_close hd (Nat.div_le_self N j)
  cases s
  · exact h.inv
  · exact h

theorem kernelRatio_budget (A : KernelData)
    (hd : A.modulus = 3 ∨ A.modulus = 4) (s : Bool) (N : ℕ) :
    (kernelRatio A s N).Budget (lowExponent A N) (highExponent A N)
      ((N+1)^(10*kernelNorm A)) := by
  let P := (N+1)^10
  have hC₁ (j : ℕ) : (cheb (N/j)).Budget (1328*(N/j)/1000) 0 P := by
    have h := (cheb_lower_tight (N/j)).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (show N/j+1 ≤ N+1 from Nat.add_le_add_right (Nat.div_le_self N j) 1) 10))
    simpa only [Ratio.Budget,pow_zero,one_mul,mul_comm] using h
  have hC₂ (j : ℕ) : (cheb (N/j)).inv.Budget 0 (1331*(N/j)/1000) P := by
    have h := (cheb_upper_tight (N/j)).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (show N/j+1 ≤ N+1 from Nat.add_le_add_right (Nat.div_le_self N j) 1) 10)))
    simpa only [Ratio.Budget,Ratio.inv,pow_zero,one_mul,mul_comm,mul_left_comm,mul_assoc] using h
  have hP : N+1 ≤ P := Nat.le_self_pow (by decide) (N+1)
  have hD₁ (j : ℕ) : (charRatio A.modulus s N j).Budget 0 0 P := by
    have h := (charRatio_close hd s j).2.trans (Nat.mul_le_mul_left _ hP)
    simpa only [Ratio.Budget,pow_zero,one_mul] using h
  have hD₂ (j : ℕ) : (charRatio A.modulus s N j).inv.Budget 0 0 P := by
    have h := (charRatio_close hd s j).1.trans (Nat.mul_le_mul_left _ hP)
    simpa only [Ratio.Budget,Ratio.inv,pow_zero,one_mul] using h
  have h := (combine_budget _ A.chebyshev _ _ P hC₁ hC₂).prod
    (combine_budget _ A.character (fun _ => 0) (fun _ => 0) P hD₁ hD₂)
  simpa [kernelRatio,lowExponent,highExponent,kernelNorm,lowerBits,upperBits,P,
    ← pow_add,← pow_mul,mul_add] using h

end TaylorGalois.Primes.HalfHigh

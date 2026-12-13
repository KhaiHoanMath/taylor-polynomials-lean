import TaylorGalois.TailTrinomialInertia

/-! # Integral derivative identities at the coefficient prime three -/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

theorem positive_trinomial_aeval_derivative {R : Type*} [CommRing R]
    (α : R) {N k n : ℕ} (hn : k ≤ n) :
    aeval α (derivative (X^(n+1)+C (N:ℤ)*X^(n+1-k)-C (N+1:ℤ))) =
      (n+1:R)*α^n+(N:R)*(n+1-k:ℕ)*α^(n-k) := by
  simp only [derivative_sub,derivative_add,derivative_C_mul,derivative_X_pow,
    derivative_C,map_sub,map_add,map_mul,map_pow,map_zero,aeval_C,aeval_X,sub_zero,
    Nat.add_sub_cancel,Int.cast_natCast]
  rw [show n+1-k-1=n-k by omega]
  push_cast
  ring

theorem positive_trinomial_aeval_derivative_three {R : Type*} [CommRing R]
    (α : R) {N k n : ℕ} (hn : k ≤ n) (hN : 3 ∣ N) (hA : 3 ∣ n+1) :
    aeval α (derivative (X^(n+1)+C (N:ℤ)*X^(n+1-k)-C (N+1:ℤ))) =
      (3:R)*(α^(n-k)*((((n+1)/3:ℕ):R)*α^k+((N/3:ℕ):R)*(n+1-k:ℕ))) := by
  have ha : (((n+1)/3:ℕ):R)*3=(n+1:R) := by
    have h := congrArg (fun j : ℕ => (j:R)) (Nat.div_mul_cancel hA)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using h
  have hb : ((N/3:ℕ):R)*3=(N:R) := by
    have h := congrArg (fun j : ℕ => (j:R)) (Nat.div_mul_cancel hN)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using h
  have he : α^n=α^(n-k)*α^k := by rw [←pow_add,Nat.sub_add_cancel hn]
  rw [positive_trinomial_aeval_derivative α hn,he,←ha,←hb]
  ring

end TaylorGalois.Tail

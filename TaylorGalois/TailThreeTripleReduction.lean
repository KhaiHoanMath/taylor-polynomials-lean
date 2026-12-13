import TaylorGalois.TailPrimeReduction

/-!
# The triple fiber at minus one when the change index has 3-adic order one
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open Polynomial

theorem rootMultiplicity_pow_eq {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0)
    (x : F) (r : ℕ) : (f^r).rootMultiplicity x = r*f.rootMultiplicity x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hf) hf),ih]
    ring

theorem positive_two_mod_three_triple {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h3k : 3 ∣ k) (h9k : ¬9 ∣ k) (hn : k ≤ n)
    (F : Type*) [Field F] [CharP F 3] :
    ((integral 2 k n).reverse.map (algebraMap ℤ F)).rootMultiplicity (-1) = 3 := by
  obtain ⟨t,ht⟩ := h3k
  have hte : Even t := by
    rw [Nat.even_iff] at hke ⊢
    omega
  have h3t : ¬3 ∣ t := by
    rintro ⟨a,ha⟩
    apply h9k
    exact ⟨a,by omega⟩
  have hs : (X^t-1 : F[X]).Separable := by
    simpa only [C_1] using (separable_X_pow_sub_C' 3 t (1 : F) h3t one_ne_zero)
  have hr : (X^t-1 : F[X]).IsRoot (-1) := by simp [IsRoot.def,hte.neg_one_pow]
  have hmult : (X^t-1 : F[X]).rootMultiplicity (-1) = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hs (-1))
      ((rootMultiplicity_pos hs.ne_zero).mpr hr)
  have hpow : (X^k-1 : F[X]) = (X^t-1)^3 := by
    rw [ht,Nat.mul_comm 3 t,pow_mul]
    simpa only [one_pow] using (sub_pow_char (X^t : F[X]) 1).symm
  have hmult3 : (X^k-1 : F[X]).rootMultiplicity (-1) = 3 := by
    rw [hpow,rootMultiplicity_pow_eq hs.ne_zero,hmult,mul_one]
  let q := (integral 2 k n).reverse.map (algebraMap ℤ F)
  have hq : q ≠ 0 := map_monic_ne_zero (integral_reverse_monic 2 hk hn)
  have htwo : (2 : F) ≠ 0 := (CharP.cast_eq_zero_iff F 3 2).not.mpr (by decide)
  have hlin : ¬(X-1 : F[X]).IsRoot (-1) := by
    intro h
    have he : (-1 : F)-1 = 0 := by simpa only [IsRoot.def,eval_sub,eval_X,eval_one] using h
    exact htwo (by linear_combination -he)
  have hpowroot : ¬(X^(n+1-k) : F[X]).IsRoot (-1) := by simp [IsRoot.def]
  have hXk : (X^k-1 : F[X]) ≠ 0 := by rw [hpow]; exact pow_ne_zero _ hs.ne_zero
  have he := congrArg (fun f : F[X] => f.rootMultiplicity (-1)) (positive_two_mod_three hn F)
  rw [rootMultiplicity_mul (mul_ne_zero hq (by simpa using X_sub_C_ne_zero (1 : F))),
    rootMultiplicity_eq_zero hlin,add_zero,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hXk),
    rootMultiplicity_eq_zero hpowroot,zero_add,hmult3] at he
  exact he

end TaylorGalois.Tail

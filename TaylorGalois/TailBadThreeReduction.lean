import TaylorGalois.TailThreeTripleReduction
import Mathlib.FieldTheory.Finite.Basic

/-! # The exceptional reduction fiber at the coefficient prime three -/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open Polynomial

theorem positive_mod_three_of_dvd {N k n : ℕ} (hN : 3 ∣ N) (hn : k ≤ n)
    (F : Type*) [Field F] [CharP F 3] :
    ((integral N k n).reverse.map (algebraMap ℤ F))*(X-1) = X^(n+1)-1 := by
  have h := congrArg (Polynomial.map (algebraMap ℤ F)) (integral_reverse_trinomial N hn)
  have hz : (N : F[X]) = 0 := (CharP.cast_eq_zero_iff F[X] 3 N).mpr hN
  simpa [hz] using h

theorem positive_bad_three_rootMultiplicity_one {N k n : ℕ} (hN : 3 ∣ N)
    (hk : 0 < k) (hn : k ≤ n) (h3 : 3 ∣ n+1) (h9 : ¬9 ∣ n+1)
    (F : Type*) [Field F] [CharP F 3] :
    ((integral N k n).reverse.map (algebraMap ℤ F)).rootMultiplicity 1 = 2 := by
  obtain ⟨t,ht⟩ := h3
  have h3t : ¬3 ∣ t := by
    rintro ⟨a,ha⟩
    exact h9 ⟨a,by omega⟩
  have hs : (X^t-1 : F[X]).Separable := by
    simpa only [C_1] using separable_X_pow_sub_C' 3 t (1:F) h3t one_ne_zero
  have hm : (X^t-1 : F[X]).rootMultiplicity 1 = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hs 1)
      ((rootMultiplicity_pos hs.ne_zero).mpr (by simp [IsRoot.def]))
  have he : (X^(n+1)-1 : F[X]) = (X^t-1)^3 := by
    rw [ht,Nat.mul_comm 3 t,pow_mul]
    simpa only [one_pow] using (sub_pow_char (X^t:F[X]) 1).symm
  have hmult : (X^(n+1)-1 : F[X]).rootMultiplicity 1 = 3 := by
    rw [he,rootMultiplicity_pow_eq hs.ne_zero,hm,mul_one]
  have hq := map_monic_ne_zero (integral_reverse_monic N hk hn) (f := algebraMap ℤ F)
  have h := congrArg (fun q : F[X] => q.rootMultiplicity 1) (positive_mod_three_of_dvd hN hn F)
  rw [rootMultiplicity_mul (mul_ne_zero hq (by simpa using X_sub_C_ne_zero (1:F))),
    hmult] at h
  rw [show (X-1:F[X]) = X-C (1:F) by simp, rootMultiplicity_X_sub_C_self] at h
  omega

theorem natCast_cube_char_three (F : Type*) [Field F] [CharP F 3] (a : ℕ) :
    (a:F)^3 = a := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := congrArg (ZMod.castHom (dvd_refl 3) F) (ZMod.pow_card (a:ZMod 3))
  simpa only [map_pow,map_natCast] using h

theorem bad_three_residue_eq_one {F : Type*} [Field F] [CharP F 3]
    {A k a b : ℕ} (hA : Odd A) (hc : A.Coprime k) {x : F}
    (hx : x^A=1) (ha : (a:F)≠0) (he : (a:F)*x^k+b=0) : x=1 := by
  have hx0 : x≠0 := by intro h; subst x; simp_all [hA.pos.ne']
  have he' : (a:F)*x^k = -(b:F) := eq_neg_of_add_eq_zero_left he
  have hy : (x^k)^3 = x^k := by
    apply mul_left_cancel₀ ha
    calc
      (a:F)*(x^k)^3 = ((a:F)*x^k)^3 := by rw [mul_pow,natCast_cube_char_three]
      _ = (-(b:F))^3 := congrArg (fun z : F => z^3) he'
      _ = -(b:F) := by rw [neg_pow, natCast_cube_char_three]; norm_num
      _ = (a:F)*x^k := he'.symm
  have htwo : (x^k)^2=1 := by
    apply mul_right_cancel₀ (pow_ne_zero k hx0)
    simpa only [←pow_succ,one_mul] using hy
  have hpow : x^(2*k)=1 := by rw [Nat.mul_comm 2 k,pow_mul]; exact htwo
  apply orderOf_eq_one_iff.mp
  apply Nat.dvd_one.mp
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_of_pow_eq_one hpow)
  simpa only [(hA.coprime_two_right.mul_right hc).gcd_eq_one] using hd

theorem bad_three_bracket {F : Type*} [Field F] [CharP F 3]
    {A k N : ℕ} (hA : Odd A) (hc : A.Coprime k) (hk : k ≤ A)
    (h3A : 3 ∣ A) (h3N : 3 ∣ N) (h9N : ¬9 ∣ N) {x : F}
    (hx : x^A=1)
    (he : ((A/3:ℕ):F)*x^k+((N/3:ℕ):F)*(A-k:ℕ)=0) : ¬9 ∣ A ∧ x=1 := by
  have hAm : A.Coprime (A-k) := (Nat.coprime_self_sub_right hk).mpr hc
  have hm : ¬3 ∣ A-k := by
    intro hm
    have hd := Nat.dvd_gcd h3A hm
    rw [hAm.gcd_eq_one] at hd
    norm_num at hd
  have hN : ¬3 ∣ N/3 := by
    rintro ⟨t,ht⟩
    apply h9N
    refine ⟨t,?_⟩
    have hmul := Nat.div_mul_cancel h3N
    omega
  have hb : (((N/3:ℕ):F)*(A-k:ℕ))≠0 := mul_ne_zero
    ((CharP.cast_eq_zero_iff F 3 (N/3)).not.mpr hN)
    ((CharP.cast_eq_zero_iff F 3 (A-k)).not.mpr hm)
  have ha : ((A/3:ℕ):F)≠0 := by
    intro ha
    rw [ha,zero_mul,zero_add] at he
    exact hb he
  have h9 : ¬9 ∣ A := by
    rintro ⟨t,ht⟩
    apply ha
    apply (CharP.cast_eq_zero_iff F 3 (A/3)).mpr
    exact ⟨t,by omega⟩
  exact ⟨h9,bad_three_residue_eq_one (b := N/3*(A-k)) hA hc hx ha
    (by simpa only [Nat.cast_mul] using he)⟩

end TaylorGalois.Tail

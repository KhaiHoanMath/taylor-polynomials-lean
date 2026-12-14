import TaylorGalois.HalfHighKernelRatios
import TaylorGalois.SekiPrimorial

/-! # From finite kernels to products of primes in the upper window -/

namespace TaylorGalois.Primes.HalfHigh
open Nat Finset Bias
open scoped Classical

def errorProduct (e : List (ℕ × ℕ)) (N : ℕ) : ℕ :=
  (e.map (fun v => (primorial (N/v.1))^v.2)).prod

def errorBits (e : List (ℕ × ℕ)) (N : ℕ) : ℕ :=
  (e.map (fun v => v.2*(160*(N/v.1)/100))).sum

theorem errorProduct_pos (e : List (ℕ × ℕ)) (N : ℕ) : 0 < errorProduct e N := by
  induction e with
  | nil => simp [errorProduct]
  | cons v e ih =>
    exact Nat.mul_pos (Nat.pow_pos (primorial_pos _)) ih

theorem errorProduct_val {p : ℕ} (hp : p.Prime) (e : List (ℕ × ℕ)) (N : ℕ)
    (he : ∀ v ∈ e, 0 < v.1) :
    envelope e (N/p) ≤ (errorProduct e N).factorization p := by
  induction e with
  | nil => simp [envelope,errorProduct]
  | cons v e ih =>
    have hj : 0 < v.1 := he v (by simp)
    have htail : ∀ u ∈ e, 0 < u.1 := fun u hu => he u (by simp [hu])
    have h := ih htail
    have hhead : (if v.1 ≤ N/p then v.2 else 0) ≤
        v.2*(primorial (N/v.1)).factorization p := by
      split
      · rename_i hv
        have hpn : p ≤ N/v.1 := by
          rw [Nat.le_div_iff_mul_le hj,Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hp.pos).mp hv
        have hd := hp.dvd_primorial_iff.mpr hpn
        have hh := hp.factorization_pos_of_dvd (primorial_ne_zero _) hd
        exact Nat.le_mul_of_pos_right _ hh
      · exact Nat.zero_le _
    change _ ≤ ((primorial (N/v.1))^v.2*errorProduct e N).factorization p
    rw [factorization_mul (pow_ne_zero _ (primorial_ne_zero _)) (errorProduct_pos e N).ne',
      Finsupp.add_apply,factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact Nat.add_le_add hhead h

theorem errorProduct_le (e : List (ℕ × ℕ)) (N : ℕ)
    (he : ∀ v ∈ e, 2^60 ≤ N/v.1) : errorProduct e N ≤ 2^(errorBits e N) := by
  induction e with
  | nil => simp [errorProduct,errorBits]
  | cons v e ih =>
    have h := Nat.pow_le_pow_left (primorial_refined (he v (by simp))) v.2
    have htail := ih (fun u hu => he u (by simp [hu]))
    simpa only [errorProduct,errorBits,List.map_cons,List.prod_cons,List.sum_cons,
      pow_add,← pow_mul,Nat.mul_comm (160*(N/v.1)/100) v.2] using Nat.mul_le_mul h htail

def targetPrimes (A : KernelData) (s : Bool) (N : ℕ) : Finset ℕ :=
  (Nat.primesLE N).filter fun p => N/p = 3 ∧ (A.classed = true → chiSign A.modulus s p = 1)

def targetProduct (A : KernelData) (s : Bool) (N : ℕ) : ℕ :=
  ∏ p ∈ targetPrimes A s N,p

theorem targetProduct_pos (A : KernelData) (s : Bool) (N : ℕ) :
    0 < targetProduct A s N :=
  prod_pos fun _p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos

theorem targetProduct_val (A : KernelData) (s : Bool) (N p : ℕ) :
    (targetProduct A s N).factorization p = if p ∈ targetPrimes A s N then 1 else 0 := by
  rw [targetProduct,targetPrimes,factorization_prod_apply (fun q hq =>
    (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2.ne_zero)]
  trans ∑ q ∈ targetPrimes A s N, if p = q then 1 else 0
  · apply sum_congr rfl
    intro q hq
    rw [(Nat.mem_primesLE.mp (mem_filter.mp hq).1).2.factorization,Finsupp.single_apply]
    simp [eq_comm]
  simp [targetPrimes]

theorem chiSign_cases {d p : ℕ} (hd : d = 3 ∨ d = 4) (hp : p.Prime)
    (hbig : 4 < p) (s : Bool) : chiSign d s p = 1 ∨ chiSign d s p = -1 := by
  have hthree : p%3 ≠ 0 := by
    intro h
    have hdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hp).mp hdiv with h|h <;> omega
  have hodd := hp.eq_two_or_odd
  have htwo : p%2 = 1 := by rcases hodd with h|h; omega; exact h
  rcases hd with rfl|rfl <;> cases s <;> unfold chiSign chi <;>
    simp only [Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> omega

theorem kernelRatio_val_cover {A : KernelData}
    (hd : A.modulus = 3 ∨ A.modulus = 4) (hA : ∀ t, A.GoodAt t)
    {N : ℕ} (hN : 16 ≤ N) (s : Bool) {p : ℕ} (hp : p.Prime)
    (he : ∀ v ∈ A.errors, 0 < v.1) :
    Ratio.v p (kernelRatio A s N) ≤
      (A.denominator:ℤ)*(targetProduct A s N).factorization p +
        (errorProduct A.errors N).factorization p +
          ((Bias.small N)^(kernelNorm A)).factorization p := by
  by_cases hs : p ≤ N.sqrt
  · have h := kernelRatio_v_bound hd hp s N
    have hv := Bias.small_val hp hs
    have hmul := Nat.mul_le_mul_left (kernelNorm A) hv
    rw [factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    have hlog : (log p N:ℤ) ≤ (Bias.small N).factorization p := by omega
    have hh := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℤ) (kernelNorm A))
    have ht : 0 ≤ (A.denominator:ℤ)*(targetProduct A s N).factorization p := by positivity
    push_cast
    omega
  have hsq : N < p^2 := Nat.sqrt_lt'.mp (by omega)
  have h4 : 4 ≤ N.sqrt := Nat.le_sqrt'.mpr hN
  have hsign := chiSign_cases hd hp (by omega) s
  have h := hA (N/p)
  have henv := errorProduct_val hp A.errors N he
  have henv' : (envelope A.errors (N/p):ℤ) ≤ (errorProduct A.errors N).factorization p := by
    exact_mod_cast henv
  rw [kernelRatio_v_large hd hp hsq s,targetProduct_val]
  unfold KernelData.GoodAt at h
  by_cases ht : N/p = 3
  · have hpn : p ≤ N := by
      simpa only [one_mul] using
        (Nat.le_div_iff_mul_le hp.pos).mp (show 1 ≤ N/p by omega)
    rw [ht] at henv' ⊢
    cases hc : A.classed
    · have hm : p ∈ targetPrimes A s N :=
        mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn,hp⟩,ht,by simp [hc]⟩
      simp [ht,hc] at h
      rw [if_pos hm]
      rcases hsign with hh|hh <;> rw [hh] <;> push_cast <;> nlinarith only [h.1,h.2,henv',
        Nat.cast_nonneg (α:=ℤ) (((Bias.small N)^(kernelNorm A)).factorization p)]
    · rcases hsign with hh|hh
      · have hm : p ∈ targetPrimes A s N :=
          mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn,hp⟩,ht,fun _ => hh⟩
        simp [ht,hc] at h
        rw [hh,if_pos hm]
        norm_num only [Nat.cast_one,mul_one,one_mul]
        nlinarith only [h.1,henv',Nat.cast_nonneg (α:=ℤ)
          (((Bias.small N)^(kernelNorm A)).factorization p)]
      · have hm : p ∉ targetPrimes A s N := by
          intro hm
          have hh' := (mem_filter.mp hm).2.2 hc
          omega
        simp [ht,hc] at h
        rw [hh,if_neg hm]
        nlinarith only [h.2,henv',Nat.cast_nonneg (α:=ℤ)
          (((Bias.small N)^(kernelNorm A)).factorization p)]
  · have hm : p ∉ targetPrimes A s N := fun hm => ht (mem_filter.mp hm).2.1
    simp only [ht,false_and,↓reduceIte,zero_add] at h
    rw [if_neg hm]
    rcases hsign with hh|hh <;> rw [hh] <;>
      nlinarith only [h.1,h.2,henv',Nat.cast_nonneg (α:=ℤ)
        (((Bias.small N)^(kernelNorm A)).factorization p)]

theorem kernelRatio_cover {A : KernelData}
    (hd : A.modulus = 3 ∨ A.modulus = 4) (hA : ∀ t, A.GoodAt t)
    {N : ℕ} (hN : 16 ≤ N) (s : Bool) (he : ∀ v ∈ A.errors, 0 < v.1) :
    (kernelRatio A s N).a ≤ (kernelRatio A s N).b *
      (targetProduct A s N)^A.denominator * errorProduct A.errors N *
        (Bias.small N)^(kernelNorm A) := by
  let R := kernelRatio A s N
  have hP := targetProduct_pos A s N
  have hE := errorProduct_pos A.errors N
  have hS := Nat.pow_pos (Bias.small_pos N) (n:=kernelNorm A)
  have h₁ := Nat.mul_pos R.hb (Nat.pow_pos hP (n:=A.denominator))
  have h₂ := Nat.mul_pos h₁ hE
  apply Nat.le_of_dvd (Nat.mul_pos h₂ hS)
  rw [← Nat.factorization_prime_le_iff_dvd R.ha.ne' (Nat.mul_pos h₂ hS).ne']
  intro p hp
  have h := kernelRatio_val_cover hd hA hN s hp he
  rw [factorization_mul h₂.ne' hS.ne',factorization_mul h₁.ne' hE.ne',
    factorization_mul R.hb.ne' (Nat.pow_pos hP (n:=A.denominator)).ne',
    factorization_pow,Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
    Finsupp.smul_apply,smul_eq_mul]
  unfold Ratio.v at h
  change R.a.factorization p ≤ _
  change (R.a.factorization p:ℤ)-R.b.factorization p ≤ _ at h
  omega

end TaylorGalois.Primes.HalfHigh

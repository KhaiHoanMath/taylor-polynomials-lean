import TaylorGalois.FactorialMittagExceptional
import TaylorGalois.FactorialTwoThreePowers

/-! # The large prime part of three consecutive integers -/

namespace TaylorGalois.Mittag
open Nat

set_option maxHeartbeats 800000

theorem sixPart_mul (a b : ℕ) : sixPart (a*b)=sixPart a*sixPart b := by
  simp only [sixPart,Nat.ordCompl_mul]

theorem two_mul_oddPart_pair_gt {N : ℕ} (hN : 3 ≤ N) :
    N < 2*oddPart (N.descFactorial 2) := by
  obtain ⟨a,rfl⟩ : ∃ a, N=a+1 := ⟨N-1,by omega⟩
  have he : (a+1).descFactorial 2=a*(a+1) := by
    rw [show 2=1+1 by decide,Nat.succ_descFactorial_succ,Nat.descFactorial_one]
    ring
  rw [he]
  have ha : 0 < a := by omega
  have hpos : 0 < oddPart (a*(a+1)) := oddPart_pos (by positivity)
  by_cases ha : 2 ∣ a
  · have hd : a+1 ∣ oddPart (a*(a+1)) :=
      Nat.dvd_ordCompl_of_dvd_not_dvd (dvd_mul_left _ _) (by omega)
    have H := Nat.le_of_dvd hpos hd
    omega
  · have hd : a ∣ oddPart (a*(a+1)) :=
      Nat.dvd_ordCompl_of_dvd_not_dvd (dvd_mul_right _ _) ha
    have H := Nat.le_of_dvd hpos hd
    omega

private theorem three_two_powers {a b : ℕ} (h : 3^b+1=2^a) : 2^a ≤ 4 := by
  by_contra! h4
  have ha : 3 ≤ a := by
    by_contra! ha
    interval_cases a <;> norm_num at h4
  have hd : 8 ∣ 2^a := by
    change 2^3 ∣ 2^a
    exact pow_dvd_pow 2 ha
  have hm : (3^b+1)%8=0 := by omega
  rcases Nat.even_or_odd b with ⟨c,hc⟩ | ⟨c,hc⟩
  · rw [hc,←two_mul c,pow_mul] at hm
    norm_num [Nat.add_mod,Nat.pow_mod] at hm
  · rw [hc,pow_add,pow_mul] at hm
    norm_num [Nat.add_mod,Nat.mul_mod,Nat.pow_mod] at hm

theorem adjacent_parts_one {v w : ℕ} (hv3 : ¬3 ∣ v) (hw2 : ¬2 ∣ w)
    (hv : sixPart v=1) (hw : sixPart w=1)
    (hadj : v+1=w ∨ w+1=v) : v ≤ 8 := by
  have hv3' : ¬3 ∣ oddPart v := fun h => hv3 (h.trans (Nat.ordCompl_dvd v 2))
  have he3 : ordCompl[3] (oddPart v)=oddPart v :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_three).mpr (Or.inr hv3')
  have hvodd : oddPart v=1 := by
    change ordCompl[3] (oddPart v)=1 at hv
    rwa [he3] at hv
  have hvpow : v=2^(v.factorization 2) := by
    have he := Nat.ordProj_mul_ordCompl_eq_self v 2
    change 2^(v.factorization 2)*oddPart v=v at he
    simpa only [hvodd,mul_one] using he.symm
  have hwodd : oddPart w=w :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr hw2)
  have hw3 : ordCompl[3] w=1 := by
    change ordCompl[3] (oddPart w)=1 at hw
    rwa [hwodd] at hw
  have hwpow : w=3^(w.factorization 3) := by
    have he := Nat.ordProj_mul_ordCompl_eq_self w 3
    simpa only [hw3,mul_one] using he.symm
  rcases hadj with h | h
  · have H := consecutive_two_three_powers (hvpow ▸ hwpow ▸ h)
    rwa [←hvpow] at H
  · have H := three_two_powers (hwpow ▸ hvpow ▸ h)
    rw [←hvpow] at H
    omega

private theorem small_product_impossible {a t v w : ℕ} (ha : 48 ≤ a)
    (ht : a ≤ 2*t) (hv : a ≤ v) (_hw : a ≤ w)
    (hv3 : ¬3 ∣ v) (hw2 : ¬2 ∣ w) (hadj : v+1=w ∨ w+1=v)
    (hsmall : 2*(t*sixPart v*sixPart w) ≤ a+2) : False := by
  have hpv : 1 ≤ sixPart v := sixPart_pos (by omega)
  have hpw : 1 ≤ sixPart w := sixPart_pos (by omega)
  have hv1 : sixPart v=1 := by
    by_contra! h
    have h2 : 2 ≤ sixPart v := by omega
    have H := Nat.mul_le_mul (Nat.mul_le_mul_left t h2) hpw
    simp only [mul_one] at H
    nlinarith
  have hw1 : sixPart w=1 := by
    by_contra! h
    have h2 : 2 ≤ sixPart w := by omega
    have H := Nat.mul_le_mul (Nat.mul_le_mul_left t hpv) h2
    simp only [mul_one] at H
    nlinarith
  have H := adjacent_parts_one hv3 hw2 hv1 hw1 hadj
  omega

private theorem sixPart_double {t : ℕ} (ht2 : ¬2 ∣ t) (ht3 : ¬3 ∣ t) :
    sixPart (2*t)=t := by
  change ordCompl[3] (ordCompl[2] (2*t))=t
  rw [show 2*t=2^1*t by simp,Nat.ordCompl_pow_mul_of_not_dvd 1 Nat.prime_two ht2]
  exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_three).mpr (Or.inr ht3)

/-- The six-free part of a block of three integers ending at `N ≥ 50`
strictly exceeds half the endpoint. -/
theorem two_mul_sixPart_triple_gt {N : ℕ} (hN : 50 ≤ N) :
    N < 2*sixPart (N.descFactorial 3) := by
  obtain ⟨a,rfl⟩ : ∃ a, N=a+2 := ⟨N-2,by omega⟩
  have ha : 48 ≤ a := by omega
  have he : (a+2).descFactorial 3=a*(a+1)*(a+2) := by
    norm_num [Nat.descFactorial]
    ring
  rw [he]
  let V := sixPart (a*(a+1)*(a+2))
  have hV : 0 < V := sixPart_pos (by positivity)
  have hself {x : ℕ} (hxd : x ∣ a*(a+1)*(a+2)) (hx2 : ¬2 ∣ x) (hx3 : ¬3 ∣ x) :
      x ≤ V := by
    apply Nat.le_of_dvd hV
    apply dvd_sixPart hxd
    rw [show 6=2*3 by decide,Nat.coprime_mul_iff_right]
    exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr hx2).symm,
      (Nat.prime_three.coprime_iff_not_dvd.mpr hx3).symm⟩
  by_contra! hsmall
  change 2*V ≤ a+2 at hsmall
  by_cases ha2 : 2 ∣ a
  · have hw2 : ¬2 ∣ a+1 := by omega
    by_cases hw3 : 3 ∣ a+1
    · have ha3 : ¬3 ∣ a := by omega
      have ha3' : ¬3 ∣ a+2 := by omega
      have hc : a%4=0 ∨ a%4=2 := by omega
      rcases hc with hc | hc
      · let t := (a+2)/2
        have ht : a+2=2*t := by dsimp [t]; omega
        have ht2 : ¬2 ∣ t := by dsimp [t]; omega
        have ht3 : ¬3 ∣ t := by omega
        have hp : V=t*sixPart a*sixPart (a+1) := by
          dsimp [V]
          rw [sixPart_mul,sixPart_mul,ht,sixPart_double ht2 ht3]
          ring
        rw [hp] at hsmall
        exact small_product_impossible ha (by omega) le_rfl (by omega) ha3 hw2 (Or.inl rfl) hsmall
      · let t := a/2
        have ht : a=2*t := by dsimp [t]; omega
        have ht2 : ¬2 ∣ t := by dsimp [t]; omega
        have ht3 : ¬3 ∣ t := by omega
        have hp : V=t*sixPart (a+2)*sixPart (a+1) := by
          dsimp [V]
          rw [sixPart_mul,sixPart_mul,ht,sixPart_double ht2 ht3]
          ring
        rw [hp] at hsmall
        exact small_product_impossible ha (by omega) (by omega) (by omega)
          ha3' hw2 (Or.inr (by omega)) hsmall
    · have H := hself (x := a+1) (by use a*(a+2); ring) hw2 hw3
      omega
  · by_cases ha3 : 3 ∣ a
    · have H := hself (x := a+2) (dvd_mul_left _ _) (by omega) (by omega)
      omega
    · have H := hself (x := a) (by use (a+1)*(a+2); ring) ha2 ha3
      omega

end TaylorGalois.Mittag

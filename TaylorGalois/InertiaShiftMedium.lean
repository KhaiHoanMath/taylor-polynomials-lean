import TaylorGalois.InertiaShiftBounds
import TaylorGalois.PrimeSupplyPower

/-!
# An arbitrary omitted class modulo twice a block size

Compare primes lying in one class with the product of a short
arithmetic progression. For block sizes two and three use the
character estimates, since the elementary product estimate loses
too much at these small moduli.
-/

namespace TaylorGalois.Primes.Shift
open Nat Finset
variable {n m h : ℕ}

private theorem cost (h : ℕ) (hh : 10 ≤ h) :
    (2*h) * (2*h*3)^2 ≤ 2^(h+7) := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [show h+1+7 = h+7+1 by omega, pow_succ 2 (h+7)]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    have hm := Nat.mul_le_mul_left (h*h) hh
    have hl := Nat.mul_le_mul_left h hh
    nlinarith

private theorem supported (_hh : h = 8 ∨ 10 ≤ h) (L p : ℕ) (hp : p.Prime) (hd : p ∣ h) :
    p ^ (2 * (L !).factorization p) ∣ (if h = 8 then 4 else 2*h)^L := by
  have hv := factorization_factorial_le_div_pred hp L
  have hle := hv.trans (Nat.div_le_self _ _)
  by_cases he : p = 2
  · subst p
    apply Nat.pow_dvd_of_le_of_pow_dvd (Nat.mul_le_mul_left 2 hle)
    rw [pow_mul]
    apply pow_dvd_pow_of_dvd
    split
    · decide
    rw [sq]
    exact Nat.mul_dvd_mul_left 2 hd
  have hne : h ≠ 8 := by
    rintro rfl
    have h2 := hp.dvd_of_dvd_pow (show p ∣ 2^3 from hd)
    have := (Nat.dvd_prime Nat.prime_two).mp h2
    have := hp.two_le
    omega
  rw [if_neg hne]
  have hp3 : 2 ≤ p - 1 := by have := hp.two_le; omega
  have hl := (Nat.mul_le_mul hp3 hv).trans (Nat.mul_div_le L (p - 1))
  exact Nat.pow_dvd_of_le_of_pow_dvd hl (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right hd _) L)

private theorem progression (hh : h = 8 ∨ 10 ≤ h) {r : ℕ} (hr : r < h)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p ∈ window n ∧ (p-n-1)%h = r) :
    (∏ p ∈ s, p)^2 ≤ 2 ^ ((if h = 8 then 14 else h+7) * (n/h+1)) := by
  let a := n+1+r
  let L := n/h+1
  let e := if h = 8 then 4 else 2*h
  have he : 0 < e := by unfold e; split <;> omega
  have hb : e * (2*h*3)^2 ≤ 2^(if h = 8 then 14 else h+7) := by
    unfold e
    rcases hh with rfl|h'
    · decide
    simp only [if_neg (by omega : h ≠ 8)]
    exact cost _ h'
  have hcast (i : ℕ) : (a:ℤ) + h * (i:ℤ) = ((a+h*i:ℕ):ℤ) := by push_cast; rfl
  have hm : n < h*L := by
    unfold L
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div n h
    have := Nat.mod_lt n (show 0 < h by omega)
    omega
  have hprod : (∏ p ∈ s, p)^2 ≤ (e * (2*h*3)^2)^L := by
    apply PrimeSupply.large_factors_power (a := (a:ℤ)) he (supported hh L)
    · intro i hi
      rw [hcast, Int.natAbs_natCast, Nat.mul_assoc]
      have hh' := Nat.mul_le_mul_left h hi
      rw [Nat.mul_succ] at hh'
      unfold a
      omega
    · intro p hp
      obtain ⟨hw,hr'⟩ := hs p hp
      obtain ⟨hb',hp'⟩ := mem_filter.mp hw
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hb'
      have hl' := Nat.div_le_self n h
      refine ⟨hp',by unfold L; omega,(p-n-1)/h,?_,?_⟩
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      rw [hcast]
      have hd := Nat.mod_add_div (p-n-1) h
      rw [hr'] at hd
      rw [show a+h*((p-n-1)/h) = p by unfold a; omega]
  rw [pow_mul]
  exact hprod.trans (Nat.pow_le_pow_left hb L)

private theorem product_medium_away (hn : 2^80 ≤ n) (hh : h = 8 ∨ 10 ≤ h)
    (hh' : h ≤ 2*n.sqrt) {r : ℕ} (hr : r < h) :
    2^(193*n/1000) < ∏ p ∈ (window n).filter (fun p => (p-n-1)%h ≠ r), p := by
  by_contra! hbad
  have hs := progression hh hr (fun p hp => mem_filter.mp
    (show p ∈ (window n).filter fun p => (p-n-1)%h = r from hp))
  have hbits : 4 * (if h = 8 then 14 else h+7) ≤ 7*h := by split <;> omega
  have hb := Nat.mul_le_mul_right (n/h+1) hbits
  rw [Nat.mul_assoc, Nat.mul_assoc 7, Nat.mul_succ h] at hb
  have := Nat.mul_div_le n h
  have hss := Nat.mul_le_mul_right n.sqrt (show 10000 ≤ n.sqrt by have := sqrt_bound hn; omega)
  have hss' := hss.trans (Nat.sqrt_le n)
  apply (not_le_of_gt (Nat.pow_lt_pow_left (window_lower hn)
    (by decide : 2 ≠ 0)))
  rw [← prod_filter_mul_prod_filter_not (window n) (fun p => (p-n-1)%h = r), mul_pow]
  apply le_trans (Nat.mul_le_mul hs (Nat.pow_le_pow_left hbad 2))
  rw [← pow_mul, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Away (a : ℤ) (m p : ℕ) : Prop :=
  ∀ i : ℕ, (p:ℤ) ≠ a + 2 * (m:ℤ) * i

open scoped Classical in
theorem product_away (hn : 2^80 ≤ n) (a : ℤ) (hm : 2 ≤ m) (hu : m ≤ n.sqrt) :
    2^(193*n/1000) < ∏ p ∈ (window n).filter (fun p => Away a m p), p := by
  by_cases h2 : m = 2
  · subst m
    let r := if a % 4 = 1 then 3 else 1
    have hr : r = 1 ∨ r = 4-1 := by unfold r; split <;> omega
    apply lt_of_lt_of_le (product_residues hn (d:=4) (by omega) hr) (prod_le_prod_of_subset_of_one_le' ?_
      (fun _ hp _ => (mem_filter.mp (mem_filter.mp hp).1).2.pos))
    intro p hp
    obtain ⟨hw,he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hw,fun i hi => ?_⟩
    unfold r at he
    split at he <;> omega
  by_cases h3 : m = 3
  · subst m
    let r := if a % 3 = 1 then 2 else 1
    have hr : r = 1 ∨ r = 3-1 := by unfold r; split <;> omega
    apply lt_of_lt_of_le (product_residues hn (d:=3) (by omega) hr) (prod_le_prod_of_subset_of_one_le' ?_
      (fun _ hp _ => (mem_filter.mp (mem_filter.mp hp).1).2.pos))
    intro p hp
    obtain ⟨hw,he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hw,fun i hi => ?_⟩
    unfold r at he
    split at he <;> omega
  let d := 2*m
  let r := ((a-n-1) % d).toNat
  have hd : d = 8 ∨ 10 ≤ d := by unfold d; omega
  have hd0 : (0:ℤ) < d := by omega
  have hr : r < d := by
    unfold r
    have := Int.emod_lt_of_pos (a-n-1) hd0
    omega
  apply lt_of_lt_of_le (product_medium_away hn hd (by unfold d; omega) hr) (prod_le_prod_of_subset_of_one_le' ?_
      (fun _ hp _ => (mem_filter.mp (mem_filter.mp hp).1).2.pos))
  intro p hp
  obtain ⟨hw,he⟩ := mem_filter.mp hp
  have := mem_Ioc.mp (mem_filter.mp hw).1
  refine mem_filter.mpr ⟨hw,fun i hi => he ?_⟩
  have hcast : ((p-n-1:ℕ):ℤ) = a-n-1 + d * (i:ℤ) := by
    rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega),hi]
    unfold d
    push_cast
    ring
  unfold r
  rw [← Int.add_mul_emod_self_left (a-n-1) (d:ℤ) (i:ℤ), ← hcast]
  rw [← Int.natCast_emod, Int.toNat_natCast]

end TaylorGalois.Primes.Shift

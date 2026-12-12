import TaylorGalois.InertiaShiftMedium

/-!
# The block test for odd numerators and denominator two

Trim both endpoints of the interval by at most one percent of the
degree each. Their prime products are bounded separately by elementary
factorial estimates. At most a square root of the degree many indices
are multiples of the second block parameter. After deleting those too,
a prime remains in the shifted, admissible progression.
-/

open Finset TaylorGalois.Reciprocal TaylorGalois.PrimeSupply
open scoped Classical

namespace TaylorGalois.Primes.Shift

variable {n C p m r : ℕ} {a : ℤ}

private theorem endpoint {u L D : ℕ} (hu : 0 < u) (hL : L ≤ n)
    (hD : u+L ≤ D*L) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p ∈ window n ∧ u ≤ p ∧ p < u+L) :
    (∏ p ∈ s, p) ≤ (D*3)^L := by
  have hcast (i : ℕ) : (u:ℤ) + ((1:ℕ):ℤ) * (i:ℤ) = ((u+i:ℕ):ℤ) := by simp
  rw [← one_mul D]
  apply large_factors_upper (a:=(u:ℤ)) (by decide)
  · intro i hi
    rw [hcast, Int.natAbs_natCast]
    omega
  · intro p hp
    obtain ⟨hw,hl,hh⟩ := hs p hp
    have := mem_Ioc.mp (mem_filter.mp hw).1
    refine ⟨(mem_filter.mp hw).2,by omega,p-u,by omega,?_⟩
    rw [hcast,Nat.add_sub_of_le hl]

private theorem retained (ha : a.natAbs.Coprime 2) (hn : bound a 2 C ≤ n)
    (hp : p ∈ window n) (_hl : n+C < p) (hu : p + a.natAbs + 6 < 2*n) :
    ∃ j : ℕ, Witness a 2 n p j ∧ 2 ≤ j ∧ j+2 ≤ n ∧ (p:ℤ) = a + 2*j := by
  obtain ⟨hmem,hpr⟩ := mem_filter.mp hp
  have := mem_Ioc.mp hmem
  have hnd := nonintegral ha (by decide)
  have := hpr.eq_two_or_odd
  have hmin : 100*a.natAbs ≤ n := by unfold bound at hn; omega
  let j := ((p:ℤ)-a).toNat/2
  have hj : (p:ℤ) = a + 2*j := by unfold j; omega
  refine ⟨j,⟨hpr,by omega,?_,by omega,by omega,1,?_,by push_cast; omega⟩,
    by omega,by omega,hj⟩
  · rw [Int.natCast_dvd_natCast]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · intro hd
    rw [Int.natCast_dvd] at hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by simp; omega) hd

private theorem retained_prime (hn : bound a 2 C ≤ n) (hm : 2 ≤ m)
    (hsm : m ≤ n.sqrt) {A : Finset ℕ} (hA : A.card ≤ m+1) :
    ∃ p ∈ window n, Away a m p ∧ n+C < p ∧ p + a.natAbs + 6 < 2*n ∧ p ∉ A := by
  unfold bound at hn
  have h₀ : 2^80 ≤ n := by omega
  let s := (window n).filter fun p => Away a m p
  let t := s.filter fun p => ¬ p ≤ n+C
  let w := t.filter fun p => ¬ 2*n ≤ p+a.natAbs+6
  let L := n/100+8
  have hL : L ≤ n := by unfold L; omega
  have h₁ : (∏ p ∈ s.filter (fun p => p ≤ n+C), p) ≤ (2^9)^L := by
    apply le_trans _ (Nat.pow_le_pow_left (by decide : 102*3 ≤ 2^9) L)
    apply endpoint (u:=n) (by omega) hL (by unfold L; omega)
    intro p hp
    obtain ⟨hs,hupper⟩ := mem_filter.mp hp
    have hw := (mem_filter.mp hs).1
    have := mem_Ioc.mp (mem_filter.mp hw).1
    exact ⟨hw,by omega,by unfold L; omega⟩
  have h₂ : (∏ p ∈ t.filter (fun p => 2*n ≤ p+a.natAbs+6), p) ≤ (2^10)^L := by
    apply le_trans _ (Nat.pow_le_pow_left (by decide : 200*3 ≤ 2^10) L)
    apply endpoint (u:=2*n+1-L) (by omega) hL (by unfold L; omega)
    intro p hp
    obtain ⟨ht,hlower⟩ := mem_filter.mp hp
    have hw := (mem_filter.mp (mem_filter.mp ht).1).1
    have := mem_Ioc.mp (mem_filter.mp hw).1
    exact ⟨hw,by unfold L; omega,by omega⟩
  by_contra! h
  have hsub : w ⊆ A := by
    intro p hp
    obtain ⟨ht,hu⟩ := mem_filter.mp hp
    obtain ⟨hs,hl⟩ := mem_filter.mp ht
    obtain ⟨hw,ha⟩ := mem_filter.mp hs
    exact h p hw ha (by omega) (by omega)
  have h₃ : (∏ p ∈ w, p) ≤ 2^(n/1000) := by
    apply small_set_bound h₀
    · exact (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))
    · exact (card_le_card hsub).trans (hA.trans (by have := sqrt_bound h₀; omega))
  have hmain : 2^(193*n/1000) < ∏ p ∈ s, p := product_away h₀ a hm hsm
  apply hmain.not_ge
  rw [← prod_filter_mul_prod_filter_not s (fun p => p ≤ n+C)]
  have ht : (∏ p ∈ t, p) ≤ (2^10)^L * 2^(n/1000) := by
    rw [← prod_filter_mul_prod_filter_not t (fun p => 2*n ≤ p+a.natAbs+6)]
    exact Nat.mul_le_mul h₂ h₃
  apply le_trans (Nat.mul_le_mul h₁ ht)
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold L
  omega

theorem avoid_block_two (ha : a.natAbs.Coprime 2) (hn : bound a 2 C ≤ n)
    (hm : 2 ≤ m) (hmr : m ≤ r) (he : m*r=n) :
    ∃ p j : ℕ, Witness a 2 n p j ∧ n + C < p ∧ 2 ≤ j ∧ j+2 ≤ n ∧ ¬ m ∣ j ∧ ¬ r ∣ j := by
  have hsm : m ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ hmr).trans_eq he)
  let A := (range (m+1)).image fun i : ℕ => (a+2*(r:ℤ)*i).toNat
  have hA : A.card ≤ m+1 := card_image_le.trans (card_range _).le
  obtain ⟨p,hw,haway,hl,hu,hout⟩ := retained_prime hn hm hsm hA
  obtain ⟨j,w,hj,hk,heq⟩ := retained ha hn hw hl hu
  refine ⟨p,j,w,hl,hj,hk,?_,?_⟩
  · rintro ⟨i,hi⟩
    apply haway i
    rw [heq,hi,Int.natCast_mul,mul_assoc]
  · rintro ⟨i,hi⟩
    have hil : i ≤ m := by
      by_contra! h
      have hd := Nat.mul_le_mul_left r h.le
      rw [Nat.mul_comm r m] at hd
      omega
    apply hout
    refine mem_image.mpr ⟨i,mem_range.mpr (by omega),?_⟩
    rw [hi,Int.natCast_mul,← mul_assoc] at heq
    omega

end TaylorGalois.Primes.Shift

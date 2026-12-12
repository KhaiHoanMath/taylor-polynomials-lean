import TaylorGalois.CountFieldCRT

/-!
# Square roots of the two signs at odd moduli

At an odd prime power the roots of one are the two signs. A root of minus
one modulo the prime lifts by an explicit elementary correction, giving two
roots as well. The Chinese remainder theorem finishes the count.
-/

open Finset
open scoped Classical
noncomputable section
namespace TaylorGalois.Binomial.CountField

variable {m p n : ℕ}

theorem roots_one_iff {m : ℕ} [NeZero m] (x : ZMod m) :
    x^2 = 1 ↔ (m:ℤ) ∣ ((x.val:ℤ)-1)*((x.val:ℤ)+1) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val,show (x-1)*(x+1) = x^2-1 by ring,sub_eq_zero]

theorem one_ne_neg_one {m : ℕ} (hm : 2 < m) : (1:ZMod m) ≠ -1 := by
  intro h
  have h2 : ((2:ℕ):ZMod m) = 0 := by
    rw [Nat.cast_two,← one_add_one_eq_two]
    exact eq_neg_iff_add_eq_zero.mp h
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hm
    ((ZMod.natCast_eq_zero_iff _ _).mp h2)

theorem num_one_odd_prime_pow (hp : p.Prime) (ho : Odd p) (hn : 0 < n) :
    num (p^n) 1 1 = 2 := by
  have hp2 : 2 < p := by obtain ⟨r,hr⟩ := ho; have := hp.two_le; omega
  have hm := lt_of_lt_of_le hp2 (Nat.le_self_pow hn.ne' p)
  have : NeZero (p^n) := ⟨by omega⟩
  rw [num_eq_card]
  have he : ((univ : Finset (ZMod (p^n))).filter (fun x => (↑(1:ℕ):ZMod (p^n))*x^2 = ↑(1:ℤ))) =
      {1,-1} := by
    ext x
    simp only [mem_filter,mem_univ,true_and,Nat.cast_one,Int.cast_one,one_mul,
      mem_insert,mem_singleton]
    constructor
    · intro h
      have hd := (roots_one_iff x).mp h
      rw [Nat.cast_pow] at hd
      have hpi := Nat.prime_iff_prime_int.mp hp
      by_cases h1 : (p:ℤ) ∣ (x.val:ℤ)-1
      · have h2 : ¬(p:ℤ) ∣ (x.val:ℤ)+1 := by
          intro h'
          have h3 := dvd_sub h' h1
          rw [show (x.val:ℤ)+1-(x.val-1) = ((2:ℕ):ℤ) by push_cast; ring,
            Int.natCast_dvd_natCast] at h3
          exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp2 h3
        have hz := hpi.pow_dvd_of_dvd_mul_right n h2 hd
        rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
        push_cast at hz
        rw [ZMod.natCast_zmod_val] at hz
        exact Or.inl (sub_eq_zero.mp hz)
      · have hz := hpi.pow_dvd_of_dvd_mul_left n h1 hd
        rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
        push_cast at hz
        rw [ZMod.natCast_zmod_val] at hz
        exact Or.inr (eq_neg_iff_add_eq_zero.mpr hz)
    · rintro (rfl|rfl) <;> norm_num
  rw [he,card_pair (one_ne_neg_one hm)]

/-- A Hensel step expressed entirely in the natural numbers. -/
theorem lift_neg_one (ho : Odd p) (h : ∃ x : ℕ, p ∣ x^2 + 1) (n : ℕ) :
    ∃ x : ℕ, p^(n+1) ∣ x^2+1 := by
  induction n with
  | zero => simpa
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨r,hr⟩ := ho
    refine ⟨x+(x^2+1)*x*(r+1),?_⟩
    have h1 : p ∣ x^2+1 := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero n)) hx
    rw [show (x+(x^2+1)*x*(r+1))^2+1 =
        (x^2+1)*((x^2+1)*(1+x^2*(r+1)^2)+p*x^2) by rw [hr];ring,
      pow_succ p (n+1)]
    exact mul_dvd_mul hx (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_right p _))

theorem num_neg_one_of_root {m : ℕ} (h : ∃ x : ℕ, m ∣ x^2+1) :
    num m 1 (-1) = num m 1 1 := by
  obtain ⟨x,hx⟩ := h
  have hx' := (ZMod.natCast_eq_zero_iff _ _).mpr hx
  push_cast at hx'
  have he : (x:ZMod m)^2 = -1 := eq_neg_iff_add_eq_zero.mpr hx'
  have hc : x.Coprime m := by
    rw [← ZMod.isUnit_iff_coprime]
    have hu : IsUnit ((x:ZMod m)*(x:ZMod m)) := by rw [← sq, he]; exact isUnit_one.neg
    exact isUnit_of_mul_isUnit_left hu
  rw [← num_unit (d := 1) (Nat.coprime_one_left _) hc 1]
  apply num_congr
  push_cast
  simp [he]

theorem num_neg_one_odd_prime_pow (hp : p.Prime) (ho : Odd p) (hn : 0 < n) :
    num (p^n) 1 (-1) = if p%4 = 1 then 2 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpn : 0 < p^n := pow_pos hp.pos n
  have : NeZero (p^n) := ⟨hpn.ne'⟩
  split
  · rename_i h
    obtain ⟨x,hx⟩ := (@ZMod.exists_sq_eq_neg_one_iff p _).mpr (by omega)
    have hl : ∃ x : ℕ, p ∣ x^2+1 := by
      refine ⟨x.val, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val,sq,← hx,neg_add_cancel]
    have hk := lift_neg_one ho hl (n-1)
    rw [Nat.sub_add_cancel hn] at hk
    rw [num_neg_one_of_root hk, num_one_odd_prime_pow hp ho hn]
  · rename_i h
    rw [num_eq_zero]
    intro x hx
    have he := congrArg (ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)) hx
    rw [map_mul,map_pow,map_natCast,map_intCast,Nat.cast_one,one_mul,Int.cast_neg,
      Int.cast_one] at he
    have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one he
    obtain ⟨r,hr⟩ := ho
    omega

theorem num_one_odd (hm : Odd m) : num m 1 1 = 2^m.primeFactors.card := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hm
  | one => simp [num_one]
  | prime_pow p n hp hn =>
    rw [num_one_odd_prime_pow hp ((Nat.odd_pow_iff hn.ne').mp hm) hn,
      Nat.primeFactors_prime_pow hn.ne' hp,card_singleton,pow_one]
  | coprime x y _ _ h ihx ihy =>
    rw [Nat.odd_mul] at hm
    rw [num_mul h,ihx hm.1,ihy hm.2,h.primeFactors_mul,
      card_union_of_disjoint h.disjoint_primeFactors,pow_add]

theorem num_neg_one_odd (hm : Odd m) :
    num m 1 (-1) = if ∀ p ∈ m.primeFactors, p%4 = 1 then 2^m.primeFactors.card else 0 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hm
  | one => simp [num_one]
  | prime_pow p n hp hn =>
    rw [num_neg_one_odd_prime_pow hp ((Nat.odd_pow_iff hn.ne').mp hm) hn,
      Nat.primeFactors_prime_pow hn.ne' hp]
    simp
  | coprime x y _ _ h ihx ihy =>
    rw [Nat.odd_mul] at hm
    rw [num_mul h,ihx hm.1,ihy hm.2,h.primeFactors_mul,
      card_union_of_disjoint h.disjoint_primeFactors,pow_add]
    simp only [forall_mem_union]
    split_ifs <;> first | rfl | exact zero_mul _ | exact mul_zero _ | tauto

end TaylorGalois.Binomial.CountField

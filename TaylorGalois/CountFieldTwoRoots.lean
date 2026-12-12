import TaylorGalois.CountFieldOddRoots

/-!
# The 2-primary part of the positive congruence

Modulo `2^(k+3)` the roots of one are the two signs and their translates
by half of the modulus. This yields the full count for even denominators.
-/

open Finset
noncomputable section
namespace TaylorGalois.Binomial.CountField

private theorem half_dvd (k : ℕ) (x : ℤ) (h : (2:ℤ)^(k+3) ∣ (x-1)*(x+1)) :
    (2:ℤ)^(k+2) ∣ x-1 ∨ (2:ℤ)^(k+2) ∣ x+1 := by
  have h2 : (2:ℤ) ∣ (x-1)*(x+1) := dvd_trans (dvd_pow_self _ (by omega)) h
  have hp : Prime (2:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_two
  have hx : (2:ℤ) ∣ x-1 := by rcases hp.dvd_or_dvd h2 with h' | h' <;> omega
  obtain ⟨y,hy⟩ := hx
  have hz : x+1 = 2*(y+1) := by omega
  rw [hy,hz,show (2:ℤ)^(k+3) = 4*2^(k+1) by ring,
    show (2*y)*(2*(y+1)) = 4*(y*(y+1)) by ring, mul_dvd_mul_iff_left (by norm_num : (4:ℤ) ≠ 0)] at h
  rw [hy,hz,pow_succ']
  by_cases ha : (2:ℤ) ∣ y
  · exact Or.inl (mul_dvd_mul_left _ (hp.pow_dvd_of_dvd_mul_right _ (by omega) h))
  · exact Or.inr (mul_dvd_mul_left _ (hp.pow_dvd_of_dvd_mul_left _ ha h))

private theorem half_cast {q : ℕ} {x : ℤ} (h : (q:ℤ) ∣ x) :
    (x:ZMod (2*q)) = 0 ∨ (x:ZMod (2*q)) = q := by
  obtain ⟨y,rfl⟩ := h
  have hm : 2*(q:ZMod (2*q)) = 0 := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (2*q)
  rcases Int.even_or_odd y with ⟨r,hr⟩ | ⟨r,hr⟩
  · left
    rw [hr]
    push_cast
    linear_combination (r:ZMod (2*q))*hm
  · right
    rw [hr]
    push_cast
    linear_combination (r:ZMod (2*q))*hm

private theorem four_distinct {q : ℕ} (hq : 2 < q) :
    Disjoint ({1,-1} : Finset (ZMod (2*q))) {1+(q:ZMod (2*q)), -1+(q:ZMod (2*q))} := by
  have hn : (q:ZMod (2*q)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hn' : (2:ZMod q) ≠ 0 := by
    rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hp : (q:ZMod (2*q)) ≠ 2 := by
    intro h
    have h' := congrArg (ZMod.castHom (dvd_mul_left q 2) (ZMod q)) h
    rw [map_natCast,map_ofNat,ZMod.natCast_self] at h'
    exact hn' h'.symm
  have hm : (q:ZMod (2*q)) ≠ -2 := by
    intro h
    have h' := congrArg (ZMod.castHom (dvd_mul_left q 2) (ZMod q)) h
    rw [map_natCast,map_neg,map_ofNat,ZMod.natCast_self] at h'
    exact hn' (neg_eq_zero.mp h'.symm)
  rw [disjoint_left]
  intro x hx hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with h|h
  · exact hn (by linear_combination -h)
  · exact hp (by linear_combination -h)
  · exact hm (by linear_combination -h)
  · exact hn (by linear_combination -h)

theorem num_one_two_pow (k : ℕ) : num (2^(k+3)) 1 1 = 4 := by
  let q := 2^(k+2)
  have hq : 2 < q := by
    have hl : 2^2 ≤ q := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hm : 2^(k+3) = 2*q := pow_succ' _ _
  rw [hm]
  have : NeZero (2*q) := ⟨by omega⟩
  have hq2 : 2*(q:ZMod (2*q)) = 0 := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (2*q)
  have hq0 : (q:ZMod (2*q))^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,pow_two]
    exact mul_dvd_mul (dvd_pow_self 2 (by omega : k+2 ≠ 0)) (dvd_refl q)
  have he : ((univ : Finset (ZMod (2*q))).filter
      (fun x => (↑(1:ℕ):ZMod (2*q))*x^2 = ↑(1:ℤ))) =
      {1,-1} ∪ {1+(q:ZMod (2*q)),-1+(q:ZMod (2*q))} := by
    ext x
    simp only [mem_filter,mem_univ,true_and,Nat.cast_one,Int.cast_one,one_mul,
      mem_union,mem_insert,mem_singleton]
    constructor
    · intro h
      have hd := (roots_one_iff x).mp h
      rw [show ((2*q:ℕ):ℤ) = (2:ℤ)^(k+3) by exact_mod_cast hm.symm] at hd
      have hq' : (q:ℤ) ∣ (x.val:ℤ)-1 ∨ (q:ℤ) ∣ (x.val:ℤ)+1 := by
        unfold q
        push_cast
        exact half_dvd k _ hd
      rcases hq' with h1|h1
      · have h' := half_cast h1
        push_cast at h'
        rw [ZMod.natCast_zmod_val] at h'
        exact h'.elim (fun t => Or.inl (Or.inl (sub_eq_zero.mp t)))
          (fun t => Or.inr (Or.inl (by linear_combination t)))
      · have h' := half_cast h1
        push_cast at h'
        rw [ZMod.natCast_zmod_val] at h'
        exact h'.elim (fun t => Or.inl (Or.inr (eq_neg_iff_add_eq_zero.mpr t)))
          (fun t => Or.inr (Or.inr (by linear_combination t)))
    · rintro ((rfl|rfl)|(rfl|rfl))
      · norm_num
      · norm_num
      · linear_combination hq0 + hq2
      · linear_combination hq0 - hq2
  have hne := one_ne_neg_one (m := 2*q) (by omega)
  rw [num_eq_card,he,card_union_of_disjoint (four_distinct hq),card_pair hne,
    card_pair (fun h => hne (add_right_cancel h))]

theorem num_one_four_mul_even {b : ℕ} (hb : 0 < b) (he : Even b) :
    num (4*b) 1 1 = 2^(b.primeFactors.card+1) := by
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  cases k with
  | zero => simp [Nat.not_even_iff_odd.mpr hm] at he
  | succ k =>
    have h := Nat.coprime_two_left.mpr hm
    have hp := h.pow_left (k+1)
    rw [show 4*(2^(k+1)*m) = 2^(k+3)*m by ring,num_mul (h.pow_left (k+3)),
      num_one_two_pow,num_one_odd hm,hp.primeFactors_mul,
      card_union_of_disjoint hp.disjoint_primeFactors,
      Nat.primeFactors_prime_pow k.succ_ne_zero Nat.prime_two,card_singleton]
    ring

end TaylorGalois.Binomial.CountField

import TaylorGalois.PrimeSupplyBudgetIndices
import TaylorGalois.InertiaThird
import TaylorGalois.PrimeSupplyOddThree

/-!
# Effective prime exclusions for denominator three

The progression product for an odd block factor has a fixed positive
margin. A set of `sqrt n - 2` forbidden indices fits into the existing
trimming cost together with the complementary block factor.
-/

open Finset Nat TaylorGalois.Reciprocal TaylorGalois.PrimeSupply

namespace TaylorGalois.Primes.Third.Budget

variable {a : ℤ} {C n m r : ℕ} {B : Finset ℕ}

private theorem trim (ha : a.natAbs.Coprime 3) (hn : bound a 3 C ≤ n)
    {S : Finset ℕ} {Q : ℕ → ℕ → Prop} (hr : n/r ≤ n.sqrt) (hB : B.card + 2 ≤ n.sqrt)
    (hs : ∀ p ∈ S, p ≤ 3*n ∧ n+C < p ∧ ∃ j, Witness a 3 n p j ∧ Q p j) :
    ∃ T : Finset ℕ, (∏ p ∈ S, p) ≤ 2^(n/1024) * ∏ p ∈ T, p ∧
      ∀ p ∈ T, p ≤ 3*n ∧ n+C < p ∧
        ∃ j, Witness a 3 n p j ∧ Q p j ∧ 2 ≤ j ∧ j+2 ≤ n ∧ ¬r ∣ j ∧ j ∉ B := by
  have hn' : 2^80 ≤ n := by unfold bound at hn; omega
  obtain ⟨s,hcard,hgood⟩ := PrimeSupply.Budget.exclude_multiple hn' hr hB
  choose! f hw hq using fun p hp => (hs p hp).2.2
  have hc : (S.filter fun p => f p ∈ s).card ≤ 3*n.sqrt := by
    apply le_trans _ hcard
    refine card_le_card_of_injOn f (fun _ hp => (mem_filter.mp hp).2) ?_
    intro p hp q hq' he
    exact unique_index ha hn (hw p (mem_filter.mp hp).1)
      (he.symm ▸ hw q (mem_filter.mp hq').1)
  refine ⟨S.filter fun p => f p ∉ s,?_,?_⟩
  · rw [← prod_filter_mul_prod_filter_not S (fun p => f p ∈ s)]
    exact Nat.mul_le_mul_right _ (discard_cost hn' hc (fun p hp => (hs p (mem_filter.mp hp).1).1))
  intro p hp
  obtain ⟨hs',hout⟩ := mem_filter.mp hp
  have w := hw p hs'
  exact ⟨(hs p hs').1,(hs p hs').2.1,f p,w,hq p hs',hgood _ w.le w.pos hout⟩

theorem avoid_even (ha : a.natAbs.Coprime 3) (hn : bound a 3 C ≤ n)
    (he : 2 ∣ m) (hr : n/r ≤ n.sqrt) (hB : B.card + 2 ≤ n.sqrt)
    (hw : ∃ S : Finset ℕ, 2^(n/1024) < ∏ p ∈ S, p ∧
      ∀ p ∈ S, p ≤ 3*n ∧ n+C < p ∧ ∃ j : ℕ, Witness a 3 n p j ∧ Odd j) :
    ∃ p j : ℕ, Witness a 3 n p j ∧ n+C < p ∧ 2 ≤ j ∧ j+2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧ j ∉ B := by
  obtain ⟨S,hbig,hS⟩ := hw
  obtain ⟨T,hprod,hT⟩ := trim ha hn (S:=S) (Q:=fun _ j => Odd j) hr hB
    hS
  have ht : T.Nonempty := by
    by_contra! h
    rw [h,prod_empty,mul_one] at hprod
    exact hbig.not_ge hprod
  obtain ⟨p,hp⟩ := ht
  obtain ⟨_,hl,j,w,ho,hj,hk,hrj,hout⟩ := hT p hp
  exact ⟨p,j,w,hl,hj,hk,fun h => (Nat.not_even_iff_odd.mpr ho)
    (even_iff_two_dvd.mpr (he.trans h)),hrj,hout⟩

theorem avoid_odd (ha : a.natAbs.Coprime 3) (hn : bound a 3 C ≤ n)
    (hm : 3 ≤ m) (ho : Odd m) (hsm : m ≤ n.sqrt) (hr : n/r ≤ n.sqrt) (hB : B.card + 2 ≤ n.sqrt)
    (hw : ∀ v : ℕ, v = 1 ∨ v = 2 → 2^(85*n/100) <
      ∏ p ∈ (Ioc (101*n/100) (299*n/100)).filter (fun p => p.Prime ∧ p%3 = v), p) :
    ∃ p j : ℕ, Witness a 3 n p j ∧ n+C < p ∧ 2 ≤ j ∧ j+2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧ j ∉ B := by
  let v := (a%3).toNat
  have hv : v = 1 ∨ v = 2 := by
    have := nonintegral ha (by decide)
    unfold v
    omega
  let S := (Ioc (101*n/100) (299*n/100)).filter (fun p => p.Prime ∧ p%3 = v)
  have hS : 2^(85*n/100) < ∏ p ∈ S, p := hw v hv
  have hn' := hn
  unfold bound at hn'
  have hs (p : ℕ) (hp : p ∈ S) :
      p ≤ 3*n ∧ n+C < p ∧ ∃ j, Witness a 3 n p j ∧
        ((p:ℤ) = a + 3*j ∧ n+1 < p) := by
    obtain ⟨hl,hp',he⟩ := mem_filter.mp hp
    have := mem_Ioc.mp hl
    unfold v at he
    let j := ((p:ℤ)-a).toNat/3
    have hj : (p:ℤ) = a + 3*j := by unfold j; omega
    refine ⟨by omega,by omega,j,⟨hp',by omega,?_,by omega,by omega,1,?_,by omega⟩,hj,by omega⟩
    · exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p)
        (Int.natCast_dvd_natCast.mp h)
    intro hd
    rw [Int.natCast_dvd] at hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by simp; omega) hd
  obtain ⟨T,hprod,hT⟩ := trim ha hn (S:=S)
    (Q:=fun p j => (p:ℤ) = a + 3*j ∧ n+1 < p) hr hB hs
  by_contra hbad
  have hupper : (∏ p ∈ T, p)^2 ≤ 2^(168*n/100) := by
    apply concentrated (by omega) hm hsm
      (x:=a + ((3*m:ℕ):ℤ) * (if a%2 = 0 then 1 else 0))
    intro p hp
    obtain ⟨hu,hl,j,w,⟨he,hl'⟩,hj,hk,hrj,hout⟩ := hT p hp
    have hd : m ∣ j := by_contra fun h => hbad ⟨p,j,w,hl,hj,hk,h,hrj,hout⟩
    have hp' := w.prime.eq_two_or_odd
    exact ⟨w.prime,hl',hu,parity_shift ho (Nat.odd_iff.mpr (by omega)) he hd⟩
  have he := Nat.pow_lt_pow_left (hS.trans_le hprod) (by decide : 2 ≠ 0)
  rw [mul_pow] at he
  have h := he.trans_le (Nat.mul_le_mul_left _ hupper)
  rw [← pow_mul, ← pow_mul, ← pow_add] at h
  exact h.not_ge (Nat.pow_le_pow_right (by decide) (by omega))

end TaylorGalois.Primes.Third.Budget

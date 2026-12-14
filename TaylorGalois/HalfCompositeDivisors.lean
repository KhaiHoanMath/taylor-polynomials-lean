import TaylorGalois.HalfCompositeArithmetic

/-!
# The cost of short complementary divisors

The short-cycle obstruction has two useful encodings: by its quotient
and by the smaller member of a divisor pair. Combining them bounds its
prime product uniformly from degree one million.
-/

namespace TaylorGalois.Primes.HalfComposite
open Nat Finset PrimeSupply Reciprocal
open scoped Classical

theorem short_divisor_cards {a : ℤ} {n : ℕ} {S : Finset ℕ} {j : ℕ → ℕ}
    (hn : 0 < n)
    (hS : ∀ p ∈ S, a+2*(j p:ℤ)=p ∧ j p ≤ n ∧
      65536 ≤ n-j p ∧ (n-j p) ∣ n) :
    S.card ≤ n/65536 ∧ S.card ≤ 2*n.sqrt+2 := by
  constructor
  · let f := fun p => n/(n-j p)
    have hmap (p : ℕ) (hp : p ∈ S) : f p ∈ Ioc 0 (n/65536) := by
      obtain ⟨_,hj,hk,hd⟩ := hS p hp
      refine mem_Ioc.mpr ⟨?_,?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
      · exact Nat.div_le_div_left hk (by decide)
    have hinj : Set.InjOn f S := by
      intro p hp q hq he
      obtain ⟨hep,hjp,_,hdp⟩ := hS p hp
      obtain ⟨heq,hjq,_,hdq⟩ := hS q hq
      have hd : n-j p = n-j q := by
        rw [← Nat.div_div_self hdp hn.ne',← Nat.div_div_self hdq hn.ne']
        exact congrArg (fun z => n/z) he
      omega
    simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card_of_injOn f hmap hinj
  · let U := (range (n.sqrt+1)).image (fun d => (a+2*((n-d:ℕ):ℤ)).toNat)
    let V := (range (n.sqrt+1)).image (fun d => (a+2*((n-n/d:ℕ):ℤ)).toNat)
    have hsub : S ⊆ U ∪ V := by
      intro p hp
      obtain ⟨he,hj,hk,hd⟩ := hS p hp
      by_cases hs : n-j p ≤ n.sqrt
      · apply mem_union_left
        refine mem_image.mpr ⟨n-j p,mem_range.mpr (by omega),?_⟩
        rw [Nat.sub_sub_self hj,he,Int.toNat_natCast]
      · have hr : n/(n-j p) ≤ n.sqrt := by
          by_contra! hr
          have hm := Nat.mul_le_mul (show n.sqrt < n-j p by omega) hr
          rw [Nat.mul_div_cancel' hd] at hm
          exact (Nat.lt_succ_sqrt n).not_ge hm
        apply mem_union_right
        refine mem_image.mpr ⟨n/(n-j p),mem_range.mpr (by omega),?_⟩
        rw [Nat.div_div_self hd hn.ne',Nat.sub_sub_self hj,he,Int.toNat_natCast]
    have hU : U.card ≤ n.sqrt+1 := card_image_le.trans (card_range _).le
    have hV : V.card ≤ n.sqrt+1 := card_image_le.trans (card_range _).le
    exact (card_le_card hsub).trans ((card_union_le U V).trans (by omega))

private theorem divisor_growth (k : ℕ) (hk : 40 ≤ k) :
    (4500*(k+2))^2 ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

/-- Either divisor encoding gives a small product of upper-window primes. -/
theorem short_divisor_product {n : ℕ} {S : Finset ℕ}
    (hn : 1000000 ≤ n) (hS : ∀ p ∈ S, p ≤ 2*n)
    (hsmall : S.card ≤ n/65536) (hroot : S.card ≤ 2*n.sqrt+2) :
    (∏ p ∈ S,p) ≤ 2^(n/1500) := by
  let k := log 2 n
  let s := n.sqrt
  have hpow : 2*n ≤ 2^(k+2) := by
    have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    change n ≤ 2^(k+1) at h
    rw [show k+2=k+1+1 by omega,pow_succ]
    simpa only [mul_comm] using Nat.mul_le_mul_left 2 h
  have hb : (k+2)*S.card ≤ n/1500 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    by_cases h : n ≤ 2^40
    · have hk : k ≤ 40 := by
        have : log 2 n < 41 := (Nat.log_lt_iff_lt_pow (by decide) (by omega : n ≠ 0)).mpr
          (lt_of_le_of_lt h (by decide))
        omega
      have hc := Nat.mul_div_le n 65536
      have hmul := Nat.mul_le_mul_left 65536 hsmall
      have hbits := Nat.mul_le_mul_right S.card (show k+2 ≤ 42 by omega)
      nlinarith only [hc,hmul,hbits]
    · have hk : 40 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
      have hs : 2 ≤ s := Nat.le_sqrt'.mpr (by omega)
      have hks : 4500*(k+2) ≤ s :=
        Nat.le_sqrt'.mpr ((divisor_growth k hk).trans (Nat.pow_log_le_self 2 (by omega)))
      have hss : s^2 ≤ n := Nat.sqrt_le' n
      have hc : S.card ≤ 3*s := by dsimp only [s]; omega
      have hm := Nat.mul_le_mul hks hc
      nlinarith only [hm,hss]
  calc
    _ ≤ ∏ _p ∈ S,2*n := prod_le_prod' hS
    _ = (2*n)^S.card := prod_const _
    _ ≤ (2^(k+2))^S.card := Nat.pow_le_pow_left hpow _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hb

end TaylorGalois.Primes.HalfComposite

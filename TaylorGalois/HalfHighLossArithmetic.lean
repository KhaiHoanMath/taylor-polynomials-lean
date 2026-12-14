import TaylorGalois.HalfHighTrim
import TaylorGalois.HalfHighProgression

/-!
# Prime-product losses in the upper half-integral window

Coefficient exceptions satisfy a product budget, independent of the small
sets used for block-divisor exclusion. The lower product estimates are
discharged in `HalfHighLoss`. A logarithmic cardinal budget implies the
product hypothesis by an elementary power bound.
-/

namespace TaylorGalois.Primes.HalfHighLoss
open Nat Finset PrimeSupply Reciprocal HalfHigh
open scoped Classical

/-- Overlapping positive exception sets cost at most the product of their costs. -/
theorem product_union_le {A B : Finset ℕ}
    (hA : ∀ p ∈ A, 1 ≤ p) (_hB : ∀ p ∈ B, 1 ≤ p) :
    (∏ p ∈ A ∪ B,p) ≤ (∏ p ∈ A,p)*(∏ p ∈ B,p) := by
  have hI : 1 ≤ ∏ p ∈ A ∩ B,p :=
    one_le_prod' (fun p hp => hA p (mem_inter.mp hp).1)
  have h := Nat.mul_le_mul_left (∏ p ∈ A ∪ B,p) hI
  rw [mul_one,prod_union_inter] at h
  exact h

/-- The logarithm is the natural-number base-two logarithm. -/
theorem product_bound_of_card {n : ℕ} {E : Finset ℕ}
    (hsize : ∀ p ∈ E,p ≤ 2*n)
    (hcard : (Nat.log 2 (2*n)+1)*E.card ≤ n/2000) :
    (∏ p ∈ E,p) ≤ 2^(n/2000) := by
  have hpow : 2*n ≤ 2^(Nat.log 2 (2*n)+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*n)).le
  calc
    (∏ p ∈ E,p) ≤ (2*n)^E.card := prod_le_pow_card E id (2*n) hsize
    _ ≤ (2^(Nat.log 2 (2*n)+1))^E.card := Nat.pow_le_pow_left hpow _
    _ = 2^((Nat.log 2 (2*n)+1)*E.card) := by rw [pow_mul]
    _ ≤ 2^(n/2000) := Nat.pow_le_pow_right (by decide) hcard

/-- An arbitrary small set and a coefficient-product loss can both be avoided. -/
theorem witness_of_products {a : ℤ} {n : ℕ} {A E : Finset ℕ}
    (hn : 2^80 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hA : A.card+4 ≤ 8*n.sqrt) (hEpos : ∀ p ∈ E,1 ≤ p)
    (hE : (∏ p ∈ E,p) ≤ 2^(n/2000))
    (htotal : 2^(527*n/1000) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p),p) :
    ∃ p j,Witness a 2 n p j ∧ 3*n < 2*p ∧ p ∉ A ∪ E ∧
      4*(n-j)+7 ≤ n ∧ j+2 ≤ n ∧ n < 2*j ∧ a+2*(j:ℤ)=p := by
  let P := (window n).filter (fun p => 3*n < 2*p)
  obtain ⟨p,_,hp,hl,hu,hs,ht,hout⟩ :=
    prime_after_exclusions hn habs (Subset.refl P) htotal hA hEpos hE (by omega)
  obtain ⟨j,w,hj,hj',hjn,hlin⟩ :=
    HalfComposite.witness_of_prime (by omega) ha habs hp hl hu hs ht
  exact ⟨p,j,w,hl,hout,hj,hj',hjn,hlin⟩


theorem prime_avoiding_factor {a : ℤ} {n m : ℕ} {A E : Finset ℕ}
    (hn : 2^80 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hm : 2 ≤ m) (hsm : m ≤ n.sqrt) (hA : A.card+4 ≤ 8*n.sqrt)
    (hEpos : ∀ p ∈ E, 1 ≤ p) (hE : (∏ p ∈ E, p) ≤ 2^(n/2000))
    (htotal : 2^(527*n/1000) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p),p)
    (hres : ∀ d r : ℕ, (d=3 ∨ d=4) → (r=1 ∨ r=d-1) →
      2^(110*n/1000) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p ∧ p%d=r),p) :
    ∃ p, p.Prime ∧ 3*n < 2*p ∧ p ≤ 2*n ∧
      3*(n:ℤ)+2*a+7 ≤ 2*p ∧ (p:ℤ)+4 ≤ 2*n+a ∧ p ∉ A ∪ E ∧
      ∀ j : ℕ, a+2*(j:ℤ)=p → ¬m ∣ j := by
  have hbudget : 10*(n/100+8)+n/1000+n/2000 ≤ 110*n/1000 := by omega
  by_cases htwo : 2 ∣ m
  · let r : ℕ := if a%4=1 then 3 else 1
    have hr : r=1 ∨ r=4-1 := by dsimp [r]; split_ifs <;> omega
    have haodd := nonintegral ha (by decide : 2 ≤ 2)
    have hdiff : (r:ℤ) ≠ a%4 := by dsimp [r]; split_ifs <;> norm_num <;> omega
    let P := (window n).filter (fun p => 3*n < 2*p ∧ p%4=r)
    have hP : P ⊆ (window n).filter (fun p => 3*n < 2*p) := by
      intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
    obtain ⟨p,hp,hpr,hlo,hhi,hshort,hupper,hout⟩ :=
      prime_after_exclusions hn habs hP (hres 4 r (Or.inr rfl) hr) hA hEpos hE hbudget
    refine ⟨p,hpr,hlo,hhi,hshort,hupper,hout,?_⟩
    intro j hlin hd
    obtain ⟨t,ht⟩ := dvd_trans htwo hd
    have hpmod : p%4=r := (mem_filter.mp hp).2.2
    have hpmod' : (p:ℤ)%4=(r:ℤ) := by exact_mod_cast hpmod
    rw [ht,Int.natCast_mul] at hlin
    norm_num at hlin
    exact hdiff (by omega)
  by_cases hthree : 3 ∣ m
  · let r : ℕ := if a%3=1 then 2 else 1
    have hr : r=1 ∨ r=3-1 := by dsimp [r]; split_ifs <;> omega
    have hdiff : (r:ℤ) ≠ a%3 := by dsimp [r]; split_ifs <;> norm_num <;> omega
    let P := (window n).filter (fun p => 3*n < 2*p ∧ p%3=r)
    have hP : P ⊆ (window n).filter (fun p => 3*n < 2*p) := by
      intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
    obtain ⟨p,hp,hpr,hlo,hhi,hshort,hupper,hout⟩ :=
      prime_after_exclusions hn habs hP (hres 3 r (Or.inl rfl) hr) hA hEpos hE hbudget
    refine ⟨p,hpr,hlo,hhi,hshort,hupper,hout,?_⟩
    intro j hlin hd
    obtain ⟨t,ht⟩ := dvd_trans hthree hd
    have hpmod : p%3=r := (mem_filter.mp hp).2.2
    have hpmod' : (p:ℤ)%3=(r:ℤ) := by exact_mod_cast hpmod
    rw [ht,Int.natCast_mul] at hlin
    norm_num at hlin
    exact hdiff (by omega)
  let q := m.minFac
  have hq : q.Prime := minFac_prime (by omega)
  have hqm : q ∣ m := minFac_dvd m
  have hqsm : q ≤ n.sqrt := (minFac_le (by omega : 0 < m)).trans hsm
  have hq5 : 5 ≤ q := by
    have hp := hq.two_le
    have hq2 : q ≠ 2 := fun h => htwo (h ▸ hqm)
    have hq3 : q ≠ 3 := fun h => hthree (h ▸ hqm)
    have hq4 : q ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hq)
    omega
  let P := (window n).filter (fun p => 3*n < 2*p)
  let B := P.filter (fun p : ℕ => (p:ℤ) ≡ a [ZMOD (2*q:ℕ)])
  have hdata (p : ℕ) (hp : p ∈ B) :
      p.Prime ∧ 3*n < 2*p ∧ p ≤ 2*n ∧ (p:ℤ) ≡ a [ZMOD (2*q:ℕ)] := by
    obtain ⟨hP,hmod⟩ := mem_filter.mp hp
    obtain ⟨hw,hlo⟩ := mem_filter.mp hP
    obtain ⟨hi,hpr⟩ := mem_filter.mp hw
    exact ⟨hpr,hlo,(mem_Ioc.mp hi).2,hmod⟩
  have hB := prime_residue_product hn hq hq5 hqsm hdata
  have hBpos : ∀ p ∈ B, 1 ≤ p := fun p hp => (hdata p hp).1.pos
  have hBE : (∏ p ∈ B ∪ E,p) ≤ 2^(4251*n/10000+n/2000) := by
    calc
      _ ≤ (∏ p ∈ B,p)*(∏ p ∈ E,p) := product_union_le hBpos hEpos
      _ ≤ 2^(4251*n/10000)*2^(n/2000) := Nat.mul_le_mul hB hE
      _ = _ := by rw [pow_add]
  obtain ⟨p,hp,hpr,hlo,hhi,hshort,hupper,hout⟩ :=
    prime_after_exclusions hn habs (Subset.refl P) htotal hA
      (by intro p hp; rcases mem_union.mp hp with hb | he; exact hBpos p hb; exact hEpos p he)
      hBE (by omega)
  refine ⟨p,hpr,hlo,hhi,hshort,hupper,?_,?_⟩
  · intro h
    rcases mem_union.mp h with hA' | hE'
    · exact hout (mem_union_left _ hA')
    · exact hout (mem_union_right _ (mem_union_right _ hE'))
  intro j hlin hd
  obtain ⟨t,ht⟩ := dvd_trans hqm hd
  apply hout
  apply mem_union_right
  apply mem_union_left
  apply mem_filter.mpr
  refine ⟨hp,Int.modEq_iff_dvd.mpr ⟨-(t:ℤ),?_⟩⟩
  rw [← hlin,ht]
  push_cast
  ring

/-- Product lower bounds in the full upper window and its reduced
classes yield every block-factor avoidance test. -/
theorem avoiding_witness_of_products {a : ℤ} {n m r : ℕ} {E : Finset ℕ}
    (hn : 2^80 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hEpos : ∀ p ∈ E, 1 ≤ p) (hE : (∏ p ∈ E,p) ≤ 2^(n/2000))
    (hm : 2 ≤ m) (hmr : m ≤ r) (he : m*r=n)
    (htotal : 2^(527*n/1000) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p),p)
    (hres : ∀ d t : ℕ, (d=3 ∨ d=4) → (t=1 ∨ t=d-1) →
      2^(110*n/1000) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p ∧ p%d=t),p) :
    ∃ p j, Witness a 2 n p j ∧ 3*n < 2*p ∧ p ∉ E ∧
      2 ≤ j ∧ j+2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧ n < 2*j ∧ a+2*(j:ℤ)=p := by
  have hsm : m ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ hmr).trans_eq he)
  have hs : 1000 ≤ n.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
  let A := (range (m+1)).image fun i : ℕ => (a+2*(r:ℤ)*i).toNat
  have hA : A.card ≤ m+1 := card_image_le.trans (card_range _).le
  have hAE : A.card+4 ≤ 8*n.sqrt := by omega
  obtain ⟨p,hpr,hlo,hhi,hshort,hupper,hout,haway⟩ :=
    prime_avoiding_factor hn ha habs hm hsm hAE hEpos hE htotal hres
  obtain ⟨j,w,hj,hju,hjn,hlin⟩ :=
    HalfComposite.witness_of_prime (by omega) ha habs hpr hlo hhi hshort hupper
  refine ⟨p,j,w,hlo,fun h => hout (mem_union_right _ h),by omega,hju,
    haway j hlin,?_,hjn,hlin⟩
  rintro ⟨i,hi⟩
  have hil : i ≤ m := by
    by_contra! h
    have hd := Nat.mul_le_mul_left r h.le
    rw [Nat.mul_comm r m] at hd
    omega
  apply hout
  apply mem_union_left
  refine mem_image.mpr ⟨i,mem_range.mpr (by omega),?_⟩
  rw [hi,Int.natCast_mul,← mul_assoc] at hlin
  omega

theorem short_witness_of_products {a : ℤ} {n : ℕ} {E : Finset ℕ}
    (hn : 2^80 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hEpos : ∀ p ∈ E,1 ≤ p) (hE : (∏ p ∈ E,p) ≤ 2^(n/2000))
    (htotal : 2^(527*n/1000) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p),p) :
    ∃ p j, Witness a 2 n p j ∧ 3*n < 2*p ∧ p ∉ E ∧
      4*(n-j)+7 ≤ n ∧ j+2 ≤ n ∧ ¬(n-j) ∣ n ∧ n < 2*j ∧
      a+2*(j:ℤ)=p := by
  let U := (range (n.sqrt+1)).image (fun d => (a+2*((n-d:ℕ):ℤ)).toNat)
  let V := (range (n.sqrt+1)).image (fun d => (a+2*((n-n/d:ℕ):ℤ)).toNat)
  have hU : U.card ≤ n.sqrt+1 := card_image_le.trans (card_range _).le
  have hV : V.card ≤ n.sqrt+1 := card_image_le.trans (card_range _).le
  have hUV := card_union_le U V
  have hs : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  obtain ⟨p,j,w,hlo,hout,hj,hj',hjn,hlin⟩ :=
    witness_of_products hn ha habs (by omega : (U ∪ V).card+4 ≤ 8*n.sqrt)
      hEpos hE htotal
  refine ⟨p,j,w,hlo,fun h => hout (mem_union_right _ h),hj,hj',?_,hjn,hlin⟩
  intro hd
  apply hout
  apply mem_union_left
  have hjn' : j ≤ n := by omega
  by_cases hsmall : n-j ≤ n.sqrt
  · apply mem_union_left
    refine mem_image.mpr ⟨n-j,mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_sub_self hjn',hlin,Int.toNat_natCast]
  · have hquot : n/(n-j) ≤ n.sqrt := by
      by_contra! hquot
      have hm := Nat.mul_le_mul (show n.sqrt < n-j by omega) hquot
      rw [Nat.mul_div_cancel' hd] at hm
      exact (Nat.lt_succ_sqrt n).not_ge hm
    apply mem_union_right
    refine mem_image.mpr ⟨n/(n-j),mem_range.mpr (by omega),?_⟩
    rw [Nat.div_div_self hd (by omega : n ≠ 0),Nat.sub_sub_self hjn',hlin,
      Int.toNat_natCast]

end TaylorGalois.Primes.HalfHighLoss

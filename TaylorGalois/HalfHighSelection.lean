import TaylorGalois.HalfHighTrim
import TaylorGalois.HalfHighProgression

/-!
# Block-factor avoidance in the upper half-integral prime window

The small block factor is treated by reduced classes modulo four or
three, or by the quantitative progression bound for a prime divisor at
least five. The large block factor excludes only `sqrt n + 1` values.
The prime-product inputs are isolated here and discharged by the checked
factorial kernels in `HalfHighSupply`.
-/

namespace TaylorGalois.Primes.HalfHigh
open Nat Finset PrimeSupply Reciprocal
open scoped Classical

private theorem prime_avoiding_factor {a : ℤ} {n m : ℕ} {E : Finset ℕ}
    (hn : 2^80 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hm : 2 ≤ m) (hsm : m ≤ n.sqrt) (hE : E.card+4 ≤ 8*n.sqrt)
    (htotal : 2^(527*n/1000) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p),p)
    (hres : ∀ d r : ℕ, (d=3 ∨ d=4) → (r=1 ∨ r=d-1) →
      2^(110*n/1000) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p ∧ p%d=r),p) :
    ∃ p, p.Prime ∧ 3*n < 2*p ∧ p ≤ 2*n ∧
      3*(n:ℤ)+2*a+7 ≤ 2*p ∧ (p:ℤ)+4 ≤ 2*n+a ∧ p ∉ E ∧
      ∀ j : ℕ, a+2*(j:ℤ)=p → ¬m ∣ j := by
  have hbudget : 10*(n/100+8)+n/1000+0 ≤ 110*n/1000 := by omega
  have hempty : (∏ p ∈ (∅ : Finset ℕ),p) ≤ 2^0 := by simp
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
      prime_after_exclusions hn habs hP (hres 4 r (Or.inr rfl) hr) hE
        (by simp : ∀ p ∈ (∅ : Finset ℕ),1 ≤ p) hempty hbudget
    refine ⟨p,hpr,hlo,hhi,hshort,hupper,by simpa using hout,?_⟩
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
      prime_after_exclusions hn habs hP (hres 3 r (Or.inl rfl) hr) hE
        (by simp : ∀ p ∈ (∅ : Finset ℕ),1 ≤ p) hempty hbudget
    refine ⟨p,hpr,hlo,hhi,hshort,hupper,by simpa using hout,?_⟩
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
  obtain ⟨p,hp,hpr,hlo,hhi,hshort,hupper,hout⟩ :=
    prime_after_exclusions hn habs (Subset.refl P) htotal hE
      (fun p hp => (hdata p hp).1.pos) hB (by omega)
  refine ⟨p,hpr,hlo,hhi,hshort,hupper,fun h => hout (mem_union_left _ h),?_⟩
  intro j hlin hd
  obtain ⟨t,ht⟩ := dvd_trans hqm hd
  apply hout
  apply mem_union_right
  apply mem_filter.mpr
  refine ⟨hp,Int.modEq_iff_dvd.mpr ⟨-(t:ℤ),?_⟩⟩
  rw [← hlin,ht]
  push_cast
  ring

/-- Product lower bounds in the full upper window and its reduced
classes yield every block-factor avoidance test. -/
theorem avoiding_witness_of_products {a : ℤ} {n m r : ℕ} {E : Finset ℕ}
    (hn : 2^80 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hE : E.card ≤ n.sqrt/10+6) (hm : 2 ≤ m) (hmr : m ≤ r) (he : m*r=n)
    (htotal : 2^(527*n/1000) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p),p)
    (hres : ∀ d t : ℕ, (d=3 ∨ d=4) → (t=1 ∨ t=d-1) →
      2^(110*n/1000) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p ∧ p%d=t),p) :
    ∃ p j, Witness a 2 n p j ∧ 3*n < 2*p ∧ p ∉ E ∧
      2 ≤ j ∧ j+2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧ n < 2*j ∧ a+2*(j:ℤ)=p := by
  have hsm : m ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ hmr).trans_eq he)
  have hs : 1000 ≤ n.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
  let A := (range (m+1)).image fun i : ℕ => (a+2*(r:ℤ)*i).toNat
  have hA : A.card ≤ m+1 := card_image_le.trans (card_range _).le
  have hAE : (A ∪ E).card+4 ≤ 8*n.sqrt := by
    have := card_union_le A E
    omega
  obtain ⟨p,hpr,hlo,hhi,hshort,hupper,hout,haway⟩ :=
    prime_avoiding_factor hn ha habs hm hsm hAE htotal hres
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

end TaylorGalois.Primes.HalfHigh

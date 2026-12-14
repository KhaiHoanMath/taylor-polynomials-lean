import TaylorGalois.HalfSharperWindow

/-!
# All half-integral inertia indices after polynomial-weight exclusions

The block test uses the full prime window and one endpoint strip. The
short-cycle test uses the stronger high-window product. Both allow the
appendix's square-root exclusion budget from one million onward.
-/

namespace TaylorGalois.Primes.HalfSharper
open Nat Finset PrimeSupply Reciprocal Shift
open scoped Classical

private theorem middle_witness {a : ℤ} {n p : ℕ}
    (hn : 1000000 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hp : p ∈ window n) (hl : (n:ℤ)+a < p) (hu : (p:ℤ)+4 ≤ 2*n+a) :
    ∃ j,Witness a 2 n p j ∧ 2 ≤ j ∧ j+2 ≤ n ∧ n < 2*j ∧ a+2*(j:ℤ)=p := by
  obtain ⟨hp',hpr⟩ := mem_filter.mp hp
  obtain ⟨hplo,hphi⟩ := mem_Ioc.mp hp'
  have haodd := nonintegral ha (by decide)
  have hpodd := hpr.eq_two_or_odd
  have habs' : a ≤ (a.natAbs:ℤ) := Int.le_natAbs
  have habs'' : -a ≤ (a.natAbs:ℤ) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs : -a ≤ ((-a).natAbs:ℤ))
  let j := ((p:ℤ)-a).toNat/2
  have he : a+2*(j:ℤ) = p := by unfold j; omega
  have hj : j ≤ n := by omega
  have w : Witness a 2 n p j := by
    refine ⟨hpr,by omega,?_,by omega,hj,1,?_,by omega⟩
    · rw [Int.natCast_dvd_natCast]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    · intro h
      rw [Int.natCast_dvd] at h
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by simp; omega) h
  exact ⟨j,w,by omega,by omega,by omega,he⟩

theorem avoiding_witness {a : ℤ} {n m r : ℕ} {E : Finset ℕ}
    (hn : 1000000 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hE : E.card ≤ n.sqrt/10+1) (hm : 2 ≤ m) (hmr : m ≤ r) (he : m*r=n) :
    ∃ p j,Witness a 2 n p j ∧ p ∉ E ∧ 2 ≤ j ∧ j+2 ≤ n ∧
      ¬m ∣ j ∧ ¬r ∣ j ∧ n < 2*j ∧ a+2*(j:ℤ)=p := by
  have hsm : m ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ hmr).trans_eq he)
  let A := (range (m+1)).image fun i : ℕ => (a+2*(r:ℤ)*i).toNat
  have hA : A.card ≤ m+1 := card_image_le.trans (card_range _).le
  have hAE : (A ∪ E).card ≤ n.sqrt+n.sqrt/10+2 :=
    (card_union_le _ _).trans (by omega)
  obtain ⟨p,hw,haway,hl,hu,hout⟩ := retained_outside hn habs hm hsm hAE
  obtain ⟨j,w,hj,hju,hjl,hlin⟩ := middle_witness hn ha habs hw hl hu
  refine ⟨p,j,w,fun h => hout (mem_union_right _ h),hj,hju,?_,?_,hjl,hlin⟩
  · rintro ⟨i,hi⟩
    apply haway i
    rw [← hlin,hi,Int.natCast_mul,mul_assoc]
  · rintro ⟨i,hi⟩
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

theorem short_witness {a : ℤ} {n : ℕ} {E : Finset ℕ}
    (hn : 1000000 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hE : E.card ≤ n.sqrt/10+6) :
    ∃ p j,Witness a 2 n p j ∧ 3*n < 2*p ∧ p ∉ E ∧
      4*(n-j)+7 ≤ n ∧ j+2 ≤ n ∧ ¬(n-j) ∣ n ∧ n < 2*j ∧ a+2*(j:ℤ)=p := by
  let U := (range (n.sqrt+1)).image (fun d => (a+2*((n-d:ℕ):ℤ)).toNat)
  let V := (range (n.sqrt+1)).image (fun d => (a+2*((n-n/d:ℕ):ℤ)).toNat)
  have hU : U.card ≤ n.sqrt+1 := card_image_le.trans (card_range _).le
  have hV : V.card ≤ n.sqrt+1 := card_image_le.trans (card_range _).le
  have hA : (E ∪ (U ∪ V)).card ≤ 2*n.sqrt+n.sqrt/10+16 := by
    have hUV := card_union_le U V
    have hEU := card_union_le E (U ∪ V)
    omega
  obtain ⟨p,hpr,hlo,hhi,hshort,hupper,hout⟩ := high_outside hn habs hA
  obtain ⟨j,w,hj,hj',hjn,hlin⟩ :=
    HalfComposite.witness_of_prime hn ha habs hpr hlo hhi hshort hupper
  have hpB : p ∉ U ∪ V := fun h => hout (mem_union_right _ h)
  refine ⟨p,j,w,hlo,fun h => hout (mem_union_left _ h),hj,hj',?_,hjn,hlin⟩
  intro hd
  apply hpB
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
    rw [Nat.div_div_self hd (by omega : n ≠ 0),Nat.sub_sub_self hjn',hlin,Int.toNat_natCast]

end TaylorGalois.Primes.HalfSharper

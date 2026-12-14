import TaylorGalois.HalfCompositeWindow
import TaylorGalois.InertiaShiftBounds

/-!
# Unrestricted short-cycle witnesses in the upper half-integral window

Above `2^80`, the bad complementary divisors occupy at most `2√n + 2`
possible primes. Their product fits the exceptional-product budget of the
upper-window selection theorem. Thus the short-cycle test does not require
any support condition on the prime factors of the degree.

The remaining block-factor test is separate: it must avoid a prescribed
small residue class among the primes above `3n/2`.
-/

namespace TaylorGalois.Primes.HalfHighShort
open Nat Finset PrimeSupply Reciprocal
open scoped Classical

/-- An upper-window short-cycle witness, with no restriction on the prime
factors of `n`. The exceptional set may have `√n/10 + 6` members. -/
theorem short_witness {a : ℤ} {n : ℕ} {E : Finset ℕ}
    (hn : 2^80 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hE : E.card ≤ n.sqrt/10+6) :
    ∃ p j, Witness a 2 n p j ∧ 3*n < 2*p ∧ p ∉ E ∧
      4*(n-j)+7 ≤ n ∧ j+2 ≤ n ∧ ¬(n-j) ∣ n ∧ n < 2*j ∧
      a+2*(j:ℤ)=p := by
  let U := (range (n.sqrt+1)).image (fun d => (a+2*((n-d:ℕ):ℤ)).toNat)
  let V := (range (n.sqrt+1)).image (fun d => (a+2*((n-n/d:ℕ):ℤ)).toNat)
  let B := (window n).filter (fun p => p ∈ U ∪ V)
  have hU : U.card ≤ n.sqrt+1 := card_image_le.trans (card_range _).le
  have hV : V.card ≤ n.sqrt+1 := card_image_le.trans (card_range _).le
  have hBsub : B ⊆ U ∪ V := fun p hp => (mem_filter.mp hp).2
  have hBc : B.card ≤ 2*n.sqrt+2 :=
    (card_le_card hBsub).trans ((card_union_le U V).trans (by omega))
  have hs : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hBprod : (∏ p ∈ B,p) ≤ 2^(2*(n/1500)) := by
    apply (Shift.small_set_bound hn (filter_subset _ _) (by omega : B.card ≤ 8*n.sqrt)).trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hBpos (p : ℕ) (hp : p ∈ B) : 1 ≤ p :=
    (mem_filter.mp (mem_filter.mp hp).1).2.pos
  obtain ⟨p,hpr,hlo,hhi,hshort,hupper,hout⟩ :=
    HalfComposite.exists_prime_outside_cost (by omega) habs hE hBpos hBprod
  obtain ⟨j,w,hj,hj',hjn,hlin⟩ :=
    HalfComposite.witness_of_prime (by omega) ha habs hpr hlo hhi hshort hupper
  have hpwin : p ∈ window n := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hhi⟩,hpr⟩
  have hpB : p ∉ B := fun h => hout (mem_union_right _ h)
  refine ⟨p,j,w,hlo,fun h => hout (mem_union_left _ h),hj,hj',?_,hjn,hlin⟩
  intro hd
  apply hpB
  apply mem_filter.mpr
  refine ⟨hpwin,?_⟩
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

/-- The exact `2C` margin is sufficient for the short-cycle test in every
degree at least `2^80`. The selected prime also lies above `3n/2`. -/
theorem short_witness_at_margin {a : ℤ} {n : ℕ} {E : Finset ℕ} {C : ℝ}
    (hn : 2^80 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hE : E.card ≤ n.sqrt/10+6) (hC : 2*C ≤ (n:ℝ)) :
    ∃ p j, Witness a 2 n p j ∧ 3*n < 2*p ∧ (n:ℝ)+C < p ∧ p ∉ E ∧
      4*(n-j)+7 ≤ n ∧ j+2 ≤ n ∧ ¬(n-j) ∣ n ∧ n < 2*j ∧
      a+2*(j:ℤ)=p := by
  obtain ⟨p,j,w,hp,hE',hshort,hj,hdiv,hjn,hlin⟩ := short_witness hn ha habs hE
  have hpC : (n:ℝ)+C < p := by
    have : (3:ℝ)*n < 2*p := by exact_mod_cast hp
    linarith
  exact ⟨p,j,w,hp,hpC,hE',hshort,hj,hdiv,hjn,hlin⟩

end TaylorGalois.Primes.HalfHighShort

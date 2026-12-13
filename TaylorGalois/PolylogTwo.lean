import TaylorGalois.PolylogTwoDiscr
import TaylorGalois.PolylogSymmetric
import TaylorGalois.Primes

/-!
# The prime two and the odd-square degrees

The calculation works for every n ≡ 1 mod 8 with n > 1. For
alternating containment we apply two incompatible Newton polygons
at primes in the upper half. The elementary three-prime bound
covers all n ≥ 49, with explicit choices below this cutoff.
-/

namespace TaylorGalois.Polylog.Two
open Polynomial Reciprocal Central

variable {n p : ℕ}

private theorem pair (hn : n%8=1) (hgt : 1 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < 2*p ∧ p < q ∧ q < n ∧ p+3 ≤ n := by
  by_cases h : 49 ≤ n
  · obtain ⟨p,q,r,hp,hq,_,h₁,h₂,h₃,h₄⟩ := Primes.three (show 24 ≤ n/2 by omega)
    exact ⟨p,q,hp,hq,by omega,h₂,by omega,by omega⟩
  rcases (show n=9 ∨ n=17 ∨ n=25 ∨ n=33 ∨ n=41 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact ⟨5,7,by decide⟩
  · exact ⟨11,13,by decide⟩
  · exact ⟨13,17,by decide⟩
  · exact ⟨17,19,by decide⟩
  · exact ⟨23,29,by decide⟩

private theorem polygon (hp : p.Prime) (hl : n < 2*p) (hr : p < n) :
    TwoEdge (@pOrder p ⟨hp⟩) (L 1 1 n) p := by
  let : Fact p.Prime := ⟨hp⟩
  have hw : Test 1 1 n p p := ⟨hp,by decide,hp.one_lt,hr,by omega,.inl rfl,by simp⟩
  have hg : Shape (pOrder p) (L 1 1 n) p p 1 n 1 := by
    simpa only [Polynomial.map_id] using hw.toShape one_ne_zero (RingHom.id ℚ)
      (pOrder p) (e:=1) (by decide) (fun z _ => by simp [pOrder])
  refine ⟨hg.all_ne _ (Nat.zero_le _),?_,hg.leading.le,hg.all_ne p hr.le,?_,?_⟩
  · rw [hg.values _ (Nat.zero_le _),if_neg (by have := hp.pos;omega : ¬(0=p ∨ 0=p))]
  · rw [hg.values _ hr.le,if_pos (Or.inl rfl)]
    norm_num
  · intro i hip hi
    rw [hg.values _ ((le_natDegree_of_ne_zero hi).trans_eq hg.deg),
      if_neg (by tauto : ¬(i=p ∨ i=p))]

theorem alternating (hn : n%8=1) (hgt : 1 < n) :
    Irreducible (L 1 1 n) ∧ alt (L 1 1 n) ≤ image (L 1 1 n) := by
  classical
  let f := L 1 1 n
  let hsplit : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  obtain ⟨p,q,hp,hq,hl,hm,hr,hJ⟩ := pair hn hgt
  let : Fact p.Prime := ⟨hp⟩
  have h₁ := polygon hp hl (hm.trans hr)
  have h₂ := polygon hq (by omega : n<2*q) hr
  have hd : (L 1 1 n).natDegree = n := degree one_ne_zero _ _
  have hi := h₁.irreducible h₂ hm.ne (by omega)
  refine ⟨hi,(gal_alternating_iff_large_prime_dvd (E:=f.SplittingField)
    f hi hi.separable hp ?_ ?_).mpr h₁.dvd_gal⟩ <;> unfold f <;> omega

/-- J is the largest power of two at most n. -/
def J (n : ℕ) := 2^(Nat.log 2 n)

private theorem dyadic (hn : n%8=1) (hgt : 1 < n) : ∃ d, Window n d ∧ J n = 4*d := by
  have h₁ := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  have h₃ := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^3 ≤ n by omega)
  let a := Nat.log 2 n - 3
  let d := 2^(a+1)
  have he : J n = 4*d := by
    unfold J d
    rw [show Nat.log 2 n = (a+1)+2 by unfold a;omega,pow_add _ _ 2]
    ring
  change J n ≤ n at h₁
  rw [pow_succ] at h₂
  change n < J n*2 at h₂
  exact ⟨d,⟨⟨a,rfl⟩,by omega,by omega⟩,he⟩

/-- At most the interval 3J/2 < n < 7J/4 can contain an exception. -/
theorem symmetric (hn : n%8=1) (hgt : 1 < n)
    (hout : ¬ (3*J n < 2*n ∧ 4*n < 7*J n)) :
    image (L 1 1 n) = ⊤ := by
  classical
  let f := L 1 1 n
  let hsplit : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  obtain ⟨hi,ha⟩ := alternating hn hgt
  have hd : 0 < f.natDegree := by unfold f;rw [degree one_ne_zero];omega
  refine (@Sign.galois_image_of_alternating_containment
    ℚ f.SplittingField _ _ _ _ f hsplit _ hi.separable hd ha).2 ?_
  intro hs
  obtain ⟨d,w,he⟩ := dyadic hn hgt
  have := obstruction hn w hs
  omega

/-- The odd-square assertion of the remark following Proposition 4.24. -/
theorem odd_square_symmetric (ho : Odd n) (hs : IsSquare n) (hgt : 1 < n)
    (hout : ¬ (3*J n < 2*n ∧ 4*n < 7*J n)) :
    image (L 1 1 n) = ⊤ := by
  apply symmetric _ hgt hout
  obtain ⟨m,rfl⟩ := (isSquare_iff_exists_sq _).mp hs
  rw [pow_two] at ho
  exact odd_square _ (Nat.odd_mul.mp ho).1

end TaylorGalois.Polylog.Two

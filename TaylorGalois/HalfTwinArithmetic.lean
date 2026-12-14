import TaylorGalois.HalfBlockSelection
import Mathlib.Tactic.Linarith

/-!
# Consecutive inertia indices from finite twin-prime certificates

Two primes separated by two give consecutive half-integral indices.
No integer at least two divides both. A common interval of width less
than six times a lower bound for the larger block factor contains at
most three indices divisible by that factor.
-/

namespace TaylorGalois.Primes.HalfTwin
open Finset HalfBlock
open scoped Classical

theorem twin_avoids {a : ℤ} {p j k m : ℕ} (hm : 2 ≤ m)
    (hj : a+2*(j:ℤ)=p) (hk : a+2*(k:ℤ)=p+2) :
    ¬m ∣ j ∨ ¬m ∣ k := by
  have he : k=j+1 := by omega
  by_cases h : m ∣ j
  · right
    intro h'
    rw [he] at h'
    have h' : m ∣ 1 := (Nat.dvd_add_iff_right h).mpr h'
    have := Nat.le_of_dvd (by decide : 0 < 1) h'
    omega
  · exact Or.inl h

theorem select_twins {a : ℤ} {m : ℕ} {j : ℕ → ℕ} {P : Finset (ℕ × ℕ)}
    (hm : 2 ≤ m) (hsep : Separated P)
    (htwin : ∀ x ∈ P, x.1+2=x.2)
    (hind : ∀ p ∈ endpoints P, a+2*(j p:ℤ)=p) :
    ∃ S : Finset ℕ, S.card=P.card ∧ S ⊆ endpoints P ∧ ∀ p ∈ S, ¬m ∣ j p := by
  let f (x : ℕ × ℕ) := if m ∣ j x.1 then x.2 else x.1
  have hf (x : ℕ × ℕ) (hx : x ∈ P) : f x ∈ endpoints P ∧ ¬m ∣ j (f x) := by
    have hx₁ : x.1 ∈ endpoints P := mem_union_left _ (mem_image.mpr ⟨x,hx,rfl⟩)
    have hx₂ : x.2 ∈ endpoints P := mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩)
    have hk : a+2*(j x.2:ℤ) = (x.1:ℤ)+2 := by
      rw [hind x.2 hx₂,← htwin x hx]
      push_cast
      rfl
    have hnot := twin_avoids hm (hind x.1 hx₁) hk
    by_cases h : m ∣ j x.1
    · simpa only [f,if_pos h] using And.intro hx₂ (hnot.resolve_left (not_not.mpr h))
    · simpa only [f,if_neg h] using And.intro hx₁ h
  have hinj : Set.InjOn f P := by
    intro x hx y hy he
    by_cases hx' : m ∣ j x.1 <;> by_cases hy' : m ∣ j y.1 <;>
      simp only [f,hx',hy',if_true,if_false] at he <;>
      first
      | exact hsep x hx y hy (Or.inl he)
      | exact hsep x hx y hy (Or.inr (Or.inl he))
      | exact hsep x hx y hy (Or.inr (Or.inr (Or.inl he)))
      | exact hsep x hx y hy (Or.inr (Or.inr (Or.inr he)))
  refine ⟨P.image f,card_image_of_injOn hinj,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (hf x hx).1
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (hf x hx).2

theorem card_multiples_le_three {a : ℤ} {lo s r : ℕ}
    {S : Finset ℕ} {j : ℕ → ℕ} (hs : 0<s) (hr : s≤r)
    (hwin : ∀ p ∈ S,lo≤p ∧ p<lo+6*s)
    (hind : ∀ p ∈ S,a+2*(j p:ℤ)=p) :
    (S.filter fun p => r ∣ j p).card≤3 := by
  let T := S.filter fun p => r ∣ j p
  have hmap (p : ℕ) (hp : p ∈ T) : (p-lo)/(2*s) ∈ range 3 := by
    have h := hwin p (mem_filter.mp hp).1
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<2*s)).mpr
    omega
  have hinj : Set.InjOn (fun p : ℕ => (p-lo)/(2*s)) T := by
    intro p hp q hq heq
    dsimp only at heq
    obtain ⟨hpS,hpr⟩ := mem_filter.mp hp
    obtain ⟨hqS,hqr⟩ := mem_filter.mp hq
    have hpw := hwin p hpS
    have hqw := hwin q hqS
    have hpm := Nat.mod_lt (p-lo) (by omega : 0<2*s)
    have hqm := Nat.mod_lt (q-lo) (by omega : 0<2*s)
    have hpd := Nat.mod_add_div (p-lo) (2*s)
    have hqd := Nat.mod_add_div (q-lo) (2*s)
    rw [heq] at hpd
    have hcong : p ≡ q [MOD 2*r] := by
      apply Nat.modEq_iff_dvd.mpr
      obtain ⟨v,hv⟩ := hpr
      obtain ⟨w,hw⟩ := hqr
      have hpe := hind p hpS
      have hqe := hind q hqS
      refine ⟨(w:ℤ)-v,?_⟩
      push_cast
      rw [hv] at hpe
      rw [hw] at hqe
      push_cast at hpe hqe
      nlinarith only [hpe,hqe]
    rcases lt_trichotomy p q with hlt | he | hlt
    · have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hcong.dvd'
      omega
    · exact he
    · have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hcong.symm.dvd'
      omega
  simpa using card_le_card_of_injOn (fun p : ℕ => (p-lo)/(2*s)) hmap hinj

structure PairData (L U : ℕ) where
  s : ℕ
  lo : ℕ
  pairs : Finset (ℕ × ℕ)
  positive : 0<s
  square : s*s≤L
  count : 5≤pairs.card
  separated : Separated pairs
  valid : ∀ x ∈ pairs, x.1.Prime ∧ x.2.Prime ∧ x.1+2=x.2 ∧
    3*U<2*x.1 ∧ 100*x.2+1000≤199*L ∧ lo≤x.1 ∧ x.2<lo+6*s

theorem PairData.endpoint_valid {L U : ℕ} (D : PairData L U)
    {p : ℕ} (hp : p ∈ endpoints D.pairs) :
    p.Prime ∧ 3*U<2*p ∧ 100*p+1000≤199*L ∧ D.lo≤p ∧ p<D.lo+6*D.s := by
  rcases mem_union.mp hp with h | h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have h := D.valid x hx
    exact ⟨h.1,by omega,by omega,by omega,by omega⟩
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have h := D.valid x hx
    exact ⟨h.2.1,by omega,by omega,by omega,by omega⟩

theorem PairData.survivors {L U n m r : ℕ} (D : PairData L U)
    {a : ℤ} {j : ℕ → ℕ} (hL : L≤n) (hm : 2≤m) (hmr : m≤r) (he : m*r=n)
    (hind : ∀ p ∈ endpoints D.pairs,a+2*(j p:ℤ)=p) :
    ∃ S : Finset ℕ,1<S.card ∧ S ⊆ endpoints D.pairs ∧
      ∀ p ∈ S,¬m ∣ j p ∧ ¬r ∣ j p := by
  obtain ⟨S,hc,hsub,hnot⟩ := select_twins hm D.separated
    (fun x hx => (D.valid x hx).2.2.1) hind
  have hsr : D.s≤r := Nat.mul_self_le_mul_self_iff.mp
    (D.square.trans (hL.trans (he ▸ Nat.mul_le_mul_right r hmr)))
  let B := S.filter fun p => r ∣ j p
  have hB : B.card≤3 := card_multiples_le_three D.positive hsr
    (fun p hp => (D.endpoint_valid (hsub hp)).2.2.2)
    (fun p hp => hind p (hsub hp))
  refine ⟨S\B,?_,sdiff_subset.trans hsub,?_⟩
  · have := card_sdiff_add_card_inter S B
    have := card_le_card (inter_subset_right (s₁:=S) (s₂:=B))
    have := D.count
    omega
  · intro p hp
    obtain ⟨hpS,hpout⟩ := mem_sdiff.mp hp
    exact ⟨hnot p hpS,fun h => hpout (mem_filter.mpr ⟨hpS,h⟩)⟩

/-- Constant-size data for unweighted rows; no polynomial exclusions. -/
structure DegreeBlock (L U : ℕ) where
  short : HalfBlock.ShortData L U 2
  pairs : PairData L U

end TaylorGalois.Primes.HalfTwin

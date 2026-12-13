import TaylorGalois.PrimeSupplyBudgetMain
import TaylorGalois.InertiaSupply

/-!
# Explicit prime exclusions for half-integral sections

At the elementary cutoff, a row with denominator two may lose as many
as ⌊√n⌋−2 witness primes. For the block test we use the shifted
progression estimate with a larger forbidden set. For the short-cycle
test the divisors of n account for at most 2(⌊√n⌋+1) indices.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Finset Primes Primes.Shift
open scoped Classical

variable {a : ℤ} {b c n m r p j : ℕ} {u : ℕ → ℚ} {E : Finset ℕ}

/-- Each prime excludes at most one witness index. -/
private theorem indices_of_exclusions (a : ℤ) (b n : ℕ) (E : Finset ℕ) :
    ∃ s : Finset ℕ, s.card ≤ E.card ∧ ∀ p j, Witness a b n p j → j ∉ s → p ∉ E := by
  let f := fun p ↦ if h : ∃ j, Witness a b n p j then h.choose else 0
  refine ⟨E.image f,card_image_le,?_⟩
  intro p j w hj hp
  apply hj
  refine mem_image.mpr ⟨p,hp,?_⟩
  have h : ∃ j, Witness a b n p j := ⟨j,w⟩
  rw [show f p = h.choose by unfold f; rw [dif_pos h]]
  by_contra hne
  obtain ⟨c,_,he⟩ := h.choose_spec.special
  exact w.not_dvd h.choose_spec.le hne (he.symm ▸ dvd_mul_left _ _)

/-- Explicit irreducibility with at most ⌊√n⌋−2 excluded primes, in
every denominator. Only the three vertices need to be units. -/
theorem irreducible_of_card (F : Type*) [Field F] [NumberField F]
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b c ≤ n)
    (hF : UnramifiedAbove F n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hc : E.card + 2 ≤ n.sqrt)
    (hw : ∀ p j, n+c < p → p ∉ E → Witness a b n p j → GoodWeights n p j u) :
    Irreducible ((row a b n u).map (Rat.castHom F)) := by
  obtain ⟨s,hs,hg⟩ := indices_of_exclusions a b n E
  obtain ⟨p,j,hp,hj,wp⟩ := witness_outside h hb hn s (by omega)
  have hs' : (insert j (insert (n-j) s)).card ≤ n.sqrt := by
    have := card_insert_le (n-j) s
    have := card_insert_le j (insert (n-j) s)
    omega
  obtain ⟨q,k,hq,hk,wq⟩ := witness_outside h hb hn _ hs'
  simp only [mem_insert,not_or] at hk
  have := wp.le
  exact weighted_irreducible F wp wq (by omega) (by omega) hF hu
    (hw _ _ hp (hg _ _ wp hj) wp) (hw _ _ hq (hg _ _ wq hk.2.2) wq)

private theorem short_after_exclusions
    (h : a.natAbs.Coprime b) (hb : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 6)
    (hn : bound a b c ≤ n) (hc : E.card + 2 ≤ n.sqrt) :
    ∃ j, 4*(n-j)+7 ≤ n ∧ j+2 ≤ n ∧ ¬ (n-j) ∣ n ∧
      ∃ p, Witness a b n p j ∧ n+c < p ∧ p ∉ E := by
  obtain ⟨s,hs,hg⟩ := indices_of_exclusions a b n E
  let S := (range (n.sqrt+1)).image (fun d ↦ n-d)
  let T := (range (n.sqrt+1)).image (fun d ↦ n-n/d)
  have hS : S.card ≤ n.sqrt+1 := card_image_le.trans (card_range _).le
  have hT : T.card ≤ n.sqrt+1 := card_image_le.trans (card_range _).le
  have hu : ((s ∪ S) ∪ T).card ≤ 3*n.sqrt := by
    have := card_union_le s S
    have := card_union_le (s ∪ S) T
    omega
  obtain ⟨p,j,w,hp,hj,hnot⟩ := Terminal.outside h hb hn _ hu
  simp only [mem_union,not_or] at hnot
  have hw := w.le
  have hbig : n.sqrt < n-j := by
    by_contra! hsmall
    exact hnot.1.2 (mem_image.mpr ⟨n-j,mem_range.mpr (by omega),Nat.sub_sub_self hw⟩)
  refine ⟨j,hj,by omega,?_,p,w,hp,hg _ _ w hnot.1.1⟩
  intro hd
  have hsmall : n / (n-j) ≤ n.sqrt := by
    by_contra! hl
    have hh := Nat.mul_le_mul hbig hl
    rw [Nat.mul_div_cancel' hd] at hh
    exact (Nat.lt_succ_sqrt n).not_ge hh
  apply hnot.2
  refine mem_image.mpr ⟨n / (n-j),mem_range.mpr (by omega),?_⟩
  rw [Nat.div_div_self hd (by omega),Nat.sub_sub_self hw]


/-- Product of the primes lost over one end of the window. -/
private theorem endpoint_cost {x L D : ℕ} (hx : 0 < x) (hL : L ≤ n)
    (hD : x+L ≤ D*L) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p ∈ window n ∧ x ≤ p ∧ p < x+L) :
    (∏ p ∈ s, p) ≤ (D*3)^L := by
  have hcast (i : ℕ) : (x:ℤ) + ((1:ℕ):ℤ) * (i:ℤ) = ((x+i:ℕ):ℤ) := by simp
  rw [← one_mul D]
  apply large_factors_upper (a:=(x:ℤ)) (by decide)
  · intro i hi
    rw [hcast,Int.natAbs_natCast]
    omega
  · intro p hp
    obtain ⟨hw,hl,hh⟩ := hs p hp
    have := mem_Ioc.mp (mem_filter.mp hw).1
    refine ⟨(mem_filter.mp hw).2,by omega,p-x,by omega,?_⟩
    rw [hcast,Nat.add_sub_of_le hl]

/-- After trimming both ends and avoiding one congruence class there
is still room for 8√n exclusions, including the larger block factor. -/
private theorem retained_outside (hn : bound a 2 c ≤ n) (hm : 2 ≤ m)
    (hsm : m ≤ n.sqrt) {A : Finset ℕ} (hA : A.card ≤ 8*n.sqrt) :
    ∃ p ∈ window n, Away a m p ∧ n+c < p ∧ p+a.natAbs+6 < 2*n ∧ p ∉ A := by
  unfold bound at hn
  have h₀ : 2^80 ≤ n := by omega
  let s := (window n).filter fun p ↦ Away a m p
  let t := s.filter fun p ↦ ¬p ≤ n+c
  let w := t.filter fun p ↦ ¬2*n ≤ p+a.natAbs+6
  let L := n/100+8
  have hL : L ≤ n := by unfold L; omega
  have h₁ : (∏ p ∈ s.filter (fun p ↦ p ≤ n+c), p) ≤ (2^9)^L := by
    apply le_trans _ (Nat.pow_le_pow_left (by decide : 102*3 ≤ 2^9) L)
    apply endpoint_cost (x:=n) (by omega) hL (by unfold L; omega)
    intro p hp
    obtain ⟨hs,hupper⟩ := mem_filter.mp hp
    have hw := (mem_filter.mp hs).1
    have := mem_Ioc.mp (mem_filter.mp hw).1
    exact ⟨hw,by omega,by unfold L; omega⟩
  have h₂ : (∏ p ∈ t.filter (fun p ↦ 2*n ≤ p+a.natAbs+6), p) ≤ (2^10)^L := by
    apply le_trans _ (Nat.pow_le_pow_left (by decide : 200*3 ≤ 2^10) L)
    apply endpoint_cost (x:=2*n+1-L) (by omega) hL (by unfold L; omega)
    intro p hp
    obtain ⟨ht,hlower⟩ := mem_filter.mp hp
    have hw := (mem_filter.mp (mem_filter.mp ht).1).1
    have := mem_Ioc.mp (mem_filter.mp hw).1
    exact ⟨hw,by unfold L; omega,by omega⟩
  by_contra! h
  have hsub : w ⊆ A := by
    intro p hp
    obtain ⟨ht,hu⟩ := mem_filter.mp hp
    obtain ⟨hs,hl⟩ := mem_filter.mp ht
    obtain ⟨hw,ha⟩ := mem_filter.mp hs
    exact h p hw ha (by omega) (by omega)
  have h₃ : (∏ p ∈ w, p) ≤ 2^(n/1000) := by
    apply small_set_bound h₀
    · exact (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))
    · exact (card_le_card hsub).trans hA
  have hmain : 2^(193*n/1000) < ∏ p ∈ s, p := product_away h₀ a hm hsm
  apply hmain.not_ge
  rw [← prod_filter_mul_prod_filter_not s (fun p ↦ p ≤ n+c)]
  have ht : (∏ p ∈ t, p) ≤ (2^10)^L * 2^(n/1000) := by
    rw [← prod_filter_mul_prod_filter_not t (fun p ↦ 2*n ≤ p+a.natAbs+6)]
    exact Nat.mul_le_mul h₂ h₃
  apply le_trans (Nat.mul_le_mul h₁ ht)
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold L
  omega

theorem half_tests_of_card (h : a.natAbs.Coprime 2) (hn : bound a 2 c ≤ n)
    (hc : E.card + 2 ≤ n.sqrt) :
    Inertia.Tests (fun j ↦ ∃ p, Witness a 2 n p j ∧ n+c < p ∧ p ∉ E) n := by
  refine ⟨short_after_exclusions h (.inl rfl) hn hc,?_⟩
  intro m r hm hmr he
  have hsm : m ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ hmr).trans_eq he)
  let A := (range (m+1)).image fun i : ℕ ↦ (a+2*(r:ℤ)*i).toNat
  have hA : A.card ≤ m+1 := card_image_le.trans (card_range _).le
  have hAE : (A ∪ E).card ≤ 8*n.sqrt := (card_union_le _ _).trans (by omega)
  obtain ⟨p,hw,haway,hl,hu,hout⟩ := retained_outside hn hm hsm hAE
  obtain ⟨hmem,hpr⟩ := mem_filter.mp hw
  have := mem_Ioc.mp hmem
  have hnd := nonintegral h (by decide)
  have := hpr.eq_two_or_odd
  have hmin : 100*a.natAbs ≤ n := by unfold bound at hn; omega
  let j := ((p:ℤ)-a).toNat/2
  have hj : (p:ℤ) = a + 2*j := by unfold j; omega
  have w : Witness a 2 n p j := by
    refine ⟨hpr,by omega,?_,by omega,by omega,1,?_,by push_cast; omega⟩
    · rw [Int.natCast_dvd_natCast]
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · intro hd
      rw [Int.natCast_dvd] at hd
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by simp; omega) hd
  refine ⟨j,by omega,by omega,?_,?_,p,w,hl,fun h' ↦ hout (mem_union_right _ h')⟩
  · rintro ⟨i,hi⟩
    apply haway i
    rw [hj,hi,Int.natCast_mul,mul_assoc]
  · rintro ⟨i,hi⟩
    have hil : i ≤ m := by
      by_contra! h
      have hd := Nat.mul_le_mul_left r h.le
      rw [Nat.mul_comm r m] at hd
      omega
    apply hout
    apply mem_union_left
    refine mem_image.mpr ⟨i,mem_range.mpr (by omega),?_⟩
    rw [hi,Int.natCast_mul,← mul_assoc] at hj
    omega

/-- Explicit half-integral group theorem at max(2^80,100|a|,100c),
assuming the primes above n are unramified. -/
theorem half_group_of_card (F : Type*) [Field F] [NumberField F]
    (h : a.natAbs.Coprime 2) (hn : bound a 2 c ≤ n)
    (hF : UnramifiedAbove F n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hc : E.card + 2 ≤ n.sqrt)
    (hw : ∀ p j, n+c < p → p ∉ E → Witness a 2 n p j → GoodWeights n p j u) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  have hi := irreducible_of_card F h (by decide) hn hF hu hc hw
  exact ⟨hi,large_image_of_tests F (by unfold bound at hn; omega) hF hu hi
    (half_tests_of_card h hn hc) hw⟩

end TaylorGalois.Reciprocal

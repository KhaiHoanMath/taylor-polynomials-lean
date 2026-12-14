import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# A fixed small gap in sets of positive upper density

Partition an initial interval into blocks of a fixed length. Every
point except a block minimum is the upper endpoint of a pair with gap
smaller than the block length. Counting these pairs gives an explicit
finite estimate, then extracts one frequently abundant fixed gap.
This is the elementary close-pair step used before the character
argument for square discriminants; no character estimate is assumed.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag.ClosePairs
open Finset Filter
open scoped Classical BigOperators

/-- The number of pairs in `S` with prescribed positive displacement. -/
def pairCount (S : Finset ℕ) (h : ℕ) : ℕ :=
  (S.filter (fun n => n+h ∈ S)).card

/-- A block-minimum cover controls a set by its small-gap pairs. -/
theorem card_le_block_pairs (S : Finset ℕ) (X H : ℕ)
    (hS : S ⊆ Icc 0 X) (hH : 0 < H) :
    S.card ≤ X/H+1 + ∑ h ∈ Icc 1 (H-1), pairCount S h := by
  let T := S.filter (fun n => ∀ m ∈ S, m/H=n/H → n≤m)
  let P := fun h => (S.filter (fun n => n+h∈S)).image (fun n => n+h)
  have hT : T.card ≤ X/H+1 := by
    calc
      _ ≤ (range (X/H+1)).card := by
        apply card_le_card_of_injOn (fun n : ℕ => n/H)
        · intro n hn
          apply mem_range.mpr
          have hnS := (mem_filter.mp hn).1
          have hnX := (mem_Icc.mp (hS hnS)).2
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hnX)
        · intro a ha b hb hab
          obtain ⟨haS,haT⟩ := mem_filter.mp ha
          obtain ⟨hbS,hbT⟩ := mem_filter.mp hb
          exact Nat.le_antisymm (haT b hbS hab.symm) (hbT a haS hab)
      _ = _ := card_range _
  have hcover : S ⊆ T ∪ (Icc 1 (H-1)).biUnion P := by
    intro n hn
    apply mem_union.mpr
    by_cases hnT : n ∈ T
    · exact Or.inl hnT
    · right
      have hfail : ¬ ∀ m ∈ S, m/H=n/H → n≤m := by
        intro h
        exact hnT (mem_filter.mpr ⟨hn,h⟩)
      push Not at hfail
      obtain ⟨m,hm,hblock,hmn⟩ := hfail
      have hmdec := Nat.mod_add_div m H
      have hndec := Nat.mod_add_div n H
      rw [hblock] at hmdec
      have hmrem := Nat.mod_lt m hH
      have hnrem := Nat.mod_lt n hH
      have hgap : n-m ∈ Icc 1 (H-1) := by
        simp only [mem_Icc]
        omega
      have hsum : m+(n-m)=n := Nat.add_sub_of_le hmn.le
      apply mem_biUnion.mpr
      refine ⟨n-m,hgap,?_⟩
      apply mem_image.mpr
      refine ⟨m,mem_filter.mpr ⟨hm,?_⟩,hsum⟩
      simpa only [hsum] using hn
  calc
    _ ≤ (T ∪ (Icc 1 (H-1)).biUnion P).card := card_le_card hcover
    _ ≤ T.card + ((Icc 1 (H-1)).biUnion P).card := card_union_le _ _
    _ ≤ X/H+1 + ∑ h ∈ Icc 1 (H-1), pairCount S h := by
      apply Nat.add_le_add hT
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro h _
      exact card_image_le

/-- If the set exceeds its block count and a uniform pair bound, some
small positive gap exceeds that pair bound. -/
theorem exists_gap_many_pairs (S : Finset ℕ) (X H R : ℕ)
    (hS : S ⊆ Icc 0 X) (hH : 0 < H)
    (hcard : X/H+1+H*R < S.card) :
    ∃ h ∈ Icc 1 (H-1), R < pairCount S h := by
  by_contra hnone
  push Not at hnone
  have hsum : (∑ h ∈ Icc 1 (H-1), pairCount S h) ≤
      (Icc 1 (H-1)).card*R := by
    calc
      _ ≤ ∑ _h ∈ Icc 1 (H-1), R := sum_le_sum fun h hh => hnone h hh
      _ = _ := by simp
  have hlen : (Icc 1 (H-1)).card ≤ H := by
    simp only [Nat.card_Icc]
    omega
  have hc := card_le_block_pairs S X H hS hH
  have hm := Nat.mul_le_mul_right R hlen
  omega

/-- A reciprocal positive-density lower bound gives an explicit supply
of pairs at a gap less than `4*d`. -/
theorem exists_gap_of_reciprocal_density (S : Finset ℕ) (X d : ℕ)
    (hS : S ⊆ Icc 0 X) (hd : 0 < d) (hX : 4*d ≤ X)
    (hdensity : X ≤ d*S.card) :
    ∃ h ∈ Icc 1 (4*d-1), X/(16*d^2) < pairCount S h := by
  apply exists_gap_many_pairs S X (4*d) (X/(16*d^2)) hS (by omega)
  have hquot := Nat.div_mul_le_self X (4*d)
  have hquot' := Nat.div_mul_le_self X (16*d^2)
  by_contra hbad
  have hc : S.card ≤ X/(4*d)+1+(4*d)*(X/(16*d^2)) := by omega
  have hmul := Nat.mul_le_mul_left d hc
  nlinarith

/-- A positive reciprocal upper-density bound supplies one fixed small
gap whose pairs are frequently numerous. -/
theorem frequently_fixed_gap (S : ℕ → Finset ℕ) (d : ℕ)
    (hS : ∀ X, S X ⊆ Icc 0 X) (hd : 0 < d)
    (hdensity : ∃ᶠ X : ℕ in atTop, X ≤ d*(S X).card) :
    ∃ h ∈ Icc 1 (4*d-1),
      ∃ᶠ X : ℕ in atTop, X/(16*d^2) < pairCount (S X) h := by
  apply (Filter.frequently_exists_finset (Icc 1 (4*d-1))).mp
  apply (hdensity.and_eventually (eventually_ge_atTop (4*d))).mono
  intro X hX
  exact exists_gap_of_reciprocal_density (S X) X d (hS X) hd hX.2 hX.1

/-- A pair of multiples of four has displacement divisible by four. -/
theorem four_dvd_gap_of_pairCount_pos (S : Finset ℕ) (h : ℕ)
    (hS : ∀ n ∈ S, 4 ∣ n) (hpairs : 0 < pairCount S h) : 4 ∣ h := by
  obtain ⟨n,hn⟩ := card_pos.mp hpairs
  obtain ⟨hn,hnh⟩ := mem_filter.mp hn
  simpa only [Nat.add_sub_cancel_left] using
    Nat.dvd_sub (hS (n+h) hnh) (hS n hn)

/-- In a family supported on degrees divisible by four, the frequently
abundant fixed gap can itself be chosen divisible by four. -/
theorem frequently_fixed_four_gap (S : ℕ → Finset ℕ) (d : ℕ)
    (hS : ∀ X, S X ⊆ Icc 0 X) (hd : 0 < d)
    (hfour : ∀ X n, n ∈ S X → 4 ∣ n)
    (hdensity : ∃ᶠ X : ℕ in atTop, X ≤ d*(S X).card) :
    ∃ h ∈ Icc 1 (4*d-1), 4 ∣ h ∧
      (∃ᶠ X : ℕ in atTop, X/(16*d^2) < pairCount (S X) h) := by
  obtain ⟨h,hh,hfreq⟩ := frequently_fixed_gap S d hS hd hdensity
  refine ⟨h,hh,?_,hfreq⟩
  obtain ⟨X,hX⟩ := hfreq.exists
  exact four_dvd_gap_of_pairCount_pos (S X) h (hfour X)
    (lt_of_le_of_lt (Nat.zero_le _) hX)

end TaylorGalois.Mittag.ClosePairs

import TaylorGalois.ReciprocalSieve
import Mathlib.Data.Nat.Log

/-!
# From short intervals to the full counting function

The degrees above `X/4` are covered by at most `3L` intervals starting
at `s` and ending at `s + s/L`. The remaining degrees have square root
bounded by half the original one. Induction thus preserves the power of
the logarithm in the short interval estimate.
-/

namespace TaylorGalois.Sieve
open Finset

variable {Bad : ℕ → Prop} [DecidablePred Bad] {N c L X : ℕ}

private theorem weight_mono {m n : ℕ} (h : m ≤ n) (c : ℕ) :
    c*(Nat.log 2 m+1)^3*m.sqrt ≤ c*(Nat.log 2 n+1)^3*n.sqrt :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) _) _))
    (Nat.sqrt_le_sqrt h)

private theorem last_block (hL : 0 < L)
    (h : ∀ n ≥ N, ((Icc n (n+n/L)).filter Bad).card ≤ c*(Nat.log 2 n+1)^3*n.sqrt)
    (hx : 1 ≤ X) (hn : N ≤ X/4 + 1) :
    ((Icc (X/4+1) X).filter Bad).card ≤ 3*L*c*(Nat.log 2 X+1)^3 * X.sqrt := by
  let n := X/4 + 1
  let w := n/L + 1
  let s (i : ℕ) := min X (n+i*w)
  let D (i : ℕ) := (Icc (s i) (s i+s i/L)).filter Bad
  have hw : 0 < w := Nat.succ_pos _
  have hlow (i : ℕ) : n ≤ s i := le_min (by unfold n; omega) (Nat.le_add_right _ _)
  have hcover : (Icc n X).filter Bad ⊆ (range (3*L)).biUnion D := by
    intro m hm
    obtain ⟨hm,hbad⟩ := mem_filter.mp hm
    obtain ⟨hmn,hmx⟩ := mem_Icc.mp hm
    let i := (m-n)/w
    have hi : i < 3*L := by
      apply (Nat.div_lt_iff_lt_mul hw).mpr
      rw [mul_assoc]
      have ht : n < L*w := Nat.lt_mul_div_succ n hL
      have hm' : m-n < 3*n := by unfold n; omega
      omega
    have hl : n + i*w ≤ m := by
      have : i*w ≤ m-n := Nat.div_mul_le_self _ _
      omega
    have hs : s i = n + i*w := min_eq_right (hl.trans hmx)
    have hr : m ≤ s i + s i/L := by
      have ha : m-n < i*w + w := Nat.lt_div_mul_add hw
      have hb : w ≤ s i/L + 1 := Nat.add_le_add_right (Nat.div_le_div_right (hlow i)) _
      omega
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hs.le.trans hl,hr⟩,hbad⟩⟩
  calc
    _ ≤ ∑ i ∈ range (3*L), (D i).card := (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ _ ∈ range (3*L), c*(Nat.log 2 X+1)^3 * X.sqrt :=
      sum_le_sum fun i _ =>
        (h (s i) (hn.trans (hlow i))).trans (weight_mono (min_le_left _ _) _)
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring

/-- The initial range costs at most `4N`, and summing the successive
estimates for the other degrees costs at most `6Lc`. -/
def globalConst (N c L : ℕ) : ℕ := 4*N + 6*L*c

private theorem half_weight (X c : ℕ) :
    2*(c*(Nat.log 2 (X/4)+1)^3*(X/4).sqrt) ≤ c*(Nat.log 2 X+1)^3*X.sqrt := by
  have hs : 2*(X/4).sqrt ≤ X.sqrt := by
    rw [Nat.le_sqrt',mul_pow]
    have := Nat.sqrt_le' (X/4)
    omega
  have hl : Nat.log 2 (X/4) ≤ Nat.log 2 X := Nat.log_mono_right (Nat.div_le_self X _)
  rw [mul_left_comm]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right hl _) _)) hs

/-- A uniform logarithmic bound for all cutoffs, with no hypotheses
on the degrees below the short interval threshold. -/
theorem global_bound (hL : 0 < L)
    (h : ∀ n ≥ N, ((Icc n (n+n/L)).filter Bad).card ≤ c*(Nat.log 2 n+1)^3*n.sqrt)
    (X : ℕ) :
    ((Icc 1 X).filter Bad).card ≤ globalConst N c L * (Nat.log 2 X+1)^3 * X.sqrt := by
  induction X using Nat.strongRecOn with
  | ind X ih =>
    by_cases hx : 1 ≤ X
    · by_cases hn : N ≤ X/4 + 1
      · have hu : (Icc 1 X).filter Bad ⊆
            (Icc 1 (X/4)).filter Bad ∪ (Icc (X/4+1) X).filter Bad := by
          intro m hm
          simp only [mem_union, mem_filter, mem_Icc] at hm ⊢
          rcases hm with ⟨⟨h1,h2⟩,hbad⟩
          rcases le_or_gt m (X/4) with hl|hl
          · exact .inl ⟨⟨h1,hl⟩,hbad⟩
          · exact .inr ⟨⟨hl,h2⟩,hbad⟩
        have hb := (card_le_card hu).trans (card_union_le _ _)
        have hp := (Nat.mul_le_mul_left 2 (ih (X/4) (by omega))).trans
          (half_weight X (globalConst N c L))
        have hlast := Nat.mul_le_mul_left 2 (last_block hL h hx hn)
        have hmain : 2*(3*L*c*(Nat.log 2 X+1)^3*X.sqrt) ≤
            globalConst N c L*(Nat.log 2 X+1)^3*X.sqrt := by
          rw [← mul_assoc, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold globalConst; ring_nf; omega))
        have := hlast.trans hmain
        omega
      · refine (card_filter_le _ _).trans ?_
        rw [Nat.card_Icc]
        have hz := Nat.sqrt_pos.mpr hx
        exact le_trans (by unfold globalConst; omega : X+1-1 ≤ globalConst N c L)
          ((Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)).trans
            (Nat.le_mul_of_pos_right _ hz))
    · rw [Icc_eq_empty_of_lt (by omega : X < 1), filter_empty, card_empty]
      exact Nat.zero_le _

end TaylorGalois.Sieve

import TaylorGalois.ReciprocalSieve
import Mathlib.Data.Nat.Log

/-!
# From short intervals to the full counting function

The degrees above `X/4` are covered by at most `3L` intervals starting
at `s` and ending at `s + s/L`. The remaining degrees have square root
bounded by half the original one. Induction preserves any nondecreasing
weight multiplying the square-root bound, including the constant one.
-/

namespace TaylorGalois.Sieve
open Finset

variable {Bad : ℕ → Prop} [DecidablePred Bad] {N c L X : ℕ} {w : ℕ → ℕ}

private theorem weight_mono (hw : Monotone w) {m n : ℕ} (h : m ≤ n) (c : ℕ) :
    c*w m*m.sqrt ≤ c*w n*n.sqrt :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (hw h)) (Nat.sqrt_le_sqrt h)

private theorem last_block {T : ℕ} (hL : 0 < L) (hmw : Monotone w)
    (h : ∀ n ≥ N, ((Icc n (n+n/L)).filter Bad).card * T ≤ c*w n*n.sqrt)
    (hx : 1 ≤ X) (hn : N ≤ X/4 + 1) :
    ((Icc (X/4+1) X).filter Bad).card * T ≤ 3*L*c*w X * X.sqrt := by
  let n := X/4 + 1
  let width := n/L + 1
  let s (i : ℕ) := min X (n+i*width)
  let D (i : ℕ) := (Icc (s i) (s i+s i/L)).filter Bad
  have hw : 0 < width := Nat.succ_pos _
  have hlow (i : ℕ) : n ≤ s i := le_min (by unfold n; omega) (Nat.le_add_right _ _)
  have hcover : (Icc n X).filter Bad ⊆ (range (3*L)).biUnion D := by
    intro m hm
    obtain ⟨hm,hbad⟩ := mem_filter.mp hm
    obtain ⟨hmn,hmx⟩ := mem_Icc.mp hm
    let i := (m-n)/width
    have hi : i < 3*L := by
      apply (Nat.div_lt_iff_lt_mul hw).mpr
      rw [mul_assoc]
      have ht : n < L*width := Nat.lt_mul_div_succ n hL
      have hm' : m-n < 3*n := by unfold n; omega
      omega
    have hl : n + i*width ≤ m := by
      have : i*width ≤ m-n := Nat.div_mul_le_self _ _
      omega
    have hs : s i = n + i*width := min_eq_right (hl.trans hmx)
    have hr : m ≤ s i + s i/L := by
      have ha : m-n < i*width + width := Nat.lt_div_mul_add hw
      have hb : width ≤ s i/L + 1 := Nat.add_le_add_right (Nat.div_le_div_right (hlow i)) _
      omega
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hs.le.trans hl,hr⟩,hbad⟩⟩
  calc
    _ ≤ (∑ i ∈ range (3*L), (D i).card) * T :=
      Nat.mul_le_mul_right _ ((card_le_card hcover).trans card_biUnion_le)
    _ = ∑ i ∈ range (3*L), (D i).card * T := sum_mul _ _ _
    _ ≤ ∑ _ ∈ range (3*L), c*w X * X.sqrt :=
      sum_le_sum fun i _ =>
        (h (s i) (hn.trans (hlow i))).trans (weight_mono hmw (min_le_left _ _) _)
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring

/-- The initial range costs at most `4N`, and summing the successive
estimates for the other degrees costs at most `6Lc`. -/
def globalConst (N c L : ℕ) : ℕ := 4*N + 6*L*c

private theorem half_weight (hmw : Monotone w) (X c : ℕ) :
    2*(c*w (X/4)*(X/4).sqrt) ≤ c*w X*X.sqrt := by
  have hs : 2*(X/4).sqrt ≤ X.sqrt := by
    rw [Nat.le_sqrt',mul_pow]
    have := Nat.sqrt_le' (X/4)
    omega
  rw [mul_left_comm]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hmw (Nat.div_le_self X _))) hs

/-- A scale factor on the left permits estimates with arbitrarily small
leading coefficient. The initial degrees cost an additive constant only. -/
theorem global_scaled_bound {T : ℕ} (hL : 0 < L) (hmw : Monotone w)
    (h : ∀ n ≥ N, ((Icc n (n+n/L)).filter Bad).card * T ≤ c*w n*n.sqrt)
    (X : ℕ) :
    ((Icc 1 X).filter Bad).card * T ≤ 4*N*T + 6*L*c*w X * X.sqrt := by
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
        have hb := Nat.mul_le_mul_right T ((card_le_card hu).trans (card_union_le _ _))
        rw [add_mul] at hb
        have hp := Nat.mul_le_mul_left 2 (ih (X/4) (by omega))
        rw [mul_add] at hp
        have hh := half_weight hmw X (6*L*c)
        have hlast := Nat.mul_le_mul_left 2 (last_block hL hmw h hx hn)
        have hmain : 2*(3*L*c*w X*X.sqrt) = 6*L*c*w X*X.sqrt := by ring
        rw [hmain] at hlast
        omega
      · refine le_trans ?_ (Nat.le_add_right _ _)
        refine Nat.mul_le_mul_right T ((card_filter_le _ _).trans ?_)
        rw [Nat.card_Icc]
        omega
    · rw [Icc_eq_empty_of_lt (by omega : X < 1), filter_empty, card_empty, zero_mul]
      exact Nat.zero_le _

/-- Globalize a local square-root estimate with a nondecreasing weight. -/
theorem global_weight_bound (hL : 0 < L) (hmw : Monotone w) (hw : ∀ n, 0 < w n)
    (h : ∀ n ≥ N, ((Icc n (n+n/L)).filter Bad).card ≤ c*w n*n.sqrt)
    (X : ℕ) :
    ((Icc 1 X).filter Bad).card ≤ globalConst N c L * w X * X.sqrt := by
  by_cases hx : 0 < X
  · have ht := global_scaled_bound (T := 1) (w := w) (Bad := Bad) (N := N) (c := c)
      hL hmw (by simpa only [mul_one] using h) X
    simp only [mul_one] at ht
    refine ht.trans ?_
    rw [globalConst,add_mul,add_mul]
    exact Nat.add_le_add_right ((Nat.le_mul_of_pos_right _ (hw _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.sqrt_pos.mpr hx))) _
  · rw [Icc_eq_empty_of_lt (by omega : X < 1), filter_empty, card_empty]
    exact Nat.zero_le _

/-- A uniform logarithmic bound for all cutoffs, with no hypotheses
on the degrees below the short interval threshold. -/
theorem global_bound (hL : 0 < L)
    (h : ∀ n ≥ N, ((Icc n (n+n/L)).filter Bad).card ≤ c*(Nat.log 2 n+1)^3*n.sqrt)
    (X : ℕ) :
    ((Icc 1 X).filter Bad).card ≤ globalConst N c L * (Nat.log 2 X+1)^3 * X.sqrt :=
  global_weight_bound (w := fun n => (Nat.log 2 n+1)^3) hL
    (fun _ _ he => Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right he) _) _)
    (fun _ => pow_pos (Nat.succ_pos _) _) h X

/-- A square-root estimate with no logarithmic factor. -/
theorem global_sqrt_bound (hL : 0 < L)
    (h : ∀ n ≥ N, ((Icc n (n+n/L)).filter Bad).card ≤ c*n.sqrt)
    (X : ℕ) : ((Icc 1 X).filter Bad).card ≤ globalConst N c L * X.sqrt := by
  simpa only [mul_one] using
    (global_weight_bound (w := fun _ => 1) (Bad := Bad) (N := N) (c := c) hL
      monotone_const (fun _ => Nat.zero_lt_one) (by simpa only [mul_one] using h) X)

end TaylorGalois.Sieve

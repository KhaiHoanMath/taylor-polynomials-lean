import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

/-!
# Small leading-multiplier factorial-block certificates

The finite checks concern only natural-number residues. Each successful
entry exhibits an actual prime power dividing a term of the final block
but not the proposed leading multiplier. They are evaluated by the kernel.
-/

namespace TaylorGalois.Factorial
open Finset

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

private def tailWitnesses : List (ℕ × ℕ) :=
  [(5,2),(7,1),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1),(31,1),
    (37,1),(41,1),(43,1),(47,1),(53,1),(59,1),(71,1),(79,1),(83,1),
    (89,1),(101,1),(103,1),(167,1)]

private theorem tailWitnesses_prime :
    ∀ w ∈ tailWitnesses, w.1.Prime := by decide

private def tailCheck (N k A : ℕ) : Bool :=
  tailWitnesses.any fun w => decide (k < w.1 ∧ N % (w.1^w.2) < k ∧ ¬w.1^w.2 ∣ A)

private theorem tailCheck_sound {N k A : ℕ} (h : tailCheck N k A = true) :
    ∃ p r : ℕ, p.Prime ∧ k < p ∧ p^r ∣ N.descFactorial k ∧ ¬p^r ∣ A := by
  obtain ⟨⟨p,r⟩,hw,hp⟩ := List.any_eq_true.mp h
  have hprime := tailWitnesses_prime (p,r) hw
  simp only [decide_eq_true_eq] at hp
  refine ⟨p,r,hprime,hp.1,?_,hp.2.2⟩
  have hterm : N-N%(p^r) ∣ N.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem (fun j => N-j) (mem_range.mpr hp.2.1)
  apply dvd_trans _ hterm
  refine ⟨N/(p^r),?_⟩
  have hmod := Nat.mod_add_div N (p^r)
  omega

private theorem seven_five_checked :
    ∀ N ∈ Icc 50 172, tailCheck N 5 7 = true := by decide +kernel

private theorem seven_six_checked :
    ∀ N ∈ Icc 50 845, tailCheck N 6 7 = true := by decide +kernel

private theorem ten_four_checked :
    ∀ N ∈ Icc 50 63, tailCheck N 4 10 = true := by decide +kernel

theorem tail_seven_five {N : ℕ} (hl : 50 ≤ N) (hu : N ≤ 172) :
    ∃ p r : ℕ, p.Prime ∧ 5 < p ∧ p^r ∣ N.descFactorial 5 ∧ ¬p^r ∣ 7 :=
  tailCheck_sound (seven_five_checked N (mem_Icc.mpr ⟨hl,hu⟩))

theorem tail_seven_six {N : ℕ} (hl : 50 ≤ N) (hu : N ≤ 845) :
    ∃ p r : ℕ, p.Prime ∧ 6 < p ∧ p^r ∣ N.descFactorial 6 ∧ ¬p^r ∣ 7 :=
  tailCheck_sound (seven_six_checked N (mem_Icc.mpr ⟨hl,hu⟩))

theorem tail_ten_four {N : ℕ} (hl : 50 ≤ N) (hu : N ≤ 63) :
    ∃ p r : ℕ, p.Prime ∧ 4 < p ∧ p^r ∣ N.descFactorial 4 ∧ ¬p^r ∣ 10 :=
  tailCheck_sound (ten_four_checked N (mem_Icc.mpr ⟨hl,hu⟩))

end TaylorGalois.Factorial

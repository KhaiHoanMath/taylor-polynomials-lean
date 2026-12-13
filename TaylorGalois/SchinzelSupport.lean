import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Count
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-!
Elementary support parity in Schinzel's proof for X^A - 2 X^k + 1.
Independently formalized from Schinzel, Colloq. Math. 9 (1962), pp.292–293, with the correction in volume 12 (1964), p.289.
-/

namespace TaylorGalois.Schinzel

/-- Every value has even multiplicity. -/
def EvenCounts (l : List ℕ) : Prop := ∀ t, Even (l.count t)

/-- All positive pairwise differences except the diameter. -/
def distances (a b c d A : ℕ) : List ℕ :=
  [a,b,c,d,A-a,A-b,A-c,A-d,b-a,c-a,d-a,c-b,d-b,d-c]

private theorem endpoints {a b c d A : ℕ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hdA : d < A)
    (hp : EvenCounts (distances a b c d A)) : a+d = A := by
  by_cases h : a+d < A
  · have H := hp (A-a)
    simp only [distances,List.count_cons,List.count_nil,beq_iff_eq,Nat.even_iff] at H
    simp (disch := omega) only [if_neg] at H
    norm_num at H
  · by_contra he
    have H := hp d
    simp only [distances,List.count_cons,List.count_nil,beq_iff_eq,Nat.even_iff] at H
    simp (disch := omega) only [if_neg] at H
    norm_num at H

/-- The support shape after choosing the orientation of the middle exponents. -/
theorem support_shape_of_orientation {a b c d A : ℕ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hdA : d < A) (hor : b+c ≤ A)
    (hp : EvenCounts (distances a b c d A)) :
    b = 2*a ∧ c = 3*a ∧ d = 6*a ∧ A = 7*a := by
  have hAD := endpoints ha hab hbc hcd hdA hp
  have hd : d = A-a := by omega
  have hb : b = 2*a := by
    by_cases hbl : b < 2*a
    · have hc : c = A-b := by
        by_contra hne
        have H := hp (A-b)
        simp only [distances,List.count_cons,List.count_nil,beq_iff_eq,Nat.even_iff] at H
        simp (disch := omega) only [if_neg] at H
        norm_num at H
      have H := hp (A-2*a)
      simp only [distances,List.count_cons,List.count_nil,beq_iff_eq,Nat.even_iff] at H
      simp (disch := omega) only [if_pos,if_neg] at H
      split_ifs at H <;> omega
    · by_contra hne
      have H := hp (A-2*a)
      simp only [distances,List.count_cons,List.count_nil,beq_iff_eq,Nat.even_iff] at H
      simp (disch := omega) only [if_pos,if_neg] at H
      norm_num at H
  have hcu : c < A-2*a := by
    by_contra hne
    have H := hp (A-b)
    simp only [distances,List.count_cons,List.count_nil,beq_iff_eq,Nat.even_iff] at H
    simp (disch := omega) only [if_pos,if_neg] at H
    norm_num at H
  have hc : c = 3*a := by
    by_cases hcl : c < 3*a
    · have H := hp (c-2*a)
      simp only [distances,List.count_cons,List.count_nil,beq_iff_eq,Nat.even_iff] at H
      simp (disch := omega) only [if_pos,if_neg] at H
      norm_num at H
    · by_contra hne
      have H := hp a
      simp only [distances,List.count_cons,List.count_nil,beq_iff_eq,Nat.even_iff] at H
      simp (disch := omega) only [if_pos,if_neg] at H
      norm_num at H
  have hA : A = 7*a := by
    by_contra hne
    have H := hp (3*a)
    simp only [distances,List.count_cons,List.count_nil,beq_iff_eq,Nat.even_iff] at H
    simp (disch := omega) only [if_pos,if_neg] at H
    split_ifs at H <;> omega
  exact ⟨hb,hc,by omega,hA⟩

/-- Reversal preserves the even multiplicity condition. -/
theorem evenCounts_reverse {a b c d A : ℕ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hdA : d < A)
    (hp : EvenCounts (distances a b c d A)) :
    EvenCounts (distances (A-d) (A-c) (A-b) (A-a) A) := by
  have h₁ : A-(A-a) = a := by omega
  have h₂ : A-(A-b) = b := by omega
  have h₃ : A-(A-c) = c := by omega
  have h₄ : A-(A-d) = d := by omega
  have h₅ : A-c-(A-d) = d-c := by omega
  have h₆ : A-b-(A-d) = d-b := by omega
  have h₇ : A-a-(A-d) = d-a := by omega
  have h₈ : A-b-(A-c) = c-b := by omega
  have h₉ : A-a-(A-c) = c-a := by omega
  have h₁₀ : A-a-(A-b) = b-a := by omega
  intro t
  have he : (distances (A-d) (A-c) (A-b) (A-a) A).count t =
      (distances a b c d A).count t := by
    simp only [distances,List.count_cons,List.count_nil,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀]
    ac_rfl
  rw [he]
  exact hp t

/-- The complete six-point support classification forced by parity. -/
theorem support_shape {a b c d A : ℕ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hdA : d < A)
    (hp : EvenCounts (distances a b c d A)) :
    A = 7*a ∧ d = 6*a ∧
      ((b = 2*a ∧ c = 3*a) ∨ (b = 4*a ∧ c = 5*a)) := by
  by_cases hor : b+c ≤ A
  · obtain ⟨hb,hc,hd,hA⟩ := support_shape_of_orientation ha hab hbc hcd hdA hor hp
    exact ⟨hA,hd,Or.inl ⟨hb,hc⟩⟩
  · have he := endpoints ha hab hbc hcd hdA hp
    have hp' := evenCounts_reverse ha hab hbc hcd hdA hp
    obtain ⟨hb,hc,hd,hA⟩ := support_shape_of_orientation
      (by omega : 0 < A-d) (by omega : A-d < A-c) (by omega : A-c < A-b)
      (by omega : A-b < A-a) (by omega : A-a < A)
      (by omega : A-c+(A-b) ≤ A) hp'
    exact ⟨by omega,by omega,Or.inr ⟨by omega,by omega⟩⟩

end TaylorGalois.Schinzel

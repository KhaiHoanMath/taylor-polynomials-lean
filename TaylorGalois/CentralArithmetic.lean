import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Arithmetic of the exceptional central-binomial degrees in Theorem D -/

namespace TaylorGalois.Central

open Finset

/-- A positive exceptional degree, with the parameter starting at one. -/
def Exceptional (n : ℕ) : Prop := ∃ r : ℕ, 1 ≤ r ∧ n = 2*r*(r+1)

theorem Exceptional.four_dvd {n : ℕ} (h : Exceptional n) : 4 ∣ n := by
  obtain ⟨r,_,rfl⟩ := h
  obtain ⟨m,hm⟩ := Nat.two_dvd_mul_add_one r
  exact ⟨m,by nlinarith⟩

theorem Exceptional.even {n : ℕ} (h : Exceptional n) : Even n :=
  even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h.four_dvd)

/-- Rational squares among odd numbers of the form 2n+1. -/
theorem square_iff {n : ℕ} (hn : 1 ≤ n) :
    IsSquare (2*(n:ℚ)+1) ↔ Exceptional n := by
  rw [show 2*(n:ℚ)+1 = ((2*n+1:ℕ):ℚ) by push_cast; rfl, Rat.isSquare_natCast_iff]
  constructor
  · rintro ⟨v,hv⟩
    have ho : Odd v := by
      rcases Nat.even_or_odd v with ⟨m,rfl⟩|h
      · have h : (m+m)*(m+m) = 4*(m*m) := by ring
        omega
      · exact h
    obtain ⟨r,rfl⟩ := ho
    have hr : n = 2*r*(r+1) := by nlinarith
    refine ⟨r, ?_, hr⟩
    by_contra! hz
    have : r = 0 := by omega
    simp [this] at hr
    omega
  · rintro ⟨r,_,rfl⟩
    exact ⟨2*r+1,by ring⟩

theorem signed_square_iff {n : ℕ} (hn : 1 ≤ n) :
    IsSquare ((-1:ℚ) ^ (n/2) * (2*n+1)) ↔ Exceptional n := by
  constructor
  · intro h
    rcases Nat.even_or_odd (n/2) with he|ho
    · rw [he.neg_one_pow, one_mul] at h
      exact (square_iff hn).mp h
    · rw [ho.neg_one_pow, neg_one_mul] at h
      obtain ⟨u,hu⟩ := h
      nlinarith [mul_self_nonneg u, Nat.cast_nonneg (α := ℚ) n]
  · intro h
    have he : Even (n/2) := by
      obtain ⟨m,hm⟩ := h.four_dvd
      exact ⟨m,by omega⟩
    rw [he.neg_one_pow, one_mul]
    exact (square_iff hn).mpr h

theorem parameter_le_iff (r X : ℕ) :
    2*r*(r+1) ≤ X ↔ r ≤ (Nat.sqrt (2*X+1)-1)/2 := by
  have hs : 1 ≤ Nat.sqrt (2*X+1) := Nat.le_sqrt.mpr (by omega)
  have he : (2*r+1)*(2*r+1) = 2*(2*r*(r+1))+1 := by ring
  have := Nat.le_sqrt (m := 2*r+1) (n := 2*X+1)
  omega

/-- Exact count, including the small endpoints X=0,1,2. -/
theorem count (X : ℕ) [DecidablePred Exceptional] :
    ((Icc 3 X).filter Exceptional).card = (Nat.sqrt (2*X+1)-1)/2 := by
  let R := (Nat.sqrt (2*X+1)-1)/2
  have he : (Icc 1 R).card = R := by simp [Nat.card_Icc]
  refine Eq.trans ?_ he
  symm
  apply card_bij (fun r _ => 2*r*(r+1))
  · intro r hr
    obtain ⟨h1,h2⟩ := mem_Icc.mp hr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, (parameter_le_iff r X).mpr h2⟩,
      r, h1, rfl⟩
  · intro r _ s _ hrs
    rcases lt_trichotomy r s with h|h|h
    · nlinarith
    · exact h
    · nlinarith
  · intro n hn
    obtain ⟨hn,r,h1,rfl⟩ := mem_filter.mp hn
    exact ⟨r,mem_Icc.mpr ⟨h1,(parameter_le_iff r X).mp (mem_Icc.mp hn).2⟩,rfl⟩

end TaylorGalois.Central

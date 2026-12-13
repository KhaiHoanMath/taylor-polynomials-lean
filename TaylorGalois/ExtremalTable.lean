import TaylorGalois.ExtremalArithmetic
import TaylorGalois.ExtremalDescent
import TaylorGalois.HalfUnits
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# The six possible second square classes

The lower-half criterion has seven exceptional moduli. The two moduli
arising from denominator 3 give the same character. We verify the seven
kernels by quadratic reciprocity at the residues of a common period.
-/

namespace TaylorGalois.Extremal
open Sieve HalfUnits

variable {q b h : ℕ} {d e : ℤ}

private def Kernel (q : ℕ) (e : ℤ) : Prop :=
  ∀ i : ℕ, i.Coprime (period q e) → (chi e i = 1 ↔ 2 * (i%q) < q)

private theorem kernel_of_finite (m : ℕ) (hm : 0 < m)
    (h₁ : q ∣ m) (h₂ : 4*e.natAbs ∣ m) (h₃ : m ∣ period q e)
    (hf : ∀ x : Fin m, x.val.Coprime m → (chi e x.val = 1 ↔ 2*(x.val%q) < q)) :
    Kernel q e := by
  intro i hi
  have hc := hf ⟨_,Nat.mod_lt i hm⟩
    ((ZMod.coprime_mod_iff_coprime _ _).mpr (hi.of_dvd_right h₃))
  change chi e (i%m) = 1 ↔ 2*(i%m%q) < q at hc
  rw [chi_congr (Nat.mod_mod_of_dvd i h₂), Nat.mod_mod_of_dvd i h₁] at hc
  exact hc

private theorem table (hb : (q = b ∧ Odd b) ∨ q = 2*b) (hex : Exceptional q) :
    ∃ e : ℤ, second b e ∧ Squarefree e ∧ Kernel q e := by
  have hodd : q = b → q ≠ 2*b → b%2 = 1 :=
    fun _ hn => Nat.odd_iff.mp (hb.resolve_right hn).2
  have hb' : q = b ∨ q = 2*b := hb.imp_left And.left
  clear hb
  rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · have hb : b = 3 := by omega
    subst b
    refine ⟨-3, by unfold second; decide, ?_, ?_⟩
    · rw [← Int.squarefree_natAbs]
      exact (show Nat.Prime 3 by decide).squarefree
    · apply kernel_of_finite 12 (by decide) (by decide) (by decide) (by unfold period; decide)
      intro x hx
      fin_cases x <;> norm_num [chi,Nat.odd_iff,Nat.Coprime] at *
  · have hb : b = 2 := by omega
    subst b
    refine ⟨-1, by unfold second; decide, ?_, ?_⟩
    · rw [← Int.squarefree_natAbs]
      exact squarefree_one
    · apply kernel_of_finite 4 (by decide) (by decide) (by decide) (by unfold period; decide)
      intro x hx
      fin_cases x <;> norm_num [chi,Nat.odd_iff,Nat.Coprime] at *
  · have hb : b = 3 := by omega
    subst b
    refine ⟨-3, by unfold second; decide, ?_, ?_⟩
    · rw [← Int.squarefree_natAbs]
      exact (show Nat.Prime 3 by decide).squarefree
    · apply kernel_of_finite 12 (by decide) (by decide) (by decide) (by unfold period; decide)
      intro x hx
      fin_cases x <;> norm_num [chi,Nat.odd_iff,Nat.Coprime] at *
  · have hb : b = 4 := by omega
    subst b
    refine ⟨-2, by unfold second; decide, ?_, ?_⟩
    · rw [← Int.squarefree_natAbs]
      exact (show Nat.Prime 2 by decide).squarefree
    · apply kernel_of_finite 8 (by decide) (by decide) (by decide) (by unfold period; decide)
      intro x hx
      fin_cases x <;> norm_num [chi,Nat.odd_iff,Nat.Coprime] at *
  · have hb : b = 6 := by omega
    subst b
    refine ⟨-1, by unfold second; decide, ?_, ?_⟩
    · rw [← Int.squarefree_natAbs]
      exact squarefree_one
    · apply kernel_of_finite 12 (by decide) (by decide) (by decide) (by unfold period; decide)
      intro x hx
      fin_cases x <;> norm_num [chi,Nat.odd_iff,Nat.Coprime] at *
  · have hb : b = 10 := by omega
    subst b
    refine ⟨-5, by unfold second; decide, ?_, ?_⟩
    · rw [← Int.squarefree_natAbs]
      exact (show Nat.Prime 5 by decide).squarefree
    · apply kernel_of_finite 20 (by decide) (by decide) (by decide) (by unfold period; decide)
      intro x hx
      fin_cases x <;> norm_num [chi,Nat.odd_iff,Nat.Coprime] at *
  · have hb : b = 12 := by omega
    subst b
    refine ⟨-6, by unfold second; decide, ?_, ?_⟩
    · rw [← Int.squarefree_natAbs]
      change Squarefree (2*3:ℕ)
      exact (Nat.squarefree_mul (by decide)).mpr ⟨Nat.prime_two.squarefree,Nat.prime_three.squarefree⟩
    · apply kernel_of_finite 24 (by decide) (by decide) (by decide) (by unfold period; decide)
      intro x hx
      fin_cases x <;> norm_num [chi,Nat.odd_iff,Nat.Coprime] at *

/-- Full progression tests leave precisely the alternatives needed by
Corollary 4.10. The second is available only when h is in the lower half. -/
theorem CompleteTest.alternatives (hq : 3 ≤ q) (hb : (q = b ∧ Odd b) ∨ q = 2*b)
    (hd : Squarefree d) (hh : h.Coprime q) (test : CompleteTest q h d) :
    d = 1 ∨ (second b d ∧ 2*(h%q) < q) := by
  obtain ⟨ψ,hm,hp,hl,h1,hv⟩ := test.descend hq hd hh
  rcases lower_character hq ψ hm hp hl with ht|⟨hex,hk⟩
  · left
    apply eq_of_equal_on hq hd squarefree_one
    intro i hi hj
    have ho := Nat.coprime_two_right.mp (hi.of_dvd_right ((show 2 ∣ 4 by decide).trans
      ((dvd_mul_right _ d.natAbs).trans (dvd_mul_left _ q))))
    rw [← hv _ hi,ht _ (hi.of_dvd_right (dvd_mul_right _ _)),chi,
      if_pos ho,jacobiSym.one_left]
  · obtain ⟨e,hes,hef,hker⟩ := table hb hex
    have hde : d = e := by
      apply eq_of_equal_on hq hd hef
      intro i hi hj
      rw [← hv _ hi,hk i (hi.of_dvd_right (dvd_mul_right _ _)),hker i hj]
    exact .inr ⟨hde.symm ▸ hes,(hk h hh).mp h1⟩

/-- With no field twist, coprimality and the modulo-eight obstruction
exclude the entire second column of possibilities. -/
theorem CompleteTest.eq_one {a : ℤ} {n t : ℕ}
    (hq : 3 ≤ q) (hb : (q = b ∧ Odd b) ∨ q = 2*b)
    (hd : Squarefree d) (hh : h.Coprime q) (test : CompleteTest q h d)
    (ha : a.natAbs.Coprime b) (hn : Even n) (he : numerator a b n = d * (t:ℤ)^2) :
    d = 1 :=
  (test.alternatives hq hb hd hh).resolve_right fun h => no_second ha hn h.1 he

end TaylorGalois.Extremal

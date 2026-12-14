import TaylorGalois.FactorialShiftSquareClassCount

/-! # The chosen representatives detect actual square classes -/

noncomputable section
namespace TaylorGalois.Mittag.SquareClassFibers

/-- Equality of the chosen squarefree representatives is exactly
equality of positive integral square classes. -/
theorem representative_eq_iff_mul_square {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    representative N=representative M ↔ IsSquare (N*M) := by
  obtain ⟨b,hb,hd⟩ := representative_spec N
  obtain ⟨c,hc,he⟩ := representative_spec M
  have hbpos : 0 < b := by
    by_contra h
    have : b=0 := by omega
    simp [this] at hb
    omega
  have hcpos : 0 < c := by
    by_contra h
    have : c=0 := by omega
    simp [this] at hc
    omega
  have hprod : N*M=(b*c)^2*(representative N*representative M) := by
    calc
      N*M=(b^2*representative N)*(c^2*representative M) :=
        congrArg₂ (fun x y : ℕ => x*y) hb.symm hc.symm
      _ = _ := by ring
  constructor
  · intro h
    refine ⟨b*c*representative N,?_⟩
    rw [hprod,h]
    ring
  · intro hs
    rw [hprod] at hs
    apply Nat.dvd_antisymm
    · exact squarefree_dvd_of_scaled_square hd (Nat.mul_pos hbpos hcpos) hs
    · apply squarefree_dvd_of_scaled_square he (Nat.mul_pos hbpos hcpos)
      simpa only [mul_comm (representative M) (representative N)] using hs

/-- The product-class map identifies two indices precisely when the
product of their consecutive products is a square. -/
theorem productClass_eq_iff (s h n m : ℕ) :
    productClass s h n=productClass s h m ↔
      IsSquare ((n+s+1).ascFactorial h*(m+s+1).ascFactorial h) :=
  representative_eq_iff_mul_square
    (Nat.ascFactorial_pos (n+s) h) (Nat.ascFactorial_pos (m+s) h)

end TaylorGalois.Mittag.SquareClassFibers

import TaylorGalois.HalfHighKernelCertificate

/-! # A finite Boolean range checker for the integer kernel inequalities -/

namespace TaylorGalois.Primes.HalfHigh

def checkRange (A : KernelData) (start len : ℕ) : Bool :=
  (List.range len).all (fun i => decide (A.GoodAt (start+i)))

theorem checkRange_correct (A : KernelData) (start len : ℕ)
    (h : checkRange A start len = true) :
    ∀ i : Fin len, A.GoodAt (start+i.val) := by
  intro i
  exact of_decide_eq_true ((List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt))

end TaylorGalois.Primes.HalfHigh

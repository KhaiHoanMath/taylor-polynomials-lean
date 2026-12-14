import TaylorGalois.HalfReducedBinomial

/-!
# Closed infinite families at the exact half-integral cutoff

The examples include even composite degrees with alternating group,
which are not consequences of the small-prime-support theorem.
-/

namespace TaylorGalois.Binomial
open Polynomial Central PrimeSupply

private theorem rational_half_threshold {a : ℤ} {n : ℕ}
    (hn : 1≤n) (ha : 100*a.natAbs≤n) : halfThreshold ℚ a 0≤n := by
  have hR : ramificationBound ℚ≤1 :=
    ramificationBound_le ℚ (by decide) (Inertia.unramified_rat 1)
  rw [halfThreshold,Nat.ceil_le,max_le_iff,max_le_iff]
  exact ⟨by exact_mod_cast ha,by simp,by exact_mod_cast hR.trans hn⟩

/-- The complete square-class classification over `ℚ`, with the
numerical cutoff `100*|a|` and no degree upper bound. -/
theorem half_rational_classification {a : ℤ} {n : ℕ}
    (ha : a.natAbs.Coprime 2) (hn : 100*a.natAbs≤n) :
    let g := B ((a:ℚ)/2) n
    Irreducible g ∧
      (image g=alt g ↔ Even n ∧ IsSquare ((-1:ℚ)^(n/2)*a*((a:ℚ)+2*n))) ∧
      (image g=⊤ ↔ ¬(Even n ∧ IsSquare ((-1:ℚ)^(n/2)*a*((a:ℚ)+2*n)))) := by
  have ha' : a≠0 := fun hz => nonintegral ha (by decide) (hz.symm ▸ dvd_zero _)
  have hpos := Int.natAbs_pos.mpr ha'
  exact half_classification_of_reduced_threshold ℚ (n:=n) ha
    (rational_half_threshold (a:=a) (n:=n) (by omega) hn)

/-- Every odd degree at least 100 has full symmetric group for `a=1`. -/
theorem half_one_symmetric_odd {n : ℕ} (hn : 100≤n) (ho : Odd n) :
    Irreducible (B (1/2:ℚ) n) ∧ image (B (1/2:ℚ) n)=⊤ := by
  have h := half_group_of_reduced_threshold ℚ (a:=1) (n:=n) (by decide)
    (rational_half_threshold (a:=1) (n:=n) (by omega) (by simpa using hn))
  exact ⟨h.1,h.2.2 ho⟩

/-- An unbounded family of even composite degrees with alternating group:
`2n+1=(2k+1)^2` when `n=2k(k+1)`. -/
theorem half_one_triangular_alternating (k : ℕ) (hk : 100≤2*k*(k+1)) :
    Irreducible (B (1/2:ℚ) (2*k*(k+1))) ∧
      image (B (1/2:ℚ) (2*k*(k+1)))=alt (B (1/2:ℚ) (2*k*(k+1))) := by
  have h := half_classification_of_reduced_threshold ℚ (a:=1) (n:=2*k*(k+1)) (by decide)
    (rational_half_threshold (a:=1) (n:=2*k*(k+1)) (by omega) (by simpa using hk))
  refine ⟨h.1,h.2.1.mpr ?_⟩
  unfold CountField.criterion
  have he : Even (2*k*(k+1)) := even_two.mul_right k |>.mul_right (k+1)
  refine ⟨he,?_⟩
  have hhalf : 2*k*(k+1)/2=k*(k+1) := by rw [mul_assoc]; omega
  rw [hhalf,(Nat.even_mul_succ_self k).neg_one_pow]
  refine ⟨2*(k:ℚ)+1,?_⟩
  push_cast
  ring

end TaylorGalois.Binomial

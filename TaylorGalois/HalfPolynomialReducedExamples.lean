import TaylorGalois.HalfPolynomialReduced

/-!
# Explicit polynomial-weight families at the complete reduced cutoff

The linear polynomial `A(T)=T+1` gives an unbounded family with a genuine
leading-value exclusion. The cutoff is independent of the factorial
power, and includes arbitrary composite section degrees.
-/

namespace TaylorGalois.Reciprocal.PolynomialWeights
open PrimeSupply Polynomial Finset
open scoped Classical

noncomputable def linearWeightSection (r n : ℕ) : ℚ[X] :=
  ∑ i ∈ range (n+1),monomial i (((i:ℚ)+1)/((1/2+(i:ℚ))*(i.factorial:ℚ)^r))

/-- Every section of this linear-weight family past degree 900 is
irreducible and contains the alternating group; odd degrees are symmetric. -/
theorem linear_weight_group (r : ℕ) {n : ℕ} (hn : 900 ≤ n) :
    Irreducible (linearWeightSection r n) ∧
      Central.alt (linearWeightSection r n) ≤ Central.image (linearWeightSection r n) ∧
      (Odd n → Central.image (linearWeightSection r n) = ⊤) := by
  let A : ℤ[X] := X+1
  let u : ℕ → ℚ := fun i => ((i:ℚ)+1)/((1/2+(i:ℚ))*(i.factorial:ℚ)^r)
  have hu (i : ℕ) : u i ≠ 0 := by
    unfold u
    have hf : (0:ℚ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
    positivity
  have he : HasTail 1 2 A 1 0 r u := by
    intro i _
    simp [A,u]
  have hdegree : A.natDegree = 1 := by
    simpa only [A,Polynomial.C_1] using (Polynomial.natDegree_X_add_C (1:ℤ))
  have hk : specialNumerator A 1 2 = 1 := by
    norm_num [specialNumerator,hdegree,A,Finset.sum_range_succ,Polynomial.coeff_one]
  have hh : height A = 1 := by
    norm_num [height,hdegree,A,Finset.range_add_one,Polynomial.coeff_one]
  have hR : ramificationBound ℚ ≤ 1 :=
    ramificationBound_le ℚ (by decide) (Inertia.unramified_rat 1)
  have hthreshold : halfThreshold ℚ 1 0 ≤ n := by
    rw [halfThreshold,Nat.ceil_le,max_le_iff,max_le_iff]
    exact ⟨by norm_num; exact_mod_cast (show 100 ≤ n by omega),by simp,
      by exact_mod_cast hR.trans (show 1 ≤ n by omega)⟩
  have h := group_at_half_appendix_bound ℚ (a:=1) (A:=A) (D:=1) (J:=0) (r:=r) (u:=u)
    (by decide) (by decide) hu he (by rw [hk]; decide) hthreshold
    (by omega) (by omega) (by rw [hk]; norm_num; omega)
    (by rw [hdegree]; norm_num; exact hn)
    (by rw [hdegree,hh]; norm_num; omega)
    (by simp [prefixHeight])
  let P (f : ℚ[X]) := Irreducible f ∧ Central.alt f ≤ Central.image f ∧
    (Odd n → Central.image f = ⊤)
  have hmap : (∑ i ∈ range (n+1),monomial i (u i)).map (Rat.castHom ℚ) =
      linearWeightSection r n := by
    simp only [Rat.castHom_rat,Polynomial.map_id,linearWeightSection,u]
  exact Eq.mp (congrArg P hmap) h

/-- A composite degree immediately beyond the old certified range. -/
example (r : ℕ) :
    Irreducible (linearWeightSection r 1036800) ∧
      Central.alt (linearWeightSection r 1036800) ≤
        Central.image (linearWeightSection r 1036800) :=
  ⟨(linear_weight_group r (by decide : 900 ≤ 1036800)).1,
    (linear_weight_group r (by decide : 900 ≤ 1036800)).2.1⟩

/-- An odd degree in the former intermediate gap has full symmetry. -/
example (r : ℕ) : Central.image (linearWeightSection r 1036801) = ⊤ :=
  (linear_weight_group r (by decide : 900 ≤ 1036801)).2.2 (by decide)

end TaylorGalois.Reciprocal.PolynomialWeights

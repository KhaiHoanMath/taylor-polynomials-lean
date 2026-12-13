import TaylorGalois.RandomNoncyclotomicAtoms
import TaylorGalois.RandomIntegerFactorCandidates

/-!
# Excluding small noncyclotomic integer factors

This combines the actual weighted sparse-coefficient bound with a finite
candidate count. The bound is uniform over all monic rationally irreducible
integer divisors of degree at most D. No arithmetic or probability estimate
is left as a hypothesis.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

/-- A noncyclotomic monic irreducible integer factor of bounded degree. -/
def SmallNoncyclotomicFactor {L n : ℕ} (D : ℕ) (a : Fin n → Fin L) : Prop :=
  ∃ J : ℤ[X], J.Monic ∧ Irreducible (J.map (Int.castRingHom ℚ)) ∧
    ¬OdlyzkoPoonen.HasCyclotomicDivisor J ∧ J.natDegree≤D ∧
      J ∣ monicPolynomial (R := ℤ) a

/-- A strictly positive normalized law on at least two letters has a common
atom bound strictly between zero and one. -/
theorem positive_law_max_atom {L : ℕ} (hL : 2≤L) {p : Fin L → ℝ}
    (hp : ∀ a,0<p a) (hs : ∑ a,p a=1) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ∀ a,p a≤ρ := by
  let : NeZero L := ⟨by omega⟩
  let : Nontrivial (Fin L) := Fin.nontrivial_iff_two_le.mpr hL
  obtain ⟨a,ha,hmax⟩ := exists_max_image univ p univ_nonempty
  refine ⟨p a,hp a,?_,fun b => hmax b (mem_univ _)⟩
  obtain ⟨b,hba⟩ := exists_ne a
  have hab : a≠b := hba.symm
  have hsum : p a+p b≤1 := by
    rw [← hs,← sum_pair hab]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (hp _).le)
  linarith [hp b]

/-- Explicit small-factor probability bound. The constants depend only on
the law and its finite alphabet, and precede the cutoff and sampled degree. -/
theorem positive_law_small_noncyclotomic_bound {L : ℕ} (hL : 2≤L)
    {p : Fin L → ℝ} (hp : ∀ a,0<p a) (hs : ∑ a,p a=1) :
    ∃ ρ K : ℝ, 0<ρ ∧ ρ<1 ∧ 0<K ∧ ∃ N : ℕ, 2≤N ∧
      ∀ n : ℕ, N≤n → ∀ D : ℕ, 1≤D → D≤n →
      eventMass (vectorMass (fun _ : Fin n => p)) (SmallNoncyclotomicFactor D) ≤
        Real.exp ((1+2*Real.log ((L:ℝ)+2))*(D:ℝ)^2) *
          ρ^(n/⌈K*(D:ℝ)*Real.log (n:ℝ)^3⌉₊) := by
  obtain ⟨ρ,hρ,hρ1,hmax⟩ := positive_law_max_atom hL hp hs
  obtain ⟨K,hK,N,hN,hbound⟩ := exists_noncyclotomic_factor_sparse_bound
    (fun a => (hp a).le) hs hρ.le hρ1.le hmax
  refine ⟨ρ,K,hρ,hρ1,hK,N,hN,?_⟩
  intro n hn D hD hDn
  let s := (integerFactorCandidates L D).filter (fun J =>
    J.Monic ∧ Irreducible (J.map (Int.castRingHom ℚ)) ∧ J.coeff 0≠0 ∧
      ¬OdlyzkoPoonen.HasCyclotomicDivisor J ∧ J.natDegree≤D)
  have hcover (a : Fin n → Fin L) (ha : SmallNoncyclotomicFactor D a) :
      ∃ J ∈ s, J ∣ monicPolynomial (R := ℤ) a := by
    obtain ⟨J,hJ,hirr,hcyc,hdeg,hdiv⟩ := ha
    have hdpos : 1≤J.natDegree := by
      have hh := hirr.natDegree_pos
      rwa [hJ.natDegree_map] at hh
    have hzero : J.coeff 0≠0 := by
      intro h0
      obtain ⟨R,hR⟩ := hdiv
      apply monicPolynomial_coeff_zero_ne_zero a
      rw [hR,mul_coeff_zero,h0,zero_mul]
    exact ⟨J,mem_filter.mpr ⟨monic_integer_factor_mem_candidates (by omega) a hJ
      hdiv hdpos hdeg,hJ,hirr,hzero,hcyc,hdeg⟩,hdiv⟩
  calc
    _ ≤ ∑ J ∈ s, eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => J ∣ monicPolynomial (R := ℤ) a) :=
      eventMass_le_sum_of_cover (vectorMass_nonneg (fun _ a => (hp a).le)) s _ _ hcover
    _ ≤ ∑ _J ∈ s, ρ^(n/⌈K*(D:ℝ)*Real.log (n:ℝ)^3⌉₊) := by
      apply sum_le_sum
      intro J hJs
      obtain ⟨_,hm,hi,h0,hc,hd⟩ := mem_filter.mp hJs
      exact hbound n hn D hD hDn J hm hi h0 hc hd
    _ = (s.card:ℝ)*ρ^(n/⌈K*(D:ℝ)*Real.log (n:ℝ)^3⌉₊) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ.le _)
      have hcard : (s.card:ℝ)≤(integerFactorCandidates L D).card := by
        exact_mod_cast card_filter_le (integerFactorCandidates L D) _
      exact hcard.trans (card_integerFactorCandidates_le_exp (by omega : 1≤L) D)

end TaylorGalois.RandomPolynomial

import TaylorGalois.RandomSmallFactorSieve
import TaylorGalois.RandomCommonDegreeXAdic
import TaylorGalois.RandomDyadicWindows

/-!
# Rational reducibility and the complementary common-degree event

A small integral factor is handled by the proved small-factor estimate.
Every other rational reducibility witness gives an actual common degree
in all finite reductions. Removing powers of X and taking dyadic windows
uses only finite event covers; no probabilistic independence is assumed.
-/
noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped Classical BigOperators
variable {I : Type*} [Fintype I] {L n : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

omit [Fintype I] in
theorem reducible_small_or_joint_large (hn : 2 ≤ n) (D : ℕ)
    (a : Fin n → Fin L) (hred : ¬Irreducible (monicPolynomial (R := ℚ) a)) :
    SmallIntegerFactor D a ∨
      ∃ d ∈ Icc (D+1) (n/2),jointFactorDegreeEvent q d a := by
  rcases reducible_monicPolynomial_small_or_joint_large q (c := D) hn a hred with h | ⟨d,hlo,hhi,hfac⟩
  · exact Or.inl h
  · exact Or.inr ⟨d,mem_Icc.mpr ⟨hlo,hhi⟩,hfac⟩

theorem reducible_mass_le_small_and_joint_large (hn : 2 ≤ n)
    {p : Fin L → ℝ} (hp : ∀ a,0≤p a) (D : ℕ) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ¬Irreducible (monicPolynomial (R := ℚ) a)) ≤
      eventMass (vectorMass (fun _ : Fin n => p)) (SmallIntegerFactor D)+
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∃ d ∈ Icc (D+1) (n/2),jointFactorDegreeEvent q d a) := by
  unfold eventMass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro a _
  have hw := vectorMass_nonneg (fun _ a => hp a) a
  by_cases hr : ¬Irreducible (monicPolynomial (R := ℚ) a)
  · rw [if_pos hr]
    rcases reducible_small_or_joint_large q hn D a hr with h | h
    · rw [if_pos h]
      split <;> linarith
    · rw [if_pos h]
      split <;> linarith
  · rw [if_neg hr]
    split <;> split <;> linarith

/-- The complete finite reduction to small factors, one X-adic error,
and large shifted common degrees. -/
theorem reducible_mass_le_small_X_and_shifted (hn : 2 ≤ n)
    {p : Fin L → ℝ} (hp : ∀ a,0≤p a) (hs : ∑ a,p a=1)
    (D σ : ℕ) (hσ : σ ≤ n) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ¬Irreducible (monicPolynomial (R := ℚ) a)) ≤
      eventMass (vectorMass (fun _ : Fin n => p)) (SmallIntegerFactor D)+
      (∑ i,zeroResidueMass (q i) p^σ)+
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∃ d ∈ Icc (D+1) (n/2),jointShiftedUnitFactorDegreeEvent q d σ a) := by
  have h₁ := reducible_mass_le_small_and_joint_large q hn hp D
  have h₂ := jointFactor_window_mass_le_X_and_shifted q hp hs (Icc (D+1) (n/2)) σ hσ
  linarith

/-- Dyadic coverage of the large shifted degree event. The upper-half
restriction is retained inside each window. -/
theorem large_shifted_mass_le_dyadic {p : Fin L → ℝ} (hp : ∀ a,0≤p a)
    {K : ℕ} (hK : 0<K) (σ : ℕ) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ∃ d ∈ Icc K (n/2),jointShiftedUnitFactorDegreeEvent q d σ a) ≤
      ∑ j ∈ dyadicStages K n,eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∃ d ∈ Ico (2^j*K) (2*(2^j*K)),d≤n/2 ∧
          jointShiftedUnitFactorDegreeEvent q d σ a) := by
  apply eventMass_le_sum_of_cover (vectorMass_nonneg (fun _ a => hp a))
  rintro a ⟨d,hd,hfac⟩
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hd
  obtain ⟨j,hj,hlo',hhi'⟩ := dyadic_cover hK hlo (hhi.trans (Nat.div_le_self n 2))
  exact ⟨j,hj,d,mem_Ico.mpr ⟨hlo',hhi'⟩,hhi,hfac⟩

end TaylorGalois.RandomPolynomial

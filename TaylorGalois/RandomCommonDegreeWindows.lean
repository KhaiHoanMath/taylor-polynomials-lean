import TaylorGalois.RandomCommonDegreeParameters
import TaylorGalois.RandomSmoothRegularity
import TaylorGalois.RandomDyadicWindows
import TaylorGalois.RandomFactorXReduction

/-!
# Common-degree windows and powers of X

One smooth-part regularity failure is charged for the whole degree
window. All coordinate shifts created by removing powers of X are
retained explicitly. These are actual weighted polynomial events;
normalizing the coefficient law makes them probabilities.
-/
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {L n : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

def smoothRegularEvent (ℓ s T : ℕ) (a : Fin n → Fin L) : Prop :=
  ∀ i,
    (factorPart (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
      (monicPolynomial a)).natDegree ≤ s ∧
    (monicDivisors (factorPart
      (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
      (monicPolynomial a))).card ≤ T

theorem shifted_regular_mass_le_sum {p : Fin L → ℝ} (hp : ∀ x, 0 ≤ p x)
    (ℓ s T d σ : ℕ) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => smoothRegularEvent q ℓ s T a ∧
        jointShiftedUnitFactorDegreeEvent q d σ a) ≤
      ∑ r : I → Fin σ, eventMass (vectorMass (fun _ : Fin n => p))
        (regularCommonDegreeEvent q ℓ s T (fun i => d-(r i).val)) := by
  apply eventMass_le_sum_of_cover (vectorMass_nonneg (fun _ x => hp x)) univ
  rintro a ⟨hreg,he⟩
  choose r hr using he
  refine ⟨r,mem_univ _,?_⟩
  intro i
  obtain ⟨g,hg0,_,hgf⟩ := hr i
  exact ⟨(hreg i).1,(hreg i).2,g,hg0,hgf⟩

theorem smoothRegular_failure_mass_le {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ : ℕ) (hℓ : 800 ≤ ℓ) (hlog : 1000 ≤ Real.log ℓ)
    (hmdeg : smoothDegreeCap ℓ+ℓ ≤ m) (hmmul : 2*ℓ*smoothMomentOrder ℓ ≤ m) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ¬smoothRegularEvent q ℓ (smoothDegreeCap ℓ) (smoothDivisorCap ℓ) a) ≤
      Fintype.card I * (smoothDegreeConstant*(ℓ : ℝ)^(-3/5 : ℝ)+
        (400/199 : ℝ)*(ℓ : ℝ)^(-1/40000 : ℝ)+3*jointBoundedDiscrepancy q p n m) := by
  apply le_trans _ (joint_smooth_irregular_mass q hp n m ℓ hℓ hlog hmdeg hmmul)
  apply eventMass_mono (vectorMass_nonneg (fun _ a => hp a))
  intro a ha
  simpa only [smoothRegularEvent,not_forall,not_and_or,not_le] using ha

/-- A full finite four-prime degree-window bound, including the exact
number of possible X-adic shifts and a single regularity error. -/
theorem common_degree_window_mass_le {L : ℕ} (q : Fin 4 → ℕ)
    [∀ i, Fact (q i).Prime] {p : Fin L → ℝ} (hp : ∀ x, 0 ≤ p x)
    (n m ℓ K σ : ℕ) (hℓ : 800 ≤ ℓ) (hlog : 1000 ≤ Real.log ℓ)
    (hmdeg : smoothDegreeCap ℓ+ℓ ≤ m) (hmmul : 2*ℓ*smoothMomentOrder ℓ ≤ m)
    (hk : ∀ d ∈ Ico K (2*K), d ≤ n/2 → ∀ r : Fin 4 → Fin σ, ∀ i,
      smoothDegreeCap ℓ+2*commonDegreeSieveOrder ℓ*ℓ ≤ d-(r i).val)
    (hm : ∀ d ∈ Ico K (2*K), d ≤ n/2 → ∀ r : Fin 4 → Fin σ, ∀ i,
      smoothDegreeCap ℓ+(d-(r i).val)+2*commonDegreeSieveOrder ℓ*ℓ ≤ m) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ∃ d ∈ Ico K (2*K), d ≤ n/2 ∧
        jointShiftedUnitFactorDegreeEvent q d σ a) ≤
      4*(smoothDegreeConstant*(ℓ : ℝ)^(-3/5 : ℝ)+
        (400/199 : ℝ)*(ℓ : ℝ)^(-1/40000 : ℝ)+3*jointBoundedDiscrepancy q p n m)+
      (K : ℝ)*(σ : ℝ)^4*(8192*(ℓ : ℝ)^(-28/25 : ℝ)+
        (6912*Real.exp 26)*(ℓ : ℝ)^31*jointBoundedDiscrepancy q p n m) := by
  let : DecidableEq (Fin 4) := fun a b => Classical.propDecidable (a = b)
  let w := vectorMass (fun _ : Fin n => p)
  let R : (Fin n → Fin L) → Prop := smoothRegularEvent q ℓ (smoothDegreeCap ℓ) (smoothDivisorCap ℓ)
  let B := 8192*(ℓ : ℝ)^(-28/25 : ℝ)+
    (6912*Real.exp 26)*(ℓ : ℝ)^31*jointBoundedDiscrepancy q p n m
  have hB : 0 ≤ B := by
    dsimp [B]
    have := jointBoundedDiscrepancy_nonneg q p n m
    positivity
  have hlocal (d : ℕ) (hd : d ∈ Ico K (2*K)) :
      eventMass w (fun a => R a ∧ d ≤ n/2 ∧
        jointShiftedUnitFactorDegreeEvent q d σ a) ≤ (σ : ℝ)^4*B := by
    by_cases hdn : d ≤ n/2
    · have hcover : eventMass w (fun a => R a ∧ d ≤ n/2 ∧
          jointShiftedUnitFactorDegreeEvent q d σ a) ≤
          eventMass w (fun a => R a ∧ jointShiftedUnitFactorDegreeEvent q d σ a) :=
        eventMass_mono (vectorMass_nonneg (fun _ x => hp x)) (fun _ h => ⟨h.1,h.2.2⟩)
      apply hcover.trans
      apply (shifted_regular_mass_le_sum q hp ℓ (smoothDegreeCap ℓ)
        (smoothDivisorCap ℓ) d σ).trans
      calc
        _ ≤ ∑ _r : Fin 4 → Fin σ, B := sum_le_sum (fun r _ =>
          regularCommonDegree_four_power_bound q hp n m ℓ (smoothDegreeCap ℓ)
            (fun i => d-(r i).val) (by omega) (hk d hd hdn r) (hm d hd hdn r))
        _ = _ := by simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_pow]
    · have he : eventMass w (fun a => R a ∧ d ≤ n/2 ∧
          jointShiftedUnitFactorDegreeEvent q d σ a) = 0 := by
        simp [eventMass,hdn]
      rw [he]
      positivity
  have hh := eventMass_exists_le_regularity (vectorMass_nonneg (fun _ x => hp x))
    (Ico K (2*K)) (fun d a => d ≤ n/2 ∧ jointShiftedUnitFactorDegreeEvent q d σ a) R
  have hbad := smoothRegular_failure_mass_le q hp n m ℓ hℓ hlog hmdeg hmmul
  simp only [Fintype.card_fin] at hbad
  calc
    _ ≤ eventMass w (fun a => ¬R a)+
      ∑ d ∈ Ico K (2*K),eventMass w (fun a => R a ∧ d ≤ n/2 ∧
        jointShiftedUnitFactorDegreeEvent q d σ a) := hh
    _ ≤ 4*(smoothDegreeConstant*(ℓ : ℝ)^(-3/5 : ℝ)+
        (400/199 : ℝ)*(ℓ : ℝ)^(-1/40000 : ℝ)+3*jointBoundedDiscrepancy q p n m)+
      ∑ _d ∈ Ico K (2*K),(σ : ℝ)^4*B := add_le_add hbad (sum_le_sum hlocal)
    _ = _ := by
      rw [sum_const,Nat.card_Ico,show 2*K-K=K by omega,nsmul_eq_mul]
      dsimp only [B]
      ring

end TaylorGalois.RandomPolynomial

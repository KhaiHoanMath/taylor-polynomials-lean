import TaylorGalois.RandomCommonDegree
import TaylorGalois.RandomFactorXReduction

/-!
# X-adic shifts in the actual common-degree sieve

Removing powers of `X` gives at most `s₀^r` vectors of nearby factor
degrees. The exceptional prefix-zero event is bounded once for an entire
finite degree window, rather than once for each degree.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical
variable {I : Type*} [Fintype I] {L n : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

def commonDegreeRegularity (ℓ s T : ℕ) (a : Fin n → Fin L) : Prop :=
  ∀ i,
    (factorPart (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
      (monicPolynomial a)).natDegree ≤ s ∧
    (monicDivisors (factorPart
      (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
      (monicPolynomial a))).card ≤ T

def noLargeXPower (s₀ : ℕ) (a : Fin n → Fin L) : Prop :=
  ∀ i, ¬(X : (ZMod (q i))[X])^s₀ ∣ monicPolynomial a

omit [Fintype I] in
theorem regularJointFactor_shift_cover {ℓ s T d s₀ : ℕ}
    (a : Fin n → Fin L) (hreg : commonDegreeRegularity q ℓ s T a)
    (hfac : jointFactorDegreeEvent q d a) (hX : noLargeXPower q s₀ a) :
    ∃ r : I → Fin s₀, regularCommonDegreeEvent q ℓ s T (fun i => d-(r i).val) a := by
  have hh := joint_factor_shifted_unit_of_no_X_power q a hfac hX
  choose r g hg0 _hrd hgf using hh
  exact ⟨r,fun i => ⟨(hreg i).1,(hreg i).2,g i,hg0 i,hgf i⟩⟩

theorem regularJointFactor_no_X_mass_le_sum {p : Fin L → ℝ}
    (hp : ∀ a, 0 ≤ p a) (ℓ s T d s₀ : ℕ) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => commonDegreeRegularity q ℓ s T a ∧
        jointFactorDegreeEvent q d a ∧ noLargeXPower q s₀ a) ≤
      ∑ r : I → Fin s₀, eventMass (vectorMass (fun _ : Fin n => p))
        (regularCommonDegreeEvent q ℓ s T (fun i => d-(r i).val)) := by
  apply eventMass_le_sum_of_cover (vectorMass_nonneg (fun _ a => hp a)) univ
  intro a ha
  obtain ⟨r,hr⟩ := regularJointFactor_shift_cover q a ha.1 ha.2.1 ha.2.2
  exact ⟨r,mem_univ _,hr⟩

theorem regularJointFactor_no_X_mass_le {p : Fin L → ℝ}
    (hp : ∀ a, 0 ≤ p a) (m ℓ s T v d s₀ : ℕ)
    (hk : s+2*v*ℓ+s₀ ≤ d+1)
    (hm : s+d+2*v*ℓ ≤ m)
    (hv : (6:ℝ)*Fintype.card I*(1+Real.log ℓ) ≤ 2*v+1) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => commonDegreeRegularity q ℓ s T a ∧
        jointFactorDegreeEvent q d a ∧ noLargeXPower q s₀ a) ≤
      (s₀:ℝ)^Fintype.card I *
        ((2:ℝ)^(Fintype.card I+1)*(T:ℝ)^Fintype.card I*jointPrimeEuler q ℓ +
          (2*v+1:ℝ)*(T:ℝ)^(2*Fintype.card I)*2^(2*v)*jointBoundedDiscrepancy q p n m) := by
  apply (regularJointFactor_no_X_mass_le_sum q hp ℓ s T d s₀).trans
  calc
    _ ≤ ∑ _r : I → Fin s₀,
        ((2:ℝ)^(Fintype.card I+1)*(T:ℝ)^Fintype.card I*jointPrimeEuler q ℓ +
          (2*v+1:ℝ)*(T:ℝ)^(2*Fintype.card I)*2^(2*v)*jointBoundedDiscrepancy q p n m) := by
      apply sum_le_sum
      intro r _
      apply regularCommonDegree_mass_le q hp n m ℓ s T v (fun i => d-(r i).val)
      · intro i
        have := (r i).isLt
        omega
      · intro i
        omega
      · exact hv
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow]

/-- The X-adic cost is uniform over all factor degrees. -/
theorem noLargeXPower_failure_mass_le {p : Fin L → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a,p a=1) {s₀ : ℕ} (hs₀ : s₀ ≤ n) :
    eventMass (vectorMass (fun _ : Fin n => p)) (fun a => ¬noLargeXPower q s₀ a) ≤
      ∑ i,zeroResidueMass (q i) p^s₀ := by
  have hh := eventMass_le_sum_of_cover (vectorMass_nonneg (fun _ a => hp a)) univ
    (fun a : Fin n → Fin L => ¬noLargeXPower q s₀ a)
    (fun i a => (X : (ZMod (q i))[X])^s₀ ∣ monicPolynomial a) (by
      intro a ha
      simp only [noLargeXPower,not_forall,not_not] at ha
      obtain ⟨i,hi⟩ := ha
      exact ⟨i,mem_univ _,hi⟩)
  apply hh.trans_eq
  apply sum_congr rfl
  intro i _
  exact monicPolynomial_X_pow_mass (q i) p hs hs₀

private theorem mass_split_upper {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ x,0≤w x) (E B : Ω → Prop) :
    eventMass w E ≤ eventMass w B+eventMass w (fun a => E a ∧ ¬B a) := by
  unfold eventMass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro a _
  by_cases he : E a <;> by_cases hb : B a <;> simp [he,hb,hw]

/-- Removing powers of `X` for a whole finite degree family costs only
one geometric exceptional term, before any dyadic decomposition. -/
theorem jointFactor_window_mass_le_X_and_shifted {p : Fin L → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a,p a=1)
    (D : Finset ℕ) (s₀ : ℕ) (hs₀ : s₀ ≤ n) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ∃ d ∈ D,jointFactorDegreeEvent q d a) ≤
      (∑ i,zeroResidueMass (q i) p^s₀) +
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∃ d ∈ D,jointShiftedUnitFactorDegreeEvent q d s₀ a) := by
  let w := vectorMass (fun _ : Fin n => p)
  let E : (Fin n → Fin L) → Prop := fun a => ∃ d ∈ D,jointFactorDegreeEvent q d a
  have hw : ∀ a,0≤w a := vectorMass_nonneg (fun _ a => hp a)
  have hh := mass_split_upper hw E (fun a => ¬noLargeXPower q s₀ a)
  apply hh.trans
  apply add_le_add (noLargeXPower_failure_mass_le q hp hs hs₀)
  apply eventMass_mono hw
  rintro a ⟨⟨d,hd,hfac⟩,hx⟩
  exact ⟨d,hd,joint_factor_shifted_unit_of_no_X_power q a hfac (not_not.mp hx)⟩

/-- Smooth irregularity and the X-adic exception are each charged once
for the entire finite set of candidate common degrees. -/
theorem jointFactor_window_mass_le {p : Fin L → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a,p a=1)
    (D : Finset ℕ) (ℓ s T s₀ : ℕ) (hs₀ : s₀ ≤ n) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ∃ d ∈ D,jointFactorDegreeEvent q d a) ≤
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ¬commonDegreeRegularity q ℓ s T a) +
      (∑ i,zeroResidueMass (q i) p^s₀) +
      ∑ d ∈ D,∑ r : I → Fin s₀,
        eventMass (vectorMass (fun _ : Fin n => p))
          (regularCommonDegreeEvent q ℓ s T (fun i => d-(r i).val)) := by
  let w := vectorMass (fun _ : Fin n => p)
  let E : (Fin n → Fin L) → Prop := fun a => ∃ d ∈ D,jointFactorDegreeEvent q d a
  let R := commonDegreeRegularity q ℓ s T (n := n) (L := L)
  let X := noLargeXPower q s₀ (n := n) (L := L)
  have hw : ∀ a,0≤w a := vectorMass_nonneg (fun _ a => hp a)
  have h₁ := mass_split_upper hw E (fun a => ¬R a)
  have h₂ := mass_split_upper hw (fun a => E a ∧ ¬¬R a) (fun a => ¬X a)
  have h₃ := noLargeXPower_failure_mass_le q hp hs hs₀
  have hgood : eventMass w (fun a => (E a ∧ ¬¬R a) ∧ ¬¬X a) ≤
      ∑ d ∈ D,∑ r : I → Fin s₀,eventMass w
        (regularCommonDegreeEvent q ℓ s T (fun i => d-(r i).val)) := by
    have hc := eventMass_le_sum_of_cover hw D
      (fun a => (E a ∧ ¬¬R a) ∧ ¬¬X a)
      (fun d a => R a ∧ jointFactorDegreeEvent q d a ∧ X a) (by
        rintro a ⟨⟨⟨d,hd,hfac⟩,hr⟩,hx⟩
        exact ⟨d,hd,not_not.mp hr,hfac,not_not.mp hx⟩)
    exact hc.trans (sum_le_sum (fun d _ => regularJointFactor_no_X_mass_le_sum q hp ℓ s T d s₀))
  dsimp only [w,E,R,X] at h₁ h₂ hgood
  linarith

end TaylorGalois.RandomPolynomial

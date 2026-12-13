import TaylorGalois.RandomCommonDegreeMain
import TaylorGalois.RandomRationalFactorEvents

/-!
# Actual covering of regular common-factor-degree events

The smooth part is chosen canonically from the sampled polynomial. A
unit-constant divisor splits into a smooth divisor of that part and a
rough factor. The covering preserves actual divisibility and residual
prime avoidance in every reduction coordinate.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical
variable (K : Type*) [Field K] [Fintype K]

theorem smoothRoughDivisor_ext {ℓ s k T : ℕ}
    {e f : SmoothRoughDivisor K ℓ s k T}
    (hB : e.1.val.val.2.val = f.1.val.val.2.val)
    (hD : e.2.1.val = f.2.1.val) (hR : e.2.2.val.val = f.2.2.val.val) : e = f := by
  rcases e with ⟨B,D,R⟩
  rcases f with ⟨B',D',R'⟩
  have hBB : B = B' := Subtype.ext (Subtype.ext (boundedMonic_val_injective K s hB))
  subst B'
  have hDD : D = D' := Subtype.ext hD
  subst D'
  have hRR : R = R' := Subtype.ext (Subtype.ext hR)
  subst R'
  rfl

theorem exists_smoothRoughDivisor_of_unit_divisor {ℓ s k T : ℕ} {f D : K[X]}
    (hf : f.Monic) (hD : D.Monic) (hDk : D.natDegree = k)
    (hD0 : D.coeff 0 ≠ 0) (hDf : D ∣ f)
    (hdeg : (factorPart (fun P => P ∈ unitPrimePolynomialsUpTo K ℓ) f).natDegree ≤ s)
    (hcount : (monicDivisors (factorPart (fun P => P ∈ unitPrimePolynomialsUpTo K ℓ) f)).card ≤ T) :
    ∃ e : SmoothRoughDivisor K ℓ s k T,
      smoothRoughModulus K e ∣ f ∧
      ∀ P ∈ unitPrimePolynomialsUpTo K ℓ, ¬smoothRoughModulus K e*P ∣ f := by
  let S := unitPrimePolynomialsUpTo K ℓ
  let B := factorPart (fun P => P ∈ S) f
  let D' := factorPart (fun P => P ∈ S) D
  let R := factorPart (fun P => P ∉ S) D
  let V := factorPart (fun P => P ∉ S) f
  have hB : B.Monic := factorPart_monic _ _
  have hD' : D'.Monic := factorPart_monic _ _
  have hR : R.Monic := factorPart_monic _ _
  have hDR : D'*R = D := factorPart_mul_complement _ hD
  have hBV : B*V = f := factorPart_mul_complement _ hf
  have hD'B : D' ∣ B := factorPart_dvd_factorPart _ hD.ne_zero hf.ne_zero hDf
  have hRV : R ∣ V := factorPart_dvd_factorPart _ hD.ne_zero hf.ne_zero hDf
  have hR0 : R.coeff 0 ≠ 0 := by
    intro hz
    apply hD0
    rw [← hDR,mul_coeff_zero,hz,mul_zero]
  have hdegR : R.natDegree = k-D'.natDegree := by
    have hh := congrArg natDegree hDR
    rw [natDegree_mul hD'.ne_zero hR.ne_zero,hDk] at hh
    omega
  let B₀ : RestrictedSmoothMonic K S s T :=
    ⟨⟨⟨⟨B.natDegree,Nat.lt_succ_of_le hdeg⟩,⟨B,hB,rfl⟩⟩,
      factorPart_idempotent _ _⟩,hcount⟩
  let D₀ : ↥(monicDivisors B₀.val.val.2.val) :=
    ⟨D',(mem_monicDivisors_iff hB).mpr ⟨hD',hD'B⟩⟩
  let R₀ : UnitRoughMonic K S (k-D₀.val.natDegree) :=
    ⟨⟨R,hR,hdegR⟩,hR0,factorPart_complement_eq_one _ _⟩
  let e : SmoothRoughDivisor K ℓ s k T := ⟨B₀,D₀,R₀⟩
  have he : smoothRoughModulus K e = B*R := rfl
  refine ⟨e,?_,?_⟩
  · rw [he,← hBV]
    exact mul_dvd_mul_left B hRV
  · intro P hP hd
    have hh : R*P ∣ V := by
      apply (mul_dvd_mul_iff_left hB.ne_zero).mp
      simpa only [he,mul_assoc,hBV] using hd
    have hPd : P ∣ V := (dvd_mul_left P R).trans hh
    exact factorPart_no_prime_dvd (fun P => P ∈ S)
      ((mem_unitPrimePolynomialsUpTo K ℓ P).mp hP).1
      ((mem_unitPrimePolynomialsUpTo K ℓ P).mp hP).2.2.1 hP hPd

variable {I : Type*} [Fintype I] {L n : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

/-- Regular smooth parts and actual unit-constant divisors of prescribed degrees. -/
def regularCommonDegreeEvent (ℓ s T : ℕ) (k : I → ℕ) (a : Fin n → Fin L) : Prop :=
  ∀ i,
    (factorPart (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
      (monicPolynomial a)).natDegree ≤ s ∧
    (monicDivisors (factorPart (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
      (monicPolynomial a))).card ≤ T ∧
    ∃ D : MonicDegree (ZMod (q i)) (k i),
      D.val.coeff 0 ≠ 0 ∧ D.val ∣ monicPolynomial a

omit [Fintype I] in
theorem regularCommonDegree_cover (ℓ s T : ℕ) (k : I → ℕ) (a : Fin n → Fin L)
    (ha : regularCommonDegreeEvent q ℓ s T k a) :
    ∃ e : ∀ i, SmoothRoughDivisor (ZMod (q i)) ℓ s (k i) T,
      (∀ i, smoothRoughModulus (ZMod (q i)) (e i) ∣ monicPolynomial a) ∧
      ∀ i P, P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ →
        ¬smoothRoughModulus (ZMod (q i)) (e i)*P ∣ monicPolynomial a := by
  have hh (i : I) : ∃ e : SmoothRoughDivisor (ZMod (q i)) ℓ s (k i) T,
      smoothRoughModulus (ZMod (q i)) e ∣ monicPolynomial a ∧
      ∀ P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ,
        ¬smoothRoughModulus (ZMod (q i)) e*P ∣ monicPolynomial a := by
    obtain ⟨hd,hτ,D,hD0,hDf⟩ := ha i
    exact exists_smoothRoughDivisor_of_unit_divisor (ZMod (q i)) (monicPolynomial_monic a)
      D.property.1 D.property.2 hD0 hDf hd hτ
  choose e he using hh
  exact ⟨e,fun i => (he i).1,fun i => (he i).2⟩

theorem regularCommonDegree_mass_le_sum {p : Fin L → ℝ} (hp : ∀ x, 0 ≤ p x)
    (ℓ s T : ℕ) (k : I → ℕ) :
    eventMass (vectorMass (fun _ : Fin n => p)) (regularCommonDegreeEvent q ℓ s T k) ≤
      ∑ e : ∀ i, SmoothRoughDivisor (ZMod (q i)) ℓ s (k i) T,
        eventMass (vectorMass (fun _ : Fin n => p))
          (fun a => (∀ i, smoothRoughModulus (ZMod (q i)) (e i) ∣ monicPolynomial a) ∧
            ∀ i P, P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ →
              ¬smoothRoughModulus (ZMod (q i)) (e i)*P ∣ monicPolynomial a) := by
  apply eventMass_le_sum_of_cover (vectorMass_nonneg (fun _ x => hp x))
  intro a ha
  obtain ⟨e,he⟩ := regularCommonDegree_cover q ℓ s T k a ha
  exact ⟨e,mem_univ _,he⟩

end TaylorGalois.RandomPolynomial

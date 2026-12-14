import TaylorGalois.RandomGaloisProbability
import TaylorGalois.AlphabetUniform
import TaylorGalois.AlphabetPromise

/-! # Unconditional bounded-alphabet conclusions -/

namespace TaylorGalois.Alphabet
open Filter Topology MeasureTheory Fourier26 Nat.Partrec
variable {L : ℕ} [NeZero L]

theorem proposition_2_12_unconditional (F : Type*) [Field F] [NumberField F]
    (hL : 26 ≤ L) :
    (∀ w : Word L, (series w).radius = 1) ∧
    Dense {w : Word L | oscillates F w} ∧ IsGδ {w : Word L | oscillates F w} ∧
    (∀ (w : Word L) (m : ℕ), ∃ v : Word L, (∀ i < m, v i = w i) ∧ oscillates F v) ∧
    ∃ p : Fin L → ℝ, (∀ j, 0 < p j) ∧ (∑ j, p j) = 1 ∧ FourierTest p ∧
      IsProbabilityMeasure (iid p) ∧ (iid p).IsOpenPosMeasure ∧
      ∀ᵐ w ∂iid p, Tendsto (rate F w) atTop (𝓝 0) :=
  proposition_2_12 F hL (RandomPolynomial.fourPrimeEstimate L)

theorem uniformEstimate_proved : UniformEstimate :=
  uniformEstimate_of_fourPrime RandomPolynomial.fourPrimeEstimate

theorem uniform_ae_zero_unconditional (F : Type*) [Field F] [NumberField F]
    (hL : 35 ≤ L) :
    ∀ᵐ w ∂iid (fun _ : Fin L => (L : ℝ)⁻¹), Tendsto (rate F w) atTop (𝓝 0) :=
  uniform_ae_zero_of_fourPrime F hL (RandomPolynomial.fourPrimeEstimate L)

/-- The rational continuation algorithm has unconditional correctness. -/
theorem proposition_2_13_unconditional (hL : 26 ≤ L) (b : Block L)
    (F : Type*) [Field F] [NumberField F] :
    (∀ i < b.1, zeroWord b i = read b i) ∧ Tendsto (rate F (zeroWord b)) atTop (𝓝 0) :=
  proposition_2_13 hL (RandomPolynomial.fourPrimeEstimate L) b F

/-- An oscillating continuation without a probability hypothesis. -/
def oscillatingWordClosed (hL : 26 ≤ L) (b : Block L) : Word L :=
  oscillatingWord hL (RandomPolynomial.fourPrimeEstimate L) b

theorem oscillatingWordClosed_spec (hL : 26 ≤ L) (b : Block L)
    (F : Type*) [Field F] [NumberField F] :
    (∀ i < b.1, oscillatingWordClosed hL b i = read b i) ∧
      oscillates F (oscillatingWordClosed hL b) :=
  oscillatingWord_spec hL (RandomPolynomial.fourPrimeEstimate L) b F

/-- The two explicit total families give unconditional nonsemidecidability. -/
theorem corollary_2_14_unconditional (hL : 26 ≤ L)
    (F : Type*) [Field F] [NumberField F] :
    (¬ REPred (fun c => converges F (switch (zeroWord (emptyBlock L)) (oscillatingWordClosed hL) c))) ∧
      ¬ REPred (fun c => ¬converges F (switch (oscillatingWordClosed hL (emptyBlock L)) zeroWord c)) :=
  corollary_2_14 hL (RandomPolynomial.fourPrimeEstimate L) F

/-- Transfer to a numbering with a supplied, verified template compiler. -/
theorem no_semidecision_unconditional (hL : 26 ≤ L)
    (F : Type*) [Field F] [NumberField F]
    {α : Type} [Primcodable α] (run : α → ℕ → Part (Fin L))
    (compile : Bool × Code → α) (hc : Computable compile)
    (hs : ∀ p i, program hL (RandomPolynomial.fourPrimeEstimate L) p i ∈ run (compile p) i) :
    (¬UnderPromise run (converges F)) ∧ (¬UnderPromise run (fun w => ¬converges F w)) :=
  no_semidecision hL (RandomPolynomial.fourPrimeEstimate L) F run compile hc hs

end TaylorGalois.Alphabet

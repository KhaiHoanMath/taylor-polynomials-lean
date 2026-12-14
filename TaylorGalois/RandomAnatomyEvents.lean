import TaylorGalois.RandomFactorPartition
import TaylorGalois.RandomAnatomyDefinitions
import TaylorGalois.RandomGaloisAnatomyParameters
import TaylorGalois.RandomPartitionNondivisibilityCover

/-! # Six concrete modular events covering Galois failure -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

def anatomyFailure {L n : ℕ} (q : ℕ) [Fact q.Prime]
    (j : Fin 6) (a : Fin n → Fin L) : Prop :=
  let source := factorPartition (monicPolynomial (R := ZMod q) a)
  ![ (∃ P ∈ normalizedFactors (monicPolynomial (R := ZMod q) a),
        multiplicityPowerCutoff n galoisAnatomyAlpha <
          (normalizedFactors (monicPolynomial (R := ZMod q) a)).count P),
     (∃ k l : ℕ, 1 ≤ k ∧ k ≤ n/4 ∧ 1 ≤ l ∧ l ≤ n/4 ∧
        anatomyGcdCutoff n galoisAnatomyAlpha < k.gcd l ∧
        ({k,l} : Multiset ℕ) ≤ source),
     (∃ r j : ℕ, 2 ≤ r ∧ r ≤ anatomySmallBlockCutoff n ∧ r ∣ n ∧
        1 ≤ j ∧ j < r ∧ ∃ u : Multiset ℕ, u ≤ source ∧ u.sum = n/r*j),
     (((source.filter (fun d => d ≤ logPartCutoff n ∧
        partIntervalStart n galoisAnatomyAlpha ≤ d)).card : ℝ) ≤
        (galoisAnatomyAlpha/32)*Real.log n),
     (((source.filter (fun d => d ≤ smallPartCutoff n ∧
        hasLargePrimeDivisor ((n : ℝ)^(1/8 : ℝ)) d)).card : ℝ) ≤ Real.log n/64),
     (∃ r : ℕ, 2 ≤ r ∧ (nondividingPartCount source
        (partIntervalStart n (2*galoisAnatomyAlpha)) (logPartCutoff n) r : ℝ) ≤
        (galoisAnatomyAlpha/128)*Real.log n)
   ] j

end TaylorGalois.RandomPolynomial

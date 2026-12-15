import TaylorGalois

/-!
# Executable checks

These run Lean's evaluator. The correctness proofs and their axiom audit
are independent of these small regression tests.
-/

namespace Checks
open TaylorGalois.Binomial.CountField.Enumeration
open TaylorGalois.Prescription.Effective

/-- Basis 1 of the rational integers. -/
def rational : Table 1 := fun _ => 1

/-- Multiplication by 1 and by the generator with square -d. -/
def quadratic (d : ℤ) : Table 2 := fun i =>
  if i = 0 then 1 else !![0,-d;1,0]

#guard enumerate rational = {(0,1)}
#guard enumerate (quadratic 1) = {(0,1),(1,1)}
#guard enumerate (quadratic 5) = {(0,1),(1,5)}
#guard evaluate rational 1 2 999 = 1415/2002
#guard evaluate (quadratic 5) 1 2 100 = 1038/1015
#guard vanishes rational (-1) 2
#guard !vanishes rational 1 2
-- At s = -1/2, symmetry is eventual over ℚ and ℚ(i).
-- Over ℚ(√3) the positive class 3 contributes at degrees 2 mod 4.
#guard vanishes (quadratic 1) (-1) 2
#guard !vanishes (quadratic (-3)) (-1) 2
#guard alternatingTest rational 1 2 4
#guard !alternatingTest rational 1 2 10
#guard alternatingTest rational 1 2 12
#guard alternatingTest (quadratic 5) 1 2 2

-- Compare X²+1 and (X+1)².
#guard irreducibleTest (build 3 (fun i => if i = 1 then (0:ℤ) else 1))
#guard !irreducibleTest (build 3 (fun i => if i = 1 then (2:ℤ) else 1))

-- The degree cutoff rounds a rational radius up.
#guard diskDegree (5/2) 1 = 3
#guard ((diskPolynomial (fun n => (n+1:ℚ)) (5/2) 1).coeff 3) = 4
#guard ((diskPolynomial (fun n => (n+1:ℚ)) (5/2) 1).coeff 4) = 0

theorem smallBounds : ValidApprox (fun _ _ => 1/16) :=
  ⟨fun _ => 1/16, by intros; simp, by intros; norm_num⟩

#guard precision (fun _ _ => 1/16) smallBounds 2 (by decide) = 6
#guard (List.range 3).map (realizeLabels (fun _ => true)) = [1,1,1/36]
#guard (List.range 3).map (coefficientsQ (fun _ => false) (fun _ _ => 1/16) smallBounds) =
  [1,1,1/17424]
#guard (approximateDisk (fun _ => false) (fun _ _ => 1/16) smallBounds 2 1).coeff 2 = 1/17424
#guard (List.range 6).map (TaylorGalois.Frequency.singleLabels (fun _ => 1/2)) =
  [false,false,true,false,true,false]

end Checks

/- A certificate in ℚ(√2) for the quadratic step. The last two tests
deliberately supply the identity instead of a swap and a bound below
the proposed coefficient, respectively. -/
open TaylorGalois.Prescription.Effective Polynomial

namespace CertificateTest

def t : ℚ := 73/1444

def minPoly : ℤ[X] := minus (mono 2 1) (rat 2)

def rowRoot (j : ℕ) : ℚ[X] :=
  plus (rat (-1/2)) (mono 1 (if j = 0 then 6/19 else -6/19))

def stage : StagePacket 2 :=
  ⟨minPoly,
    fun i j => if i.val = 0 then rowRoot j.val else rat (-t),
    fun i j => rat (if i.val = 0 then if j.val = 0 then -1/38 else -73/114 else -t/2)⟩

def swaps (pass : Bool) : SwapPacket (updateAt (fun _ => 1) 1 t) 1 :=
  ⟨minPoly,
    fun i j => if i.isSome then times (rat t⁻¹) (rowRoot j.val) else rat (-j.val:ℚ),
    fun _ j k => mono 1 (if !pass || j.val == k.val then 1 else -1)⟩

def packet (pass : Bool) : Packet (fun _ => 1) 1 := ⟨t,0,stage,swaps pass⟩

#guard decide (validStage (updateAt (fun _ => 1) 1 t) 2 stage)
#guard decide (validSwaps (updateAt (fun _ => 1) 1 t) 1 0 (swaps true))
#guard decide (good (fun _ => true) (fun _ => 1) 1 (1/16) (packet true))
#guard !decide (good (fun _ => true) (fun _ => 1) 1 (1/16) (packet false))
#guard !decide (good (fun _ => true) (fun _ => 1) 1 (1/32) (packet true))

end CertificateTest

namespace DecemberChecks
open TaylorGalois

-- The bounded-alphabet algorithm fixes the complementary-block endpoints.
def empty26 : Alphabet.Upper.Prefix 26 := ⟨0, Fin.elim0⟩

#guard Alphabet.Upper.length 0 0 = 210
#guard ([0,1,208,209,418,419] : List ℕ).map
  (fun i => (Alphabet.Upper.word empty26 i).val + 1) = [1,1,1,26,26,1]

-- This Galois-group example uses the proved 2-adic theorem, not a group oracle.
example : Central.image (Polylog.L 1 1 9) = ⊤ := by
  apply Polylog.Two.symmetric (by decide) (by decide)
  decide

-- The six-multiplier theorem establishes irreducibility in this example.
example : Irreducible (Tail.positive 8 4 100) := by
  apply (Tail.small_multiplier_irreducible_iff (by decide) (by decide)
    (show Even 4 from ⟨2, rfl⟩) (by decide)).mpr
  decide

end DecemberChecks

namespace ContinuationChecks
open TaylorGalois

example : Means.symmetric (Tail.positive 1 1 100) :=
  Tail.positive_symmetric (by decide) (by decide) (by decide)

-- These group conclusions use the new orbit-field/discriminant proofs.
example : Means.symmetric (Tail.positive 1 3 10) := by
  exact Tail.positive_large_index_symmetric (by decide) (by decide) (by decide)

example : Means.symmetric (Tail.positive 1 6 10) := by
  exact Tail.positive_large_index_symmetric (by decide) (by decide) (by decide)

-- The exact classification also rejects noncoprime degrees.
example : ¬ Means.symmetric (Tail.positive 1 6 11) := by
  rw [Tail.positive_large_index_symmetric_iff (by decide) (by decide)]
  decide

example : Means.symmetric (Tail.signed 3 7) := by
  exact Tail.signed_power_two_symmetric (r:=3) (by decide) (by decide)
    (by decide) (by decide)

-- Generic signed degrees use Schinzel's proof, beyond the power-of-two subfamily.
example : Means.symmetric (Tail.signed 4 18) := by
  apply Tail.signed_symmetric (by decide) (by decide) (by decide)
  decide

example : Irreducible (Tail.signed 1 1) := by
  rw [Tail.signed_irreducible_iff (by decide) (by decide)]
  decide

-- Both exceptional coprime pairs are rejected by the exact classification.
example : ¬ Means.symmetric (Tail.signed 2 6) := by
  rw [Tail.signed_symmetric_iff (by decide) (by decide)]
  decide

example : ¬ Irreducible (Tail.signed 5 6) := by
  rw [Tail.signed_irreducible_iff (by decide) (by decide)]
  decide

-- The finite certificates extend to arbitrary interval lengths.
example : Fourier26.FourierTest (fun _ : Fin 1000000 => (1000000:ℝ)⁻¹) := by
  exact Fourier26.Uniform.fourierTest (by decide)

end ContinuationChecks

namespace LargeGapChecks
open TaylorGalois

-- Final coefficient 36 has valuation two at both of its prime divisors,
-- while the long segment has even length: the earlier edge criteria do
-- not supply this example. The uniform large-gap proof does.
example : Irreducible (Tail.positive 35 3 24) := by
  apply (Tail.positive_large_gap_iff (by decide) (by decide) (by decide)).mpr
  decide

-- The entire core is irreducible even when a cyclotomic factor is present.
example : Irreducible (Tail.core 35 3 26) :=
  Tail.core_irreducible_large_gap (by decide) (by decide) (by decide)

example : ¬ Irreducible (Tail.positive 35 3 26) := by
  rw [Tail.positive_large_gap_iff (by decide) (by decide) (by decide)]
  decide

example : Alphabet.rate ℚ (Alphabet.constantTwoWord (L := 2) (by decide)) 1000 = 0 :=
  Alphabet.constantTwoWord_rate (by decide) _

-- The multiplier-two group theorem includes its first permitted degree.
example : Means.symmetric (Tail.positive 2 2 6) :=
  Tail.positive_two_symmetric (by decide) (by decide) (by decide) (by decide) (by decide)

example : ¬ Means.symmetric (Tail.positive 2 4 17) := by
  rw [Tail.positive_two_symmetric_iff (by decide) (by decide) (by decide) (by decide)]
  decide

-- An index divisible by nine uses the new block-divisibility argument.
example : Means.symmetric (Tail.positive 2 18 70) :=
  Tail.positive_two_nine_symmetric
    (by decide) (by decide) (by decide) (by decide) (by decide)

example : Means.symmetric (Tail.positive 4 2 64) :=
  Tail.positive_multiplier_four_symmetric
    (by decide) (by decide) (by decide) (by decide) (by decide)

example : ¬ Means.symmetric (Tail.positive 4 2 65) := by
  rw [Tail.positive_multiplier_four_symmetric_iff
    (by decide) (by decide) (by decide) (by decide)]
  decide

-- The new finite range includes an odd degree above one million.
example : Central.image (Binomial.B ((1 : ℚ)/2) 1000001) = ⊤ :=
  (Binomial.half_group_checked ℚ (a := 1) (by decide) (by decide)
    (by decide) (by decide) (Inertia.unramified_rat _)).2.2 (by decide)

end LargeGapChecks

namespace LocalClassificationChecks
open TaylorGalois

-- The quadratic endpoint and the small degrees handled by the discriminant route.
example : Means.symmetric (Tail.positive 3 4 2) :=
  Tail.positive_three_four_symmetric (by decide) (by decide)

example : Means.symmetric (Tail.positive 3 4 4) :=
  Tail.positive_three_four_symmetric (by decide) (by decide)

example : Means.symmetric (Tail.positive 3 4 6) :=
  Tail.positive_three_four_symmetric (by decide) (by decide)

-- Degree eight uses the complementary local-orbit route.
example : Means.symmetric (Tail.positive 3 4 8) :=
  Tail.positive_three_four_symmetric (by decide) (by decide)

example : ¬ Irreducible (Tail.positive 3 4 3) :=
  Tail.positive_three_four_odd_reducible (by decide) (by decide)

example : ¬ Means.symmetric (Tail.positive 3 4 101) := by
  rw [Tail.positive_three_four_symmetric_iff (by decide)]
  decide

example : Means.symmetric (Tail.positive 11 4 8) :=
  Tail.positive_eleven_four_symmetric (by decide) (by decide) (by decide)

end LocalClassificationChecks

namespace WildIndexChecks
open TaylorGalois

-- This index has exact three-adic valuation one, at the new first permitted degree.
example : Means.symmetric (Tail.positive 2 6 856) :=
  Tail.positive_two_symmetric_even (by decide) (by decide) (by decide) (by decide)

example : ¬ Means.symmetric (Tail.positive 2 6 857) := by
  rw [Tail.positive_two_symmetric_iff_even (by decide) (by decide) (by decide)]
  decide

-- The newly covered multiplier-four branch has an index divisible by25.
example : Means.symmetric (Tail.positive 4 50 3088) :=
  Tail.positive_multiplier_four_symmetric_square_index
    (by decide) (by decide) (by decide) (by decide) (by decide)

end WildIndexChecks

namespace WildFiveChecks
open TaylorGalois

-- Exact five-adic valuation one, beyond the common explicit cutoff.
example : Means.symmetric (Tail.positive 4 10 181146) :=
  Tail.positive_multiplier_four_symmetric_even
    (by decide) (by decide) (by decide) (by decide)

example : ¬ Means.symmetric (Tail.positive 4 10 181144) := by
  rw [Tail.positive_multiplier_four_symmetric_iff_even
    (by decide) (by decide) (by decide)]
  decide

end WildFiveChecks

namespace SmallMultiplierChecks
open TaylorGalois

-- The dyadic calculation includes an even index with a nontrivial odd factor.
example : Means.symmetric (Tail.positive 3 12 1500000) :=
  Tail.positive_small_multiplier_symmetric_even
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- These indices test the wild complementary factors at seven, three and seventeen.
example : Means.symmetric (Tail.positive 6 14 1900000) :=
  Tail.positive_small_multiplier_symmetric_even
    (by decide) (by decide) (by decide) (by decide) (by decide)

example : Means.symmetric (Tail.positive 8 6 600000) :=
  Tail.positive_small_multiplier_symmetric_even
    (by decide) (by decide) (by decide) (by decide) (by decide)

example : Means.symmetric (Tail.positive 16 34 11000000) :=
  Tail.positive_small_multiplier_symmetric_even
    (by decide) (by decide) (by decide) (by decide) (by decide)

example : ¬ Means.symmetric (Tail.positive 6 14 1900001) := by
  rw [Tail.positive_small_multiplier_symmetric_iff_even
    (by decide) (by decide) (by decide) (by decide)]
  decide

end SmallMultiplierChecks

namespace NumberedPolynomialChecks

open TaylorGalois.Frequency.Programs.PolynomialCode

-- These run the exact certificate arithmetic on both accepted and rejected inputs.
-- The separately audited correctness theorem relates the answers to Q-irreducibility.
#guard irreducibleIntegerTest [((1, 0), 0), ((0, 0), 0), ((1, 0), 0)]
#guard !irreducibleIntegerTest [((0, 1), 0), ((0, 0), 0), ((1, 0), 0)]
#guard irreducibleIntegerTest [((1, 0), 0), ((1, 0), 0), ((0, 0), 0)]
#guard !irreducibleIntegerTest [((1, 0), 0)]
#guard !irreducibleIntegerTest ([] : TaylorGalois.Frequency.Programs.PolynomialCode)
#guard !irreducibleIntegerTest [((1, 0), 0), ((2, 0), 0)]

end NumberedPolynomialChecks

namespace ClosedAlphabetChecks
open TaylorGalois Filter Topology

-- These concrete alphabet sizes have no probability hypothesis.
example : Alphabet.FourPrimeEstimate 26 := RandomPolynomial.fourPrimeEstimate 26

example (b : Alphabet.Block 26) :
    Alphabet.oscillates ℚ (Alphabet.oscillatingWordClosed (by decide : 26 ≤ 26) b) :=
  (Alphabet.oscillatingWordClosed_spec (by decide) b ℚ).2

example (b : Alphabet.Block 26) :
    Tendsto (Alphabet.rate ℚ (Alphabet.zeroWord b)) atTop (𝓝 0) :=
  (Alphabet.proposition_2_13_unconditional (by decide) b ℚ).2

end ClosedAlphabetChecks

namespace ExplicitContinuationChecks
open TaylorGalois

-- The finite ladder applies at a real midpoint of an odd degree.
example : ∃ p : ℕ, p.Prime ∧ (179387 : ℝ) / 2 < p ∧
    (p : ℝ) ≤ ((179387 : ℝ) / 2) *
      (1 + 1 / (Real.log ((179387 : ℝ) / 2)) ^ 3) :=
  Primes.DusartFinite.exists_prime_mul ((179387 : ℝ) / 2) (by norm_num) (by norm_num)

-- A step beyond the earlier small-step classification, with arbitrary
-- bounded coefficient rows, and no exceptional-set or prime-supply premise.
example (b : ℕ → ℤ) (hb : Mittag.Bounded 500000 b) :
    Irreducible (Mittag.sectionPoly 997 1 1000000 b) := by
  have hF : Factorial.baseBound ℚ ≤ 1000000 := by
    unfold Factorial.baseBound
    exact (Nat.min_le_left _ _).trans (by norm_num)
  exact (Mittag.second_bounded_classification_one_million ℚ hb
    (by decide : 3 ≤ 997) (by decide) (by decide) hF).1

end ExplicitContinuationChecks

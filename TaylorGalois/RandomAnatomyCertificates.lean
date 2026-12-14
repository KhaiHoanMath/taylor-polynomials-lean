import TaylorGalois.RandomGaloisAnatomy
import TaylorGalois.RandomAnatomyEvents

/-! # The actual Galois witness outside all modular failure events -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid PermutationMerging PartitionAnatomy
open scoped Classical

theorem monicPolynomial_witness_of_no_anatomy_failure {L n q : ℕ} [Fact q.Prime]
    (hn : GaloisAnatomyNumerics n) (a : Fin n → Fin L)
    (hi : Irreducible (monicPolynomial (R := ℚ) a))
    (hgood : ∀ j : Fin 6, ¬anatomyFailure q j a) :
    Means.witness (monicPolynomial (R := ℚ) a) := by
  let source := factorPartition (monicPolynomial (R := ZMod q) a)
  let M := multiplicityPowerCutoff n galoisAnatomyAlpha
  have hMbad := hgood 0
  change ¬(∃ P ∈ normalizedFactors (monicPolynomial (R := ZMod q) a),
    M < (normalizedFactors (monicPolynomial (R := ZMod q) a)).count P) at hMbad
  have hM : ∀ P ∈ normalizedFactors (monicPolynomial (R := ZMod q) a),
      (normalizedFactors (monicPolynomial (R := ZMod q) a)).count P ≤ M := by
    intro P hP
    exact le_of_not_gt (fun hh => hMbad ⟨P,hP,hh⟩)
  have hgcd := hgood 1
  change ¬(∃ k l : ℕ, 1 ≤ k ∧ k ≤ n/4 ∧ 1 ≤ l ∧ l ≤ n/4 ∧
    anatomyGcdCutoff n galoisAnatomyAlpha < k.gcd l ∧
    ({k,l} : Multiset ℕ) ≤ source) at hgcd
  have hsub := hgood 2
  change ¬(∃ r j : ℕ, 2 ≤ r ∧ r ≤ anatomySmallBlockCutoff n ∧ r ∣ n ∧
    1 ≤ j ∧ j < r ∧ ∃ u : Multiset ℕ, u ≤ source ∧ u.sum = n/r*j) at hsub
  have hlarge := hgood 3
  change ¬(((source.filter (fun d => d ≤ logPartCutoff n ∧
    partIntervalStart n galoisAnatomyAlpha ≤ d)).card : ℝ) ≤
    (galoisAnatomyAlpha/32)*Real.log n) at hlarge
  have hlargeN : 5 ≤ (source.filter (fun d => d ≤ logPartCutoff n ∧
      partIntervalStart n galoisAnatomyAlpha ≤ d)).card := by
    have hh : (4 : ℝ) < (source.filter (fun d => d ≤ logPartCutoff n ∧
        partIntervalStart n galoisAnatomyAlpha ≤ d)).card := by
      have hn' := hn.interval_count
      have hh := lt_of_not_ge hlarge
      linarith only [hn',hh]
    have hhN : 4 < (source.filter (fun d => d ≤ logPartCutoff n ∧
      partIntervalStart n galoisAnatomyAlpha ≤ d)).card := by exact_mod_cast hh
    omega
  have hprime := hgood 4
  change ¬(((source.filter (fun d => d ≤ smallPartCutoff n ∧
    hasLargePrimeDivisor ((n : ℝ)^(1/8 : ℝ)) d)).card : ℝ) ≤ Real.log n/64) at hprime
  have hprimeN : 24 < (source.filter (fun d => d ≤ smallPartCutoff n ∧
      hasLargePrimeDivisor ((n : ℝ)^(1/8 : ℝ)) d)).card := by
    exact_mod_cast hn.large_prime_count.trans_lt (lt_of_not_ge hprime)
  have hnondiv := hgood 5
  change ¬(∃ r : ℕ, 2 ≤ r ∧ (nondividingPartCount source
    (partIntervalStart n (2*galoisAnatomyAlpha)) (logPartCutoff n) r : ℝ) ≤
    (galoisAnatomyAlpha/128)*Real.log n) at hnondiv
  have hwideN (r : ℕ) (hr : 2 ≤ r) :
      4 ≤ (source.filter (fun d => d ≤ logPartCutoff n ∧
        (partIntervalStart n (2*galoisAnatomyAlpha) ≤ d ∧ ¬r ∣ d))).card := by
    have hh := lt_of_not_ge (fun hc => hnondiv ⟨r,hr,hc⟩)
    have hh' : (3 : ℝ) < (nondividingPartCount source
        (partIntervalStart n (2*galoisAnatomyAlpha)) (logPartCutoff n) r : ℝ) := by
      have hn' := hn.nondividing_count
      linarith only [hn',hh]
    rw [nondividingPartCount_eq] at hh'
    have hhN : 3 < (source.filter (fun d => d ≤ logPartCutoff n ∧
      (partIntervalStart n (2*galoisAnatomyAlpha) ≤ d ∧ ¬r ∣ d))).card := by exact_mod_cast hh'
    omega
  apply monicPolynomial_witness_of_anatomy a hi hn.degree_large hM
  exact {
    gcdCutoff := anatomyGcdCutoff n galoisAnatomyAlpha
    blockCutoff := anatomySmallBlockCutoff n
    narrowStart := partIntervalStart n galoisAnatomyAlpha
    wideStart := partIntervalStart n (2*galoisAnatomyAlpha)
    upper := logPartCutoff n
    multiplicity_pos := hn.multiplicity_pos
    upper_le := hn.log_cutoff_le
    narrow_gt := hn.gcd_lt_first
    wide_gt := hn.gcd_lt_second
    multiplicity_prime := hn.multiplicity_le_prime
    gcd_prime := hn.gcd_le_prime
    gcd_control := smallGcdControl_of_not_event hgcd
    no_subsum := fun r j hr hrS hrn hj hjr u hu he => hsub ⟨r,j,hr,hrS,hrn,hj,hjr,u,hu,he⟩
    narrow_many := hlargeN
    wide_many := hwideN
    small_prime_many := hprimeN
    ranges := hn.block_split }

end TaylorGalois.RandomPolynomial

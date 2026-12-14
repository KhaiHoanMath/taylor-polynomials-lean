import TaylorGalois.PartitionBlockWitness
import TaylorGalois.RandomPartitionIsolatedPrime
import TaylorGalois.PrimitiveSmallSupport

/-!
# A complete finite anatomy certificate for the alternating group

The certificate records integer cutoffs, missing block subsums, counts
of large parts, and isolated-prime candidates. All counts retain
multiplicity. The proof first excludes every proper block system, then
constructs a small-support element of the actual group.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.PermutationMerging
open Equiv MulAction PartitionAnatomy RandomPolynomial
open scoped Classical

/-- The finite content of the five partition-anatomy conditions. -/
structure AnatomyCertificate (source : Multiset ℕ) (n M : ℕ) where
  gcdCutoff : ℕ
  blockCutoff : ℕ
  narrowStart : ℕ
  wideStart : ℕ
  upper : ℕ
  multiplicity_pos : 0 < M
  upper_le : upper ≤ n/4
  narrow_gt : gcdCutoff < narrowStart
  wide_gt : gcdCutoff < wideStart
  multiplicity_prime : M ≤ largePrimeCutoff n
  gcd_prime : gcdCutoff ≤ largePrimeCutoff n
  gcd_control : SmallGcdControl source (n/4) gcdCutoff
  no_subsum : ∀ r j : ℕ, 2 ≤ r → r ≤ blockCutoff → r ∣ n →
    1 ≤ j → j < r → ∀ u : Multiset ℕ, u ≤ source → u.sum ≠ n/r*j
  narrow_many : 5 ≤ (source.filter (fun d => d ≤ upper ∧ narrowStart ≤ d)).card
  wide_many : ∀ r : ℕ, 2 ≤ r →
    4 ≤ (source.filter (fun d => d ≤ upper ∧ (wideStart ≤ d ∧ ¬r ∣ d))).card
  small_prime_many : 24 < (source.filter (fun d => d ≤ smallPartCutoff n ∧
    hasLargePrimeDivisor ((n : ℝ)^(1/8 : ℝ)) d)).card
  ranges : ∀ s r : ℕ, 2 ≤ s → 2 ≤ r → s*r = n → blockCutoff < r →
    (gcdCutoff < s ∧ (gcdCutoff*M)*s < narrowStart) ∨
    (gcdCutoff*M)*s < wideStart

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}

/-- The strengthened large-part counts cover the three block ranges. -/
theorem primitive_of_partition_anatomy [IsPretransitive G α]
    {σ : Perm α} (hσ : σ ∈ G) {M : ℕ} {source : Multiset ℕ}
    (hpos : ∀ d ∈ source, 0 < d)
    (hm : IsMerging M source σ.partition.parts)
    (H : AnatomyCertificate source (Nat.card α) M) : IsPreprimitive G α := by
  apply primitive_of_merging_three_ranges
  intro s r hs hr hsr
  refine ⟨σ,hσ,M,H.multiplicity_pos,source,hm,?_⟩
  by_cases hsmall : r ≤ H.blockCutoff
  · left
    have hrn : r ∣ Nat.card α := ⟨s,by simpa only [Nat.mul_comm] using hsr.symm⟩
    have hdiv : Nat.card α / r = s := by rw [←hsr,Nat.mul_div_left s (by omega)]
    refine ⟨?_,?_⟩
    · intro j hj hjr u hu
      simpa only [hdiv] using H.no_subsum r j hr hsmall hrn hj hjr u hu
    · exact exists_unique_nondividing_part_of_filtered_count hpos H.gcd_control
        (fun d => d ≤ H.upper ∧ (H.wideStart ≤ d ∧ ¬r ∣ d))
        (fun _ _ hd => H.wide_gt.trans_le hd.2.1)
        (fun _ _ hd => hd.1.trans H.upper_le)
        (fun _ _ hd => hd.2.2)
        (by
          have hh := H.wide_many r hr
          have hpos : 0 < (source.filter (fun d =>
              d ≤ H.upper ∧ (H.wideStart ≤ d ∧ ¬r ∣ d))).card := by omega
          convert hpos using 1
          congr)
  · right
    rcases H.ranges s r hs hr hsr (by omega) with hmiddle | hlarge
    · exact largePartsBlockWitness_of_filtered_count hpos H.gcd_control
        (fun d => d ≤ H.upper ∧ H.narrowStart ≤ d)
        (fun _ _ hd => H.narrow_gt.trans_le hd.2)
        (fun _ _ hd => hd.1.trans H.upper_le)
        (fun _ _ hd => hmiddle.2.trans_le hd.2)
        (Or.inl ⟨hmiddle.1,by convert H.narrow_many using 1; congr⟩)
    · exact largePartsBlockWitness_of_filtered_count hpos H.gcd_control
        (fun d => d ≤ H.upper ∧ (H.wideStart ≤ d ∧ ¬s ∣ d))
        (fun _ _ hd => H.wide_gt.trans_le hd.2.1)
        (fun _ _ hd => hd.1.trans H.upper_le)
        (fun _ _ hd => hlarge.trans_le hd.2.1)
        (Or.inr ⟨by convert H.wide_many s hs using 1; congr,
          fun _ _ hd => hd.2.2⟩)

/-- The complete anatomy certificate forces the actual group to contain A_n. -/
theorem alternating_of_partition_anatomy [IsPretransitive G α]
    {σ : Perm α} (hσ : σ ∈ G) {M : ℕ} {source : Multiset ℕ}
    (hn : 40 ≤ Nat.card α) (hpos : ∀ d ∈ source, 0 < d)
    (hsum : source.sum ≤ Nat.card α)
    (hm : IsMerging M source σ.partition.parts)
    (H : AnatomyCertificate source (Nat.card α) M) : alternatingGroup α ≤ G := by
  have hprim := primitive_of_partition_anatomy hσ hpos hm H
  have hnot : ¬∃ d e : ℕ, 1 ≤ d ∧ d ≤ Nat.card α/4 ∧
      1 ≤ e ∧ e ≤ Nat.card α/4 ∧ largePrimeCutoff (Nat.card α) < d.gcd e ∧
      ({d,e} : Multiset ℕ) ≤ source := by
    rintro ⟨d,e,hd,hdn,he,hen,hg,hpair⟩
    exact (not_lt_of_ge ((H.gcd_control d e hd hdn he hen hpair).trans H.gcd_prime)) hg
  obtain ⟨d,p,_,_,hp,hpbig,hpd,hd,honly,hsmall⟩ :=
    partition_isolated_prime_of_anatomy (by omega) hpos hsum hnot H.small_prime_many
  have hMp : M < p := H.multiplicity_prime.trans_lt
    ((Nat.floor_lt (by positivity : 0 ≤ (Nat.card α : ℝ)^(1/8 : ℝ))).mpr hpbig)
  exact alternating_of_primitive_merging_isolated_prime hprim hn hσ hm hp hMp hd hpd honly hsmall

end TaylorGalois.PermutationMerging

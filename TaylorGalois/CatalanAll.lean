import TaylorGalois.CatTraceGlobal
import TaylorGalois.CatFrobField
import TaylorGalois.PrimeSupplyPackets
import TaylorGalois.PrimeSupplyWindow
import TaylorGalois.WindowResidues
import TaylorGalois.PermutationCatalan

/-!
# The full symmetric group of every Catalan section over ℚ

At large degrees, a product over the orbits of a block rules out large
blocks. For smaller blocks a single well-chosen inertia cycle suffices.
We only need elementary estimates in the full interval up to 2n.
-/

namespace TaylorGalois.Catalan
open Primes Polynomial Central MulAction Equiv
open scoped Pointwise Classical

variable {n : ℕ}

/-- For a putative block size m, the associated cycle length exceeds m
but cannot be divisible by m. -/
theorem avoiding_block {m : ℕ} (hn : 10000000 ≤ n) (hm : 2 ≤ m)
    (hb : m ≤ 10 * Nat.log 2 n) :
    ∃ p ∈ window n, p+2*m < 2*n ∧ ¬ (2*m ∣ p-1) := by
  by_cases h4 : 4 ≤ m
  · exact avoid_medium hn h4 hb
  rcases (show m = 2 ∨ m = 3 by omega) with rfl|rfl
  · obtain ⟨p,hp,hu,he⟩ := residue_window (r := 3) hn (d := 4) (.inr rfl) (.inr rfl)
    exact ⟨p,hp,by omega,by omega⟩
  · obtain ⟨p,hp,hu,he⟩ := residue_window (r := 2) hn (d := 3) (.inl rfl) (.inr rfl)
    exact ⟨p,hp,hu,by omega⟩


theorem even_prime_all (hn : 33 ≤ n) : EvenPrime n := by
  by_cases hu : n ≤ 10000000
  · obtain ⟨p,⟨hp,hl,hb⟩,hd,he,_⟩ := even_cycle_of_packet hn (prime_packets_more hn hu)
    exact ⟨p,hp,hl,by omega,hd,he⟩
  have h : 10000000 ≤ n := by omega
  by_cases he : 2 ∣ n
  · obtain ⟨p,hp,hl,hr⟩ := residue_window (r := 1) h (d := 4) (.inr rfl) (.inl rfl)
    obtain ⟨hq,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hq
    exact ⟨p,hp,h1,h2,by omega,by omega⟩
  · obtain ⟨p,hp,hl,hr⟩ := residue_window (r := 3) h (d := 4) (.inr rfl) (.inr rfl)
    obtain ⟨hq,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hq
    exact ⟨p,hp,h1,h2,by omega,by omega⟩


private theorem primitive (hn : 10000000 ≤ n)
    (hi : Irreducible (Q ℚ n))
    (hc : Nat.card ((Q ℚ n).rootSet (Q ℚ n).SplittingField) = n) :
    let G : Subgroup (Perm ((Q ℚ n).rootSet (Q ℚ n).SplittingField)) := image (Q ℚ n)
    IsPreprimitive G ((Q ℚ n).rootSet (Q ℚ n).SplittingField) := by
  let f := Q ℚ n
  let K := f.SplittingField
  let G : Subgroup (Perm (f.rootSet K)) := image f
  let : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits f⟩
  have : IsPretransitive G (f.rootSet K) := gal_range_pretransitive (E := K) f hi
  change IsPreprimitive G (f.rootSet K)
  refine { toIsPretransitive := this, isTrivialBlock_of_isBlock := ?_ }
  intro B hB
  by_cases hs : B.Subsingleton
  · exact Or.inl hs
  right
  by_contra hu
  have hm : 2 ≤ B.ncard := by
    rw [← B.ncard_le_one_iff_subsingleton] at hs
    omega
  have hne : B.Nonempty := (Set.ncard_pos).mp (by omega)
  have hsmall : B.ncard < n := by
    have h := le_of_not_gt (fun h => hu (hB.eq_univ_of_card_lt h))
    have hc' : Nat.card (f.rootSet K) = n := hc
    omega

  have hb : B.ncard < 10*Nat.log 2 n :=
    lt_of_not_ge (fun h => no_large_block hn hi hB h hsmall)
  have hd := hB.ncard_dvd_card hne
  rw [hc] at hd
  obtain ⟨p,hp,hlt,hnd⟩ := avoiding_block hn hm hb.le
  obtain ⟨hq,hp⟩ := Finset.mem_filter.mp hp
  obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hq
  have hex : ∃ σ ∈ G, σ.IsCycle ∧ σ.support.card = n - (p-1)/2 :=
    image_cycle_rat hp h1 h2 (by omega) hi.separable
  obtain ⟨σ,hσ,hsig,hsize⟩ := hex
  have he : {x : f.rootSet K | (⟨σ,hσ⟩ : G) • x ≠ x}.ncard = n - (p - 1) / 2 := by
    rw [← hsize, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Perm.mem_support]
    rfl
  have hdiv := block_dvd_cycle (α := ↥(f.rootSet K)) (g := (⟨σ,hσ⟩ : G)) hsig hB hne (by rw [he]; omega)
  rw [he] at hdiv
  have hm' := Nat.dvd_sub hd hdiv
  rw [Nat.sub_sub_self (by omega : (p-1)/2 ≤ n)] at hm'
  apply hnd
  have := hp.eq_two_or_odd
  convert Nat.mul_dvd_mul_left 2 hm' using 1
  omega


/-- Theorem E for the reciprocal over ℚ, in every positive degree. -/
theorem symmetric_Q (hn : 1 ≤ n) : image (Q ℚ n) = ⊤ := by
  by_cases h32 : n ≤ 32
  · exact symmetric_Q_le_32 hn h32
  have h33 : 33 ≤ n := by omega
  let f := Q ℚ n
  let K := f.SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal f
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  let : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits f⟩
  have hi := irreducible_Q hn
  by_cases hu : n ≤ 10000000
  · apply gal_Q_of_packet (L := K) h33 (irreducible_P hn) (prime_packets_more h33 hu)
    rintro p ⟨hp,hl,hb⟩
    exact image_cycle_rat hp hl (by omega) (by omega) hi.separable
  have hc : Nat.card ((Q ℚ n).rootSet (Q ℚ n).SplittingField) = n := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree hi.separable
      (SplittingField.splits (Q ℚ n))).trans (Q_monic n).2
  have hprim := primitive (by omega) hi hc
  obtain ⟨p,hp,hl,hb,he,hd⟩ := even_prime_all h33
  obtain ⟨σ,hσ,hs,hsize⟩ := image_cycle_rat hp hl hb hd hi.separable
  exact symmetric_of_short_even_cycle hprim hσ hs (le_trans (show 2 * σ.support.card ≤ n by omega) hc.ge)
    (even_iff_two_dvd.mpr (hsize.symm ▸ he))

end TaylorGalois.Catalan


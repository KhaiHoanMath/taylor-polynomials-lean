import TaylorGalois.HalfBlockSelection
import TaylorGalois.HalfFiniteGroup
import TaylorGalois.InertiaDouble
import TaylorGalois.ReciprocalWeights

/-!
# Galois groups from a certified middle half-integral block

The short window supplies irreducibility and the short inertia cycle.
The smooth prime pairs supply every factor-pair test after excluding
the prime divisors of the leading polynomial value.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Polynomial Finset Primes.HalfBlock
open scoped Classical

/-- The local witness information retained by the finite block proof. -/
def HalfBlockWitness (a : ℤ) (n J : ℕ) (E : Finset ℕ) (i : ℕ) : Prop :=
  ∃ z, Witness a 2 n z i ∧ 3*n < 2*z ∧ z ∉ E ∧ J ≤ i

/-- Two irreducibility witnesses and every required inertia test, with
all exclusions discharged by the finite block data. -/
theorem half_supply_of_block {L U n J : ℕ} (D : DegreeBlock L U)
    {a : ℤ} {E : Finset ℕ} (hL : 3000 ≤ L) (hLn : L ≤ n) (hnU : n ≤ U)
    (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hE : E.card+2 ≤ D.w) (hJ : 100*J ≤ n) :
    (∃ j k, HalfBlockWitness a n J E j ∧ HalfBlockWitness a n J E k ∧
      j ≠ k ∧ j+k ≠ n) ∧ Inertia.Tests (HalfBlockWitness a n J E) n := by
  have hn : 100 ≤ n := by omega
  have hshort (p : ℕ) (hp : p ∈ D.short.primes) :
      3*n < 2*p ∧ 100*p+1000 ≤ 199*n := by
    have h := D.short.valid p hp
    omega
  choose! j w hj he using fun p (hp : p ∈ D.short.primes) ↦
    half_witness_in_window ha hn habs (D.short.valid p hp).1 (hshort p hp).1 (hshort p hp).2
  have hjbounds (p : ℕ) (hp : p ∈ D.short.primes) :
      2 ≤ j p ∧ j p+2 ≤ n ∧ 4*(n-j p)+7 ≤ n ∧ n < 9*(n-j p) := by
    have hpw := D.short.valid p hp
    have hpe := he p hp
    omega
  obtain ⟨S, hS, hsub, hs⟩ := D.short.survivors (by omega : n ≠ 0) hE
    (fun p hp ↦ (he p hp).symm) (fun p hp ↦ by have := hjbounds p hp; omega)
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hS
  have hp' := hsub hp
  have hq' := hsub hq
  have hneq : j p ≠ j q := by
    intro h
    apply hpq
    have hpz := he p hp'
    have hqz := he q hq'
    omega
  have ht : Inertia.Tests (HalfBlockWitness a n J E) n := by
    constructor
    · exact ⟨j p, (hjbounds p hp').2.2.1, (hjbounds p hp').2.1, (hs p hp).2,
        p, w p hp', (hshort p hp').1, (hs p hp).1, by have := hj p hp'; omega⟩
    · intro m r hm hmr hmrn
      obtain ⟨P⟩ := D.for_residue a
      have hpairs (z : ℕ) (hz : z ∈ endpoints P.pairs) :
          3*n < 2*z ∧ 100*z+1000 ≤ 199*n := by
        obtain ⟨_, hlo, hup, _, _, _⟩ := P.endpoint_valid hz
        exact ⟨by omega, by omega⟩
      choose! k v hk hev using fun z (hz : z ∈ endpoints P.pairs) ↦
        half_witness_in_window ha hn habs (P.endpoint_valid hz).1
          (hpairs z hz).1 (hpairs z hz).2
      have hcop (z : ℕ) (hz : z ∈ endpoints P.pairs) : (k z).Coprime 6 :=
        index_coprime_six (nonintegral ha (by decide)) (P.endpoint_valid hz).2.2.2.1
          (hev z hz).symm
      obtain ⟨T, hT, hTsub, hgood⟩ := P.survivors hLn hm hmr hmrn hE
        (fun z hz ↦ ⟨(hev z hz).symm, hcop z hz⟩)
      obtain ⟨z, hz, _, _, _⟩ := one_lt_card.mp hT
      have hz' := hTsub hz
      have hzw := (hpairs z hz').2
      have hze := hev z hz'
      have hzi := hk z hz'
      exact ⟨k z, by omega, by omega, (hgood z hz).2.1, (hgood z hz).2.2,
        z, v z hz', (hpairs z hz').1, (hgood z hz).1, by omega⟩
  exact ⟨⟨j p, j q,
    ⟨p, w p hp', (hshort p hp').1, (hs p hp).1, by have := hj p hp'; omega⟩,
    ⟨q, w q hq', (hshort q hq').1, (hs q hq).1, by have := hj q hq'; omega⟩,
    hneq, by have := hj p hp'; have := hj q hq'; omega⟩, ht⟩

/-- The certified block supplies the Galois group conclusions for every
row satisfying the retained three-vertex weight conditions. -/
theorem half_group_of_block (F : Type*) [Field F] [NumberField F]
    {L U n J : ℕ} (D : DegreeBlock L U) {a : ℤ} {u : ℕ → ℚ} {E : Finset ℕ}
    (hL : 3000 ≤ L) (hLn : L ≤ n) (hnU : n ≤ U)
    (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hE : E.card+2 ≤ D.w) (hJ : 100*J ≤ n)
    (hF : UnramifiedAbove F n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hw : ∀ p j, 3*n < 2*p → p ∉ E → J ≤ j →
      Witness a 2 n p j → GoodWeights n p j u) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  obtain ⟨⟨j, k, ⟨p, wp, hp, hpE, hJj⟩, ⟨q, wq, hq, hqE, hJk⟩, hne, hsum⟩, ht⟩ :=
    half_supply_of_block D hL hLn hnU ha habs hE hJ
  have hi := weighted_irreducible F wp wq hne hsum hF hu
    (hw p j hp hpE hJj wp) (hw q k hq hqE hJk wq)
  have hd : ((row a 2 n u).map (Rat.castHom F)).natDegree = n := by
    rw [natDegree_map, wp.degree hu]
  refine ⟨hi, Inertia.Types.large_image ?_ hi hd (by omega)⟩
  apply ht.mono
  rintro i ⟨z, wz, hz, hout, hJi⟩
  have : Fact z.Prime := ⟨wz.prime⟩
  simpa only [wz.degree hu] using
    Inertia.twoEdge_cycles (wz.twoEdge_weights hu (hw z i hz hout hJi wz))
      (by rw [wz.degree hu]; exact wz.large) (hF z wz.prime wz.large) rfl

end TaylorGalois.Reciprocal

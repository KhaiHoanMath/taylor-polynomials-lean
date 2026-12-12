import TaylorGalois.PermutationGalois
import TaylorGalois.Primes

/-!
# Recognition over a field

We prove the exact Galois criterion using the order or a cycle part.
Passing to reduction modulo a good prime would also require a theorem
identifying Frobenius cycle types and a Chebotarev existence theorem.
-/

open Polynomial MulAction

namespace TaylorGalois

theorem recognition_prime {n : ℕ} (hn : 8 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < 2 * p ∧ p + 3 ≤ n := by
  by_cases h : 48 ≤ n
  · obtain ⟨p,q,r,hp,_,hr,h1,h2,h3,h4⟩ := Primes.three (n := n / 2) (by omega)
    obtain ⟨k,hk⟩ := hr.odd_of_ne_two (by omega)
    exact ⟨p,hp,by omega,by omega⟩
  by_cases h32 : 32 ≤ n
  · exact ⟨29,by norm_num,by omega,by omega⟩
  by_cases h20 : 20 ≤ n
  · exact ⟨17,by norm_num,by omega,by omega⟩
  by_cases h14 : 14 ≤ n
  · exact ⟨11,by norm_num,by omega,by omega⟩
  by_cases h10 : 10 ≤ n
  · exact ⟨7,by norm_num,by omega,by omega⟩
  exact ⟨5,by norm_num,by omega,by omega⟩

variable {F E : Type*} [Field F] [Field E] [Algebra F E] (f : F[X])
    [Fact ((f.map (algebraMap F E)).Splits)]

/-- Transitivity on all roots of a nonconstant separable polynomial implies
irreducibility. Transport the action to the splitting field and compare
with the minimal polynomial of one root. -/
theorem irreducible_of_gal_range_pretransitive (hs : f.Separable) (hn : 0 < f.natDegree)
    (htr : IsPretransitive (Gal.galActionHom f E).range (f.rootSet E)) :
    Irreducible f := by
  let L := f.SplittingField
  have hcard : (f.rootSet L).ncard = f.natDegree := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hs (SplittingField.splits f)
  obtain ⟨x,hx⟩ := (Set.ncard_pos).mp (show 0 < (f.rootSet L).ncard by omega)
  have hi : IsIntegral F x := IsAlgebraic.isIntegral ⟨f,mem_rootSet.mp hx⟩
  have hd := minpoly.dvd F x (mem_rootSet.mp hx).2
  have hsub : f.rootSet L ⊆ (minpoly F x).rootSet L := by
    intro y hy
    let e := Gal.rootsEquivRoots f E
    obtain ⟨⟨_,g,rfl⟩,h⟩ := htr.exists_smul_eq (e ⟨x,hx⟩) (e ⟨y,hy⟩)
    change g • e ⟨x,hx⟩ = e ⟨y,hy⟩ at h
    rw [Gal.smul_def] at h
    change e (g • e.symm (e ⟨x,hx⟩)) = e ⟨y,hy⟩ at h
    rw [e.symm_apply_apply] at h
    have he : g x = y := congrArg Subtype.val (e.injective h)
    have hm : minpoly F y = minpoly F x := he ▸ minpoly.algEquiv_eq (g : L ≃ₐ[F] L) x
    exact mem_rootSet.mpr ⟨minpoly.ne_zero hi, hm ▸ minpoly.aeval F y⟩
  have hle := (Set.ncard_le_ncard hsub).trans (ncard_rootSet_le _ _)
  rw [hcard] at hle
  exact (associated_of_dvd_of_natDegree_le hd (mem_rootSet.mp hx).1 hle).irreducible
    (minpoly.irreducible hi)

variable [DecidableEq (f.rootSet E)]

theorem gal_alternating_iff_cycle_witness (hs : f.Separable) (hn : 8 ≤ f.natDegree) :
    alternatingGroup (f.rootSet E) ≤ (Gal.galActionHom f E).range ↔
      Irreducible f ∧ ∃ p : ℕ, p.Prime ∧ f.natDegree < 2 * p ∧ p + 3 ≤ f.natDegree ∧
        ∃ σ ∈ (Gal.galActionHom f E).range, p ∈ σ.cycleType := by
  have hc : Nat.card (f.rootSet E) = f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hs Fact.out
  constructor
  · intro ha
    obtain ⟨p,hp,hl,hu⟩ := recognition_prime hn
    obtain ⟨htr,hpart⟩ := (alternating_iff_transitive_prime_part
      (α := f.rootSet E) hp (by omega) (by omega)).mp ha
    exact ⟨irreducible_of_gal_range_pretransitive f hs (by omega) htr, p,hp,hl,hu,hpart⟩
  · rintro ⟨hi,p,hp,hl,hu,hpart⟩
    exact (alternating_iff_transitive_prime_part hp (by omega) (by omega)).mpr
      ⟨gal_range_pretransitive f hi,hpart⟩

theorem gal_alternating_iff_order_witness (hs : f.Separable) (hn : 8 ≤ f.natDegree) :
    alternatingGroup (f.rootSet E) ≤ (Gal.galActionHom f E).range ↔
      Irreducible f ∧ ∃ p : ℕ, p.Prime ∧ f.natDegree < 2 * p ∧ p + 3 ≤ f.natDegree ∧
        p ∣ Nat.card f.Gal := by
  constructor
  · intro ha
    obtain ⟨hi,p,hp,hl,hu,_⟩ := (gal_alternating_iff_cycle_witness f hs hn).mp ha
    exact ⟨hi,p,hp,hl,hu,(gal_alternating_iff_large_prime_dvd f hi hs hp hl hu).mp ha⟩
  · rintro ⟨hi,p,hp,hl,hu,hp'⟩
    exact (gal_alternating_iff_large_prime_dvd f hi hs hp hl hu).mpr hp'

end TaylorGalois

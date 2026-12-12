import TaylorGalois.PermutationGalois
import TaylorGalois.CatalanGalois
import TaylorGalois.CatalanPackets

/-!
# Catalan sections and the permutation criterion

We deduce the symmetric group from irreducibility, inertia cycles in the
prime window and a finite prime packet. A hypothetical block of size n/2
is passed to the arithmetic argument by factoring the polynomial on its
actual roots. The finite packets cover all n from 33 to 17325.
-/

open MulAction Polynomial Equiv
open scoped Pointwise

namespace TaylorGalois.Catalan

variable {α : Type*} [Fintype α] {G : Subgroup (Perm α)}

theorem symmetric_of_packet [DecidableEq α] [IsPretransitive G α]
    {n : ℕ} (hn : 33 ≤ n) (hc : Nat.card α = n) (packet : HasPacket n)
    (nohalf : ∀ B : Set α, IsBlock G B → 2 * B.ncard = n → False)
    (cycles : ∀ p, InWindow n p → ∃ σ ∈ G,
      σ.IsCycle ∧ σ.support.card = n - (p - 1) / 2) : G = ⊤ := by
  have hprim : IsPreprimitive G α := by
    refine { toIsPretransitive := inferInstance, isTrivialBlock_of_isBlock := ?_ }
    intro B hB
    by_cases hsmall : B.Subsingleton
    · exact Or.inl hsmall
    right
    by_contra hu
    have hm : 2 ≤ B.ncard := by
      rw [← B.ncard_le_one_iff_subsingleton] at hsmall
      omega
    have hne : B.Nonempty := (Set.ncard_pos).mp (by omega)
    have hd := hB.ncard_dvd_card hne
    rw [hc] at hd
    have hle : 3 * B.ncard ≤ n := by
      have h₂ := le_of_not_gt (fun h ↦ hu (hB.eq_univ_of_card_lt h))
      have hlt : 2 * B.ncard < n := lt_of_le_of_ne (by omega) (nohalf B hB)
      obtain ⟨r,hr⟩ := hd
      rw [mul_comm] at hr
      have hr3 : 3 ≤ r := Nat.lt_of_mul_lt_mul_right
        (show 2 * B.ncard < r * B.ncard from hlt.trans_eq hr)
      exact le_trans (Nat.mul_le_mul_right _ hr3) hr.ge
    apply small_block_obstruction packet hm hle hd
    intro p hp hlt
    obtain ⟨σ,hσ,hs,hs'⟩ := cycles p hp
    have he : {x : α | (⟨σ,hσ⟩ : G) • x ≠ x}.ncard = n - (p - 1) / 2 := by
      rw [← hs', ← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Perm.mem_support]
      rfl
    rw [← he] at hlt ⊢
    exact block_dvd_cycle (g := (⟨σ,hσ⟩ : G)) hs hB hne hlt
  obtain ⟨p,hp,he,_,hlt,_⟩ := even_cycle_of_packet hn packet
  obtain ⟨σ,hσ,hs,hs'⟩ := cycles p hp
  exact symmetric_of_short_even_cycle hprim hσ hs (by omega) (even_iff_two_dvd.mpr (hs'.symm ▸ he))

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 1000000 in
private theorem no_half_block {n : ℕ} (hn : 24 ≤ n) (hc : Nat.card α = n)
    (hi : Irreducible (Q ℚ n)) (v : α → L) (hv : Q L n = block v)
    (act : ∀ σ : L ≃ₐ[ℚ] L, ∃ g : G, ∀ a, σ (v a) = v (g • a))
    (B : Set α) (hB : IsBlock G B) (half : 2 * B.ncard = n) : False := by
  classical
  have he : B.ncard = Bᶜ.ncard := by have := Set.ncard_add_ncard_compl B; omega
  let e : B ≃ ↥(Bᶜ : Set α) := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq,he])
  let x := fun b : B ↦ v b
  let y := fun b : B ↦ v (e b)
  have hf : Q L n = block x * block y := by
    have hy : block y = ∏ c : {a : α // ¬a ∈ B}, (X - C (v c)) := by
      unfold block
      exact Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
    rw [hv,hy]
    exact (Fintype.prod_subtype_mul_prod_subtype (fun a ↦ a ∈ B) (fun a ↦ X - C (v a))).symm
  have hcard : 2 * Fintype.card B = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, half]
  apply no_two_blocks_of_irreducible hn hcard hi hf
  · intro σ
    obtain ⟨g,hg⟩ := act σ
    have aux {D E : Set α} (d : B ≃ D) (e' : B ≃ E) (h : g • D = E) :
        (block (fun b ↦ v (d b))).map σ.toRingEquiv.toRingHom =
          block (fun b ↦ v (e' b)) := by
      let t : D ≃ E := g.val.subtypeEquiv (fun a ↦ by
        change a ∈ D ↔ g • a ∈ E
        rw [← h, Set.smul_mem_smul_set_iff])
      apply map_block_of_reindex ((d.trans t).trans e'.symm)
      intro b
      change σ (v (d b)) = v (e' (e'.symm (t (d b))))
      rw [e'.apply_symm_apply]
      exact hg _
    rcases hB.smul_eq_or_disjoint g with h | h
    · exact Or.inl ⟨aux (Equiv.refl B) (Equiv.refl B) h,
        aux e e (by rw [Set.smul_set_compl,h])⟩
    · have h' : g • B = Bᶜ := by
        refine Set.eq_of_subset_of_ncard_le ?_ ?_
        · exact fun _ hz hz' ↦ Set.disjoint_left.mp h hz hz'
        · rw [Set.ncard_smul_set,he]
      exact Or.inr ⟨aux (Equiv.refl B) e h',
        aux e (Equiv.refl B) (by rw [Set.smul_set_compl,h',compl_compl])⟩

omit [IsGalois ℚ L] in
private theorem block_of_monic_roots {f : ℚ[X]} (hm : f.Monic) (hs : f.Separable)
    (ht : (f.map (algebraMap ℚ L)).Splits) :
    f.map (algebraMap ℚ L) = block (fun a : f.rootSet L ↦ a.val) := by
  classical
  unfold block
  rw [← Finset.prod_subtype (p := fun x ↦ x ∈ f.rootSet L) ((f.aroots L).toFinset)
    (by simp [rootSet_def]) (fun a : L ↦ X - C a)]
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots hs.map)]
  simpa only [(hm.map (algebraMap ℚ L)).leadingCoeff, map_one, one_mul] using ht.eq_prod_roots

variable {n : ℕ} [Fact (((Q ℚ n).map (algebraMap ℚ L)).Splits)]
  [DecidableEq ((Q ℚ n).rootSet L)]

/-- The actual image on the roots of the reciprocal Catalan section. The
unproved inputs are stated explicitly as irreducibility, existence of the
packet and the local cycle conclusion at primes in the window. -/
theorem gal_Q_of_packet (hn : 33 ≤ n) (hi : Irreducible (P ℚ n)) (packet : HasPacket n)
    (cycles : ∀ p, InWindow n p → ∃ σ ∈ (Gal.galActionHom (Q ℚ n) L).range,
      σ.IsCycle ∧ σ.support.card = n - (p - 1) / 2) :
    (Gal.galActionHom (Q ℚ n) L).range = ⊤ := by
  have hi' := irreducible_Q_of_P (by omega) hi
  have ht : ((Q ℚ n).map (algebraMap ℚ L)).Splits := Fact.out
  have := gal_range_pretransitive (E := L) (Q ℚ n) hi'
  have hc : Nat.card ((Q ℚ n).rootSet L) = n := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hi'.separable ht, (Q_monic n).2]
  have hv := block_of_monic_roots (Q_monic n).1 hi'.separable ht
  rw [map_Q] at hv
  refine symmetric_of_packet hn hc packet (no_half_block (by omega) hc hi' _ hv ?_) cycles
  intro σ
  refine ⟨⟨_, Gal.restrict (Q ℚ n) L σ, rfl⟩, fun a ↦ ?_⟩
  exact (Gal.galActionHom_restrict (Q ℚ n) L σ a).symm

theorem gal_Q_of_window_cycles (hn : 33 ≤ n) (hu : n ≤ 17325) (hi : Irreducible (P ℚ n))
    (cycles : ∀ p, InWindow n p → ∃ σ ∈ (Gal.galActionHom (Q ℚ n) L).range,
      σ.IsCycle ∧ σ.support.card = n - (p - 1) / 2) :
    (Gal.galActionHom (Q ℚ n) L).range = ⊤ :=
  gal_Q_of_packet hn hi (prime_packets n hn hu) cycles

end TaylorGalois.Catalan

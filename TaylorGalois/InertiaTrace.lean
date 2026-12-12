import TaylorGalois.CatFrobInertia
import TaylorGalois.ArithFrob
import TaylorGalois.PermutationGalois

/-!
# Local traces of Catalan blocks

Translate a nonempty block so that it contains a root reducing to zero.
If it also contains a unit, inertia fixes this unit, so the block contains
the whole fibre above zero. Frobenius stabilizes the block and sends each
nonzero label to its reflection about 2. This determines the reduction of
the trace of the block.
-/

open NumberField Polynomial Finset Equiv MulAction IsDedekindDomain
open scoped Pointwise Classical
namespace TaylorGalois.Catalan

variable {n p k m : ℕ}

section Labels
variable {L α : Type*} [Field L] [CharP L p] [Fact p.Prime] [Fintype α]

omit [Fintype α] in
private theorem reflection_trace (hk : p = 2*k+1) (hkn : k ≤ n)
    (r : α → L) (s : Finset α) (hm : s.card = m)
    (hz : (s.filter fun i => 0 = r i).card = n-k)
    (τ : Perm α) (hτ : ∀ i, i ∈ s ↔ τ i ∈ s)
    (hr : ∀ i, r (τ i) = if 0 = r i then 0 else 4 - r i) :
    (∑ i ∈ s, r i) - 2*(m:L) + (2*(n:L)+1) = 0 := by
  have htwo : (2:L) ≠ 0 := by
    intro h
    have h2 : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    have := (Fact.out : p.Prime).two_le
    omega
  have hcard := Finset.card_filter_add_card_filter_not (s := s) (fun i => 0 = r i)
  rw [hz, hm] at hcard
  have hcast := congrArg (Nat.cast : ℕ → L) hcard
  rw [Nat.cast_add, Nat.cast_sub hkn] at hcast
  have hp : (2:L)*k + 1 = 0 := by
    have h := CharP.cast_eq_zero L p
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
    exact h
  have hf : (∑ i ∈ s, r (τ i)) = ∑ i ∈ s, r i :=
    Finset.sum_equiv τ hτ (fun _ _ => rfl)
  have hs : (∑ i ∈ s, r i) + (∑ i ∈ s, r i) =
      ((s.filter fun i => ¬0 = r i).card : L)*4 := by
    conv_lhs => lhs; rw [← hf]
    rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 = r i
    · rw [hr, if_pos h, if_neg (not_not.mpr h), ← h, add_zero]
    · rw [hr, if_neg h, if_pos h, sub_add_cancel]
  apply mul_left_cancel₀ htwo
  linear_combination hs + 4*hcast + 2*hp

private theorem block_label_trace {G : Subgroup (Perm α)} [IsPretransitive G α]
    (hk : p = 2*k+1) (hkn : k < n) (r : α → L)
    (hc : (univ.filter fun i => 0 = r i).card = n-k)
    (δ τ : G) (hfix : ∀ i, r i ≠ 0 → δ • i = i)
    (ho : ∀ i j, r i = 0 → r j = 0 → (δ : Perm α).SameCycle i j)
    (hr : ∀ i, r (τ • i) = if 0 = r i then 0 else 4 - r i)
    (B : Set α) (hB : IsBlock G B) (hne : B.Nonempty) (hm : B.ncard = m) :
    ∃ σ : G, let S := ∑ i ∈ (σ • B).toFinset, r i
             S = 0 ∨ S - 2*(m:L) + (2*(n:L)+1) = 0 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (hc.symm ▸ Nat.sub_pos_of_lt hkn :
    0 < (univ.filter fun i => 0 = r i).card)
  have haz := (mem_filter.mp ha).2
  obtain ⟨σ,hσ⟩ := exists_smul_eq G x a
  refine ⟨σ, ?_⟩
  let A := σ • B
  have haA : a ∈ A := hσ ▸ Set.smul_mem_smul_set hx
  have hA : IsBlock G A := by
    intro u v
    unfold A
    rw [← mul_smul, ← mul_smul]
    exact fun h => hB h
  by_cases h : ∀ i ∈ A, r i = 0
  · exact Or.inl (Finset.sum_eq_zero (fun i hi => h i (Set.mem_toFinset.mp hi)))
  push Not at h
  obtain ⟨b,hb,hb'⟩ := h
  have hin : δ ∈ stabilizer G A :=
    hA.smul_eq_of_mem hb (by rwa [hfix b hb'])
  have hall (i : α) (hi : 0 = r i) : i ∈ A := by
    obtain ⟨t,ht⟩ := ho a i haz.symm hi.symm
    have he : (δ ^ t) • a = i := by
      rw [Subgroup.smul_def, Subgroup.coe_zpow, Perm.smul_def]
      exact ht
    have hδ : (δ ^ t) • A = A := (stabilizer G A).zpow_mem hin t
    rw [← he, ← hδ]
    exact Set.smul_mem_smul_set haA
  have hτ : τ • A = A := hA.smul_eq_of_mem haA (hall _ (by rw [hr, if_pos haz]))
  have hτ' (i : α) : i ∈ A ↔ τ • i ∈ A := by
    conv_rhs => rw [← hτ]
    exact Set.smul_mem_smul_set_iff.symm
  have hcount : (A.toFinset.filter fun i => 0 = r i).card = n-k := by
    rw [← hc]
    congr 1
    ext i
    simp only [mem_filter, Set.mem_toFinset, mem_univ, true_and]
    exact ⟨And.right, fun hi => ⟨hall _ hi,hi⟩⟩
  exact Or.inr (reflection_trace hk hkn.le r A.toFinset
    (by rw [← Set.ncard_eq_toFinset_card', Set.ncard_smul_set, hm])
    hcount (τ : Perm α) (fun i => by rw [Set.mem_toFinset, Set.mem_toFinset]; exact hτ' i) hr)

end Labels


variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable [hK : Fact (((Q ℚ n).map (algebraMap ℚ K)).Splits)]

private theorem frobenius_at (P : HeightOneSpectrum (𝓞 K)) (hp : p.Prime)
    (hP : ∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m) :
    ∃ τ : (Gal.galActionHom (Q ℚ n) K).range,
      ∀ i : (Q ℚ n).rootSet K, Ideal.Quotient.mk P.asIdeal (whole (τ • i)) =
        Ideal.Quotient.mk P.asIdeal (whole i) ^ p := by
  have hcard : Nat.card (ℤ ⧸ P.asIdeal.under ℤ) = p := by
    rw [Places.over_span hp _ ((hP p).mpr (dvd_refl p))]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans (Nat.card_zmod p)
  have : Algebra.IsInvariant ℤ (𝓞 K) Gal(K/ℚ) := by
    refine ⟨fun x hx => (Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)).1 x (fun σ => ?_)⟩
    apply RingOfIntegers.ext
    exact (algebraMap_galRestrict_apply ℤ σ x).trans (congrArg RingOfIntegers.val (hx σ))
  have : Finite (𝓞 K ⧸ P.asIdeal) := P.asIdeal.finiteQuotientOfFreeOfNeBot P.ne_bot
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) P.asIdeal
  let τ := Gal.restrict (Q ℚ n) K σ
  refine ⟨⟨Gal.galActionHom (Q ℚ n) K τ,τ,rfl⟩,fun i => ?_⟩
  have he : whole (Gal.galActionHom (Q ℚ n) K τ i) = σ • whole i :=
    RingOfIntegers.ext (Gal.galActionHom_restrict (Q ℚ n) K σ i)
  change Ideal.Quotient.mk P.asIdeal (whole (Gal.galActionHom (Q ℚ n) K τ i)) = _
  rw [he, ← hcard]
  exact hσ.mk_apply _

private theorem inertia_at (P : HeightOneSpectrum (𝓞 K)) (hp : p.Prime)
    (hl : n+1 < p) (hu : p ≤ 2*n)
    (hP : ∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m)
    (hs : (Q ℚ n).Separable) (ht : ¬p ∣ Nat.card Gal(K/ℚ)) :
    ∃ δ : (Gal.galActionHom (Q ℚ n) K).range,
      (∀ i : (Q ℚ n).rootSet K, Ideal.Quotient.mk P.asIdeal (whole (δ • i)) = Ideal.Quotient.mk P.asIdeal (whole i)) ∧
      (∀ i j : (Q ℚ n).rootSet K, whole i ∈ P.asIdeal → whole j ∈ P.asIdeal → (δ : Perm _).SameCycle i j) := by
  have ht' := (hP (Nat.card Gal(K/ℚ))).not.mpr ht
  obtain ⟨σ,hσ⟩ := Inertia.exists_generator P hp ((hP p).mpr (dvd_refl p))
    (unramified_rat n p hp (by omega)) ht'
  let τ := Gal.restrict (Q ℚ n) K (σ : Gal(K/ℚ))
  let δ := Gal.galActionHom (Q ℚ n) K τ
  let u : (Q ℚ n).rootSet K → 𝓞 K := whole
  have hδ (i : (Q ℚ n).rootSet K) : (σ : Gal(K/ℚ)) (u i : K) = u (δ i) :=
    (Gal.galActionHom_restrict (Q ℚ n) K (σ : Gal(K/ℚ)) i).symm
  have hπ : ∏ i, -u i = (c n : 𝓞 K) := whole_product hs hK.out
  have hn : ∏ i, -u i ≠ 0 := hπ.symm ▸ Nat.cast_ne_zero.mpr (c_pos n).ne'
  have hv : (Reciprocal.orderOfValuation (P.valuation K)).val ((∏ i, -u i : 𝓞 K) : K)
      = (orderOf σ : ℤ) := by
    rw [hπ]
    change (Reciprocal.orderOfValuation (P.valuation K)).val (algebraMap (𝓞 K) K (c n)) = _
    rw [map_natCast, val_c P hp hP hl hu, hσ]
  refine ⟨⟨δ,τ,rfl⟩, ?_, single_orbit P ht' σ δ u hδ hn hv⟩
  intro i
  have he : u (δ i) = (σ : Gal(K/ℚ)) • u i := RingOfIntegers.coe_injective (hδ i).symm
  change Ideal.Quotient.mk P.asIdeal (u (δ i)) = Ideal.Quotient.mk P.asIdeal (u i)
  exact Ideal.Quotient.eq.mpr (by rw [he]; exact σ.property _)

/-- At every prime in the Catalan window some conjugate block has trace
congruent to zero or to 2m−(2n+1). -/
theorem local_block_trace (P : HeightOneSpectrum (𝓞 K)) (hp : p.Prime)
    (hl : n+1 < p) (hu : p ≤ 2*n)
    (hP : ∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m)
    (hi : Irreducible (Q ℚ n))
    (B : Set ((Q ℚ n).rootSet K)) (hB : IsBlock (Gal.galActionHom (Q ℚ n) K).range B)
    (hne : B.Nonempty) (hm : B.ncard = m) (htame : ¬p ∣ Nat.card Gal(K/ℚ)) :
    ∃ σ : (Gal.galActionHom (Q ℚ n) K).range,
      let S := ∑ i ∈ (σ • B).toFinset, whole i
      S ∈ P.asIdeal ∨ S - 2*(m:𝓞 K) + (2*(n:𝓞 K)+1) ∈ P.asIdeal := by
  let L := 𝓞 K ⧸ P.asIdeal
  let _ := Ideal.Quotient.field P.asIdeal
  let ρ : 𝓞 K →+* L := Ideal.Quotient.mk P.asIdeal
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := (charP_iff _ _).mpr (by
    intro a
    rw [← map_natCast ρ, Ideal.Quotient.eq_zero_iff_mem]
    exact hP a)
  let r : (Q ℚ n).rootSet K → L := fun i => ρ (whole i)
  have hfac : Q L n = ∏ i, (X - C (r i)) := by
    rw [← map_Q ρ, whole_factor hi.separable hK.out, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, r]
  have he : p = 2*((p-1)/2)+1 := by have := hp.eq_two_or_odd; omega
  obtain ⟨hc,hinj⟩ := reduced_labels he hl hu r hfac
  obtain ⟨δ,hδ,ho⟩ := inertia_at P hp hl hu hP hi.separable htame
  obtain ⟨τ,hτ⟩ := frobenius_at (n := n) P hp hP
  have hfix (i : (Q ℚ n).rootSet K) (hi : r i ≠ 0) : δ • i = i :=
    (hinj i _ hi (hδ i).symm).symm
  have horb (i j : (Q ℚ n).rootSet K) (hi : r i = 0) (hj : r j = 0) :
      (δ : Perm _).SameCycle i j :=
    ho i j (Ideal.Quotient.eq_zero_iff_mem.mp hi) (Ideal.Quotient.eq_zero_iff_mem.mp hj)
  have hr (i : (Q ℚ n).rootSet K) : r (τ • i) = if 0 = r i then 0 else 4 - r i := by
    rw [show r (τ • i) = r i ^ p from hτ i]
    split
    · rename_i h
      rw [← h, zero_pow hp.ne_zero]
    · rename_i h
      apply root_frobenius he (by omega) hl (Ne.symm h)
      rw [hfac, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (mem_univ i) (by simp)
  have : IsPretransitive (Gal.galActionHom (Q ℚ n) K).range ((Q ℚ n).rootSet K) :=
    gal_range_pretransitive (E := K) (Q ℚ n) hi
  obtain ⟨σ,hσ⟩ := block_label_trace he (by omega : (p-1)/2 < n) r hc δ τ hfix horb hr B hB hne hm
  refine ⟨σ, ?_⟩
  dsimp only
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    map_add, map_sub, map_add, map_mul, map_mul, map_natCast, map_natCast, map_one, map_ofNat,
    map_sum]
  exact hσ

end TaylorGalois.Catalan

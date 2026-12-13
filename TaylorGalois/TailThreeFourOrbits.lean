import TaylorGalois.TailThreeFourCluster
import TaylorGalois.TailInertiaOrderDenominator
import TaylorGalois.TailWildTransposition

/-!
# The dyadic inertia orbits have lengths m, two, and one
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail.ThreeFour
open NumberField Polynomial Finset IsDedekindDomain Reciprocal MulAction
open scoped Classical

theorem ncard_pred {ι : Type*} [Fintype ι] (p : ι → Prop) :
    {i | p i}.ncard = (univ.filter p).card := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {u : ℤ} {m : ℕ} {f : ℤ[X]}

omit [IsGalois ℚ K] in
theorem integralRoot_smul (hmon : f.Monic) (β : (ThreeTerm.overQ f).rootSet K)
    (σ : Gal(K/ℚ)) :
    ThreeTerm.integralRoot hmon (σ • β) = σ • ThreeTerm.integralRoot hmon β := by
  apply RingOfIntegers.ext
  rw [integralRoot_val]
  rfl

omit [IsGalois ℚ K] in
theorem root_label_ne_zero (hu : 0 < u) (hm : 0 < m)
    (hmon : f.Monic)
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (β : (ThreeTerm.overQ f).rootSet K) : ThreeTerm.integralRoot hmon β ≠ 0 := by
  intro he
  have h := root_relation hf (ThreeTerm.integralRoot hmon β) (root_label_eval hmon β)
  rw [he, zero_pow hm.ne', zero_mul] at h
  have hn : ((4*u : ℤ) : 𝓞 K) ≠ 0 := by
    exact_mod_cast (show (4*u : ℤ) ≠ 0 by positivity)
  exact hn h.symm

theorem long_inertia_orbit (hu : Odd u) (hu0 : 0 < u) (hm : Odd m)
    (hmon : f.Monic) (hs : (ThreeTerm.overQ f).Separable)
    (hK : ((ThreeTerm.overQ f).map (algebraMap ℚ K)).Splits)
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (P : HeightOneSpectrum (𝓞 K)) (hP : (2 : 𝓞 K) ∈ P.asIdeal)
    (β : (ThreeTerm.overQ f).rootSet K) (hβ : ThreeTerm.integralRoot hmon β ∈ P.asIdeal) :
    orbit (P.asIdeal.inertia Gal(K/ℚ)) β =
      {γ | ThreeTerm.integralRoot hmon γ ∈ P.asIdeal} := by
  have hsub : orbit (P.asIdeal.inertia Gal(K/ℚ)) β ⊆
      {γ | ThreeTerm.integralRoot hmon γ ∈ P.asIdeal} := by
    rintro γ ⟨σ,rfl⟩
    change ThreeTerm.integralRoot hmon ((σ : Gal(K/ℚ)) • β) ∈ P.asIdeal
    rw [integralRoot_smul]
    have h := P.asIdeal.add_mem (σ.property (ThreeTerm.integralRoot hmon β)) hβ
    simpa only [sub_add_cancel] using h
  have hv := root_positive_order hu hf (ThreeTerm.integralRoot hmon β)
    (root_label_eval hmon β) (root_label_ne_zero hu0 hm.pos hmon hf β) P hP hβ
  have hd := inertia_orbit_dvd_of_order Nat.prime_two
    (Nat.coprime_two_right.mpr hm) P hP (β : K) (0 : ℚ)
    (by simpa only [map_zero, sub_zero, integralRoot_val, Nat.cast_ofNat] using hv)
  rw [← root_orbit_card_eq (f := ThreeTerm.overQ f) _ β] at hd
  apply Set.eq_of_subset_of_ncard_le hsub
  rw [ncard_pred, (root_reduction_counts hmon hs hK hf P hP).1]
  exact Nat.le_of_dvd ((Set.ncard_pos).mpr ⟨β,mem_orbit_self β⟩) hd

theorem pair_inertia_orbit (hu : Odd u) (hu0 : 0 < u) (hm : Odd m)
    (hmon : f.Monic) (hs : (ThreeTerm.overQ f).Separable)
    (hK : ((ThreeTerm.overQ f).map (algebraMap ℚ K)).Splits)
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (P : HeightOneSpectrum (𝓞 K)) (hP : (2 : 𝓞 K) ∈ P.asIdeal)
    (β : (ThreeTerm.overQ f).rootSet K)
    (hβ : 2*(orderOfValuation (P.valuation K)).val ((β : K)-1) =
      (orderOfValuation (P.valuation K)).val (2 : K)) :
    orbit (P.asIdeal.inertia Gal(K/ℚ)) β =
      {γ : (ThreeTerm.overQ f).rootSet K | 2*(orderOfValuation (P.valuation K)).val ((γ : K)-1) =
        (orderOfValuation (P.valuation K)).val (2 : K)} := by
  let v := orderOfValuation (P.valuation K)
  have hz0 := (cubic_edge_at_two hu hu0 hm hf P hP).root_ne (root_sub_one_eval hmon β)
  have hsub : orbit (P.asIdeal.inertia Gal(K/ℚ)) β ⊆
      {γ | 2*v.val ((γ : K)-1) = v.val (2 : K)} := by
    rintro γ ⟨σ,rfl⟩
    change 2*v.val ((σ : Gal(K/ℚ)) (β : K)-1) = _
    have hv : v.val ((σ : Gal(K/ℚ)) (β : K)-1) = v.val ((β : K)-1) := by
      calc
        _ = v.val ((σ : Gal(K/ℚ)) ((β : K)-1)) := by rw [map_sub,map_one]
        _ = _ := Inertia.val_apply P σ hz0
    rw [hv]
    exact hβ
  have hd := inertia_orbit_dvd_of_order Nat.prime_two
    (by decide : Nat.Coprime 2 1) P hP (β : K) (1 : ℚ)
    (by simpa only [map_one, Nat.cast_ofNat, Nat.cast_one, one_mul] using hβ)
  rw [← root_orbit_card_eq (f := ThreeTerm.overQ f) _ β] at hd
  apply Set.eq_of_subset_of_ncard_le hsub
  rw [ncard_pred]
  have hc : (univ.filter fun γ : (ThreeTerm.overQ f).rootSet K =>
      2*v.val ((γ : K)-1) = v.val (2 : K)).card = 2 := by
    convert (unit_cluster_counts hu hu0 hm hmon hs hK hf P hP).2 using 1
  convert hc.le.trans (Nat.le_of_dvd ((Set.ncard_pos).mpr ⟨β,mem_orbit_self β⟩) hd) using 1 <;> try rfl
  congr 1
  ext γ
  simp only [mem_filter,mem_univ,true_and]

theorem dyadic_transposition (hu : Odd u) (hu0 : 0 < u) (hm : Odd m)
    (hmon : f.Monic) (hs : (ThreeTerm.overQ f).Separable)
    (hK : ((ThreeTerm.overQ f).map (algebraMap ℚ K)).Splits)
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (P : HeightOneSpectrum (𝓞 K)) (hP : (2 : 𝓞 K) ∈ P.asIdeal) :
    ∃ σ : Gal(K/ℚ), (toPermHom Gal(K/ℚ) ((ThreeTerm.overQ f).rootSet K) σ).IsSwap := by
  let v := orderOfValuation (P.valuation K)
  let e := v.val (2 : K)
  let c := v.val (((f.comp (X+1)).map (algebraMap ℤ K)).coeff 0)-e
  let I := P.asIdeal.inertia Gal(K/ℚ)
  have hedge := cubic_edge_at_two hu hu0 hm hf P hP
  have hcounts := unit_cluster_counts hu hu0 hm hmon hs hK hf P hP
  change (univ.filter fun β : (ThreeTerm.overQ f).rootSet K => v.val ((β : K)-1) = c).card = 1 ∧
    (univ.filter fun β : (ThreeTerm.overQ f).rootSet K => 2*v.val ((β : K)-1) = e).card = 2 at hcounts
  obtain ⟨β,hβ⟩ := card_pos.mp (hcounts.2.symm ▸ (by decide : 0 < (2 : ℕ)))
  have hβval := (mem_filter.mp hβ).2
  have hpair := pair_inertia_orbit hu hu0 hm hmon hs hK hf P hP β hβval
  have hcard : (orbit I β).ncard = 2 := by
    rw [show I = _ from rfl, hpair, ncard_pred]
    convert hcounts.2 using 1
    congr 1
    ext γ
    simp only [mem_filter,mem_univ,true_and]
    rfl
  have hothers (γ : (ThreeTerm.overQ f).rootSet K) (hγ : γ ∉ orbit I β) :
      Odd (orbit I γ).ncard := by
    by_cases hγP : ThreeTerm.integralRoot hmon γ ∈ P.asIdeal
    · rw [show I = _ from rfl, long_inertia_orbit hu hu0 hm hmon hs hK hf P hP γ hγP,
        ncard_pred, (root_reduction_counts hmon hs hK hf P hP).1]
      exact hm
    have hz0 := hedge.root_ne (root_sub_one_eval hmon γ)
    have hzP := unit_root_sub_one_mem hf (ThreeTerm.integralRoot hmon γ)
      (root_label_eval hmon γ) P hP hγP
    have hzpos : 0 < v.val ((γ : K)-1) := by
      simpa only [map_sub,map_one,integralRoot_val] using order_pos_of_mem P hzP
        (by intro he; exact hz0 (by simpa only [map_sub,map_one,map_zero,integralRoot_val]
          using (congrArg (algebraMap (𝓞 K) K) he)))
    rcases hedge.positive_root_order (root_sub_one_eval hmon γ) hzpos with hlow | hhigh
    · exact (hγ (hpair.symm ▸ hlow)).elim
    have hsub : orbit I γ ⊆ {δ : (ThreeTerm.overQ f).rootSet K | v.val ((δ : K)-1) = c} := by
      rintro δ ⟨σ,rfl⟩
      change v.val ((σ : Gal(K/ℚ)) (γ : K)-1) = c
      calc
        _ = v.val ((σ : Gal(K/ℚ)) ((γ : K)-1)) := by rw [map_sub,map_one]
        _ = v.val ((γ : K)-1) := Inertia.val_apply P σ hz0
        _ = c := hhigh
    have hle : (orbit I γ).ncard ≤ 1 := (Set.ncard_le_ncard hsub).trans_eq (by
      rw [ncard_pred]
      convert hcounts.1 using 1
      congr 1
      ext δ
      simp only [mem_filter,mem_univ,true_and])
    have hpos := (Set.ncard_pos).mpr (show (orbit I γ).Nonempty from ⟨γ,mem_orbit_self γ⟩)
    have hone : (orbit I γ).ncard = 1 := by omega
    rw [hone]
    decide
  let F := 𝓞 K ⧸ P.asIdeal
  let : Field F := Ideal.Quotient.field P.asIdeal
  let : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk P.asIdeal) (2 : ℕ),Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  let : FaithfulSMul Gal(K/ℚ) (𝓞 K) := IsGaloisGroup.faithful (𝓞 ℚ)
  obtain ⟨χ,hχ,_,hodd⟩ := Inertia.exists_wild_character (G := Gal(K/ℚ))
    Nat.prime_two P.ne_bot
  obtain ⟨σ,hσ⟩ := wild_transposition χ.ker hχ hodd β hcard hothers
  exact ⟨σ,hσ⟩

end TaylorGalois.Tail.ThreeFour

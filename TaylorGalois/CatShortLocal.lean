import TaylorGalois.CatShortPair
import TaylorGalois.CatFrobInertia
import TaylorGalois.ArithFrob

/-!
# Inertia and Frobenius in the two-block case

Work in the residue field of one prime of the splitting field. The
decomposition group stabilizes both blocks, since inertia has a fixed
point and its orbit of positively valued roots is nonempty. One block
therefore contains only units, whose sum is determined by Frobenius.
-/

open NumberField Polynomial Finset Equiv MulAction IsDedekindDomain
open scoped Pointwise Classical
noncomputable section
namespace TaylorGalois.Catalan.Pair
open TraceProduct (trace)

variable {n p : ℕ}

section Action
variable {α k : Type*} [Fintype α] [Field k] {G : Subgroup (Perm α)} {B : Set α}

/-- Every permutation preserving the zero fibre stabilizes the two blocks. -/
theorem blocks_fixed (hB : IsBlock G B) (hh : 2 * B.ncard = Nat.card α)
    (r : α → k) (x : α) (hx : r x = 0) (δ : G)
    (hfix : ∃ b : α, δ • b = b)
    (ho : ∀ i j, r i = 0 → r j = 0 → (δ : Perm α).SameCycle i j) :
    (∀ y, r y = 0 → (x ∈ B ↔ y ∈ B)) ∧
    ∀ τ : G, r (τ • x) = 0 → τ • B = B := by
  obtain ⟨b,hb⟩ := hfix
  have hδ : δ ∈ stabilizer G B :=
    preserves_of_mem_iff hB hh δ b (by rw [hb])
  have he (y : α) (hy : r y = 0) : x ∈ B ↔ y ∈ B := by
    obtain ⟨i,hi⟩ := ho x y hx hy
    have hy' : (δ ^ i) • x = y := by
      rw [Subgroup.smul_def, Subgroup.coe_zpow, Perm.smul_def]
      exact hi
    have h : (δ ^ i) • B = B := (stabilizer G B).zpow_mem hδ i
    conv_rhs => rw [← hy',← h]
    exact Set.smul_mem_smul_set_iff.symm
  exact ⟨he,fun τ hτ => preserves_of_mem_iff hB hh τ x (he _ hτ)⟩

private theorem units_sum (h2 : (2:k) ≠ 0) (hB : 2 * B.ncard = n)
    (r : α → k) (τ : G) (ht : τ • B = B) (hu : ∀ i ∈ B, r i ≠ 0)
    (hr : ∀ i, r i ≠ 0 → r (τ • i) = 4 - r i) : trace r B = n := by
  have he (i : α) : i ∈ B.toFinset ↔ τ • i ∈ B.toFinset := by
    rw [Set.mem_toFinset,Set.mem_toFinset]
    conv_rhs => rw [← ht]
    exact Set.smul_mem_smul_set_iff.symm
  have hs : trace r B = ∑ i ∈ B.toFinset, r (τ • i) :=
    (Finset.sum_equiv (τ : Perm α) he (fun _ _ => rfl)).symm
  have hsum : trace r B + trace r B = ∑ _i ∈ B.toFinset, (4:k) := by
    conv_lhs => lhs; rw [hs]
    rw [trace,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by
      rw [hr i (hu _ (Set.mem_toFinset.mp hi)),sub_add_cancel]
  rw [sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card'] at hsum
  apply mul_left_cancel₀ h2
  rw [← hB]
  push_cast
  linear_combination hsum


theorem vanishes (hB : IsBlock G B) (hh : 2 * B.ncard = n) (hc : Nat.card α = n)
    (h2 : (2:k) ≠ 0) (r : α → k) (x : α) (hx : r x = 0) (δ τ : G)
    (hfix : ∃ b : α, δ • b = b)
    (ho : ∀ i j, r i = 0 → r j = 0 → (δ : Perm α).SameCycle i j)
    (hτ : r (τ • x) = 0) (hr : ∀ i, r i ≠ 0 → r (τ • i) = 4 - r i) :
    shifted n r B = 0 := by
  obtain ⟨hz,hs⟩ := blocks_fixed hB (hh.trans hc.symm) r x hx δ hfix ho
  rw [shifted,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  by_cases h : x ∈ B
  · right
    have hh' : 2 * Bᶜ.ncard = n := by have := Set.ncard_add_ncard_compl B; omega
    exact (units_sum h2 hh' r τ (by rw [Set.smul_set_compl,hs τ hτ])
      (fun i hi he => hi ((hz i he).mp h)) hr).symm
  · exact Or.inl (units_sum h2 hh r τ (hs τ hτ)
      (fun i hi he => h ((hz i he).mpr hi)) hr).symm

end Action

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [hK : Fact (((Q ℚ n).map (algebraMap ℚ K)).Splits)]

def action (σ : Gal(K/ℚ)) : (Gal.galActionHom (Q ℚ n) K).range :=
  ⟨_,Gal.restrict (Q ℚ n) K σ,rfl⟩

omit [IsGalois ℚ K] in
theorem action_whole (σ : Gal(K/ℚ)) (i : (Q ℚ n).rootSet K) :
    whole (action (n := n) σ • i) = σ • whole i :=
  RingOfIntegers.ext (Gal.galActionHom_restrict (Q ℚ n) K σ i)

omit hK in
theorem invariant_integers : Algebra.IsInvariant ℤ (𝓞 K) Gal(K/ℚ) := by
  refine ⟨fun x hx => (Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)).1 x (fun σ => ?_)⟩
  apply RingOfIntegers.ext
  exact (algebraMap_galRestrict_apply ℤ σ x).trans (congrArg RingOfIntegers.val (hx σ))


set_option maxHeartbeats 900000 in
/-- The shifted product lies in each prime of the splitting field above
p, throughout the full interval n+1 < p ≤ 2n. -/
theorem shifted_mem (P : HeightOneSpectrum (𝓞 K)) (hp : p.Prime)
    (hl : n+1 < p) (hu : p ≤ 2*n)
    (hP : ∀ m : ℕ, (m:𝓞 K) ∈ P.asIdeal ↔ p ∣ m)
    (hsep : (Q ℚ n).Separable) (htame : ¬ p ∣ Nat.card Gal(K/ℚ))
    {B : Set ((Q ℚ n).rootSet K)} (hB : IsBlock (Gal.galActionHom (Q ℚ n) K).range B)
    (hh : 2 * B.ncard = n) : shifted n whole B ∈ P.asIdeal := by
  let k := 𝓞 K ⧸ P.asIdeal
  let _ := Ideal.Quotient.field P.asIdeal
  let ρ : 𝓞 K →+* k := Ideal.Quotient.mk P.asIdeal
  let r : (Q ℚ n).rootSet K → k := fun i => ρ (whole i)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := (charP_iff _ _).mpr (by
    intro a
    rw [← map_natCast ρ, Ideal.Quotient.eq_zero_iff_mem]
    exact hP a)
  have h2 : (2:k) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using h)
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p) hd
  have hc : Nat.card ((Q ℚ n).rootSet K) = n := by
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hsep hK.out,(Q_monic n).2]
  have hfac : Q k n = ∏ i, (X - C (r i)) := by
    rw [← map_Q ρ,whole_factor hsep hK.out,Polynomial.map_prod]
    simp only [Polynomial.map_sub,map_X,map_C,r]
  have he : p = 2*((p-1)/2)+1 := by have := hp.eq_two_or_odd; omega
  obtain ⟨hz,hinj⟩ := reduced_labels he hl hu r hfac
  obtain ⟨x,hx⟩ := card_pos.mp (hz.symm ▸ (by omega : 0 < n - (p-1)/2) :
    0 < (univ.filter fun i => 0 = r i).card)
  have hx' : r x = 0 := (mem_filter.mp hx).2.symm
  have hun : ∃ b, r b ≠ 0 := by
    by_contra! h
    simp only [h,filter_true,card_univ,← Nat.card_eq_fintype_card,hc] at hz
    omega


  -- A generator of tame inertia fixes every unit and has a single
  -- orbit on the roots above zero.
  have ht := (hP (Nat.card Gal(K/ℚ))).not.mpr htame
  obtain ⟨σ,hσ⟩ := Inertia.exists_generator P hp ((hP p).mpr (dvd_refl p))
    (unramified_rat n p hp (by omega)) ht
  let δ := action (n := n) (σ : Gal(K/ℚ))
  have hδ (i : (Q ℚ n).rootSet K) : r (δ • i) = r i := by
    unfold r δ
    rw [action_whole]
    exact Ideal.Quotient.eq.mpr (σ.property _)
  obtain ⟨b,hb⟩ := hun
  have hfix : δ • b = b := (hinj b _ hb (hδ b).symm).symm
  let u : (Q ℚ n).rootSet K → 𝓞 K := whole
  have hπ : ∏ i, -u i = (c n : 𝓞 K) := whole_product hsep hK.out
  have hn : ∏ i, -u i ≠ 0 := hπ.symm ▸ Nat.cast_ne_zero.mpr (c_pos n).ne'
  have hv : (Reciprocal.orderOfValuation (P.valuation K)).val ((∏ i, -u i : 𝓞 K) : K)
      = (orderOf σ : ℤ) := by
    rw [hπ]
    change (Reciprocal.orderOfValuation (P.valuation K)).val (algebraMap (𝓞 K) K (c n)) = _
    rw [map_natCast,val_c P hp hP hl hu,hσ]
  have ho (i j : (Q ℚ n).rootSet K) (hi : r i = 0) (hj : r j = 0) :
      (δ : Perm _).SameCycle i j := by
    exact single_orbit P ht σ δ.val u
      (fun a => (Gal.galActionHom_restrict (Q ℚ n) K (σ : Gal(K/ℚ)) a).symm) hn hv i j
      (Ideal.Quotient.eq_zero_iff_mem.mp hi) (Ideal.Quotient.eq_zero_iff_mem.mp hj)

  -- Arithmetic Frobenius acts as reflection on the unit labels.
  have hcard : Nat.card (ℤ ⧸ P.asIdeal.under ℤ) = p := by
    rw [Places.over_span hp _ ((hP p).mpr (dvd_refl p))]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans (Nat.card_zmod p)
  have : Algebra.IsInvariant ℤ (𝓞 K) Gal(K/ℚ) := invariant_integers
  have : Finite (𝓞 K ⧸ P.asIdeal) := P.asIdeal.finiteQuotientOfFreeOfNeBot P.ne_bot
  obtain ⟨φ,hφ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) P.asIdeal
  let τ := action (n := n) φ
  have hf (i : (Q ℚ n).rootSet K) : r (τ • i) = r i ^ p := by
    unfold r τ
    rw [action_whole,← hcard]
    exact hφ.mk_apply _
  have hr (i : (Q ℚ n).rootSet K) (hi : r i ≠ 0) : r (τ • i) = 4 - r i := by
    rw [hf]
    apply root_frobenius he (by omega) hl hi
    rw [hfac, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (mem_univ i) (by simp)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [shifted,map_mul,map_sub,map_sub,map_natCast,trace,trace,map_sum,map_sum]
  exact vanishes hB hh hc h2 r x hx' δ τ ⟨b,hfix⟩ ho
    (by rw [hf,hx',zero_pow hp.ne_zero]) hr

end TaylorGalois.Catalan.Pair

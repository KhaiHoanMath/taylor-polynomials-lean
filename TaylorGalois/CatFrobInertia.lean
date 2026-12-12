import TaylorGalois.InertiaRoot
import TaylorGalois.CatalanReduction

/-!
# The inertia cycle of a Catalan section

For `n + 1 < p ≤ 2*n`, the reduction has `n - (p-1)/2` roots at zero
counting multiplicities. Its other roots are simple, hence fixed by
inertia. The roots reducing to zero form a *single* orbit. Otherwise the
products on an orbit and on its complement would both be fixed by a
tame inertia generator and both have positive valuation. Each valuation
would then be at least the ramification index, whereas their sum is
exactly that index by the constant coefficient formula.
-/

open NumberField Polynomial Finset Equiv Equiv.Perm IsDedekindDomain WithZero
open scoped Classical

namespace TaylorGalois.Catalan

open Inertia Reciprocal

noncomputable section

variable {F K : Type*} [Field F] [Field K] [NumberField K] {n p k : ℕ}

section Labels

variable {L : Type*} [Field L] [CharP L p] [Fact p.Prime]

/-- Multiplicities of the reduced labels. -/
theorem reduced_labels (hk : p = 2*k+1) (hl : n+1 < p) (hu : p ≤ 2*n)
    {α : Type*} [Fintype α] (r : α → L)
    (h : Q L n = ∏ i, (X - C (r i))) :
    (univ.filter fun i => 0 = r i).card = n-k ∧
      ∀ i j, r i ≠ 0 → r i = r j → i = j := by
  have hp : p.Prime := Fact.out
  have hc : (c k : L) ≠ 0 := by
    intro he
    have hd := (CharP.cast_eq_zero_iff L p (c k)).mp he
    have hv := hp.factorization_pos_of_dvd (c_pos k).ne' hd
    rw [valuation hp (by omega), if_pos (by omega)] at hv
    omega
  have h0 : (0 : L) ∉ (Q L k).roots := by
    rw [mem_roots (Q_monic k).1.ne_zero, IsRoot, ← coeff_zero_eq_eval_zero]
    simpa using (show (Q L k).coeff (k-k) ≠ 0 by rw [coeff_Q le_rfl]; exact hc)
  have hroots : univ.val.map r = (n-k) • ({0} : Multiset L) + (Q L k).roots := by
    have he : (Q L n).roots = univ.val.map r := by
      rw [h, ← roots_multiset_prod_X_sub_C (univ.val.map r), Multiset.map_map]
      rfl
    rw [← he, reduction hk (by omega) hl, roots_mul
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) (Q_monic _).1.ne_zero), roots_X_pow]
  have count (x : L) :
      (univ.filter fun i => x = r i).card =
        (if 0 = x then n-k else 0) + (Q L k).roots.count x := by
    change (Multiset.filter (fun i => x = r i) univ.val).card = _
    rw [← Multiset.count_map r univ.val x, hroots, Multiset.count_add, Multiset.nsmul_singleton,
      Multiset.count_replicate]
  constructor
  · rw [count, if_pos rfl, Multiset.count_eq_zero_of_notMem h0, add_zero]
  · intro i j hi hij
    have ht : (univ.filter fun z => r i = r z).card ≤ 1 := by
      rw [count, if_neg hi.symm, zero_add]
      exact Multiset.nodup_iff_count_le_one.mp (nodup_roots (reduced_separable hk)) _
    exact card_le_one.mp ht i (by simp) j (by simp [hij])

theorem cycle_from_labels {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → L) (σ : Perm α) (hl : 2 ≤ k)
    (hc : (univ.filter fun i => 0 = r i).card = k)
    (hi : ∀ i j, r i ≠ 0 → r i = r j → i = j)
    (hr : ∀ i, r (σ i) = r i)
    (ho : ∀ i j, r i = 0 → r j = 0 → σ.SameCycle i j) :
    σ.IsCycle ∧ σ.support.card = k := by
  let S := univ.filter fun i => 0 = r i
  have he (i : α) : σ i ≠ i ↔ r i = 0 := by
    constructor
    · intro hn
      by_contra h
      exact hn (hi _ _ h (hr i).symm).symm
    · intro h hfix
      have hu : S.card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        have ha' := (ho i a h (mem_filter.mp ha).2.symm).eq_of_left hfix
        have hb' := (ho i b h (mem_filter.mp hb).2.symm).eq_of_left hfix
        exact ha'.symm.trans hb'
      change S.card = k at hc
      omega
  have hs : σ.support = S := by
    ext i
    simp [S, he, eq_comm]
  change S.card = k at hc
  obtain ⟨i,him⟩ := card_pos.mp (by omega : 0 < S.card)
  have hz := (mem_filter.mp him).2.symm
  exact ⟨⟨i,(he i).mpr hz,fun {j} hj => ho _ _ hz ((he j).mp hj)⟩, by rw [hs,hc]⟩

end Labels

section Integral
variable [Algebra F K]

def whole (i : (Q F n).rootSet K) : 𝓞 K := by
  refine ⟨i.val, Q ℤ n, (Q_monic n).1, ?_⟩
  have h := (mem_rootSet.mp i.property).2
  rw [← eval_map_algebraMap, map_Q] at h
  rwa [eval₂_eq_eval_map, map_Q]

omit [NumberField K] in
theorem whole_factor (hs : (Q F n).Separable)
    (hK : ((Q F n).map (algebraMap F K)).Splits) :
    Q (𝓞 K) n = ∏ i : (Q F n).rootSet K, (X - C (whole i)) := by
  apply Polynomial.map_injective (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
  rw [map_Q, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  let s : (Q F n).rootSet K → K := Subtype.val
  change Q K n = ∏ i, (X - C (s i))
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C s univ) (Q_monic n).1
  · refine Finset.prod_dvd_of_coprime
      (fun _ _ _ _ h => pairwise_coprime_X_sub_C (show Function.Injective s from
        Subtype.val_injective) h) ?_
    intro i _
    apply dvd_iff_isRoot.mpr
    have h := (mem_rootSet.mp i.property).2
    rwa [← eval_map_algebraMap, map_Q] at h
  · rw [(Q_monic n).2, natDegree_finsetProd_X_sub_C_eq_card, card_univ,
      card_rootSet_eq_natDegree hs hK, (Q_monic n).2]

omit [NumberField K] in
theorem whole_product (hs : (Q F n).Separable)
    (hK : ((Q F n).map (algebraMap F K)).Splits) :
    (∏ i : (Q F n).rootSet K, -whole i) = (c n : 𝓞 K) := by
  have h := congrArg (Polynomial.eval 0) (whole_factor hs hK)
  have hc : (Q (𝓞 K) n).coeff 0 = (c n : 𝓞 K) := by
    simpa using coeff_Q (R := 𝓞 K) (n := n) le_rfl
  simpa only [← coeff_zero_eq_eval_zero (Q (𝓞 K) n), hc, eval_prod,
    eval_sub, eval_X, eval_C, zero_sub] using h.symm
end Integral

section Valuation

variable [NumberField F] [Algebra F K] [IsGalois F K]
  (P : HeightOneSpectrum (𝓞 K))

theorem fixed_order (hG : (Nat.card Gal(K/F) : 𝓞 K) ∉ P.asIdeal)
    (σ : P.asIdeal.inertia Gal(K/F)) {a : 𝓞 K} (ha : a ≠ 0) (hm : a ∈ P.asIdeal)
    (hf : (σ : Gal(K/F)) (a : K) = a) :
    (orderOf σ : ℤ) ≤ (orderOfValuation (P.valuation K)).val (a : K) := by
  have hz := zpow_val_eq_one P hG σ (RingOfIntegers.coe_ne_zero_iff.mpr ha) hf
  rw [← orderOf_dvd_iff_zpow_eq_one] at hz
  apply Int.le_of_dvd _ hz
  have hx := (log_lt_log (P.intValuation_ne_zero a ha) one_ne_zero).mpr
    ((P.intValuation_lt_one_iff_mem a).mpr hm)
  rw [log_one] at hx
  change 0 < -(P.valuation K (algebraMap (𝓞 K) K a)).log
  rwa [P.valuation_of_algebraMap, neg_pos]

/-- Two disjoint invariant sets each containing a root above zero
would force the valuation of the product to be at least twice its value. -/
theorem single_orbit (hG : (Nat.card Gal(K/F) : 𝓞 K) ∉ P.asIdeal)
    (σ : P.asIdeal.inertia Gal(K/F)) {α : Type*} [Fintype α]
    (δ : Perm α) (u : α → 𝓞 K) (hδ : ∀ i, (σ : Gal(K/F)) (u i : K) = u (δ i))
    (hprod : ∏ i, -u i ≠ 0)
    (hval : (orderOfValuation (P.valuation K)).val ((∏ i, -u i : 𝓞 K) : K)
      = (orderOf σ : ℤ)) :
    ∀ i j, u i ∈ P.asIdeal → u j ∈ P.asIdeal → δ.SameCycle i j := by
  intro i j hi hj
  by_contra h
  let s := univ.filter (δ.SameCycle i)
  let z := fun t : Finset α => ∏ a ∈ t, -u a
  have hz : z s * z sᶜ = ∏ i, -u i := prod_mul_prod_compl _ _
  have hne := hz.symm ▸ hprod
  have bound (t : Finset α) (ht : ∀ a, a ∈ t ↔ δ a ∈ t) (hnt : z t ≠ 0)
      (a : α) (ha : a ∈ t) (hzr : u a ∈ P.asIdeal) :
      (orderOf σ : ℤ) ≤ (orderOfValuation (P.valuation K)).val (z t : K) := by
    apply fixed_order P hG σ hnt
    · apply Ideal.Quotient.eq_zero_iff_mem.mp
      unfold z
      rw [map_prod]
      exact prod_eq_zero ha (by rw [map_neg,Ideal.Quotient.eq_zero_iff_mem.mpr hzr,neg_zero])
    · unfold z
      change (σ : Gal(K/F)) (algebraMap (𝓞 K) K (∏ a ∈ t, -u a)) =
        algebraMap (𝓞 K) K (∏ a ∈ t, -u a)
      simp only [map_prod, map_neg]
      exact prod_equiv δ ht (fun a _ => congrArg Neg.neg (hδ a))
  have hs : ∀ a, a ∈ s ↔ δ a ∈ s := by
    intro a
    simp [s, sameCycle_apply_right]
  have h1 := bound s hs (left_ne_zero_of_mul hne) i (by simp [s, SameCycle.refl]) hi
  have h2 := bound sᶜ (by intro a; simp only [mem_compl, hs a])
    (right_ne_zero_of_mul hne) j (by simp [s,h]) hj
  change (orderOfValuation (P.valuation K)).val
    (algebraMap (𝓞 K) K (∏ i, -u i)) = _ at hval
  rw [← hz, map_mul, DiscreteOrder.mul _
    (RingOfIntegers.coe_ne_zero_iff.mpr (left_ne_zero_of_mul hne))
    (RingOfIntegers.coe_ne_zero_iff.mpr (right_ne_zero_of_mul hne))] at hval
  change (orderOfValuation (P.valuation K)).val (z s : K) +
    (orderOfValuation (P.valuation K)).val (z sᶜ : K) = (orderOf σ : ℤ) at hval
  have := orderOf_pos σ
  omega

end Valuation

theorem val_c (P : HeightOneSpectrum (𝓞 K)) (hp : p.Prime)
    (hP : ∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m) (hl : n+1 < p) (hu : p ≤ 2*n) :
    (orderOfValuation (P.valuation K)).val (c n : K) =
      (orderOfValuation (P.valuation K)).val (p : K) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := scaled_order K P hp hP (c n : ℚ) (Nat.cast_ne_zero.mpr (c_pos n).ne')
  rw [Rat.cast_natCast, padicValRat.of_nat, ← Nat.factorization_def _ hp,
    valuation hp hl, if_neg (not_lt.mpr hu)] at h
  simpa using h

/-- One actual inertia cycle over an arbitrary number field unramified at p. -/
theorem image_cycle (F : Type*) [Field F] [NumberField F] {p n : ℕ} (hp : p.Prime)
    (hl : n+1 < p) (hu : p ≤ 2*n) (hd : 2 ≤ n - (p-1)/2)
    (hs : (Q F n).Separable)
    (hr : ∀ P : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ P.asIdeal ^ 2) :
    ∃ δ ∈ Central.image (Q F n), δ.IsCycle ∧ δ.support.card = n - (p-1)/2 := by
  let K := (Q F n).SplittingField
  have : NumberField K := NumberField.of_module_finite F K
  have : Normal F K := SplittingField.instNormal (Q F n)
  have : IsGalois F K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let hK : Fact (((Q F n).map (algebraMap F K)).Splits) := ⟨SplittingField.splits (Q F n)⟩
  have ht : ¬ p ∣ Nat.card Gal(K/F) := by
    intro hdiv
    have hdvd : Nat.card Gal(K/F) ∣ Nat.card (Perm ((Q F n).rootSet K)) :=
      Subgroup.card_dvd_of_injective _ (Gal.galActionHom_injective (Q F n) K)
    rw [Nat.card_perm] at hdvd
    have hp' := hp.dvd_factorial.mp (hdiv.trans hdvd)
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hs hK.out, (Q_monic n).2] at hp'
    omega
  obtain ⟨P,hP⟩ := prime_above K hp
  have ht' := (hP (Nat.card Gal(K/F))).not.mpr ht
  obtain ⟨σ,hσ⟩ := exists_generator P hp ((hP p).mpr (dvd_refl p)) hr ht'
  let τ := Gal.restrict (Q F n) K (σ : Gal(K/F))
  let δ := Gal.galActionHom (Q F n) K τ
  let u : (Q F n).rootSet K → 𝓞 K := whole
  have hδ (i : (Q F n).rootSet K) : (σ : Gal(K/F)) (u i : K) = u (δ i) :=
    (Gal.galActionHom_restrict (Q F n) K (σ : Gal(K/F)) i).symm
  have hπ : ∏ i, -u i = (c n : 𝓞 K) := whole_product hs hK.out
  have hn : ∏ i, -u i ≠ 0 := hπ.symm ▸ Nat.cast_ne_zero.mpr (c_pos n).ne'
  have hv : (orderOfValuation (P.valuation K)).val ((∏ i, -u i : 𝓞 K) : K)
      = (orderOf σ : ℤ) := by
    rw [hπ]
    change (orderOfValuation (P.valuation K)).val (algebraMap (𝓞 K) K (c n)) = _
    rw [map_natCast, val_c P hp hP hl hu, hσ]
  have ho := single_orbit P ht' σ δ u hδ hn hv
  let L := 𝓞 K ⧸ P.asIdeal
  let _ := Ideal.Quotient.field P.asIdeal
  let ρ : 𝓞 K →+* L := Ideal.Quotient.mk P.asIdeal
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := (charP_iff _ _).mpr (by
    intro m
    rw [← map_natCast ρ, Ideal.Quotient.eq_zero_iff_mem]
    exact hP m)
  let r := fun i => ρ (u i)
  have hfac : Q L n = ∏ i, (X - C (r i)) := by
    rw [← map_Q ρ, whole_factor hs hK.out, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, r, u]
  have he : p = 2*((p-1)/2)+1 := by have := hp.eq_two_or_odd; omega
  obtain ⟨hc,hi⟩ := reduced_labels he hl hu r hfac
  refine ⟨δ,⟨τ,rfl⟩,cycle_from_labels r δ hd hc hi ?_ ?_⟩
  · intro i
    have he : u (δ i) = (σ : Gal(K/F)) • u i := RingOfIntegers.coe_injective (hδ i).symm
    exact Ideal.Quotient.eq.mpr (by rw [he]; exact σ.property _)
  · intro i j hi hj
    exact ho i j (Ideal.Quotient.eq_zero_iff_mem.mp hi) (Ideal.Quotient.eq_zero_iff_mem.mp hj)

/-- All rational primes are unramified over ℚ. -/
theorem unramified_rat (n : ℕ) : UnramifiedAbove ℚ n := by
  intro p hp _ J hm
  have h₀ : (p : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq : Prime (p : 𝓞 ℚ) := by
    rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv, map_natCast]
    exact Nat.prime_iff_prime_int.mp hp
  have hmax := ((Ideal.span_singleton_prime h₀).mpr hq).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp h₀)
  have he : Ideal.span {(p : 𝓞 ℚ)} = J.asIdeal := hmax.eq_of_le J.isPrime.ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.pow_le_self (by decide : 2 ≠ 0) hm)))
  rw [← he, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
  have ht := map_dvd Rat.ringOfIntegersEquiv hm
  rw [map_pow, map_natCast, ← Nat.cast_pow, Int.natCast_dvd_natCast] at ht
  exact (not_le_of_gt (by nlinarith [hp.two_le] : p < p^2)) (Nat.le_of_dvd hp.pos ht)

theorem image_cycle_rat {p n : ℕ} (hp : p.Prime)
    (hl : n+1 < p) (hu : p ≤ 2*n) (hd : 2 ≤ n - (p-1)/2)
    (hs : (Q ℚ n).Separable) :
    ∃ δ ∈ Central.image (Q ℚ n), δ.IsCycle ∧ δ.support.card = n - (p-1)/2 :=
  image_cycle ℚ hp hl hu hd hs (unramified_rat n p hp (by omega))

end
end TaylorGalois.Catalan

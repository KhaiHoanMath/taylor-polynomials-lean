import TaylorGalois.CentralReduction
import TaylorGalois.InertiaAll
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Full cycles and prime reductions of the central-binomial reciprocal

For a squarefree reduction in degree at least two, irreducibility is equivalent to
a Frobenius permutation with cycle type `{n}`. The converse uses an irreducible
factor of degree `d`. Its roots lie in the field with `p^d` elements, so a full
cycle must have length dividing `d`.

The density statements below isolate the analytic Chebotarev input as an explicit
hypothesis. All finite-field and permutation counts are unconditional.
-/

open Polynomial Equiv.Perm NumberField

namespace TaylorGalois.Central
open Binomial

/-- A full cycle of Frobenius is equivalent to irreducibility in degree at least two. -/
theorem irreducible_iff_frob_cycle {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [Algebra (ZMod p) k] [Finite k] {α : Type*} [Fintype α] [DecidableEq α]
    {f : (ZMod p)[X]} {σ : Equiv.Perm α} {r : α → k}
    (hn : 2 ≤ n) (hc : Fintype.card α = n) (hd : f.natDegree = n)
    (hsep : f.Separable)
    (hfac : f.map (algebraMap (ZMod p) k) = ∏ i, (X - C (r i)))
    (hf : ∀ i, r (σ i) = r i ^ p) :
    Irreducible f ↔ σ.cycleType = {n} := by
  constructor
  · intro hi
    have ht := frob_transitive hsep hfac hf hi
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hm (x : α) : σ x ≠ x := by
      intro hx
      obtain ⟨y,hy⟩ := exists_ne x
      obtain ⟨m,hm⟩ := ht x y
      exact hy (hm.symm.trans (Function.IsFixedPt.perm_pow hx m))
    obtain ⟨a⟩ := Nontrivial.to_nonempty (α := α)
    have hcycle : σ.IsCycle := by
      refine ⟨a, hm a, ?_⟩
      intro y _
      obtain ⟨m,hm⟩ := ht a y
      exact ⟨(m : ℤ), by rw [zpow_natCast, hm]⟩
    have hs : σ.support = Finset.univ := by ext x; simp [hm]
    rw [hcycle.cycleType, hs, Finset.card_univ, hc]
  · intro h
    have hcy : σ.IsCycle := card_cycleType_eq_one.mp (by rw [h, Multiset.card_singleton])
    have hsz : σ.support.card = n := by rw [← sum_cycleType, h, Multiset.sum_singleton]
    have hs : σ.support = Finset.univ := Finset.eq_univ_of_card _ (hsz.trans hc.symm)
    obtain ⟨g, hg, hgf⟩ := WfDvdMonoid.exists_irreducible_factor
      (not_isUnit_of_natDegree_pos f (by omega)) hsep.ne_zero
    have hdvd : g ∣ X^(p^g.natDegree) - X := by
      simpa only [Nat.card_zmod] using
        hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl g.natDegree)
    have hm := hg.natDegree_pos.trans_le (natDegree_le_fixed_frob hsep hfac hf hgf hdvd)
    obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp hm
    have hx' : σ x ≠ x := mem_support.mp (by rw [hs]; exact Finset.mem_univ x)
    have ho := orderOf_dvd_of_pow_eq_one ((hcy.pow_eq_one_iff' hx').mpr hx)
    rw [hcy.orderOf, hsz] at ho
    exact (associated_of_dvd_of_natDegree_le hgf hsep.ne_zero
      (hd.trans_le (Nat.le_of_dvd hg.natDegree_pos ho))).irreducible hg

open Filter Topology
open scoped Classical

/-- Resultants of monic polynomials commute with reduction even if the derivative
loses degree, because the leading coefficient of the first polynomial is one. -/
private theorem monic_resultant_map {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f : R[X]} (hf : f.Monic) (g : R[X]) :
    resultant (f.map φ) (g.map φ) = φ (resultant f g) := by
  rw [← resultant_map_map, ← hf.natDegree_map φ]
  have hg : (g.map φ).natDegree ≤ g.natDegree := natDegree_map_le
  conv_rhs => rw [← Nat.add_sub_of_le hg, resultant_add_right_deg _ _ _ _ _ le_rfl]
  rw [(hf.map φ).coeff_natDegree, one_pow, one_mul]

/-- Only finitely many primes can give repeated roots. -/
theorem eventually_separable_reciprocal {n : ℕ} (hn : 1 ≤ n) :
    ∀ᶠ p : ℕ in atTop, p.Prime → (residuePoly p n).Separable := by
  let f := centralReciprocal ℤ n
  have hm : f.Monic := (centralReciprocal_monic ℤ n).1
  have hs : (f.map (algebraMap ℤ ℚ)).Separable := by
    unfold f
    rw [map_centralReciprocal]
    exact (reciprocal_irreducible hn).separable
  let d := resultant f (derivative f)
  have hd : d ≠ 0 := by
    have h := resultant_ne_zero _ _ ((separable_def _).mp hs)
    rw [derivative_map, monic_resultant_map _ hm] at h
    exact fun he => h (by change algebraMap ℤ ℚ d = 0; rw [he, map_zero])
  filter_upwards [eventually_gt_atTop d.natAbs] with p hp hpr
  have : Fact p.Prime := ⟨hpr⟩
  change (centralReciprocal (ZMod p) n).Separable
  rw [← map_centralReciprocal (algebraMap ℤ (ZMod p)), separable_def,
    ← isUnit_resultant_iff_isCoprime (hm.map _), derivative_map, monic_resultant_map _ hm,
    isUnit_iff_ne_zero]
  change (d : ZMod p) ≠ 0
  rw [Ne, CharP.intCast_eq_zero_iff (ZMod p) p, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hd) hp

/-- A relative natural density among rational primes. -/
def RelativePrimeDensity (P : ℕ → Prop) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (((Nat.primesLE N).filter P).card : ℝ) / Nat.primeCounting N)
    atTop (𝓝 δ)

/-- Arithmetic Frobenius at some prime of `K` over the rational prime `p`. -/
def HasArithmeticFrobenius (K : Type) [Field K] [NumberField K]
    (S : Gal(K/ℚ) → Prop) (p : ℕ) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p)
    (ρ : 𝓞 K →+* k) (σ : Gal(K/ℚ)), S σ ∧ ∀ x : 𝓞 K, ρ (σ • x) = (ρ x) ^ p

/-- The classical natural-density Chebotarev assertion. Allowing ramified primes
in the Frobenius predicate affects only finitely many terms. -/
def NaturalChebotarev : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (S : Gal(K/ℚ) → Prop),
    (∀ σ τ, S (τ * σ * τ⁻¹) ↔ S σ) →
    RelativePrimeDensity (HasArithmeticFrobenius K S)
      ((Nat.card {σ // S σ} : ℝ) / Nat.card Gal(K/ℚ))

/-- In a symmetric action of degree `n ≥ 2` the fraction of full cycles is `1/n`. -/
theorem full_cycle_proportion {α G : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 2 ≤ n) (hc : Fintype.card α = n)
    (φ : G → Equiv.Perm α) (hφ : Function.Bijective φ) :
    (Nat.card {g // (φ g).cycleType = {n}} : ℝ) / Nat.card G = 1 / (n : ℝ) := by
  let e := Equiv.ofBijective φ hφ
  have he := Nat.card_congr (e.subtypeEquiv
    (p := fun g => (φ g).cycleType = {n})
    (q := fun τ => τ.cycleType = {n}) (fun _ => Iff.rfl))
  rw [he, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_of_cycleType_singleton hn hc.ge, hc, Nat.choose_self, mul_one,
    Nat.card_eq_fintype_card, Fintype.card_perm, hc, ← Nat.mul_factorial_pred (show n ≠ 0 by omega),
    Nat.cast_mul]
  have hfac : (0 : ℝ) < (n-1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  field_simp


/-- At every good prime, an arithmetic Frobenius realizes a full cycle if and only
if the monic reciprocal is irreducible. This holds in any finite Galois splitting
extension, independently of the density theorem. -/
theorem irreducible_iff_arithmetic_full_cycle
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    [hs : Fact (((central ℚ n).map (algebraMap ℚ K)).Splits)]
    (hsep : (residuePoly p n).Separable) :
    Irreducible (residuePoly p n) ↔ HasArithmeticFrobenius K
      (fun σ => (Gal.galActionHom (central ℚ n) K
        (Gal.restrict (central ℚ n) K σ)).cycleType = {n}) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : Fintype.card ((central ℚ n).rootSet K) = n :=
    (card_rootSet_eq_natDegree (K := K) (separable_central ℚ n) hs.out).trans
      (natDegree_central ℚ n)
  have hf (k : Type) [Field k] [Finite k] [CharP k p]
      (ρ : 𝓞 K →+* k) (σ : Gal(K/ℚ))
      (hσ : ∀ x : 𝓞 K, ρ (σ • x) = ρ x ^ p) :
      Irreducible (residuePoly p n) ↔ (Gal.galActionHom (central ℚ n) K
        (Gal.restrict (central ℚ n) K σ)).cycleType = {n} := by
    let : Algebra (ZMod p) k := ZMod.algebra k p
    let r : (central ℚ n).rootSet K → k := fun i => ρ (invRoot n i)
    refine irreducible_iff_frob_cycle (r := r) hn hc
      (centralReciprocal_monic (ZMod p) n).2 hsep ?_ ?_
    · rw [residuePoly, map_centralReciprocal]
      exact frobProduct n hs.out ρ
    · intro i
      unfold r
      rw [← hσ]
      congr 1
      apply Subtype.ext
      change _⁻¹ = σ (i.val⁻¹)
      rw [map_inv₀]
      exact congrArg Inv.inv (Gal.galActionHom_restrict (central ℚ n) K σ i)
  constructor
  · intro hi
    obtain ⟨k, hk, hfin, hchar, ρ, σ, hσ⟩ := exists_arithFrob K hp
    exact ⟨k, hk, hfin, hchar, ρ, σ, (hf k ρ σ hσ).mp hi, hσ⟩
  · rintro ⟨k, hk, hfin, hchar, ρ, σ, hc', hσ⟩
    exact (hf k ρ σ hσ).mpr hc'

/-- Finite modifications of the set of primes preserve relative natural density. -/
theorem RelativePrimeDensity.congr {P Q : ℕ → Prop} {δ : ℝ}
    (h : RelativePrimeDensity P δ)
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → (P p ↔ Q p)) : RelativePrimeDensity Q δ := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 he
  have bound (U V : ℕ → Prop) (hUV : ∀ p ≥ B, p.Prime → U p → V p) (N : ℕ) :
      (((Nat.primesLE N).filter U).card : ℝ) / Nat.primeCounting N ≤
        (((Nat.primesLE N).filter V).card : ℝ) / Nat.primeCounting N +
        (B : ℝ) / Nat.primeCounting N := by
    have hs : (Nat.primesLE N).filter U ⊆ (Nat.primesLE N).filter V ∪ Finset.range B := by
      intro p hp
      obtain ⟨hm, hu⟩ := Finset.mem_filter.mp hp
      by_cases hpb : B ≤ p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hm, hUV p hpb (Nat.mem_primesLE.mp hm).2 hu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr (lt_of_not_ge hpb))
    have hk := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at hk
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  have hb : Tendsto (fun N : ℕ => (B : ℝ) / Nat.primeCounting N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting)
  unfold RelativePrimeDensity at *
  have hl := h.sub hb
  have hu := h.add hb
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
  · exact fun N => sub_le_iff_le_add.mpr (bound P Q (fun p hp hpr => (hB p hp hpr).mp) N)
  · exact fun N => bound Q P (fun p hp hpr => (hB p hp hpr).mpr) N

/-- Positive relative density yields arbitrarily large prime witnesses. -/
theorem RelativePrimeDensity.unbounded {P : ℕ → Prop} {δ : ℝ}
    (h : RelativePrimeDensity P δ) (hδ : 0 < δ) (B : ℕ) : ∃ p ≥ B, p.Prime ∧ P p := by
  by_contra! hn
  have hz : RelativePrimeDensity (fun _ => False) δ := h.congr (by
    filter_upwards [eventually_ge_atTop B] with p hp hpr
    exact iff_false_intro (hn p hp hpr))
  have h0 : RelativePrimeDensity (fun _ => False) 0 := by
    unfold RelativePrimeDensity
    simp only [Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  exact hδ.ne' (tendsto_nhds_unique hz h0)

/-- Degree one is irreducible at every prime. -/
theorem degree_one_density :
    RelativePrimeDensity (fun p => Irreducible (residuePoly p 1)) 1 := by
  unfold RelativePrimeDensity
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with N hN
  have he : (Nat.primesLE N).filter (fun p => Irreducible (residuePoly p 1)) =
      Nat.primesLE N := by
    refine Finset.filter_true_of_mem ?_
    intro p hp
    have : Fact p.Prime := ⟨(Nat.mem_primesLE.mp hp).2⟩
    obtain ⟨hm, hd⟩ := centralReciprocal_monic (ZMod p) 1
    apply irreducible_of_degree_eq_one
    rw [residuePoly, degree_eq_natDegree hm.ne_zero, hd]
    rfl
  rw [he, Nat.primesLE_card_eq_primeCounting, div_self (Nat.cast_ne_zero.mpr hN.ne')]

/-- Conditional only on natural-density Chebotarev and the full symmetric image,
the proportion of primes giving an irreducible reciprocal is `1/n`. -/
theorem reduction_density_of_chebotarev (hCheb : NaturalChebotarev)
    {n : ℕ} (hn : 1 ≤ n) (hG : image (central ℚ n) = ⊤) :
    RelativePrimeDensity (fun p => Irreducible (residuePoly p n)) (1 / (n : ℝ)) := by
  rcases hn.eq_or_lt with rfl | hn
  · simpa using degree_one_density
  let f := central ℚ n
  let K := f.SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal f
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits f⟩
  let φ := (Gal.galActionHom f K).comp (Gal.restrict f K)
  have hres : Function.Surjective (Gal.restrict f K) := Gal.restrict_surjective f K
  have hres' : Function.Injective (Gal.restrict f K) :=
    Finite.injective_iff_surjective.mpr hres
  have hb : Function.Bijective φ :=
    ⟨(Gal.galActionHom_injective f K).comp hres',
      (show Function.Surjective (Gal.galActionHom f K) from
        MonoidHom.range_eq_top.mp hG).comp hres⟩
  have hc : Fintype.card (f.rootSet K) = n :=
    (card_rootSet_eq_natDegree (K := K) (separable_central ℚ n)
      (SplittingField.splits f)).trans (natDegree_central ℚ n)
  have hd := hCheb K (fun σ => (φ σ).cycleType = {n}) (by
    intro σ τ
    rw [map_mul, map_mul, map_inv, cycleType_conj])
  rw [full_cycle_proportion hn hc φ hb] at hd
  refine hd.congr ?_
  filter_upwards [eventually_separable_reciprocal hn.le] with p hs hp
  exact (irreducible_iff_arithmetic_full_cycle K hn hp (hs hp)).symm

/-- The reduction assertions of Theorem D follow from the Galois classification
and natural-density Chebotarev. The exceptional implication alone is unconditional
and proved separately in `no_irreducible_reduction`. -/
theorem reductions_of_chebotarev (hCheb : NaturalChebotarev)
    {n : ℕ} (hn : 1 ≤ n) :
    ((∃ p : ℕ, p.Prime ∧ Irreducible (centralReciprocal (ZMod p) n)) ↔ ¬ Exceptional n) ∧
    (¬ Exceptional n → RelativePrimeDensity
      (fun p => Irreducible (centralReciprocal (ZMod p) n)) (1 / (n : ℝ))) := by
  have hd := fun he => reduction_density_of_chebotarev hCheb hn ((exact_all hn).2 he)
  refine ⟨⟨?_, ?_⟩, hd⟩
  · rintro ⟨p, hp, hi⟩ he
    exact no_irreducible_reduction he hp hi
  · intro he
    obtain ⟨p, _, hp⟩ := (hd he).unbounded (by positivity) 0
    exact ⟨p, hp⟩

end TaylorGalois.Central

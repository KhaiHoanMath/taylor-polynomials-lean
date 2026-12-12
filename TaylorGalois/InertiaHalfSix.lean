import TaylorGalois.InertiaHalfShift
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Extension

/-!
# The sextic unweighted section

After rescaling the roots by 18480, the section has a monic integral
model. The rescaling is one modulo 17, where the polynomial factors into
a linear, an irreducible cubic and an irreducible quadratic factor.
-/

open Polynomial NumberField Finset
open scoped Classical

namespace TaylorGalois.Reciprocal.Half
open Central Inertia

noncomputable section
namespace Sextic

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def L : (ZMod 17)[X] := X + 4
private def B : (ZMod 17)[X] := X^2 + 12*X + 8
private def T : (ZMod 17)[X] := X^3 + 13*X^2 + 2

private theorem degL : L.natDegree = 1 := by unfold L; compute_degree!
private theorem degB : B.natDegree = 2 := by unfold B; compute_degree!
private theorem degT : T.natDegree = 3 := by unfold T; compute_degree!

private theorem lin : Irreducible L := by
  apply irreducible_of_degree_eq_one
  unfold L
  compute_degree!

private theorem quad : Irreducible B := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [degB]; decide)
  have h : ∀ x : ZMod 17, x^2 + 12*x + 8 ≠ 0 := by decide +kernel
  simpa [B,IsRoot] using h

private theorem cubic : Irreducible T := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [degT]; decide)
  have h : ∀ x : ZMod 17, x^3 + 13*x^2 + 2 ≠ 0 := by decide +kernel
  simpa [T,IsRoot] using h

private theorem copr {f g : (ZMod 17)[X]} (hf : Irreducible f) (hg : Irreducible g)
    (hd : f.natDegree < g.natDegree) : IsCoprime f g :=
  ((hg.isCoprime_or_dvd f).resolve_right fun h => hd.not_ge (natDegree_le_of_dvd h hf.ne_zero)).symm

private theorem sep : ((L*T)*B).Separable := by
  have hl : L.Separable := PerfectField.separable_of_irreducible lin
  have ht : T.Separable := PerfectField.separable_of_irreducible cubic
  have hb : B.Separable := PerfectField.separable_of_irreducible quad
  have hc : IsCoprime (L*T) B :=
    IsCoprime.mul_left (copr lin quad (by rw [degL,degB]; decide))
      (copr quad cubic (by rw [degB,degT]; decide)).symm
  exact (hl.mul ht (copr lin cubic (by rw [degL,degT]; decide))).mul hb hc

private theorem fixed : L*T ∣ X^(17^3:ℕ) - X := by
  have h : L*T ∣ X^(Nat.card (ZMod 17) ^ (3:ℕ)) - X :=
    (copr lin cubic (by rw [degL,degT]; decide)).mul_dvd
      (lin.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (by rw [degL]; decide))
      (cubic.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (by rw [degT]))
  rwa [Nat.card_eq_fintype_card,ZMod.card] at h

private theorem moved : ¬ (L*T)*B ∣ X^(17^3:ℕ) - X := by
  intro h
  have hb : B ∣ X^(Nat.card (ZMod 17) ^ (3:ℕ)) - X := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    exact (dvd_mul_left _ _).trans h
  have hh := quad.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hb
  rw [degB] at hh
  exact (by decide : ¬ (2:ℕ) ∣ 3) hh

private def model (R : Type*) [CommRing R] : R[X] :=
  X^6 + (21840*X^5 + 493292800*X^4 + 11720636928000*X^3 +
    303236318601216000*X^2 + 9339678612917452800000*X + 517791782300143583232000000)

private theorem map_model {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (model R).map φ = model S := by simp [model]

private theorem model_monic (R : Type*) [CommRing R] [Nontrivial R] :
    (model R).Monic ∧ (model R).natDegree = 6 := by
  unfold model
  constructor
  · apply monic_X_pow_add
    compute_degree!
  compute_degree!

private theorem model_17 : model (ZMod 17) = (L*T)*B := by
  have h : (17 : (ZMod 17)[X]) = 0 := by
    simpa only [C_ofNat, map_zero] using
      congrArg (C : ZMod 17 →+* (ZMod 17)[X]) (show (17 : ZMod 17) = 0 by decide)
  unfold model L T B
  linear_combination (1283*X^5 + 29017208*X^4 + 689449231014*X^3 +
    17837430505953856*X^2 + 549392859583379576464*X + 30458340135302563719529408)*h

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 600000 in
private theorem root (i : (H 6).rootSet K) : (model K).eval (18480 * i.val) = 0 := by
  have h := (mem_rootSet.mp i.property).2
  change aeval i.val (row 1 2 6 (fun _ => 1)) = 0 at h
  rw [← half_eq_row] at h
  simp only [sum_range_succ, sum_range_zero, map_add, map_zero, aeval_monomial, map_div₀,
    map_one, map_mul, map_ofNat, map_natCast] at h
  norm_num at h
  simp [model]
  linear_combination 517791782300143583232000000 * h

private def scaledRoot (i : (H 6).rootSet K) : 𝓞 K :=
  ⟨18480 * i.val, model ℤ, (model_monic ℤ).1, by rw [eval₂_eq_eval_map, map_model]; exact root i⟩

private theorem integral_factor (hs : ((H 6).map (algebraMap ℚ K)).Splits) :
    model (𝓞 K) = ∏ i : (H 6).rootSet K, (X - C (scaledRoot i)) := by
  apply Polynomial.map_injective (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
  rw [map_model,Polynomial.map_prod]
  simp only [Polynomial.map_sub,map_X,map_C]
  let s : (H 6).rootSet K → K := fun i => 18480 * i.val
  change model K = ∏ i, (X - C (s i))
  have hinj : Function.Injective s := fun _ _ h => Subtype.ext
    (mul_left_cancel₀ (show (18480:K) ≠ 0 by norm_num) h)
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C s univ) (model_monic K).1
  · refine Finset.prod_dvd_of_coprime (fun _ _ _ _ h => pairwise_coprime_X_sub_C hinj h) ?_
    intro i _
    exact dvd_iff_isRoot.mpr (root i)
  · rw [(model_monic K).2, natDegree_finsetProd_X_sub_C_eq_card, card_univ,
      card_rootSet_eq_natDegree (H_irreducible (n:=6) (by decide)).separable hs, degree]

set_option maxHeartbeats 600000 in
private theorem frobenius (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [hs : Fact (((H 6).map (algebraMap ℚ K)).Splits)] :
    ∃ τ ∈ (Gal.galActionHom (H 6) K).range,
      4 ≤ {i | (τ ^ 3) i = i}.ncard ∧ τ ^ 3 ≠ 1 := by
  obtain ⟨k, hk, hfin, hc, ρ, σ, hσ⟩ := exists_arithFrob K (by decide : Nat.Prime 17)
  let : Algebra (ZMod 17) k := ZMod.algebra k 17
  let r : (H 6).rootSet K → k := fun i => ρ (scaledRoot i)
  let u := Gal.restrict (H 6) K σ
  let τ := Gal.galActionHom (H 6) K u
  have hf : ∀ i, r (τ i) = r i ^ 17 := by
    intro i
    change ρ (scaledRoot (τ i)) = ρ (scaledRoot i) ^ 17
    rw [← hσ]
    congr 1
    apply Subtype.ext
    change 18480 * (τ i).val = σ (18480 * i.val)
    rw [map_mul, map_ofNat]
    exact congrArg (fun x : K => 18480 * x) (Gal.galActionHom_restrict (H 6) K σ i)
  have hfac : ((L*T)*B).map (algebraMap (ZMod 17) k) =
      ∏ i : (H 6).rootSet K, (X - C (r i)) := by
    rw [← model_17,map_model, ← map_model ρ, integral_factor hs.out, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, r]
  refine ⟨τ,⟨u,rfl⟩,?_,fun h => moved ((frob_pow_eq_one_iff_dvd sep hfac hf 3).mp h)⟩
  have hh := natDegree_le_fixed_frob sep hfac hf (dvd_mul_right (L*T) B) fixed
  rwa [natDegree_mul lin.ne_zero cubic.ne_zero,degL,degT] at hh

theorem symmetric : image (H 6) = ⊤ := by
  let K := (H 6).SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal (H 6)
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let : Fact (((H 6).map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits (H 6)⟩
  have hi : Irreducible (H 6) := H_irreducible (by decide : 1 ≤ 6)
  have htr := gal_range_pretransitive (E := K) (H 6) hi
  have he : Nat.card ((H 6).rootSet K) = 6 := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree (K := K) hi.separable (SplittingField.splits (H 6))).trans (degree 6)
  have h5 : 5 ∣ Nat.card (image (H 6)) := by
    rw [card_image]
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hw := half_witness (n:=6) (by decide) (p:=11) (by decide) (by decide) (by decide)
    exact (hw.twoEdge (u:=fun _ => 1) (by simp) (by simp)).dvd_gal
  obtain ⟨τ,hτ,hfix,hne⟩ := frobenius K
  exact six_symmetric_of_frobenius (G := (Gal.galActionHom (H 6) K).range)
    he h5 hτ hfix hne

end Sextic
end
end TaylorGalois.Reciprocal.Half

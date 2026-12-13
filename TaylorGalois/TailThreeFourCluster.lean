import TaylorGalois.TailThreeFourReduction
import TaylorGalois.TailCubicCluster

/-!
# The singleton and pair in the dyadic unit cluster
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail.ThreeFour
open NumberField Polynomial Finset IsDedekindDomain Reciprocal MulAction
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
    {u : ℤ} {m : ℕ} {f : ℤ[X]}

theorem root_sub_one_eval (hm : f.Monic) (β : (ThreeTerm.overQ f).rootSet K) :
    ((f.comp (X+1)).map (algebraMap ℤ K)).IsRoot ((β : K)-1) := by
  simpa only [IsRoot, Polynomial.map_comp, eval_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, eval_add, eval_X, eval_one,
    sub_add_cancel, integralRoot_val] using root_label_eval hm β

theorem unit_cluster_counts (hu : Odd u) (hu0 : 0 < u) (hm : Odd m)
    (hmon : f.Monic) (hs : (ThreeTerm.overQ f).Separable)
    (hK : ((ThreeTerm.overQ f).map (algebraMap ℚ K)).Splits)
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (P : HeightOneSpectrum (𝓞 K)) (hP : (2 : 𝓞 K) ∈ P.asIdeal) :
    let v := orderOfValuation (P.valuation K)
    let e := v.val (2 : K)
    let cv := v.val (((f.comp (X+1)).map (algebraMap ℤ K)).coeff 0)
    (univ.filter fun β : (ThreeTerm.overQ f).rootSet K => v.val ((β : K)-1) = cv-e).card = 1 ∧
    (univ.filter fun β : (ThreeTerm.overQ f).rootSet K => 2*v.val ((β : K)-1) = e).card = 2 := by
  intro v e cv
  let g := (f.comp (X+1)).map (algebraMap ℤ K)
  have hedge := cubic_edge_at_two hu hu0 hm hf P hP
  have hz0 (β : (ThreeTerm.overQ f).rootSet K) : (β : K)-1 ≠ 0 :=
    hedge.root_ne (root_sub_one_eval hmon β)
  have hnon (β : (ThreeTerm.overQ f).rootSet K) : 0 ≤ v.val ((β : K)-1) := by
    simpa only [map_sub, map_one, integralRoot_val] using
      order_nonneg_integral P (ThreeTerm.integralRoot hmon β-1)
  have hpos (β : (ThreeTerm.overQ f).rootSet K) :
      0 < v.val ((β : K)-1) ↔ ThreeTerm.integralRoot hmon β-1 ∈ P.asIdeal := by
    constructor
    · intro hp
      by_contra hn
      have he := order_eq_zero_of_not_mem P hn
      simp only [map_sub, map_one, integralRoot_val] at he
      change v.val ((β : K)-1) = 0 at he
      omega
    · intro hp
      simpa only [map_sub, map_one, integralRoot_val] using order_pos_of_mem P hp
        (by intro h; exact hz0 β (by simpa only [map_sub, map_one, map_zero, integralRoot_val]
          using (congrArg (algebraMap (𝓞 K) K) h)))
  have hcount : (univ.filter fun β : (ThreeTerm.overQ f).rootSet K =>
      0 < v.val ((β : K)-1)).card = 3 := by
    simpa only [hpos] using (root_reduction_counts hmon hs hK hf P hP).2
  have hfac : f.map (algebraMap ℤ K) =
      ∏ β : (ThreeTerm.overQ f).rootSet K, (X-C (β : K)) := by
    have h := congrArg (Polynomial.map (algebraMap (𝓞 K) K))
      (ThreeTerm.integral_factor hmon hs hK)
    simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      integralRoot_val] using h
  have heval := congrArg (fun p : K[X] => p.eval 1) hfac
  simp only [eval_prod, eval_sub, eval_X, eval_C] at heval
  have hzero : g.coeff 0 = (f.map (algebraMap ℤ K)).eval 1 := by
    dsimp only [g]
    rw [coeff_zero_eq_eval_zero, Polynomial.map_comp, eval_comp]
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
      eval_add, eval_X, eval_one, zero_add]
  have hsum : ∑ β : (ThreeTerm.overQ f).rootSet K, v.val ((β : K)-1) = cv := by
    calc
      _ = ∑ β : (ThreeTerm.overQ f).rootSet K, v.val (1-(β : K)) := by
        apply sum_congr rfl
        intro β _
        rw [show (1 : K)-β = -((β : K)-1) by ring, v.neg]
      _ = v.val (∏ β : (ThreeTerm.overQ f).rootSet K, (1-(β : K))) :=
        (order_prod v univ _ (fun β _ => by simpa only [sub_ne_zero] using
          (sub_ne_zero.mp (hz0 β)).symm)).symm
      _ = cv := by rw [← heval, ← hzero]
  exact cubic_order_counts _ hedge.pos hedge.constant_lower hnon
    (fun β hβ => hedge.positive_root_order (root_sub_one_eval hmon β) hβ) hcount hsum

theorem inertia_fixed_unit_root (hu : Odd u) (hu0 : 0 < u) (hm : Odd m)
    (hmon : f.Monic) (hs : (ThreeTerm.overQ f).Separable)
    (hK : ((ThreeTerm.overQ f).map (algebraMap ℚ K)).Splits)
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (P : HeightOneSpectrum (𝓞 K)) (hP : (2 : 𝓞 K) ∈ P.asIdeal) :
    ∃ β : (ThreeTerm.overQ f).rootSet K,
      ∀ σ : P.asIdeal.inertia Gal(K/ℚ), σ • β = β := by
  let v := orderOfValuation (P.valuation K)
  let e := v.val (2 : K)
  let c := v.val (((f.comp (X+1)).map (algebraMap ℤ K)).coeff 0)-e
  have hc := (unit_cluster_counts hu hu0 hm hmon hs hK hf P hP).1
  change (univ.filter fun β : (ThreeTerm.overQ f).rootSet K => v.val ((β : K)-1) = c).card = 1 at hc
  obtain ⟨β,hβ⟩ := card_pos.mp (hc.symm ▸ (by decide : 0 < (1 : ℕ)))
  have hβ0 : (β : K)-1 ≠ 0 :=
    (cubic_edge_at_two hu hu0 hm hf P hP).root_ne (root_sub_one_eval hmon β)
  refine ⟨β, fun σ => ?_⟩
  have hv : v.val (((σ • β : (ThreeTerm.overQ f).rootSet K) : K)-1) = v.val ((β : K)-1) := by
    change v.val ((σ : Gal(K/ℚ)) (β : K)-1) = _
    calc
      _ = v.val ((σ : Gal(K/ℚ)) ((β : K)-1)) := by rw [map_sub, map_one]
      _ = _ := Inertia.val_apply P σ hβ0
  exact card_le_one.mp hc.le _ (by simpa only [mem_filter, mem_univ, true_and, hv] using hβ) _ hβ

end TaylorGalois.Tail.ThreeFour

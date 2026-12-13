import TaylorGalois.TailDyadicGeometric
import TaylorGalois.TailPrimePowerOrbits
import TaylorGalois.TailPrimeThreeSurplusCriterion

/-!
# A coprime invariant dyadic fiber for every positive even change index

The root labels on the last positive-slope edge have cardinality one
half the two-power part of the index. This cardinality is a power of
two and is therefore coprime to the long odd inertia orbit.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial Finset IsDedekindDomain Reciprocal MulAction
open scoped Classical Pointwise

variable {K : Type*} [Field K] [NumberField K]

theorem positive_root_label_sub_one_ne {N k n : ℕ} (hk : 0<k) (hn : k≤n)
    (β : (ThreeTerm.overQ (integral N k n).reverse).rootSet K) : (β : K)-1≠0 := by
  intro hz
  have hb : (β : K)=1 := sub_eq_zero.mp hz
  have hr := (mem_rootSet.mp β.property).2
  rw [hb,integral_reverse_map] at hr
  have hr' : (positive N k n).reverse.IsRoot (1 : ℚ) :=
    isRoot_of_aeval_algebraMap_eq_zero (S := K) (by simpa only [map_one] using hr)
  have hp : 0<(positive N k n).reverse.eval 1 := by
    rw [reverse_positive_eval_one N hn]
    have : (0 : ℚ)<k := by exact_mod_cast hk
    positivity
  exact hp.ne' hr'

theorem integral_translated_root_factor {f : ℤ[X]} (hm : f.Monic)
    (hs : (ThreeTerm.overQ f).Separable)
    (hK : ((ThreeTerm.overQ f).map (algebraMap ℚ K)).Splits) :
    (f.comp (X+1)).map (algebraMap ℤ K)=
      ∏β : (ThreeTerm.overQ f).rootSet K, (X-C ((β : K)-1)) := by
  have hfac : f.map (algebraMap ℤ K)=
      ∏β : (ThreeTerm.overQ f).rootSet K,(X-C (β : K)) := by
    have h := congrArg (Polynomial.map (algebraMap (𝓞 K) K))
      (ThreeTerm.integral_factor hm hs hK)
    simpa only [Polynomial.map_map,←IsScalarTower.algebraMap_eq,Polynomial.map_prod,
      Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,ThreeFour.integralRoot_val] using h
  have hh := congrArg (fun f : K[X]=>f.comp (X+1)) hfac
  simp only [Polynomial.prod_comp,sub_comp,X_comp,C_comp] at hh
  have hlin (β : (ThreeTerm.overQ f).rootSet K) : X+1-C (β : K)=X-C ((β : K)-1) := by
    rw [map_sub,C_1]
    ring
  simp_rw [hlin] at hh
  simpa only [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_one] using hh

theorem positive_three_odd_multiple_inertia_fiber {t u n : ℕ}
    (hu : Odd u) (hn : 2^(t+1)*u≤n)
    (hs : (ThreeTerm.overQ (integral 3 (2^(t+1)*u) n).reverse).Separable)
    (hK : ((ThreeTerm.overQ (integral 3 (2^(t+1)*u) n).reverse).map (algebraMap ℚ K)).Splits)
    (P : HeightOneSpectrum (𝓞 K)) (hP : (2 : 𝓞 K)∈P.asIdeal) :
    ∃S : Set ((ThreeTerm.overQ (integral 3 (2^(t+1)*u) n).reverse).rootSet K),
      IsFixedBlock (P.asIdeal.inertia Gal(K/ℚ)) S ∧ S.ncard=2^t := by
  let k := 2^(t+1)*u
  let f := (integral 3 k n).reverse
  let q := ThreeTerm.overQ f
  let v := orderOfValuation (P.valuation K)
  have hk : 0<k := Nat.mul_pos (by positivity) hu.pos
  have hm : f.Monic := integral_reverse_monic 3 hk hn
  have hz (β : q.rootSet K) : (β : K)-1≠0 := positive_root_label_sub_one_ne hk hn β
  have hc := newton_edge_root_count (v := v) (by positivity : (0 : ℤ)<(2^t : ℕ))
    (fun β : q.rootSet K=>(β : K)-1) hz
    (integral_translated_root_factor hm hs hK)
    (positive_three_odd_multiple_weightInterval hu hn P hP)
  have he : 2^(t+1)-1-(2^t-1)=2^t := by
    have hp : 0<2^t := by positivity
    rw [pow_succ]
    omega
  rw [he] at hc
  let S : Set (q.rootSet K) := {β | (2^t : ℕ)*v.val ((β : K)-1)=v.val (2 : K)}
  have hinv (σ : P.asIdeal.inertia Gal(K/ℚ)) (β : q.rootSet K) :
      v.val (((σ • β : q.rootSet K) : K)-1)=v.val ((β : K)-1) := by
    change v.val ((σ : Gal(K/ℚ)) (β : K)-1)=_
    simpa only [v,map_sub,map_one] using Inertia.val_apply P σ (hz β)
  refine ⟨S,?_,?_⟩
  · intro σ
    ext β
    constructor
    · rintro ⟨γ,hγ,rfl⟩
      change (2^t : ℕ)*v.val (((σ • γ : q.rootSet K) : K)-1)=_
      rw [hinv]
      exact hγ
    · intro hβ
      refine ⟨σ⁻¹ • β,?_,smul_inv_smul σ β⟩
      change (2^t : ℕ)*v.val (((σ⁻¹ • β : q.rootSet K) : K)-1)=_
      rw [hinv]
      exact hβ
  · rw [ThreeFour.ncard_pred]
    simpa only [v] using hc

theorem even_index_odd_multiple {k : ℕ} (hk : 0<k) (he : Even k) :
    ∃t u : ℕ, Odd u ∧ k=2^(t+1)*u := by
  let a := padicValNat 2 k
  let u := k/2^a
  have ha : 0<a := one_le_padicValNat_of_dvd hk.ne' (even_iff_two_dvd.mp he)
  have hmul : u*2^a=k := Nat.div_mul_cancel pow_padicValNat_dvd
  have hu0 : u≠0 := by intro hz;rw [hz,zero_mul] at hmul;omega
  have hodd : Odd u := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hv : padicValNat 2 u=0 := by
      dsimp [u,a]
      rw [padicValNat.div_pow pow_padicValNat_dvd,Nat.sub_self]
    exact (dvd_iff_padicValNat_ne_zero hu0).mp (even_iff_two_dvd.mp he) hv
  refine ⟨a-1,u,hodd,?_⟩
  rw [Nat.sub_add_cancel ha]
  exact hmul.symm.trans (Nat.mul_comm _ _)

theorem positive_three_dyadic_invariant_fiber {k n : ℕ} (hk : 0<k)
    (hke : Even k) (hn : k≤n)
    (hs : (ThreeTerm.overQ (integral 3 k n).reverse).Separable) :
    ∃t : ℕ, InertiaInvariantFiber (ThreeTerm.overQ (integral 3 k n).reverse) 2 (2^t) := by
  obtain ⟨t,u,hu,hkform⟩ := even_index_odd_multiple hk hke
  subst k
  refine ⟨t,?_⟩
  let q := ThreeTerm.overQ (integral 3 (2^(t+1)*u) n).reverse
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  intro J hJ h2J
  have hJ0 : J≠⊥ := fun he=>
    (by norm_num : (2 : 𝓞 L)≠0) (Ideal.mem_bot.mp (he ▸ h2J))
  let P : HeightOneSpectrum (𝓞 L) := ⟨J,hJ,hJ0⟩
  exact positive_three_odd_multiple_inertia_fiber hu hn hs (SplittingField.splits q) P h2J

end TaylorGalois.Tail

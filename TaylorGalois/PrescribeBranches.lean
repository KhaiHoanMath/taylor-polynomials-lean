import TaylorGalois.PrescribeFactors
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Local branches for translated polynomials

The analytic inverse function theorem gives one branch at every simple
root of the polynomial at parameter zero. In the pointed family the
branch through the origin is the prescribed one, by local uniqueness.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset

theorem poly_analytic (P : ℂ[X]) (a : ℂ) :
    AnalyticAt ℂ (fun x => P.eval x) a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n c =>
    simp only [eval_monomial]
    exact analyticAt_const.mul (analyticAt_id.pow n)

def SimpleZeros (g : ℂ[X]) : Prop :=
  ∀ i, g.eval i = 0 → g.derivative.eval i ≠ 0

theorem SimpleZeros.card {g : ℂ[X]} (hg : SimpleZeros g) :
    g.roots.toFinset.card = g.natDegree := by
  have hne : g ≠ 0 := by
    rintro rfl
    exact hg 0 (by simp) (by simp)
  have h : g.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro i
    rw [count_roots]
    by_contra! hh
    obtain ⟨h₁,h₂⟩ := (one_lt_rootMultiplicity_iff_isRoot hne).mp hh
    exact hg i h₁ h₂
  rw [Multiset.toFinset_card_of_nodup h,← (IsAlgClosed.splits g).natDegree_eq_card_roots]

theorem local_branch {g h : ℂ[X]} {i : ℂ} (hg : g.eval i = 0)
    (hd : g.derivative.eval i ≠ 0) (hh : h.eval 0 = 0) {p : ℕ} (hp : 0 < p) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = i ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), g.eval (f t) = h.eval (-(t^p))) ∧
      (h = g → i = 0 → ∀ᶠ t in 𝓝 (0 : ℂ), f t = -(t^p)) := by
  let G := fun z => g.eval z
  have hG : AnalyticAt ℂ G i := poly_analytic _ _
  have hG' : deriv G i ≠ 0 := by unfold G; rw [Polynomial.deriv]; exact hd
  let φ := hG.hasStrictDerivAt.localInverse G _ i hG'
  have hφ : AnalyticAt ℂ φ (G i) := hG.analyticAt_localInverse hG'
  have hL : ∀ᶠ z in 𝓝 i, φ (G z) = z := hG.hasStrictDerivAt.eventually_left_inverse hG'
  have hR : ∀ᶠ z in 𝓝 (G i), G (φ z) = z := hG.hasStrictDerivAt.eventually_right_inverse hG'
  let H := fun t : ℂ => h.eval (-(t^p))
  have hv : AnalyticAt ℂ (fun t : ℂ => -(t^p)) 0 := (analyticAt_id.pow p).neg
  have hH : AnalyticAt ℂ H 0 := (poly_analytic h _).comp hv
  have he : H 0 = G i := by simp [G,H,hg,hh,zero_pow hp.ne']
  rw [← he] at hφ hR
  refine ⟨φ ∘ H,hφ.comp hH,by rw [Function.comp_apply,he];exact hL.self_of_nhds,
    hH.continuousAt.tendsto.eventually hR,?_⟩
  rintro rfl rfl
  have ht := hv.continuousAt.tendsto
  simp only [zero_pow hp.ne',neg_zero] at ht
  exact ht.eventually hL

theorem branches {g h : ℂ[X]} (hg : SimpleZeros g) (hh : h.eval 0 = 0)
    {p m : ℕ} (hp : 0 < p) (hm : 0 < m) {L : ℂ} (hL : L ≠ 0) :
    ∃ x : ℂ → ℕ → ℂ, (∀ i ∈ g.roots.toFinset, Branch (x i)) ∧
      (∀ i ∈ g.roots.toFinset, ∀ j ∈ g.roots.toFinset, i ≠ j →
        Tendsto (fun k => ‖x i k - x j k‖) atTop atTop) ∧
      (∀ᶠ k : ℕ in atTop, ∀ i ∈ g.roots.toFinset,
        g.eval (x i k / (L * (k:ℂ)^m)) = h.eval (-(((k:ℂ)⁻¹)^p))) ∧
      (h = g → m = p → ∀ᶠ k : ℕ in atTop, x 0 k = -L) := by
  classical
  have hf (i : ℂ) (hi : i ∈ g.roots.toFinset) :=
    local_branch (g := g) (i := i) (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi))
      (hg i (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi))) hh hp
  choose! f ha hf he hz using hf
  let x := fun i (k : ℕ) => L * (k:ℂ)^m * f i ((k:ℂ)⁻¹)
  refine ⟨x,?_,?_,?_,?_⟩
  · intro i hi
    refine ⟨m,fun z => L * f i z,analyticAt_const.mul (ha i hi),?_⟩
    exact Eventually.of_forall (fun k => by unfold x;ring)
  · intro i hi j hj hij
    have hlim : Tendsto (fun k : ℕ => ‖L * (k:ℂ)^m‖) atTop atTop := by
      simp only [norm_mul,norm_pow,Complex.norm_natCast]
      exact (tendsto_pow_atTop hm.ne').comp tendsto_natCast_atTop_atTop
        |>.const_mul_atTop (norm_pos_iff.mpr hL)
    have hu := (((ha i hi).continuousAt.tendsto.comp inv_nat_tendsto).sub
      ((ha j hj).continuousAt.tendsto.comp inv_nat_tendsto)).norm
    rw [hf i hi,hf j hj] at hu
    simp only [x,← mul_sub,norm_mul,Function.comp_apply] at hlim hu ⊢
    exact Tendsto.atTop_mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hij)) hlim hu
  · apply (eventually_all_finset _).mpr
    intro i hi
    filter_upwards [inv_nat_tendsto.eventually (he i hi),eventually_gt_atTop 0] with k hk hk'
    have hne : L * (k:ℂ)^m ≠ 0 := mul_ne_zero hL (pow_ne_zero _ (by exact_mod_cast hk'.ne'))
    unfold x
    rw [mul_div_cancel_left₀ _ hne]
    exact hk
  · rintro rfl rfl
    have hn : h ≠ 0 := by
      rintro rfl
      exact hg 0 (by simp) (by simp)
    have h₀ : (0:ℂ) ∈ h.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hh)
    filter_upwards [inv_nat_tendsto.eventually (hz 0 h₀ rfl rfl),
      eventually_gt_atTop 0] with k hk hk'
    have hne : (k:ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
    unfold x
    rw [hk,inv_pow]
    field_simp

/-- An equality with a product of linear factors from a complete
list of distinct roots of a monic polynomial. -/
theorem partialProduct_eq {ι : Type*} {x : ι → ℕ → ℂ} {I : Finset ι}
    {k : ℕ} {P : ℂ[X]} (hp : P.Monic)
    (hd : P.natDegree = I.card) (hi : Set.InjOn (fun i => x i k) I)
    (hr : ∀ i ∈ I, P.eval (x i k) = 0) : P = partialProduct x I k := by
  classical
  have hdiv (J : Finset ι) (hJ : J ⊆ I) : partialProduct x J k ∣ P := by
    induction J using Finset.induction_on with
    | empty => simp [partialProduct]
    | @insert i J hij ih =>
      obtain ⟨hi',hJ'⟩ := insert_subset_iff.mp hJ
      obtain ⟨Q,hq⟩ := ih hJ'
      have he := hr i hi'
      rw [hq,eval_mul] at he
      have hne : (partialProduct x J k).eval (x i k) ≠ 0 := by
        rw [partialProduct,eval_prod]
        refine prod_ne_zero_iff.mpr fun j hj => ?_
        rw [eval_sub,eval_X,eval_C,sub_ne_zero]
        exact fun e => hij ((hi hi' (hJ' hj) e).symm ▸ hj)
      obtain ⟨R,he'⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot (x i k) from
        (mul_eq_zero.mp he).resolve_left hne)
      rw [partialProduct,prod_insert hij,mul_comm,hq,he',← mul_assoc,partialProduct]
      exact dvd_mul_right _ _
  exact eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C (fun i => x i k) I) hp
    (hdiv I (by simp)) (hd.trans (partial_degree x I k).symm).le

end TaylorGalois.Prescription.Specialization

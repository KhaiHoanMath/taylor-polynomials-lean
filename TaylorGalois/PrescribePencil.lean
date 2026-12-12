import TaylorGalois.PrescribeLocal
import TaylorGalois.PrescribeFamily

/-!
# Integral covers for a translated pencil

The leading coefficient is divided out of both polynomials of the
pencil. All root coordinates at integer specializations are then
scaled by a nonzero rational factor.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset
open TaylorGalois.Hutchinson.Morse

variable {g h : ℂ[X]} {p m : ℕ} {b : Prop} [Decidable b]

/-- All and only the roots of the desired polynomial, with one
rational scaling shared by every label in the row. -/
def Presents (A : Cover) (k : ℕ) (S : ℂ → Prop) :=
  ∃ s : ℚ, s ≠ 0 ∧ ∀ y : ℂ, (∃ i ∈ A.I, A.X i k = (s:ℂ)*y) ↔ S y

def Pencil (g h : ℂ[X]) (p : ℕ) (b : Prop) (A : Cover) : Prop :=
  0 < A.w ∧
  (∀ t, A.D.eval t = 0 → t ≠ 0 ∧ h.eval (-(t⁻¹^p)) ∈ criticalValues g) ∧
  ∀ᶠ k : ℕ in atTop, Presents A k
    (fun y => g.eval y = h.eval (-((k:ℂ)⁻¹^p)) ∧ (b → y ≠ -((k:ℂ)⁻¹^p)))

private theorem complex_pencil (hg : g.Monic) (hmg : IsMorse g) (hs : SimpleZeros g)
    (hh : h.eval 0 = 0) (hd : 0 < h.natDegree) (hc : CriticalSeparation g h b)
    (hpt : b → h = g ∧ m = p) (hb : m*g.natDegree = p*h.natDegree)
    (hp : 0 < p) (hm : 0 < m) {L : ℕ} (hL : L ≠ 0)
    (hi : ∀ k : ℕ, IntegralCoeffs (scaled g h p m L k)) :
    ∃ A : Cover, Pencil g h p b A := by
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast hL
  obtain ⟨u,h₁,h₂,h₃⟩ := local_roots hg (by have := hmg.degree_ge;omega) hs hh hp
  obtain ⟨D,hD,he,hdiff⟩ := difference_polynomial hmg hs hh hd hc hpt hb hp hn
  let x (i : ℂ) (k : ℕ) := (L:ℂ)*(k:ℂ)^m*u i k
  let z (i : ℂ) := (L:ℂ)*i
  have hs' : Branch (fun k : ℕ => (L:ℂ)*(k:ℂ)^m) :=
    ⟨m,fun _ => L,analyticAt_const,Eventually.of_forall fun _ => mul_comm _ _⟩
  have hx (i : ℂ) (hi : i ∈ indices g b) : Branch (x i) := hs'.mul (h₁ i (indices_subset hi))
  have hlim (i : ℂ) (hi : i ∈ indices g b) :
      Tendsto (fun k : ℕ => x i k / (k:ℂ)^m) atTop (𝓝 (z i)) := by
    refine ((h₂ i (indices_subset hi)).const_mul (L:ℂ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hne : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    unfold x
    field_simp
  have hZ : Set.InjOn z (indices g b) := fun _ _ _ _ e => mul_left_cancel₀ hn e
  have hδ : ∀ᶠ k : ℕ in atTop, differences (indices g b) (fun i => x i k) = D.eval (k:ℂ) := by
    filter_upwards [h₃,eventually_gt_atTop 0] with k hk hk'
    exact hdiff k (fun i => u i k) (by exact_mod_cast hk'.ne') hk.1 hk.2.1
      (fun h => hk.2.2 (hpt h).1)
  have hI : ∀ᶠ k : ℕ in atTop, ∃ P : ℤ[X], P.Monic ∧
      ∀ y, (P.map (algebraMap ℤ ℂ)).eval y = 0 ↔ ∃ i ∈ indices g b, x i k = y := by
    filter_upwards [h₃,eventually_gt_atTop 0] with k hk hk'
    have hi' := integral_indices (u:=fun i => u i k) hk' hg hh hpt hb hk.2.1
      (fun h => hk.2.2 (hpt h).1) (hi k)
    obtain ⟨P,hP,hP'⟩ := integral_lift (P:=linearProduct (indices g b) (fun i => x i k))
      (monic_prod_X_sub_C _ _) hi'
    exact ⟨P,hP,fun y => by rw [hP',linearProduct_eval_zero]⟩
  let A : Cover := ⟨indices g b,x,m,z,D,hx,hlim,hZ,hD,hδ,hI⟩
  refine ⟨A,hm,he,?_⟩
  filter_upwards [h₃,eventually_gt_atTop 0] with k hk hk'
  have hne : (k:ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
  refine ⟨(L:ℚ)*(k:ℚ)^m,mul_ne_zero (by exact_mod_cast hL)
    (pow_ne_zero _ (by exact_mod_cast hk'.ne')),fun y => ?_⟩
  have hv := local_indices (u:=fun i => u i k) hs hh (fun h => (hpt h).1)
    hk.1 hk.2.1 (fun h => hk.2.2 (hpt h).1) y
  refine Iff.trans ?_ hv
  push_cast
  change (∃ i ∈ indices g b, (L:ℂ)*(k:ℂ)^m*u i k = (L:ℂ)*(k:ℂ)^m*y) ↔ _
  exact exists_congr fun i => and_congr_right fun _ =>
    ⟨mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero _ hne)),fun e => by rw [e]⟩

private theorem rational_pencil {g h : ℚ[X]} (hg : g.Monic)
    (hmg : IsMorse (g.map (algebraMap ℚ ℂ))) (hs : SimpleZeros (g.map (algebraMap ℚ ℂ)))
    (hh : h.eval 0 = 0) (hd : 0 < h.natDegree)
    (hc : CriticalSeparation (g.map (algebraMap ℚ ℂ)) (h.map (algebraMap ℚ ℂ)) b)
    (hpt : b → h = g ∧ m = p) (hb : m*g.natDegree = p*h.natDegree)
    (hp : 0 < p) (hm : 0 < m) :
    ∃ A : Cover, Pencil (g.map (algebraMap ℚ ℂ)) (h.map (algebraMap ℚ ℂ)) p b A := by
  have hdg := hmg.degree_ge
  rw [natDegree_map] at hdg
  obtain ⟨L,hL,hi⟩ := uniform_integral hg (by omega) h
  apply complex_pencil (hg.map _) hmg hs _ _ hc _ _ hp hm hL
  · intro k
    have hi' := hi p m k
    rw [scaled_map _ hg.ne_zero,map_natCast,map_natCast] at hi'
    exact hi'
  · rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero,hh,map_zero]
  · rwa [natDegree_map]
  · exact fun h => ⟨by rw [(hpt h).1],(hpt h).2⟩
  · rwa [natDegree_map,natDegree_map]

theorem pencil {g h : ℚ[X]}
    (hmg : IsMorse (g.map (algebraMap ℚ ℂ))) (hs : SimpleZeros (g.map (algebraMap ℚ ℂ)))
    (hh : h.eval 0 = 0) (hd : 0 < h.natDegree)
    (hc : CriticalSeparation (g.map (algebraMap ℚ ℂ)) (h.map (algebraMap ℚ ℂ)) b)
    (hpt : b → h = g ∧ m = p) (hb : m*g.natDegree = p*h.natDegree)
    (hp : 0 < p) (hm : 0 < m) :
    ∃ A : Cover, Pencil (g.map (algebraMap ℚ ℂ)) (h.map (algebraMap ℚ ℂ)) p b A := by
  let φ := algebraMap ℚ ℂ
  let c := g.leadingCoeff⁻¹
  have hg : g ≠ 0 := by
    have hdg := hmg.degree_ge
    rw [natDegree_map] at hdg
    exact ne_zero_of_natDegree_gt (n:=0) (by omega)
  have hu : IsUnit c := isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hg))
  have hne : φ c ≠ 0 := (hu.map φ).ne_zero
  have he : (g*C c).map φ = C (φ c) * g.map φ := by
    rw [Polynomial.map_mul,Polynomial.map_C,mul_comm]
  have he' : (h*C c).map φ = C (φ c) * h.map φ := by
    rw [Polynomial.map_mul,Polynomial.map_C,mul_comm]
  have hg' : IsMorse ((g*C c).map φ) := by
    rw [he]
    refine ⟨?_,?_,?_,?_⟩
    · rw [natDegree_C_mul_of_isUnit (hu.map φ)]
      exact hmg.degree_ge
    · rw [derivative_C_mul,roots_C_mul _ hne,natDegree_C_mul_of_isUnit (hu.map φ)]
      exact hmg.count
    · rw [derivative_C_mul,roots_C_mul _ hne]
      exact hmg.distinct
    · intro x y hx hy heq
      simp only [IsRoot.def,derivative_C_mul,eval_mul,eval_C] at hx hy heq
      exact hmg.inj _ _ ((mul_eq_zero.mp hx).resolve_left hne)
        ((mul_eq_zero.mp hy).resolve_left hne) (mul_left_cancel₀ hne heq)
  have hs' : SimpleZeros ((g*C c).map φ) := by
    rw [he]
    exact (SimpleZeros.const hne).mul hs (fun x h => (hne (by rwa [eval_C] at h)).elim)
  have hc' : CriticalSeparation ((g*C c).map φ) ((h*C c).map φ) b := by
    rw [he,he']
    intro y z heq hy hz
    simp only [derivative_C_mul,eval_mul,eval_C] at heq hy hz ⊢
    have e := hc y z (mul_left_cancel₀ hne heq) ((mul_eq_zero.mp hy).resolve_left hne)
      ((mul_eq_zero.mp hz).resolve_left hne)
    exact ⟨e.1,e.2.1,mul_ne_zero hne e.2.2⟩
  obtain ⟨A,ha,hcA,hA⟩ := rational_pencil (monic_mul_leadingCoeff_inv hg) hg' hs'
    (by simp [hh]) (by rwa [natDegree_mul_C_of_isUnit hu]) hc'
    (fun h => ⟨by rw [(hpt h).1],(hpt h).2⟩)
    (by rwa [natDegree_mul_C_of_isUnit hu,natDegree_mul_C_of_isUnit hu]) hp hm
  refine ⟨A,ha,?_,?_⟩
  · intro t ht
    obtain ⟨ht',y,hy,hy'⟩ := hcA t ht
    rw [IsRoot.def,he,derivative_C_mul,eval_mul,eval_C] at hy
    rw [he,he',eval_mul,eval_mul,eval_C,eval_C] at hy'
    exact ⟨ht',y,(mul_eq_zero.mp hy).resolve_left hne,mul_left_cancel₀ hne hy'⟩
  filter_upwards [hA] with k hk
  obtain ⟨s,hs,h⟩ := hk
  refine ⟨s,hs,fun y => ?_⟩
  have h' := h y
  dsimp only at h'
  rw [he,he',eval_mul,eval_mul,eval_C,eval_C] at h'
  simp only [mul_right_inj' hne] at h'
  exact h'

end TaylorGalois.Prescription.Specialization

import TaylorGalois.PrescribeFamily

/-!
# Transporting swaps to a different choice of coordinates

Only equivariance and injectivity of each coordinate change are used.
The new rows use inversion and scaling. The old row uses scaling alone.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset Equiv

def Supports (A : Cover) (k : ℕ) (S : Qbar → Prop) : Prop :=
  ∃ T : Qbar → Qbar, Function.Injective T ∧ (∀ (φ : AutQ) z, T (φ z) = φ (T z)) ∧
    ∀ z, S z → ∃ i ∈ A.I, A.X i k = inc (T z)

variable {ρ : Type*} [DecidableEq ρ]

theorem independent_swap {A : ρ → Cover} {k : ℕ}
    (h : Independent (Cover.index A) (Cover.weight A) (fun i => Cover.coord A i k))
    {S : ρ → Qbar → Prop} (hs : ∀ i, Supports (A i) k (S i))
    {i : ρ} (hi : 0 < (A i).w) {x y : Qbar} (hx : S i x) (hy : S i y) :
    ∃ φ : AutQ, ∀ j z, S j z → φ z = if j = i then swap x y z else z := by
  obtain ⟨v,hv,hin,hφ⟩ := h
  choose T ht ht' hcov using hs
  have he (j : ρ) (z : Qbar) (hz : S j z) :
      ∃ a : Cover.Label A, Cover.index A a = j ∧ v a = T j z := by
    obtain ⟨l,hl,hl'⟩ := hcov j z hz
    exact ⟨⟨j,⟨l,hl⟩⟩,rfl,inc.injective ((hv _).trans hl')⟩
  obtain ⟨a,ha,ha'⟩ := he i x hx
  obtain ⟨b,hb,hb'⟩ := he i y hy
  obtain ⟨φ,hφ⟩ := hφ a b (ha.trans hb.symm) (by rw [ha];exact hi)
  refine ⟨φ,?_⟩
  intro j z hz
  obtain ⟨c,hc,hc'⟩ := he j z hz
  apply ht j
  rw [ht' j φ,← hc',hφ]
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl]
    by_cases hzx : z = x
    · subst z
      have hca : c = a := by
        by_contra hn
        exact hin _ _ (hc.trans ha.symm) hn (hc'.trans ha'.symm)
      rw [hca,swap_apply_left,swap_apply_left,hb']
    by_cases hzy : z = y
    · subst z
      have hcb : c = b := by
        by_contra hn
        exact hin _ _ (hc.trans hb.symm) hn (hc'.trans hb'.symm)
      rw [hcb,swap_apply_right,swap_apply_right,ha']
    have hca : c ≠ a := fun e => hzx (ht _ (hc'.symm.trans ((congrArg v e).trans ha')))
    have hcb : c ≠ b := fun e => hzy (ht _ (hc'.symm.trans ((congrArg v e).trans hb')))
    rw [swap_apply_of_ne_of_ne hca hcb,swap_apply_of_ne_of_ne hzx hzy,hc']
  · have hca : c ≠ a := fun e => hji (hc.symm.trans ((congrArg (Cover.index A) e).trans ha))
    have hcb : c ≠ b := fun e => hji (hc.symm.trans ((congrArg (Cover.index A) e).trans hb))
    rw [if_neg hji,swap_apply_of_ne_of_ne hca hcb,hc']

theorem supports_scaled {A : Cover} {k : ℕ} {S : Qbar → Prop}
    {s : ℚ} (hs : s ≠ 0) (h : ∀ z, S z → ∃ i ∈ A.I, A.X i k = (s:ℂ)*inc z) :
    Supports A k S := by
  have hn : (s:Qbar) ≠ 0 := by exact_mod_cast hs
  refine ⟨fun z => (s:Qbar)*z,fun _ _ e => mul_left_cancel₀ hn e,
    fun φ z => by rw [map_mul,map_ratCast],?_⟩
  intro z hz
  rw [map_mul,map_ratCast]
  exact h z hz

theorem supports_reciprocal {A : Cover} {k : ℕ} {S : Qbar → Prop}
    {s : ℚ} (hs : s ≠ 0) (h : ∀ z, S z → ∃ i ∈ A.I, A.X i k = (s:ℂ)*(inc z)⁻¹) :
    Supports A k S := by
  have hn : (s:Qbar) ≠ 0 := by exact_mod_cast hs
  refine ⟨fun z => (s:Qbar)*z⁻¹,fun _ _ e => inv_injective (mul_left_cancel₀ hn e),
    fun φ z => by rw [map_mul,map_ratCast,map_inv₀],?_⟩
  intro z hz
  rw [map_mul,map_ratCast,map_inv₀]
  exact h z hz

end TaylorGalois.Prescription.Specialization

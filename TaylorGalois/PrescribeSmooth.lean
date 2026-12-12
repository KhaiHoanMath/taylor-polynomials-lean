import TaylorGalois.PrescribeScale
import TaylorGalois.PrescribeBranches

/-!
# Smoothness of the translated families

An intersection of two factors would force both partial derivatives
to vanish. At a nonzero parameter this means the two polynomials have
a common critical value. In the pointed case the only possible such
coincidence is on the diagonal. A crossing after dividing out the
diagonal would force a triple root there, excluded by the Morse condition.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset

variable {g h D : ℂ[X]} {p m : ℕ} {L t : ℂ} {A B : ℂ[X][X]}

private theorem subst_eval (A : ℂ[X][X]) (q : ℂ[X]) (t : ℂ) :
    (A.eval q).eval t = (atParam A t).eval (q.eval t) := by
  unfold atParam
  rw [eval_map]
  exact (eval₂_at_apply (evalRingHom t) q).symm

private theorem fibre_identity (hb : m * g.natDegree = p * h.natDegree) (ht : t ≠ 0) :
    (scaled g h p m L t).comp (C (L*t^m) * X) =
      C ((L*t^m)^g.natDegree) * (g - C (h.eval (-(t⁻¹^p)))) := by
  apply eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_univ (α := ℂ))
  intro y _
  simp only [Set.mem_ofPred_eq,eval_comp,eval_mul,eval_C,eval_X,scaled_eval hb ht,eval_sub]

private theorem fibre_derivative (hb : m * g.natDegree = p * h.natDegree) (ht : t ≠ 0)
    (hL : L ≠ 0) {y : ℂ} (hd : (scaled g h p m L t).derivative.eval (L*t^m*y) = 0) :
    g.derivative.eval y = 0 := by
  have he := congrArg (fun q : ℂ[X] => q.derivative.eval y) (fibre_identity (L:=L) hb ht)
  simp only [derivative_comp,derivative_C_mul,derivative_X,eval_mul,eval_C,eval_one,
    eval_comp,eval_X,hd,mul_zero,derivative_sub,derivative_C,sub_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (mul_ne_zero hL (pow_ne_zero _ ht)))

private theorem fibre_second (hb : m * g.natDegree = p * h.natDegree) (ht : t ≠ 0)
    (hL : L ≠ 0) {y : ℂ}
    (hd : (scaled g h p m L t).derivative.derivative.eval (L*t^m*y) = 0) :
    g.derivative.derivative.eval y = 0 := by
  have he := congrArg (fun q : ℂ[X] => q.derivative.derivative.eval y)
    (fibre_identity (L:=L) hb ht)
  simp only [derivative_comp,derivative_C_mul,derivative_X,mul_one,eval_mul,eval_C,
    eval_comp,eval_X,hd,mul_zero,derivative_sub,derivative_C,sub_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (mul_ne_zero hL (pow_ne_zero _ ht)))

private theorem parameter_derivative (hb : m * g.natDegree = p * h.natDegree) (ht : t ≠ 0)
    (hL : L ≠ 0) (hp : 0 < p) {y : ℂ}
    (he : ∀ u, atParam A u * atParam B u = scaled g h p m L u)
    (ha : (atParam A t).eval (L*t^m*y) = 0) (hb' : (atParam B t).eval (L*t^m*y) = 0)
    (hy : g.eval y = h.eval (-(t⁻¹^p))) : h.derivative.eval (-(t⁻¹^p)) = 0 := by
  let q := C L * X^m * C y
  let R := A.eval q * B.eval q
  have hd : R.derivative.eval t = 0 := by
    simp only [R,derivative_mul,eval_add,eval_mul,subst_eval,q,eval_C,eval_pow,eval_X,
      ha,hb',mul_zero,zero_mul,add_zero]
  have hs : (fun u : ℂ => R.eval u) =ᶠ[𝓝 t]
      (fun u : ℂ => (L*u^m)^g.natDegree * (g.eval y - h.eval (-(u⁻¹^p)))) := by
    filter_upwards [eventually_ne_nhds ht] with u hu
    simp only [R,eval_mul,subst_eval,q,eval_C,eval_pow,eval_X]
    rw [← eval_mul,he,scaled_eval hb hu]
  have hq := (((hasDerivAt_id' t).inv ht).pow p).neg
  have hh := (h.hasDerivAt _).comp t hq
  have hr := ((((hasDerivAt_id' t).pow m).const_mul L).pow g.natDegree).mul
    ((hasDerivAt_const t (g.eval y)).sub hh)
  have hz := (hr.congr_of_eventuallyEq hs).unique (R.hasDerivAt t)
  simp only [hd,Pi.pow_apply,Pi.neg_apply,Pi.inv_apply,Pi.sub_apply,Function.comp_apply,
    hy,sub_self,mul_zero,zero_add,zero_sub] at hz
  by_contra hn
  have hpn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  exact (by simp [mul_eq_zero,hL,ht,hpn,hn,-inv_pow] : _ ≠ (0:ℂ)) hz

/-- If there is a critical-value coincidence then it lies on a
removed factor, and it is simple as a critical point of g. -/
def CriticalCondition (g h : ℂ[X]) (p m : ℕ) (L : ℂ) (D : ℂ[X]) : Prop :=
  ∀ t y : ℂ, t ≠ 0 → g.eval y = h.eval (-(t⁻¹^p)) → g.derivative.eval y = 0 →
    h.derivative.eval (-(t⁻¹^p)) = 0 →
      D.eval (L*t^m*y) = 0 ∧ g.derivative.derivative.eval y ≠ 0

private theorem atParam_mul (A B : ℂ[X][X]) (t : ℂ) :
    atParam (A * B) t = atParam A t * atParam B t := Polynomial.map_mul _

private theorem atParam_lift (D : ℂ[X]) (t : ℂ) : atParam (D.map C) t = D := by
  ext i
  rw [coeff_atParam,coeff_map,eval_C]

set_option maxHeartbeats 600000 in
theorem no_scaled_intersection
    (hg : g.Monic) (hd : 0 < g.natDegree) (hh : h ≠ 0)
    (hb : m * g.natDegree = p * h.natDegree)
    (hp : 0 < p) (hm : 0 < m) (hL : L ≠ 0) (hc : CriticalCondition g h p m L D)
    {F : ℕ → ℂ[X]} (hf : ∀ᶠ k : ℕ in atTop, F k * D = scaled g h p m L k) :
    NoIntersection F := by
  intro A B he t u ha hb'
  have H (t : ℂ) : atParam A t * atParam B t * D = scaled g h p m L t := by
    have hz := extend_scaled (A:=A*B*D.map C) (g:=g) (h:=h) (L:=L) (p:=p) (m:=m) (by
      filter_upwards [he,hf] with k hk he'
      rw [← he',← hk]
      rw [atParam_mul,atParam_mul,atParam_lift]) t
    simpa only [atParam_mul,atParam_lift] using hz
  have hu : (scaled g h p m L t).eval u = 0 := by
    rw [← H t,eval_mul,eval_mul,ha,zero_mul,zero_mul]
  have hu' : (scaled g h p m L t).derivative.eval u = 0 := by
    simp only [← H t,derivative_mul,eval_add,eval_mul,ha,hb',mul_zero,zero_mul,add_zero]
  by_cases ht : t = 0
  · subst t
    have hn : u ≠ 0 := by
      rintro rfl
      rw [scaled_origin hg hp hm,eval_sub,eval_pow,eval_X,zero_pow hd.ne',zero_sub,
        eval_C,neg_eq_zero] at hu
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hL) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
        (leadingCoeff_ne_zero.mpr hh) hu
    rw [scaled_origin hg hp hm,derivative_sub,derivative_C,sub_zero,derivative_X_pow,
      eval_mul,eval_C,eval_pow,eval_X] at hu'
    exact mul_ne_zero (by exact_mod_cast hd.ne') (pow_ne_zero _ hn) hu'
  have hn : L*t^m ≠ 0 := mul_ne_zero hL (pow_ne_zero _ ht)
  obtain ⟨y,rfl⟩ : ∃ y, u = L*t^m*y := ⟨u/(L*t^m),(mul_div_cancel₀ u hn).symm⟩
  rw [scaled_eval hb ht] at hu
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ hn))
  have he' (u : ℂ) : atParam A u * atParam (B * D.map C) u = scaled g h p m L u := by
    rw [← H u,mul_assoc,atParam_mul,atParam_lift]
  have hb'' : (atParam (B * D.map C) t).eval (L*t^m*y) = 0 := by
    rw [atParam_mul,eval_mul,hb',zero_mul]
  have hh' := parameter_derivative hb ht hL hp he' ha hb'' hy
  obtain ⟨hd',hne⟩ := hc t y ht hy (fibre_derivative hb ht hL hu') hh'
  apply hne
  apply fibre_second hb ht hL
  simp only [← H t,derivative_mul,derivative_add,eval_add,eval_mul,ha,hb',hd',
    mul_zero,zero_mul,add_zero]

end TaylorGalois.Prescription.Specialization

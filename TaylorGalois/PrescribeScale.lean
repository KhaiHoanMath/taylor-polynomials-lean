import TaylorGalois.PrescribeSpecialize
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Clearing the pole in the parameter

For the family `g(Y) = h(-1/t^p)` choose `m` with
`m * deg(g) = p * deg(h)` and change variables to `X = L * t^m * Y`.
The resulting family is polynomial in t. Its fibre at zero has
distinct roots, and fixed integral L clears all denominators.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset

variable {K : Type*} [Field K] {g h : K[X]} {p m : ℕ} {L t : K}

def scaled (g h : K[X]) (p m : ℕ) (L t : K) : K[X] :=
  g.scaleRoots (L * t^m) -
    C (L^g.natDegree * (-1)^h.natDegree * h.reverse.eval (-(t^p)))

@[simp] theorem scaled_degree : (scaled g h p m L t).natDegree = g.natDegree := by
  rw [scaled,natDegree_sub_C,natDegree_scaleRoots]

theorem scaled_monic (hg : g.Monic) (hd : 0 < g.natDegree) :
    (scaled g h p m L t).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one _ scaled_degree.le
  rw [scaled,coeff_sub,coeff_C,if_neg hd.ne',sub_zero,coeff_scaleRoots_natDegree]
  exact hg

theorem scaled_origin (hg : g.Monic) (hp : 0 < p) (hm : 0 < m) :
    scaled g h p m L 0 =
      X^g.natDegree - C (L^g.natDegree * (-1)^h.natDegree * h.leadingCoeff) := by
  rw [scaled,zero_pow hm.ne',mul_zero,scaleRoots_zero,hg.leadingCoeff,one_smul,
    zero_pow hp.ne',neg_zero,← coeff_zero_eq_eval_zero,coeff_zero_reverse]

theorem scaled_eq (hb : m * g.natDegree = p * h.natDegree) (ht : t ≠ 0) :
    scaled g h p m L t =
      (g - C (h.eval (-(t⁻¹^p)))).scaleRoots (L*t^m) := by
  have hn : -(t⁻¹^p) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero ht))
  let : Invertible (-(t⁻¹^p)) := invertibleOfNonzero hn
  have he := eval₂_reverse_mul_pow (RingHom.id K) (-(t⁻¹^p)) h
  rw [invOf_eq_inv,inv_neg,← inv_pow,inv_inv,eval₂_id,eval₂_id] at he
  have he' : L^g.natDegree * (-1)^h.natDegree * h.reverse.eval (-(t^p)) =
      h.eval (-(t⁻¹^p)) * (L*t^m)^g.natDegree := by
    rw [← he,← neg_one_mul (t⁻¹^p),mul_pow,mul_pow L,← pow_mul t,hb,← pow_mul t⁻¹,inv_pow]
    field_simp
  ext i
  rw [scaled,he',coeff_sub,coeff_scaleRoots,coeff_scaleRoots,natDegree_sub_C,coeff_sub]
  cases i <;> simp only [coeff_C_zero,Nat.sub_zero,coeff_C_succ,sub_zero,sub_mul]

theorem scaled_eval (hb : m * g.natDegree = p * h.natDegree) (ht : t ≠ 0) (y : K) :
    (scaled g h p m L t).eval (L*t^m*y) =
      (L*t^m)^g.natDegree * (g.eval y - h.eval (-(t⁻¹^p))) := by
  rw [scaled_eq hb ht,scaleRoots_eval_mul,natDegree_sub_C,eval_sub,eval_C]

theorem scaled_map {E : Type*} [Field E] (φ : K →+* E) (hg : g ≠ 0) :
    (scaled g h p m L t).map φ = scaled (g.map φ) (h.map φ) p m (φ L) (φ t) := by
  have he : (h.map φ).reverse = h.reverse.map φ := by
    rw [reverse,natDegree_map,reflect_map]
    rfl
  rw [scaled,scaled,Polynomial.map_sub,Polynomial.map_C,
    map_scaleRoots _ _ _ ((_root_.map_ne_zero φ).mpr (leadingCoeff_ne_zero.mpr hg)),
    natDegree_map,natDegree_map,he,eval_map]
  simp only [map_mul,map_pow,map_neg,map_one]
  have he' := eval₂_at_apply (p:=h.reverse) φ (-(t^p))
  simp only [map_neg,map_pow] at he'
  rw [he']

/-- Polynomial dependence on t, including t = 0. -/
theorem extend_scaled {A : ℂ[X][X]} {g h : ℂ[X]} {L : ℂ}
    (he : ∀ᶠ k : ℕ in atTop, atParam A k = scaled g h p m L k) (t : ℂ) :
    atParam A t = scaled g h p m L t := by
  ext i
  let Q := C (L^g.natDegree * (-1)^h.natDegree) * h.reverse.comp (-(X^p))
  let P := C (g.coeff i) * (C L * X^m)^(g.natDegree-i) - if i = 0 then Q else 0
  have hp (z : ℂ) : (scaled g h p m L z).coeff i = P.eval z := by
    simp only [scaled,coeff_sub,coeff_scaleRoots,coeff_C,P,eval_sub,eval_mul,eval_C,
      eval_pow,eval_X]
    split <;> simp [Q,eval_comp]
  rw [coeff_atParam,hp]
  apply congrArg (eval t)
  apply polynomial_eq_of_frequent
  apply he.frequently.mono
  intro k hk
  rw [← coeff_atParam,hk,hp]

private theorem clear_denominators (g : ℚ[X]) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ i, ∃ z : ℤ, (d:ℚ) * g.coeff i = z := by
  let d := ∏ i ∈ g.support, (g.coeff i).den
  refine ⟨d,prod_ne_zero_iff.mpr (fun i _ => Rat.den_ne_zero _),fun i => ?_⟩
  by_cases hi : i ∈ g.support
  · obtain ⟨u,hu⟩ := dvd_prod_of_mem (s := g.support) (fun i => (g.coeff i).den) hi
    refine ⟨(g.coeff i).num * u,?_⟩
    rw [show d = _ from hu,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm _ (u:ℚ),
      mul_assoc,Rat.den_mul_eq_num,mul_comm]
  · rw [mem_support_iff,not_not] at hi
    exact ⟨0,by simp [hi]⟩

theorem uniform_integral {g : ℚ[X]} (hg : g.Monic) (hd : 0 < g.natDegree)
    (h : ℚ[X]) : ∃ L : ℕ, L ≠ 0 ∧ ∀ p m k : ℕ,
      IntegralCoeffs ((scaled g h p m L k).map (algebraMap ℚ ℂ)) := by
  obtain ⟨d,hd',hg'⟩ := clear_denominators g
  obtain ⟨e,he',hh'⟩ := clear_denominators h.reverse
  let L := d * e
  refine ⟨L,mul_ne_zero hd' he',fun p m k i => ?_⟩
  have h₁ : ∃ z : ℤ, (g.scaleRoots ((L:ℚ) * k^m)).coeff i = z := by
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i g.natDegree with hi|rfl|hi
    · obtain ⟨z,hz⟩ := hg' i
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g.natDegree - i ≠ 0)
      refine ⟨z * e * (k:ℤ)^m * ((L:ℤ) * k^m)^j,?_⟩
      push_cast
      rw [hj,pow_succ,← hz]
      unfold L
      push_cast
      ring
    · exact ⟨1,by simp [hg.leadingCoeff]⟩
    · exact ⟨0,by simp [coeff_eq_zero_of_natDegree_lt hi]⟩
  have h₂ : ∃ z : ℤ, (e:ℚ) * h.reverse.eval (-((k:ℚ)^p)) = z := by
    choose z hz using hh'
    refine ⟨∑ i ∈ range (h.reverse.natDegree+1), z i * (-((k:ℤ)^p))^i,?_⟩
    rw [eval_eq_sum_range,mul_sum]
    push_cast
    exact sum_congr rfl fun j _ => by rw [← mul_assoc,hz]
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have h₃ : ∃ z : ℤ, (scaled g h p m L k).coeff i = z := by
    rw [scaled,coeff_sub,hu,coeff_C]
    split
    · refine ⟨u - (L:ℤ)^j * d * (-1)^h.natDegree * v,?_⟩
      push_cast
      rw [hj,pow_succ,← hv]
      unfold L
      push_cast
      ring
    · exact ⟨u,sub_zero _⟩
  obtain ⟨z,hz⟩ := h₃
  exact ⟨z,by rw [coeff_map,hz,map_intCast]⟩

end TaylorGalois.Prescription.Specialization

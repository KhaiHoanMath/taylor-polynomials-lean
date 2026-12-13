import TaylorGalois.TailThreeFourCoefficients
import TaylorGalois.TailThreeFourOrder
import TaylorGalois.TailLocalOrder

/-!
# Explicit integral elements for the dyadic index correction

For an integral root α of the index-four quotient, the elements
α^i(α−1)^2/2 are integral as soon as m≤2i. The proof works at every
prime ideal and uses only the root equation and coefficient valuations.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail.ThreeFour
open Polynomial NumberField IsDedekindDomain Reciprocal

variable {K : Type*} [Field K] [NumberField K]

theorem cubic_edge_at_two {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hu : Odd u) (hu0 : 0 < u) (hm : Odd m)
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (P : HeightOneSpectrum (𝓞 K)) (hP : (2 : 𝓞 K) ∈ P.asIdeal) :
    CubicEdge (orderOfValuation (P.valuation K))
      ((f.comp (X+1)).map (algebraMap ℤ K))
      ((orderOfValuation (P.valuation K)).val (2 : K)) := by
  let v := orderOfValuation (P.valuation K)
  let g := f.comp (X+1)
  obtain ⟨h8, ⟨a, ha⟩, ⟨b, hb⟩, hodd⟩ := translated_low_congruences hu hm hf
  have h0 : g.coeff 0 ≠ 0 := by
    rw [show g = _ from rfl, translated_zero hf]
    have : 0 < 4*(u*(m : ℤ)+1) := by positivity
    exact this.ne'
  have h1 : g.coeff 1 ≠ 0 := by rw [show g = _ from rfl, ha]; omega
  have h3 : g.coeff 3 ≠ 0 := by
    obtain ⟨a, ha⟩ := hodd
    change (f.comp (X+1)).coeff 3 ≠ 0
    rw [ha]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact order_p_pos P Nat.prime_two (nat_mem_place_iff Nat.prime_two P hP)
  · rw [coeff_map]
    exact (map_ne_zero_iff (algebraMap ℤ K) (algebraMap ℤ K).injective_int).mpr h0
  · rw [coeff_map]
    exact order_int_dvd_lower P h0 h8
  · rw [coeff_map]
    exact (map_ne_zero_iff (algebraMap ℤ K) (algebraMap ℤ K).injective_int).mpr h1
  · rw [coeff_map, ha]
    exact order_int_four_add_two P hP a
  · intro _
    rw [coeff_map, hb]
    exact (order_int_four_add_two P hP b).ge
  · rw [coeff_map]
    exact (map_ne_zero_iff (algebraMap ℤ K) (algebraMap ℤ K).injective_int).mpr h3
  · rw [coeff_map]
    exact order_int_odd P hP hodd
  · intro i hi
    rw [coeff_map] at hi ⊢
    exact v.int_integral _ hi

omit [NumberField K] in
theorem root_relation {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (α : 𝓞 K) (ha : (f.map (algebraMap ℤ K)).IsRoot (α : K)) :
    α^m*(α^4+((4*u-1 : ℤ) : 𝓞 K)) = ((4*u : ℤ) : 𝓞 K) := by
  apply RingOfIntegers.coe_injective
  have ha' := IsRoot.def.mp ha
  have h := congrArg (fun p : ℤ[X] => (p.map (algebraMap ℤ K)).eval (α : K)) hf
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
    eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_one, ha', zero_mul] at h
  simp only [map_mul, map_pow, map_add, map_intCast]
  rw [pow_add] at h
  linear_combination -h

theorem root_positive_order {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hu : Odd u) (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (α : 𝓞 K) (ha : (f.map (algebraMap ℤ K)).IsRoot (α : K))
    (ha0 : α ≠ 0) (P : HeightOneSpectrum (𝓞 K))
    (hP : (2 : 𝓞 K) ∈ P.asIdeal) (hα : α ∈ P.asIdeal) :
    (m : ℤ)*(orderOfValuation (P.valuation K)).val (α : K) =
      2*(orderOfValuation (P.valuation K)).val (2 : K) := by
  let v := orderOfValuation (P.valuation K)
  have hα0 : (α : K) ≠ 0 := by exact_mod_cast ha0
  have hαpos : 0 < v.val (α : K) := order_pos_of_mem P hα ha0
  have hNodd : Odd (4*u-1 : ℤ) := ⟨2*u-1, by ring⟩
  have hN0 : (4*u-1 : ℤ) ≠ 0 := by omega
  have hvN : v.val ((4*u-1 : ℤ) : K) = 0 := order_int_odd P hP hNodd
  have hvpow : v.val ((α : K)^4) = 4*v.val (α : K) := by rw [v.pow_eq hα0]; norm_num
  obtain ⟨hc0, hc⟩ := add_order_of_lt v (b := (α : K)^4)
    (by exact_mod_cast hN0 : ((4*u-1 : ℤ) : K) ≠ 0)
    (by rw [hvN, hvpow]; omega)
  have hc' : v.val ((α : K)^4+((4*u-1 : ℤ) : K)) = 0 := by
    simpa only [add_comm, hvN] using hc
  have hu0 : u ≠ 0 := by obtain ⟨a, ha⟩ := hu; omega
  have h4u : v.val ((4*u : ℤ) : K) = 2*v.val (2 : K) := by
    have he : ((4*u : ℤ) : K) = (2 : K)^2*(u : K) := by push_cast; ring
    rw [he, v.mul (by norm_num) (by exact_mod_cast hu0), v.pow_eq (by norm_num),
      order_int_odd P hP hu, add_zero]
    norm_num
  have hr := congrArg (fun a : 𝓞 K => v.val (a : K)) (root_relation hf α ha)
  simp only [map_mul, map_pow, map_add, map_intCast] at hr
  rw [v.mul (pow_ne_zero m hα0) (by simpa only [add_comm] using hc0),
    v.pow_eq hα0, hc', add_zero, h4u] at hr
  exact hr

omit [NumberField K] in
theorem unit_root_sub_one_mem {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (α : 𝓞 K) (ha : (f.map (algebraMap ℤ K)).IsRoot (α : K))
    (P : HeightOneSpectrum (𝓞 K)) (hP : (2 : 𝓞 K) ∈ P.asIdeal)
    (hα : α ∉ P.asIdeal) : α-1 ∈ P.asIdeal := by
  have hp : P.asIdeal.IsPrime := inferInstance
  have h4u : ((4*u : ℤ) : 𝓞 K) ∈ P.asIdeal := by
    have he : ((4*u : ℤ) : 𝓞 K) = 2*((2*u : ℤ) : 𝓞 K) := by push_cast; ring
    rw [he]
    exact P.asIdeal.mul_mem_right _ hP
  have hmul : α^m*(α^4+((4*u-1 : ℤ) : 𝓞 K)) ∈ P.asIdeal :=
    (root_relation hf α ha).symm ▸ h4u
  have hunit : α^4+((4*u-1 : ℤ) : 𝓞 K) ∈ P.asIdeal :=
    (hp.mem_or_mem hmul).resolve_left (fun h => hα (hp.mem_of_pow_mem m h))
  apply hp.mem_of_pow_mem 4
  have he : (α-1)^4 = α^4+((4*u-1 : ℤ) : 𝓞 K) +
      2*(-2*α^3+3*α^2-2*α+1-2*(u : 𝓞 K)) := by push_cast; ring
  rw [he]
  exact P.asIdeal.add_mem hunit (P.asIdeal.mul_mem_right _ hP)

/-- The explicit integral vectors used to lower the dyadic discriminant. -/
theorem half_monomial_integral {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hu : Odd u) (hu0 : 0 < u) (hm : Odd m)
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (α : 𝓞 K) (ha : (f.map (algebraMap ℤ K)).IsRoot (α : K))
    {i : ℕ} (hi : m ≤ 2*i) :
    IsIntegral ℤ ((α : K)^i*((α : K)-1)^2/2) := by
  by_cases hα : α = 0
  · subst α
    have hi0 : 0 < i := by have := hm.pos; omega
    simp only [map_zero, zero_pow hi0.ne', zero_mul, zero_div]
    exact isIntegral_zero
  by_cases hα1 : α = 1
  · subst α
    simp only [map_one, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div]
    exact isIntegral_zero
  let x : K := (α : K)^i*((α : K)-1)^2/2
  have ha0 : (α : K) ≠ 0 := by exact_mod_cast hα
  have hz0 : (α : K)-1 ≠ 0 := by
    intro h
    apply hα1
    exact_mod_cast sub_eq_zero.mp h
  have hx0 : x ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero i ha0) (pow_ne_zero 2 hz0)) (by norm_num)
  have hv : ∀ P : HeightOneSpectrum (𝓞 K), P.valuation K x ≤ 1 := by
    intro P
    let v := orderOfValuation (P.valuation K)
    have haN : 0 ≤ v.val (α : K) := order_nonneg_integral P α
    have hzN : 0 ≤ v.val ((α : K)-1) := by
      simpa only [map_sub, map_one] using order_nonneg_integral P (α-1)
    have he : v.val x+v.val (2 : K) = (i : ℤ)*v.val (α : K)+2*v.val ((α : K)-1) := by
      rw [← v.mul hx0 (by norm_num), show x*2 = (α : K)^i*((α : K)-1)^2 from
        div_mul_cancel₀ _ (by norm_num), v.mul (pow_ne_zero i ha0) (pow_ne_zero 2 hz0),
        v.pow_eq ha0, v.pow_eq hz0]
      norm_num
    apply valuation_le_one_of_order_nonneg P
    change 0 ≤ v.val x
    by_cases hP : (2 : 𝓞 K) ∈ P.asIdeal
    · by_cases hαP : α ∈ P.asIdeal
      · have hlong := root_positive_order hu hf α ha hα P hP hαP
        have hi' : (m : ℤ) ≤ 2*i := by exact_mod_cast hi
        have hmul := mul_le_mul_of_nonneg_right hi' haN
        change (m : ℤ)*v.val (α : K) = 2*v.val (2 : K) at hlong
        nlinarith
      · have hzP := unit_root_sub_one_mem hf α ha P hP hαP
        have hzPos : 0 < v.val ((α : K)-1) := by
          simpa only [map_sub, map_one] using order_pos_of_mem P hzP
            (sub_ne_zero.mpr hα1)
        have hedge := cubic_edge_at_two hu hu0 hm hf P hP
        have hroot : ((f.comp (X+1)).map (algebraMap ℤ K)).IsRoot ((α : K)-1) := by
          simpa only [IsRoot, Polynomial.map_comp, eval_comp, Polynomial.map_add,
            Polynomial.map_X, Polynomial.map_one, eval_add, eval_X, eval_one,
            sub_add_cancel] using ha
        have hbound := hedge.positive_root_lower hroot hzPos
        have hαzero := order_eq_zero_of_not_mem P hαP
        change v.val (α : K) = 0 at hαzero
        change v.val (2 : K) ≤ 2*v.val ((α : K)-1) at hbound
        rw [hαzero, mul_zero, zero_add] at he
        omega
    · have htwo := order_eq_zero_of_not_mem P hP
      change v.val (2 : K) = 0 at htwo
      have hmul := mul_nonneg (Int.natCast_nonneg i) haN
      rw [htwo, add_zero] at he
      omega
  obtain ⟨a, he⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hv
  rw [show (α : K)^i*((α : K)-1)^2/2 = x from rfl, ← he]
  exact a.property

end TaylorGalois.Tail.ThreeFour

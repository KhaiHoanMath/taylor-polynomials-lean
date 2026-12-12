import TaylorGalois.ShiftedCertificate
import TaylorGalois.CentralGroups
import TaylorGalois.CentralFour

/-! # Central-binomial groups outside the prime-pair intervals -/

namespace TaylorGalois.Central

open Polynomial Binomial Reciprocal

noncomputable def shifted (n p c : ℕ) : ℚ[X] :=
  C (p : ℚ)⁻¹ * taylor (c:ℚ) (central ℚ n)

theorem shifted_coeff (n p c i : ℕ) :
    (shifted n p c).coeff i = (translated c i (n+1):ℚ) / p := by
  rw [shifted, coeff_C_mul, translated_coeff, div_eq_inv_mul]

theorem Check.edge {n p c : ℕ} (h : Check n p c) (hp : p.Prime) :
    LeftEdge p (shifted n p c) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp₀ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨h₂,hp',h₁⟩ := h
  have h0 : translated c 0 (n+1) ≠ 0 := fun he => h₂ (he.symm ▸ dvd_zero _)
  have hj : translated c p (n+1) ≠ 0 := fun he => hp' (he.symm ▸ dvd_zero _)
  have hv (i : ℕ) (hi : translated c i (n+1) ≠ 0) :
      padicValRat p ((shifted n p c).coeff i) =
        (padicValNat p (translated c i (n+1)):ℤ) - 1 := by
    rw [shifted_coeff, padicValRat.div (Nat.cast_ne_zero.mpr hi) hp₀,
      padicValRat.self hp.one_lt, padicValRat.of_nat]
  constructor
  · rw [shifted_coeff]
    exact div_ne_zero (Nat.cast_ne_zero.mpr h0) hp₀
  · rw [hv 0 h0]
    have ht : 1 ≤ padicValNat p (translated c 0 (n+1)) := one_le_padicValNat_of_dvd h0 (h₁ ⟨0,hp.pos⟩)
    have ht' := mt (padicValNat_dvd_iff_le (p := p) (n := 2) h0).mpr h₂
    omega
  · rw [shifted_coeff]
    exact div_ne_zero (Nat.cast_ne_zero.mpr hj) hp₀
  · rw [hv p hj, padicValNat.eq_zero_of_not_dvd hp']
    decide
  · intro i hi hc
    have hi' : translated c i (n+1) ≠ 0 := by
      intro he
      simp [shifted_coeff,he] at hc
    rw [hv i hi']
    rcases lt_or_gt_of_ne hi with hl|hl
    · have hv' : 1 ≤ padicValNat p (translated c i (n+1)) :=
        one_le_padicValNat_of_dvd hi' (h₁ ⟨i,hl⟩)
      exact .inl (by omega)
    · exact .inr ⟨hl, by omega⟩

theorem shifted_splits (n p c : ℕ) :
    ((shifted n p c).map (algebraMap ℚ (central ℚ n).SplittingField)).Splits := by
  rw [shifted, Polynomial.map_mul, map_C, taylor_apply, map_comp, Polynomial.map_add,
    map_X, map_C]
  exact ((SplittingField.splits (central ℚ n)).comp_X_add_C _).C_mul _

theorem Check.exact {n p c : ℕ} (h : Check n p c) (hp : p.Prime)
    (hl : n < 2*p) (hu : p+3 ≤ n) : ExactGroup n := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let f := central ℚ n
  let K := f.SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal f
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits f⟩
  have hd : f.natDegree = n := natDegree_central ℚ n
  refine classification (by omega) ?_
  exact (gal_alternating_iff_large_prime_dvd (E := K)
    f (central_irreducible (by omega)) (separable_central ℚ n) hp (by omega)
    (by omega)).mpr ((h.edge hp).dvd_order K (shifted_splits n p c))

/-- Complete classification on a contiguous interval beginning at degree 11. -/
theorem consecutive {n : ℕ} (hn : 11 ≤ n) (hu : n ≤ 10000000) : ExactGroup n := by
  by_cases h26 : 26 ≤ n
  · exact exact_range h26 hu
  by_cases h14 : 14 ≤ n ∧ n ≤ 21
  · exact exact_small_range (.inr h14)
  have hr : n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 := by omega
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check11.exact (by norm_num) (by decide) (by decide)
  · exact check12.exact (by norm_num) (by decide) (by decide)
  · exact check13.exact (by norm_num) (by decide) (by decide)
  · exact check22.exact (by norm_num) (by decide) (by decide)
  · exact check23.exact (by norm_num) (by decide) (by decide)
  · exact check24.exact (by norm_num) (by decide) (by decide)
  · exact check25.exact (by norm_num) (by decide) (by decide)

/-- Even the degrees outside the interval have a completely decided
alternating-group equality test in the range of this theorem. -/
theorem alternating_iff {n : ℕ} (hn : 3 ≤ n) (hu : n ≤ 10000000) :
    image (central ℚ n) = alt (central ℚ n) ↔ Exceptional n := by
  refine ⟨fun h => (sign_iff (by omega)).mp h.le, fun h => ?_⟩
  by_cases h11 : 11 ≤ n
  · exact (consecutive h11 hu).1 h
  obtain ⟨r,hr,he⟩ := h
  have : r = 1 := by
    by_contra h'
    have : 2 ≤ r := by omega
    nlinarith
  subst r
  rw [he]
  exact quartic

open scoped Classical in
theorem count_alternating {X : ℕ} (hX : X ≤ 10000000) :
    ((Finset.Icc 3 X).filter
      (fun n => image (central ℚ n) = alt (central ℚ n))).card =
      (Nat.sqrt (2*X+1)-1)/2 := by
  rw [← count X]
  congr 1
  apply Finset.filter_congr
  intro n hn
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  exact alternating_iff hl (hu.trans hX)

end TaylorGalois.Central

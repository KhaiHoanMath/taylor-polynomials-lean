import TaylorGalois.RandomXAdic
import TaylorGalois.OdlyzkoPoonen.Analysis.MahlerRootPowers

/-!
# Sparse-coefficient uniqueness for bounded integer alphabets

An elementary Cauchy bound gives a useful variant of the small-factor
argument: if one root of a divisor has q-th power outside the coefficient
radius, the coefficients in positions divisible by q are determined by all
other coefficients. No root-power separation or binary-law hypothesis is
needed. A quantitative Mahler gap will supply such a root uniformly in the
divisor degree.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

private theorem bounded_geometric_sum_lt {B r : ℝ} (hB : 0 ≤ B) (hr : B+1 ≤ r)
    (n : ℕ) : B * (∑ i ∈ range n, r^i) < r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    have hr0 : 0 ≤ r := by linarith
    have hp := pow_nonneg hr0 n
    nlinarith

/-- Every root of a nonzero integer polynomial with coefficient absolute
values at most B lies strictly inside radius B+1. -/
theorem integer_root_norm_lt {f : ℤ[X]} (hf : f ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i, ‖(f.coeff i : ℂ)‖ ≤ B) {z : ℂ}
    (hz : (f.map (Int.castRingHom ℂ)).eval z = 0) : ‖z‖ < B+1 := by
  let g := f.map (Int.castRingHom ℂ)
  have hlead : 1 ≤ ‖g.leadingCoeff‖ := by
    dsimp [g]
    rw [leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int,eq_intCast]
    norm_cast
    exact Int.one_le_abs (leadingCoeff_ne_zero.mpr hf)
  have he : (∑ i ∈ range g.natDegree, g.coeff i*z^i) +
      g.leadingCoeff*z^g.natDegree = 0 := by
    rw [← hz,eval_eq_sum_range,sum_range_succ,coeff_natDegree]
  have hs := eq_neg_of_add_eq_zero_left he
  have hle : ‖z‖^g.natDegree ≤ B*(∑ i ∈ range g.natDegree, ‖z‖^i) := by
    calc
      _ ≤ ‖g.leadingCoeff‖*‖z‖^g.natDegree :=
        le_mul_of_one_le_left (pow_nonneg (norm_nonneg z) _) hlead
      _ = ‖∑ i ∈ range g.natDegree, g.coeff i*z^i‖ := by
        rw [hs,norm_neg,norm_mul,norm_pow]
      _ ≤ ∑ i ∈ range g.natDegree, ‖g.coeff i*z^i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range g.natDegree, B*‖z‖^i := by
        apply sum_le_sum
        intro i _
        rw [norm_mul,norm_pow]
        exact mul_le_mul_of_nonneg_right (by simpa [g] using hc i)
          (pow_nonneg (norm_nonneg z) _)
      _ = _ := (mul_sum _ _ _).symm
  by_contra hn
  exact (not_lt_of_ge hle) (bounded_geometric_sum_lt hB (le_of_not_gt hn) _)

/-- A large Mahler measure forces one large powered root; repeated root
powers cause no problem for this weaker but sufficient bound. -/
theorem exists_root_pow_large {J : ℤ[X]} (hJ : J.Monic) {B : ℝ} (hB : 1 ≤ B)
    {q : ℕ} (hlarge : B^J.natDegree <
      (J.map (Int.castRingHom ℂ)).mahlerMeasure^q) :
    ∃ z : ℂ, (J.map (Int.castRingHom ℂ)).IsRoot z ∧ B < ‖z^q‖ := by
  let f := J.map (Int.castRingHom ℂ)
  have hm : f.Monic := hJ.map _
  by_contra hx
  have hz : ∀ z ∈ f.roots, max 1 ‖z^q‖ ≤ B := by
    intro z hz
    apply max_le hB
    by_contra hn
    exact hx ⟨z,(mem_roots hm.ne_zero).mp hz,lt_of_not_ge hn⟩
  have hprod : (f.roots.map (fun z => max 1 ‖z^q‖)).prod ≤ B^J.natDegree := by
    have h := Multiset.prod_map_le_prod_map₀ (s := f.roots)
      (fun z : ℂ => max 1 ‖z^q‖) (fun _ => B) (fun z _ => by positivity) hz
    simpa [IsAlgClosed.card_roots_eq_natDegree,f,hJ.natDegree_map] using h
  have he : f.mahlerMeasure^q = (f.roots.map (fun z => max 1 ‖z^q‖)).prod := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,hm.leadingCoeff,norm_one,one_mul]
    simp_rw [OdlyzkoPoonen.max_one_norm_pow]
    exact Multiset.prod_map_pow.symm
  exact (not_lt_of_ge (he.trans_le hprod)) hlarge

private theorem monic_difference_coeff_high {L n : ℕ} (a b : Fin n → Fin L)
    {i : ℕ} (hi : n ≤ i) :
    (monicPolynomial (R := ℤ) a-monicPolynomial b).coeff i = 0 := by
  rw [coeff_sub]
  by_cases h : i=n
  · subst i
    have ha := (monicPolynomial_monic (R := ℤ) a).coeff_natDegree
    have hb := (monicPolynomial_monic (R := ℤ) b).coeff_natDegree
    simp only [monicPolynomial_natDegree] at ha hb
    rw [ha,hb,sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [monicPolynomial_natDegree]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [monicPolynomial_natDegree]; omega),sub_self]

/-- Every coefficient difference of two interval samples is bounded by L. -/
theorem monic_difference_coeff_bound {L n : ℕ} (a b : Fin n → Fin L) (i : ℕ) :
    ‖((monicPolynomial (R := ℤ) a-monicPolynomial b).coeff i : ℂ)‖ ≤ (L : ℝ) := by
  by_cases hi : i<n
  · rw [coeff_sub,monicPolynomial_coeff_lt a ⟨i,hi⟩,monicPolynomial_coeff_lt b ⟨i,hi⟩,
      Complex.norm_intCast]
    have ha := (a ⟨i,hi⟩).isLt
    have hb := (b ⟨i,hi⟩).isLt
    have h : |((a ⟨i,hi⟩).val+1 : ℤ)-((b ⟨i,hi⟩).val+1 : ℤ)| ≤ (L : ℤ) := by
      rw [abs_le]
      constructor <;> omega
    exact_mod_cast h
  · rw [monic_difference_coeff_high a b (by omega),Int.cast_zero,norm_zero]
    positivity

/-- Equality of integer monic samples recovers all sampled coefficients. -/
theorem monicPolynomial_injective {L n : ℕ} :
    Function.Injective (monicPolynomial (R := ℤ) : (Fin n → Fin L) → ℤ[X]) := by
  intro a b h
  funext i
  have hh := congrArg (fun f : ℤ[X] => f.coeff i.val) h
  rw [monicPolynomial_coeff_lt a i,monicPolynomial_coeff_lt b i] at hh
  apply Fin.ext
  exact_mod_cast (add_right_cancel hh : ((a i).val : ℤ)=((b i).val : ℤ))

/-- Fixing the coefficients outside multiples of q leaves at most one sample
that is divisible by a polynomial with a sufficiently large powered root. -/
theorem monic_eq_of_sparse_divisibility {L n q : ℕ} (hq : 0<q) {J : ℤ[X]}
    {z : ℂ} (hz : (J.map (Int.castRingHom ℂ)).IsRoot z) (hlarge : (L:ℝ)+1 < ‖z^q‖)
    (a b : Fin n → Fin L) (ha : J ∣ monicPolynomial (R := ℤ) a)
    (hb : J ∣ monicPolynomial (R := ℤ) b)
    (hfixed : ∀ i : Fin n, ¬q ∣ i.val → a i=b i) : a=b := by
  by_contra hne
  let f := monicPolynomial (R := ℤ) a-monicPolynomial b
  let R := contract q f
  have hexpand : expand ℤ q R = f := by
    ext i
    rw [coeff_expand hq,coeff_contract hq.ne']
    by_cases hi : q ∣ i
    · simp only [hi,if_true,Nat.div_mul_cancel hi]
    · rw [if_neg hi]
      by_cases hin : i<n
      · simp only [f,coeff_sub,monicPolynomial_coeff_lt a ⟨i,hin⟩,
          monicPolynomial_coeff_lt b ⟨i,hin⟩,hfixed ⟨i,hin⟩ hi,sub_self]
      · exact (monic_difference_coeff_high a b (by omega)).symm
  have hR : R ≠ 0 := by
    intro h
    have hzero : f=0 := by rw [← hexpand,h,map_zero]
    exact hne (monicPolynomial_injective (sub_eq_zero.mp hzero))
  have hdiv : J ∣ expand ℤ q R := hexpand ▸ dvd_sub ha hb
  have hzR : (R.map (Int.castRingHom ℂ)).eval (z^q)=0 := by
    have hh := hz.dvd (Polynomial.map_dvd (Int.castRingHom ℂ) hdiv)
    simpa only [map_expand,IsRoot.def,expand_eval] using hh
  have hsmall := integer_root_norm_lt hR (Nat.cast_nonneg L)
    (fun i => by simpa only [R,coeff_contract hq.ne'] using
      monic_difference_coeff_bound a b (i*q)) hzR
  exact (not_lt_of_ge hlarge.le) hsmall

end TaylorGalois.RandomPolynomial

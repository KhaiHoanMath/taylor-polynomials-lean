import TaylorGalois.TailSections
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Expand

/-!
# Positive sections with prime final coefficient (§6)

A nonconstant integral factor all of whose roots are in the open unit
disk cannot have unit leading coefficient and unit constant coefficient.
We apply this to the Taylor section itself, so no reversal is necessary.
The same argument works after substituting any positive power of X.
-/

noncomputable section
namespace TaylorGalois.Tail

open Prescription Polynomial Finset

private theorem norm_one_of_unit {a : ℤ} (ha : IsUnit a) : ‖(a : ℂ)‖ = 1 := by
  rw [Complex.norm_intCast, ← Int.cast_abs, Int.isUnit_iff_abs_eq.mp ha, Int.cast_one]

private theorem prod_disk (s : Multiset ℂ) (hs : ∀ x ∈ s, ‖x‖ < 1) :
    ‖s.prod‖ ≤ 1 ∧ (0 < s.card → ‖s.prod‖ < 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    have ht := (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)).1
    have hz := hs z (Multiset.mem_cons_self _ _)
    have h : ‖(z ::ₘ s).prod‖ < 1 := by
      rw [Multiset.prod_cons, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans_lt hz
    exact ⟨h.le, fun _ => h⟩

theorem unit_factor {p g : ℤ[X]} (h0 : p.coeff 0 = 1)
    (hr : ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ < 1)
    (hg : g ∣ p) (hl : IsUnit g.leadingCoeff) : IsUnit g := by
  have hg0 : IsUnit (g.coeff 0) := by
    apply isUnit_of_dvd_one
    rw [← h0]
    obtain ⟨f,hf⟩ := hg
    rw [hf, mul_coeff_zero]
    exact dvd_mul_right _ _
  let q := g.map (Int.castRingHom ℂ)
  have hs : q.Splits := IsAlgClosed.splits _
  have hprod : ‖q.roots.prod‖ = 1 := by
    have he := congrArg norm hs.coeff_zero_eq_leadingCoeff_mul_prod_roots
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at he
    unfold q at he
    rw [coeff_map, leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int,
      eq_intCast, eq_intCast, norm_one_of_unit hl, norm_one_of_unit hg0, one_mul] at he
    exact he.symm
  have hd : g.natDegree = 0 := by
    by_contra hn
    have he : 0 < q.roots.card := by
      rw [← hs.natDegree_eq_card_roots]
      unfold q
      rw [natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
      exact Nat.pos_of_ne_zero hn
    refine (prod_disk q.roots ?_ |>.2 he).ne hprod
    intro z hz
    have hz' := (mem_roots'.mp hz).2
    apply hr
    obtain ⟨f,hf⟩ := Polynomial.map_dvd (Int.castRingHom ℂ) hg
    rw [hf, IsRoot.def, eval_mul, IsRoot.def.mp hz', zero_mul]
  rw [eq_C_of_natDegree_eq_zero hd]
  exact isUnit_C.mpr hg0

/-- A polynomial with constant coefficient one and prime leading
coefficient is irreducible if all its complex roots lie in the open unit disk. -/
theorem irreducible_of_roots_in_disk {p : ℤ[X]} (h0 : p.coeff 0 = 1)
    (hp : Prime p.leadingCoeff)
    (hr : ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ < 1) :
    Irreducible (p.map (Int.castRingHom ℚ)) := by
  have hprim : p.IsPrimitive := by
    intro r hd
    apply isUnit_of_dvd_one
    rw [← h0]
    exact (C_dvd_iff_dvd_coeff r p).mp hd 0
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  constructor
  · intro hu
    apply hp.not_isUnit
    rw [leadingCoeff, natDegree_eq_zero_of_isUnit hu, h0]
    exact isUnit_one
  intro g f he
  have hl : p.leadingCoeff = g.leadingCoeff * f.leadingCoeff := by rw [he, leadingCoeff_mul]
  exact (hp.irreducible.2 hl).imp (unit_factor h0 hr (dvd_of_mul_right_eq _ he.symm))
    (unit_factor h0 hr (dvd_of_mul_left_eq _ he.symm))

private theorem re_one {z : ℂ} (hz : ‖z‖ ≤ 1) (he : z.re = 1) : z = 1 := by
  have ha : |z.re| = ‖z‖ :=
    (Complex.abs_re_le_norm z).antisymm (by rw [he, abs_one]; exact hz)
  exact Complex.ext he (Complex.abs_re_eq_norm.mp ha)

/-- Equality in the triangle inequality for the reversed trinomial
forces both powers on the unit circle to be one. -/
theorem boundary {N m A : ℕ} {z : ℂ} (hN : 0 < N) (hz : ‖z‖ ≤ 1)
    (he : z^A + N * z^m = N + 1) : z^A = 1 ∧ z^m = 1 := by
  have hb (j : ℕ) : ‖z^j‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz
  have hle (j : ℕ) := (Complex.re_le_norm _).trans (hb j)
  have hr := congrArg Complex.re he
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, Complex.one_re] at hr
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha : (z^A).re = 1 := by
    linarith [hle A, mul_le_mul_of_nonneg_left (hle m) hp.le]
  refine ⟨re_one (hb A) ha, re_one (hb m) ?_⟩
  exact mul_left_cancel₀ hp.ne' (by linarith)

private theorem positive_eval_one {N k n : ℕ} (hn : k ≤ n) :
    ((positive N k n).map (algebraMap ℚ ℂ)).eval 1 ≠ 0 := by
  rw [positive, section_split _ _ hn]
  have he (m : ℕ) : ((geom m).map (algebraMap ℚ ℂ)).eval 1 = m := by
    simp [geom, Polynomial.map_sum, eval_finsetSum]
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    eval_add, eval_mul, eval_mul, he, he, map_C, map_C, eval_C, eval_C]
  simp only [map_sub, map_add, map_one, map_natCast]
  intro h
  have hc := congrArg Complex.re h
  simp at hc
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- For coprime exponents every complex root of the original Taylor section
lies strictly inside the unit circle. -/
theorem positive_root {N k n : ℕ} (hN : 0 < N) (hn : k ≤ n)
    (hc : k.Coprime (n+1)) (z : ℂ)
    (hz : ((positive N k n).map (algebraMap ℚ ℂ)).IsRoot z) : ‖z‖ < 1 := by
  by_contra! h
  have hz0 : z ≠ 0 := by intro he; norm_num [he] at h
  have htr := congrArg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℂ)).eval z)
    (trinomial 1 (N+1) hn)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_one, map_X, map_C, eval_mul, eval_pow, eval_X, eval_add, eval_sub, eval_C,
    IsRoot.def.mp hz, zero_mul] at htr
  simp only [map_one, map_sub, map_add, map_natCast] at htr
  have hr : (z⁻¹)^(n+1) + (N : ℂ) * (z⁻¹)^(n+1-k) = N+1 := by
    have hm : (z⁻¹)^(n+1-k) = z^k * (z⁻¹)^(n+1) := by
      conv_rhs => rw [show n+1 = k+(n+1-k) by omega, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hz0, one_pow, one_mul]
    rw [hm, ← mul_assoc, ← one_add_mul, inv_pow, ← div_eq_mul_inv,
      div_eq_iff (pow_ne_zero _ hz0)]
    linear_combination htr
  obtain ⟨ha,hm⟩ := boundary hN (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h) hr
  have hpow : (z⁻¹)^k = 1 := by
    conv_lhs at ha => rw [show n+1 = k+(n+1-k) by omega, pow_add, hm, mul_one]
    exact ha
  have h1 : z = 1 := inv_eq_one.mp ((pow_eq_one_iff_of_coprime hc).mp ⟨hpow, ha⟩)
  exact positive_eval_one (N := N) hn (h1 ▸ IsRoot.def.mp hz)

def integral (N k n : ℕ) : ℤ[X] :=
  ∑ i ∈ range (n+1), monomial i (if i < k then 1 else (N : ℤ)+1)

theorem integral_coeff (N k n i : ℕ) :
    (integral N k n).coeff i = if i ≤ n then if i < k then 1 else (N : ℤ)+1 else 0 := by
  simp [integral, finsetSum_coeff, coeff_monomial, mem_range]

theorem integral_map (N k n : ℕ) :
    (integral N k n).map (Int.castRingHom ℚ) = positive N k n := by
  ext i
  rw [coeff_map, integral_coeff, positive, sectionPoly, trunc, coeff_segment]
  rw [Nat.zero_add, coefficients]
  split_ifs <;> simp

theorem positive_expand_irreducible {N k n d : ℕ} (hN : (N+1).Prime) (hk : 0 < k)
    (hn : k ≤ n) (hc : k.Coprime (n+1)) (hd : 0 < d) :
    Irreducible (expand ℚ d (positive N k n)) := by
  rw [← integral_map, ← map_expand]
  apply irreducible_of_roots_in_disk
  · simpa [integral_coeff, hk] using coeff_expand_mul hd (integral N k n) 0
  · have hdeg : (integral N k n).natDegree = n := by
      rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int, integral_map]
      exact section_degree (by positivity) hn
    rw [leadingCoeff_expand hd, leadingCoeff, hdeg, integral_coeff, if_pos le_rfl,
      if_neg (not_lt.mpr hn), ← Nat.cast_add_one]
    exact Nat.prime_iff_prime_int.mp hN
  · intro z hz
    have he : (integral N k n).map (Int.castRingHom ℂ) =
        (positive N k n).map (algebraMap ℚ ℂ) := by
      rw [← integral_map, Polynomial.map_map]
      congr 1
    rw [map_expand, he, expand_eq_comp_X_pow, IsRoot.def, eval_comp, eval_pow, eval_X] at hz
    have h := positive_root (show 0 < N by have := hN.one_lt; omega) hn hc (z^d) hz
    rw [norm_pow] at h
    exact lt_of_not_ge (fun hge => h.not_ge (one_le_pow₀ hge))

/-- This includes the irreducibility assertion for h_k, since 1+1 is prime. -/
theorem positive_irreducible_iff {N k n : ℕ} (hN : (N+1).Prime) (hk : 0 < k) (hn : k ≤ n) :
    Irreducible (positive N k n) ↔ k.Coprime (n+1) := by
  refine ⟨fun hi => Classical.byContradiction ?_, fun hc => ?_⟩
  · exact fun h => positive_reducible N hk hn h hi
  · simpa using positive_expand_irreducible hN hk hn hc (show 0 < 1 by decide)

end TaylorGalois.Tail

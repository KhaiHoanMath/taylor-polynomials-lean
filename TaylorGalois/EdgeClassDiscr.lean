import TaylorGalois.EdgeClassProduct
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Relating the normalized derivative product to the discriminant

For even degree n and odd exceptional index j, the factors removed from the
derivative product contribute a square in the ground field. This matters
because a square in the splitting field alone would give no restriction
modulo a rational prime.
-/

open Polynomial

namespace TaylorGalois.Reciprocal.Edge

variable {F K : Type*} [Field F] [Field K] {f : F[X]} {g : K[X]}
  {v : DiscreteOrder K} {e : ℤ} {j n : ℕ}

private theorem sign_exponent (hn : 2 ≤ n) (he : Even n) :
    (-1 : K)^(n*(n-1)/2) = (-1 : K)^(n/2) := by
  have ho : Odd (n - 1) := by
    obtain ⟨r, hr⟩ := he
    exact ⟨r-1, by omega⟩
  have hmul : n * (n - 1) / 2 = (n - 1) * (n / 2) := by
    rw [← Nat.mul_div_assoc _ he.two_dvd, mul_comm (n-1)]
  rw [hmul, pow_mul, ho.neg_one_pow]

private theorem pow_half_sq (a : K) (he : Even n) : (a^(n/2))^2 = a^n := by
  rw [← pow_mul, mul_comm _ 2, Nat.two_mul_div_two_of_even he]

/-- The factors appearing as a square in even degree. -/
noncomputable def squareFactor (f : F[X]) (j : ℕ) : F :=
  f.leadingCoeff^((f.natDegree-2)/2) * (f.coeff j)^(f.natDegree/2) *
    (f.coeff 0 / f.leadingCoeff)^((j-1)/2)

theorem squareFactor_ne (h₀ : f.coeff 0 ≠ 0) (hj : f.coeff j ≠ 0) :
    squareFactor f j ≠ 0 := by
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro h
    exact h₀ (by simp [h]))
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hj))
    (pow_ne_zero _ (div_ne_zero h₀ hl))

private theorem scaled_derivative_product (h : Scaled v g j e) (hs : g.Splits) :
    (g.roots.map g.derivative.eval).prod =
      (g.coeff j)^g.natDegree * g.roots.prod^(j-1) * (g.roots.map (normalized g j)).prod := by
  have hd : (g.roots.map g.derivative.eval) =
      g.roots.map (fun x => g.coeff j * x^(j-1) * normalized g j x) := by
    refine Multiset.map_congr rfl ?_
    intro x hx
    have hx' := h.root_ne ((mem_roots h.ne_zero).mp hx)
    rw [normalized, ← mul_div_assoc, eq_div_iff
      (mul_ne_zero h.special_ne (pow_ne_zero _ hx'))]
    have hpow : x^(j-1) * x = x^j := by rw [← pow_succ, Nat.sub_add_cancel h.left]
    rw [← hpow]
    ring
  rw [hd]
  simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    Multiset.prod_map_pow, Multiset.map_id', hs.natDegree_eq_card_roots]

/-- The sign-adjusted discriminant is obtained by a product over all roots. -/
private theorem discr_product (φ : F →+* K) (hn : 2 ≤ f.natDegree) (he : Even f.natDegree)
    (hs : (f.map φ).Splits) :
    (-1 : K)^(f.natDegree/2) * φ f.discr =
      (f.map φ).leadingCoeff^(f.natDegree-2) *
        ((f.map φ).roots.map (f.map φ).derivative.eval).prod := by
  have hd := natDegree_map_eq_of_injective φ.injective f
  have hr : φ (f.resultant f.derivative f.natDegree (f.natDegree-1)) =
      (f.map φ).leadingCoeff^(f.natDegree-1) *
        ((f.map φ).roots.map (f.map φ).derivative.eval).prod := by
    rw [← resultant_map_map, ← derivative_map, ← hd,
      resultant_eq_prod_eval _ _ _ (natDegree_derivative_le _) hs]
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp (by omega)),
    map_mul, map_mul, map_pow, map_neg, map_one, sign_exponent hn he,
    ← leadingCoeff_map_of_injective φ.injective] at hr
  have ha : (f.map φ).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < (f.map φ).natDegree by omega))
  apply mul_left_cancel₀ ha
  rw [show (f.map φ).leadingCoeff^(f.natDegree-1) =
      (f.map φ).leadingCoeff^(f.natDegree-2) * (f.map φ).leadingCoeff by
    rw [← pow_succ, show f.natDegree-2+1 = f.natDegree-1 by omega]] at hr
  linear_combination hr

/-- The exact square factor is defined over the ground field. -/
theorem discr_normalized (φ : F →+* K) (h : Scaled v (f.map φ) j e)
    (hs : (f.map φ).Splits) (he : Even f.natDegree) (hj : Odd j) :
    (-1 : K)^(f.natDegree/2) * φ f.discr =
      (φ (squareFactor f j))^2 *
        ((f.map φ).roots.map (normalized (f.map φ) j)).prod := by
  have hd := natDegree_map_eq_of_injective φ.injective f
  have hn : 2 ≤ f.natDegree := by have := h.left; have := h.right; omega
  have he₂ : Even (f.natDegree-2) := by obtain ⟨m,hm⟩ := he; exact ⟨m-1, by omega⟩
  have hj₁ : Even (j-1) := by obtain ⟨m,hm⟩ := hj; exact ⟨m, by omega⟩
  have hp : φ (f.coeff 0 / f.leadingCoeff) = (f.map φ).roots.prod := by
    rw [map_div₀, ← coeff_map, ← leadingCoeff_map_of_injective φ.injective,
      hs.coeff_zero_eq_leadingCoeff_mul_prod_roots, hd, he.neg_one_pow, one_mul,
      mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.mpr h.ne_zero)]
  rw [discr_product φ hn he hs, scaled_derivative_product h hs, hd, squareFactor,
    map_mul, map_mul, map_pow, map_pow, map_pow, hp, mul_pow, mul_pow, pow_half_sq _ he₂,
    pow_half_sq _ he, pow_half_sq _ hj₁, coeff_map, leadingCoeff_map_of_injective φ.injective]
  ring

/-- A ground-field square after twisting the discriminant gives a ground-field
square after the same twist of the signed normalized product. -/
theorem normalized_square (φ : F →+* K) (h : Scaled v (f.map φ) j e)
    (hs : (f.map φ).Splits) (he : Even f.natDegree) (hj : Odd j)
    {δ : ℤ} (hsq : IsSquare ((δ:F)*f.discr)) :
    ∃ r : F, φ (r^2) = ((δ * (-1)^(f.natDegree/2) : ℤ) : K) *
      ((f.map φ).roots.map (normalized (f.map φ) j)).prod := by
  have h0 : f.coeff 0 ≠ 0 := by
    intro hz
    exact h.constant_ne (by rw [coeff_map, hz, map_zero])
  have hj' : f.coeff j ≠ 0 := by
    intro hz
    exact h.special_ne (by rw [coeff_map, hz, map_zero])
  have hw := (map_ne_zero_iff φ φ.injective).mpr (squareFactor_ne h0 hj')
  obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp hsq
  refine ⟨y / squareFactor f j, ?_⟩
  rw [div_pow, ← hy, map_div₀, map_pow, map_mul, map_intCast,
    div_eq_iff (pow_ne_zero 2 hw), Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  let U := ((f.map φ).roots.map (normalized (f.map φ) j)).prod
  calc
    _ = (δ:K) * (-1 : K)^(f.natDegree/2) *
        ((-1 : K)^(f.natDegree/2) * φ f.discr) := by
          have hsg : ((-1:K)^(f.natDegree/2))^2 = 1 := by
            rw [← pow_mul, mul_comm _ 2, Nat.two_mul_div_two_of_even he, he.neg_one_pow]
          linear_combination -(δ:K) * φ f.discr * hsg
    _ = (δ:K) * (-1 : K)^(f.natDegree/2) * U * (φ (squareFactor f j))^2 := by
          rw [discr_normalized φ h hs he hj]
          unfold U
          ring

end TaylorGalois.Reciprocal.Edge

import TaylorGalois.Reciprocal

/-! # No factorization into three nonconstant polynomials -/

namespace TaylorGalois.Reciprocal.TwoEdge
open Polynomial

variable {K : Type*} [Field K] {v : DiscreteOrder K} {j : ℕ} {g h : K[X]}

/-- A two-edge profile cannot be the product of three positive-degree
polynomials. In particular, if the two factors exist they are themselves
irreducible. No assumption on the size of the two edge lengths is needed. -/
theorem no_three {l : K[X]} (hf : TwoEdge v ((g*h)*l) j)
    (hg : 0 < g.natDegree) (hh : 0 < h.natDegree) (hl : 0 < l.natDegree) : False := by
  have hf₁ : TwoEdge v (g*(h*l)) j := by rwa [← mul_assoc]
  have hf₂ : TwoEdge v (h*(g*l)) j := by rwa [mul_left_comm]
  obtain ⟨i, _, _, hi, _, hgi, _, _⟩ := hf₁.factor_minima
  obtain ⟨k, _, _, hk, _, hhk, _, _⟩ := hf₂.factor_minima
  obtain ⟨r, s, _, hr, hs, hgr, hls, hval⟩ := hf.factor_minima
  have hprod := v.bottom_mul hi hk (by
    intro x y _ hx hy
    rw [hgi _ hx, hhk _ hy])
  have hre := hgr _ hprod.1
  rw [← hre, hprod.2] at hval
  have hc := hf.constant_ne
  have hcv := hf.constant_val
  have hlv := hf.leading_nonpos
  have ec : ((g*h)*l).coeff 0 = g.coeff 0 * h.coeff 0 * l.coeff 0 := by simp [coeff_mul]
  rw [ec] at hc hcv
  obtain ⟨hghc, hlc⟩ := mul_ne_zero_iff.mp hc
  obtain ⟨hgc, hhc⟩ := mul_ne_zero_iff.mp hghc
  obtain ⟨hghn, hln⟩ := mul_ne_zero_iff.mp hf.ne_zero
  obtain ⟨hgn, hhn⟩ := mul_ne_zero_iff.mp hghn
  rw [v.mul hghc hlc, v.mul hgc hhc] at hcv
  rw [leadingCoeff_mul, v.mul (leadingCoeff_ne_zero.mpr hghn) (leadingCoeff_ne_zero.mpr hln),
    leadingCoeff_mul, v.mul (leadingCoeff_ne_zero.mpr hgn) (leadingCoeff_ne_zero.mpr hhn)] at hlv
  have gap : ∀ (m : K[X]) (a : ℕ), 0 < m.natDegree → m.coeff 0 ≠ 0 →
      m ≠ 0 → v.Bottom m a → (∀ t, v.Bottom m t → t = a) →
      2 * v.val (m.coeff a) < v.val (m.coeff 0) + v.val m.leadingCoeff := by
    intro m a hm hc₀ hm₀ ha hu
    have hn := leadingCoeff_ne_zero.mpr hm₀
    rw [← coeff_natDegree] at hn ⊢
    have hc' := ha.2 _ hc₀
    have hn' := ha.2 _ hn
    by_contra! he
    have hleft := hu 0 ⟨hc₀, fun t ht => le_trans (by omega) (ha.2 t ht)⟩
    have hright := hu m.natDegree ⟨hn, fun t ht => le_trans (by omega) (ha.2 t ht)⟩
    omega
  have h₁ := gap g i hg hgc hgn hi hgi
  have h₂ := gap h k hh hhc hhn hk hhk
  have h₃ := gap l s hl hlc hln hs hls
  omega

theorem left_irreducible (hf : TwoEdge v (g*h) j)
    (hg : 0 < g.natDegree) (hh : 0 < h.natDegree) : Irreducible g := by
  refine ⟨fun hu => (ne_of_gt (natDegree_pos_iff_degree_pos.mp hg))
    (isUnit_iff_degree_eq_zero.mp hu), ?_⟩
  intro a b e
  subst g
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hf.ne_zero).1
  by_cases ea : a.natDegree = 0
  · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha, ea]; simp))
  by_cases eb : b.natDegree = 0
  · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb, eb]; simp))
  exact (hf.no_three (Nat.pos_of_ne_zero ea) (Nat.pos_of_ne_zero eb) hh).elim

theorem both_irreducible (hf : TwoEdge v (g*h) j)
    (hg : 0 < g.natDegree) (hh : 0 < h.natDegree) : Irreducible g ∧ Irreducible h :=
  ⟨hf.left_irreducible hg hh, (show TwoEdge v (h*g) j by rwa [mul_comm]).left_irreducible hh hg⟩

end TaylorGalois.Reciprocal.TwoEdge

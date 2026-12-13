import TaylorGalois.SchinzelMirror
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The two possible coefficient shapes of a normalized mate

This is the elementary coefficient-square argument in A. Schinzel,
Colloquium Math. 9 (1962), p. 292, equation (5) and Cases I--II.
See `SchinzelMirror` for the source citation and its correction.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Schinzel
open Polynomial Finset

/-- A normalized polynomial of squared coefficient sum six and value zero at one
is either a `1,-2,1` trinomial or has four interior unit coefficients. -/
theorem norm_six_shape {A : ℕ} (hA : 0 < A) {G : ℤ[X]}
    (hm : G.Monic) (h0 : G.coeff 0 = 1) (hd : G.natDegree = A)
    (hv : G.eval 1 = 0) (hn : G.sum (fun _ a => a^2) = 6) :
    (∃ j : ℕ, 0 < j ∧ j < A ∧ G = numerator A j) ∨
    ∃ a b c d : ℕ, ∃ ε₁ ε₂ ε₃ ε₄ : ℤ,
      0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < A ∧
      ε₁^2 = 1 ∧ ε₂^2 = 1 ∧ ε₃^2 = 1 ∧ ε₄^2 = 1 ∧
      G = 1 + C ε₁*X^a + C ε₂*X^b + C ε₃*X^c + C ε₄*X^d + X^A := by
  classical
  have htop : G.coeff A = 1 := by rw [← hd]; exact hm.coeff_natDegree
  have hzmem : 0 ∈ G.support := mem_support_iff.mpr (by rw [h0]; norm_num)
  have hamem : A ∈ G.support := mem_support_iff.mpr (by rw [htop]; norm_num)
  let s := (G.support.erase 0).erase A
  have hzs : 0 ∉ s := by simp [s]
  have has : A ∉ s := by simp [s]
  have hamem' : A ∈ G.support.erase 0 := by simp [hA.ne', hamem]
  have hsupp : G.support = insert 0 (insert A s) := by
    dsimp [s]
    rw [Finset.insert_erase hamem', Finset.insert_erase hzmem]
  have hzs' : 0 ∉ insert A s := by simp [hA.ne, hzs]
  have hsint : ∀ i ∈ s, 0 < i ∧ i < A := by
    intro i hi
    have hh := Finset.mem_erase.mp hi
    have hh' := Finset.mem_erase.mp hh.2
    have hle := le_natDegree_of_mem_supp i hh'.2
    rw [hd] at hle
    omega
  have hsmem : ∀ i ∈ s, i ∈ G.support := by
    intro i hi
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
  have hsne : ∀ i ∈ s, G.coeff i ≠ 0 := fun i hi => mem_support_iff.mp (hsmem i hi)
  have hs4 : (∑ i ∈ s, G.coeff i^2) = 4 := by
    rw [sum_def, hsupp, Finset.sum_insert hzs', Finset.sum_insert has, h0, htop] at hn
    norm_num at hn
    omega
  have hrepr : G = 1 + (∑ i ∈ s, C (G.coeff i)*X^i) + X^A := by
    calc G = G.sum (fun i a => C a * X^i) := (sum_C_mul_X_pow_eq G).symm
      _ = _ := by
        rw [sum_def, hsupp, Finset.sum_insert hzs', Finset.sum_insert has, h0, htop]
        simp only [C_1, one_mul, pow_zero]
        ring
  by_cases hlarge : ∃ j ∈ s, G.coeff j^2 = 4
  · obtain ⟨j, hj, hj4⟩ := hlarge
    have hzero : (∑ i ∈ s.erase j, G.coeff i^2) = 0 := by
      have hh := Finset.sum_erase_add s (fun i => G.coeff i^2) hj
      rw [hs4, hj4] at hh
      omega
    have hallzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_hi : i ∈ s.erase j) => sq_nonneg (G.coeff i))).mp hzero
    have hsingle : s = {j} := by
      ext i
      constructor
      · intro hi
        by_cases hij : i = j
        · simp [hij]
        have hiz : G.coeff i = 0 := by
          have hh := hallzero i (Finset.mem_erase.mpr ⟨hij, hi⟩)
          exact sq_eq_zero_iff.mp hh
        exact False.elim (hsne i hi hiz)
      · intro hi
        simpa only [Finset.mem_singleton.mp hi] using hj
    have hexp : G = 1 + C (G.coeff j)*X^j + X^A := by
      simpa only [hsingle, Finset.sum_singleton] using hrepr
    have hc : G.coeff j = -2 := by
      rw [hexp] at hv
      simp only [eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X, one_pow,
        mul_one] at hv
      omega
    refine Or.inl ⟨j, (hsint j hj).1, (hsint j hj).2, ?_⟩
    rw [hexp, hc, numerator]
    simp only [map_neg, C_ofNat]
    ring
  · have hsone : ∀ i ∈ s, G.coeff i^2 = 1 := by
      intro i hi
      have hle : G.coeff i^2 ≤ 4 := by
        rw [← hs4]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (G.coeff j)) hi
      have hne : G.coeff i^2 ≠ 4 := fun hh => hlarge ⟨i, hi, hh⟩
      exact Int.sq_eq_one_of_sq_le_three (by omega) (hsne i hi)
    have hcard : s.card = 4 := by
      rw [Finset.sum_congr rfl hsone, Finset.sum_const, Nat.smul_one_eq_cast] at hs4
      exact_mod_cast hs4
    let e : Fin 4 ↪o ℕ := s.orderEmbOfFin hcard
    have hemem : ∀ i : Fin 4, e i ∈ s := fun i => Finset.orderEmbOfFin_mem s hcard i
    have hab : e 0 < e 1 := e.strictMono (by decide)
    have hbc : e 1 < e 2 := e.strictMono (by decide)
    have hcd : e 2 < e 3 := e.strictMono (by decide)
    have heq : s = {e 0, e 1, e 2, e 3} := by
      have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
      rw [← Finset.image_orderEmbOfFin_univ s hcard, huniv]
      simp [e]
    refine Or.inr ⟨e 0, e 1, e 2, e 3, G.coeff (e 0), G.coeff (e 1),
      G.coeff (e 2), G.coeff (e 3), (hsint _ (hemem 0)).1, hab, hbc, hcd,
      (hsint _ (hemem 3)).2, hsone _ (hemem 0), hsone _ (hemem 1),
      hsone _ (hemem 2), hsone _ (hemem 3), ?_⟩
    calc G = 1 + (∑ i ∈ s, C (G.coeff i)*X^i) + X^A := hrepr
      _ = _ := by
        rw [heq, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_singleton]
        ring

end TaylorGalois.Schinzel

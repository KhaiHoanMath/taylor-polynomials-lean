import TaylorGalois.ExponentialBasic
import TaylorGalois.ExponentialSquareClass
import TaylorGalois.DiscriminantTransport
import TaylorGalois.SchurExponential.Galois

/-! # Exact discriminants of exponential Taylor sections -/

noncomputable section
namespace TaylorGalois.Exponential
open Polynomial Finset SchurTruncatedExponential
open scoped Classical

/-- Schur's irreducibility theorem for every positive degree. -/
theorem sectionQ_irreducible {n : ℕ} (hn : 1 ≤ n) : Irreducible (sectionQ n) :=
  sch_irreducible_of n hn _ (sch_G_eq_truncatedExp n)

theorem sectionQ_separable {n : ℕ} (hn : 1 ≤ n) : (sectionQ n).Separable :=
  (sectionQ_irreducible hn).separable

/-- The exact discriminant, retaining its nonzero rational square factor. -/
theorem sectionQ_discr {n : ℕ} (hn : 1 ≤ n) :
    (sectionQ n).discr = squareClass n * ((n.factorial : ℚ)⁻¹^(n-1))^2 := by
  let f := sectionQ n
  let L := f.SplittingField
  have hs : f.Separable := sectionQ_separable hn
  have ht : (f.map (algebraMap ℚ L)).Splits := SplittingField.splits f
  have hc : Fintype.card (f.rootSet L) = n :=
    (card_rootSet_eq_natDegree hs ht).trans (sectionQ_natDegree n)
  let e : Fin n ≃ f.rootSet L := (Fintype.equivFinOfCardEq hc).symm
  let v : Fin n → L := fun i => (e i).val
  have hv : schG L n = ∏ i, (X-C (v i)) :=
    sch_prod_roots n f (sch_G_eq_truncatedExp n) hs L ht e
  have hd : (Matrix.vandermonde v).det^2 =
      (-1:L)^(∑ k ∈ range n,k) * (n.factorial:L)^n := by
    rw [Matrix.det_vandermonde, sch_delta_sq v hv, sch_P_eq]
  have hsum : (∑ k ∈ range n,k) = n*(n-1)/2 := by
    rw [Finset.sum_range_id]
  have hf := Sign.map_discr_eq_vandermonde (algebraMap ℚ L) f
    (sectionQ_natDegree n) (by omega) v (DiscriminantTransport.root_factorization hs ht e)
  apply (algebraMap ℚ L).injective
  rw [show (algebraMap ℚ L) (sectionQ n).discr =
      ((algebraMap ℚ L) (sectionQ n).leadingCoeff^(n-1) *
        (Matrix.vandermonde v).det)^2 from hf]
  rw [mul_pow, hd, hsum, sectionQ_leadingCoeff]
  simp only [squareClass, map_mul, map_pow, map_neg, map_one, map_natCast, map_inv₀]
  ring

/-- Base change preserves the discriminant formula over every characteristic-zero field. -/
theorem sectionPoly_discr (F : Type*) [Field F] [CharZero F] {n : ℕ} (hn : 1 ≤ n) :
    (sectionPoly F n).discr = (squareClass n : F) * ((n.factorial : F)⁻¹^(n-1))^2 := by
  rw [sectionPoly, DiscriminantTransport.map_discr (algebraMap ℚ F)
    (by rw [sectionQ_natDegree]; omega), sectionQ_discr hn]
  simp

/-- The usual closed formula for the unscaled exponential section. -/
theorem sectionQ_discr_div {n : ℕ} (hn : 2 ≤ n) :
    (sectionQ n).discr = (-1:ℚ)^(n*(n-1)/2) / (n.factorial:ℚ)^(n-2) := by
  rw [sectionQ_discr (by omega), squareClass, ← pow_mul]
  have he : (n-1)*2 = n+(n-2) := by omega
  rw [he, pow_add]
  simp only [inv_pow]
  have hc : (n.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

/-- The manuscript's exact discriminant of the monic integral normalization. -/
theorem monic_section_discr {n : ℕ} (hn : 1 ≤ n) :
    (C (n.factorial:ℚ) * sectionQ n).discr = squareClass n := by
  let f := sectionQ n
  let L := f.SplittingField
  have hs : f.Separable := sectionQ_separable hn
  have ht : (f.map (algebraMap ℚ L)).Splits := SplittingField.splits f
  have hc : Fintype.card (f.rootSet L) = n :=
    (card_rootSet_eq_natDegree hs ht).trans (sectionQ_natDegree n)
  let e : Fin n ≃ f.rootSet L := (Fintype.equivFinOfCardEq hc).symm
  let v : Fin n → L := fun i => (e i).val
  have hv : schG L n = ∏ i, (X-C (v i)) :=
    sch_prod_roots n f (sch_G_eq_truncatedExp n) hs L ht e
  have hd : (Matrix.vandermonde v).det^2 =
      (-1:L)^(n*(n-1)/2) * (n.factorial:L)^n := by
    rw [Matrix.det_vandermonde, sch_delta_sq v hv, sch_P_eq, Finset.sum_range_id]
  change (C (n.factorial:ℚ) * truncatedExp n).discr = squareClass n
  rw [← sch_G_eq_truncatedExp]
  apply (algebraMap ℚ L).injective
  have hg := Sign.map_discr_eq_vandermonde (algebraMap ℚ L) (schG ℚ n)
    (sch_G_monic n).2 (by omega) v (by
      rw [sch_map_G, (sch_G_monic n).1.leadingCoeff, map_one, C_1, one_mul]
      exact hv)
  rw [(sch_G_monic n).1.leadingCoeff, map_one, one_pow, one_mul, hd] at hg
  simpa [squareClass] using hg

end TaylorGalois.Exponential

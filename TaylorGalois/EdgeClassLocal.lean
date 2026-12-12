import TaylorGalois.EdgeClassDiscr
import TaylorGalois.EdgeClassReduction
import TaylorGalois.ReciprocalCharacters
import TaylorGalois.ReciprocalScaling
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-!
# Local square classes for reciprocal rows

Let the exceptional coefficient have index j and put k = n−j. For j and k
odd, the discriminant has local unit class `(-1)^(n/2−1) j k`. The argument
works directly with valuations in the splitting field and the normalized
Euler derivative. It needs no assumptions on the Galois group.
-/

namespace TaylorGalois.Reciprocal

open Polynomial NumberField

variable {p j : ℕ} {f : ℚ[X]} {δ : ℤ}

namespace Edge

theorem scaled_of_twoEdge [Fact p.Prime] (h : TwoEdge (pOrder p) f j)
    (hj : j < f.natDegree)
    {K : Type*} [Field K] (φ : ℚ →+* K) {v : DiscreteOrder K} {e : ℤ} (he : 0 < e)
    (hv : ∀ r : ℚ, r ≠ 0 → v.val (φ r) = e * padicValRat p r) :
    Scaled v (f.map φ) j e := by
  have hd := natDegree_map_eq_of_injective φ.injective f
  have hl : f.coeff f.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr h.ne_zero
  have hvl := h.integral _ hj.ne' hl
  rw [coeff_natDegree] at hvl
  have hvl' : padicValRat p f.leadingCoeff = 0 := le_antisymm h.leading_nonpos hvl
  have hv₀ : padicValRat p (f.coeff 0) = 0 := h.constant_val
  have hvj : padicValRat p (f.coeff j) = -1 := h.special_val
  refine ⟨he, h.special_pos, hj.trans_eq hd.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_map]
    exact (map_ne_zero_iff φ φ.injective).mpr h.constant_ne
  · rw [coeff_map, hv _ h.constant_ne, hv₀, mul_zero]
  · rw [leadingCoeff_map_of_injective φ.injective, hv _ (leadingCoeff_ne_zero.mpr h.ne_zero),
      hvl', mul_zero]
  · rw [coeff_map]
    exact (map_ne_zero_iff φ φ.injective).mpr h.special_ne
  · rw [coeff_map, hv _ h.special_ne, hvj, mul_neg_one]
  · intro i hi hij
    rw [mem_support_iff, coeff_map, map_ne_zero_iff φ φ.injective] at hi
    rw [coeff_map, hv _ hi]
    exact mul_nonneg he.le (h.integral i hij hi)

end Edge

/-- The local square test for any rational polynomial satisfying the two-edge
condition. The rational square hypothesis is imposed on the twisted discriminant. -/
theorem local_square [hp : Fact p.Prime] (h : TwoEdge (pOrder p) f j)
    (hl : f.natDegree < p) (hj : Odd j) (hk : Odd (f.natDegree - j))
    (hδ : ¬(p:ℤ) ∣ δ) (hsq : IsSquare ((δ:ℚ) * f.discr)) :
    ∃ z : ZMod p, z ≠ 0 ∧ (δ : ZMod p) * (edgeClass f.natDegree j : ZMod p) = z^2 := by
  let K := f.SplittingField
  let φ := algebraMap ℚ K
  have : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨P,hP⟩ := prime_above K hp.out
  let v := orderOfValuation (P.valuation K)
  let e := v.val (p : K)
  have he : 0 < e := order_p_pos P hp.out hP
  have hv : ∀ x : ℚ, x ≠ 0 → v.val (φ x) = e * padicValRat p x :=
    scaled_order K P hp.out hP
  have hjn : j < f.natDegree := Nat.sub_pos_iff_lt.mp hk.pos
  have hf := Edge.scaled_of_twoEdge h hjn φ he hv
  have hs : (f.map φ).Splits := SplittingField.splits f
  have hen : Even f.natDegree := by
    simpa only [Nat.add_sub_of_le hjn.le] using hj.add_odd hk
  obtain ⟨r,hr⟩ := Edge.normalized_square φ hf hs hen hj hsq
  have hroot := hf.product_residue hs
  rw [natDegree_map_eq_of_injective φ.injective] at hroot
  have hh := (DiscreteOrder.Red.refl v ((δ * (-1)^(f.natDegree/2) : ℤ) : K)).mul_int hroot
  rw [← hr] at hh
  exact Edge.remove_even_powers hδ hl hj hk (Edge.square_mod_of_scaled φ he hv hh)

/-- The form needed for the sieve in Theorem B. -/
theorem Witness.local_square {a : ℤ} {b n : ℕ} {u : ℕ → ℚ} (w : Witness a b n p j)
    (hu : ∀ i ≤ n, u i ≠ 0) (hv : ∀ i ≤ n, padicValRat p (u i) = 0)
    (hj : Odd j) (hn : Even n) (hδ : ¬(p:ℤ) ∣ δ)
    (hsq : IsSquare ((δ:ℚ) * (row a b n u).discr)) :
    ∃ z : ZMod p, z ≠ 0 ∧ (δ : ZMod p) * (edgeClass n j : ZMod p) = z^2 := by
  let : Fact p.Prime := ⟨w.prime⟩
  have hk : Odd (n-j) := by
    have := w.le
    obtain ⟨m,hm⟩ := hn
    obtain ⟨r,hr⟩ := hj
    exact ⟨m-r-1, by omega⟩
  have hd := w.degree hu
  have hh := Reciprocal.local_square (w.twoEdge hu hv) (hd.trans_lt w.large) hj
    (by rwa [hd]) hδ hsq
  rwa [hd] at hh

/-- The corresponding Legendre-symbol constraint, with no local premise. -/
theorem Witness.symbol_of_discr {a d : ℤ} {b n t : ℕ} {u : ℕ → ℚ}
    (w : Witness a b n p j)
    (hu : ∀ i ≤ n, u i ≠ 0) (hv : ∀ i ≤ n, padicValRat p (u i) = 0)
    (hj : Odd j) (hn : Even n) (hδ : ¬(p:ℤ) ∣ δ)
    (hsq : IsSquare ((δ:ℚ) * (row a b n u).discr))
    (he : δ * discSign n * a * (a + b*(n:ℤ)) = d * (t:ℤ)^2) :
    primeSymbol d p = 1 := by
  have hn' : 2 ≤ n := by
    have := w.le
    have := w.pos
    obtain ⟨m,hm⟩ := hn
    omega
  exact w.symbol_test hn' he (w.local_square hu hv hj hn hδ hsq)

end TaylorGalois.Reciprocal

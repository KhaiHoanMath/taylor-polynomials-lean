import TaylorGalois.Newton
import TaylorGalois.PositiveRoot
import TaylorGalois.ReciprocalScaling
import TaylorGalois.ReciprocalRow
import TaylorGalois.Ramification
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-! # A denominator of a Newton slope divides the Galois group order -/

open Polynomial NumberField
namespace TaylorGalois.Reciprocal

/-- A single initial edge, allowing later coefficients at the same height. -/
structure LeftEdge (p : ℕ) (f : ℚ[X]) (j : ℕ) : Prop where
  constant_ne : f.coeff 0 ≠ 0
  constant_val : padicValRat p (f.coeff 0) = 0
  special_ne : f.coeff j ≠ 0
  special_val : padicValRat p (f.coeff j) = -1
  other : ∀ i, i ≠ j → f.coeff i ≠ 0 →
    0 ≤ padicValRat p (f.coeff i) ∨ (j < i ∧ -1 ≤ padicValRat p (f.coeff i))

theorem LeftEdge.dvd_index {p j : ℕ} [hp : Fact p.Prime] {f : ℚ[X]}
    (h : LeftEdge p f j)
    (K : Type*) [Field K] [NumberField K]
    (hs : (f.map (algebraMap ℚ K)).Splits)
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hP : ∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m)
    (e : ℕ) (he : 0 < e) (hv : (orderOfValuation (P.valuation K)).val (p : K) = e) :
    j ∣ e := by
  let v := orderOfValuation (P.valuation K)
  let g := f.map (algebraMap ℚ K)
  have hv' (i : ℕ) (hi : f.coeff i ≠ 0) :
      v.val (g.coeff i) = (e : ℤ) * padicValRat p (f.coeff i) := by
    rw [show g = f.map (algebraMap ℚ K) from rfl, coeff_map]
    change (orderOfValuation (P.valuation K)).val (f.coeff i : K) =
      (e : ℤ) * padicValRat p (f.coeff i)
    rw [scaled_order K P hp.out hP _ hi, hv]
  have hn (i : ℕ) : g.coeff i ≠ 0 ↔ f.coeff i ≠ 0 := by simp [g]
  have hc := (hn 0).mpr h.constant_ne
  have hj := (hn j).mpr h.special_ne
  have hv₀ : v.val (g.coeff 0) = 0 := by rw [hv' 0 h.constant_ne, h.constant_val, mul_zero]
  have hvj : v.val (g.coeff j) = -(e:ℤ) := by rw [hv' j h.special_ne, h.special_val, mul_neg_one]
  obtain ⟨x,hr,hx,hx'⟩ := exists_positive_root v hs hc hv₀ hj (by rw [hvj]; omega)
  refine left_index_dvd_of_root v hc hv₀ hj hvj ?_ hr hx hx'
  intro i hi hne
  rw [hv' i ((hn i).mp hne)]
  rcases h.other i hi ((hn i).mp hne) with h'|⟨hlt,h'⟩
  · exact .inl (mul_nonneg (Int.natCast_nonneg _) h')
  · exact .inr ⟨hlt, by simpa using mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg e)⟩

theorem LeftEdge.dvd_order {p j : ℕ} [hp : Fact p.Prime] {f : ℚ[X]}
    (h : LeftEdge p f j)
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (hs : (f.map (algebraMap ℚ K)).Splits) : j ∣ Nat.card Gal(K/ℚ) := by
  obtain ⟨P,hP,e,he,hd,hv⟩ := index_dvd_order K hp.out
  exact (h.dvd_index K hs P hP e he hv).trans hd

theorem LeftEdge.dvd_relative {p j : ℕ} [hp : Fact p.Prime] {f : ℚ[X]}
    (h : LeftEdge p f j)
    (F : Type*) [Field F] [NumberField F]
    (K : Type*) [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (hu : ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ P.asIdeal ^ 2)
    (hs : (f.map (algebraMap ℚ K)).Splits) : j ∣ Nat.card Gal(K/F) := by
  obtain ⟨P,hP,e,he,hd,hv⟩ := index_dvd_relative F K hp.out hu
  exact (h.dvd_index K hs P hP e he hv).trans hd

theorem TwoEdge.dvd_order {p j : ℕ} [Fact p.Prime] {f : ℚ[X]}
    (h : TwoEdge (pOrder p) f j)
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (hs : (f.map (algebraMap ℚ K)).Splits) : j ∣ Nat.card Gal(K/ℚ) := by
  have he : LeftEdge p f j :=
    ⟨h.constant_ne, h.constant_val, h.special_ne, h.special_val,
      fun i hi hne => .inl (h.integral i hi hne)⟩
  exact he.dvd_order K hs

theorem TwoEdge.dvd_gal {p j : ℕ} [Fact p.Prime] {f : ℚ[X]}
    (h : TwoEdge (pOrder p) f j) : j ∣ Nat.card f.Gal := by
  let K := f.SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal f
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  exact h.dvd_order K (SplittingField.splits f)

end TaylorGalois.Reciprocal

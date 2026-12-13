import TaylorGalois.FactorialPowers
import TaylorGalois.FactorialValuation
import TaylorGalois.NewtonOrder
import TaylorGalois.InertiaGroups

/-!
# Large prime divisors of factorial-section Galois groups

At a prime `n/2 < p <= n` larger than `k`, the left Newton slope has
reduced denominator `p`. The ramification-index argument below works in
wild as well as tame extensions and over every base field unramified at p.
-/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial NumberField Reciprocal

variable {p k n : ℕ} {ε : ℕ → ℚ}

theorem factorial_valuation_below_twice_prime (hp : p.Prime) {j : ℕ} (hj : j < 2*p) :
    padicValNat p j.factorial = if p ≤ j then 1 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [factorial_valuation_div]
  by_cases h : p ≤ j
  · have hd : j/p=1 := Nat.div_eq_of_lt_le (by simpa using h) (by simpa using hj)
    simp [h, hd]
  · simp [h, Nat.div_eq_of_lt (by omega : j < p)]

theorem sectionPoly_large_prime_val (hp : p.Prime) (hε : Signs ε) (hu : n < 2*p)
    {j : ℕ} (hj : j ≤ n) :
    padicValRat p ((sectionPoly k n ε).coeff j) = if p ≤ j then -(k : ℤ) else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [sectionPoly_coeff_val hε hj, factorial_valuation_below_twice_prime hp (hj.trans_lt hu)]
  split_ifs <;> simp

private theorem index_dvd (hp : p.Prime) (hε : Signs ε)
    (hk : 0 < k) (hkp : k < p) (hl : p ≤ n) (hu : n < 2*p)
    (K : Type*) [Field K] [NumberField K]
    (hs : ((sectionPoly k n ε).map (algebraMap ℚ K)).Splits)
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hP : ∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m)
    (e : ℕ) (he : 0 < e) (hv : (orderOfValuation (P.valuation K)).val (p : K) = e) :
    p ∣ e := by
  let : Fact p.Prime := ⟨hp⟩
  let v := orderOfValuation (P.valuation K)
  let f := sectionPoly k n ε
  let g := f.map (algebraMap ℚ K)
  have vo (i : ℕ) (hi : f.coeff i ≠ 0) :
      v.val (g.coeff i) = (e : ℤ) * padicValRat p (f.coeff i) := by
    rw [show g = f.map (algebraMap ℚ K) from rfl, coeff_map]
    change (orderOfValuation (P.valuation K)).val (f.coeff i : K) = _
    rw [scaled_order K P hp hP _ hi, hv]
  have hc : f.coeff 0 ≠ 0 := sectionPoly_coeff_ne hε (Nat.zero_le _)
  have hj : f.coeff p ≠ 0 := sectionPoly_coeff_ne hε hl
  have hcm : g.coeff 0 ≠ 0 := by simpa [g] using hc
  have hjm : g.coeff p ≠ 0 := by simpa [g] using hj
  have hv0 : v.val (g.coeff 0) = 0 := by
    rw [vo 0 hc]
    simp [f, sectionPoly_large_prime_val hp hε hu (Nat.zero_le _), hp.ne_zero]
  have hvp : v.val (g.coeff p) = -((e*k : ℕ) : ℤ) := by
    rw [vo p hj]
    simp [f, sectionPoly_large_prime_val hp hε hu hl, Nat.cast_mul]
  obtain ⟨x,hr,hx,hx'⟩ := exists_positive_root v hs hcm hv0 hjm
    (by rw [hvp]; have := Nat.mul_pos he hk; omega)
  have hd : p ∣ e*k := by
    apply left_index_dvd_of_root v hcm hv0 hjm hvp ?_ hr hx hx'
    intro i hip hgi
    have hfi : f.coeff i ≠ 0 := by simpa [g] using hgi
    have hin : i ≤ n := by
      by_contra hi
      exact hfi (by simp [f, sectionPoly_coeff, hi])
    rw [vo i hfi]
    have hh := sectionPoly_large_prime_val hp hε hu hin (k := k)
    by_cases hpi : p ≤ i
    · right
      refine ⟨by omega, ?_⟩
      simp [f, hh, hpi, Nat.cast_mul]
    · left
      simp [f, hh, hpi]
  exact (hp.dvd_mul.mp hd).resolve_right (Nat.not_dvd_of_pos_of_lt hk hkp)

/-- Absolute Galois order divisibility, with no irreducibility assumption. -/
theorem prime_dvd_galois_order (hp : p.Prime) (hε : Signs ε)
    (hk : 0 < k) (hkp : k < p) (hl : p ≤ n) (hu : n < 2*p) :
    p ∣ Nat.card (sectionPoly k n ε).Gal := by
  let f := sectionPoly k n ε
  let K := f.SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal f
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨P,hP,e,he,hd,hv⟩ := index_dvd_order K hp
  exact (index_dvd hp hε hk hkp hl hu K (SplittingField.splits f) P hP e he hv).trans hd

/-- The relative group retains the prime divisor if the coefficient field is
unramified at that prime. -/
theorem prime_dvd_relative_order (F : Type*) [Field F] [NumberField F]
    (hp : p.Prime) (hε : Signs ε) (hk : 0 < k) (hkp : k < p) (hl : p ≤ n) (hu : n < 2*p)
    (hF : ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ P.asIdeal ^ 2) :
    p ∣ Nat.card ((sectionPoly k n ε).map (algebraMap ℚ F)).Gal := by
  let f := (sectionPoly k n ε).map (algebraMap ℚ F)
  let K := f.SplittingField
  have : NumberField K := NumberField.of_module_finite F K
  have : Normal F K := SplittingField.instNormal f
  have : IsGalois F K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨P,hP,e,he,hd,hv⟩ := index_dvd_relative F K hp hF
  have hs : ((sectionPoly k n ε).map (algebraMap ℚ K)).Splits := by
    have hs := SplittingField.splits f
    dsimp [f] at hs
    rw [map_map, ←IsScalarTower.algebraMap_eq] at hs
    exact hs
  exact (index_dvd hp hε hk hkp hl hu K hs P hP e he hv).trans hd

end TaylorGalois.Factorial

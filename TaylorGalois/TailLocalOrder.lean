import TaylorGalois.ReciprocalScaling
import TaylorGalois.EdgeClassOrder
import TaylorGalois.NormalPlaces

/-! # Additive-order helpers at primes of a number field -/

noncomputable section
namespace TaylorGalois.Tail
open NumberField IsDedekindDomain WithZero Reciprocal

variable {K : Type*} [Field K] [NumberField K]

theorem order_nonneg_integral (P : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    0 ≤ (orderOfValuation (P.valuation K)).val (a : K) := by
  by_cases ha : a = 0
  · simp [ha, orderOfValuation]
  have hn : P.valuation K (a : K) ≠ 0 :=
    (P.valuation K).ne_zero_iff.mpr (by exact_mod_cast ha)
  have h := (log_le_log hn one_ne_zero).mpr (P.valuation_le_one a)
  rw [log_one] at h
  exact neg_nonneg.mpr h

theorem order_eq_zero_of_not_mem (P : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K}
    (ha : a ∉ P.asIdeal) : (orderOfValuation (P.valuation K)).val (a : K) = 0 := by
  change -(P.valuation K (a : K)).log = 0
  rw [(P.valuation_eq_one_iff_notMem (K := K)).mpr ha, log_one, neg_zero]

theorem order_pos_of_mem (P : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K}
    (ha : a ∈ P.asIdeal) (ha0 : a ≠ 0) :
    0 < (orderOfValuation (P.valuation K)).val (a : K) := by
  have hn : P.valuation K (a : K) ≠ 0 :=
    (P.valuation K).ne_zero_iff.mpr (by exact_mod_cast ha0)
  have h := (log_lt_log hn one_ne_zero).mpr ((P.valuation_lt_one_iff_mem (K := K) a).mpr ha)
  rw [log_one] at h
  exact neg_pos.mpr h

theorem valuation_le_one_of_order_nonneg (P : HeightOneSpectrum (𝓞 K)) {a : K}
    (ha : 0 ≤ (orderOfValuation (P.valuation K)).val a) : P.valuation K a ≤ 1 := by
  by_cases hz : a = 0
  · simp [hz]
  apply (log_le_log ((P.valuation K).ne_zero_iff.mpr hz) one_ne_zero).mp
  rw [log_one]
  exact neg_nonneg.mp ha

omit [NumberField K] in
theorem nat_mem_place_iff {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum (𝓞 K))
    (hP : (p : 𝓞 K) ∈ P.asIdeal) (a : ℕ) :
    (a : 𝓞 K) ∈ P.asIdeal ↔ p ∣ a := by
  have h := Places.over_span hp P.asIdeal hP
  have he : (a : 𝓞 K) ∈ P.asIdeal ↔ (a : ℤ) ∈ P.asIdeal.under ℤ := by
    simp
  rw [he, h, Ideal.mem_span_singleton]
  exact Int.natCast_dvd_natCast

theorem order_int_scaled {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum (𝓞 K))
    (hP : (p : 𝓞 K) ∈ P.asIdeal) (a : ℤ) (ha : a ≠ 0) :
    (orderOfValuation (P.valuation K)).val (a : K) =
      (orderOfValuation (P.valuation K)).val (p : K) * padicValInt p a := by
  have h := scaled_order K P hp (nat_mem_place_iff hp P hP) (a : ℚ)
    (by exact_mod_cast ha)
  simpa only [Rat.cast_intCast, padicValRat.of_int] using h

theorem order_int_odd (P : HeightOneSpectrum (𝓞 K)) (hP : (2 : 𝓞 K) ∈ P.asIdeal)
    {a : ℤ} (ha : Odd a) : (orderOfValuation (P.valuation K)).val (a : K) = 0 := by
  have hn : ¬ (2 : ℤ) ∣ a := by
    obtain ⟨b, hb⟩ := ha
    rintro ⟨c, hc⟩
    omega
  have ha0 : a ≠ 0 := fun he => hn (he ▸ dvd_zero 2)
  rw [order_int_scaled Nat.prime_two P hP a ha0, padicValInt.eq_zero_of_not_dvd hn,
    Nat.cast_zero, mul_zero]

theorem order_int_four_add_two (P : HeightOneSpectrum (𝓞 K))
    (hP : (2 : 𝓞 K) ∈ P.asIdeal) (a : ℤ) :
    (orderOfValuation (P.valuation K)).val ((4*a+2 : ℤ) : K) =
      (orderOfValuation (P.valuation K)).val (2 : K) := by
  let v := orderOfValuation (P.valuation K)
  have hn : (2*a+1 : ℤ) ≠ 0 := by omega
  have he : ((4*a+2 : ℤ) : K) = 2*((2*a+1 : ℤ) : K) := by push_cast; ring
  rw [he, v.mul (by norm_num) (by exact_mod_cast hn),
    order_int_odd P hP (show Odd (2*a+1 : ℤ) from ⟨a, rfl⟩), add_zero]

theorem order_int_dvd_lower (P : HeightOneSpectrum (𝓞 K)) {a : ℤ} {r : ℕ}
    (ha : a ≠ 0) (hd : (2 : ℤ)^r ∣ a) :
    (r : ℤ)*(orderOfValuation (P.valuation K)).val (2 : K) ≤
      (orderOfValuation (P.valuation K)).val (a : K) := by
  let v := orderOfValuation (P.valuation K)
  obtain ⟨b, rfl⟩ := hd
  have hb : b ≠ 0 := right_ne_zero_of_mul ha
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    v.mul (pow_ne_zero r (by norm_num)) (by exact_mod_cast hb), v.pow_eq (by norm_num)]
  exact le_add_of_nonneg_right (v.int_integral b (by exact_mod_cast hb))

end TaylorGalois.Tail

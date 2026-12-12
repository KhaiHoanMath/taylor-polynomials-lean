import TaylorGalois.PrimeSupplySubprogression
import TaylorGalois.PrimeSupplyRows

/-!
# Sharper upper bounds on subprogressions

Raising the product to a small integer power retains the fractional
saving from Legendre's bound. The square suffices in general. The
fourth power is useful when the step has no prime factors below five.
-/

namespace TaylorGalois.PrimeSupply
open Nat Finset Reciprocal

variable {a : ℤ} {b n q d L D P k e : ℕ}

private theorem factorial_power (he : 0 < e) (hP : 0 < P) (hdiv : L ! ∣ d ^ L * P)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ d → p ^ (k * (L !).factorization p) ∣ e ^ L) :
    (L !) ^ k ∣ e ^ L * P ^ k := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    ← hp.pow_dvd_iff_le_factorization (by positivity)]
  by_cases hd : p ∣ d
  · exact dvd_mul_of_dvd_left (hsupp p hp hd) _
  · apply dvd_mul_of_dvd_right
    rw [Nat.mul_comm, pow_mul]
    apply pow_dvd_pow_of_dvd
    apply ((hp.coprime_iff_not_dvd.mpr hd).pow_left _ |>.pow_right L).dvd_of_dvd_mul_left
    exact dvd_trans ((hp.pow_dvd_iff_le_factorization (factorial_ne_zero L)).mpr le_rfl) hdiv

private theorem support_square (L d p : ℕ) (hp : p.Prime) (hd : p ∣ d) :
    p ^ (2 * (L !).factorization p) ∣ (2 * d) ^ L := by
  have hv := factorization_factorial_le_div_pred hp L
  have hle := hv.trans (Nat.div_le_self _ _)
  by_cases he : p = 2
  · subst p
    apply Nat.pow_dvd_of_le_of_pow_dvd (Nat.mul_le_mul_left 2 hle)
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by rw [sq]; exact Nat.mul_dvd_mul_left 2 hd) _
  have hp3 : 2 ≤ p - 1 := by have := hp.two_le; omega
  have hh := (Nat.mul_le_mul hp3 hv).trans (Nat.mul_div_le L (p - 1))
  exact Nat.pow_dvd_of_le_of_pow_dvd hh (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right hd _) L)

theorem support_fourth (L : ℕ) (h : d.Coprime 6) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ d) : p ^ (4 * (L !).factorization p) ∣ d ^ L := by
  have hp5 : 4 ≤ p - 1 := by
    have hnd := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd h)
    by_contra! hlt
    have hl := hp.two_le
    have hu : p ≤ 4 := by omega
    rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with rfl | rfl | rfl
    · exact hnd (by decide)
    · exact hnd (by decide)
    · exact (by decide : ¬ Nat.Prime 4) hp
  have hv := factorization_factorial_le_div_pred hp L
  have hh := (Nat.mul_le_mul hp5 hv).trans (Nat.mul_div_le L (p - 1))
  exact Nat.pow_dvd_of_le_of_pow_dvd hh (pow_dvd_pow_of_dvd hd L)

private theorem factorial_exp (L : ℕ) : L ^ L ≤ 3 ^ L * L ! := by
  have h := Real.pow_div_factorial_le_exp L (by positivity) L
  have h' : Real.exp L ≤ 3 ^ L := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le L
  have hx := (div_le_iff₀ (by positivity : 0 < ((L ! : ℕ) : ℝ))).mp (h.trans h')
  exact_mod_cast hx

theorem large_factors_power_of_prod (he : 0 < e)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ d → p ^ (k * (L !).factorization p) ∣ e ^ L)
    (hterms : ∀ i < L, 0 < (a + (d : ℤ) * i).natAbs )
    (hprod : (∏ i ∈ range L, (a + (d : ℤ) * i).natAbs) ≤ D * L !)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ L < p ∧ ∃ i < L, (p : ℤ) ∣ a + (d : ℤ) * i) :
    (∏ p ∈ s, p) ^ k ≤ e ^ L * D ^ k := by
  let f := fun i : ℕ => (a + (d : ℤ) * i).natAbs
  let P := ∏ i ∈ range L, f i
  have hs' : ∏ p ∈ s, p ∣ P := by
    apply prod_primes_dvd _ fun p hp => (hs p hp).1.prime
    intro p hp
    obtain ⟨-, -, i, hi, hpi⟩ := hs p hp
    exact dvd_trans (Int.natCast_dvd.mp hpi) (dvd_prod_of_mem f (mem_range.mpr hi))
  have hcop : (∏ p ∈ s, p).Coprime (L !) := by
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨hpr, hl, -⟩ := hs p hp
    exact hpr.coprime_iff_not_dvd.mpr (mt hpr.dvd_factorial.mp hl.not_ge)
  have hP : 0 < P := prod_pos fun i hi => hterms i (mem_range.mp hi)
  have hf := factorial_power he hP (step_factorial a d L) hsupp
  have hh := ((hcop.pow_left k).pow_right k).mul_dvd_of_dvd_of_dvd
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hs' k) _) hf
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (factorial_pos L) k)
  apply le_trans (Nat.le_of_dvd (by positivity) hh)
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod k))
  rw [mul_pow _ (L !), Nat.mul_assoc]


theorem large_factors_power (he : 0 < e)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ d → p ^ (k * (L !).factorization p) ∣ e ^ L)
    (hterms : ∀ i < L, 0 < (a + (d : ℤ) * i).natAbs ∧ (a + (d : ℤ) * i).natAbs ≤ D * L)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ L < p ∧ ∃ i < L, (p : ℤ) ∣ a + (d : ℤ) * i) :
    (∏ p ∈ s, p) ^ k ≤ (e * (D * 3) ^ k) ^ L := by
  let f := fun i : ℕ => (a + (d : ℤ) * i).natAbs
  let P := ∏ i ∈ range L, f i
  have hprod : P ≤ (D * 3) ^ L * L ! := by
    calc
      _ ≤ ∏ _i ∈ range L, (D * L) := prod_le_prod' fun i hi => (hterms i (mem_range.mp hi)).2
      _ = D ^ L * L ^ L := by rw [prod_const, card_range, mul_pow]
      _ ≤ _ := by rw [mul_pow D 3, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (factorial_exp L)
  apply le_trans (large_factors_power_of_prod he hsupp (fun i hi => (hterms i hi).1) hprod hs)
  rw [mul_pow e, ← pow_mul, ← pow_mul, Nat.mul_comm L k]

theorem progression_cost (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hq : 0 < q)
    (hqn : q ∣ n) (hD : a.natAbs + b * n ≤ D * (n / q))
    (he : 0 < e) (hsupp : ∀ p : ℕ, p.Prime → p ∣ b * q →
      p ^ (k * ((n / q) !).factorization p) ∣ e ^ (n / q))
    {s : Finset ℕ} (hs : ∀ p ∈ s, ∃ j, Witness a b n p j ∧ q ∣ j) :
    (∏ p ∈ s, p) ^ k ≤ (e * (D * 3) ^ k) ^ (n / q) := by
  let d := b * q
  have shift (i : ℕ) :
      (a + d : ℤ) + (d : ℤ) * i = a + (b : ℤ) * ((q * (i + 1) : ℕ) : ℤ) := by
    unfold d; push_cast; ring
  refine large_factors_power (a := a + d) he hsupp ?_ ?_
  · intro i hi
    rw [shift]
    constructor
    · rw [Int.natAbs_pos]
      intro hz
      have he' : a = -((b : ℤ) * ((q * (i + 1) : ℕ) : ℤ)) := eq_neg_of_add_eq_zero_left hz
      exact nonintegral h hb (he'.symm ▸ dvd_neg.mpr (dvd_mul_right _ _))
    · apply le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      have hlt : q * (i + 1) ≤ n :=
        (Nat.mul_le_mul_left q hi).trans (Nat.mul_div_cancel' hqn).le
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left b hlt) _).trans hD
  · intro p hp
    obtain ⟨j, w, hdj⟩ := hs p hp
    refine ⟨w.prime, lt_of_le_of_lt (Nat.div_le_self _ _) w.large, j / q - 1, ?_, ?_⟩
    · have := Nat.div_le_div_right w.le (c := q)
      have := Nat.div_pos (Nat.le_of_dvd w.pos hdj) hq
      omega
    · have hpos := Nat.div_pos (Nat.le_of_dvd w.pos hdj) hq
      rw [shift, Nat.sub_add_cancel hpos, Nat.mul_div_cancel' hdj]
      obtain ⟨c, -, he'⟩ := w.special
      rw [he']; exact dvd_mul_left _ _

/-- The square estimate, with the dependence on the common difference explicit. -/
theorem square_cost (h : a.natAbs.Coprime b) (hb : 7 ≤ b) (ha : a.natAbs ≤ n)
    (hq : 0 < q) (hqn : q ∣ n)
    {s : Finset ℕ} (hs : ∀ p ∈ s, ∃ j, Witness a b n p j ∧ q ∣ j) :
    (∏ p ∈ s, p) ^ 2 ≤ (24 * (b * q) ^ 3) ^ (n / q) := by
  have hD : a.natAbs + b * n ≤ ((b + 1) * q) * (n / q) := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel' hqn, Nat.add_mul]; omega
  have hbq : 0 < b * q := Nat.mul_pos (by omega) hq
  apply le_trans (progression_cost h (by omega) hq hqn hD (Nat.mul_pos (by decide) hbq)
    (support_square _ _) hs)
  apply Nat.pow_le_pow_left
  have h₁ := Nat.pow_le_pow_left (Nat.mul_le_mul_right q
    (show 7 * (b + 1) ≤ 8 * b by omega)) 2
  have h₂ := Nat.mul_le_mul_left (b * q) h₁
  nlinarith only [h₂, Nat.zero_le ((b * q)^3)]

theorem fourth_cost (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (ha : 5 * a.natAbs ≤ n)
    (h5 : 5 ∣ n) (hc : (b * 5).Coprime 6)
    {s : Finset ℕ} (hs : ∀ p ∈ s, ∃ j, Witness a b n p j ∧ 5 ∣ j) :
    (∏ p ∈ s, p) ^ 4 ≤ (b * 5 * ((b * 5 + 1) * 3) ^ 4) ^ (n / 5) := by
  have hD : a.natAbs + b * n ≤ (b * 5 + 1) * (n / 5) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_div_cancel' h5]; omega
  exact progression_cost h hb (by decide) h5 hD (by omega) (support_fourth _ hc) hs

end TaylorGalois.PrimeSupply


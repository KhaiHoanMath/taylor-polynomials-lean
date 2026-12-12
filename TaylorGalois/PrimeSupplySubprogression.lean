import TaylorGalois.PrimeSupply
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# The weight of large prime factors on a subprogression

The primes that can obstruct coprimality of an index with the degree
are controlled by applying a factorial divisibility to a progression of
step `bq` for each prime divisor `q` of the degree.
-/

namespace TaylorGalois.PrimeSupply
open Finset Nat

private theorem abs_prod (f : ℕ → ℤ) (s : Finset ℕ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, prod_insert hi, Int.natAbs_mul, ih]

/-- Factorial divisibility for an arbitrary integral arithmetic progression.
Prime powers in the factorial over primes dividing the step are supplied by
the leading power of the step. For all other prime powers the progression
can be rescaled modulo the prime power to a run of consecutive integers. -/
theorem step_factorial_of_support (a : ℤ) (d L e : ℕ)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ e) :
    L ! ∣ e ^ L * ∏ i ∈ range L, (a + (d : ℤ) * i).natAbs := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  by_cases hpd : p ∣ d
  · have hle := (hp.pow_dvd_iff_le_factorization (factorial_ne_zero _)).mp hd
    have hk : k ≤ L := hle.trans ((Nat.factorization_factorial_le_div_pred hp L).trans
      (Nat.div_le_self _ _))
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_of_le_of_pow_dvd hk (pow_dvd_pow_of_dvd (hsupp p hp hpd) L)) _
  apply dvd_mul_of_dvd_right
  rw [← abs_prod, ← Int.natCast_dvd]
  have hc := (hp.coprime_iff_not_dvd.mpr hpd).pow_left k
  obtain ⟨u, v, huv⟩ := hc.isCoprime
  have he : (∏ i ∈ range L, (a + (d : ℤ) * i)) ≡
      (∏ i ∈ range L, (d : ℤ) * (v * a + i)) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    apply Int.ModEq.prod
    intro i _
    rw [Int.modEq_iff_dvd]
    refine ⟨-u * a, ?_⟩
    linear_combination a * huv
  apply he.dvd_iff.mpr
  rw [prod_mul_distrib]
  exact dvd_mul_of_dvd_right
    (dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Nat.factorial_coe_dvd_prod L (v * a))) _

theorem step_factorial (a : ℤ) (d L : ℕ) :
    L ! ∣ d ^ L * ∏ i ∈ range L, (a + (d : ℤ) * i).natAbs :=
  step_factorial_of_support a d L d (fun _ _ hp => hp)

private theorem factorial_exp (L : ℕ) : L ^ L ≤ 3 ^ L * L ! := by
  have h := Real.pow_div_factorial_le_exp L (by positivity) L
  have h' : Real.exp L ≤ 3 ^ L := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le L
  have he := (div_le_iff₀ (by positivity : 0 < ((L ! : ℕ) : ℝ))).mp (h.trans h')
  exact_mod_cast he

/-- Upper bound for the product of distinct primes greater than the
length `L` dividing terms of a progression `a+d*i` of size at most `D*L`. -/
theorem large_factors_upper_of_support {a : ℤ} {d L D e : ℕ} (he : 0 < e)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ e)
    (hterms : ∀ i < L, 0 < (a + (d : ℤ) * i).natAbs ∧ (a + (d : ℤ) * i).natAbs ≤ D * L)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ L < p ∧ ∃ i < L, (p : ℤ) ∣ a + (d : ℤ) * i) :
    (∏ p ∈ s, p) ≤ (e * D * 3) ^ L := by
  let f := fun i : ℕ => (a + (d : ℤ) * i).natAbs
  have hs' : ∏ p ∈ s, p ∣ e ^ L * ∏ i ∈ range L, f i := by
    apply prod_primes_dvd _ fun p hp => (hs p hp).1.prime
    intro p hp
    obtain ⟨-, -, i, hi, hpi⟩ := hs p hp
    exact dvd_mul_of_dvd_right (dvd_trans (Int.natCast_dvd.mp hpi)
      (dvd_prod_of_mem f (mem_range.mpr hi))) _
  have hcop : (∏ p ∈ s, p).Coprime (L !) := by
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨hpr, hl, -⟩ := hs p hp
    exact hpr.coprime_iff_not_dvd.mpr (mt hpr.dvd_factorial.mp hl.not_ge)
  apply Nat.le_of_mul_le_mul_right _ (factorial_pos L)
  have hpos : 0 < e ^ L * ∏ i ∈ range L, f i :=
    Nat.mul_pos (pow_pos he _) (prod_pos fun i hi => (hterms i (mem_range.mp hi)).1)
  apply le_trans (Nat.le_of_dvd hpos (hcop.mul_dvd_of_dvd_of_dvd hs' (step_factorial_of_support a d L e hsupp)))
  have hprod : ∏ i ∈ range L, f i ≤ (D * L) ^ L := by
    calc
      _ ≤ ∏ _i ∈ range L, (D * L) := prod_le_prod' fun i hi => (hterms i (mem_range.mp hi)).2
      _ = _ := by rw [prod_const, card_range]
  apply le_trans (Nat.mul_le_mul_left _ hprod)
  rw [mul_pow D L, ← Nat.mul_assoc, ← mul_pow, mul_pow (e * D) 3, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (factorial_exp L)

theorem large_factors_upper {a : ℤ} {d L D : ℕ} (hd : 0 < d)
    (hterms : ∀ i < L, 0 < (a + (d : ℤ) * i).natAbs ∧ (a + (d : ℤ) * i).natAbs ≤ D * L)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ L < p ∧ ∃ i < L, (p : ℤ) ∣ a + (d : ℤ) * i) :
    (∏ p ∈ s, p) ≤ (d * D * 3) ^ L :=
  large_factors_upper_of_support hd (fun _ _ hp => hp) hterms hs

end TaylorGalois.PrimeSupply


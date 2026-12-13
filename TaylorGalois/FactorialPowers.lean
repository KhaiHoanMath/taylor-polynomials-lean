import TaylorGalois.FactorialNewtonDegree
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Signed reciprocal factorial powers

This file works with the actual rational polynomial
`sum j <= n, ε j / (j!)^k * X^j`, with arbitrary signs `ε j = ±1`.
Its first applications establish the exact factor-degree obstruction at
all prime-power degrees.
-/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial Finset Reciprocal Tail
open scoped Classical

/-- The signed reciprocal-factorial-power section. -/
def sectionPoly (k n : ℕ) (ε : ℕ → ℚ) : ℚ[X] :=
  ∑ j ∈ range (n + 1), monomial j (ε j / (j.factorial : ℚ)^k)

/-- A sequence of rational signs. -/
def Signs (ε : ℕ → ℚ) : Prop := ∀ j, ε j = 1 ∨ ε j = -1

variable {ε : ℕ → ℚ} {k n p r : ℕ}

theorem Signs.ne_zero (hε : Signs ε) (j : ℕ) : ε j ≠ 0 := by
  rcases hε j with h | h <;> simp [h]

theorem sectionPoly_coeff (k n : ℕ) (ε : ℕ → ℚ) (j : ℕ) :
    (sectionPoly k n ε).coeff j = if j ≤ n then ε j / (j.factorial : ℚ)^k else 0 := by
  simp [sectionPoly, finsetSum_coeff, coeff_monomial, mem_range]

theorem sectionPoly_coeff_ne (hε : Signs ε) {j : ℕ} (hj : j ≤ n) :
    (sectionPoly k n ε).coeff j ≠ 0 := by
  rw [sectionPoly_coeff, if_pos hj]
  exact div_ne_zero (hε.ne_zero j) (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero j))

theorem sectionPoly_degree (hε : Signs ε) : (sectionPoly k n ε).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (sectionPoly_coeff_ne hε le_rfl)
  exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by
    rw [sectionPoly_coeff, if_neg hi.not_ge])

theorem sectionPoly_ne_zero (hε : Signs ε) : sectionPoly k n ε ≠ 0 := by
  intro hz
  exact sectionPoly_coeff_ne (k := k) hε (Nat.zero_le n) (by simp [hz])

variable [Fact p.Prime]

theorem sectionPoly_coeff_val (hε : Signs ε) {j : ℕ} (hj : j ≤ n) :
    padicValRat p ((sectionPoly k n ε).coeff j) = -(k : ℤ) * padicValNat p j.factorial := by
  rw [sectionPoly_coeff, if_pos hj, padicValRat.div (hε.ne_zero j)
    (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero j)), padicValRat.pow,
    padicValRat.of_nat]
  rcases hε j with he | he <;> simp [he, padicValRat.neg, neg_mul]

/-- Legendre's exact factorial valuation at a prime power. -/
theorem factorial_prime_power :
    (p - 1) * padicValNat p (p^r).factorial = p^r - 1 := by
  rw [sub_one_mul_padicValNat_factorial]
  have hd : (p.digits (p^r)).sum = 1 := by
    have h := Nat.digits_base_pow_mul (k := r) (Fact.out : p.Prime).one_lt
      (show 0 < (1 : ℕ) by decide)
    simpa [Nat.digits_of_lt p 1 (by decide : (1 : ℕ) ≠ 0) (Fact.out : p.Prime).one_lt] using congrArg List.sum h
  rw [hd]

/-- Every factorial coefficient lies on or above the prime-power Newton
segment. This bound is uniform in the signs and in the factorial exponent. -/
theorem factorial_prime_power_bound {j : ℕ} (hj : j ≤ p^r) :
    p^r * padicValNat p j.factorial ≤ j * padicValNat p (p^r).factorial := by
  have hp : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hn : 0 < p^r := pow_pos (Fact.out : p.Prime).pos _
  by_cases hj0 : j = 0
  · simp [hj0]
  have hv := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hj0
  have he := factorial_prime_power (p := p) (r := r)
  have h1 : (p - 1) * padicValNat p j.factorial ≤ j - 1 := by omega
  have h2 := Nat.mul_le_mul_left (p^r) h1
  have h3 : p^r * (j - 1) ≤ j * (p^r - 1) := by
    have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
    have hjsub : j - 1 + 1 = j := Nat.sub_add_cancel hjpos
    have hnsub : p^r - 1 + 1 = p^r := Nat.sub_add_cancel hn
    nlinarith
  nlinarith

/-- The interior of the prime-power segment lies strictly below every
nonzero interior factorial coefficient. -/
theorem factorial_prime_power_strict {j : ℕ} (hj0 : 0 < j) (hj : j < p^r) :
    p^r * padicValNat p j.factorial < j * padicValNat p (p^r).factorial := by
  have hp : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hn : 0 < p^r := pow_pos (Fact.out : p.Prime).pos _
  have hv := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hj0.ne'
  have he := factorial_prime_power (p := p) (r := r)
  have h1 : (p - 1) * padicValNat p j.factorial ≤ j - 1 := by omega
  have h2 := Nat.mul_le_mul_left (p^r) h1
  have h3 : p^r * (j - 1) < j * (p^r - 1) := by
    have hjsub : j - 1 + 1 = j := Nat.sub_add_cancel hj0
    have hnsub : p^r - 1 + 1 = p^r := Nat.sub_add_cancel hn
    nlinarith
  nlinarith

/-- The factorial valuation at a prime-power degree is coprime to that degree. -/
theorem factorial_prime_power_coprime :
    (p^r).Coprime (padicValNat p (p^r).factorial) := by
  have hn : 1 ≤ p^r := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have he := factorial_prime_power (p := p) (r := r)
  have hc : (p^r).Coprime (p^r - 1) :=
    (Nat.coprime_self_sub_right hn).mpr (by simp)
  rw [← he] at hc
  exact hc.of_dvd_right (dvd_mul_left _ _)

/-- At a prime-power degree the entire Newton polygon is one segment. -/
theorem sectionPoly_prime_power_edge (hε : Signs ε) :
    WeightInterval (pOrder p) (a := (p^r : ℕ))
      (b := k * padicValNat p (p^r).factorial)
      (sectionPoly k (p^r) ε) 0 (p^r) 0 := by
  have hn : 0 < p^r := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨sectionPoly_coeff_ne hε (Nat.zero_le _), sectionPoly_coeff_ne hε le_rfl,
    ?_, ?_, ?_, ?_⟩
  · simp [coefficientWeight, pOrder, sectionPoly_coeff_val hε (Nat.zero_le _)]
  · rw [coefficientWeight]
    change (p^r : ℕ) * padicValRat p _ + _ = _
    rw [sectionPoly_coeff_val hε le_rfl]
    push_cast
    ring
  · intro i hi
    have hi' : i ≤ p^r := by
      by_contra hn
      rw [sectionPoly_coeff, if_neg hn] at hi
      exact hi rfl
    have hb := factorial_prime_power_bound (p := p) (r := r) hi'
    have hb' : (p^r : ℤ) * padicValNat p i.factorial ≤
        (i : ℤ) * padicValNat p (p^r).factorial := by exact_mod_cast hb
    rw [coefficientWeight]
    change 0 ≤ (p^r : ℕ) * padicValRat p _ + _
    rw [sectionPoly_coeff_val hε hi']
    have hk : (0 : ℤ) ≤ k := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hb' hk]
  · intro i hi hne
    have hi' : p^r < i := by omega
    rw [sectionPoly_coeff, if_neg hi'.not_ge] at hne
    exact (hne rfl).elim

/-- Every rational factor in prime-power degree has degree divisible by the
same `n / gcd(n,k)` as in the general factorial-power proposition. -/
theorem prime_power_factor_degree (hε : Signs ε) {g : ℚ[X]}
    (hg : g ∣ sectionPoly k (p^r) ε) :
    p^r / (p^r).gcd k ∣ g.natDegree := by
  have h := factor_degree_dvd_of_single_edge
    (v := pOrder p) (A := p^r) (B := k * padicValNat p (p^r).factorial)
    (pow_pos (Fact.out : p.Prime).pos _) (by
      rw [sectionPoly_degree hε]
      exact sectionPoly_prime_power_edge hε) hg
  have hc := factorial_prime_power_coprime (p := p) (r := r)
  rwa [Nat.gcd_mul_left_right_of_gcd_eq_one hc] at h

end TaylorGalois.Factorial

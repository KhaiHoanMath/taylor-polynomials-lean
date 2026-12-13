import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A divisor weight for detecting primes

The weight is a truncated sum of Ramanujan sums multiplied by μ(q)/q.
At a prime above the truncation it equals its mass. Orthogonality of
the Ramanujan sums makes its mean square at most the mass, up to an
explicit endpoint error. We use only the divisor expansion.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace TaylorGalois.Sieve.Weight
noncomputable section

def coeff (q a : ℕ) : ℝ := (μ (q / a) : ℝ) * (a : ℝ)

def kernel (q i : ℕ) : ℝ :=
  ∑ a ∈ q.divisors, if a ∣ i then coeff q a else 0

def mass (z : ℕ) : ℝ := ∑ q ∈ Icc 1 z, (μ q : ℝ)^2 / q

def weight (z i : ℕ) : ℝ := ∑ q ∈ Icc 1 z, ((μ q : ℝ) / q) * kernel q i

theorem mu_bound (q : ℕ) : |(μ q : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := q))

theorem coeff_bound {q a : ℕ} (ha : a ∈ q.divisors) : |coeff q a| ≤ q := by
  rw [coeff, abs_mul, Nat.abs_cast]
  obtain ⟨hd,hq⟩ := Nat.mem_divisors.mp ha
  exact (mul_le_of_le_one_left (by positivity) (mu_bound _)).trans
    (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd)

theorem at_prime {p z : ℕ} (hp : p.Prime) (hz : z < p) :
    weight z p = mass z := by
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hq,hzq⟩ := mem_Icc.mp hq
  have hone : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
  unfold kernel
  rw [sum_eq_single_of_mem 1 hone, if_pos (one_dvd _)]
  · simp only [coeff, Nat.div_one, Nat.cast_one, mul_one, sq]
    ring
  · intro a ha hne
    refine if_neg fun h => ?_
    have h' := (Nat.dvd_prime hp).mp h
    have hle := Nat.le_of_dvd (by omega : 0 < q) (Nat.mem_divisors.mp ha).1
    omega

private theorem inversion {f g : ℕ → ℝ}
    (h : ∀ n > 0, ∑ a ∈ n.divisors, f a = g n) {q : ℕ} (hq : 0 < q) :
    ∑ a ∈ q.divisors, (μ (q/a) : ℝ) * g a = f q := by
  have ht := (sum_eq_iff_sum_mul_moebius_eq.mp h) q hq
  rw [← Nat.sum_divisorsAntidiagonal' (fun i j => (μ i : ℝ) * g j)]
  exact ht

private theorem first_inversion {q : ℕ} (hq : 0 < q) (b : ℕ) :
    (∑ a ∈ q.divisors, (μ (q/a) : ℝ) * (Nat.gcd a b : ℝ)) =
      if q ∣ b then (q.totient : ℝ) else 0 := by
  apply inversion (g := fun a => (Nat.gcd a b : ℝ))
    (f := fun a => if a ∣ b then (a.totient : ℝ) else 0) _ hq
  intro n hn
  have he : n.divisors.filter (· ∣ b) = (Nat.gcd n b).divisors := by
    ext j
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff,
      hn.ne', (Nat.gcd_pos_of_pos_left b hn).ne', ne_eq, not_false_eq_true, and_true]
  rw [← sum_filter, he, ← Nat.cast_sum, Nat.sum_totient]

theorem orthogonality {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    (∑ b ∈ r.divisors, ∑ a ∈ q.divisors,
      coeff r b * coeff q a / (Nat.lcm b a : ℝ)) =
      if r = q then (q.totient : ℝ) else 0 := by
  have hh : ∀ n : ℕ, 0 < n →
      (∑ i ∈ n.divisors, if i = q then (q.totient : ℝ) else 0) =
        if q ∣ n then (q.totient : ℝ) else 0 := by
    intro n hn
    simp [sum_ite_eq', Nat.mem_divisors,hn.ne']
  refine Eq.trans ?_ (inversion (f := fun i => if i = q then (q.totient : ℝ) else 0)
    (g := fun n => if q ∣ n then (q.totient : ℝ) else 0) hh hr)
  refine sum_congr rfl fun b hb => ?_
  rw [← first_inversion hq, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have h := Nat.lcm_pos (Nat.pos_of_mem_divisors hb) (Nat.pos_of_mem_divisors ha)
  have he : (Nat.gcd a b : ℝ) * Nat.lcm b a = b * (a : ℝ) := by
    rw [Nat.gcd_comm]
    exact_mod_cast Nat.gcd_mul_lcm b a
  rw [div_eq_iff (by positivity : (Nat.lcm b a : ℝ) ≠ 0)]
  unfold coeff
  linear_combination - (μ (r/b) : ℝ) * (μ (q/a) : ℝ) * he

end
end TaylorGalois.Sieve.Weight

import TaylorGalois.FactorialEdges
import TaylorGalois.FactorialNewtonChain
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The full factor-degree obstruction for signed factorial powers

For every positive degree `n` and exponent `k`, every rational factor of
`sum j <= n, ε j * X^j/(j!)^k` has degree divisible by `n/gcd(n,k)`.
This proof assembles all base-prime Newton edges over the rationals; no
local factorization theorem or random-polynomial estimate is assumed.
-/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial Finset Reciprocal Tail
open scoped Classical

private theorem reduced_dvd_of_dvd_mul {A B d : ℕ} (hA : 0 < A) (h : A ∣ B*d) :
    A / A.gcd B ∣ d := by
  have hG : 0 < A.gcd B := Nat.gcd_pos_of_pos_left B hA
  have hc := Nat.coprime_div_gcd_div_gcd hG
  apply hc.dvd_of_dvd_mul_right
  have hd' : A / A.gcd B ∣ B * d / A.gcd B :=
    Nat.div_dvd_div (Nat.gcd_dvd_left A B) h
  rwa [Nat.mul_comm B d, Nat.mul_div_assoc _ (Nat.gcd_dvd_right A B)] at hd'

private theorem dvd_mul_reduced (A B : ℕ) : A ∣ B*(A / A.gcd B) := by
  refine ⟨B / A.gcd B, ?_⟩
  calc
    B * (A / A.gcd B) = ((B / A.gcd B) * A.gcd B) * (A / A.gcd B) := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_right A B)]
    _ = ((A / A.gcd B) * A.gcd B) * (B / A.gcd B) := by ring
    _ = A * (B / A.gcd B) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left A B)]

private theorem reduced_dvd_reduced {A B k : ℕ} (hA : 0 < A) (h : A ∣ B) :
    A / A.gcd k ∣ B / B.gcd k :=
  reduced_dvd_of_dvd_mul hA (h.trans (dvd_mul_reduced B k))

variable {p k n a : ℕ} [Fact p.Prime] {ε : ℕ → ℚ}

private theorem factorial_slope_increasing (hk : 0 < k) (r : ℕ) :
    (k * padicValNat p (p^r).factorial) * p^(r+1) <
      (k * padicValNat p (p^(r+1)).factorial) * p^r := by
  have hp := (Fact.out : p.Prime).pos
  have hq : 0 < p^r := pow_pos hp _
  have he := factorial_prime_power (p := p) (r := r)
  have hpp : p-1+1=p := Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le
  have hqq : p^r-1+1=p^r := Nat.sub_add_cancel hq
  have hlt : padicValNat p (p^r).factorial * p <
      padicValNat p (p^r).factorial + p^r := by
    calc
      _ = (p-1) * padicValNat p (p^r).factorial + padicValNat p (p^r).factorial := by
        conv_lhs => arg 2; rw [← hpp]
        ring
      _ = p^r-1+padicValNat p (p^r).factorial := by rw [he]
      _ < _ := by omega
  have hm := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hlt hq) hk
  rw [pow_succ', padicValNat_factorial_mul]
  simpa [mul_assoc, mul_comm, mul_left_comm] using hm

/-- Every prime-power divisor of `n` supplies its complete local degree
obstruction, without requiring that it be the exact prime-power divisor. -/
theorem prime_power_divisor_degree (hε : Signs ε) (hk : 0 < k)
    (ha : p^a ∣ n) {g : ℚ[X]} (hg : g ∣ sectionPoly k n ε) :
    p^a / (p^a).gcd k ∣ g.natDegree := by
  let A : ℕ → ℕ := fun i => p^(a+i)
  let B : ℕ → ℕ := fun i => k * padicValNat p (p^(a+i)).factorial
  let V : ℕ → ℕ := fun i => vertex p n (a+i)
  let W : ℕ → ℤ := fun i => -(k : ℤ)*p^(a+i)*padicValNat p (n / p^(a+i)).factorial
  apply factor_degree_dvd_of_chain (v := pOrder p) (m := n) A B V W
    (fun i _ => pow_pos (Fact.out : p.Prime).pos _) ?_ ?_ ?_ ?_ ?_ hg
  · intro i _
    simpa [A, B, Nat.add_assoc] using factorial_slope_increasing (p := p) hk (a+i)
  · intro i _
    simpa [A, B, V, W, Nat.add_assoc] using sectionPoly_edge (n := n) (p := p) hε hk (a+i)
  · simp only [V, Nat.add_zero, vertex, sectionPoly_degree hε]
    exact Nat.mul_div_cancel' ha
  · have hlt : n < p^(a+(n+1)) :=
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).trans_le
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
    simp [V, vertex, Nat.div_eq_of_lt hlt]
  · intro i _
    change p^a / (p^a).gcd k ∣
      p^(a+i) / (p^(a+i)).gcd (k * padicValNat p (p^(a+i)).factorial)
    rw [Nat.gcd_mul_left_right_of_gcd_eq_one (factorial_prime_power_coprime (p := p) (r := a+i))]
    exact reduced_dvd_reduced (pow_pos (Fact.out : p.Prime).pos _)
      (pow_dvd_pow p (Nat.le_add_right a i))

omit [Fact p.Prime] in
/-- The factor-degree conclusion of the factorial-power proposition, in every
degree, for every exponent and every rational choice of signs. -/
theorem factor_degree (hε : Signs ε) (hk : 0 < k) (hn : 0 < n)
    {g : ℚ[X]} (hg : g ∣ sectionPoly k n ε) :
    n / n.gcd k ∣ g.natDegree := by
  apply reduced_dvd_of_dvd_mul hn
  apply (Nat.dvd_iff_prime_pow_dvd_dvd (k*g.natDegree) n).mpr
  intro p a hp ha
  let : Fact p.Prime := ⟨hp⟩
  have hd := prime_power_divisor_degree hε hk ha hg
  exact (dvd_mul_reduced (p^a) k).trans (Nat.mul_dvd_mul_left k hd)

omit [Fact p.Prime] in
/-- Coprime degree and exponent force irreducibility, for arbitrary signs. -/
theorem irreducible_of_coprime (hε : Signs ε) (hk : 0 < k) (hn : 0 < n)
    (hcop : n.Coprime k) : Irreducible (sectionPoly k n ε) := by
  have hdeg := sectionPoly_degree (k := k) (n := n) hε
  have hf := sectionPoly_ne_zero (k := k) (n := n) hε
  refine ⟨?_, ?_⟩
  · intro hu
    have hu' := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro g h he
    have hgn : g ≠ 0 := fun hz => hf (by rw [he, hz, zero_mul])
    have hhn : h ≠ 0 := fun hz => hf (by rw [he, hz, mul_zero])
    by_cases hg0 : g.natDegree = 0
    · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hgn, hg0]; simp))
    have hgpos : 0 < g.natDegree := Nat.pos_of_ne_zero hg0
    have hdiv := factor_degree hε hk hn (g := g) ⟨h, he⟩
    rw [hcop, Nat.div_one] at hdiv
    have hge := Nat.le_of_dvd hgpos hdiv
    have hd : g.natDegree + h.natDegree = n := by
      rw [← natDegree_mul hgn hhn, ← he, hdeg]
    have hh0 : h.natDegree = 0 := by omega
    exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hhn, hh0]; simp))

end TaylorGalois.Factorial

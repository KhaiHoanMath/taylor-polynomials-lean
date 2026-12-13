import TaylorGalois.FactorialPowers
import TaylorGalois.FactorialValuation

/-!
# Every base-prime Newton edge of signed factorial sections

The vertices are the truncations `p^r * (n / p^r)` of the base-`p`
expansion. Zero-length edges are retained, making the chain uniform.
-/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial Finset Reciprocal Tail
open scoped Classical

variable {p k n : ℕ} [Fact p.Prime] {ε : ℕ → ℚ}

/-- The base-prime truncation vertex. -/
def vertex (p n r : ℕ) : ℕ := p^r * (n / p^r)

omit [Fact p.Prime] in
theorem vertex_le (r : ℕ) : vertex p n r ≤ n := Nat.mul_div_le n (p^r)

omit [Fact p.Prime] in
theorem vertex_succ (r : ℕ) :
    vertex p n (r+1) = p^r * (p * ((n / p^r) / p)) := by
  unfold vertex
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  ring

private theorem coeff_weight_multiple (hε : Signs ε) (r m : ℕ)
    (hm : p^r*m ≤ n) :
    coefficientWeight (pOrder p) (a := (p^r : ℕ))
      (b := k * padicValNat p (p^r).factorial) (sectionPoly k n ε) (p^r*m) =
      -(k : ℤ) * p^r * padicValNat p m.factorial := by
  rw [coefficientWeight]
  change (p^r : ℕ) * padicValRat p _ + _ = _
  rw [sectionPoly_coeff_val hε hm]
  have he := factorial_valuation_power_add (p := p) r m 0
    (pow_pos (Fact.out : p.Prime).pos _)
  simp only [add_zero, Nat.factorial_zero, padicValNat_one_right] at he
  rw [he]
  push_cast
  ring

private theorem coeff_weight_split (hε : Signs ε) (r j : ℕ) (hj : j ≤ n) :
    coefficientWeight (pOrder p) (a := (p^r : ℕ))
      (b := k * padicValNat p (p^r).factorial) (sectionPoly k n ε) j =
      -(k : ℤ) * p^r * padicValNat p (j / p^r).factorial +
        k * ((padicValNat p (p^r).factorial : ℤ) * (j % p^r : ℕ) -
          p^r * padicValNat p (j % p^r).factorial) := by
  rw [coefficientWeight]
  change (p^r : ℕ) * padicValRat p _ + _ = _
  rw [sectionPoly_coeff_val hε hj, factorial_valuation_power_split (p := p) r j]
  have he : (j : ℤ) = (p^r : ℤ) * (j / p^r : ℕ) + (j % p^r : ℕ) := by
    exact_mod_cast (Nat.div_add_mod j (p^r)).symm
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  linear_combination (k : ℤ) * (padicValNat p (p^r).factorial : ℤ) * he

/-- The exact `r`th Newton edge, including possible zero length. -/
theorem sectionPoly_edge (hε : Signs ε) (hk : 0 < k) (r : ℕ) :
    WeightInterval (pOrder p) (a := (p^r : ℕ))
      (b := k * padicValNat p (p^r).factorial)
      (sectionPoly k n ε) (vertex p n (r+1)) (vertex p n r)
      (-(k : ℤ) * p^r * padicValNat p (n / p^r).factorial) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : 0 < p^r := pow_pos hp _
  have hqr : (0 : ℤ) < p^r := by exact_mod_cast hq
  have hkr : (0 : ℤ) < k := by exact_mod_cast hk
  have hright := coeff_weight_multiple (p := p) (k := k) (n := n) hε r (n / p^r) (vertex_le r)
  have hleft := coeff_weight_multiple (p := p) (k := k) (n := n) hε r (p*((n / p^r)/p))
    (by simpa only [vertex_succ] using (vertex_le (p := p) (n := n) (r+1)))
  rw [padicValNat_mul_div_factorial] at hleft
  refine ⟨sectionPoly_coeff_ne hε (vertex_le (r+1)),
    sectionPoly_coeff_ne hε (vertex_le r), ?_, hright, ?_, ?_⟩
  · rw [vertex_succ]
    exact hleft
  · intro j hj
    have hjn : j ≤ n := by
      by_contra h
      rw [sectionPoly_coeff, if_neg h] at hj
      exact hj rfl
    rw [coeff_weight_split hε r j hjn]
    have hM := factorial_valuation_mono (p := p) (Nat.div_le_div_right hjn : j / p^r ≤ n / p^r)
    have hs := factorial_prime_power_bound (p := p) (r := r)
      (Nat.mod_lt j hq).le
    have hM' : (padicValNat p (j / p^r).factorial : ℤ) ≤
        padicValNat p (n / p^r).factorial := by exact_mod_cast hM
    have hs' : (p^r : ℤ) * padicValNat p (j % p^r).factorial ≤
        (j % p^r : ℕ) * padicValNat p (p^r).factorial := by exact_mod_cast hs
    nlinarith [mul_le_mul_of_nonneg_left hM' (mul_pos hkr hqr).le,
      mul_nonneg hkr.le (sub_nonneg.mpr hs')]
  · intro j hj hne
    have hjn : j ≤ n := by
      by_contra h
      rw [sectionPoly_coeff, if_neg h] at hne
      exact hne rfl
    rw [coeff_weight_split hε r j hjn]
    have hs := factorial_prime_power_bound (p := p) (r := r)
      (Nat.mod_lt j hq).le
    have hs' : (p^r : ℤ) * padicValNat p (j % p^r).factorial ≤
        (j % p^r : ℕ) * padicValNat p (p^r).factorial := by exact_mod_cast hs
    have hM := factorial_valuation_mono (p := p) (Nat.div_le_div_right hjn : j / p^r ≤ n / p^r)
    have hM' : (padicValNat p (j / p^r).factorial : ℤ) ≤
        padicValNat p (n / p^r).factorial := by exact_mod_cast hM
    rcases hj with hj | hj
    · rw [vertex_succ] at hj
      have hdiv : j / p^r < p*((n / p^r)/p) :=
        (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [mul_comm] using hj)
      have hlt := factorial_valuation_lt_before_last_block (p := p) hdiv
      have hlt' : (padicValNat p (j / p^r).factorial : ℤ) <
          padicValNat p (n / p^r).factorial := by exact_mod_cast hlt
      nlinarith [mul_pos (mul_pos hkr hqr) (sub_pos.mpr hlt'),
        mul_nonneg hkr.le (sub_nonneg.mpr hs')]
    · have hmod : 0 < j % p^r := by
        have hdiv := Nat.div_le_div_right hjn (c := p^r)
        have he := Nat.div_add_mod j (p^r)
        change p^r*(n / p^r) < j at hj
        have hm := Nat.mul_le_mul_left (p^r) hdiv
        omega
      have hstrict := factorial_prime_power_strict (p := p) (r := r) hmod (Nat.mod_lt j hq)
      have hstrict' : (p^r : ℤ) * padicValNat p (j % p^r).factorial <
          (j % p^r : ℕ) * padicValNat p (p^r).factorial := by exact_mod_cast hstrict
      nlinarith [mul_pos hkr (sub_pos.mpr hstrict'),
        mul_le_mul_of_nonneg_left hM' (mul_pos hkr hqr).le]

end TaylorGalois.Factorial

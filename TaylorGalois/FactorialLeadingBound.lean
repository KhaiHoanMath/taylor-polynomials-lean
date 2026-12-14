import TaylorGalois.FactorialShiftedMultipliers
import TaylorGalois.SylvesterSchur.SylvesterSchur
import Mathlib.NumberTheory.SmoothNumbers

/-!
# Leading-multiplier bounds and smoothness of reducible degrees

The internal integer multipliers may vanish. A proper factor of degree
`k ≤ n/2` in the first family forces `m*k < |b_n|`. In particular,
`|b_n| ≤ m` gives irreducibility in every positive degree. More generally,
reducibility with `|b_n| ≤ B` forces the degree to be `(B+1)`-smooth.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Finset
open scoped Classical

variable {m s n B p : ℕ} {b : ℕ → ℤ}

/-- A prime dividing the final factorial argument must divide the leading
multiplier whenever it is larger than the expanded factor degree and shift. -/
theorem factor_top_prime_dvd (hp : p.Prime) (hm : 0 < m)
    (h0 : (b 0).natAbs=1) (hb : b n ≠ 0) {g : ℚ[X]}
    (hg : g ∣ sectionPoly m s n b) (hk : 0 < g.natDegree)
    (hpk : m*g.natDegree+s < p) (hpn : p ∣ m*n+s) : p ∣ (b n).natAbs := by
  have hpos : 0 < m*g.natDegree := Nat.mul_pos hm hk
  have hdiv : m*n+s ∣ (m*n+s).descFactorial (m*g.natDegree) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    cases hN : m*n+s with
    | zero => simp [hk]
    | succ N =>
      rw [hk,Nat.succ_descFactorial_succ]
      exact dvd_mul_right _ _
  simpa only [pow_one] using factor_tail_prime_power_dvd hp hm h0 hb hg hk hpk
    (r := 1) (by simpa only [pow_one] using hpn.trans hdiv)

/-- Sylvester's theorem and the local factorial obstruction bound every
proper factor in the first family by the leading multiplier. -/
theorem first_factor_degree_lt_leading (hm : 0 < m)
    (h0 : (b 0).natAbs=1) (hb : b n ≠ 0) {g : ℚ[X]}
    (hg : g ∣ sectionPoly m 0 n b) (hk : 0 < g.natDegree)
    (hk2 : 2*g.natDegree ≤ n) : m*g.natDegree < (b n).natAbs := by
  let K := m*g.natDegree
  let D := m*n
  have hK : 0 < K := Nat.mul_pos hm hk
  have hKD : 2*K ≤ D := by dsimp [K,D]; nlinarith
  obtain ⟨p,hp,hpK,hpd⟩ := Nat.exists_prime_gt_and_dvd_ascFactorial
    (n := D-K+1) (k := K) hK (by omega)
  have he : (D-K+1).ascFactorial K=D.descFactorial K := by
    rw [←Nat.add_descFactorial_eq_ascFactorial]
    congr 1
    omega
  rw [he] at hpd
  have hd : p ∣ (b n).natAbs := by
    simpa only [pow_one] using factor_tail_prime_power_dvd hp hm h0 hb hg hk
      (by simpa only [Nat.add_zero] using hpK) (r := 1)
      (by simpa only [pow_one,Nat.add_zero] using hpd)
  exact hpK.trans_le (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hd)

/-- A nonconstant reducible polynomial over a field has a positive-degree
divisor whose degree is at most half the original degree. -/
theorem exists_small_factor_of_not_irreducible {f : ℚ[X]} (hf : f ≠ 0)
    (hn : 0 < f.natDegree) (hi : ¬Irreducible f) :
    ∃ g : ℚ[X], g ∣ f ∧ 0 < g.natDegree ∧ 2*g.natDegree ≤ f.natDegree := by
  by_contra! h
  apply hi
  refine ⟨?_,?_⟩
  · intro hu
    have hz := natDegree_eq_zero_of_isUnit hu
    omega
  · intro g q he
    have hg0 : g ≠ 0 := fun hz => hf (by rw [he,hz,zero_mul])
    have hq0 : q ≠ 0 := fun hz => hf (by rw [he,hz,mul_zero])
    by_cases hg : g.natDegree=0
    · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hg0,hg]; simp))
    by_cases hq : q.natDegree=0
    · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq0,hq]; simp))
    have hsum : g.natDegree+q.natDegree=f.natDegree := by rw [←natDegree_mul hg0 hq0,←he]
    rcases le_total g.natDegree q.natDegree with hle | hle
    · have := h g ⟨q,he⟩ (by omega)
      omega
    · have := h q ⟨g,he.trans (mul_comm _ _)⟩ (by omega)
      omega

/-- A leading multiplier of absolute value at most the step gives
irreducibility in every positive degree, regardless of internal multipliers. -/
theorem first_irreducible_of_leading_le_step (hm : 0 < m) (hn : 0 < n)
    (h0 : (b 0).natAbs=1) (hb : b n ≠ 0) (hbm : (b n).natAbs ≤ m) :
    Irreducible (sectionPoly m 0 n b) := by
  by_contra hi
  have hd := sectionPoly_degree_of_top (m := m) (s := 0) hb
  have hf : sectionPoly m 0 n b ≠ 0 := fun h => by simp [h] at hd; omega
  obtain ⟨g,hg,hk,hk2⟩ := exists_small_factor_of_not_irreducible hf (by omega) hi
  rw [hd] at hk2
  have H := first_factor_degree_lt_leading hm h0 hb hg hk hk2
  have := Nat.mul_le_mul_left m (Nat.one_le_iff_ne_zero.mpr hk.ne')
  simp only [mul_one] at this
  omega

/-- For arbitrary bounded leading multipliers, reducible degrees in the
first family are smooth. The coefficients between the ends are unrestricted. -/
theorem first_reducible_degree_smooth (hm : 0 < m) (hn : 0 < n)
    (h0 : (b 0).natAbs=1) (hb : b n ≠ 0) (hB : (b n).natAbs ≤ B)
    (hi : ¬Irreducible (sectionPoly m 0 n b)) : n ∈ Nat.smoothNumbers (B+1) := by
  have hd := sectionPoly_degree_of_top (m := m) (s := 0) hb
  have hf : sectionPoly m 0 n b ≠ 0 := fun h => by simp [h] at hd; omega
  obtain ⟨g,hg,hk,hk2⟩ := exists_small_factor_of_not_irreducible hf (by omega) hi
  rw [hd] at hk2
  have hsmall := first_factor_degree_lt_leading hm h0 hb hg hk hk2
  apply Nat.mem_smoothNumbers'.mpr
  intro p hp hpn
  by_contra! hpB
  have hdiv := factor_top_prime_dvd hp hm h0 hb hg hk (by omega)
    (by simpa only [Nat.add_zero] using dvd_mul_of_dvd_right hpn m)
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hdiv
  omega

end TaylorGalois.Mittag

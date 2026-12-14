import TaylorGalois.FactorialShiftObstruction
import TaylorGalois.FactorialMittag
import Mathlib.Algebra.Polynomial.Expand

/-!
# Prime-power restrictions on factors of factorial sections

This is the local Schur--Filaseta lemma, including arbitrary factorial
shifts and arithmetic-progression subsections. Internal multipliers may
vanish; only the constant multiplier is a unit and the leading multiplier
is required to be nonzero.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Factorial Finset Reciprocal
open scoped Classical

set_option maxHeartbeats 600000

variable {m s n p : ℕ} {b : ℕ → ℤ}

/-- Only the final multiplier is needed to identify the degree. -/
theorem sectionPoly_degree_of_top (hb : b n ≠ 0) :
    (sectionPoly m s n b).natDegree=n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr
      (fun i hi => by rw [sectionPoly_coeff,if_neg hi.not_ge])
  · rw [sectionPoly_coeff,if_pos le_rfl]
    exact div_ne_zero (Int.cast_ne_zero.mpr hb) (by exact_mod_cast Nat.factorial_ne_zero _)

/-- Integer multipliers can only raise the factorial coefficient valuations. -/
theorem expanded_coefficient_val_lower [Fact p.Prime] (hm : 0 < m) (j : ℕ)
    (hj : (expand ℚ m (sectionPoly m s n b)).coeff j ≠ 0) :
    -(padicValNat p (j+s).factorial : ℤ) ≤
      padicValRat p ((expand ℚ m (sectionPoly m s n b)).coeff j) := by
  rw [coeff_expand hm] at hj ⊢
  split_ifs with hd
  · rw [sectionPoly_coeff] at hj ⊢
    split_ifs with hjn
    · have hb : b (j/m) ≠ 0 := fun h => hj (by simp [hd,hjn,h])
      rw [Nat.mul_div_cancel' hd,padicValRat.div (by exact_mod_cast hb)
        (by exact_mod_cast Nat.factorial_ne_zero _),padicValRat.of_int,padicValRat.of_nat]
      omega
    · exact (hj (by simp [hd,hjn])).elim
  · exact (hj (by simp [hd])).elim

theorem expanded_constant_val [Fact p.Prime] (hm : 0 < m)
    (h0 : (b 0).natAbs=1) (hs : s < p) :
    padicValRat p ((expand ℚ m (sectionPoly m s n b)).coeff 0)=0 := by
  have hb0 : b 0 ≠ 0 := fun h => by simpa [h] using h0
  have hsf : padicValNat p s.factorial=0 :=
    padicValNat.eq_zero_of_not_dvd (mt (Fact.out : p.Prime).dvd_factorial.mp hs.not_ge)
  rw [coeff_expand hm,if_pos (dvd_zero _),Nat.zero_div,sectionPoly_coeff,if_pos (Nat.zero_le _)]
  simp only [mul_zero,zero_add]
  rw [padicValRat.div (by exact_mod_cast hb0) (by exact_mod_cast Nat.factorial_ne_zero _),
    padicValRat.of_int,padicValRat.of_nat]
  simp [padicValInt,h0,hsf]

theorem expanded_leadingCoeff_val [Fact p.Prime] (hm : 0 < m) (hb : b n ≠ 0) :
    padicValRat p (expand ℚ m (sectionPoly m s n b)).leadingCoeff=
      (padicValInt p (b n):ℤ)-padicValNat p (m*n+s).factorial := by
  rw [leadingCoeff_expand hm,←coeff_natDegree,sectionPoly_degree_of_top hb,
    sectionPoly_coeff,if_pos le_rfl,padicValRat.div (by exact_mod_cast hb)
      (by exact_mod_cast Nat.factorial_ne_zero _),padicValRat.of_int,padicValRat.of_nat]

/-- If a factor has degree `k`, every prime `p > m*k+s` sees at most the
leading-multiplier valuation in the final block of `m*k` factorial terms. -/
theorem factor_tail_valuation_le [Fact p.Prime] (hm : 0 < m)
    (h0 : (b 0).natAbs=1) (hb : b n ≠ 0) {g : ℚ[X]}
    (hg : g ∣ sectionPoly m s n b) (hk : 0 < g.natDegree)
    (hpk : m*g.natDegree+s < p) :
    padicValNat p ((m*n+s).descFactorial (m*g.natDegree)) ≤ padicValInt p (b n) := by
  have hb0 : b 0 ≠ 0 := fun h => by simpa [h] using h0
  have hc0 : (sectionPoly m s n b).coeff 0 ≠ 0 := by
    rw [sectionPoly_coeff,if_pos (Nat.zero_le _)]
    exact div_ne_zero (Int.cast_ne_zero.mpr hb0) (by exact_mod_cast Nat.factorial_ne_zero _)
  have hf : sectionPoly m s n b ≠ 0 := fun h => hc0 (by simp [h])
  have hkn : g.natDegree ≤ n := by
    simpa only [sectionPoly_degree_of_top hb] using natDegree_le_of_dvd hg hf
  have hmk : m*g.natDegree ≤ m*n+s :=
    (Nat.mul_le_mul_left m hkn).trans (Nat.le_add_right _ _)
  have he : m*n+s-m*g.natDegree=m*(n-g.natDegree)+s := by
    rw [Nat.mul_sub_left_distrib]
    have := Nat.mul_le_mul_left m hkn
    omega
  have hc0e : (expand ℚ m (sectionPoly m s n b)).coeff 0 ≠ 0 := by
    simpa only [coeff_expand hm,if_pos (dvd_zero m),Nat.zero_div] using hc0
  have h0ve : padicValRat p ((expand ℚ m (sectionPoly m s n b)).coeff 0)=0 :=
    expanded_constant_val (p := p) (m := m) (s := s) (n := n) (b := b) hm h0 (by omega)
  have hcoeff : ∀ j, (expand ℚ m (sectionPoly m s n b)).coeff j ≠ 0 →
      -(padicValNat p (j+s).factorial : ℤ) ≤
        padicValRat p ((expand ℚ m (sectionPoly m s n b)).coeff j) :=
    expanded_coefficient_val_lower (p := p) (m := m) (s := s) (n := n) (b := b) hm
  have hdive : expand ℚ m g ∣ expand ℚ m (sectionPoly m s n b) := by
    obtain ⟨q,hq⟩ := hg
    refine ⟨expand ℚ m q,?_⟩
    rw [hq,map_mul]
  have hke : 0 < (expand ℚ m g).natDegree := by
    rw [natDegree_expand]
    exact Nat.mul_pos hk hm
  have hpke : (expand ℚ m g).natDegree+s < p := by
    simpa only [natDegree_expand,Nat.mul_comm] using hpk
  have H := Factorial.factorial_shift_factor_obstruction (p := p) (s := s)
    (f := expand ℚ m (sectionPoly m s n b)) (g := expand ℚ m g)
    hc0e h0ve hcoeff hdive hke hpke
  rw [expanded_leadingCoeff_val (m := m) (s := s) (n := n) (b := b) hm hb] at H
  simp only [natDegree_expand,sectionPoly_degree_of_top hb,←Nat.sub_mul] at H
  rw [Nat.mul_comm (n-g.natDegree) m] at H
  have hdne : (m*n+s).descFactorial (m*g.natDegree) ≠ 0 :=
    (Nat.descFactorial_pos.mpr hmk).ne'
  have hfac := congrArg (padicValNat p) (Nat.factorial_mul_descFactorial hmk)
  rw [padicValNat.mul (Nat.factorial_ne_zero _) hdne,he] at hfac
  omega

/-- The prime-power version of the local obstruction. It includes the
first and second Schur--Filaseta lemmas at shifts zero and one. -/
theorem factor_tail_prime_power_dvd (hp : p.Prime) (hm : 0 < m)
    (h0 : (b 0).natAbs=1) (hb : b n ≠ 0) {g : ℚ[X]}
    (hg : g ∣ sectionPoly m s n b) (hk : 0 < g.natDegree)
    (hpk : m*g.natDegree+s < p) {r : ℕ}
    (hr : p^r ∣ (m*n+s).descFactorial (m*g.natDegree)) :
    p^r ∣ (b n).natAbs := by
  let : Fact p.Prime := ⟨hp⟩
  have hf : sectionPoly m s n b ≠ 0 := by
    intro hf
    have hc := congrArg (fun f : ℚ[X] => f.coeff n) hf
    simp only [sectionPoly_coeff,if_pos le_rfl,coeff_zero,div_eq_zero_iff] at hc
    rcases hc with hc | hc
    · exact hb (Int.cast_eq_zero.mp hc)
    · exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hc
  have hkn : g.natDegree ≤ n := by
    simpa only [sectionPoly_degree_of_top hb] using natDegree_le_of_dvd hg hf
  have hmk : m*g.natDegree ≤ m*n+s :=
    (Nat.mul_le_mul_left m hkn).trans (Nat.le_add_right _ _)
  have hval := (padicValNat_dvd_iff_le (Nat.descFactorial_pos.mpr hmk).ne').mp hr
  exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hb)).mpr
    (hval.trans (factor_tail_valuation_le hm h0 hb hg hk hpk))

end TaylorGalois.Mittag

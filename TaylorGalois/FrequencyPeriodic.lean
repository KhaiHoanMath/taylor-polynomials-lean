import TaylorGalois.FrequencyPeriodThree
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Periodic rational series have a positive lower other frequency

For `deg P = d-1`, the coefficients of `P/(1-X^d)` repeat the coefficients
of `P`. Complete blocks factor exactly. When `d ≥ 3`, all complete blocks
after the first are other, and their residue class gives lower frequency
at least `1/d`. No nonvanishing assumption on the interior coefficients
of `P`, and no separability assumption on the sections, is needed.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.Frequency.Period
open Polynomial Finset Filter Topology
open TaylorGalois.Prescription
open scoped Classical BigOperators PowerSeries

def periodicCoefficients (d : ℕ) (P : ℚ[X]) (n : ℕ) : ℚ := P.coeff (n%d)

abbrev periodicSections (d : ℕ) (P : ℚ[X]) := trunc (periodicCoefficients d P)

/-- The formal denominator identity identifies the actual rational series. -/
theorem periodic_generating_series {d : ℕ} (P : ℚ[X])
    (hP : P.natDegree < d) :
    (1-PowerSeries.X^d)*PowerSeries.mk (periodicCoefficients d P) =
      (P : ℚ⟦X⟧) := by
  rw [sub_mul,one_mul]
  apply PowerSeries.ext
  intro n
  simp only [map_sub,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_mk,
    Polynomial.coeff_coe]
  by_cases hn : d ≤ n
  · have hmod : (n-d)%d = n%d := by
      simpa only [Nat.sub_add_cancel hn] using (Nat.add_mod_right (n-d) d).symm
    have hz : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (hP.trans_le hn)
    simp only [if_pos hn,periodicCoefficients,hmod,sub_self,hz]
  · simp only [if_neg hn,periodicCoefficients,Nat.mod_eq_of_lt (Nat.lt_of_not_ge hn),sub_zero]

private theorem sum_periodic_blocks {d : ℕ} (P : ℚ[X]) (hP : P.natDegree < d)
    (m : ℕ) :
    (∑ i ∈ range (d*m), monomial i (P.coeff (i%d))) = P*geo (X^d) m := by
  induction m with
  | zero => simp [geo]
  | succ m ih =>
    have hblock : (∑ i ∈ range d, monomial (d*m+i) (P.coeff ((d*m+i)%d))) =
        P*(X^d)^m := by
      calc
        _ = ∑ i ∈ range d, monomial i (P.coeff i)*(X^d)^m := by
          apply sum_congr rfl
          intro i hi
          have hid : i < d := mem_range.mp hi
          simp only [Nat.add_mod,Nat.mul_mod_right,zero_add,
            Nat.mod_eq_of_lt hid]
          simp only [←C_mul_X_pow_eq_monomial,pow_add,pow_mul]
          ring
        _ = (∑ i ∈ range d, monomial i (P.coeff i))*(X^d)^m := (sum_mul ..).symm
        _ = _ := by rw [←P.as_sum_range' d hP]
    rw [Nat.mul_succ,sum_range_add,ih,hblock,geo_succ,mul_add]

/-- Every section ending at a complete coefficient block has the claimed
polynomial factorization, including the trivial first block. -/
theorem periodic_block_factorization {d : ℕ} (hd : 0 < d) (P : ℚ[X])
    (hP : P.natDegree < d) (m : ℕ) :
    periodicSections d P (d*(m+1)-1) = P*geo (X^d) (m+1) := by
  have hpos : 1 ≤ d*(m+1) := Nat.succ_le_of_lt (Nat.mul_pos hd (by omega))
  simpa only [periodicSections,trunc,Prescription.segment,periodicCoefficients,
    Nat.zero_add,Nat.sub_add_cancel hpos] using sum_periodic_blocks P hP (m+1)

private theorem block_end_mod {d : ℕ} (hd : 0 < d) (m : ℕ) :
    (d*(m+1)-1)%d = d-1 := by
  rw [Nat.mul_succ,Nat.add_sub_assoc (by omega : 1 ≤ d)]
  simp only [Nat.add_mod,Nat.mul_mod_right,zero_add,
    Nat.mod_eq_of_lt (Nat.sub_lt hd (by decide : 0 < 1))]

theorem periodic_block_degree {d : ℕ} (hd : 2 ≤ d) {P : ℚ[X]}
    (hP : P.natDegree = d-1) (m : ℕ) :
    (periodicSections d P (d*(m+1)-1)).natDegree = d*(m+1)-1 := by
  apply degree_segment
  simp only [periodicCoefficients,Nat.zero_add]
  rw [block_end_mod (by omega) m,←hP]
  have hpos : 0 < P.natDegree := by rw [hP]; omega
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hpos)

/-- Every nontrivial complete block lies in the actual other class. -/
theorem periodic_block_other {d : ℕ} (hd : 3 ≤ d) {P : ℚ[X]}
    (hP : P.natDegree = d-1) {m : ℕ} (hm : 1 ≤ m) :
    d*(m+1)-1 ∈ other (periodicSections d P) := by
  have hprod : 2*d ≤ d*(m+1) := by nlinarith
  apply other_of_not_alt
  intro hs
  apply not_alt_of_proper_divisor hs
    (by rw [periodic_block_degree (by omega) hP]; omega)
    (by rw [hP]; omega)
    (by rw [hP,periodic_block_degree (by omega) hP]; omega)
  exact ⟨geo (X^d) (m+1),periodic_block_factorization (by omega) P
    (by rw [hP]; omega) m⟩

private theorem freq_mono_subset {S T : Set ℕ} (hST : S ⊆ T) (N : ℕ) :
    freq S N ≤ freq T N := by
  unfold freq mean
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro j _
  by_cases hj : j+1 ∈ S ∩ Set.Ici 3
  · have ht : j+1 ∈ T ∩ Set.Ici 3 := ⟨hST hj.1,hj.2⟩
    simp only [digit,if_pos hj,if_pos ht,le_refl]
  · simp only [digit,if_neg hj]
    split <;> norm_num

/-- The lower other frequency in the paragraph following Proposition
`period2`, for the actual splitting-field actions of the sections. -/
theorem periodic_other_liminf {d : ℕ} (hd : 3 ≤ d) {P : ℚ[X]}
    (hP : P.natDegree = d-1) :
    1/(d : ℝ) ≤ Filter.liminf (freq (other (periodicSections d P))) atTop := by
  let S : Set ℕ := {n | n%d = d-1 ∧ d ≤ n}
  let R : Set ℕ := {n | n%d = d-1}
  have hsub : S ⊆ other (periodicSections d P) := by
    rintro n ⟨hnmod,hnd⟩
    have hm : 1 ≤ n/d := (Nat.one_le_div_iff (by omega)).mpr hnd
    have he : n = d*(n/d+1)-1 := by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_sub_assoc (by omega : 1 ≤ d)]
      have hh := Nat.mod_add_div n d
      omega
    simpa only [←he] using periodic_block_other hd hP hm
  have hres : Tendsto (proportion R) atTop (𝓝 (1/(d : ℝ))) := by
    have hh := periodic_density (by omega : 0 < d) ({d-1} : Finset ℕ)
      (by intro i hi; have hi' := mem_singleton.mp hi; subst i; exact mem_range.mpr (by omega))
    simpa only [R,mem_singleton,card_singleton,Nat.cast_one] using hh
  have hsame : ∀ᶠ n in atTop, n ∈ S ↔ n ∈ R := by
    filter_upwards [eventually_ge_atTop d] with n hn
    simp only [S,R,Set.mem_ofPred_eq,and_iff_left hn]
  have hlim : Tendsto (freq S) atTop (𝓝 (1/(d : ℝ))) :=
    tendsto_of_error (tendsto_freq_proportion hsame) hres
  have hbS : IsBoundedUnder (· ≥ ·) atTop (freq S) :=
    isBoundedUnder_of ⟨0,fun N => (proportion_mem (S ∩ Set.Ici 3) N).1⟩
  have hbO : IsBoundedUnder (· ≤ ·) atTop (freq (other (periodicSections d P))) :=
    isBoundedUnder_of ⟨1,fun N =>
      (proportion_mem (other (periodicSections d P) ∩ Set.Ici 3) N).2⟩
  have hh := liminf_le_liminf (Eventually.of_forall (freq_mono_subset hsub))
    hbS hbO.isCoboundedUnder_ge
  rwa [hlim.liminf_eq] at hh

end TaylorGalois.Frequency.Period

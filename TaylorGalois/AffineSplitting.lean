import TaylorGalois.BinomialGalois
import TaylorGalois.ReciprocalHalf

/-! # The reciprocal section splits over the binomial splitting field -/

open Polynomial TaylorGalois.Reciprocal
namespace TaylorGalois.Binomial

theorem T_splits {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
    {s t : K} {n : ℕ} (hs : Admissible s) (ht : t ≠ 0)
    (h : ((scaled s t n).map (algebraMap K E)).Splits) :
    ((T s n).map (algebraMap K E)).Splits := by
  let f : K[X] := C t⁻¹ * (1 - X)
  have he : (scaled s t n).comp f = C (b (s+1) n) * T s n := by
    rw [scaled, comp_assoc, mul_comp, C_comp, X_comp, ← affine_B hs]
    simp [f, ← mul_assoc, ← map_mul, ht]
  have hd : (f.map (algebraMap K E)).natDegree ≤ 1 := by
    rw [natDegree_map_eq_of_injective (algebraMap K E).injective]
    exact natDegree_mul_le.trans (by
      rw [natDegree_C, zero_add]
      exact natDegree_sub_le _ _ |>.trans (by simp))
  have h' := h.comp_of_natDegree_le_one hd
  rw [← map_comp, he, Polynomial.map_mul, map_C] at h'
  exact (splits_mul_iff_right (by simpa using gamma_ne_zero hs n)
    (Splits.C (algebraMap K E (b (s+1) n)))).mp h'

theorem central_row_splits (n : ℕ) :
    ((row 1 2 n (multiplier n)).map (algebraMap ℚ (central ℚ n).SplittingField)).Splits := by
  have hc := SplittingField.splits (central ℚ n)
  let K := (central ℚ n).SplittingField
  have hs : ((scaled (1/2 : ℚ) 4 n).map (algebraMap ℚ K)).Splits := by
    rw [← central_eq_scaled ℚ n]
    exact hc
  have h := T_splits (admissible_half ℚ) (by norm_num) hs
  rw [T_half] at h
  rw [← half_eq_row]
  simpa using h

end TaylorGalois.Binomial

import TaylorGalois.CatalanSmall

/-!
# The exceptional small Catalan discriminants

For degrees four and six we evaluate the resultant with the derivative
by a short sequence of exact polynomial divisions over ℚ. The multipliers
clear denominators so that all lists contain only integers in ascending
order. Degrees two and three were computed in `CatalanSmall`.
-/

namespace TaylorGalois.Catalan
open Polynomial

noncomputable section

private def row : List ℤ → ℚ[X]
  | [] => 0
  | a :: l => C (a : ℚ) + X * row l

private theorem row_coeff (l : List ℤ) (i : ℕ) :
    (row l).coeff i = ((l[i]?.getD 0 : ℤ) : ℚ) := by
  induction l generalizing i with
  | nil => simp [row]
  | cons a l ih =>
    cases i with
    | zero => simp [row]
    | succ i =>
      rw [row, coeff_add, coeff_X_mul, ih, coeff_C, if_neg (by omega), zero_add]
      rfl

private theorem row_deg {l : List ℤ} {m : ℕ} (hl : l.length ≤ m+1) :
    (row l).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [row_coeff, List.getElem?_eq_none (by omega)]
  simp

private theorem step (m : ℕ) (f g h t : List ℤ) (u v : ℚ) (hu : u ≠ 0)
    (hl : g.length ≤ m+2 ∧ h.length ≤ m+1 ∧ t.length ≤ 2)
    (he : C u * row f = C v * row h + row g * row t) :
    resultant (row f) (row g) (m+2) (m+1) =
      ((g[m+1]?.getD 0 : ℤ) : ℚ)^2 * v^(m+1) *
        resultant (row g) (row h) (m+1) m / u^(m+1) := by
  have hs : Even ((m+2)*(m+1)) := by
    rw [mul_comm]
    exact Nat.even_mul_succ_self _
  have ht : (row t).natDegree ≤ 1 := row_deg hl.2.2
  have hh : (C v * row h).natDegree ≤ m :=
    natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact row_deg hl.2.1)
  rw [eq_div_iff (pow_ne_zero _ hu), mul_comm _ (u^_), ← resultant_C_mul_left, he,
    resultant_add_mul_left _ _ _ _ _ (by omega) (row_deg hl.1), resultant_comm,
    hs.neg_one_pow, one_mul, resultant_add_right_deg _ _ _ m 2 hh,
    resultant_C_mul_right, row_coeff, mul_assoc]

theorem discr_Q_four : (Q ℚ 4).discr = 533489 := by
  let f4 : List ℤ := [14,5,2,1,1]
  let f3 : List ℤ := [5,4,3,4]
  let f2 : List ℤ := [219,56,13]
  let f1 : List ℤ := [235,-2]
  let f0 : List ℤ := [1]
  have h2 := step 2 f4 f3 f2 [1,4] 16 1
    (by norm_num) (by norm_num [f4,f3,f2]) (by norm_num [f4,f3,f2,row,C_ofNat]; ring)
  have h1 := step 1 f3 f2 f1 [-185,52] 169 176
    (by norm_num) (by norm_num [f3,f2,f1]) (by norm_num [f3,f2,f1,row,C_ofNat]; ring)
  have h0 := step 0 f2 f1 f0 [-3167,-26] 4 745121
    (by norm_num) (by norm_num [f2,f1,f0]) (by norm_num [f2,f1,f0,row,C_ofNat]; ring)
  have hf : Q ℚ 4 = row f4 := by
    norm_num [Q_succ, f4, row, C_ofNat, show c 2 = 2 by decide, show c 3 = 5 by decide, show c 4 = 14 by decide]
    ring
  have hg : derivative (Q ℚ 4) = row f3 := by
    rw [hf]
    norm_num [f4,f3,row,derivative_mul,C_ofNat]
    ring
  have h := resultant_deriv (f := Q ℚ 4) (natDegree_pos_iff_degree_pos.mp
    (by rw [(Q_monic 4).2]; decide))
  rw [(Q_monic 4).2, (Q_monic 4).1.leadingCoeff, hg, hf,
    h2, h1, h0, resultant_zero_right_deg] at h
  norm_num [f0, f1, f2, f3, row_coeff] at h
  rw [hf]
  linarith only [h]


theorem discr_Q_six : (Q ℚ 6).discr = -1318026434480736 := by
  let f6 : List ℤ := [132,42,14,5,2,1,1]
  let f5 : List ℤ := [42,28,15,8,5,6]
  let f4 : List ℤ := [4710,1232,321,82,19]
  let f3 : List ℤ := [52362,-1048,-211,-32]
  let f2 : List ℤ := [-187530,95704,-45]
  let f1 : List ℤ := [140674440,-71713127]
  let f0 : List ℤ := [1]
  have h4 := step 4 f6 f5 f4 [1,6] 36 1
    (by norm_num) (by norm_num [f6,f5,f4]) (by norm_num [f6,f5,f4,row,C_ofNat]; ring)
  have h3 := step 3 f5 f4 f3 [-397,114] 361 36
    (by norm_num) (by norm_num [f5,f4,f3]) (by norm_num [f5,f4,f3,row,C_ofNat]; ring)
  have h2 := step 2 f4 f3 f2 [1385,-608] 1024 361
    (by norm_num) (by norm_num [f4,f3,f2]) (by norm_num [f4,f3,f2,row,C_ofNat]; ring)
  have h1 := step 1 f3 f2 f1 [3072023,1440] 2025 4096
    (by norm_num) (by norm_num [f3,f2,f1]) (by norm_num [f3,f2,f1,row,C_ofNat]; ring)
  have h0 := step 0 f2 f1 f0 [-6856902756608,3227090715] 5142772584118129 166812720613968150
    (by norm_num) (by norm_num [f2,f1,f0]) (by norm_num [f2,f1,f0,row,C_ofNat]; ring)
  have hf : Q ℚ 6 = row f6 := by
    norm_num [Q_succ, f6, row, C_ofNat, show c 2 = 2 by decide, show c 3 = 5 by decide, show c 4 = 14 by decide, show c 5 = 42 by decide, show c 6 = 132 by decide]
    ring
  have hg : derivative (Q ℚ 6) = row f5 := by
    rw [hf]
    norm_num [f6,f5,row,derivative_mul,C_ofNat]
    ring
  have h := resultant_deriv (f := Q ℚ 6) (natDegree_pos_iff_degree_pos.mp
    (by rw [(Q_monic 6).2]; decide))
  rw [(Q_monic 6).2, (Q_monic 6).1.leadingCoeff, hg, hf,
    h4, h3, h2, h1, h0, resultant_zero_right_deg] at h
  norm_num [f0, f1, f2, f3, f4, f5, row_coeff] at h
  rw [hf]
  linarith only [h]


end
end TaylorGalois.Catalan

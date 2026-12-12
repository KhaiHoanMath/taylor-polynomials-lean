import TaylorGalois.SekiLocal
import TaylorGalois.CatalanBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Estimates for a factor of a Catalan section

The auxiliary polynomial (X − 3) Qₙ + 3 cₙ gives the inner radius 2 from
degree six onwards. If the mean of the roots of a factor is 2, the mean
squared distance to 4 equals the mean squared distance to 0. The geometric
mean bound then controls the value of the factor at 4.
-/

open Polynomial Finset

namespace TaylorGalois.Catalan.Seki
noncomputable section

private def majorant : ℕ → ℝ
  | 0 => 2
  | n+1 => 2 * (majorant n + |(c (n+1) : ℝ) - 3 * c n|)

private def aux (n : ℕ) (z : ℂ) : ℂ :=
  (z-3) * (Q ℂ n).eval z + 3 * c n

private theorem aux_bound (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2) : ‖aux n z‖ ≤ majorant n := by
  induction n with
  | zero => simpa [aux, majorant] using hz
  | succ n ih =>
    let t := (c (n+1) : ℝ) - 3 * c n
    have he : aux (n+1) z = z * (aux n z + (t : ℂ)) := by
      unfold aux t
      rw [Q_succ, eval_add, eval_mul, eval_X, eval_natCast]
      push_cast
      ring
    rw [he, norm_mul, majorant]
    apply mul_le_mul hz _ (norm_nonneg _) (by norm_num)
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add_left ih _

private theorem majorant_lt {n : ℕ} (hn : 6 ≤ n) : majorant n < 3 * c n := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [majorant, show c 2 = 2 by decide, show c 3 = 5 by decide,
      show c 4 = 14 by decide, show c 5 = 42 by decide, show c 6 = 132 by decide]
  | succ n hn ih =>
    have h : (n + 2) * (3 * c n) ≤ (n + 2) * c (n+1) := by
      rw [succ_mul_c_succ]
      nlinarith [Nat.mul_le_mul_right (c n) hn]
    have hc : 3 * (c n : ℝ) ≤ c (n+1) := by
      exact_mod_cast Nat.le_of_mul_le_mul_left h (by omega)
    rw [majorant, abs_of_nonneg (sub_nonneg.mpr hc)]
    linarith [Nat.cast_nonneg (α := ℝ) (c n)]

theorem two_lt_norm {n : ℕ} (hn : 6 ≤ n) {z : ℂ} (hr : (Q ℂ n).IsRoot z) : 2 < ‖z‖ := by
  by_contra! hz
  have h := (aux_bound n hz).trans_lt (majorant_lt hn)
  rw [aux, show (Q ℂ n).eval z = 0 from hr, mul_zero, zero_add, norm_mul,
    Complex.norm_natCast, Complex.norm_ofNat] at h
  exact (lt_irrefl _ h)

variable {n m : ℕ} {F : ℤ[X]}

private theorem norm_int_eq (a : ℤ) : ‖(a : ℂ)‖ = (a.natAbs : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem norm_block_constant (hF : F.Monic)
    {x : Fin m → ℂ} (he : F.map (Int.castRingHom ℂ) = block x) :
    ((F.coeff 0).natAbs : ℝ) = ∏ i, ‖x i‖ := by
  have h := (block_formulas hF he).2.2.1
  apply_fun (‖·‖) at h
  rw [norm_prod, norm_int_eq, Int.natAbs_mul, Int.natAbs_pow,
    show (-1 : ℤ).natAbs = 1 by decide, one_pow, one_mul] at h
  exact h

theorem constant_lower (hn : 6 ≤ n) (hF : F.Monic) (hp : 0 < F.natDegree) (hd : F ∣ Q ℤ n) :
    2^F.natDegree < (F.coeff 0).natAbs := by
  obtain ⟨m, x, he⟩ := exists_block (hF.map (Int.castRingHom ℂ)) (IsAlgClosed.splits _)
  have hm := (block_formulas hF he).1
  rw [hm] at hp ⊢
  rw [← Nat.cast_lt (α := ℝ), norm_block_constant hF he, Nat.cast_pow, Nat.cast_ofNat]
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hp⟩, mem_univ _⟩
  simpa using prod_lt_prod_of_nonempty (f := fun _ ↦ (2 : ℝ)) (fun _ _ ↦ by norm_num)
    (fun i _ ↦ two_lt_norm hn (block_roots hd he i)) hne

theorem constant_upper (hn : 1 ≤ n) (hF : F.Monic) (hd : F ∣ Q ℤ n) :
    (F.coeff 0).natAbs ≤ 4^F.natDegree := by
  obtain ⟨m, x, he⟩ := exists_block (hF.map (Int.castRingHom ℂ)) (IsAlgClosed.splits _)
  rw [(block_formulas hF he).1, ← Nat.cast_le (α := ℝ), norm_block_constant hF he,
    Nat.cast_pow, Nat.cast_ofNat]
  simpa using prod_le_prod (s := univ) (fun i _ ↦ norm_nonneg (x i))
    (fun i _ ↦ (norm_lt_four hn (block_roots hd he i)).le)

theorem defect_bound (hn : 1 ≤ n) (hF : F.Monic) (hd : F ∣ Q ℤ n) :
    (defect F).natAbs ≤ 6 * F.natDegree := by
  obtain ⟨m, x, he⟩ := exists_block (hF.map (Int.castRingHom ℂ)) (IsAlgClosed.splits _)
  obtain ⟨hm, ht, _⟩ := block_formulas hF he
  have hs : ‖tr x‖ ≤ m * 4 := by
    apply (norm_sum_le univ x).trans
    simpa [nsmul_eq_mul] using sum_le_sum (s := univ) fun i _ ↦ (norm_lt_four hn
      (block_roots hd he i)).le
  have hnext : F.nextCoeff.natAbs ≤ m * 4 := by
    rw [← Nat.cast_le (α := ℝ), ← norm_int_eq, ht, norm_neg, Nat.cast_mul, Nat.cast_ofNat]
    exact hs
  unfold defect
  rw [hm]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 by decide]
  omega


/-- A pointwise exponential form of the mean inequality, adapted to
reflection in 2. After multiplication the exponent is the trace defect
divided by 4. -/
private theorem reflected_bound {z : ℂ} (hz : ‖z‖ < 4) :
    ‖4-z‖ ≤ 4 * Real.exp ((2-z.re)/4) := by
  have h : ‖4-z‖^2 = 16 + ‖z‖^2 - 8*z.re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have hz2 : ‖z‖^2 ≤ 16 := by nlinarith [norm_nonneg z]
  have hle : ‖4-z‖ ≤ 6 - z.re := by nlinarith [sq_nonneg (‖4-z‖ - 4)]
  linarith [Real.add_one_le_exp ((2 - z.re)/4)]

theorem eval_four_upper (hn : 1 ≤ n) (hF : F.Monic) (hd : F ∣ Q ℤ n) (hz : defect F = 0) :
    (F.eval 4).natAbs ≤ 4^F.natDegree := by
  obtain ⟨m, x, he⟩ := exists_block (hF.map (Int.castRingHom ℂ)) (IsAlgClosed.splits _)
  obtain ⟨hm, ht, _, hf⟩ := block_formulas hF he
  have htr : ∑ i, (x i).re = m * 2 := by
    have ht' : tr x = (m : ℂ) * 2 := by
      have h : ((defect F : ℤ) : ℂ) = 0 := by rw [hz, Int.cast_zero]
      unfold defect at h
      push_cast at h
      rw [hm, ht] at h
      linear_combination -h
    rw [← Complex.re_sum, ← tr, ht']
    simp
  rw [hm, ← Nat.cast_le (α := ℝ), ← norm_int_eq, hf, norm_prod, Nat.cast_pow, Nat.cast_ofNat]
  apply (prod_le_prod (fun i _ ↦ norm_nonneg (4 - x i)) fun i _ ↦
    reflected_bound (norm_lt_four hn (block_roots hd he i))).trans
  rw [prod_mul_distrib, ← Real.exp_sum, ← sum_div, sum_sub_distrib, htr]
  simp [nsmul_eq_mul]

theorem gap_bound (hn : 1 ≤ n) (hF : F.Monic) (hd : F ∣ Q ℤ n) (hz : defect F = 0) :
    (gap F).natAbs ≤ 2 * 4^F.natDegree := by
  unfold gap
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_pow, show (-1 : ℤ).natAbs = 1 by decide, one_pow, one_mul,
    two_mul]
  exact Nat.add_le_add (eval_four_upper hn hF hd hz) (constant_upper hn hF hd)

end
end TaylorGalois.Catalan.Seki

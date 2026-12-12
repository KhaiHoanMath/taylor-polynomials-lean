import TaylorGalois.SekiBounds
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# A prime value test for small Catalan sections

If an integer point z has distance at least r+4 from the origin, the value
of every nonconstant monic divisor of Qₙ at z has absolute value greater
than r. Hence |Qₙ(z)| = pr with p prime precludes a proper factorization.
-/

open Polynomial Finset

namespace TaylorGalois.Catalan.Seki

/-- Evaluate a Catalan coefficient in linear time using its recurrence. -/
private def fastCoeff : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * (2*n+1) * fastCoeff n / (n+2)

private theorem fastCoeff_eq (n : ℕ) : fastCoeff n = c n := by
  induction n with
  | zero => simp [fastCoeff]
  | succ n ih =>
    rw [fastCoeff, ih, ← succ_mul_c_succ, Nat.mul_div_cancel_left _ (by omega)]

/-- Horner evaluation of the integer polynomial. -/
def value (z : ℤ) : ℕ → ℤ
  | 0 => 1
  | n+1 => z * value z n + fastCoeff (n+1)

theorem value_eq (z : ℤ) (n : ℕ) : value z n = (Q ℤ n).eval z := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value, fastCoeff_eq, ih, Q_succ, eval_add, eval_mul, eval_X, eval_natCast]

private theorem int_norm (a : ℤ) : ‖(a : ℂ)‖ = (a.natAbs : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem factor_value_lower {n r : ℕ} (hn : 0 < n) {z : ℤ} (hr : 1 ≤ r)
    (hz : r+4 ≤ z.natAbs) {F : ℤ[X]} (hF : F.Monic)
    (hd : F.natDegree ≠ 0) (hf : F ∣ Q ℤ n) : r < (F.eval z).natAbs := by
  obtain ⟨m, x, he⟩ := exists_block (hF.map (Int.castRingHom ℂ)) (IsAlgClosed.splits _)
  rw [(block_formulas hF he).1] at hd
  have hm : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hd⟩, mem_univ _⟩
  have hz' : (r : ℝ) + 4 ≤ ‖(z : ℂ)‖ := by rw [int_norm]; exact_mod_cast hz
  have hlt (i : Fin m) : (r : ℝ) < ‖(z : ℂ) - x i‖ := by
    linarith [norm_lt_four hn (block_roots hf he i), norm_sub_norm_le (z : ℂ) (x i)]
  have hev : ((F.eval z : ℤ) : ℂ) = ∏ i, ((z : ℂ) - x i) := by
    have h := eval_map_apply (p := F) (Int.castRingHom ℂ) z
    rw [he, block, eval_prod] at h
    simpa using h.symm
  rw [← Nat.cast_lt (α := ℝ), ← int_norm, hev, norm_prod]
  apply (le_self_pow₀ (show 1 ≤ (r : ℝ) by exact_mod_cast hr) hd).trans_lt
  simpa using prod_lt_prod_of_nonempty (f := fun _ ↦ (r : ℝ)) (fun _ _ ↦ by positivity)
    (fun i _ ↦ hlt i) hm

theorem irreducible_of_value {n p : ℕ} (z : ℤ) (r : ℕ) (hn : 0 < n) (hr : 1 ≤ r)
    (hz : r+4 ≤ z.natAbs) (hp : p.Prime) (hv : (value z n).natAbs = p * r) :
    Irreducible (Q ℚ n) := by
  rw [← map_Q (Int.castRingHom ℚ)]
  refine (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (Q_monic (R := ℤ) n).1.isPrimitive).mp ?_
  rw [(Q_monic n).1.irreducible_iff_natDegree]
  constructor
  · intro he
    have h := (Q_monic (R := ℤ) n).2
    rw [he, natDegree_one] at h
    omega
  intro F G hF hG he
  by_contra! hne
  have hf := factor_value_lower hn hr hz hF hne.1 (he ▸ dvd_mul_right F G)
  have hg := factor_value_lower hn hr hz hG hne.2 (he ▸ dvd_mul_left G F)
  rw [value_eq, ← he, eval_mul, Int.natAbs_mul] at hv
  have hd : p ∣ (F.eval z).natAbs * (G.eval z).natAbs := hv ▸ dvd_mul_right _ _
  rcases hp.dvd_or_dvd hd with h | h
  · exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_dvd (by omega) h)
      hg (by omega))) hv.symm
  · rw [mul_comm] at hv
    exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_dvd (by omega) h)
      hf (by omega))) hv.symm

end TaylorGalois.Catalan.Seki


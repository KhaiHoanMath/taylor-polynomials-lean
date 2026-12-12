import TaylorGalois.SekiBounds
import TaylorGalois.SekiTwo
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Irreducibility of reciprocal Catalan sections from a prime product bound

We follow the trace strategy of Seki. A second use of Frobenius, on the
product of the roots, permits a short endpoint argument in place of
lifting all centered coefficients.
-/

open Polynomial Finset TaylorGalois.Primes

namespace TaylorGalois.Catalan.Seki
noncomputable section

variable {n : ℕ} {F G : ℤ[X]}

private theorem defect_zero (hn : 1 ≤ n) (hp : 9*n^2 < ∏ p ∈ window n, p)
    (hF : F.Monic) (hG : G.Monic) (h : Q ℤ n = F * G) :
    defect F = 0 ∨ defect G = 0 := by
  have hb : (defect F * defect G).natAbs ≤ 9*n^2 := by
    rw [Int.natAbs_mul]
    apply (Nat.mul_le_mul (defect_bound hn hF (h ▸ dvd_mul_right F G))
      (defect_bound hn hG (h ▸ dvd_mul_left G F))).trans
    rw [← degree_add hF hG h]
    nlinarith [sq_nonneg ((F.natDegree : ℤ) - G.natDegree)]
  rw [← mul_eq_zero]
  by_contra hne
  have hd := window_dvd_defects hF hG h
  exact (not_le.mpr hp) ((Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd).trans hb)

theorem trivial_of_defect_zero (hn : 6 ≤ n) (hp : 2^n < ∏ p ∈ window n, p)
    (hF : F.Monic) (hG : G.Monic) (h : Q ℤ n = F * G)
    (hz : defect F = 0) : F.natDegree = 0 := by
  obtain ⟨hg, hgap⟩ := window_dvd_of_defect_eq_zero hF hG h hz
  have hdG : G ∣ Q ℤ n := h ▸ dvd_mul_left G F
  have hdF : F ∣ Q ℤ n := h ▸ dvd_mul_right F G
  have hb := (Nat.le_of_dvd (Int.natAbs_pos.mpr (constant_ne_zero h).2) hg).trans
    (constant_upper (by omega) hG hdG)
  have hdeg : 2 * F.natDegree < n := by
    have hl := hp.trans_le hb
    rw [show 4 = 2^2 by decide, ← pow_mul] at hl
    have := degree_add hF hG h
    by_contra! hn
    exact hl.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
  have hlt : (gap F).natAbs < ∏ p ∈ window n, p := by
    apply lt_of_le_of_lt _ hp
    apply (gap_bound (by omega) hF hdF hz).trans
    rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hdeg
  have he : gap F = 0 := by
    by_contra hne
    exact hlt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hgap)
  by_contra hne
  exact (constant_lower hn hF (Nat.pos_of_ne_zero hne) hdF).not_ge
    (constant_bound_of_gap_eq_zero hF h he)

theorem irreducible_Q_of_products (hn : 6 ≤ n) (hp : 2^n < ∏ p ∈ window n, p)
    (hp' : 9*n^2 < ∏ p ∈ window n, p) : Irreducible (Q ℚ n) := by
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
  rcases defect_zero (by omega) hp' hF hG he.symm with hz | hz
  · exact .inl (trivial_of_defect_zero hn hp hF hG he.symm hz)
  · exact .inr (trivial_of_defect_zero hn hp hG hF (he.symm.trans (mul_comm _ _)) hz)

theorem irreducible_Q_of_window (hn : 9 ≤ n) (hp : 2^(n+1) < ∏ p ∈ window n, p) :
    Irreducible (Q ℚ n) := by
  apply irreducible_Q_of_products (by omega)
  · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)) hp
  apply lt_of_le_of_lt _ hp
  clear hp
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ _ (n+1)]
    nlinarith

end
end TaylorGalois.Catalan.Seki



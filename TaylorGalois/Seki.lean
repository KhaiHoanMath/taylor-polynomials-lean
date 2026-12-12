import TaylorGalois.SekiSmall
import TaylorGalois.SekiWindow
import TaylorGalois.WindowBounds

/-!
# Irreducibility of all positive-degree Catalan sections

This proves the irreducibility result of Seki used in §5. The proof for
large degrees uses the two Frobenius congruences of `SekiLocal`, the
archimedean estimates of `SekiBounds` and the content argument of
`SekiTwo`. The finite checks use primality certificates and prime products.
-/

open Polynomial Finset

namespace TaylorGalois.Primes

theorem two_pow_lt_window_prod {n : ℕ} (hn : 21 ≤ n) :
    2^(n+1) < ∏ p ∈ window n, p := by
  rcases lt_or_ge n 32768 with h | h
  · exact two_pow_lt_window_small hn h
  · exact two_pow_lt_window_large h

end TaylorGalois.Primes

namespace TaylorGalois.Catalan

theorem irreducible_Q {n : ℕ} (hn : 0 < n) : Irreducible (Q ℚ n) := by
  rcases le_or_gt n 20 with h | h
  · exact Seki.irreducible_Q_upto_twenty hn h
  · exact Seki.irreducible_Q_of_window (by omega) (Primes.two_pow_lt_window_prod h)

private theorem unit_of_reverse {f : ℚ[X]} (hc : f.coeff 0 ≠ 0) (hu : IsUnit f.reverse) :
    IsUnit f := by
  have hd := natDegree_eq_zero_of_isUnit hu
  rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr hc), Nat.sub_zero] at hd
  rw [eq_C_of_natDegree_eq_zero hd] at hu ⊢
  rwa [reverse_C] at hu

theorem natDegree_P (n : ℕ) : (P ℚ n).natDegree = n := by
  have hc : (Q ℚ n).coeff 0 ≠ 0 := by
    have he := coeff_Q (R := ℚ) (le_refl n)
    rw [Nat.sub_self] at he
    rw [he]
    exact Nat.cast_ne_zero.mpr (c_pos n).ne'
  rw [← reverse_Q, reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr hc),
    Nat.sub_zero, (Q_monic n).2]

theorem reverse_P (n : ℕ) : (P ℚ n).reverse = Q ℚ n := by
  rw [Polynomial.reverse, natDegree_P, reflect_P]

theorem irreducible_P {n : ℕ} (hn : 0 < n) : Irreducible (P ℚ n) := by
  refine ⟨not_isUnit_of_natDegree_pos _ (by rwa [natDegree_P]), ?_⟩
  intro f g hfg
  have hc : (P ℚ n).coeff 0 ≠ 0 := by
    rw [← reverse_Q, coeff_zero_reverse, (Q_monic n).1.leadingCoeff]
    exact one_ne_zero
  rw [hfg, mul_coeff_zero] at hc
  have hi := irreducible_Q hn
  rw [← reverse_P, hfg, reverse_mul_of_domain] at hi
  exact (hi.isUnit_or_isUnit rfl).imp (unit_of_reverse (left_ne_zero_of_mul hc))
    (unit_of_reverse (right_ne_zero_of_mul hc))

end TaylorGalois.Catalan

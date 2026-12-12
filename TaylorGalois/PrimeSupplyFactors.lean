import TaylorGalois.PrimeSupplyRough

/-!
# Avoiding complementary divisors

A block obstruction can be tested one factorization at a time. Only two
divisors have to be avoided at once. This gives a criterion independent
of the number of prime factors of the degree.
-/

namespace TaylorGalois.PrimeSupply
open Finset Reciprocal

private theorem one_factor {b d : ℕ} (hd : (2 * penalty b) ^ 2 ≤ d) :
    (penalty b : ℝ) * (1 / Real.sqrt d) ≤ 1 / 2 := by
  have hpos : 0 < penalty b := by unfold penalty; omega
  have h : 2 * (penalty b : ℝ) ≤ Real.sqrt d :=
    (Real.le_sqrt' (by positivity)).mpr (by exact_mod_cast hd)
  have h₁ : 0 < Real.sqrt d := by
    have : 0 < (penalty b : ℝ) := by positivity
    linarith
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ h₁ (by norm_num)]
  linarith

theorem avoid_factor {a : ℤ} {b C n : ℕ} (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b C ≤ n) {m r : ℕ} (hm : (2 * penalty b) ^ 2 ≤ m)
    (hmr : m ≤ r) (he : m * r = n) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬ m ∣ j ∧ ¬ r ∣ j := by
  have hm0 : 0 < m := lt_of_lt_of_le (by unfold penalty; positivity) hm
  have ht : ∀ d ∈ ({m, r} : Finset ℕ), 0 < d ∧ d ∣ n := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rw [← he]
    rcases hd with rfl | rfl
    · exact ⟨hm0, dvd_mul_right _ _⟩
    · exact ⟨by omega, dvd_mul_left _ _⟩
  have hcost : (penalty b : ℝ) * (∑ q ∈ ({m, r} : Finset ℕ), 1 / Real.sqrt q) ≤ 1 := by
    rw [mul_sum]
    by_cases hmr' : m = r
    · subst r
      simp only [insert_eq_of_mem (mem_singleton_self m), sum_singleton]
      linarith [one_factor hm]
    · rw [sum_insert (by simpa using hmr'), sum_singleton]
      linarith [one_factor hm, one_factor (hm.trans hmr)]
  have hs : 3 ≤ n.sqrt := Nat.le_sqrt.mpr (by unfold bound at hn; omega)
  have hcard : ({n, n - 1, 1} : Finset ℕ).card ≤ n.sqrt := by
    have h₁ := card_insert_le n {n - 1, 1}
    have h₂ := card_insert_le (n - 1) {1}
    rw [card_singleton] at h₂
    omega
  obtain ⟨p, j, w, hl, hj, hw⟩ := avoid_divisors h hb hn ht hcost _ hcard
  simp only [mem_insert, mem_singleton] at hj
  have := w.le
  have := w.pos
  exact ⟨p, j, w, hl, by omega, by omega, hw m (by simp), hw r (by simp)⟩

end TaylorGalois.PrimeSupply


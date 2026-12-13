import TaylorGalois.TailIrreducibleFactors

/-!
# Prime-power and short-factor criteria for positive Taylor sections

For the section at degree n evaluated at X^d, the first edge of
the reversed polynomial has length (n+1-k)d. Its height at p is
the multiplicity of p in N+1.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

variable {N k n d : ℕ}

/-- The integral polynomial before removing the change of variable X ↦ X^d. -/
abbrev inflated (N k n d : ℕ) := expand ℤ d (integral N k n)

theorem integral_degree (N : ℕ) (hn : k ≤ n) : (integral N k n).natDegree = n := by
  rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int, integral_map]
  exact section_degree (by positivity) hn

theorem inflated_degree (N d : ℕ) (hn : k ≤ n) :
    (inflated N k n d).natDegree = n*d := by
  rw [inflated, natDegree_expand, integral_degree N hn]

private theorem inflated_edge (N : ℕ) (hk : 0 < k) (hn : k ≤ n) (hd : 0 < d) :
    let P := inflated N k n d
    let m := (n+1-k)*d
    (∀ i < m, P.reverse.coeff 0 ∣ P.reverse.coeff i) ∧ P.reverse.coeff m = 1 := by
  have he : n*d = (k-1)*d + (n+1-k)*d := by
    rw [← add_mul,show k-1+(n+1-k) = n by omega]
  dsimp only
  constructor
  · intro i hi
    rw [coeff_zero_reverse, leadingCoeff,coeff_reverse,inflated_degree N d hn,
      revAt_le (by omega),inflated,coeff_expand_mul hd,coeff_expand hd]
    split
    · rename_i hm
      have ht := Nat.div_mul_cancel hm
      have h₁ : k ≤ (n*d-i)/d := by
        by_contra! h
        have := Nat.mul_le_mul_right d (show (n*d-i)/d ≤ k-1 by omega)
        omega
      have h₂ : (n*d-i)/d ≤ n := by
        apply Nat.le_of_mul_le_mul_right _ hd
        omega
      rw [integral_coeff,integral_coeff,if_pos le_rfl,if_pos h₂,if_neg (not_lt.mpr hn),
        if_neg (not_lt.mpr h₁)]
    · exact dvd_zero _
  · rw [coeff_reverse,inflated_degree N d hn,revAt_le (by omega),
      show n*d - (n+1-k)*d = (k-1)*d by omega, inflated,coeff_expand_mul hd,integral_coeff,
      if_pos (by omega), if_pos (by omega)]

theorem irreducible_inflated (hN : 0 < N) (hk : 0 < k) (hn : k ≤ n)
    (hc : k.Coprime (n+1)) (hd : 0 < d)
    (hp : ∀ p : ℕ, p.Prime → p ∣ N+1 → ((n+1-k)*d).Coprime (padicValNat p (N+1)))
    (ht : EdgeFinish (inflated N k n d) (N+1) ((n+1-k)*d)) :
    Irreducible (expand ℚ d (positive N k n)) := by
  have h₀ : (inflated N k n d).coeff 0 = 1 := by
    simpa [integral_coeff, hk] using coeff_expand_mul hd (integral N k n) 0
  have hl : (inflated N k n d).leadingCoeff = ((N+1:ℕ):ℤ) := by
    rw [leadingCoeff,inflated_degree N d hn,inflated,coeff_expand_mul hd,integral_coeff,
      if_pos le_rfl,if_neg (not_lt.mpr hn),Nat.cast_add_one]
  have hr : ∀ z : ℂ, ((inflated N k n d).map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ < 1 := by
    intro z hz
    have he : (integral N k n).map (Int.castRingHom ℂ) =
        (positive N k n).map (algebraMap ℚ ℂ) := by
      rw [← integral_map,map_map]
      congr 1
    rw [inflated,map_expand,he,expand_eq_comp_X_pow,IsRoot.def,eval_comp,eval_pow,eval_X] at hz
    have h := positive_root hN hn hc (z^d) hz
    rw [norm_pow] at h
    exact lt_of_not_ge (fun hge => h.not_ge (one_le_pow₀ hge))
  obtain ⟨he,hs⟩ := inflated_edge N hk hn hd
  rw [← integral_map,← map_expand]
  exact irreducible_of_edges h₀ hr (Nat.mul_pos (by omega) hd) (by omega) hl he hs hp ht

end TaylorGalois.Tail

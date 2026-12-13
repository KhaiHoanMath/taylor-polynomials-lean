import TaylorGalois.PrimeSupplyAP

/-! # Primes in proportional intervals in every fixed reduced residue class -/

namespace TaylorGalois.PrimeSupply
open Filter Finset

/-- Every reduced progression supplies an odd-index witness in the interval
used in the extremal comparison. The endpoints are strict. -/
theorem nearby_primes (m r b : ℕ) (hm : 0 < m) (hr : r.Coprime m) (hb : 2 ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ p ≡ r [MOD m] ∧
      (4*b+1)*n < 4*b*p ∧ 2*b*p < (2*b+1)*n := by
  have : NeZero m := ⟨hm.ne'⟩
  have hx := (ZMod.isUnit_iff_coprime _ _).mpr hr
  have hb₀ : 0 < b := by omega
  have hb' : 0 < (b : ℝ) := by positivity
  let t : ℝ := (4*b+1)/(4*b)
  let u : ℝ := (8*b+3)/(8*b)
  have htu : t < u := by unfold t u; field_simp; linarith
  obtain ⟨δ,hδ,hS⟩ := eventually_primes_product _ hx (show 0 < t by unfold t; positivity) htu
  filter_upwards [hS,eventually_gt_atTop 0] with n hn hn'
  obtain ⟨S,hp,hs⟩ := hn
  have hne : S.Nonempty := by
    by_contra! hz
    rw [hz, prod_empty, Real.log_one] at hs
    exact hs.not_ge (by positivity)
  obtain ⟨p,hp'⟩ := hne
  obtain ⟨hpr,hl,hu,he⟩ := hp p hp'
  refine ⟨p,hpr,(ZMod.natCast_eq_natCast_iff _ _ m).mp he,?_,?_⟩
  · unfold t at hl
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), mul_comm (p:ℝ)] at hl
    exact_mod_cast hl
  · unfold u at hu
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hu
    have h' : 2 * (b:ℝ) * p < (2*b+1)*n := by linarith [Nat.cast_pos (α:=ℝ) |>.mpr hn']
    exact_mod_cast h'

end TaylorGalois.PrimeSupply

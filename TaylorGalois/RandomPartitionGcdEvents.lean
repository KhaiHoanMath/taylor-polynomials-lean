import TaylorGalois.RandomPartitionGcd

/-!
# A quantitative large-gcd event for random partitions

The estimate keeps an explicit error in the pair-part probabilities.
It applies to arbitrary nonnegative finite weights; independence of the
parts is not assumed.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Finset
open scoped BigOperators Classical

variable {Ω : Type*} [Fintype Ω]

theorem partition_large_gcd_mass_le {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (rho : Ω → Multiset ℕ) {R N : ℕ} (hR : 0 < R)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hpair : ∀ k l : ℕ, 2 ≤ k → k ≤ N → 2 ≤ l → l ≤ N →
      eventMass w (fun x => ({k, l} : Multiset ℕ) ≤ rho x) ≤
        C / ((k : ℝ) * l) + ε) :
    eventMass w (fun x => ∃ k l : ℕ, 1 ≤ k ∧ k ≤ N ∧ 1 ≤ l ∧ l ≤ N ∧
      R < k.gcd l ∧ ({k, l} : Multiset ℕ) ≤ rho x) ≤
      C * (harmonic N : ℝ)^2 / R + (N : ℝ)^2 * ε := by
  let S := ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun x => R < x.1.gcd x.2)
  have hcover := eventMass_le_sum_of_cover hw S
    (fun x => ∃ k l : ℕ, 1 ≤ k ∧ k ≤ N ∧ 1 ≤ l ∧ l ≤ N ∧
      R < k.gcd l ∧ ({k, l} : Multiset ℕ) ≤ rho x)
    (fun z x => ({z.1, z.2} : Multiset ℕ) ≤ rho x) (by
      rintro x ⟨k, l, hk, hkN, hl, hlN, hg, he⟩
      exact ⟨(k,l), mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hkN⟩, mem_Icc.mpr ⟨hl,hlN⟩⟩,hg⟩,he⟩)
  have hbound : (∑ z ∈ S, eventMass w (fun x => ({z.1,z.2} : Multiset ℕ) ≤ rho x)) ≤
      ∑ z ∈ S, (C / ((z.1 : ℝ) * z.2) + ε) := by
    apply sum_le_sum
    intro z hz
    obtain ⟨hz, hg⟩ := mem_filter.mp hz
    obtain ⟨hk, hl⟩ := mem_product.mp hz
    obtain ⟨hkpos, hkN⟩ := mem_Icc.mp hk
    obtain ⟨hlpos, hlN⟩ := mem_Icc.mp hl
    have hgk : z.1.gcd z.2 ≤ z.1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    have hgl : z.1.gcd z.2 ≤ z.2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    exact hpair z.1 z.2 (by omega) hkN (by omega) hlN
  have hcard : S.card ≤ N * N := by
    calc
      _ ≤ ((Icc 1 N) ×ˢ (Icc 1 N)).card := card_filter_le _ _
      _ = _ := by simp
  have hsum : (∑ z ∈ S, C / ((z.1 : ℝ) * z.2)) =
      C * ∑ z ∈ S, 1 / ((z.1 : ℝ) * z.2) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  refine (hcover.trans hbound).trans ?_
  rw [sum_add_distrib, hsum, sum_const, nsmul_eq_mul]
  apply add_le_add
  · simpa only [mul_div_assoc] using
      mul_le_mul_of_nonneg_left (sum_large_gcd_reciprocal_le hR N) hC
  · apply mul_le_mul_of_nonneg_right _ hε
    exact_mod_cast (show S.card ≤ N^2 by simpa only [pow_two] using hcard)

/-- The same estimate with elementary logarithms, suitable for asymptotic
parameter choices in partition anatomy. -/
theorem partition_large_gcd_mass_le_log {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (rho : Ω → Multiset ℕ) {R N : ℕ} (hR : 0 < R)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hpair : ∀ k l : ℕ, 2 ≤ k → k ≤ N → 2 ≤ l → l ≤ N →
      eventMass w (fun x => ({k, l} : Multiset ℕ) ≤ rho x) ≤
        C / ((k : ℝ) * l) + ε) :
    eventMass w (fun x => ∃ k l : ℕ, 1 ≤ k ∧ k ≤ N ∧ 1 ≤ l ∧ l ≤ N ∧
      R < k.gcd l ∧ ({k, l} : Multiset ℕ) ≤ rho x) ≤
      C * (1 + Real.log N)^2 / R + (N : ℝ)^2 * ε := by
  apply (partition_large_gcd_mass_le hw rho hR hC hε hpair).trans
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg R)
  apply mul_le_mul_of_nonneg_left _ hC
  have hH : (0 : ℝ) ≤ harmonic N := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact sum_nonneg (fun _ _ => by positivity)
  exact pow_le_pow_left₀ hH (harmonic_le_one_add_log N) 2

end TaylorGalois.RandomPolynomial

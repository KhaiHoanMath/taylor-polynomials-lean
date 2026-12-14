import TaylorGalois.RandomPartitionSubsums
import TaylorGalois.RandomRationalFactorEvents

/-!
# Excluding small block-system subsums

A subsum of size j*n/r can be replaced by its complementary subsum,
so only j≤r/2 need be counted. Counting all pairs (r,j) up to R gives a
simple R² union bound; no estimate for the divisor function is needed.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Finset Filter
open scoped BigOperators Classical Topology

theorem block_subsum_half {rho : Multiset ℕ} {n r j : ℕ}
    (hs : rho.sum = n) (hr : r ∣ n) (hj : 1 ≤ j) (hjr : j < r)
    (hu : ∃ u : Multiset ℕ, u ≤ rho ∧ u.sum = n/r*j) :
    ∃ j' : ℕ, 1 ≤ j' ∧ 2*j' ≤ r ∧
      ∃ u : Multiset ℕ, u ≤ rho ∧ u.sum = n/r*j' := by
  by_cases hh : 2*j ≤ r
  · exact ⟨j,hj,hh,hu⟩
  obtain ⟨u,hu,hsu⟩ := hu
  refine ⟨r-j, by omega, by omega, rho-u, tsub_le_self, ?_⟩
  have hsum : (rho-u).sum + u.sum = n := by
    rw [← Multiset.sum_add, Multiset.sub_add_cancel hu, hs]
  have hprod : n/r*(r-j)+n/r*j = n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.div_mul_cancel hr]
  omega

theorem partition_block_subsum_mass_le {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (rho : Ω → Multiset ℕ)
    {n R : ℕ} (hs : ∀ x, (rho x).sum = n) {ε : ℝ} (hε : 0 ≤ ε)
    (hsub : ∀ r j : ℕ, 2 ≤ r → r ≤ R → r ∣ n → 1 ≤ j → 2*j ≤ r →
      eventMass w (fun x => ∃ u : Multiset ℕ, u ≤ rho x ∧ u.sum = n/r*j) ≤ ε) :
    eventMass w (fun x => ∃ r j : ℕ, 2 ≤ r ∧ r ≤ R ∧ r ∣ n ∧
      1 ≤ j ∧ j < r ∧ ∃ u : Multiset ℕ, u ≤ rho x ∧ u.sum = n/r*j) ≤
      (R : ℝ)^2 * ε := by
  let S := ((Icc 1 R) ×ˢ (Icc 1 R)).filter fun z => 2 ≤ z.1 ∧ z.1 ∣ n ∧ 2*z.2 ≤ z.1
  have hc := eventMass_le_sum_of_cover hw S
    (fun x => ∃ r j : ℕ, 2 ≤ r ∧ r ≤ R ∧ r ∣ n ∧
      1 ≤ j ∧ j < r ∧ ∃ u : Multiset ℕ, u ≤ rho x ∧ u.sum = n/r*j)
    (fun z x => ∃ u : Multiset ℕ, u ≤ rho x ∧ u.sum = n/z.1*z.2) (by
      rintro x ⟨r,j,hr,hrR,hrn,hj,hjr,hu⟩
      obtain ⟨j',hj',hjr',hu'⟩ := block_subsum_half (hs x) hrn hj hjr hu
      exact ⟨(r,j'), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨by omega,hrR⟩,mem_Icc.mpr ⟨hj',by omega⟩⟩,
        hr,hrn,hjr'⟩,hu'⟩)
  have hb : (∑ z ∈ S, eventMass w
      (fun x => ∃ u : Multiset ℕ, u ≤ rho x ∧ u.sum = n/z.1*z.2)) ≤ S.card * ε := by
    calc
      _ ≤ ∑ _z ∈ S, ε := by
        apply sum_le_sum
        intro z hz
        obtain ⟨hmem,hr,hrn,hj⟩ := mem_filter.mp hz
        obtain ⟨hrmem,hjmem⟩ := mem_product.mp hmem
        exact hsub z.1 z.2 hr (mem_Icc.mp hrmem).2 hrn (mem_Icc.mp hjmem).1 hj
      _ = _ := by simp
  have hcard : S.card ≤ R^2 := by
    calc
      _ ≤ ((Icc 1 R) ×ˢ (Icc 1 R)).card := card_filter_le _ _
      _ = _ := by simp [pow_two]
  exact (hc.trans hb).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hε)

end TaylorGalois.RandomPolynomial

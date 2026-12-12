import TaylorGalois.InertiaApplications
import TaylorGalois.InertiaCentral
import TaylorGalois.PrimeSupplyDensity

/-!
# Positive lower density of symmetric Galois groups

The successful degrees for the reciprocal sections work simultaneously for
all admissible rows. The same argument applies to the binomial and
central-binomial sections over a fixed number field.
-/

open Finset Filter Polynomial
open TaylorGalois.Reciprocal TaylorGalois.PrimeSupply TaylorGalois.Central
open scoped Classical
namespace TaylorGalois

variable {a : ℤ} {b n : ℕ}

theorem PrimeSupply.Rough.odd (hr : Rough b n) (hn : 0 < n) : Odd n := by
  by_contra ho
  have hd : 2 ∣ n := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
  have h₂ : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hn.ne'⟩
  have hs : (1:ℝ)/Real.sqrt 2 ≤ ∑ q ∈ n.primeFactors, 1/Real.sqrt q := by
    simpa using Finset.single_le_sum (f := fun q : ℕ => 1/Real.sqrt q)
      (fun _ _ => by positivity) h₂
  have hbase : (1:ℝ)/2 ≤ 1/Real.sqrt 2 := by
    have h : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    gcongr
  have hp : (3:ℝ) ≤ penalty b := by
    exact_mod_cast (show 3 ≤ penalty b by unfold penalty; omega)
  have hh := mul_le_mul hp (hbase.trans hs) (by norm_num) (by positivity)
  exact (by norm_num : ¬ (3:ℝ) * (1/2) ≤ 1) (hh.trans hr)

namespace Central

theorem coprime_window_of_rough (hn : bound 1 2 0 ≤ n) (hr : Rough 2 n) :
    CoprimeWindow n := by
  obtain ⟨p,j,w,hp,_,hj,hcop⟩ :=
    rough_degree (by decide : (1:ℤ).natAbs.Coprime 2) (by decide) hn hr
  obtain ⟨c,_,he⟩ := w.special
  have hpos : 0 < (p : ℤ) := by omega
  have hc : c = 1 := by
    push_cast at he
    have hc : 0 < c := pos_of_mul_pos_left (by omega : 0 < c*(p:ℤ)) hpos.le
    by_contra h
    have := mul_le_mul_of_nonneg_right (by omega : (2:ℤ) ≤ c) hpos.le
    omega
  rw [hc, one_mul] at he
  push_cast at he
  exact ⟨p,w.prime,w.large,by omega,by rwa [show p/2 = j by omega]⟩

end Central

variable (F : Type*) [Field F] [NumberField F]

/-- A positive lower density of degrees where every admissible reciprocal
row has full symmetric group over F. -/
theorem Reciprocal.symmetric_positive_density (h : a.natAbs.Coprime b)
    (hb : 2 ≤ b) {C : ℝ} (hC : 0 ≤ C) :
    ∃ d : ℕ, ∀ᶠ X : ℕ in atTop, X ≤ d * ((range X).filter fun n =>
      ∀ u : ℕ → ℚ, (∀ i ≤ n, u i ≠ 0) →
        (∀ p : ℕ, p.Prime → (n:ℝ) + C < p → ∀ i ≤ n, padicValRat p (u i) = 0) →
        image ((row a b n u).map (Rat.castHom F)) = ⊤).card := by
  apply rough_density_of_eventually b
  filter_upwards [eventually_ge_atTop (threshold F a b C), eventually_gt_atTop 0] with n hn hpos
  intro hr u hu hv
  exact (row_group_of_threshold F h hb hC hn (.inr hr) hu hv).2.2 (hr.odd hpos)

/-- Positive lower density for each fixed nonintegral binomial parameter. -/
theorem Binomial.symmetric_positive_density (h : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    ∃ d : ℕ, ∀ᶠ X : ℕ in atTop, X ≤ d * ((range X).filter fun n =>
      image (Binomial.B ((a:F)/b) n) = ⊤).card := by
  apply rough_density_of_eventually b
  filter_upwards [eventually_ge_atTop (threshold F a b 0), eventually_gt_atTop 0] with n hn hpos
  intro hr
  exact (group_of_threshold F h hb hn (.inr hr)).2.2.mpr
    (fun h => (Nat.not_even_iff_odd.mpr (hr.odd hpos)) h.1)

/-- The central-binomial family over any specified number field. -/
theorem Central.symmetric_positive_density :
    ∃ d : ℕ, ∀ᶠ X : ℕ in atTop, X ≤ d * ((range X).filter fun n =>
      image (Binomial.central F n) = ⊤).card := by
  apply rough_density_of_eventually 2
  filter_upwards [eventually_ge_atTop (bound 1 2 0), eventually_unramifiedAbove F,
    eventually_gt_atTop 0] with n hn hF hpos
  intro hr
  exact (field_of_coprime_window F (coprime_window_of_rough hn hr) hF).2
    (fun h => (Nat.not_even_iff_odd.mpr (hr.odd hpos)) h.1)

end TaylorGalois

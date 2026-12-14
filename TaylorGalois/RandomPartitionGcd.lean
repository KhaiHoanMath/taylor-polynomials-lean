import TaylorGalois.RandomPrimeHarmonic
import TaylorGalois.RandomRationalFactorEvents

/-!
# Large common divisors of two partition parts

This is the finite arithmetic and weighted union-bound argument of
Bary-Soroker--Koukoulopoulos--Kozma, Lemma 12.2. Repeated parts are
retained: the event `{k,l} ≤ rho` requires two occurrences when `k = l`.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Finset
open scoped BigOperators Classical

theorem sum_Ioc_reciprocal_square_le {R N : ℕ} (hR : 0 < R) :
    (∑ r ∈ Ioc R N, 1 / (r : ℝ)^2) ≤ 1 / (R : ℝ) := by
  by_cases hRN : R ≤ N
  · have hstrong : (∑ r ∈ Ioc R N, 1 / (r : ℝ)^2) ≤ 1 / (R : ℝ) - 1 / (N : ℝ) := by
      induction N, hRN using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [sum_Ioc_succ_top hn]
        have hnpos : (0 : ℝ) < n := by exact_mod_cast (hR.trans_le hn)
        have hstep : 1 / ((n : ℝ) + 1)^2 ≤ 1 / n - 1 / ((n : ℝ) + 1) := by
          field_simp
          nlinarith
        push_cast
        linarith
    exact hstrong.trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty_of_le (by omega), sum_empty]
    positivity

private def gcdCoordinates (x : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
  (x.1.gcd x.2, (x.1 / x.1.gcd x.2, x.2 / x.1.gcd x.2))

private theorem gcdCoordinates_injective : Function.Injective gcdCoordinates := by
  intro x y he
  have hg := congrArg Prod.fst he
  have ha := congrArg (fun z : ℕ × (ℕ × ℕ) => z.2.1) he
  have hb := congrArg (fun z : ℕ × (ℕ × ℕ) => z.2.2) he
  change x.1.gcd x.2 = y.1.gcd y.2 at hg
  change x.1 / x.1.gcd x.2 = y.1 / y.1.gcd y.2 at ha
  change x.2 / x.1.gcd x.2 = y.2 / y.1.gcd y.2 at hb
  apply Prod.ext
  · calc
      x.1 = (x.1 / x.1.gcd x.2) * (x.1.gcd x.2) :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      _ = (y.1 / y.1.gcd y.2) * (y.1.gcd y.2) := by rw [ha, hg]
      _ = y.1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  · calc
      x.2 = (x.2 / x.1.gcd x.2) * (x.1.gcd x.2) :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
      _ = (y.2 / y.1.gcd y.2) * (y.1.gcd y.2) := by rw [hb, hg]
      _ = y.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

/-- A sharp finite reciprocal bound; the constant is exactly one. -/
theorem sum_large_gcd_reciprocal_le {R : ℕ} (hR : 0 < R) (N : ℕ) :
    (∑ x ∈ ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun x => R < x.1.gcd x.2),
      1 / ((x.1 : ℝ) * x.2)) ≤ (harmonic N : ℝ)^2 / R := by
  let S := ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun x => R < x.1.gcd x.2)
  let T := (Ioc R N) ×ˢ ((Icc 1 N) ×ˢ (Icc 1 N))
  let W : ℕ × (ℕ × ℕ) → ℝ := fun z =>
    (1 / (z.1 : ℝ)^2) * (1 / (z.2.1 : ℝ)) * (1 / (z.2.2 : ℝ))
  have hmap : ∀ x ∈ S, gcdCoordinates x ∈ T := by
    intro x hx
    obtain ⟨hx, hg⟩ := mem_filter.mp hx
    obtain ⟨hk, hl⟩ := mem_product.mp hx
    obtain ⟨hkpos, hkN⟩ := mem_Icc.mp hk
    obtain ⟨hlpos, hlN⟩ := mem_Icc.mp hl
    have hgp : 0 < x.1.gcd x.2 := by omega
    have hgk : x.1.gcd x.2 ≤ x.1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    have hgl : x.1.gcd x.2 ≤ x.2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hg, hgk.trans hkN⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hgk hgp, (Nat.div_le_self _ _).trans hkN⟩,
        mem_Icc.mpr ⟨Nat.div_pos hgl hgp, (Nat.div_le_self _ _).trans hlN⟩⟩⟩
  have hweight (x : ℕ × ℕ) : 1 / ((x.1 : ℝ) * x.2) = W (gcdCoordinates x) := by
    have hk : ((x.1 / x.1.gcd x.2 : ℕ) : ℝ) * (x.1.gcd x.2 : ℝ) = x.1 := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left x.1 x.2)
    have hl : ((x.2 / x.1.gcd x.2 : ℕ) : ℝ) * (x.1.gcd x.2 : ℝ) = x.2 := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right x.1 x.2)
    dsimp [W, gcdCoordinates]
    rw [← hk, ← hl]
    ring
  calc
    _ = ∑ x ∈ S, W (gcdCoordinates x) := sum_congr rfl (fun x _ => hweight x)
    _ = ∑ z ∈ S.image gcdCoordinates, W z :=
      (sum_image (fun x _ y _ h => gcdCoordinates_injective h)).symm
    _ ≤ ∑ z ∈ T, W z := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact image_subset_iff.mpr hmap
      · intro z _ _
        dsimp [W]
        positivity
    _ = (∑ r ∈ Ioc R N, 1 / (r : ℝ)^2) * (harmonic N : ℝ)^2 := by
      dsimp [T, W]
      simp_rw [sum_product, mul_assoc, ← mul_sum, ← sum_mul]
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        one_div, pow_two]
    _ ≤ _ := by
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using
        mul_le_mul_of_nonneg_right (sum_Ioc_reciprocal_square_le hR (N := N))
          (sq_nonneg (harmonic N : ℝ))

end TaylorGalois.RandomPolynomial

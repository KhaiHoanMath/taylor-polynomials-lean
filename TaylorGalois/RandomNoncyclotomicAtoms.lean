import TaylorGalois.RandomSelectedCoordinates
import TaylorGalois.RandomSparseUniqueness
import TaylorGalois.OdlyzkoPoonen.Analysis.UniformQuantitativeMahler

/-!
# Actual noncyclotomic factor probabilities for positive interval laws

The estimates concern the existing finite iid model. The arithmetic gap is
Constantin Kogler's proved uniform quantitative Mahler bound, replayed on this
project's pinned toolchain. The probability and sparse-root argument below are
for arbitrary normalized nonnegative interval laws, not just fair bits.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

/-- There are at least floor(n/q) positions divisible by q among 0,…,n−1. -/
theorem card_sparse_positions_ge {n q : ℕ} (hq : 0<q) :
    n/q ≤ Nat.card {i : Fin n // q ∣ i.val} := by
  let f : Fin (n/q) → {i : Fin n // q ∣ i.val} := fun j =>
    ⟨⟨q*j.val, (Nat.mul_lt_mul_of_pos_left j.isLt hq).trans_le
      (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n q)⟩,dvd_mul_right q j.val⟩
  have hi : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hq (congrArg (fun x => x.val.val) h)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using Fintype.card_le_of_injective f hi

/-- A large powered root gives a genuine product-law factor bound. -/
theorem integer_factor_mass_le_sparse {L n q : ℕ} (hq : 0<q)
    {p : Fin L → ℝ} (hp : ∀ a, 0≤p a) (hs : ∑ a,p a=1)
    {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤1) (hmax : ∀ a,p a≤ρ)
    {J : ℤ[X]} {z : ℂ} (hz : (J.map (Int.castRingHom ℂ)).IsRoot z)
    (hlarge : (L:ℝ)+1<‖z^q‖) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => J ∣ monicPolynomial (R := ℤ) a) ≤ ρ^(n/q) := by
  have hh := eventMass_selected_coordinates_le (fun i : Fin n => q ∣ i.val)
    (fun a => J ∣ monicPolynomial (R := ℤ) a)
    (fun _ => hp) (fun _ => hs) (c := fun _ => ρ) (fun _ _ => hmax)
    (fun a b ha hb hfixed => monic_eq_of_sparse_divisibility hq hz hlarge a b ha hb hfixed)
  simp only [prod_const,card_univ] at hh
  rw [← Nat.card_eq_fintype_card] at hh
  exact hh.trans (pow_le_pow_of_le_one hρ hρ1 (card_sparse_positions_ge hq))

/-- Uniform arithmetic constants for the entire bounded alphabet. The sparse
step depends only on the ambient degree and the cutoff D, not on the divisor. -/
theorem exists_noncyclotomic_sparse_scale (L : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∃ N : ℕ, 2≤N ∧ ∀ n : ℕ, N≤n → ∀ D : ℕ,
      1≤D → D≤n → ∀ J : ℤ[X], J.Monic →
      Irreducible (J.map (Int.castRingHom ℚ)) → J.coeff 0≠0 →
      (¬OdlyzkoPoonen.HasCyclotomicDivisor J) → J.natDegree≤D →
      let q := ⌈K*(D:ℝ)*Real.log (n:ℝ)^3⌉₊
      0<q ∧ ∃ z : ℂ, (J.map (Int.castRingHom ℂ)).IsRoot z ∧ (L:ℝ)+1<‖z^q‖ := by
  obtain ⟨c,hc,N,hN,hgap⟩ := OdlyzkoPoonen.exists_uniform_quantitative_log_mahler_bound
  let K : ℝ := (Real.log ((L:ℝ)+1)+1)/c
  have hB : (0:ℝ)<(L:ℝ)+1 := by positivity
  have hlogB : 0≤Real.log ((L:ℝ)+1) := Real.log_nonneg (by nlinarith [show (0:ℝ)≤L from Nat.cast_nonneg L])
  have hK : 0<K := div_pos (by positivity) hc
  refine ⟨K,hK,N,hN,?_⟩
  intro n hn D hD hDn J hJ hirr h0 hcyc hdeg
  let q := ⌈K*(D:ℝ)*Real.log (n:ℝ)^3⌉₊
  have hn2 : 2≤n := hN.trans hn
  have hlog : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hD0 : (0:ℝ)<D := by exact_mod_cast hD
  have hqreal : K*(D:ℝ)*Real.log (n:ℝ)^3 ≤ (q:ℝ) := Nat.le_ceil _
  have hq : 0<q := by
    have : (0:ℝ)<(q:ℝ) := lt_of_lt_of_le (by positivity) hqreal
    exact_mod_cast this
  refine ⟨hq,exists_root_pow_large hJ (by nlinarith [show (0:ℝ)≤L from Nat.cast_nonneg L]) ?_⟩
  have hmpos := mahlerMeasure_pos_of_ne_zero (hJ.map (Int.castRingHom ℂ)).ne_zero
  apply (Real.log_lt_log_iff (pow_pos hB _) (pow_pos hmpos _)).mp
  rw [Real.log_pow,Real.log_pow]
  have hm := hgap hJ hirr h0 hcyc n hn (hdeg.trans hDn)
  have hdD : (J.natDegree:ℝ)≤D := by exact_mod_cast hdeg
  have he : (K*(D:ℝ)*Real.log (n:ℝ)^3)*(c/Real.log (n:ℝ)^3) =
      (D:ℝ)*(Real.log ((L:ℝ)+1)+1) := by
    dsimp [K]
    field_simp [hc.ne',hlog.ne']
  calc
    (J.natDegree:ℝ)*Real.log ((L:ℝ)+1) ≤ (D:ℝ)*Real.log ((L:ℝ)+1) :=
      mul_le_mul_of_nonneg_right hdD hlogB
    _ < (D:ℝ)*(Real.log ((L:ℝ)+1)+1) := by nlinarith
    _ = (K*(D:ℝ)*Real.log (n:ℝ)^3)*(c/Real.log (n:ℝ)^3) := he.symm
    _ ≤ (q:ℝ)*(c/Real.log (n:ℝ)^3) :=
      mul_le_mul_of_nonneg_right hqreal (by positivity)
    _ ≤ (q:ℝ)*Real.log (J.map (Int.castRingHom ℂ)).mahlerMeasure :=
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)

/-- Uniform noncyclotomic fixed-factor estimate for an arbitrary finite
interval law, with explicit selected-coordinate decay. -/
theorem exists_noncyclotomic_factor_sparse_bound {L : ℕ}
    {p : Fin L → ℝ} (hp : ∀ a,0≤p a) (hs : ∑ a,p a=1)
    {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤1) (hmax : ∀ a,p a≤ρ) :
    ∃ K : ℝ, 0<K ∧ ∃ N : ℕ, 2≤N ∧ ∀ n : ℕ, N≤n → ∀ D : ℕ,
      1≤D → D≤n → ∀ J : ℤ[X], J.Monic →
      Irreducible (J.map (Int.castRingHom ℚ)) → J.coeff 0≠0 →
      (¬OdlyzkoPoonen.HasCyclotomicDivisor J) → J.natDegree≤D →
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => J ∣ monicPolynomial (R := ℤ) a) ≤
          ρ^(n/⌈K*(D:ℝ)*Real.log (n:ℝ)^3⌉₊) := by
  obtain ⟨K,hK,N,hN,hscale⟩ := exists_noncyclotomic_sparse_scale L
  refine ⟨K,hK,N,hN,?_⟩
  intro n hn D hD hDn J hJ hirr h0 hcyc hdeg
  obtain ⟨hq,z,hz,hl⟩ := hscale n hn D hD hDn J hJ hirr h0 hcyc hdeg
  exact integer_factor_mass_le_sparse hq hp hs hρ hρ1 hmax hz hl

end TaylorGalois.RandomPolynomial

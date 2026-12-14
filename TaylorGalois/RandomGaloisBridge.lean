import TaylorGalois.RandomMonicRowBridge
import TaylorGalois.RandomWindowNumerical

/-!
# From finite Galois failure bounds to the exact iid statement

A power saving for the canonical rational Galois witness transfers to the
actual iid Taylor reversals. Finitely many initial degrees are absorbed
into a nonnegative constant. The Fourier condition itself excludes a
one-letter alphabet.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset Filter
open scoped BigOperators Classical Topology

theorem two_le_alphabet_of_fourier {L : ℕ} {p : Fin L → ℝ}
    (hs : ∑ a, p a = 1) (h : Fourier26.FourierTest p) : 2 ≤ L := by
  by_contra hsmall
  have hcases : L = 0 ∨ L = 1 := by omega
  rcases hcases with rfl | rfl
  · simp at hs
  · have hp : p 0 = 1 := by simpa using hs
    have hh := h 2 105 (by norm_num) (by norm_num) 0
    simp only [Fin.sum_univ_one, hp, Complex.ofReal_one, one_mul,
      Fourier26.norm_wave, sum_const, card_range, nsmul_eq_mul] at hh
    have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnonneg := Real.sqrt_nonneg (2 : ℝ)
    norm_num at hh
    nlinarith

/-- Absorb the finite initial range while retaining the exponent. -/
theorem power_bound_of_eventually_nonnegative {f : ℕ → ℝ} {A c : ℝ}
    (hA : 0 ≤ A) (hf : ∀ n, 0 ≤ f n)
    (h : ∀ᶠ n : ℕ in atTop, f n ≤ A*(n : ℝ)^(-c)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ B/(n : ℝ)^c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let C : ℝ := ∑ i ∈ range N, f i*(i : ℝ)^c
  have hC : 0 ≤ C := sum_nonneg fun i _ =>
    mul_nonneg (hf i) (Real.rpow_nonneg (Nat.cast_nonneg i) _)
  refine ⟨A+C,by linarith,?_⟩
  intro n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx : (0 : ℝ) < (n : ℝ)^c := Real.rpow_pos_of_pos hnR _
  by_cases hlarge : N ≤ n
  · calc
      _ ≤ A*(n : ℝ)^(-c) := hN n hlarge
      _ = A/(n : ℝ)^c := by rw [Real.rpow_neg (Nat.cast_nonneg n),div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hx.le
  · have hsingle : f n*(n : ℝ)^c ≤ C := single_le_sum
      (fun i _ => mul_nonneg (hf i) (Real.rpow_nonneg (Nat.cast_nonneg i) _))
      (mem_range.mpr (by omega))
    apply (le_div_iff₀ hx).mpr
    linarith

/-- The finite-law witness statement has exactly the iid conclusion
required by the bounded-alphabet measure and category theorems. -/
theorem monicEstimate_of_witness_failure_bound {L : ℕ} [NeZero L]
    {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop,
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ¬Means.witness (monicPolynomial (R := ℚ) a)) ≤ A*(n : ℝ)^(-c)) :
    Alphabet.MonicEstimate p := by
  obtain ⟨B,hB,hbound⟩ := power_bound_of_eventually_nonnegative hA
    (fun n => eventMass_nonneg (vectorMass_nonneg (fun _ a => (hp a).le)) _) h
  refine ⟨c,B,hc,hB,?_⟩
  intro n hn
  change (Alphabet.iid p {w | ¬(Means.symmetric (Alphabet.monicRow w n) ∨
    Means.alternating (Alphabet.monicRow w n))}).toReal ≤ _
  rw [iid_monicRow_event hp hs n (fun f => ¬(Means.symmetric f ∨ Means.alternating f))]
  have he : (fun a : Fin n → Fin L =>
      ¬(Means.symmetric (monicPolynomial (R := ℚ) a) ∨
        Means.alternating (monicPolynomial (R := ℚ) a))) =
      (fun a : Fin n → Fin L => ¬Means.witness (monicPolynomial (R := ℚ) a)) := by
    funext a
    apply propext
    obtain ⟨hS,hA⟩ := Means.labels (monicPolynomial (R := ℚ) a)
      (by simpa only [monicPolynomial_natDegree] using hn)
    rw [hS,hA]
    tauto
  rw [he]
  exact hbound n (by omega)

end TaylorGalois.RandomPolynomial

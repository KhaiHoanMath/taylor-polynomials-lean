import TaylorGalois.RandomMaxMultiplicity
import TaylorGalois.RandomRapidDiscrepancy
import TaylorGalois.RandomXAdicLog
import TaylorGalois.RandomWindowNumerical

/-!
# A closed logarithmic bound for the largest factor multiplicity

The unit-factor geometric tail and the exact X-adic event have one
common logarithmic cutoff. The actual discrepancy supplies the final
error. No squarefree-reduction assumption is used.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 400000
namespace TaylorGalois.RandomPolynomial
open Finset Filter Polynomial UniqueFactorizationMonoid
open scoped Classical BigOperators Topology

theorem positive_law_factor_multiplicity_log_bound {L : ℕ}
    (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ M : ℕ,
      2*(⌈C*(1+Real.log n)⌉₊+2) ≤ M → M ≤ n → ∀ i : Fin 4,
      eventMass (vectorMass (fun _ : Fin n => p)) (fun a =>
        ∃ P ∈ normalizedFactors (monicPolynomial (R := ZMod (q i)) a),
          M < (normalizedFactors (monicPolynomial (R := ZMod (q i)) a)).count P) ≤
        3*(n : ℝ)^(-4 : ℝ) := by
  obtain ⟨A,hA,hX⟩ := exists_logarithmic_X_adic_cutoff (by omega : 0<L) hp hs
  let B : ℝ := -4/Real.log (1/2 : ℝ)
  have hloghalf : Real.log (1/2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hB : 0 < B := div_pos_of_neg_of_neg (by norm_num) hloghalf
  let C := max A B
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  have hCexp : C*Real.log (1/2 : ℝ) ≤ -4 := by
    calc
      _ ≤ B*Real.log (1/2 : ℝ) := mul_le_mul_of_nonpos_right (le_max_right A B) hloghalf.le
      _ = _ := by dsimp [B]; field_simp [hloghalf.ne]
  refine ⟨C,hC,?_⟩
  obtain ⟨K,hK,hd⟩ := positive_law_fourPrime_half_discrepancy_bound q hc hprod hL hp hs h 5
  filter_upwards [eventually_ge_atTop (max 1 ⌈K⌉₊)] with n hn M hM hMn i
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  let t := ⌈C*(1+Real.log n)⌉₊+2
  have ht : 2 ≤ t := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hKn : K ≤ n := (Nat.le_ceil K).trans (by exact_mod_cast ((le_max_right 1 ⌈K⌉₊).trans hn))
  have hdisc : jointBoundedDiscrepancy q p n (n/2) ≤ (n : ℝ)^(-4 : ℝ) := by
    calc
      _ ≤ K/(n : ℝ)^5 := hd n hn1
      _ ≤ (n : ℝ)/(n : ℝ)^5 := div_le_div_of_nonneg_right hKn (by positivity)
      _ = (n : ℝ)^(-4 : ℝ) := by
        rw [Real.rpow_neg hn0.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        field_simp [hn0.ne']
  have hhalf : (1/2 : ℝ)^(t-2) ≤ (n : ℝ)^(-4 : ℝ) := by
    calc
      _ = (1/2 : ℝ)^⌈C*(1+Real.log n)⌉₊ := by simp only [t, Nat.add_sub_cancel]
      _ ≤ (1/2 : ℝ)^⌈C*Real.log n⌉₊ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.ceil_mono (by nlinarith : C*Real.log n ≤ C*(1+Real.log n)))
      _ ≤ (n : ℝ)^(C*Real.log (1/2 : ℝ)) :=
        geometric_ceil_log_le hn0 (by norm_num) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnR hCexp
  have hz0 := zeroResidueMass_nonneg (q i) (fun a => (hp a).le)
  have hz1 : zeroResidueMass (q i) p ≤ 1 := by
    have hh := zeroResidueMass_le_one_sub_first (by omega : 0<L)
      (fun a => (hp a).le) hs (q := q i)
    linarith [hp ⟨0, by omega⟩]
  have hXpow : (zeroResidueMass (q i) p)^(2*t) ≤ (n : ℝ)^(-4 : ℝ) := by
    have hceil : ⌈A*(1+Real.log n)⌉₊ ≤ ⌈C*(1+Real.log n)⌉₊ :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_max_left A B) (by linarith))
    exact (pow_le_pow_of_le_one hz0 hz1 (by dsimp [t]; omega)).trans
      (hX (q i) n (Fact.out : (q i).Prime) hn1)
  have htail := factor_multiplicity_tail q (fun a => (hp a).le) hs n t ht
    (by dsimp [t] at *; omega) i
  have hcover : eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ∃ P ∈ normalizedFactors (monicPolynomial (R := ZMod (q i)) a),
        M < (normalizedFactors (monicPolynomial (R := ZMod (q i)) a)).count P) ≤
      eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ∃ P ∈ normalizedFactors (monicPolynomial (R := ZMod (q i)) a),
        2*t ≤ (normalizedFactors (monicPolynomial (R := ZMod (q i)) a)).count P) := by
    apply eventMass_mono (vectorMass_nonneg (fun _ a => (hp a).le))
    rintro a ⟨P,hP,hcount⟩
    exact ⟨P,hP,by dsimp [t]; omega⟩
  apply (hcover.trans htail).trans
  nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-4 : ℝ)]

end TaylorGalois.RandomPolynomial

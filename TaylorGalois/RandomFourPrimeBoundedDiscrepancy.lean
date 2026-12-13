import TaylorGalois.RandomFourPrimeDiscrepancy
import TaylorGalois.RandomFareyAverageMixing

/-!
# An explicit three-term bound for the actual four-prime divisor discrepancy

The small-degree CRT contraction and the large-degree Farey estimate are
combined after the proved character/numerator/gcd change of variables.
The result concerns the actual sum of maximum congruence discrepancies;
no discrepancy or irreducibility estimate is an input hypothesis.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 100000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

/-- Explicit four-prime averaged divisor discrepancy with independent small-degree
threshold B and Fourier cutoff M. -/
theorem jointBoundedDiscrepancy_fourPrime_threeTerm {L : ℕ} (q : Fin 4 → ℕ)
    [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) {β : ℝ} (hβ : 0 ≤ β)
    (hgap : ∀ χ : AddChar (ZMod (∏ i, q i)) ℂ, χ ≠ 0 →
      ‖coefficientTransform p (residueLetter (P := ∏ i, q i)) χ‖ ≤ β)
    (n m B M : ℕ) (hn : 2*M ≤ n) :
    jointBoundedDiscrepancy q p n m ≤ (m+1 : ℝ)^8 *
      ((210 : ℝ)^B * β^(n/B) + (199/200 : ℝ)^(2*min B M) +
        (210 : ℝ)^(m-M) * (199/200 : ℝ)^(2*M)) := by
  let : DecidableEq (Fin 4) := Classical.decEq _
  let R := (210 : ℝ)^B * β^(n/B) + (199/200 : ℝ)^(2*min B M) +
    (210 : ℝ)^(m-M) * (199/200 : ℝ)^(2*M)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hterm (ℓ : Fin 4 → Fin (m+1)) (hℓ : ℓ ≠ 0) :
      jointUnitFareyAverage q p n (fun i => (ℓ i).val) ≤ R := by
    let d : Fin 4 → ℕ := fun i => (ℓ i).val
    have hd0 : d ≠ 0 := by
      intro hz
      apply hℓ
      funext i
      exact Fin.ext (congrFun hz i)
    have hdm : univ.sup d ≤ m := Finset.sup_le (fun i _ => Nat.le_of_lt_succ (ℓ i).isLt)
    by_cases hdB : univ.sup d ≤ B
    · have hh := jointUnitFareyAverage_le_power_of_gap q hc hp hs hβ hgap d hd0 B
        (fun i => (Finset.le_sup (mem_univ i)).trans hdB) n
      rw [hprod] at hh
      exact hh.trans ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
    · have hBd : B ≤ univ.sup d := (lt_of_not_ge hdB).le
      have hh := (jointUnitFareyAverage_le_farey q p n d).trans
        (jointFareyAverage_fourPrime_cutoff q hc hprod hp hs h d hn)
      by_cases hDM : univ.sup d ≤ M
      · rw [Nat.sub_eq_zero_of_le hDM,Nat.min_eq_left hDM,pow_zero,one_mul] at hh
        have hpow : (199/200 : ℝ)^(2*univ.sup d) ≤
            (199/200 : ℝ)^(2*min B M) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (Nat.mul_le_mul_left 2 ((Nat.min_le_left B M).trans hBd))
        exact (hh.trans hpow).trans ((le_add_of_nonneg_left (by positivity)).trans
          (le_add_of_nonneg_right (by positivity)))
      · rw [Nat.min_eq_right (lt_of_not_ge hDM).le] at hh
        have hpow : (210 : ℝ)^((univ.sup d)-M) * (199/200 : ℝ)^(2*M) ≤
            (210 : ℝ)^(m-M) * (199/200 : ℝ)^(2*M) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right hdm M)) (by positivity)
        exact (hh.trans hpow).trans (le_add_of_nonneg_left (by positivity))

  have hsum :
      (∑ ℓ ∈ (univ : Finset (Fin 4 → Fin (m+1))).erase 0,
        jointUnitFareyAverage q p n (fun i => (ℓ i).val)) ≤ (m+1 : ℝ)^4 * R := by
    calc
      _ ≤ ∑ _ℓ : Fin 4 → Fin (m+1), R := by
        apply le_trans (sum_le_sum fun ℓ hℓ => hterm ℓ (mem_erase.mp hℓ).1)
        exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => hR)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have hh := jointBoundedDiscrepancy_le_farey q hs n m
  simp only [Fintype.card_fin] at hh
  calc
    _ ≤ (m+1 : ℝ)^4 * ((m+1 : ℝ)^4 * R) :=
      hh.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by rw [← mul_assoc,← pow_add]

/-- A positive interval law satisfying the concrete Fourier test supplies every
constant in the explicit three-term bound for the actual divisor discrepancy. -/
theorem positive_law_fourPrime_bounded_discrepancy {L : ℕ} (q : Fin 4 → ℕ)
    [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ ∀ n m B M : ℕ, 2*M ≤ n →
      jointBoundedDiscrepancy q p n m ≤ (m+1 : ℝ)^8 *
        ((210 : ℝ)^B * β^(n/B) + (199/200 : ℝ)^(2*min B M) +
          (210 : ℝ)^(m-M) * (199/200 : ℝ)^(2*M)) := by
  let : NeZero (∏ i, q i) := ⟨prod_ne_zero_iff.mpr (fun i _ =>
    (Fact.out : (q i).Prime).ne_zero)⟩
  obtain ⟨β,hβ,hβ1,hgap⟩ := exists_residue_spectral_gap (P := ∏ i, q i) hL hp hs
  exact ⟨β,hβ,hβ1,jointBoundedDiscrepancy_fourPrime_threeTerm q hc hprod
    (fun a => (hp a).le) hs h hβ hgap⟩

end TaylorGalois.RandomPolynomial

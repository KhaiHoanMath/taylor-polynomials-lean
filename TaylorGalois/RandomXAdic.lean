import TaylorGalois.RandomPolynomialMixing
import TaylorGalois.RandomBrun
import Mathlib.Algebra.Field.ZMod

/-!
# Exact geometric control of the factor `X`

Divisibility by `X^k` means that the first `k` sampled coefficients
vanish. Independence gives its exact weighted mass. The positive mass
of the letter one gives a strict geometric bound uniform in the prime.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped Classical BigOperators

theorem monicPolynomial_coeff_lt {R : Type*} [Semiring R] {L n : ℕ}
    (a : Fin n → Fin L) (i : Fin n) :
    (monicPolynomial (R := R) a).coeff i.val = ((a i).val+1 : R) := by
  rw [monicPolynomial,coeff_add,coeff_X_pow,if_neg i.isLt.ne,zero_add,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    rw [if_neg (fun h => hji (Fin.ext h.symm))]
  · simp

theorem monicPolynomial_X_pow_dvd_iff {R : Type*} [Semiring R] {L n k : ℕ}
    (a : Fin n → Fin L) (hk : k ≤ n) :
    (X : R[X])^k ∣ monicPolynomial a ↔
      ∀ i : Fin n, i.val < k → ((a i).val+1 : R) = 0 := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h i hi
    simpa only [monicPolynomial_coeff_lt] using h i.val hi
  · intro h d hd
    rw [monicPolynomial_coeff_lt a ⟨d,hd.trans_le hk⟩]
    exact h ⟨d,hd.trans_le hk⟩ hd

def zeroResidueMass {L : ℕ} (q : ℕ) (p : Fin L → ℝ) : ℝ :=
  ∑ a, if (a.val+1 : ZMod q) = 0 then p a else 0

private theorem product_fin_prefix {n k : ℕ} (hk : k ≤ n) (r : ℝ) :
    (∏ i : Fin n, if i.val < k then r else 1) = r^k := by
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => if i < k then r else 1) n]
  have hn : n = k+(n-k) := (Nat.add_sub_of_le hk).symm
  rw [hn,prod_range_add]
  have hfront : (∏ i ∈ range k, if i < k then r else 1) = r^k := by
    calc
      _ = ∏ _i ∈ range k, r :=
        prod_congr rfl (fun i hi => if_pos (mem_range.mp hi))
      _ = _ := by simp
  have hback : (∏ i ∈ range (n-k), if k+i < k then r else 1) = 1 := by
    apply prod_eq_one
    intro i _
    exact if_neg (by omega)
  rw [hfront,hback,mul_one]

theorem monicPolynomial_X_pow_mass {L n k : ℕ} (q : ℕ)
    (p : Fin L → ℝ) (hs : ∑ a, p a = 1) (hk : k ≤ n) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => (X : (ZMod q)[X])^k ∣ monicPolynomial a) =
      (zeroResidueMass q p)^k := by
  calc
    _ = eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∀ i : Fin n, i.val < k → ((a i).val+1 : ZMod q) = 0) := by
      congr 1
      funext a
      exact propext (monicPolynomial_X_pow_dvd_iff a hk)
    _ = ∏ i : Fin n, ∑ a : Fin L,
        if (i.val < k → (a.val+1 : ZMod q) = 0) then p a else 0 := by
      unfold eventMass vectorMass
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro a _
      rw [Fintype.prod_ite_zero]
      by_cases ha : ∀ i : Fin n, i.val < k → ((a i).val+1 : ZMod q) = 0
      · simp only [if_pos ha]
      · simp only [if_neg ha]
    _ = ∏ i : Fin n, if i.val < k then zeroResidueMass q p else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i.val < k <;> simp [hi,zeroResidueMass,hs]
    _ = _ := product_fin_prefix hk _

theorem zeroResidueMass_nonneg {L : ℕ} (q : ℕ) {p : Fin L → ℝ}
    (hp : ∀ a, 0 ≤ p a) : 0 ≤ zeroResidueMass q p :=
  sum_nonneg (fun a _ => by split <;> simp_all)

theorem zeroResidueMass_le_one_sub_first {L q : ℕ} [Fact q.Prime]
    (hL : 0 < L) {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    zeroResidueMass q p ≤ 1-p ⟨0,hL⟩ := by
  let a0 : Fin L := ⟨0,hL⟩
  have ha0 : (a0.val+1 : ZMod q) ≠ 0 := by simp [a0]
  have he := sum_erase_add (univ : Finset (Fin L)) p (mem_univ a0)
  rw [hs] at he
  calc
    zeroResidueMass q p =
        ∑ a ∈ (univ : Finset (Fin L)).erase a0,
          if (a.val+1 : ZMod q) = 0 then p a else 0 := by
      unfold zeroResidueMass
      rw [←sum_erase_add (univ : Finset (Fin L))
        (fun a => if (a.val+1 : ZMod q) = 0 then p a else 0) (mem_univ a0),
        if_neg ha0,add_zero]
    _ ≤ ∑ a ∈ (univ : Finset (Fin L)).erase a0, p a := by
      apply sum_le_sum
      intro a _
      split <;> simp_all
    _ = 1-p ⟨0,hL⟩ := by change _ = 1-p a0; linarith

/-- One strict rate works for every rational prime. -/
theorem exists_uniform_X_adic_rate {L : ℕ} (hL : 0 < L)
    {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ ∀ (q n k : ℕ), q.Prime → k ≤ n →
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => (X : (ZMod q)[X])^k ∣ monicPolynomial a) ≤ β^k := by
  let a0 : Fin L := ⟨0,hL⟩
  have hp1 : p a0 ≤ 1 := by
    rw [←hs]
    exact single_le_sum (fun a _ => (hp a).le) (mem_univ a0)
  refine ⟨1-p a0,sub_nonneg.mpr hp1,by linarith [hp a0],?_⟩
  intro q n k hq hk
  let : Fact q.Prime := ⟨hq⟩
  rw [monicPolynomial_X_pow_mass q p hs hk]
  exact pow_le_pow_left₀ (zeroResidueMass_nonneg q (fun a => (hp a).le))
    (zeroResidueMass_le_one_sub_first hL (fun a => (hp a).le) hs) k

end TaylorGalois.RandomPolynomial

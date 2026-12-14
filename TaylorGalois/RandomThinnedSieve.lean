import TaylorGalois.RandomBrunEuler
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Exponential lower tails from a thinned Brun sieve

Independently retaining each event with probability one half converts its
avoidance probability into the exponential moment of the number of events.
Applying the already proved finite Brun inequality to this enlarged sample
space yields a lower-tail estimate with the actual intersection errors.
No independence is required of the original events.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 500000
namespace TaylorGalois.RandomPolynomial
open Finset
open scoped BigOperators Classical

variable {Ω Ψ ι : Type*} [Fintype Ω] [Fintype Ψ] [Fintype ι]

theorem eventMass_product (w : Ω → ℝ) (u : Ψ → ℝ)
    (E : Ω → Prop) (F : Ψ → Prop) :
    eventMass (fun z : Ω × Ψ => w z.1 * u z.2) (fun z => E z.1 ∧ F z.2) =
      eventMass w E * eventMass u F := by
  simp only [eventMass, Fintype.sum_prod_type]
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases hx : E x <;> by_cases hy : F y <;> simp [hx, hy]

theorem half_thinned_intersection (w : Ω → ℝ) (E : ι → Ω → Prop)
    (s : Finset ι) :
    eventMass (fun z : Ω × (ι → Bool) =>
      w z.1 * bernoulliMass (fun _ : ι => (1 / 2 : ℝ)) z.2)
      (fun z => ∀ i ∈ s, E i z.1 ∧ z.2 i = true) =
      (1 / 2 : ℝ) ^ s.card * eventMass w (fun x => ∀ i ∈ s, E i x) := by
  simp_rw [forall_and]
  calc
    _ = eventMass w (fun x => ∀ i ∈ s, E i x) *
        eventMass (bernoulliMass (fun _ : ι => (1 / 2 : ℝ)))
          (fun b => ∀ i ∈ s, b i = true) :=
      eventMass_product w _ _ _
    _ = _ := by
      rw [bernoulliMass_intersection, prod_const]
      exact mul_comm _ _

theorem half_thinned_avoid (w : Ω → ℝ) (E : ι → Ω → Prop)
    (s : Finset ι) :
    eventMass (fun z : Ω × (ι → Bool) =>
      w z.1 * bernoulliMass (fun _ : ι => (1 / 2 : ℝ)) z.2)
      (fun z => ∀ i ∈ s, ¬ (E i z.1 ∧ z.2 i = true)) =
      ∑ x, w x * (1 / 2 : ℝ) ^ (s.filter (fun i => E i x)).card := by
  simp only [eventMass, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  calc
    _ = w x * eventMass (bernoulliMass (fun _ : ι => (1 / 2 : ℝ)))
        (fun b => ∀ i ∈ s.filter (fun i => E i x), b i ≠ true) := by
      rw [eventMass, mul_sum]
      apply sum_congr rfl
      intro b _
      have he : (∀ i ∈ s, ¬ (E i x ∧ b i = true)) ↔
          (∀ i ∈ s.filter (fun i => E i x), b i ≠ true) := by
        simp only [mem_filter]
        constructor
        · intro h i hi hb
          exact h i hi.1 ⟨hi.2, hb⟩
        · intro h i hi hboth
          exact h i ⟨hi, hboth.1⟩ hboth.2
      by_cases h : ∀ i ∈ s, ¬ (E i x ∧ b i = true)
      · simp only [if_pos h, if_pos (he.mp h)]
      · simp only [if_neg h, if_neg (fun hh => h (he.mpr hh)), mul_zero]
    _ = _ := by
      rw [bernoulliMass_avoid, prod_const]
      norm_num

/-- A negative exponential moment bounded by the independent comparison
model and the genuine errors of its low-order intersections. -/
theorem half_moment_le_brun {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (s : Finset ι) (E : ι → Ω → Prop) (v : ℕ)
    (hv : 3 * (∑ i ∈ s, t i) ≤ 2 * v + 1) :
    (∑ x, w x * (1 / 2 : ℝ) ^ (s.filter (fun i => E i x)).card) ≤
      2 * Real.exp (-(∑ i ∈ s, t i) / 2) +
        ∑ k ∈ range (2 * v + 1), ∑ J ∈ s.powersetCard k,
          |eventMass w (fun x => ∀ i ∈ J, E i x) - ∏ i ∈ J, t i| := by
  let W : Ω × (ι → Bool) → ℝ := fun z =>
    w z.1 * bernoulliMass (fun _ : ι => (1 / 2 : ℝ)) z.2
  let H : ι → Ω × (ι → Bool) → Prop := fun i z => E i z.1 ∧ z.2 i = true
  have hW (z : Ω × (ι → Bool)) : 0 ≤ W z :=
    mul_nonneg (hw _) (bernoulliMass_nonneg (fun _ => by norm_num)
      (fun _ => by norm_num) _)
  have ht' (i : ι) : 0 ≤ (1 / 2 : ℝ) * t i := mul_nonneg (by norm_num) (ht i)
  have ht'1 (i : ι) : (1 / 2 : ℝ) * t i ≤ 1 := by linarith [ht1 i]
  have ht'2 (i : ι) : (1 / 2 : ℝ) * t i ≤ 1 / 2 := by linarith [ht1 i]
  have horder : 6 * (∑ i ∈ s, (1 / 2 : ℝ) * t i) ≤ (2 * v + 1 : ℕ) := by
    rw [← mul_sum]
    push_cast
    linarith
  have hb := brun_upper hW ht' ht'1 (c := 1) (by norm_num) s H v
  have he := elementaryWeight_le_euler s ht' ht'2 (2 * v + 1) horder
  have herr (J : Finset ι) :
      |eventMass W (fun z => ∀ i ∈ J, H i z) -
        ∏ i ∈ J, (1 / 2 : ℝ) * t i| ≤
      |eventMass w (fun x => ∀ i ∈ J, E i x) - ∏ i ∈ J, t i| := by
    change |eventMass (fun z : Ω × (ι → Bool) =>
        w z.1 * bernoulliMass (fun _ : ι => (1 / 2 : ℝ)) z.2)
        (fun z => ∀ i ∈ J, E i z.1 ∧ z.2 i = true) -
        ∏ i ∈ J, (1 / 2 : ℝ) * t i| ≤ _
    rw [half_thinned_intersection, prod_mul_distrib, prod_const, ← mul_sub,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ J.card)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))
  have hprod : (∏ i ∈ s, (1 - (1 / 2 : ℝ) * t i)) ≤
      Real.exp (-(∑ i ∈ s, t i) / 2) := by
    calc
      _ ≤ ∏ i ∈ s, Real.exp (-(1 / 2 : ℝ) * t i) := by
        apply prod_le_prod
        · intro i _
          linarith [ht1 i]
        · intro i _
          nlinarith only [Real.add_one_le_exp (-(1 / 2 : ℝ) * t i)]
      _ = _ := by
        rw [← Real.exp_sum, ← mul_sum]
        congr 1
        ring
  change eventMass W (fun z => ∀ i ∈ s, ¬ H i z) ≤ _ at hb
  have hmain : eventMass W (fun z => ∀ i ∈ s, ¬ H i z) =
      ∑ x, w x * (1 / 2 : ℝ) ^ (s.filter (fun i => E i x)).card :=
    half_thinned_avoid w E s
  rw [hmain] at hb
  simp only [one_mul] at hb
  calc
    _ ≤ _ := hb
    _ ≤ 2 * (∏ i ∈ s, (1 - (1 / 2 : ℝ) * t i)) +
        ∑ k ∈ range (2 * v + 1), ∑ J ∈ s.powersetCard k,
          |eventMass w (fun x => ∀ i ∈ J, E i x) - ∏ i ∈ J, t i| := by
      apply add_le_add
      · linarith
      · exact sum_le_sum fun k _ => sum_le_sum fun J _ => herr J
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hprod (by norm_num)) le_rfl

/-- A fully finite lower-tail bound for arbitrarily dependent events.
The only comparison error consists of their actual intersection masses. -/
theorem count_lower_tail_le_brun {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (s : Finset ι) (E : ι → Ω → Prop) (v : ℕ)
    (hv : 3 * (∑ i ∈ s, t i) ≤ 2 * v + 1) :
    eventMass w (fun x => ((s.filter (fun i => E i x)).card : ℝ) ≤
      (∑ i ∈ s, t i) / 4) ≤
      2 * Real.exp (-(∑ i ∈ s, t i) / 4) +
        Real.exp ((∑ i ∈ s, t i) / 4) *
          ∑ k ∈ range (2 * v + 1), ∑ J ∈ s.powersetCard k,
            |eventMass w (fun x => ∀ i ∈ J, E i x) - ∏ i ∈ J, t i| := by
  let S := ∑ i ∈ s, t i
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hpoint (a : ℕ) (ha : (a : ℝ) ≤ S / 4) :
      1 ≤ Real.exp (S / 4) * (1 / 2 : ℝ) ^ a := by
    have hpow : (1 / 2 : ℝ) ^ a = Real.exp (-(a : ℝ) * Real.log 2) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      simp [one_div, inv_pow]
    rw [hpow, ← Real.exp_add]
    apply Real.one_le_exp_iff.mpr
    have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg a)
    linarith
  have hmarkov : eventMass w
      (fun x => ((s.filter (fun i => E i x)).card : ℝ) ≤ S / 4) ≤
      Real.exp (S / 4) *
        ∑ x, w x * (1 / 2 : ℝ) ^ (s.filter (fun i => E i x)).card := by
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    by_cases hx : ((s.filter (fun i => E i x)).card : ℝ) ≤ S / 4
    · simp only [if_pos hx]
      have h := mul_le_mul_of_nonneg_left (hpoint _ hx) (hw x)
      nlinarith only [h]
    · simp only [if_neg hx]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw x) (by positivity))
  have hm := mul_le_mul_of_nonneg_left (half_moment_le_brun hw ht ht1 s E v hv)
    (Real.exp_pos (S / 4)).le
  apply hmarkov.trans
  calc
    _ ≤ _ := hm
    _ = _ := by
      rw [mul_add]
      congr 1
      calc
        _ = 2 * (Real.exp (S / 4) * Real.exp (-S / 2)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 1; congr 1 <;> ring

end TaylorGalois.RandomPolynomial

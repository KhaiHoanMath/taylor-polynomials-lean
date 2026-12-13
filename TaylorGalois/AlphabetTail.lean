import TaylorGalois.AlphabetConditional

/-!
# Effective truncation with an unknown decay exponent

The horizon 2^(m²) at prefix length m is independent of the constants
in the probability bound. A small positive moment of the harmonic
series of exceptional events gives a summable truncation error.
-/

namespace TaylorGalois.Alphabet
open Finset Filter Topology MeasureTheory

variable {L : ℕ} [NeZero L]

def horizon (m : ℕ) := 2 ^ (m*m)

theorem horizon_pos (m : ℕ) : 0 < horizon m := by
  unfold horizon
  positivity

theorem horizon_ge (m : ℕ) : m ≤ horizon m := by
  exact le_trans (show m ≤ m*m+1 by nlinarith) (Nat.lt_two_pow_self)

theorem horizon_mono (m : ℕ) : horizon m ≤ horizon (m+1) :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.le_succ m) (Nat.le_succ m))

noncomputable def moment (μ : Measure (Word L)) (d : ℝ) (j : ℕ) :=
  ((j:ℝ)+1)^d * (weight j * μ.real (event L j))

theorem moment_nonneg (μ : Measure (Word L)) (d : ℝ) (j : ℕ) :
    0 ≤ moment μ d j := by
  unfold moment weight
  positivity

theorem moment_exists (μ : Measure (Word L)) (h : PowerBound μ) :
    ∃ d : ℝ, 0 < d ∧ Summable (moment μ d) := by
  obtain ⟨c,K,hc,hK,H⟩ := h
  let d := c/2
  have hd : 0 < d := half_pos hc
  have hp := (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < d+1)).mul_left K
  refine ⟨d,hd,Summable.of_nonneg_of_le (moment_nonneg _ _) (fun j => ?_)
    ((summable_nat_add_iff 1).mpr hp)⟩
  by_cases hj : 3 ≤ j+1
  · have he : event L j = {w : Word L | j+1 ∈ Means.O (row ℚ w)} := by
      ext
      simp [event,hj]
    rw [moment,he,weight]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H (j+1) hj)
      (by positivity)) (by positivity)).trans ?_
    simp only [Nat.cast_add,Nat.cast_one]
    have hx : 0 < (j:ℝ) + 1 := by positivity
    rw [show c = d + d by unfold d; ring,Real.rpow_add hx,Real.rpow_add hx,Real.rpow_one]
    exact le_of_eq (by field_simp)
  · have he : event L j = ∅ := by ext; simp [event,hj]
    rw [moment,he,measureReal_empty,mul_zero,mul_zero]
    positivity


noncomputable def error (d δ D : ℝ) (m : ℕ) :=
  D / ((horizon m : ℝ)^d * δ^(m+1))

theorem summable_error {d δ D : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hD : 0 ≤ D) :
    Summable (error d δ D) := by
  have hp := Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) hd
  have hg := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_left (D / δ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hp).eventually (eventually_ge_atTop (2 / δ)))
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun m => by unfold error; positivity) (fun m => ?_)
    ((summable_nat_add_iff N).mpr hg)
  let k := m+N
  have hh : ((horizon k : ℝ)^d) = ((2^d)^k)^k := by
    unfold horizon
    push_cast
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm _ d,
      Real.rpow_mul_natCast (by norm_num),pow_mul]
  have hle : 2^k ≤ ((2^d)^k * δ)^k :=
    pow_le_pow_left₀ (by norm_num) ((div_le_iff₀ hδ).mp (hN k (by unfold k; omega))) _
  change error d δ D k ≤ D / δ * (1/2)^k
  rw [error,hh,div_pow,one_pow,div_mul_div_comm,mul_one]
  refine div_le_div_of_nonneg_left hD (by positivity) ?_
  apply (mul_le_mul_of_nonneg_left hle hδ.le).trans
  rw [mul_pow,pow_succ δ]
  exact le_of_eq (by ring)


variable (q : Fin L → ℚ) (hp : ∀ i, 0 < (q i : ℝ)) (hs : ∑ i, (q i : ℝ) = 1)
include hp hs

theorem mass_lower {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ i, δ ≤ (q i : ℝ)) (a : Block L) :
    δ^a.1 ≤ (law q).real (cyl a) := by
  rw [← mass_eq q hp hs,mass]
  push_cast
  exact le_trans (by simp : δ^a.1 ≤ ∏ _i ∈ range a.1, δ)
    (prod_le_prod (fun _ _ => hδ.le) (fun _ _ => hmin _))

theorem horizon_cost {δ d : ℝ} (hδ : 0 < δ) (hmin : ∀ i, δ ≤ (q i : ℝ))
    (hd : 0 < d) (hD : Summable (moment (law q) d)) {m : ℕ} (a : Block L)
    (ha : a.1 = m+1) :
    (truncated q a (horizon (m+1)) : ℝ) ≤ (truncated q a (horizon m) : ℝ) +
      error d δ (∑' j, moment (law q) d j) m := by
  let := prob_law q hp hs
  let N := horizon m
  let M := horizon (m+1)
  have hx : 0 < (N:ℝ)^d := Real.rpow_pos_of_pos (by exact_mod_cast horizon_pos m) _
  have hμ := mass_pos q hp hs a
  have h₁ : (N:ℝ)^d * (partialCost q a M - partialCost q a N) ≤
      ∑' j, moment (law q) d j := by
    unfold partialCost
    rw [← sum_Ico_eq_sub _ (show N ≤ M from horizon_mono m),mul_sum]
    refine le_trans (sum_le_sum ?_) (hD.sum_le_tsum (Ico N M) (fun j _ => moment_nonneg _ _ j))
    intro j hj
    have hj' : (N:ℝ) ≤ (j:ℝ)+1 := by
      exact_mod_cast le_trans (mem_Ico.mp hj).1 (Nat.le_succ _)
    have hw : 0 ≤ weight j := by unfold weight; positivity
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) hj' hd.le)
      (mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right) hw)
      (mul_nonneg hw measureReal_nonneg) (by positivity)
  have h₂ : δ^(m+1) ≤ (law q).real (cyl a) := ha ▸ mass_lower q hp hs hδ hmin a
  rw [truncated_eq q hp hs,truncated_eq q hp hs,← sub_le_iff_le_add',← sub_div]
  refine le_trans ?_ (div_le_div_of_nonneg_left
    (tsum_nonneg (moment_nonneg (law q) d)) (mul_pos hx (pow_pos hδ _))
    (mul_le_mul_of_nonneg_left h₂ hx.le))
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀' hx).mpr h₁) hμ.le

end TaylorGalois.Alphabet

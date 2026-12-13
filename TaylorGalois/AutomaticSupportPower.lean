import TaylorGalois.AutomaticStochastic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A power with transitive positive support

The supports of the powers of a nonnegative finite matrix form a finite
semigroup. Two equal supports give an eventual period; a sufficiently large
multiple of that period has idempotent, hence transitive, positive support.
This proof uses neither an irreducibility assumption nor a spectral theorem.
-/

open Finset Matrix
open scoped Classical

noncomputable section

namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem mul_pos_iff {A B : Matrix σ σ ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i j : σ) :
    0 < (A * B) i j ↔ ∃ k, 0 < A i k ∧ 0 < B k j := by
  rw [Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
    (fun k _ => mul_nonneg (hA i k) (hB k j))]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (_root_.mul_pos_iff.mp hk).resolve_right
      (fun h => (not_lt_of_ge (hA i k)) h.1)⟩
  · rintro ⟨k, hk, hk'⟩
    exact ⟨k, mul_pos hk hk'⟩

/-- Equality of two positive supports persists under right multiplication
by a nonnegative matrix. -/
theorem support_mul_congr {A B C : Matrix σ σ ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hC : ∀ i j, 0 ≤ C i j)
    (h : ∀ i j, 0 < A i j ↔ 0 < B i j) :
    ∀ i j, 0 < (A * C) i j ↔ 0 < (B * C) i j := by
  intro i j
  simp only [mul_pos_iff hA hC, mul_pos_iff hB hC, h]

/-- Every stochastic matrix has a positive power whose support is
idempotent under relational composition. -/
theorem exists_idempotent_support_power {P : Matrix σ σ ℝ} (hP : Stochastic P) :
    ∃ d : ℕ, 0 < d ∧ ∀ i j,
      (0 < (P ^ d) i j ↔ ∃ k, 0 < (P ^ d) i k ∧ 0 < (P ^ d) k j) := by
  let f : ℕ → σ → σ → Bool := fun n i j => decide (0 < (P ^ n) i j)
  obtain ⟨u, v, huv, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hex : ∃ a b : ℕ, a < b ∧ ∀ i j, 0 < (P ^ a) i j ↔ 0 < (P ^ b) i j := by
    have he (i j : σ) : 0 < (P ^ u) i j ↔ 0 < (P ^ v) i j := by
      have h := congrFun (congrFun heq i) j
      simpa only [f, decide_eq_decide] using h
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, he⟩
    · exact ⟨v, u, h, fun i j => (he i j).symm⟩
  obtain ⟨a, b, hab, he⟩ := hex
  let t := b - a
  have ht : 0 < t := Nat.sub_pos_of_lt hab
  have hperiod (n : ℕ) (hn : a ≤ n) (i j : σ) :
      0 < (P ^ (n + t)) i j ↔ 0 < (P ^ n) i j := by
    have h := support_mul_congr (hP.pow a).1 (hP.pow b).1
      (hP.pow (n - a)).1 he i j
    rw [← pow_add, ← pow_add] at h
    have ha : a + (n - a) = n := Nat.add_sub_of_le hn
    have hb : b + (n - a) = n + t := by omega
    simpa only [ha, hb] using h.symm
  have hiter (c n : ℕ) (hn : a ≤ n) (i j : σ) :
      0 < (P ^ (n + c * t)) i j ↔ 0 < (P ^ n) i j := by
    induction c with
    | zero => simp
    | succ c ih =>
      have h := hperiod (n + c * t) (by omega) i j
      have hc : n + (c + 1) * t = (n + c * t) + t := by ring
      rw [hc]
      exact h.trans ih
  let d := (a + 1) * t
  have hd : 0 < d := Nat.mul_pos (by omega) ht
  have had : a ≤ d := by
    have : a + 1 ≤ (a + 1) * t := Nat.le_mul_of_pos_right _ ht
    omega
  refine ⟨d, hd, fun i j => ?_⟩
  have h := hiter (a + 1) d had i j
  change 0 < (P ^ (d + d)) i j ↔ 0 < (P ^ d) i j at h
  rw [pow_add, mul_pos_iff (hP.pow d).1 (hP.pow d).1] at h
  exact h.symm

/-- In particular, the support of some positive power is transitive. -/
theorem exists_transitive_support_power {P : Matrix σ σ ℝ} (hP : Stochastic P) :
    ∃ d : ℕ, 0 < d ∧ ∀ i j k,
      0 < (P ^ d) i j → 0 < (P ^ d) j k → 0 < (P ^ d) i k := by
  obtain ⟨d, hd, h⟩ := exists_idempotent_support_power hP
  exact ⟨d, hd, fun i j k hij hjk => (h i k).mpr ⟨j, hij, hjk⟩⟩

end TaylorGalois.Automatic

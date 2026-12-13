import TaylorGalois.AutomaticStochastic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# An exact finite linear-system test for endpoint frequencies

For a finite stochastic matrix and a nonnegative output vector, convergence
of every output coordinate to zero is equivalent to a coboundary equation.
This avoids assuming a limiting transition matrix, and is valid for periodic
chains and chains with several recurrent classes. Rational equations have
rational solutions whenever they have real solutions.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem Stochastic.mulVec_nonneg {M : Matrix σ σ ℝ} (hM : Stochastic M)
    {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) (i : σ) : 0 ≤ (M *ᵥ v) i :=
  sum_nonneg fun j _ => mul_nonneg (hM.1 i j) (hv j)

theorem Stochastic.mulVec_lower {M : Matrix σ σ ℝ} (hM : Stochastic M)
    {v : σ → ℝ} {a : ℝ} (hv : ∀ i, a ≤ v i) (i : σ) : a ≤ (M *ᵥ v) i := by
  calc
    a = ∑ j, M i j * a := by rw [← sum_mul, hM.2, one_mul]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (hM.1 i j)

theorem pow_mulVec_coboundary (M : Matrix σ σ ℝ) (h : σ → ℝ) (n : ℕ) :
    (M ^ n *ᵥ ((1 - M) *ᵥ h)) = M ^ n *ᵥ h - M ^ (n + 1) *ᵥ h := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, ← pow_succ]

/-- The finite telescoping identity for the coboundary operator. -/
theorem coboundary_partial_sum (M : Matrix σ σ ℝ) (v : σ → ℝ) (n : ℕ) :
    (1 - M) *ᵥ (∑ k ∈ range n, M ^ k *ᵥ v) = v - M ^ n *ᵥ v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Matrix.mulVec_add, ih, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_mulVec, ← pow_succ']
    abel

/-- Vanishing powers place the vector in the image of `1-M`. -/
theorem exists_coboundary_of_tendsto_zero (M : Matrix σ σ ℝ) (v : σ → ℝ)
    (hv : ∀ i, Tendsto (fun n => (M ^ n *ᵥ v) i) atTop (𝓝 0)) :
    ∃ h : σ → ℝ, (1 - M) *ᵥ h = v := by
  let A := Matrix.mulVecLin (1 - M)
  have hlim : Tendsto (fun n => v - M ^ n *ᵥ v) atTop (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [Pi.sub_apply, sub_zero] using tendsto_const_nhds.sub (hv i)
  have hmem : ∀ n, v - M ^ n *ᵥ v ∈ LinearMap.range A := by
    intro n
    exact ⟨∑ k ∈ range n, M ^ k *ᵥ v, coboundary_partial_sum M v n⟩
  have := (LinearMap.range A).closed_of_finiteDimensional.mem_of_tendsto hlim
    (Eventually.of_forall hmem)
  exact this

/-- A nonnegative coboundary has vanishing powers. The proof uses only
monotone convergence of the bounded coordinates `M^n h`. -/
theorem tendsto_zero_of_coboundary {M : Matrix σ σ ℝ} (hM : Stochastic M)
    {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) {h : σ → ℝ}
    (he : (1 - M) *ᵥ h = v) :
    ∀ i, Tendsto (fun n => (M ^ n *ᵥ v) i) atTop (𝓝 0) := by
  intro i
  let x : ℕ → ℝ := fun n => (M ^ n *ᵥ h) i
  have hx : Antitone x := by
    apply antitone_nat_of_succ_le
    intro n
    have hn := (hM.pow n).mulVec_nonneg hv i
    rw [← he, pow_mulVec_coboundary] at hn
    exact sub_nonneg.mp hn
  have hbound (j : σ) : -(∑ k, |h k|) ≤ h j := by
    have ht : |h j| ≤ ∑ k, |h k| :=
      single_le_sum (fun k _ => abs_nonneg (h k)) (mem_univ j)
    exact (neg_le_neg ht).trans (neg_abs_le _)
  have hb : BddBelow (Set.range x) := by
    refine ⟨-(∑ k, |h k|), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hM.pow n).mulVec_lower hbound i
  have hlim := tendsto_atTop_ciInf hx hb
  have hd := hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hd
  convert hd using 1
  funext n
  rw [← he, pow_mulVec_coboundary]
  rfl

/-- No irreducibility, aperiodicity, or limiting-matrix hypothesis occurs. -/
theorem tendsto_zero_iff_coboundary {M : Matrix σ σ ℝ} (hM : Stochastic M)
    {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (∀ i, Tendsto (fun n => (M ^ n *ᵥ v) i) atTop (𝓝 0)) ↔
      ∃ h : σ → ℝ, (1 - M) *ᵥ h = v := by
  constructor
  · exact exists_coboundary_of_tendsto_zero M v
  · rintro ⟨h, he⟩
    exact tendsto_zero_of_coboundary hM hv he

end TaylorGalois.Automatic

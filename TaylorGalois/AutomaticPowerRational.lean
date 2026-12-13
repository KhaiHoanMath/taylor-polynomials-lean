import TaylorGalois.AutomaticRationalMixing

/-!
# Rationality of arbitrary convergent rational matrix powers

The limiting projection is characterized by rational linear equations:
its columns are fixed, and the difference from the identity is a
coboundary.  A rational linear retraction of the reals preserves these
equations; their uniqueness forces the real limiting matrix to be rational.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def PowerLimit (M L : Matrix σ σ ℝ) : Prop :=
  ∀ i j, Tendsto (fun n => (M ^ n) i j) atTop (𝓝 (L i j))

theorem PowerLimit.left_fixed {M L : Matrix σ σ ℝ} (hL : PowerLimit M L) : M * L = L := by
  ext i j
  have hs := tendsto_finsetSum univ (fun k _ => (hL k j).const_mul (M i k))
  have ht := (hL i j).comp (tendsto_add_atTop_nat 1)
  have he : (fun n => ∑ k, M i k * (M ^ n) k j) = fun n => (M ^ (n+1)) i j := by
    funext n
    rw [pow_succ', Matrix.mul_apply]
  rw [he] at hs
  exact tendsto_nhds_unique hs ht

theorem PowerLimit.right_fixed {M L : Matrix σ σ ℝ} (hL : PowerLimit M L) : L * M = L := by
  ext i j
  have hs := tendsto_finsetSum univ (fun k _ => (hL i k).mul_const (M k j))
  have ht := (hL i j).comp (tendsto_add_atTop_nat 1)
  have he : (fun n => ∑ k, (M ^ n) i k * M k j) = fun n => (M ^ (n+1)) i j := by
    funext n
    rw [pow_succ, Matrix.mul_apply]
  rw [he] at hs
  exact tendsto_nhds_unique hs ht

theorem pow_mul_eq_of_mul_eq {M G : Matrix σ σ ℝ} (h : M * G = G) (n : ℕ) :
    M ^ n * G = G := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, h]

theorem PowerLimit.mul_fixed {M L G : Matrix σ σ ℝ} (hL : PowerLimit M L)
    (hG : M * G = G) : L * G = G := by
  ext i j
  have hs := tendsto_finsetSum univ (fun k _ => (hL i k).mul_const (G k j))
  have he : (fun n => ∑ k, (M ^ n) i k * G k j) = fun _ : ℕ => G i j := by
    funext n
    exact congrFun (congrFun (pow_mul_eq_of_mul_eq hG n) i) j
  rw [he] at hs
  exact tendsto_nhds_unique hs tendsto_const_nhds

theorem PowerLimit.idempotent {M L : Matrix σ σ ℝ} (hL : PowerLimit M L) : L * L = L :=
  hL.mul_fixed hL.left_fixed

theorem PowerLimit.mulVec {M L : Matrix σ σ ℝ} (hL : PowerLimit M L) (v : σ → ℝ) (i : σ) :
    Tendsto (fun n => (M ^ n *ᵥ v) i) atTop (𝓝 ((L *ᵥ v) i)) :=
  tendsto_finsetSum univ (fun j _ => (hL i j).mul_const (v j))

/-- The complement of the limiting projection lies in the image of `1-M`. -/
theorem PowerLimit.complement_coboundary {M L : Matrix σ σ ℝ} (hL : PowerLimit M L) :
    ∃ H : Matrix σ σ ℝ, (1 - M) * H = 1 - L := by
  have hx (j : σ) : ∃ h : σ → ℝ, (1 - M) *ᵥ h = Pi.single j 1 - L.col j := by
    apply exists_coboundary_of_tendsto_zero
    intro i
    have he : L *ᵥ (Pi.single j 1 - L.col j) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_single_one]
      have hm : L *ᵥ L.col j = (L * L).col j := rfl
      rw [hm, hL.idempotent, sub_self]
    have hz : (L *ᵥ (Pi.single j 1 - L.col j)) i = 0 := congrFun he i
    have ht := hL.mulVec (Pi.single j 1 - L.col j) i
    rw [hz] at ht
    exact ht
  choose h hh using hx
  refine ⟨fun i j => h j i, ?_⟩
  ext i j
  change ((1 - M) *ᵥ h j) i = (1 - L) i j
  rw [hh j]
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem retract_mul_left (g : ℝ →ₗ[ℚ] ℚ) (P : Matrix σ σ ℚ) (X : Matrix σ σ ℝ) :
    (realMatrix P * X).map g = P * X.map g := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, realMatrix_apply, map_sum]
  apply sum_congr rfl
  intro k _
  exact g.map_smul (P i k) (X k j)

/-- Any existing power limit of a rational matrix has rational entries.
The matrix need not be stochastic or irreducible. -/
theorem PowerLimit.rational {P : Matrix σ σ ℚ} {L : Matrix σ σ ℝ}
    (hL : PowerLimit (realMatrix P) L) : ∃ G : Matrix σ σ ℚ, realMatrix G = L := by
  obtain ⟨H, hH⟩ := hL.complement_coboundary
  let f : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Rat.cast_injective : Function.Injective f))
  have hgq (q : ℚ) : g (q : ℝ) = q := DFunLike.congr_fun hg q
  have hg1 : (1 : Matrix σ σ ℝ).map g = 1 := by
    ext i j
    have hg1scalar : g (1 : ℝ) = 1 := by simpa using hgq 1
    by_cases hij : i = j <;> simp [Matrix.one_apply, Matrix.map_apply, hij, hg1scalar]
  let G := L.map g
  have hPG : P * G = G := by
    have h := congrArg (fun A : Matrix σ σ ℝ => A.map g) hL.left_fixed
    rw [retract_mul_left] at h
    exact h
  have hK : (1 - P) * H.map g = 1 - G := by
    have h := congrArg (fun A : Matrix σ σ ℝ => A.map g) hH
    have he : 1 - realMatrix P = realMatrix (1 - P) := by simp
    rw [he, retract_mul_left, Matrix.map_sub _ g.map_sub, hg1] at h
    exact h
  have hPGreal : realMatrix P * realMatrix G = realMatrix G := by
    simpa only [map_mul] using congrArg realMatrix hPG
  have hKreal : (1 - realMatrix P) * realMatrix (H.map g) = 1 - realMatrix G := by
    simpa only [map_mul, map_sub, map_one] using congrArg realMatrix hK
  have hLG := hL.mul_fixed hPGreal
  have hzero : L * (1 - realMatrix P) = 0 := by
    rw [mul_sub, mul_one, hL.right_fixed, sub_self]
  have h := congrArg (fun A : Matrix σ σ ℝ => L * A) hKreal
  rw [← mul_assoc, hzero, zero_mul, mul_sub, mul_one, hLG] at h
  exact ⟨G, (sub_eq_zero.mp h.symm).symm⟩

end TaylorGalois.Automatic

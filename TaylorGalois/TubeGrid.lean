import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Tubes around Lipschitz images of the faces of a cube

At mesh width δ, each face in dimension d needs at most
(⌊1/δ⌋+1)^(d−1) sample points. The δ-neighbourhood of its image is
covered by balls of radius (1+L)δ. We use this in the space of absolute
values of the archimedean embeddings, before restoring the polar weights.
-/

namespace TaylorGalois.Tube
open Set Metric MeasureTheory
open scoped NNReal Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

def shell (ι : Type*) : Set (ι → ℝ) :=
  {u ∈ Icc 0 1 | ∃ i, u i = 0 ∨ u i = 1}

def Grid (ι : Type*) (m : ℕ) := Σ i : ι, Bool × ({j // j ≠ i} → Fin (m+1))

instance (m : ℕ) : Fintype (Grid ι m) := by unfold Grid; infer_instance

theorem size (m : ℕ) : Fintype.card (Grid ι m) =
    Fintype.card ι * (2 * (m+1)^(Fintype.card ι - 1)) := by
  classical
  unfold Grid
  rw [Fintype.card_sigma]
  have hs (i : ι) : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq]
  simp [hs]

def point (δ : ℝ) {m : ℕ} (a : Grid ι m) (j : ι) : ℝ :=
  if h : j = a.1 then (if a.2.1 then 1 else 0) else (a.2.2 ⟨j,h⟩).val * δ

private theorem step {δ : ℝ} (hδ : 0 < δ) : (⌊1/δ⌋₊:ℝ)*δ ≤ 1 :=
  (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))

omit [Fintype ι] in
theorem point_mem {δ : ℝ} (hδ : 0 < δ) (a : Grid ι ⌊1/δ⌋₊) :
    point δ a ∈ Icc 0 1 := by
  constructor <;> intro j
  · change 0 ≤ point δ a j
    unfold point
    split_ifs <;> positivity
  · change point δ a j ≤ 1
    unfold point
    split_ifs <;> try norm_num
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ
      (a.2.2 _).isLt)) hδ.le).trans (step hδ)

theorem mesh {δ : ℝ} (hδ : 0 < δ) {x : ι → ℝ} (hx : x ∈ shell ι) :
    ∃ a : Grid ι ⌊1/δ⌋₊, dist x (point δ a) ≤ δ := by
  obtain ⟨⟨h₀,h₁⟩,i,hi⟩ := hx
  have hu (j : ι) : ⌊x j / δ⌋₊ ≤ ⌊1/δ⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (h₁ j) hδ.le)
  refine ⟨⟨i,decide (x i = 1),fun j => ⟨⌊x j / δ⌋₊, Nat.lt_succ_of_le (hu _)⟩⟩,
    (dist_pi_le_iff hδ.le).mpr ?_⟩
  intro j
  by_cases hj : j = i
  · subst j
    rcases hi with hi|hi <;> simp [point,hi,hδ.le]
  simp only [point, dif_neg hj, Real.dist_eq]
  have hlow := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (show 0 ≤ x j from h₀ j) hδ.le))
  have hhigh := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (x j / δ))
  rw [abs_le]
  constructor <;> linarith

theorem cover {L : ℝ≥0} {f : (ι → ℝ) → (ι → ℝ)}
    (hf : LipschitzOnWith L f (Icc 0 1)) {δ : ℝ} (hδ : 0 < δ) :
    thickening δ (f '' shell ι) ⊆
      ⋃ a : Grid ι ⌊1/δ⌋₊, ball (f (point δ a)) ((1+L)*δ) := by
  intro y hy
  obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := mem_thickening_iff.mp hy
  obtain ⟨a,ha⟩ := mesh hδ hx
  refine mem_iUnion.mpr ⟨a, mem_ball.mpr ?_⟩
  have hb := (hf.dist_le_mul _ hx.1 _ (point_mem hδ a)).trans
    (mul_le_mul_of_nonneg_left ha L.coe_nonneg)
  rw [add_mul, one_mul]
  exact (dist_triangle y (f x) _).trans_lt (add_lt_add_of_lt_of_le hd hb)

variable [Nonempty ι]

private theorem real_ball (x : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) =
      r ^ Fintype.card ι * volume.real (ball (0 : ι → ℝ) 1) := by
  rw [measureReal_def, Measure.addHaar_ball _ _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Module.finrank_pi, measureReal_def]

private theorem grid_le {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (R V : ℝ)
    (hr : 0 ≤ R) (hv : 0 ≤ V) :
    (Fintype.card (Grid ι ⌊1/δ⌋₊) : ℝ) * ((R*δ)^Fintype.card ι * V) ≤
      (Fintype.card ι * (2 * (2:ℝ)^(Fintype.card ι - 1)) * R^Fintype.card ι * V) * δ := by
  have he : ((⌊1/δ⌋₊:ℝ) + 1)*δ ≤ 2 := by linarith [step hd]
  have hp := pow_le_pow_left₀ (by positivity) he (Fintype.card ι - 1)
  rw [size, mul_pow, show δ^Fintype.card ι =
    δ^(Fintype.card ι-1) * δ by rw [← pow_succ,Nat.sub_add_cancel (Fintype.card_pos)]]
  push_cast
  have hh := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ (Fintype.card ι:ℝ) * 2 * R^Fintype.card ι * V * δ by positivity)
  rw [mul_pow] at hh
  convert hh using 1 <;> first | rfl | ring

/-- The image of the faces has a linear bound on the volume of its
δ-neighbourhood. The constant may depend on the parametrization. -/
theorem image_bound {L : ℝ≥0} {f : (ι → ℝ) → (ι → ℝ)}
    (hf : LipschitzOnWith L f (Icc 0 1)) :
    ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      volume.real (thickening δ (f '' shell ι)) ≤ C*δ := by
  let R : ℝ := 1 + L
  have hR : 0 < R := by unfold R; positivity
  let V := volume.real (ball (0 : ι → ℝ) 1)
  refine ⟨Fintype.card ι * (2 * (2:ℝ)^(Fintype.card ι - 1)) *
    R^Fintype.card ι * V,fun δ hd hu => ?_⟩
  let A := fun a : Grid ι ⌊1/δ⌋₊ => ball (f (point δ a)) (R*δ)
  have hu' : volume (⋃ a, A a) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_iUnion_le A) ?_
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top
  refine (measureReal_mono (cover hf hd) hu').trans
    ((measureReal_iUnion_fintype_le A).trans ?_)
  simp only [A, real_ball _ (mul_nonneg hR.le hd.le), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact grid_le hd hu R V hR.le measureReal_nonneg

end
end TaylorGalois.Tube

import TaylorGalois.CountFieldEnumerateDiscr
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# An explicit coordinate box for square roots

For each integral basis element, the largest absolute column sum of its
multiplication matrix bounds all its conjugates. Applying this estimate
to traces and multiplying by the adjugate of the trace matrix gives
separate bounds on the coordinates of every integral square root.
-/

namespace TaylorGalois.Binomial.CountField.Enumeration
open NumberField Module Finset Matrix

variable {n : ℕ}

/-- The `i`th matrix represents multiplication by the `i`th integral basis
element. Its `j`th column consists of the coordinates of the product
of the `i`th and `j`th basis elements. -/
abbrev Table (n : ℕ) := Fin n → Matrix (Fin n) (Fin n) ℤ

/-- Trace pairing computed directly from the structure constants. -/
def gram (m : Table n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (m i * m j).trace

/-- Absolute column sum bound for the conjugates of the `i`th basis element. -/
def height (m : Table n) (i : Fin n) : ℕ :=
  univ.sup (fun j => ∑ k, (m i k j).natAbs)

/-- Coordinate bound for a square root of a signed integer of magnitude `d`. -/
def radius (m : Table n) (d : ℕ) (i : Fin n) : ℕ :=
  let T := gram m
  (∑ j, (T.adjugate i j).natAbs * (n * (height m j * d.sqrt.succ))) / T.det.natAbs

variable {F : Type*} [Field F] [NumberField F] (b : Basis (Fin n) ℤ (𝓞 F))

/-- Specification of the integer multiplication table used as input. -/
noncomputable def table (b : Basis (Fin n) ℤ (𝓞 F)) : Table n :=
  fun i => Algebra.leftMulMatrix b (b i)

omit [NumberField F] in
theorem gram_table : gram (table b) = Algebra.traceMatrix ℤ b := by
  ext i j
  rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,Algebra.trace_eq_matrix_trace b,map_mul]
  rfl

theorem determinant : (gram (table b)).det = discr F := by
  rw [gram_table,det_trace]

private theorem normCast (r : ℤ) : ‖(r:ℂ)‖ = (r.natAbs:ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

omit [NumberField F] in
private theorem embedding_height (σ : 𝓞 F →+* ℂ) (hσ : Function.Injective σ) (i : Fin n) :
    ‖σ (b i)‖ ≤ (height (table b) i : ℝ) := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun k => ‖σ (b k)‖) ⟨i,mem_univ i⟩
  have hj0 : 0 < ‖σ (b j)‖ := norm_pos_iff.mpr
    (fun h => b.ne_zero j (hσ (h.trans (map_zero σ).symm)))
  apply le_of_mul_le_mul_right _ hj0
  calc
    ‖σ (b i)‖ * ‖σ (b j)‖ = ‖∑ k, ((table b i k j:ℤ):ℂ) * σ (b k)‖ := by
      rw [← norm_mul,← map_mul]
      conv_lhs => rw [← b.sum_repr (b i * b j)]
      simp only [map_sum,zsmul_eq_mul,map_mul,map_intCast,table,Algebra.leftMulMatrix_eq_repr_mul]
    _ ≤ ∑ k, ((table b i k j).natAbs:ℝ) * ‖σ (b j)‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
      rw [norm_mul,normCast]
      exact mul_le_mul_of_nonneg_left (hj k hk) (by positivity)
    _ ≤ (height (table b) i : ℝ) * ‖σ (b j)‖ := by
      rw [← sum_mul,← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_sup (f := fun j =>
        ∑ k, (table b i k j).natAbs) (mem_univ j))) hj0.le

omit [NumberField F] in
private theorem embedding_root (σ : 𝓞 F →+* ℂ) {D : ℤ} {x : 𝓞 F}
    (hx : x^2 = (D : 𝓞 F)) :
    ‖σ x‖ ≤ (D.natAbs.sqrt.succ : ℝ) := by
  have h : ‖σ x‖ ^ 2 < (D.natAbs.sqrt.succ : ℝ)^2 := by
    rw [← norm_pow,← map_pow,hx,map_intCast,normCast]
    exact_mod_cast Nat.lt_succ_sqrt' D.natAbs
  exact le_of_sq_le_sq h.le (by positivity)

private theorem trace_bound {D : ℤ} {x : 𝓞 F} (hx : x^2 = (D : 𝓞 F)) (i : Fin n) :
    (Algebra.trace ℤ (𝓞 F) (b i * x)).natAbs ≤ n * (height (table b) i * D.natAbs.sqrt.succ) := by
  let ι := algebraMap (𝓞 F) F
  have he : ((Algebra.trace ℤ (𝓞 F) (b i * x):ℤ):ℂ) =
      ∑ σ : F →ₐ[ℚ] ℂ, σ (ι (b i * x)) := by
    rw [← trace_eq_sum_embeddings ℂ]
    unfold ι
    rw [Algebra.trace_localization ℤ (nonZeroDivisors ℤ)]
    simp
  rw [← Nat.cast_le (α := ℝ), ← normCast,he,Nat.cast_mul,Nat.cast_mul]
  apply (norm_sum_le _ _).trans
  have hcard : Fintype.card (F →ₐ[ℚ] ℂ) = n := (AlgHom.card ℚ F ℂ).trans (degree b)
  rw [← nsmul_eq_mul]
  conv_rhs => lhs; rw [← hcard,← card_univ]
  rw [← sum_const]
  refine sum_le_sum fun σ _ => ?_
  let ρ := σ.toRingHom.comp ι
  change ‖ρ (b i * x)‖ ≤ _
  rw [map_mul,norm_mul]
  exact mul_le_mul (embedding_height b ρ (σ.injective.comp (IsFractionRing.injective _ _)) i)
    (embedding_root ρ hx) (norm_nonneg _) (by positivity)

theorem coordinate_bound {D : ℤ} {x : 𝓞 F} (hx : x^2 = (D : 𝓞 F)) (i : Fin n) :
    (b.repr x i).natAbs ≤ radius (table b) D.natAbs i := by
  unfold radius
  dsimp only
  rw [determinant,gram_table,Nat.le_div_iff_mul_le (Int.natAbs_pos.mpr (discr_ne_zero F)),
    mul_comm, ← Int.natAbs_mul,coordinate b]
  apply (Int.natAbs_sum_le _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (trace_bound b hx j)

end TaylorGalois.Binomial.CountField.Enumeration

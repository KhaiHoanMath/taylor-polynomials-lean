import TaylorGalois.AutomaticPeriodicLimit
import TaylorGalois.AutomaticDigitLimits
import TaylorGalois.AutomaticEndpointDecision

/-!
# A total exact decision procedure for automatic frequencies

Every finite rational stochastic matrix admits a periodic projection
certificate.  Enumerating rational certificates therefore terminates.
After this search, constancy of a finite rational output column decides
whether the automatic mean converges and supplies its exact rational value.

The existence proof is used only to prove termination.  The computational
part enumerates finite rational data and checks rational equalities and
inequalities.  No convergence hypothesis or supplied certificate occurs in
the input, and no efficiency bound is asserted for this enumeration.
-/

open Filter Topology Finset Matrix

namespace TaylorGalois.Automatic

variable {s : ℕ}

local instance : Encodable (Matrix (Fin s) (Fin s) ℚ) :=
  inferInstanceAs (Encodable (Fin s → Fin s → ℚ))

/-- Search for a rational periodic projection, with termination proved for
every finite stochastic matrix. An idempotent input matrix is recognized
directly before the general certificate search. -/
def findProjection (P : Matrix (Fin s) (Fin s) ℚ)
    (hP : Stochastic (realMatrix P)) :
    {c : ℕ × Matrix (Fin s) (Fin s) ℚ // ProjectionCertificate P c.1 c.2 (1/2)} :=
  if hc : ProjectionCertificate P 1 P (1/2) then ⟨(1, P), hc⟩
  else Encodable.chooseX (exists_projection_certificate P hP)

theorem digitMatrix_stochastic (q : ℕ) (hq : 0 < q)
    (step : Fin s → ℕ → Fin s) : Stochastic (realMatrix (digitMatrix q step)) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  constructor
  · intro i j
    simp only [realMatrix_apply, digitMatrix, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_natCast, Rat.cast_sum, apply_ite, Rat.cast_one, Rat.cast_zero]
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun d _ => by split_ifs <;> norm_num
  · intro i
    simp only [realMatrix_apply, digitMatrix, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_natCast, Rat.cast_sum, apply_ite, Rat.cast_one, Rat.cast_zero]
    rw [← mul_sum, sum_comm]
    simp [hq0]

/-- Return the exact rational frequency when it exists, and `none` when
the frequency fails to exist. The correctness theorem below requires the
usual reachable digit-system interpretation of the table. -/
def frequencyResult (q : ℕ) (step : Fin s → ℕ → Fin s) (v : Fin s → ℚ)
    (initial : Fin s) (hq : 0 < q) : Option ℚ :=
  let c := findProjection (digitMatrix q step) (digitMatrix_stochastic q hq step)
  let w := c.val.2 *ᵥ v
  if ∀ i, w i = w initial then some (w initial) else none

theorem frequencyResult_spec {q : ℕ} (D : Frequency.DigitSystem q (Fin s))
    (hq : 1 < q) (v : Fin s → ℚ) (hv : ∀ i, D.output i = (v i : ℝ)) :
    match frequencyResult q D.step v (D.read 0) (by omega) with
    | some t => Tendsto (Frequency.mean D.stream) atTop (𝓝 (t : ℝ))
    | none => ¬∃ t : ℝ, Tendsto (Frequency.mean D.stream) atTop (𝓝 t) := by
  let c := findProjection (digitMatrix q D.step)
    (digitMatrix_stochastic q (by omega) D.step)
  have hc : ProjectionCertificate D.transitionQ c.val.1 c.val.2 (1/2) := c.property
  change (match (if ∀ i, (c.val.2 *ᵥ v) i = (c.val.2 *ᵥ v) (D.read 0)
    then some ((c.val.2 *ᵥ v) (D.read 0)) else none) with
    | some t => Tendsto (Frequency.mean D.stream) atTop (𝓝 (t : ℝ))
    | none => ¬∃ t : ℝ, Tendsto (Frequency.mean D.stream) atTop (𝓝 t))
  split_ifs with h
  · exact (D.rational_projection_criterion hq hc v hv _).mpr h
  · exact fun ht => h ((D.converges_iff_rational_columns hq hc v hv).mp ht)

theorem frequencyResult_eq_some_iff {q : ℕ}
    (D : Frequency.DigitSystem q (Fin s)) (hq : 1 < q)
    (v : Fin s → ℚ) (hv : ∀ i, D.output i = (v i : ℝ)) (t : ℚ) :
    frequencyResult q D.step v (D.read 0) (by omega) = some t ↔
      Tendsto (Frequency.mean D.stream) atTop (𝓝 (t : ℝ)) := by
  have hs := frequencyResult_spec D hq v hv
  cases he : frequencyResult q D.step v (D.read 0) (by omega) with
  | none =>
    simp only [he] at hs
    simp only [reduceCtorEq, false_iff]
    exact fun ht => hs ⟨t, ht⟩
  | some u =>
    simp only [he] at hs
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact hs
    · intro ht
      exact Rat.cast_injective (tendsto_nhds_unique hs ht)

theorem frequencyResult_eq_none_iff {q : ℕ}
    (D : Frequency.DigitSystem q (Fin s)) (hq : 1 < q)
    (v : Fin s → ℚ) (hv : ∀ i, D.output i = (v i : ℝ)) :
    frequencyResult q D.step v (D.read 0) (by omega) = none ↔
      ¬∃ t : ℝ, Tendsto (Frequency.mean D.stream) atTop (𝓝 t) := by
  have hs := frequencyResult_spec D hq v hv
  cases he : frequencyResult q D.step v (D.read 0) (by omega) with
  | none => simpa only [he, true_iff] using hs
  | some u =>
    simp only [he] at hs
    simp only [reduceCtorEq, false_iff, not_not]
    exact ⟨u, hs⟩

/-- Every existing automatic frequency with rational output is rational.
This result has no mixing, recurrence, or limit-certificate hypothesis. -/
theorem automatic_limit_rational {q : ℕ}
    (D : Frequency.DigitSystem q (Fin s)) (hq : 1 < q)
    (v : Fin s → ℚ) (hv : ∀ i, D.output i = (v i : ℝ)) {t : ℝ}
    (ht : Tendsto (Frequency.mean D.stream) atTop (𝓝 t)) :
    ∃ r : ℚ, t = (r : ℝ) := by
  have hs := frequencyResult_spec D hq v hv
  cases he : frequencyResult q D.step v (D.read 0) (by omega) with
  | none =>
    simp only [he] at hs
    exact False.elim (hs ⟨t, ht⟩)
  | some r =>
    simp only [he] at hs
    exact ⟨r, tendsto_nhds_unique ht hs⟩

end TaylorGalois.Automatic

import TaylorGalois.ComputableBoundedRun
import TaylorGalois.EffectiveFrequency

/-!
# Computable entire coefficients with arbitrary prescribed bounds

This module connects partial-recursive certificate search to all analytic
and Galois conclusions of the prescription theorem. Computability is proved
for the exact rational codes returned by the construction. Every positive
computable rational minorant can replace the former constant-one bound.
-/

namespace TaylorGalois.Frequency.Programs.BoundedCertificateCode
open PolynomialCode Prescription Prescription.Specialization Hutchinson.Morse Filter Topology
open CertificateCode

def coefficientValue (b : BoundInput) (x : ℕ → Bool) (i : ℕ) : ℚ := rationalValue (coefficientCode b x i)

def roots (b : BoundInput) (x : ℕ → Bool) (n : ℕ) : ℕ := (run b x n).2

theorem read_run_succ (b : BoundInput) (x : ℕ → Bool) (n : ℕ) :
    CertificateCode.read (run b x (n+1)).1 =
      Effective.updateAt (CertificateCode.read (run b x n).1) (n+1) (rationalValue (picked b x n).1) := by
  rw [run_succ]
  exact read_append _ _ _ (run_valid b x n).length

@[simp] theorem roots_succ (b : BoundInput) (x : ℕ → Bool) (n : ℕ) : roots b x (n+1) = (picked b x n).2.1 := by
  simp only [roots, run_succ, advanceState]

theorem preserved (b : BoundInput) (x : ℕ → Bool) (n i : ℕ) (hi : i<n+2) :
    CertificateCode.read (run b x (n+1)).1 i = CertificateCode.read (run b x n).1 i := by
  rw [read_run_succ]
  exact Effective.updateAt_agree i hi

theorem agree (b : BoundInput) (x : ℕ → Bool) (n i : ℕ) (hi : i<n+2) :
    coefficientValue b x i = CertificateCode.read (run b x n).1 i := by
  induction n with
  | zero =>
    unfold coefficientValue coefficientCode
    rw [show i-1=0 by omega]
    rfl
  | succ n ih =>
    by_cases h : i<n+2
    · rw [preserved b x n i h, ih h]
    · unfold coefficientValue coefficientCode
      rw [show i-1=n+1 by omega]
      rfl

theorem agreement (b : BoundInput) (x : ℕ → Bool) (n : ℕ) : ∀ i<n+3,
    coefficientValue b x i =
      Effective.updateAt (CertificateCode.read (run b x n).1) (n+1) (rationalValue (picked b x n).1) i := by
  intro i hi
  rw [agree b x (n+1) i (by omega), read_run_succ]

theorem coefficient_stage (b : BoundInput) (x : ℕ → Bool) (n : ℕ) (hn : 1≤n) : Stage n (coefficientValue b x) := by
  cases n with
  | zero => omega
  | succ n => exact (stage_agree (agree b x n)).mpr (run_valid b x n).stage

theorem coefficient_bounds (b : BoundInput) (x : ℕ → Bool) {ε : ℕ → ℝ}
    (hε : ∀ n, 2 ≤ n → (rationalValue (b.lower n) : ℝ) < ε n) (n : ℕ) :
    Bounds ε (n+2) (coefficientValue b x) := by
  apply Effective.stepBound_spec (run_valid b x n).pos (by omega)
    (hε (n+2) (by omega)) (agree b x n)
  rw [agreement b x n _ (by omega), Effective.updateAt_eq]
  exact (picked_result b x n).small

theorem coefficient_swaps (b : BoundInput) (x : ℕ → Bool) (n : ℕ) :
    SwapsAt (coefficientValue b x) (n+1) (roots b x (n+1)) := by
  have h : SwapsAt (CertificateCode.read (run b x (n+1)).1) (n+1) (roots b x (n+1)) := by
    rw [read_run_succ, roots_succ]
    exact (picked_result b x n).swaps
  have he : active (coefficientValue b x) (n+1) (roots b x (n+1)) =
      active (CertificateCode.read (run b x (n+1)).1) (n+1) (roots b x (n+1)) := by
    funext i z
    cases i with
    | none => rw [active, active, old_agree
        (fun i hi => agree b x (n+1) i (by omega) : ∀ i<n+2, _)]
    | some i => rw [active, active, segment_agree (agree b x (n+1)) _ _ (by omega)]
  rw [SwapsAt, he]
  exact h

set_option maxHeartbeats 1000000 in
theorem swapRealization (b : BoundInput) (x : ℕ → Bool) {ε : ℕ → ℝ}
    (hε : ∀ n, 2 ≤ n → (rationalValue (b.lower n) : ℝ) < ε n) :
    SwapRealization (Effective.indices (ordinary x)) ε (coefficientValue b x) (roots b x) := by
  refine ⟨⟨?_,?_⟩, ?_, ?_, coefficient_stage b x, ?_, ?_, ?_⟩
  · rw [agree b x 0 0 (by decide)]; exact (run_valid b x 0).first
  · rw [agree b x 0 1 (by decide)]; exact (run_valid b x 0).second
  · intro i
    rw [agree b x (i-1) i (by omega)]
    exact (run_valid b x (i-1)).pos i (by omega)
  · rintro (_|_|n) hn <;> try omega
    exact coefficient_bounds b x hε n
  · rintro (_|n) hn <;> try omega
    rw [roots_succ]
    exact (picked_result b x n).free
  · rintro (_|n) hn <;> try omega
    rw [roots_succ, trunc, segment_agree (agree b x (n+1)) 0 _ (by omega), read_run_succ]
    exact (picked_result b x n).pointed
  · rintro (_|n) hn <;> try omega
    exact coefficient_swaps b x n

/-- Full entire and simultaneous Galois prescription by provably computable
rational coefficient codes. -/
theorem galoisRealization (b : BoundInput) (x : ℕ → Bool) {ε : ℕ → ℝ}
    (hε : ∀ n, 2 ≤ n → (rationalValue (b.lower n) : ℝ) < ε n) :
    GaloisRealization (Frequency.labels x) ε (coefficientValue b x) := by
  have he : Effective.indices (ordinary x) = Frequency.labels x := by
    ext n; simp [ordinary, Frequency.labels]
  rw [← he]
  exact (swapRealization b x hε).galois

theorem positive (b : BoundInput) (x : ℕ → Bool) (n : ℕ) : 0 < coefficientValue b x n := by
  rw [agree b x (n-1) n (by omega)]
  exact (run_valid b x (n-1)).pos n (by omega)

/-- A computable stream of positive rational minorants gives actual
computable coefficients satisfying the full prescribed real bounds. -/
theorem exists_computable_prescription (b : BoundInput) (x : ℕ → Bool)
    (hb : Computable b.lower) (hx : Computable x) {ε : ℕ → ℝ}
    (hε : ∀ n, 2 ≤ n → (rationalValue (b.lower n) : ℝ) < ε n) :
    ∃ a : ℕ → RationalCode, Computable a ∧
      GaloisRealization (Frequency.labels x) ε (fun n => rationalValue (a n)) := by
  refine ⟨coefficientCode b x, ?_, galoisRealization b x hε⟩
  have h : Computable₂ (fun _ : Unit => x) := hx.comp Computable.snd
  have h' : Computable₂ (fun _ : Unit => b.lower) := hb.comp Computable.snd
  exact (coefficientCode_computable h h').comp (Computable.const ()) Computable.id

end TaylorGalois.Frequency.Programs.BoundedCertificateCode

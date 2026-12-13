import TaylorGalois.ComputablePrescriptionRun
import TaylorGalois.EffectiveFrequency

/-!
# Computable rational coefficients satisfying the entire prescription

This module connects partial-recursive certificate search to all analytic
and Galois conclusions of the prescription theorem. Computability is proved
for the exact rational codes returned by the construction.
-/

namespace TaylorGalois.Frequency.Programs.CertificateCode
open PolynomialCode Prescription Prescription.Specialization Hutchinson.Morse Filter Topology

def coefficientValue (x : ℕ → Bool) (i : ℕ) : ℚ := rationalValue (coefficientCode x i)

def roots (x : ℕ → Bool) (n : ℕ) : ℕ := (run x n).2

theorem read_run_succ (x : ℕ → Bool) (n : ℕ) :
    read (run x (n+1)).1 =
      Effective.updateAt (read (run x n).1) (n+1) (rationalValue (picked x n).1) := by
  rw [run_succ]
  exact read_append _ _ _ (run_valid x n).length

@[simp] theorem roots_succ (x : ℕ → Bool) (n : ℕ) : roots x (n+1) = (picked x n).2.1 := by
  simp only [roots, run_succ, advanceState]

theorem preserved (x : ℕ → Bool) (n i : ℕ) (hi : i<n+2) :
    read (run x (n+1)).1 i = read (run x n).1 i := by
  rw [read_run_succ]
  exact Effective.updateAt_agree i hi

theorem agree (x : ℕ → Bool) (n i : ℕ) (hi : i<n+2) :
    coefficientValue x i = read (run x n).1 i := by
  induction n with
  | zero =>
    unfold coefficientValue coefficientCode
    rw [show i-1=0 by omega]
    rfl
  | succ n ih =>
    by_cases h : i<n+2
    · rw [preserved x n i h, ih h]
    · unfold coefficientValue coefficientCode
      rw [show i-1=n+1 by omega]
      rfl

theorem agreement (x : ℕ → Bool) (n : ℕ) : ∀ i<n+3,
    coefficientValue x i =
      Effective.updateAt (read (run x n).1) (n+1) (rationalValue (picked x n).1) i := by
  intro i hi
  rw [agree x (n+1) i (by omega), read_run_succ]

theorem coefficient_stage (x : ℕ → Bool) (n : ℕ) (hn : 1≤n) : Stage n (coefficientValue x) := by
  cases n with
  | zero => omega
  | succ n => exact (stage_agree (agree x n)).mpr (run_valid x n).stage

theorem coefficient_bounds (x : ℕ → Bool) (n : ℕ) :
    Bounds (fun _ => 1) (n+2) (coefficientValue x) := by
  apply Effective.stepBound_spec (run_valid x n).pos (by omega)
    (show ((1/2:ℚ):ℝ)<1 by norm_num) (agree x n)
  rw [agreement x n _ (by omega), Effective.updateAt_eq]
  exact (picked_result x n).small

theorem coefficient_swaps (x : ℕ → Bool) (n : ℕ) :
    SwapsAt (coefficientValue x) (n+1) (roots x (n+1)) := by
  have h : SwapsAt (read (run x (n+1)).1) (n+1) (roots x (n+1)) := by
    rw [read_run_succ, roots_succ]
    exact (picked_result x n).swaps
  have he : active (coefficientValue x) (n+1) (roots x (n+1)) =
      active (read (run x (n+1)).1) (n+1) (roots x (n+1)) := by
    funext i z
    cases i with
    | none => rw [active, active, old_agree
        (fun i hi => agree x (n+1) i (by omega) : ∀ i<n+2, _)]
    | some i => rw [active, active, segment_agree (agree x (n+1)) _ _ (by omega)]
  rw [SwapsAt, he]
  exact h

set_option maxHeartbeats 1000000 in
theorem swapRealization (x : ℕ → Bool) :
    SwapRealization (Effective.indices (ordinary x)) (fun _ => 1) (coefficientValue x) (roots x) := by
  refine ⟨⟨?_,?_⟩, ?_, ?_, coefficient_stage x, ?_, ?_, ?_⟩
  · rw [agree x 0 0 (by decide)]; exact (run_valid x 0).first
  · rw [agree x 0 1 (by decide)]; exact (run_valid x 0).second
  · intro i
    rw [agree x (i-1) i (by omega)]
    exact (run_valid x (i-1)).pos i (by omega)
  · rintro (_|_|n) hn <;> try omega
    exact coefficient_bounds x n
  · rintro (_|n) hn <;> try omega
    rw [roots_succ]
    exact (picked_result x n).free
  · rintro (_|n) hn <;> try omega
    rw [roots_succ, trunc, segment_agree (agree x (n+1)) 0 _ (by omega), read_run_succ]
    exact (picked_result x n).pointed
  · rintro (_|n) hn <;> try omega
    exact coefficient_swaps x n

/-- Full entire and simultaneous Galois prescription by provably computable
rational coefficient codes. -/
theorem galoisRealization (x : ℕ → Bool) :
    GaloisRealization (Frequency.labels x) (fun _ => 1) (coefficientValue x) := by
  have he : Effective.indices (ordinary x) = Frequency.labels x := by
    ext n; simp [ordinary, Frequency.labels]
  rw [← he]
  exact (swapRealization x).galois

theorem positive (x : ℕ → Bool) (n : ℕ) : 0 < coefficientValue x n :=
  (galoisRealization x).pos n

theorem exists_computable_prescription (x : ℕ → Bool) (hx : Computable x) :
    ∃ a : ℕ → RationalCode, Computable a ∧
      GaloisRealization (Frequency.labels x) (fun _ => 1) (fun n => rationalValue (a n)) := by
  refine ⟨coefficientCode x, ?_, galoisRealization x⟩
  have h : Computable₂ (fun _ : Unit => x) := hx.comp Computable.snd
  exact (coefficientCode_computable h).comp (Computable.const ()) Computable.id

theorem convergence_iff (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F] (x : ℕ → Bool) :
    Effective.Convergent F (coefficientValue x) ↔ Frequency.Converges x := by
  have h := (galoisRealization x).prescribed F
  constructor
  · rintro ⟨z,hz⟩
    have he := Frequency.tendsto_freq_sub_of_eventuallyEq
      (S := Frequency.labels x) (T := symmetricAt (coefficientValue x) F)
      (h.mono fun _ hn => hn.1.symm)
    exact ⟨z.1,Frequency.tendsto_of_error he hz.fst_nhds⟩
  · rintro ⟨t,ht⟩
    exact ⟨_,h.tendsto ht⟩

theorem otherEndpoint_iff (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F] (x : ℕ → Bool) :
    Effective.OtherEndpoint F (coefficientValue x) ↔ Frequency.Endpoint x := by
  have h := ((galoisRealization x).prescribed F).classified
  have he : proportion (Frequency.labels x) = Frequency.freq (Frequency.labels x) := by
    have hsub : Frequency.labels x ⊆ Set.Ici 3 := fun _ hn => hn.1
    rw [Frequency.freq, Set.inter_eq_self_of_subset_left hsub, proportion]
  rw [Effective.OtherEndpoint, h.other_iff, h.other_iff, he, sub_zero, sub_self, or_comm]
  rfl

end TaylorGalois.Frequency.Programs.CertificateCode

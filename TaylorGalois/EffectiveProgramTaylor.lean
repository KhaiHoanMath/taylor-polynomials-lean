import TaylorGalois.EffectiveFrequency
import TaylorGalois.EffectiveProgramDensity

/-!
# Numbered label programs and Taylor-frequency undecidability

This file transports the standard-machine label reductions through the
proved Galois realization.  A machine code here computes the Boolean input
to `realizeLabels`; it is not claimed to be a code evaluating the output
rational coefficients.  The latter requires the independent compiler for
the finite algebraic-certificate search.
-/

namespace TaylorGalois.Prescription.Effective

open Frequency Frequency.Programs Nat.Partrec Specialization Filter Topology

variable (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]

/-- The first-coordinate limit of a realized triple is exactly the
limiting density of its input labels. -/
theorem realized_limit_iff (x : ℕ → Bool) (t : ℝ) :
    Tendsto (frequencies (realizeLabels x) F) atTop (𝓝 (t,0,1-t)) ↔
      Tendsto (freq (labels x)) atTop (𝓝 t) := by
  constructor
  · intro h
    have hp := (realizeLabels_spec x).prescribed F
    have he := tendsto_freq_sub_of_eventuallyEq
      (S := labels x) (T := symmetricAt (realizeLabels x) F)
      (hp.mono fun _ hn => hn.1.symm)
    exact tendsto_of_error he h.fst_nhds
  · exact (realizeLabels_spec x).frequency_limit F

/-- The exact attainable-limit equivalence for Taylor prescriptions
whose Boolean inputs are given by standard total programs.  Compilation
of the output rational coefficients is a separate assertion. -/
theorem limitComputable_iff_numbered_realization {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    LimitComputable t ↔ ∃ c : Code, ∃ x : ℕ → Bool, Computes c x ∧
      Tendsto (frequencies (realizeLabels x) F) atTop (𝓝 (t,0,1-t)) := by
  rw [limitComputable_iff_numbered_density ht]
  exact exists_congr fun c => exists_congr fun x =>
    and_congr_right fun _ => (realized_limit_iff F x t).symm

/-- The two ordinary convergence switches are exact reductions of the
halting and nonhalting sets on the standard machine numbering. -/
theorem numbered_convergence_switch (c : Code) :
    (Convergent F (realizeLabels (machineSwitch oscillating full c)) ↔
      (c.eval 0).Dom) ∧
    (Convergent F (realizeLabels (machineSwitch full oscillating c)) ↔
      ¬ (c.eval 0).Dom) :=
  ⟨(convergence_iff F _).trans (convergence_switch_code c).1,
    (convergence_iff F _).trans (convergence_switch_code c).2⟩

/-- The realized coefficient families give unconditional non-RE
predicates on their natural partial-recursion parameters. -/
theorem numbered_convergence_not_re :
    (¬ REPred (fun c => Convergent F
      (realizeLabels (machineSwitch full oscillating c)))) ∧
    (¬ REPred (fun c => ¬ Convergent F
      (realizeLabels (machineSwitch oscillating full c)))) := by
  constructor
  · intro h
    exact ComputablePred.halting_problem_not_re 0
      (h.of_eq fun c => (numbered_convergence_switch F c).2)
  · intro h
    exact ComputablePred.halting_problem_not_re 0
      (h.of_eq fun c => not_congr (numbered_convergence_switch F c).1)

/-- Both coefficient families have convergent triples, with the endpoint
property switching according to halting in the two opposite directions. -/
theorem numbered_endpoint_switch (c : Code) :
    Convergent F (realizeLabels (machineSwitch half full c)) ∧
    Convergent F (realizeLabels (machineSwitch full half c)) ∧
    (OtherEndpoint F (realizeLabels (machineSwitch half full c)) ↔
      (c.eval 0).Dom) ∧
    (OtherEndpoint F (realizeLabels (machineSwitch full half c)) ↔
      ¬ (c.eval 0).Dom) :=
  ⟨(convergence_iff F _).mpr (endpoint_switch_code c).1,
    (convergence_iff F _).mpr (endpoint_switch_code c).2.1,
    (otherEndpoint_iff F _).trans (endpoint_switch_code c).2.2.1,
    (otherEndpoint_iff F _).trans (endpoint_switch_code c).2.2.2⟩

theorem numbered_endpoint_not_re :
    (¬ REPred (fun c => OtherEndpoint F
      (realizeLabels (machineSwitch full half c)))) ∧
    (¬ REPred (fun c => ¬ OtherEndpoint F
      (realizeLabels (machineSwitch half full c)))) := by
  constructor
  · intro h
    exact ComputablePred.halting_problem_not_re 0
      (h.of_eq fun c => (numbered_endpoint_switch F c).2.2.2)
  · intro h
    exact ComputablePred.halting_problem_not_re 0
      (h.of_eq fun c => not_congr (numbered_endpoint_switch F c).2.2.1)

/-- Given the code of a total Boolean input to the Taylor construction,
neither convergence nor nonconvergence of the resulting Galois-frequency
triple can be semidecided. -/
theorem realized_convergence_no_semidecision :
    (¬ UnderPromise (fun _ => True)
      (fun x => Convergent F (realizeLabels x))) ∧
    (¬ UnderPromise (fun _ => True)
      (fun x => ¬ Convergent F (realizeLabels x))) := by
  constructor
  · rintro ⟨R, hR, hP⟩
    apply convergence_no_semidecision.1
    exact ⟨R, hR, fun c x hx h => (hP c x hx h).trans (convergence_iff F x)⟩
  · rintro ⟨R, hR, hP⟩
    apply convergence_no_semidecision.2
    exact ⟨R, hR, fun c x hx h =>
      (hP c x hx h).trans (not_congr (convergence_iff F x))⟩

/-- The endpoint obstruction also holds under the additional promise
that the realized Galois-frequency triple converges. -/
theorem realized_endpoint_no_semidecision :
    (¬ UnderPromise (fun x => Convergent F (realizeLabels x))
      (fun x => OtherEndpoint F (realizeLabels x))) ∧
    (¬ UnderPromise (fun x => Convergent F (realizeLabels x))
      (fun x => ¬ OtherEndpoint F (realizeLabels x))) := by
  constructor
  · rintro ⟨R, hR, hP⟩
    apply endpoint_no_semidecision.1
    refine ⟨R, hR, fun c x hx h => ?_⟩
    exact (hP c x hx ((convergence_iff F x).mpr h)).trans (otherEndpoint_iff F x)
  · rintro ⟨R, hR, hP⟩
    apply endpoint_no_semidecision.2
    refine ⟨R, hR, fun c x hx h => ?_⟩
    exact (hP c x hx ((convergence_iff F x).mpr h)).trans
      (not_congr (otherEndpoint_iff F x))

end TaylorGalois.Prescription.Effective

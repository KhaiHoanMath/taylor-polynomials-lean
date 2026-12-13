import TaylorGalois.ComputableEntirePrescription
import TaylorGalois.EffectiveProgramInterval

/-!
# Undecidability for actual coefficient-program indices

The inputs in this module are standard partial-recursion codes evaluating
the rational coefficients themselves. Every reduction compiles its
coefficient program using the proved partial-recursive certificate search.
Correctness is required only on total programs for nonzero rational
coefficients with infinite power-series radius.
-/

namespace TaylorGalois.Frequency.Programs
open Nat.Partrec Encodable Denumerable Prescription Prescription.Specialization Filter Topology

def CoefficientComputes (c : Code) (a : ℕ → ℚ) : Prop :=
  ∃ q : ℕ → RationalCode,
    (∀ n, c.eval n = Part.some (encode (q n))) ∧ (∀ n, rationalValue (q n) = a n)

def EntireCoefficients (a : ℕ → ℚ) : Prop :=
  (∀ n, a n ≠ 0) ∧ (Hutchinson.series (fun n => (a n:ℝ))).radius = ⊤

/-- The additional analytic promise enjoyed by every reduction witness. -/
def PositiveOrderZero (a : ℕ → ℚ) : Prop :=
  (∀ n, 0 < a n) ∧
    Tendsto (fun R : ℝ =>
      Real.log (Real.log (Hutchinson.maximumModulus (fun n => (a n:ℝ)) R)) /
        Real.log R) atTop (𝓝 0)

def UnderEntirePromise (Q P : (ℕ → ℚ) → Prop) : Prop :=
  ∃ R : Code → Prop, REPred R ∧
    ∀ c a, CoefficientComputes c a → EntireCoefficients a → Q a → (R c ↔ P a)

theorem exists_typed_compiler {α : Type*} [Primcodable α]
    {f : Code → ℕ → α} (hf : Computable₂ f) :
    ∃ compile : Code → Code, Computable compile ∧
      ∀ c n, (compile c).eval n = Part.some (encode (f c n)) := by
  let g : ℕ → ℕ := fun n => encode (f (ofNat Code n.unpair.1) n.unpair.2)
  have hg : Computable g :=
    Computable.encode.comp (hf.comp
      ((Computable.ofNat Code).comp (Computable.fst.comp Primrec.unpair.to_comp))
      (Computable.snd.comp Primrec.unpair.to_comp))
  obtain ⟨k,hk⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg.partrec)
  refine ⟨fun c => Code.curry k (encode c),
    Code.primrec₂_curry.to_comp.comp (Computable.const k) Computable.encode,?_⟩
  intro c n
  rw [Code.eval_curry,hk]
  simp [g]

theorem entire_prescription (x : ℕ → Bool) : EntireCoefficients (CertificateCode.coefficientValue x) :=
  ⟨fun n => (CertificateCode.positive x n).ne', (CertificateCode.galoisRealization x).analytic.1⟩

theorem positiveOrderZero_prescription (x : ℕ → Bool) :
    PositiveOrderZero (CertificateCode.coefficientValue x) :=
  ⟨CertificateCode.positive x, (CertificateCode.galoisRealization x).analytic.2.2.2.2.1⟩

/-- Every uniformly computable Boolean family has a computable compiler
whose output evaluates the exact entire coefficient sequence. -/
theorem exists_entire_compiler {f : Code → ℕ → Bool} (hf : Computable₂ f) :
    ∃ compile : Code → Code, Computable compile ∧
      ∀ c, CoefficientComputes (compile c) (CertificateCode.coefficientValue (f c)) ∧
        EntireCoefficients (CertificateCode.coefficientValue (f c)) := by
  obtain ⟨compile,hc,he⟩ := exists_typed_compiler (CertificateCode.coefficientCode_computable hf)
  refine ⟨compile,hc,fun c => ⟨?_,entire_prescription (f c)⟩⟩
  exact ⟨CertificateCode.coefficientCode (f c),he c,fun _ => rfl⟩

theorem restrict_entire_promise {Q P : (ℕ → ℚ) → Prop} (h : UnderEntirePromise Q P)
    {f : Code → ℕ → Bool} (hf : Computable₂ f)
    (hQ : ∀ c, Q (CertificateCode.coefficientValue (f c))) :
    REPred (fun c => P (CertificateCode.coefficientValue (f c))) := by
  obtain ⟨compile,hc,he⟩ := exists_entire_compiler hf
  obtain ⟨R,hR,hP⟩ := h
  have hr : REPred (fun c => R (compile c)) := Partrec.comp hR hc
  exact hr.of_eq fun c => hP _ _ (he c).1 (he c).2 (hQ c)

variable (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]

/-- Any additional promise enjoyed by all constructed prescriptions still
leaves convergence and nonconvergence nonsemidecidable. -/
theorem entire_convergence_no_semidecision_of_prescription
    {Q : (ℕ → ℚ) → Prop} (hQ : ∀ x, Q (CertificateCode.coefficientValue x)) :
    (¬ UnderEntirePromise Q (Effective.Convergent F)) ∧
      ¬ UnderEntirePromise Q (fun a => ¬ Effective.Convergent F a) := by
  constructor
  · intro h
    have hr := restrict_entire_promise h
      (machineSwitch_primrec full_primrec oscillating_primrec).to_comp (fun _ => hQ _)
    exact ComputablePred.halting_problem_not_re 0 (hr.of_eq fun c =>
      (CertificateCode.convergence_iff F _).trans (convergence_switch_code c).2)
  · intro h
    have hr := restrict_entire_promise h
      (machineSwitch_primrec oscillating_primrec full_primrec).to_comp (fun _ => hQ _)
    exact ComputablePred.halting_problem_not_re 0 (hr.of_eq fun c =>
      not_congr ((CertificateCode.convergence_iff F _).trans (convergence_switch_code c).1))

/-- Any promise enjoyed by the convergent prescriptions leaves the
other-frequency endpoint property and its complement nonsemidecidable. -/
theorem entire_endpoint_no_semidecision_of_prescription
    {Q : (ℕ → ℚ) → Prop}
    (hQ : ∀ x, Converges x → Q (CertificateCode.coefficientValue x)) :
    (¬ UnderEntirePromise Q (Effective.OtherEndpoint F)) ∧
      ¬ UnderEntirePromise Q (fun a => ¬ Effective.OtherEndpoint F a) := by
  constructor
  · intro h
    have hr := restrict_entire_promise h
      (machineSwitch_primrec full_primrec half_primrec).to_comp
      (fun c => hQ _ (endpoint_switch_code c).2.1)
    exact ComputablePred.halting_problem_not_re 0 (hr.of_eq fun c =>
      (CertificateCode.otherEndpoint_iff F _).trans (endpoint_switch_code c).2.2.2)
  · intro h
    have hr := restrict_entire_promise h
      (machineSwitch_primrec half_primrec full_primrec).to_comp
      (fun c => hQ _ (endpoint_switch_code c).1)
    exact ComputablePred.halting_problem_not_re 0 (hr.of_eq fun c =>
      not_congr ((CertificateCode.otherEndpoint_iff F _).trans (endpoint_switch_code c).2.2.1))

/-- Neither convergence nor nonconvergence of the Galois-frequency triple
is semidecidable from a total coefficient program, even with the entire
and nonzero-coefficient promises. This holds over every fixed number field. -/
theorem entire_convergence_no_semidecision :
    (¬ UnderEntirePromise (fun _ => True) (Effective.Convergent F)) ∧
      ¬ UnderEntirePromise (fun _ => True) (fun a => ¬ Effective.Convergent F a) :=
  entire_convergence_no_semidecision_of_prescription F (fun _ => trivial)

/-- Under the additional promise that the triple converges, neither the
other-frequency endpoint property nor its complement is semidecidable. -/
theorem entire_endpoint_no_semidecision :
    (¬ UnderEntirePromise (Effective.Convergent F) (Effective.OtherEndpoint F)) ∧
      ¬ UnderEntirePromise (Effective.Convergent F) (fun a => ¬ Effective.OtherEndpoint F a) :=
  entire_endpoint_no_semidecision_of_prescription F
    (fun x hx => (CertificateCode.convergence_iff F x).mpr hx)

/-- The convergence impossibilities remain true for positive rational
coefficient programs defining entire functions of order zero. -/
theorem positive_order_zero_convergence_no_semidecision :
    (¬ UnderEntirePromise PositiveOrderZero (Effective.Convergent F)) ∧
      ¬ UnderEntirePromise PositiveOrderZero (fun a => ¬ Effective.Convergent F a) :=
  entire_convergence_no_semidecision_of_prescription F positiveOrderZero_prescription

/-- The endpoint impossibilities retain both the positive order-zero
promise and the promise that the Galois-frequency triple converges. -/
theorem positive_order_zero_endpoint_no_semidecision :
    (¬ UnderEntirePromise (fun a => PositiveOrderZero a ∧ Effective.Convergent F a)
      (Effective.OtherEndpoint F)) ∧
    ¬ UnderEntirePromise (fun a => PositiveOrderZero a ∧ Effective.Convergent F a)
      (fun a => ¬ Effective.OtherEndpoint F a) :=
  entire_endpoint_no_semidecision_of_prescription F
    (fun x hx => ⟨positiveOrderZero_prescription x, (CertificateCode.convergence_iff F x).mpr hx⟩)

/-- Every limit-computable number in the unit interval is attained by
an actual total program for nonzero rational entire coefficients. -/
theorem limitComputable_entire_attainable {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : LimitComputable t) :
    ∃ c : Code, ∃ a : ℕ → ℚ, CoefficientComputes c a ∧ EntireCoefficients a ∧ PositiveOrderZero a ∧
      Tendsto (frequencies a F) atTop (𝓝 (t,0,1-t)) := by
  obtain ⟨x,hx,hlim⟩ := h.exists_density ht
  obtain ⟨q,hq,hg⟩ := CertificateCode.exists_computable_prescription x hx
  obtain ⟨c,hc⟩ := (computable_iff_code q).mp hq
  refine ⟨c,fun n => rationalValue (q n),⟨q,hc,fun _ => rfl⟩,
    ⟨fun n => (hg.pos n).ne',hg.analytic.1⟩,⟨hg.pos,hg.analytic.2.2.2.2.1⟩,?_⟩
  exact hg.frequency_limit F hlim

/-- Computable interval data are realized by a total coefficient program
whose complete triple cluster set is the prescribed interval. -/
theorem limitComputable_entire_interval {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (hca : LimitComputable a) (hcb : LimitComputable b) :
    ∃ c : Code, ∃ q : ℕ → ℚ, CoefficientComputes c q ∧ EntireCoefficients q ∧ PositiveOrderZero q ∧
      ∀ z : ℝ × ℝ × ℝ, MapClusterPt z atTop (frequencies q F) ↔
        ∃ t ∈ Set.Icc a b, z=(t,0,1-t) := by
  obtain ⟨x,hx,hlim⟩ := exists_computable_cluster_interval ha hab hb hca hcb
  obtain ⟨q,hq,hg⟩ := CertificateCode.exists_computable_prescription x hx
  obtain ⟨c,hc⟩ := (computable_iff_code q).mp hq
  refine ⟨c,fun n => rationalValue (q n),⟨q,hc,fun _ => rfl⟩,
    ⟨fun n => (hg.pos n).ne',hg.analytic.1⟩,⟨hg.pos,hg.analytic.2.2.2.2.1⟩,?_⟩
  intro z
  rw [frequencies, (hg.prescribed F).cluster_iff]
  simp only [hlim]

end TaylorGalois.Frequency.Programs

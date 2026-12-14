import TaylorGalois.ComputableBoundedEntire
import TaylorGalois.ComputablePositiveBounds
import TaylorGalois.EffectiveProgramConverse

/-!
# Actual coefficient programs with arbitrary effective positive bounds

The full analytic and simultaneous Galois prescription now has standard
program indices for arbitrary certified computable real bound streams.
The approximation and coefficient algorithms operate on rational codes;
real quantities enter only through their approximation guarantees.
-/

namespace TaylorGalois.Frequency.Programs.EffectiveBounds
open Prescription Prescription.Specialization Filter Topology Nat.Partrec

/-- Coefficients produced by the bound-parameterized certificate search. -/
def coefficientCode (q : ℕ → ℕ → RationalCode) (h : PositiveBounds.Valid q)
    (x : ℕ → Bool) : ℕ → RationalCode :=
  BoundedCertificateCode.coefficientCode (PositiveBounds.boundInput q h) x

theorem coefficientCode_computable {α : Type*} [Primcodable α]
    {q : α → ℕ → ℕ → RationalCode} {x : α → ℕ → Bool}
    (hq : Computable (fun p : α × (ℕ × ℕ) => q p.1 p.2.1 p.2.2))
    (hx : Computable₂ x) (h : ∀ a, PositiveBounds.Valid (q a)) :
    Computable₂ (fun a n => coefficientCode (q a) (h a) (x a) n) :=
  BoundedCertificateCode.coefficientCode_computable
    (b := fun a => PositiveBounds.boundInput (q a) (h a)) (x := x) hx
    (PositiveBounds.lowerCode_computable hq h)

/-- Every prescribed bound survives the genuinely computable construction. -/
theorem galoisRealization {ε : ℕ → ℝ} (q : ℕ → ℕ → RationalCode)
    (hq : ∀ n, 2≤n → ∀ k, |(rationalValue (q n k):ℝ)-ε n|≤((2:ℝ)^k)⁻¹)
    (he : ∀ n, 2≤n → 0<ε n) (x : ℕ → Bool) :
    GaloisRealization (Frequency.labels x) ε
      (fun n => rationalValue (coefficientCode q ⟨ε,hq,he⟩ x n)) :=
  BoundedCertificateCode.galoisRealization (PositiveBounds.boundInput q ⟨ε,hq,he⟩) x
    (PositiveBounds.lowerCode_lt q hq he)

/-- Standard program indices for the complete prescription with arbitrary
positive real bounds supplied by a computable dyadic approximation. -/
theorem exists_coefficient_program {ε : ℕ → ℝ} (q : ℕ → ℕ → RationalCode)
    (hcq : Computable₂ q)
    (hq : ∀ n, 2≤n → ∀ k, |(rationalValue (q n k):ℝ)-ε n|≤((2:ℝ)^k)⁻¹)
    (he : ∀ n, 2≤n → 0<ε n) (x : ℕ → Bool) (hx : Computable x) :
    ∃ c : Code, ∃ a : ℕ → ℚ, CoefficientComputes c a ∧
      GaloisRealization (Frequency.labels x) ε a := by
  let a := coefficientCode q ⟨ε,hq,he⟩ x
  have ha : Computable a := by
    have hh := coefficientCode_computable
      (q := fun _ : Unit => q) (x := fun _ : Unit => x)
      (Computable.comp (f := fun p : ℕ × ℕ => q p.1 p.2)
        (g := fun p : Unit × (ℕ × ℕ) => p.2) hcq Computable.snd)
      (hx.comp Computable.snd) (fun _ => ⟨ε,hq,he⟩)
    exact hh.comp (Computable.const ()) Computable.id
  obtain ⟨c,hc⟩ := (computable_iff_code a).mp ha
  exact ⟨c,fun n => rationalValue (a n),⟨a,hc,fun _ => rfl⟩,
    galoisRealization q hq he x⟩

/-- Uniform compilation in the input machine parameter, including the
bound approximation. No coefficient compiler is assumed. -/
theorem exists_uniform_compiler
    {q : Code → ℕ → ℕ → RationalCode} {x : Code → ℕ → Bool}
    (hq : Computable (fun p : Code × (ℕ × ℕ) => q p.1 p.2.1 p.2.2))
    (hx : Computable₂ x) (h : ∀ c, PositiveBounds.Valid (q c)) :
    ∃ compile : Code → Code, Computable compile ∧
      ∀ c, CoefficientComputes (compile c)
        (fun n => rationalValue (coefficientCode (q c) (h c) (x c) n)) := by
  obtain ⟨compile,hc,he⟩ := exists_typed_compiler (coefficientCode_computable hq hx h)
  exact ⟨compile,hc,fun c => ⟨_,he c,fun _ => rfl⟩⟩

/-- Every limit-computable frequency can be attained below any positive
effectively supplied real bound stream, with actual coefficient indices. -/
theorem limitComputable_entire_attainable_with_bounds
    (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]
    {ε : ℕ → ℝ} (q : ℕ → ℕ → RationalCode) (hcq : Computable₂ q)
    (hq : ∀ n, 2≤n → ∀ k, |(rationalValue (q n k):ℝ)-ε n|≤((2:ℝ)^k)⁻¹)
    (he : ∀ n, 2≤n → 0<ε n)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (h : LimitComputable t) :
    ∃ c : Code, ∃ a : ℕ → ℚ, CoefficientComputes c a ∧ EntireCoefficients a ∧
      PositiveOrderZero a ∧ (∀ n, 2≤n → (a n:ℝ)<ε n) ∧
      Tendsto (frequencies a F) atTop (𝓝 (t,0,1-t)) := by
  obtain ⟨x,hx,hlim⟩ := h.exists_density ht
  obtain ⟨c,a,hc,hg⟩ := exists_coefficient_program q hcq hq he x hx
  exact ⟨c,a,hc,⟨fun n => (hg.pos n).ne',hg.analytic.1⟩,
    ⟨hg.pos,hg.analytic.2.2.2.2.1⟩,fun n hn => (hg.bounds n hn).1,
    hg.frequency_limit F hlim⟩

/-- The complete interval of frequency cluster points is attained with
the same arbitrary effective positive bounds. -/
theorem limitComputable_entire_interval_with_bounds
    (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]
    {ε : ℕ → ℝ} (q : ℕ → ℕ → RationalCode) (hcq : Computable₂ q)
    (hq : ∀ n, 2≤n → ∀ k, |(rationalValue (q n k):ℝ)-ε n|≤((2:ℝ)^k)⁻¹)
    (he : ∀ n, 2≤n → 0<ε n)
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (hca : LimitComputable a) (hcb : LimitComputable b) :
    ∃ c : Code, ∃ r : ℕ → ℚ, CoefficientComputes c r ∧ EntireCoefficients r ∧
      PositiveOrderZero r ∧ (∀ n, 2≤n → (r n:ℝ)<ε n) ∧
      ∀ z : ℝ × ℝ × ℝ, MapClusterPt z atTop (frequencies r F) ↔
        ∃ t∈Set.Icc a b, z=(t,0,1-t) := by
  obtain ⟨x,hx,hlim⟩ := exists_computable_cluster_interval ha hab hb hca hcb
  obtain ⟨c,r,hc,hg⟩ := exists_coefficient_program q hcq hq he x hx
  refine ⟨c,r,hc,⟨fun n => (hg.pos n).ne',hg.analytic.1⟩,
    ⟨hg.pos,hg.analytic.2.2.2.2.1⟩,fun n hn => (hg.bounds n hn).1,?_⟩
  intro z
  rw [frequencies,(hg.prescribed F).cluster_iff]
  simp only [hlim]

/-- The exact attainable-value equivalence remains valid under arbitrary
positive effective bounds. A single coefficient program realizes the
limiting frequency simultaneously over every fixed number field. -/
theorem limitComputable_iff_entire_attainable_with_bounds
    {ε : ℕ → ℝ} (q : ℕ → ℕ → RationalCode) (hcq : Computable₂ q)
    (hq : ∀ n, 2≤n → ∀ k, |(rationalValue (q n k):ℝ)-ε n|≤((2:ℝ)^k)⁻¹)
    (he : ∀ n, 2≤n → 0<ε n)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    LimitComputable t ↔
      ∃ c : Code, ∃ a : ℕ → ℚ, CoefficientComputes c a ∧ EntireCoefficients a ∧
        PositiveOrderZero a ∧ (∀ n, 2≤n → (a n:ℝ)<ε n) ∧
        ∀ (F : IntermediateField ℚ Qbar) (_ : FiniteDimensional ℚ F),
          Tendsto (frequencies a F) atTop (𝓝 (t,0,1-t)) := by
  constructor
  · intro h
    obtain ⟨x,hx,hlim⟩ := h.exists_density ht
    obtain ⟨c,a,hc,hg⟩ := exists_coefficient_program q hcq hq he x hx
    refine ⟨c,a,hc,⟨fun n => (hg.pos n).ne',hg.analytic.1⟩,
      ⟨hg.pos,hg.analytic.2.2.2.2.1⟩,fun n hn => (hg.bounds n hn).1,?_⟩
    intro F hF
    letI := hF
    exact hg.frequency_limit F hlim
  · rintro ⟨c,a,hc,_,_,_,hlim⟩
    exact RationalGalois.coefficient_program_symmetric_limitComputable hc
      (hlim ⊥ inferInstance).fst_nhds

end TaylorGalois.Frequency.Programs.EffectiveBounds

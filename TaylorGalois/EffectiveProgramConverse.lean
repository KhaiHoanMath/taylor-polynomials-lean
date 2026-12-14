import TaylorGalois.ComputableGaloisDecision
import TaylorGalois.EffectiveProgramCoefficients

/-!
# The attainable-frequency converse over the rationals

For every total rational coefficient program, the full-symmetric indicator
of its finite Taylor sections is computable by the verified two-sided
certificate search. Every existing symmetric frequency is consequently
limit-computable. Together with the existing entire prescription this
proves the full attainable-value equivalence over the rationals.
-/

namespace TaylorGalois.Frequency.Programs
open Polynomial Prescription Prescription.Specialization Filter Topology Nat.Partrec

namespace RationalGalois

def prefixCode (q : ℕ → RationalCode) (n : ℕ) : PolynomialCode :=
  Nat.rec [] (fun j p => p++[q j]) n

theorem prefixCode_eq (q : ℕ → RationalCode) (n : ℕ) : prefixCode q n=PolynomialCode.tabulate n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change prefixCode q n++[q n]=PolynomialCode.tabulate (n+1) q
    rw [ih]
    simp [PolynomialCode.tabulate,List.range_succ]

theorem prefixCode_computable {q : ℕ → RationalCode} (hq : Computable q) : Computable (prefixCode q) := by
  have hs : Computable (fun p : ℕ × PolynomialCode => p.2++[q p.1]) :=
    Primrec.list_append.to_comp.comp Computable.snd
      (Primrec.list_cons.to_comp.comp (hq.comp Computable.fst) (Computable.const []))
  exact Computable.nat_rec Computable.id (Computable.const []) (hs.comp Computable.snd).to₂

theorem prefixCode_value (q : ℕ → RationalCode) (n : ℕ) :
    PolynomialCode.value (prefixCode q (n+1))=trunc (fun n => rationalValue (q n)) n := by
  ext i
  rw [prefixCode_eq,PolynomialCode.coeff_value,PolynomialCode.coeff_tabulate,trunc,coeff_segment]
  simp only [Nat.zero_add]
  split_ifs with h h' <;> simp_all [RationalCode.value_zero]

def symmetricLabels (q : ℕ → RationalCode) (n : ℕ) : Bool :=
  GaloisCode.symmetricTest (prefixCode q (n+1))

theorem symmetricLabels_computable {q : ℕ → RationalCode} (hq : Computable q) :
    Computable (symmetricLabels q) :=
  GaloisCode.symmetricTest_computable.comp ((prefixCode_computable hq).comp Primrec.succ.to_comp)

theorem groupOver_bot (P : ℚ[X]) :
    groupOver ⊥ P=(Gal.galActionHom P Qbar).range := by
  rw [groupOver,IntermediateField.fixingSubgroup_bot,← MonoidHom.range_eq_map]
  ext σ
  constructor
  · rintro ⟨φ,rfl⟩
    exact ⟨Gal.restrict P Qbar φ,rfl⟩
  · rintro ⟨τ,rfl⟩
    obtain ⟨φ,rfl⟩ := Gal.restrict_surjective P Qbar τ
    exact ⟨φ,rfl⟩

theorem symmetricLabels_iff (q : ℕ → RationalCode) (n : ℕ) :
    symmetricLabels q n=true ↔ n∈symmetricAt (fun n => rationalValue (q n)) ⊥ := by
  rw [symmetricLabels,GaloisCode.symmetricTest_iff,prefixCode_value]
  simp only [GaloisModel.Symmetric,symmetricAt,Set.mem_ofPred_eq,groupOver_bot]

theorem freq_labels (q : ℕ → RationalCode) :
    freq (labels (symmetricLabels q))=freq (symmetricAt (fun n => rationalValue (q n)) ⊥) := by
  have he : labels (symmetricLabels q)=symmetricAt (fun n => rationalValue (q n)) ⊥ ∩ Set.Ici 3 := by
    ext n
    simp only [labels,Set.mem_ofPred_eq,symmetricLabels_iff,Set.mem_inter_iff,Set.mem_Ici,and_comm]
  rw [he,freq,freq,Set.inter_assoc,Set.inter_self]

/-- Any existing rational full-symmetric frequency of a computable
coefficient sequence is limit-computable. No analytic hypothesis is needed. -/
theorem symmetric_frequency_limitComputable {q : ℕ → RationalCode} (hq : Computable q)
    {t : ℝ}
    (hlim : Tendsto (freq (symmetricAt (fun n => rationalValue (q n)) ⊥)) atTop (𝓝 t)) :
    LimitComputable t := by
  apply density_limitComputable (symmetricLabels_computable hq)
  rwa [freq_labels]

/-- The converse for ordinary total coefficient-program indices. -/
theorem coefficient_program_symmetric_limitComputable {c : Code} {a : ℕ → ℚ}
    (hc : CoefficientComputes c a) {t : ℝ}
    (hlim : Tendsto (freq (symmetricAt a ⊥)) atTop (𝓝 t)) : LimitComputable t := by
  obtain ⟨q,hc,ha⟩ := hc
  have hq : Computable q := (computable_iff_code q).mpr ⟨c,hc⟩
  apply symmetric_frequency_limitComputable hq
  simpa only [ha] using hlim

/-- Exact attainable-value equivalence over the rational base field,
using actual total rational coefficient programs with the positive,
entire, order-zero promise. -/
theorem limitComputable_iff_entire_attainable {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    LimitComputable t ↔
      ∃ c : Code, ∃ a : ℕ → ℚ, CoefficientComputes c a ∧ EntireCoefficients a ∧
        PositiveOrderZero a ∧ Tendsto (frequencies a ⊥) atTop (𝓝 (t,0,1-t)) := by
  constructor
  · exact limitComputable_entire_attainable ⊥ ht
  · rintro ⟨c,a,hc,_,_,hlim⟩
    exact coefficient_program_symmetric_limitComputable hc hlim.fst_nhds

end RationalGalois
end TaylorGalois.Frequency.Programs

import TaylorGalois.EffectiveProgramLabelsAll
import TaylorGalois.EffectiveProgramPrefix

/-!
# A uniform compiler from coefficient indices to all Galois labels

The compiler reads and decodes the finite coefficient prefix, then runs
the total verified rational Galois classifier. Its target may be partial
on invalid inputs, but is proved total on every valid total coefficient
program. No totality oracle is used by the compiler.
-/

namespace TaylorGalois.Frequency.Programs.RationalGalois
open Nat.Partrec Encodable Denumerable CertificateSearch
open Polynomial Prescription Prescription.Specialization

def labelsPartial (c : Code) (n : ℕ) : Part (Bool × Bool × Bool) :=
  (prefixPartial c (n+1)).map GaloisOrderCode.labels

theorem labelsPartial_partrec : Partrec₂ labelsPartial :=
  (prefixPartial_partrec.comp Computable.fst
    (Primrec.succ.to_comp.comp Computable.snd)).map
      (GaloisOrderCode.labels_computable.comp Computable.snd).to₂

theorem labelsPartial_eq {c : Code} {q : ℕ → RationalCode}
    (hc : ∀ n, c.eval n=Part.some (encode (q n))) (n : ℕ) :
    labelsPartial c n=Part.some (GaloisOrderCode.labels (prefixCode q (n+1))) := by
  rw [labelsPartial,prefixPartial_eq hc,Part.map_some]

/-- A single computable transformation of coefficient-program indices
returns all three exact rational Taylor labels at each degree. -/
theorem exists_galois_label_compiler :
    ∃ compile : Code → Code, Computable compile ∧
      ∀ (c : Code) (a : ℕ → ℚ), CoefficientComputes c a → ∀ n,
        ∃ l : Bool × Bool × Bool,
          (compile c).eval n=Part.some (encode l) ∧
          (l.1=true ↔ n∈symmetricAt a ⊥) ∧
          (l.2.1=true ↔ n∈alternatingAt a ⊥) ∧
          (l.2.2=true ↔ n∈otherAt a ⊥) := by
  obtain ⟨compile,hc,he⟩ := exists_partial_typed_compiler labelsPartial_partrec
  refine ⟨compile,hc,?_⟩
  intro c a ha n
  obtain ⟨q,hq,hval⟩ := ha
  refine ⟨GaloisOrderCode.labels (prefixCode q (n+1)),?_,?_,?_,?_⟩
  · rw [he,labelsPartial_eq hq,Part.map_some]
  · change symmetricLabels q n=true ↔ n∈symmetricAt a ⊥
    simpa only [hval] using symmetricLabels_iff q n
  · change alternatingLabels q n=true ↔ n∈alternatingAt a ⊥
    simpa only [hval] using alternatingLabels_iff q n
  · change otherLabels q n=true ↔ n∈otherAt a ⊥
    simpa only [hval] using otherLabels_iff q n

end TaylorGalois.Frequency.Programs.RationalGalois

import TaylorGalois.ComputableGaloisClassification
import TaylorGalois.EffectiveProgramConverse

/-!
# All rational Taylor Galois labels from coefficient programs

The exact symmetric, alternating and other indicators are computable from
any total rational coefficient program. Thus each existing component of
its Galois-frequency triple is limit-computable. The decision statements
use the actual root set; a nonzero nth coefficient makes the nth section
have degree n, as required by the manuscript's convention.
-/

namespace TaylorGalois.Frequency.Programs.RationalGalois
open Polynomial Prescription Prescription.Specialization Filter Topology Nat.Partrec

def alternatingLabels (q : ℕ → RationalCode) (n : ℕ) : Bool :=
  GaloisOrderCode.alternatingTest (prefixCode q (n+1))

def otherLabels (q : ℕ → RationalCode) (n : ℕ) : Bool :=
  GaloisOrderCode.otherTest (prefixCode q (n+1))

theorem alternatingLabels_computable {q : ℕ → RationalCode} (hq : Computable q) :
    Computable (alternatingLabels q) :=
  GaloisOrderCode.alternatingTest_computable.comp ((prefixCode_computable hq).comp Primrec.succ.to_comp)

theorem otherLabels_computable {q : ℕ → RationalCode} (hq : Computable q) :
    Computable (otherLabels q) :=
  GaloisOrderCode.otherTest_computable.comp ((prefixCode_computable hq).comp Primrec.succ.to_comp)

theorem alternatingLabels_iff (q : ℕ → RationalCode) (n : ℕ) :
    alternatingLabels q n=true ↔ n∈alternatingAt (fun n => rationalValue (q n)) ⊥ := by
  rw [alternatingLabels,GaloisOrderCode.alternatingTest_iff,prefixCode_value]
  simp only [GaloisModel.Alternating,alternatingAt,Set.mem_ofPred_eq,groupOver_bot]

theorem otherLabels_iff (q : ℕ → RationalCode) (n : ℕ) :
    otherLabels q n=true ↔ n∈otherAt (fun n => rationalValue (q n)) ⊥ := by
  rw [otherLabels,GaloisOrderCode.otherTest_iff,prefixCode_value]
  simp only [GaloisModel.Symmetric,GaloisModel.Alternating,otherAt,symmetricAt,alternatingAt,
    Set.mem_compl_iff,Set.mem_union,Set.mem_ofPred_eq,groupOver_bot]

theorem section_degree {q : ℕ → RationalCode} {n : ℕ}
    (hn : rationalValue (q n)≠0) :
    (PolynomialCode.value (prefixCode q (n+1))).natDegree=n := by
  rw [prefixCode_value]
  exact degree_segment (by simpa using hn)

/-- Total Boolean programs compute all three labels of every section. -/
theorem coefficient_program_all_labels {c : Code} {a : ℕ → ℚ}
    (hc : CoefficientComputes c a) :
    ∃ (s t o : ℕ → Bool), Computable s ∧ Computable t ∧ Computable o ∧
      (∀ n, s n=true ↔ n∈symmetricAt a ⊥) ∧
      (∀ n, t n=true ↔ n∈alternatingAt a ⊥) ∧
      (∀ n, o n=true ↔ n∈otherAt a ⊥) := by
  obtain ⟨q,hc,ha⟩ := hc
  have hq : Computable q := (computable_iff_code q).mpr ⟨c,hc⟩
  refine ⟨symmetricLabels q,alternatingLabels q,otherLabels q,
    symmetricLabels_computable hq,alternatingLabels_computable hq,otherLabels_computable hq,?_,?_,?_⟩
  · intro n;simpa only [ha] using symmetricLabels_iff q n
  · intro n;simpa only [ha] using alternatingLabels_iff q n
  · intro n;simpa only [ha] using otherLabels_iff q n

private theorem freq_labels_of_iff (x : ℕ → Bool) (S : Set ℕ)
    (h : ∀ n, x n=true ↔ n∈S) : freq (labels x)=freq S := by
  have he : labels x=S ∩ Set.Ici 3 := by
    ext n
    simp only [labels,Set.mem_ofPred_eq,h,Set.mem_inter_iff,Set.mem_Ici,and_comm]
  rw [he,freq,freq,Set.inter_assoc,Set.inter_self]

/-- Every existing component of the rational Galois-frequency triple is
limit-computable, directly from an ordinary coefficient-program index. -/
theorem coefficient_program_frequency_limits_computable {c : Code} {a : ℕ → ℚ}
    (hc : CoefficientComputes c a) {s t o : ℝ}
    (hlim : Tendsto (frequencies a ⊥) atTop (𝓝 (s,t,o))) :
    LimitComputable s ∧ LimitComputable t ∧ LimitComputable o := by
  obtain ⟨x,y,z,hx,hy,hz,hxs,hya,hzo⟩ := coefficient_program_all_labels hc
  refine ⟨density_limitComputable hx ?_,density_limitComputable hy ?_,density_limitComputable hz ?_⟩
  · rw [freq_labels_of_iff x (symmetricAt a ⊥) hxs]
    exact hlim.fst_nhds
  · rw [freq_labels_of_iff y (alternatingAt a ⊥) hya]
    exact hlim.snd_nhds.fst_nhds
  · rw [freq_labels_of_iff z (otherAt a ⊥) hzo]
    exact hlim.snd_nhds.snd_nhds

end TaylorGalois.Frequency.Programs.RationalGalois

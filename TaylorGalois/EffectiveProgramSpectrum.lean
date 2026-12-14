import TaylorGalois.EffectiveProgramConverse
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Exact computable-set spectra for rational Taylor frequencies

Every rational coefficient program has a computable full-symmetric label
set. Conversely, every computable set can be realized by a positive entire
series of order zero, preserving all frequency cluster points and both
lower and upper densities. This compares the two classes directly and
needs no external arithmetical-hierarchy characterization of density pairs.
-/

namespace TaylorGalois.Frequency.Programs.RationalGalois
open Polynomial Prescription Prescription.Specialization Filter Topology Nat.Partrec

/-- Exact extraction of the computable symmetric set from any total
rational coefficient program. No entire-series promise is needed. -/
theorem coefficient_program_computable_symmetric_set {c : Code} {a : ℕ → ℚ}
    (hc : CoefficientComputes c a) :
    ∃ x : ℕ → Bool, Computable x ∧ freq (labels x)=freq (symmetricAt a ⊥) := by
  obtain ⟨q,hc,ha⟩ := hc
  have hq : Computable q := (computable_iff_code q).mpr ⟨c,hc⟩
  exact ⟨symmetricLabels q,symmetricLabels_computable hq,by simpa only [ha] using freq_labels q⟩

/-- Every computable-set frequency cluster set is attained by an actual
program for a positive entire series of order zero. -/
theorem computable_set_entire_cluster (x : ℕ → Bool) (hx : Computable x) :
    ∃ c : Code, ∃ a : ℕ → ℚ, CoefficientComputes c a ∧ EntireCoefficients a ∧
      PositiveOrderZero a ∧ ∀ t : ℝ,
        MapClusterPt t atTop (freq (symmetricAt a ⊥)) ↔
          MapClusterPt t atTop (freq (labels x)) := by
  obtain ⟨q,hq,hg⟩ := CertificateCode.exists_computable_prescription x hx
  obtain ⟨c,hc⟩ := (computable_iff_code q).mp hq
  refine ⟨c,fun n => rationalValue (q n),⟨q,hc,fun _ => rfl⟩,
    ⟨fun n => (hg.pos n).ne',hg.analytic.1⟩,⟨hg.pos,hg.analytic.2.2.2.2.1⟩,?_⟩
  intro t
  exact cluster_iff_of_error
    (tendsto_freq_sub_of_eventuallyEq ((hg.prescribed ⊥).mono fun _ hn => hn.1))

/-- The attainable scalar cluster sets coincide exactly, including
nonconvergent streams and endpoint data of arbitrary complexity. -/
theorem computable_cluster_iff_entire_symmetric_cluster (C : Set ℝ) :
    (∃ x : ℕ → Bool, Computable x ∧
      ∀ t : ℝ, MapClusterPt t atTop (freq (labels x)) ↔ t∈C) ↔
    (∃ c : Code, ∃ a : ℕ → ℚ, CoefficientComputes c a ∧ EntireCoefficients a ∧
      PositiveOrderZero a ∧
      ∀ t : ℝ, MapClusterPt t atTop (freq (symmetricAt a ⊥)) ↔ t∈C) := by
  constructor
  · rintro ⟨x,hx,hC⟩
    obtain ⟨c,a,hc,he,hp,hcl⟩ := computable_set_entire_cluster x hx
    exact ⟨c,a,hc,he,hp,fun t => (hcl t).trans (hC t)⟩
  · rintro ⟨c,a,hc,_,_,hC⟩
    obtain ⟨x,hx,he⟩ := coefficient_program_computable_symmetric_set hc
    exact ⟨x,hx,fun t => by simpa only [he] using hC t⟩

private theorem frequency_bounds (S : Set ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (freq S) ∧ IsBoundedUnder (· ≤ ·) atTop (freq S) :=
  ⟨isBoundedUnder_of ⟨0,fun N => (proportion_mem (S ∩ Set.Ici 3) N).1⟩,
   isBoundedUnder_of ⟨1,fun N => (proportion_mem (S ∩ Set.Ici 3) N).2⟩⟩

/-- Equality of cluster sets preserves both frequency endpoints. -/
theorem frequency_extrema_eq_of_cluster {S T : Set ℕ}
    (h : ∀ t : ℝ, MapClusterPt t atTop (freq S) ↔ MapClusterPt t atTop (freq T)) :
    liminf (freq S) atTop=liminf (freq T) atTop ∧
      limsup (freq S) atTop=limsup (freq T) atTop := by
  obtain ⟨hSl,hSu⟩ := frequency_bounds S
  obtain ⟨hTl,hTu⟩ := frequency_bounds T
  have hSi : MapClusterPt (liminf (freq S) atTop) atTop (freq S) :=
    MapClusterPt.liminf hSu.isCoboundedUnder_ge hSl
  have hTi : MapClusterPt (liminf (freq T) atTop) atTop (freq T) :=
    MapClusterPt.liminf hTu.isCoboundedUnder_ge hTl
  have hSs : MapClusterPt (limsup (freq S) atTop) atTop (freq S) :=
    MapClusterPt.limsup hSl.isCoboundedUnder_le hSu
  have hTs : MapClusterPt (limsup (freq T) atTop) atTop (freq T) :=
    MapClusterPt.limsup hTl.isCoboundedUnder_le hTu
  exact ⟨le_antisymm (((h _).mpr hTi).liminf_le hSl) (((h _).mp hSi).liminf_le hTl),
    le_antisymm (((h _).mp hSs).le_limsup hTu) (((h _).mpr hTs).le_limsup hSu)⟩

/-- Exact equality of the attainable lower/upper-density pairs for
computable sets and positive entire rational coefficient programs. -/
theorem computable_density_extrema_iff_entire_symmetric_extrema (l u : ℝ) :
    (∃ x : ℕ → Bool, Computable x ∧
      liminf (freq (labels x)) atTop=l ∧ limsup (freq (labels x)) atTop=u) ↔
    (∃ c : Code, ∃ a : ℕ → ℚ, CoefficientComputes c a ∧ EntireCoefficients a ∧
      PositiveOrderZero a ∧
      liminf (freq (symmetricAt a ⊥)) atTop=l ∧
      limsup (freq (symmetricAt a ⊥)) atTop=u) := by
  constructor
  · rintro ⟨x,hx,hl,hu⟩
    obtain ⟨c,a,hc,he,hp,hcl⟩ := computable_set_entire_cluster x hx
    obtain ⟨hil,hiu⟩ := frequency_extrema_eq_of_cluster hcl
    exact ⟨c,a,hc,he,hp,hil.trans hl,hiu.trans hu⟩
  · rintro ⟨c,a,hc,_,_,hl,hu⟩
    obtain ⟨x,hx,he⟩ := coefficient_program_computable_symmetric_set hc
    exact ⟨x,hx,by simpa only [he] using hl,by simpa only [he] using hu⟩

end TaylorGalois.Frequency.Programs.RationalGalois

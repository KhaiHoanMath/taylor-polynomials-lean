import TaylorGalois.TailDiscriminantLocalSum

/-! Bounding the local different by an explicit integral witness. -/

noncomputable section
namespace TaylorGalois.Tail
open NumberField UniqueFactorizationMonoid Polynomial
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- A different-ideal element equal to a rational prime times a local unit
bounds the local different exponent by the absolute ramification index. -/
theorem different_count_le_ramification_of_witness {p : ℕ} (hp : p.Prime)
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hpP : (p : 𝓞 K) ∈ P)
    (u : 𝓞 K) (hu : u ∉ P)
    (hw : (p : 𝓞 K)*u ∈ differentIdeal ℤ (𝓞 K)) :
    (normalizedFactors (differentIdeal ℤ (𝓞 K))).count P ≤ P.ramificationIdx ℤ := by
  let : P.IsPrime := hP
  let q : Ideal ℤ := Ideal.span {(p : ℤ)}
  let : P.LiesOver q := ⟨(Places.over_span hp P hpP).symm⟩
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hu0 : u ≠ 0 := by intro h; exact hu (h ▸ P.zero_mem)
  have hsp : (Ideal.span {(p : 𝓞 K)} : Ideal (𝓞 K)) ≠ 0 := by
    simpa only [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot] using hp0
  have hsu : (Ideal.span {u} : Ideal (𝓞 K)) ≠ 0 := by
    simpa only [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot] using hu0
  have hspu : (Ideal.span {(p : 𝓞 K)*u} : Ideal (𝓞 K)) ≠ 0 := by
    simpa only [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot] using mul_ne_zero hp0 hu0
  have hD0 : differentIdeal ℤ (𝓞 K) ≠ 0 := differentIdeal_ne_bot
  have hd : differentIdeal ℤ (𝓞 K) ∣ Ideal.span {(p : 𝓞 K)*u} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hw))
  have hc := Multiset.le_iff_count.mp
    ((dvd_iff_normalizedFactors_le_normalizedFactors hD0 hspu).mp hd) P
  rw [← Ideal.span_singleton_mul_span_singleton,
    normalizedFactors_mul hsp hsu, Multiset.count_add] at hc
  have hzero : (normalizedFactors (Ideal.span {u} : Ideal (𝓞 K))).count P=0 := by
    apply Multiset.count_eq_zero.mpr
    intro h
    exact hu ((Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors h))
      (Ideal.mem_span_singleton_self u))
  rw [hzero, add_zero] at hc
  have hmap : q.map (algebraMap ℤ (𝓞 K))=Ideal.span {(p : 𝓞 K)} := by
    simp [q,Ideal.map_span]
  have hm0 : q.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by rw [hmap]; exact hsp
  rwa [← hmap, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count q P hm0] at hc

/-- The derivative of any integral annihilating polynomial belongs to the
different ideal at an integral primitive generator. -/
theorem aeval_derivative_mem_different_of_root (α : 𝓞 K)
    (hα : Algebra.adjoin ℚ {algebraMap (𝓞 K) K α}=⊤)
    (R : ℤ[X]) (hR : aeval α R=0) :
    aeval α R.derivative ∈ differentIdeal ℤ (𝓞 K) := by
  have hi : IsIntegral ℤ α := IsIntegral.of_finite ℤ α
  obtain ⟨S,hS⟩ := minpoly.isIntegrallyClosed_dvd hi hR
  have hm := aeval_derivative_mem_differentIdeal ℤ ℚ K α hα
  rw [hS,derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
  exact Ideal.mul_mem_right _ _ hm

/-- A prime times a local unit as an annihilating derivative gives the
required local different bound, without a power-integral-basis assumption. -/
theorem different_count_le_ramification_of_derivative {p : ℕ} (hp : p.Prime)
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hpP : (p : 𝓞 K) ∈ P)
    (α : 𝓞 K) (hα : Algebra.adjoin ℚ {algebraMap (𝓞 K) K α}=⊤)
    (R : ℤ[X]) (hR : aeval α R=0)
    (u : 𝓞 K) (hu : u ∉ P) (hder : aeval α R.derivative=(p : 𝓞 K)*u) :
    (normalizedFactors (differentIdeal ℤ (𝓞 K))).count P ≤ P.ramificationIdx ℤ := by
  apply different_count_le_ramification_of_witness hp P hP hpP u hu
  rw [←hder]
  exact aeval_derivative_mem_different_of_root α hα R hR

end TaylorGalois.Tail

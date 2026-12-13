import TaylorGalois.RandomPolynomialEuler

/-!
# Canonical smooth and rough parts of a polynomial

The factors selected by a predicate retain their full multiplicity.  This is
the algebraic decomposition used in the smooth-part argument of
Bary-Soroker, Koukoulopoulos and Kozma, §9.  No probability estimate is an
assumption of this file.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

variable {K : Type*} [Field K]

/-- Product of the normalized prime factors satisfying a predicate, counted
with their multiplicities. -/
def factorPart (S : K[X] → Prop) (f : K[X]) : K[X] :=
  ((normalizedFactors f).filter S).prod

theorem monic_of_mem_normalizedFactors {f P : K[X]}
    (h : P ∈ normalizedFactors f) : P.Monic := by
  by_cases hf : f = 0
  · simp [hf] at h
  · exact ((Polynomial.mem_normalizedFactors_iff hf).mp h).2.1

theorem factorPart_monic (S : K[X] → Prop) (f : K[X]) :
    (factorPart S f).Monic := by
  have h := monic_multiset_prod_of_monic ((normalizedFactors f).filter S) id
    (fun P hP => monic_of_mem_normalizedFactors (Multiset.mem_filter.mp hP).1)
  simpa only [id_eq, Multiset.map_id', factorPart] using h

theorem normalizedFactors_factorPart (S : K[X] → Prop) (f : K[X]) :
    normalizedFactors (factorPart S f) = (normalizedFactors f).filter S := by
  rw [factorPart, normalizedFactors_prod_eq]
  · exact Multiset.map_id' _ |>.symm.trans
      (Multiset.map_congr rfl (fun P hP =>
        (normalize_normalized_factor P (Multiset.mem_filter.mp hP).1).symm)) |>.symm
  · intro P hP
    exact irreducible_of_normalized_factor P (Multiset.mem_filter.mp hP).1

theorem factorPart_mul_complement (S : K[X] → Prop) {f : K[X]} (hf : f.Monic) :
    factorPart S f * factorPart (fun P => ¬ S P) f = f := by
  rw [factorPart, factorPart, ← Multiset.prod_add]
  have hh : (normalizedFactors f).filter S +
      (normalizedFactors f).filter (fun P => ¬ S P) = normalizedFactors f := by
    convert Multiset.filter_add_not S (normalizedFactors f) using 1
  convert (congrArg Multiset.prod hh).trans (monic_prod_normalizedFactors K hf) using 1
  congr

theorem factorPart_dvd (S : K[X] → Prop) {f : K[X]} (hf : f.Monic) :
    factorPart S f ∣ f :=
  ⟨factorPart (fun P => ¬ S P) f, (factorPart_mul_complement S hf).symm⟩

theorem factorPart_mul (S : K[X] → Prop) {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    factorPart S (f*g) = factorPart S f * factorPart S g := by
  simp only [factorPart, normalizedFactors_mul hf hg, Multiset.filter_add,
    Multiset.prod_add]

theorem factorPart_dvd_factorPart (S : K[X] → Prop) {f g : K[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f ∣ g) :
    factorPart S f ∣ factorPart S g := by
  apply Multiset.prod_dvd_prod_of_le
  exact Multiset.filter_le_filter S
    ((dvd_iff_normalizedFactors_le_normalizedFactors hf hg).mp hfg)

theorem factorPart_mono {S T : K[X] → Prop} (hST : ∀ P, S P → T P) (f : K[X]) :
    factorPart S f ∣ factorPart T f := by
  apply Multiset.prod_dvd_prod_of_le
  exact Multiset.monotone_filter_right _ hST

theorem factorPart_eq_self_iff (S : K[X] → Prop) {f : K[X]} (hf : f.Monic) :
    factorPart S f = f ↔ ∀ P ∈ normalizedFactors f, S P := by
  constructor
  · intro he P hP
    have hn := congrArg normalizedFactors he
    rw [normalizedFactors_factorPart] at hn
    rw [← hn] at hP
    exact (Multiset.mem_filter.mp hP).2
  · intro h
    rw [factorPart, Multiset.filter_eq_self.mpr h]
    exact monic_prod_normalizedFactors K hf

theorem factorPart_eq_one_iff (S : K[X] → Prop) (f : K[X]) :
    factorPart S f = 1 ↔ ∀ P ∈ normalizedFactors f, ¬ S P := by
  constructor
  · intro he P hP hS
    have hn := congrArg normalizedFactors he
    rw [normalizedFactors_factorPart, normalizedFactors_one] at hn
    have : P ∈ (normalizedFactors f).filter S := Multiset.mem_filter.mpr ⟨hP,hS⟩
    simp [hn] at this
  · intro h
    simp only [factorPart, Multiset.filter_eq_nil.mpr h, Multiset.prod_zero]

theorem factorPart_idempotent (S : K[X] → Prop) (f : K[X]) :
    factorPart S (factorPart S f) = factorPart S f := by
  apply (factorPart_eq_self_iff S (factorPart_monic S f)).mpr
  intro P hP
  rw [normalizedFactors_factorPart] at hP
  have hh : P ∈ normalizedFactors f ∧ S P := by
    simpa only [Multiset.mem_filter] using hP
  exact hh.2

theorem factorPart_complement_eq_one (S : K[X] → Prop) (f : K[X]) :
    factorPart S (factorPart (fun P => ¬ S P) f) = 1 := by
  apply (factorPart_eq_one_iff S _).mpr
  intro P hP
  rw [normalizedFactors_factorPart] at hP
  have hh : P ∈ normalizedFactors f ∧ ¬ S P := by
    simpa only [Multiset.mem_filter] using hP
  exact hh.2

theorem factorPart_no_prime_dvd (S : K[X] → Prop) {f P : K[X]}
    (hP : P.Monic) (hi : Irreducible P) (hS : S P) :
    ¬ P ∣ factorPart (fun Q => ¬ S Q) f := by
  intro hd
  have hn := (Polynomial.mem_normalizedFactors_iff
    (factorPart_monic (fun Q => ¬ S Q) f).ne_zero).mpr ⟨hi,hP,hd⟩
  rw [normalizedFactors_factorPart] at hn
  have hh : P ∈ normalizedFactors f ∧ ¬ S P := by
    simpa only [Multiset.mem_filter] using hn
  exact hh.2 hS

theorem factorPart_count (S : K[X] → Prop) (f P : K[X]) :
    (normalizedFactors (factorPart S f)).count P =
      if S P then (normalizedFactors f).count P else 0 := by
  rw [normalizedFactors_factorPart, Multiset.count_filter]

theorem factorPart_const_ne_zero (S : K[X] → Prop) (f : K[X])
    (hS : ∀ P, S P → Irreducible P → P.coeff 0 ≠ 0) :
    (factorPart S f).coeff 0 ≠ 0 := by
  rw [factorPart, coeff_zero_multiset_prod]
  apply Multiset.prod_ne_zero
  intro hz
  obtain ⟨P,hP,hzero⟩ := Multiset.mem_map.mp hz
  exact hS P (Multiset.mem_filter.mp hP).2
    (irreducible_of_normalized_factor P (Multiset.mem_filter.mp hP).1) hzero

/-- The selected part of a divisor divides the selected part of the original
polynomial; the complementary part has no selected prime factors. -/
theorem factorPart_divisor_decomposition (S : K[X] → Prop) {f g : K[X]}
    (hf : f.Monic) (hg : g.Monic) (hgf : g ∣ f) :
    ∃ B R : K[X], B.Monic ∧ R.Monic ∧ B * R = g ∧
      B ∣ factorPart S f ∧ factorPart S B = B ∧ factorPart S R = 1 := by
  exact ⟨factorPart S g, factorPart (fun P => ¬ S P) g,
    factorPart_monic S g, factorPart_monic _ g,
    factorPart_mul_complement S hg,
    factorPart_dvd_factorPart S hg.ne_zero hf.ne_zero hgf,
    factorPart_idempotent S g, factorPart_complement_eq_one S g⟩

end TaylorGalois.RandomPolynomial

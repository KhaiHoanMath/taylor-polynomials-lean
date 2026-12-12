import TaylorGalois.Prescription
import TaylorGalois.CentralSign
import TaylorGalois.FrequencyTransfer
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The period-two rational family in §6

An equivariant self-map of the roots of a doubly transitive action on
at least three points must be the identity. This proves the obstruction
without having to assume irreducibility of the sections.
-/

open Polynomial Finset Filter Topology MulAction
open scoped Classical
open TaylorGalois.Prescription

noncomputable section
namespace TaylorGalois.Frequency.Period

/-- Taylor coefficients of (a + bX)/(1 - cX²). -/
def coefficients (a b c : ℚ) (n : ℕ) :=
  if n % 2 = 0 then a * c^(n/2) else b * c^(n/2)

abbrev sectionPoly (a b c : ℚ) := trunc (coefficients a b c)

theorem coefficients_even (a b c : ℚ) (m : ℕ) :
    coefficients a b c (2*m) = a * c^m := by
  unfold coefficients
  rw [if_pos (by omega), show 2*m/2 = m by omega]

theorem coefficients_odd (a b c : ℚ) (m : ℕ) :
    coefficients a b c (2*m+1) = b * c^m := by
  unfold coefficients
  rw [if_neg (by omega), show (2*m+1)/2 = m by omega]

theorem recurrence (a b c : ℚ) (n : ℕ) :
    coefficients a b c (n+2) = c * coefficients a b c n := by
  unfold coefficients
  rw [show (n+2)%2 = n%2 by omega, show (n+2)/2 = n/2+1 by omega, pow_succ]
  split <;> ring

/-- Clearing the denominator proves the claimed identity of formal power series. -/
theorem generating_series (a b c : ℚ) :
    (1 - PowerSeries.C c * PowerSeries.X^2) * PowerSeries.mk (coefficients a b c) =
      PowerSeries.C a + PowerSeries.C b * PowerSeries.X := by
  rw [sub_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_X, PowerSeries.coeff_C]
  rcases n with _ | _ | n
  · simp [coefficients]
  · simp [coefficients]
  · change coefficients a b c (n+2) - _ = _
    rw [recurrence]
    simp

theorem degree {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (n : ℕ) :
    (sectionPoly a b c n).natDegree = n := by
  apply degree_segment
  unfold coefficients
  split
  · exact mul_ne_zero ha (pow_ne_zero _ hc)
  · exact mul_ne_zero hb (pow_ne_zero _ hc)

theorem section_succ (a b c : ℚ) (n : ℕ) :
    sectionPoly a b c (n+1) =
      sectionPoly a b c n + C (coefficients a b c (n+1)) * X^(n+1) := by
  unfold sectionPoly trunc Prescription.segment
  rw [sum_range_succ, C_mul_X_pow_eq_monomial]
  simp only [Nat.zero_add]

def geo {R : Type*} [CommSemiring R] (z : R) (m : ℕ) := ∑ j ∈ range m, z ^ j

theorem geo_succ {R : Type*} [CommSemiring R] (z : R) (m : ℕ) :
    geo z (m+1) = geo z m + z^m := sum_range_succ _ _

private theorem even_monomial (a c : ℚ) (m : ℕ) :
    (C (a * c ^ m) * X ^ (2*m) : ℚ[X]) = C a * (C c * X^2)^m := by
  rw [map_mul, map_pow, pow_mul, mul_pow, mul_assoc]

private theorem odd_monomial (b c : ℚ) (m : ℕ) :
    (C (b * c ^ m) * X ^ (2*m+1) : ℚ[X]) = C b * X * (C c * X^2)^m := by
  rw [pow_succ, ← mul_assoc, even_monomial]
  ring

theorem even_section (a b c : ℚ) (m : ℕ) :
    sectionPoly a b c (2*m) =
      C a * geo (C c * X^2) (m+1) + C b * X * geo (C c * X^2) m := by
  induction m with
  | zero =>
    simp [sectionPoly, trunc, Prescription.segment, coefficients, geo]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega, section_succ, section_succ, ih,
      coefficients_odd, show 2*m+1+1=2*(m+1) by omega, coefficients_even,
      geo_succ _ (m+1), geo_succ _ m]
    rw [even_monomial, odd_monomial]
    ring

theorem odd_factorization (a b c : ℚ) (m : ℕ) :
    sectionPoly a b c (2*m+1) =
      (C a + C b * X) * geo (C c * X^2) (m+1) := by
  rw [section_succ, coefficients_odd, even_section, geo_succ]
  rw [odd_monomial]
  ring

variable {E : Type*} [Field E]

theorem geo_inv {z : E} (hz : z ≠ 0) (m : ℕ) :
    z^m * geo z⁻¹ (m+1) = geo z (m+1) := by
  unfold geo
  rw [mul_sum]
  refine Eq.trans ?_ (Finset.sum_range_reflect (fun j => z^j) (m+1))
  refine sum_congr rfl fun j hj => ?_
  have hle := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : z^m = z^(m-j) * z^j := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [he, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one, Nat.add_sub_cancel]

theorem reciprocal_involution {c : E} (hc : c ≠ 0) :
    Function.Involutive (fun x : E => (c*x)⁻¹) := by
  intro x
  change (c * (c*x)⁻¹)⁻¹ = x
  by_cases hx : x = 0
  · simp [hx]
  · field_simp

theorem reciprocal_formula {c x : E} (A B : E) (hc : c ≠ 0) (hx : x ≠ 0) (m : ℕ) :
    (c*x^2)^m * (A * geo (c*((c*x)⁻¹)^2) (m+1) + B*(c*x)⁻¹ * geo (c*((c*x)⁻¹)^2) m) =
      A * geo (c*x^2) (m+1) + B*x * geo (c*x^2) m := by
  let z := c*x^2
  let y := (c*x)⁻¹
  have hz : z ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hx)
  have hy : c*((c*x)⁻¹)^2 = z⁻¹ := by unfold z; field_simp
  have hzy : z*y = x := by unfold z y; field_simp
  have hb : z^m*y * geo z⁻¹ m = x * geo z m := by
    cases m with
    | zero => simp [geo]
    | succ j =>
      rw [pow_succ]
      calc
        _ = (z*y) * (z^j * geo z⁻¹ (j+1)) := by ring
        _ = _ := by rw [hzy, geo_inv hz]
  rw [hy]
  change z^m * (A * geo z⁻¹ (m+1) + B*y * geo z⁻¹ m) = _
  calc
    _ = A * (z^m * geo z⁻¹ (m+1)) + B * (z^m*y * geo z⁻¹ m) := by ring
    _ = _ := by rw [hb, geo_inv hz]; simp only [z, mul_assoc]

variable [Algebra ℚ E]

theorem eval_even (a b c : ℚ) (x : E) (m : ℕ) :
    aeval x (sectionPoly a b c (2*m)) =
      algebraMap ℚ E a * geo (algebraMap ℚ E c * x^2) (m+1) +
      algebraMap ℚ E b * x * geo (algebraMap ℚ E c * x^2) m := by
  rw [even_section]
  simp [geo]

/-- The exact reciprocity law, valid over every extension of ℚ. -/
theorem reciprocal_identity (a b : ℚ) {c : ℚ} (hc : c ≠ 0) {x : E} (hx : x ≠ 0) (m : ℕ) :
    (algebraMap ℚ E c)^m * x^(2*m) *
      aeval ((algebraMap ℚ E c * x)⁻¹) (sectionPoly a b c (2*m)) =
    aeval x (sectionPoly a b c (2*m)) := by
  rw [pow_mul, ← mul_pow, eval_even, eval_even]
  exact reciprocal_formula _ _ ((_root_.map_ne_zero (algebraMap ℚ E)).mpr hc) hx m

/-- An equivariant map on the roots must be the identity if the action
contains Aₙ, n ≥ 4. -/
theorem fixed_of_alt [Normal ℚ E] {p : ℚ[X]} [hs : Fact ((p.map (algebraMap ℚ E)).Splits)]
    (hp : p.Separable) (hd : 4 ≤ p.natDegree)
    (hA : alternatingGroup (p.rootSet E) ≤ (Gal.galActionHom p E).range)
    (t : E → E) (ht : ∀ x ∈ p.rootSet E, t x ∈ p.rootSet E)
    (hcomm : ∀ (γ : E ≃ₐ[ℚ] E) (x : E), γ (t x) = t (γ x))
    (x : p.rootSet E) : t x.val = x.val := by
  have hc : 4 ≤ Nat.card (p.rootSet E) := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hp hs.out]
    exact hd
  have := alternatingGroup.isMultiplyPretransitive (p.rootSet E)
  have h₂ : IsMultiplyPretransitive (alternatingGroup (p.rootSet E)) (p.rootSet E) 2 := by
    apply isMultiplyPretransitive_of_le (n := Nat.card (p.rootSet E) - 2) <;> omega
  let y : p.rootSet E := ⟨t x.val, ht _ x.property⟩
  by_contra hne
  have hxy : x ≠ y := fun h => hne (congrArg Subtype.val h.symm)
  obtain ⟨z, hz⟩ : ∃ z : p.rootSet E, z ∉ ({x,y} : Finset _) := by
    by_contra! h
    have hu : (Finset.univ : Finset (p.rootSet E)) ⊆ {x,y} := fun z _ => h z
    have hle := Finset.card_le_card hu
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
    have hpair : ({x,y} : Finset (p.rootSet E)).card = 2 := by simp [hxy]
    rw [hpair] at hle
    omega
  simp only [mem_insert, mem_singleton, not_or] at hz
  obtain ⟨u, hux, huy⟩ := is_two_pretransitive_iff.mp h₂ hxy (Ne.symm hz.1)
  change u.val x = x at hux
  change u.val y = z at huy
  obtain ⟨σ, hσ⟩ := hA u.property
  obtain ⟨γ, rfl⟩ := Gal.restrict_surjective p E σ
  have hγ (v : p.rootSet E) : (u.val v).val = γ v.val := by
    rw [← hσ, Gal.galActionHom_restrict]
  have hfix : γ x.val = x.val := (hγ x).symm.trans (congrArg Subtype.val hux)
  apply hz.2
  apply Subtype.ext
  calc
    z.val = (u.val y).val := by rw [huy]
    _ = γ (t x.val) := hγ y
    _ = y.val := by change γ (t x.val) = t x.val; rw [hcomm, hfix]

/-- A self-map commuting with the Galois action whose fixed roots lie on a
polynomial of smaller degree obstructs alternating containment. -/
theorem obstruction [Normal ℚ E] {p : ℚ[X]} [hs : Fact ((p.map (algebraMap ℚ E)).Splits)]
    (hp : p.Separable) (hd : 4 ≤ p.natDegree) (t : E → E)
    (ht : ∀ x ∈ p.rootSet E, t x ∈ p.rootSet E)
    (hcomm : ∀ (γ : E ≃ₐ[ℚ] E) (x : E), γ (t x) = t (γ x))
    (q : E[X]) (hq : 0 < q.natDegree) (hdq : q.natDegree < p.natDegree)
    (hfix : ∀ x ∈ p.rootSet E, t x = x → q.eval x = 0) :
    ¬ alternatingGroup (p.rootSet E) ≤ (Gal.galActionHom p E).range := by
  intro hA
  have hsub : p.rootSet E ⊆ q.rootSet E := by
    intro x hx
    rw [mem_rootSet_of_ne (ne_zero_of_natDegree_gt hq), coe_aeval_eq_eval]
    exact hfix x hx (fixed_of_alt hp hd hA t ht hcomm ⟨x, hx⟩)
  have hle := (Set.ncard_le_ncard hsub).trans (ncard_rootSet_le q E)
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hp hs.out] at hle
  exact hdq.not_ge hle

theorem odd_not_alt [Normal ℚ E] (a : ℚ) {b : ℚ} (hb : b ≠ 0) (c : ℚ) (m : ℕ)
    (hp : (sectionPoly a b c (2*m+1)).Separable) (hd : 4 ≤ (sectionPoly a b c (2*m+1)).natDegree)
    [Fact (((sectionPoly a b c (2*m+1)).map (algebraMap ℚ E)).Splits)] :
    ¬ alternatingGroup ((sectionPoly a b c (2*m+1)).rootSet E) ≤
      (Gal.galActionHom (sectionPoly a b c (2*m+1)) E).range := by
  let r := -(algebraMap ℚ E a) / algebraMap ℚ E b
  have hr : algebraMap ℚ E a + algebraMap ℚ E b * r = 0 := by
    have hb' : algebraMap ℚ E b ≠ 0 := (_root_.map_ne_zero (algebraMap ℚ E)).mpr hb
    unfold r
    rw [mul_div_cancel₀ _ hb', add_neg_cancel]
  refine obstruction hp hd (fun _ => r) ?_ ?_ (X - C r) ?_ ?_ ?_
  · intro x _
    rw [mem_rootSet_of_ne hp.ne_zero, odd_factorization, map_mul, map_add, map_mul,
      aeval_C, aeval_C, aeval_X, hr, zero_mul]
  · intro γ x
    simp [r]
  · simp
  · rw [natDegree_X_sub_C]; omega
  · intro x _ h
    change r = x at h
    simp [h]

theorem even_not_alt [Normal ℚ E] {a : ℚ} (ha : a ≠ 0) (b : ℚ) {c : ℚ} (hc : c ≠ 0)
    (m : ℕ) (hp : (sectionPoly a b c (2*m)).Separable) (hd : 4 ≤ (sectionPoly a b c (2*m)).natDegree)
    [Fact (((sectionPoly a b c (2*m)).map (algebraMap ℚ E)).Splits)] :
    ¬ alternatingGroup ((sectionPoly a b c (2*m)).rootSet E) ≤
      (Gal.galActionHom (sectionPoly a b c (2*m)) E).range := by
  have hc' : algebraMap ℚ E c ≠ 0 := (_root_.map_ne_zero (algebraMap ℚ E)).mpr hc
  have hnz (x : E) (hx : x ∈ (sectionPoly a b c (2*m)).rootSet E) : x ≠ 0 := by
    intro he
    have hx' := (mem_rootSet_of_ne hp.ne_zero).mp hx
    rw [he, eval_even] at hx'
    have hz : geo (0 : E) (m+1) = 1 := by simp [geo, sum_range_succ', pow_succ]
    exact (_root_.map_ne_zero (algebraMap ℚ E)).mpr ha (by simpa [hz] using hx')
  refine obstruction hp hd (fun x => (algebraMap ℚ E c * x)⁻¹) ?_ ?_
    (X^2 - C (algebraMap ℚ E c)⁻¹) ?_ ?_ ?_
  · intro x hx
    have hx' := hnz x hx
    rw [mem_rootSet_of_ne hp.ne_zero]
    have h := reciprocal_identity a b hc hx' m
    rw [(mem_rootSet_of_ne hp.ne_zero).mp hx] at h
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (pow_ne_zero _ hc') (pow_ne_zero _ hx'))
  · intro γ x
    simp
  · rw [natDegree_sub_C, natDegree_X_pow]; decide
  · rw [natDegree_sub_C, natDegree_X_pow]; omega
  · intro x hx h
    have hx' := hnz x hx
    change (algebraMap ℚ E c * x)⁻¹ = x at h
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
    calc
      x^2 = x * (algebraMap ℚ E c * x)⁻¹ := by rw [h, sq]
      _ = _ := by field_simp

/-- No section of degree ≥ 4 has a separable alternating-containing action. -/
theorem not_alt {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (n : ℕ) (hn : 4 ≤ n) (hp : (sectionPoly a b c n).Separable) :
    ¬ Central.alt (sectionPoly a b c n) ≤ Central.image (sectionPoly a b c n) := by
  have hd : 4 ≤ (sectionPoly a b c n).natDegree := by rw [degree ha hb hc]; exact hn
  let p := sectionPoly a b c n
  have : Normal ℚ p.SplittingField := SplittingField.instNormal p
  let : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  change ¬ alternatingGroup (p.rootSet p.SplittingField) ≤
    (Gal.galActionHom p p.SplittingField).range
  suffices h : ∀ (k : ℕ) (E : Type) [Field E] [Algebra ℚ E] [Normal ℚ E]
      [Fact (((sectionPoly a b c k).map (algebraMap ℚ E)).Splits)],
      (sectionPoly a b c k).Separable → 4 ≤ (sectionPoly a b c k).natDegree →
      ¬ alternatingGroup ((sectionPoly a b c k).rootSet E) ≤
        (Gal.galActionHom (sectionPoly a b c k) E).range from h n p.SplittingField hp hd
  intro k K _ _ _ _ hs hk
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [← two_mul] at hm
    subst k
    exact even_not_alt (E := K) ha b hc m hs hk
  · subst k
    exact odd_not_alt (E := K) a hb c m hs hk

/-- The separability conditions in the definitions ensure that a repeated
root always puts the section in the third class. -/
def symm (f : ℕ → ℚ[X]) := {n | (f n).Separable ∧ Central.image (f n) = ⊤}
def alternating (f : ℕ → ℚ[X]) :=
  {n | (f n).Separable ∧ Central.image (f n) = Central.alt (f n)}
def other (f : ℕ → ℚ[X]) := (symm f ∪ alternating f)ᶜ

theorem other_of_not_alt {f : ℕ → ℚ[X]} {n : ℕ}
    (h : (f n).Separable → ¬ Central.alt (f n) ≤ Central.image (f n)) :
    n ∈ other f := by
  change ¬ ((f n).Separable ∧ Central.image (f n) = ⊤ ∨
    (f n).Separable ∧ Central.image (f n) = Central.alt (f n))
  rintro (⟨hs, hg⟩ | ⟨hs, hg⟩)
  · exact h hs (by rw [hg]; exact le_top)
  · exact h hs (by rw [hg])

theorem all_other {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {n : ℕ} (hn : 4 ≤ n) : n ∈ other (sectionPoly a b c) :=
  other_of_not_alt (not_alt ha hb hc n hn)

/-- Proposition period2 of §6, for the actual splitting-field actions. -/
theorem period_two {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Tendsto (triple (symm (sectionPoly a b c)) (alternating (sectionPoly a b c))
      (other (sectionPoly a b c))) atTop (𝓝 (0,0,1)) := by
  let f := sectionPoly a b c
  have h : Prescribed ∅ (symm f) (alternating f) (other f) := by
    unfold Prescribed
    filter_upwards [eventually_ge_atTop 4] with n hn
    have ho : n ∈ other f := all_other ha hb hc hn
    have hs : n ∉ symm f := fun h => ho (Or.inl h)
    have ht : n ∉ alternating f := fun h => ho (Or.inr h)
    simp [hs, ht, ho]
  have hz : Tendsto (freq ∅) atTop (𝓝 0) := by
    have he : freq ∅ = fun _ => (0 : ℝ) := by
      funext n
      simp [freq, mean, digit]
    rw [he]
    exact tendsto_const_nhds
  simpa [f] using h.tendsto hz

/-- In particular, every two-periodic rational sequence with nonzero terms
has other frequency one. -/
theorem two_periodic (u : ℕ → ℚ) (hn : ∀ n, u n ≠ 0) (hu : ∀ n, u (n+2) = u n) :
    Tendsto (triple (symm (trunc u)) (alternating (trunc u)) (other (trunc u)))
      atTop (𝓝 (0,0,1)) := by
  have he : u = coefficients (u 0) (u 1) 1 := by
    funext n
    induction n using Nat.twoStepInduction with
    | zero => simp [coefficients]
    | one => simp [coefficients]
    | more n ih _ => rw [hu, recurrence, one_mul, ih]
  rw [he]
  exact period_two (hn 0) (hn 1) one_ne_zero

end TaylorGalois.Frequency.Period

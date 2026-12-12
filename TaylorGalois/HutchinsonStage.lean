import TaylorGalois.HutchinsonMorse
import TaylorGalois.Prescription
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Simultaneous finite exclusions in the section construction

The finitely many bad parameters for the next Morse condition, for a
repeated root and for a common root can all be avoided by shrinking the
upper bound on the next rational coefficient. This works with any step
that allows arbitrarily small positive coefficients.
-/

noncomputable section

namespace TaylorGalois.Hutchinson.Morse

open Polynomial
open TaylorGalois.Prescription

variable {K : Type*} [Field K]

/-- The roots of the individual members are simple and their root
sets are pairwise disjoint. -/
def RegularFamily {ι : Type*} (g : ι → K[X]) : Prop :=
  (∀ i x, (g i).IsRoot x → (g i).derivative.eval x ≠ 0) ∧
  ∀ i j x, (g i).IsRoot x → (g j).IsRoot x → i = j

/-- In the generic cover the parameter is transcendental over the
coefficient field. Any root must then be transcendental, too. -/
theorem transcendental_of_root {L : Type*} [Field L] [Algebra K L] {t x : L}
    (ht : Transcendental K t) {g : K[X]}
    (hx : (g.map (algebraMap K L) + C t).IsRoot x) : Transcendental K x := by
  rw [IsRoot, eval_add, eval_map_algebraMap, eval_C] at hx
  have he : aeval x (-g) = t := by
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left ((add_comm t _).trans hx)).symm
  rw [← he] at ht
  exact (transcendental_aeval_iff.mp ht).1

/-- The separability and disjoint-root argument at the start of the
simultaneous-cover lemma, in any overfield containing the parameter. -/
theorem generic_regular [CharZero K] {L : Type*} [Field L] [Algebra K L]
    {t : L} (ht : Transcendental K t) {ι : Type*} (g : ι → K[X])
    (hg : ∀ i, (g i).natDegree ≠ 0) (hi : Function.Injective g) :
    RegularFamily (fun i => (g i).map (algebraMap K L) + C t) := by
  constructor
  · intro i x hx hd
    have hx' := transcendental_of_root ht hx
    simp only [derivative_add, derivative_C, add_zero, derivative_map, eval_map_algebraMap] at hd
    exact (derivative_ne_zero.mpr (hg i)) ((transcendental_iff.mp hx') _ hd)
  · intro i j x hx hy
    have hx' := transcendental_of_root ht hx
    simp only [IsRoot, eval_add, eval_map_algebraMap, eval_C] at hx hy
    exact hi ((transcendental_iff_injective.mp hx') (add_right_cancel (hx.trans hy.symm)))

/-- Removing a specified simple root deletes exactly that point from
the root set. Every remaining root is simple if the old roots were. -/
theorem quotient_roots {f : K[X]} {r : K} (hr : f.IsRoot r)
    (hs : ∀ x, f.IsRoot x → f.derivative.eval x ≠ 0) (x : K) :
    let Q := f /ₘ (X - C r)
    (Q.IsRoot x ↔ f.IsRoot x ∧ x ≠ r) ∧ (Q.IsRoot x → Q.derivative.eval x ≠ 0) := by
  intro Q
  have h : (X - C r) * Q = f := mul_divByMonic_eq_iff_isRoot.mpr hr
  have he : f.eval x = (x-r) * Q.eval x := by
    rw [← h, eval_mul, eval_sub, eval_X, eval_C]
  have hd : f.derivative.eval x = Q.eval x + (x-r) * Q.derivative.eval x := by
    rw [← h, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C]
  have h₁ : Q.IsRoot x → f.IsRoot x := by
    intro hx
    rw [IsRoot, he, show Q.eval x = 0 from hx, mul_zero]
  refine ⟨⟨fun hx => ⟨h₁ hx, ?_⟩, ?_⟩, ?_⟩
  · intro hxr
    apply hs x (h₁ hx)
    rw [hd, show Q.eval x = 0 from hx, sub_eq_zero.mpr hxr, zero_mul, add_zero]
  · rintro ⟨hx, hxr⟩
    exact (mul_eq_zero.mp (he.symm.trans hx)).resolve_left (sub_ne_zero.mpr hxr)
  · intro hx hdx
    apply hs x (h₁ hx)
    rw [hd, show Q.eval x = 0 from hx, hdx, mul_zero, add_zero]

/-- The substituted family of the pointed cover, just before dividing
out the distinguished simple root. -/
theorem pointed_regular [CharZero K] {L : Type*} [Field L] [Algebra K L]
    {r : L} (hr : Transcendental K r) {ι : Type*} (g : ι → K[X])
    (hg : ∀ i, (g i).natDegree ≠ 0) (hi : Function.Injective g) (j : ι) :
    let f := fun i => (g i).map (algebraMap K L) - C (aeval r (g j))
    RegularFamily f ∧ (f j).IsRoot r := by
  intro f
  have hdeg : (-g j).natDegree ≠ 0 := by rw [natDegree_neg]; exact hg j
  have hlead : (-g j).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hdeg))
  have ht := hr.aeval (-g j) hdeg (mem_nonZeroDivisors_iff_ne_zero.mpr hlead)
  constructor
  · simpa only [f, map_neg, sub_eq_add_neg] using generic_regular ht g hg hi
  · simp [f, IsRoot]

private def exceptions (g h : K[X]) : Set K :=
  {t | ∃ x, (g + C t).IsRoot x ∧ (h + C t).IsRoot x ∧
    (g ≠ h ∨ (g + C t).derivative.eval x = 0)}

private theorem exceptions_finite [CharZero K] {g : K[X]} (hg : g.natDegree ≠ 0) (h : K[X]) :
    (exceptions g h).Finite := by
  by_cases he : g = h
  · subst h
    refine ((finite_setOfPred_isRoot (derivative_ne_zero.mpr hg)).image
      (fun x => -g.eval x)).subset ?_
    rintro t ⟨x, hx, _, hh⟩
    have hd := hh.resolve_left (not_not.mpr rfl)
    simp only [derivative_add, derivative_C, add_zero] at hd
    simp only [IsRoot, eval_add, eval_C] at hx
    exact ⟨x, hd, (eq_neg_of_add_eq_zero_left ((add_comm t _).trans hx)).symm⟩
  · refine ((finite_setOfPred_isRoot (sub_ne_zero.mpr he)).image
      (fun x => -g.eval x)).subset ?_
    rintro t ⟨x, hx, hy, _⟩
    simp only [IsRoot, eval_add, eval_C] at hx hy
    refine ⟨x, ?_, (eq_neg_of_add_eq_zero_left ((add_comm t _).trans hx)).symm⟩
    change (g - h).eval x = 0
    rw [eval_sub, sub_eq_zero]
    exact add_right_cancel (hx.trans hy.symm)

/-- The simultaneous addition of a constant introduces only finitely
many exceptional parameters for simplicity and disjointness. -/
theorem regular_shift [CharZero K] {ι : Type*} [Finite ι] (g : ι → K[X])
    (hg : ∀ i, (g i).natDegree ≠ 0) (hi : Function.Injective g) :
    ∃ bad : Set K, bad.Finite ∧ ∀ t, t ∉ bad → RegularFamily (fun i => g i + C t) := by
  let bad := ⋃ i, ⋃ j, exceptions (g i) (g j)
  have hf : bad.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    exceptions_finite (hg i) (g j)
  refine ⟨bad, hf, ?_⟩
  intro t ht
  constructor
  · intro i x hx hd
    exact ht (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨i, x, hx, hx, Or.inr hd⟩⟩)
  · intro i j x hx hy
    apply hi
    by_contra he
    exact ht (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, x, hx, hy, Or.inl he⟩⟩)

/-- The reversal of a block starting at `r`, before the new constant term. -/
def reversal (a : ℕ → ℚ) (r : ℕ) : ℕ → ℂ[X]
  | 0 => 0
  | d + 1 => (reversal a r d + C (a (r+d) : ℂ)) * X

theorem reversal_degree {a : ℕ → ℚ} {r : ℕ} (ha : a r ≠ 0) (d : ℕ) :
    (reversal a r d).natDegree = d := by
  induction d with
  | zero => simp [reversal]
  | succ d ih =>
    rw [reversal, natDegree_mul_X, natDegree_add_C, ih]
    by_cases he : d = 0
    · simp [he, reversal, ha]
    · apply ne_zero_of_natDegree_gt (n := 0)
      rw [natDegree_add_C, ih]
      exact Nat.pos_of_ne_zero he

theorem reversal_identity (a : ℕ → ℚ) (r d : ℕ) {x : ℂ} (hx : x ≠ 0) :
    (reversal a r d + C (a (r+d) : ℂ)).eval x =
    x^d * ((Prescription.segment a r d).map (algebraMap ℚ ℂ)).eval x⁻¹ := by
  have hcast : ∀ q : ℚ, algebraMap ℚ ℂ q = (q : ℂ) := fun _ => rfl
  induction d with
  | zero => simp [reversal, Prescription.segment, hcast]
  | succ d ih =>
    have he : Prescription.segment a r (d+1) = Prescription.segment a r d +
        monomial (d+1) (a (r+(d+1))) := by
      simp only [Prescription.segment, Finset.sum_range_succ _ (d+1)]
    rw [reversal, eval_add, eval_mul, ih, eval_X, eval_C, he, Polynomial.map_add,
      map_monomial, eval_add, eval_monomial, mul_add]
    simp only [hcast, inv_pow]
    rw [mul_left_comm (x^(d+1)) (a (r+(d+1)) : ℂ), mul_inv_cancel₀ (pow_ne_zero _ hx)]
    rw [pow_succ]
    ring

private lemma reversal_agree {a b : ℕ → ℚ} {n : ℕ} (hab : ∀ i < n, b i = a i)
    (r d : ℕ) (hd : r + d ≤ n) : reversal b r d = reversal a r d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [reversal, reversal, ih (by omega), hab (r+d) (by omega)]

/-- The old reversals, indexed by all possible left endpoints. -/
def old (a : ℕ → ℚ) (n : ℕ) (i : Fin n) : ℂ[X] := reversal a i.val (n - i.val)

/-- The next reversals, now including the new term times `X`. -/
def nextRow (a : ℕ → ℚ) (n : ℕ) (i : Fin n) : ℂ[X] := reversal a i.val (n+1 - i.val)

/-- The finite-exception conditions maintained by the construction. -/
def Stage (n : ℕ) (a : ℕ → ℚ) : Prop :=
  RegularFamily (fun i => old a n i + C (a n : ℂ)) ∧
  (∀ i, IsMorse (nextRow a n i)) ∧
  Pairwise fun i j => Disjoint (criticalValues (nextRow a n i)) (criticalValues (nextRow a n j))

private lemma avoid {s : Set ℂ} (hs : s.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℚ, 0 < t → (t : ℝ) < δ → (t : ℂ) ∉ s := by
  let u : Set ℚ := {t | (t : ℂ) ∈ s ∧ 0 < t}
  have hu : u.Finite := (hs.preimage (Rat.cast_injective (α := ℂ)).injOn).subset
    (fun _ ht => ht.1)
  by_cases hn : u.Nonempty
  · obtain ⟨x, hx, hmin⟩ := Set.exists_min_image u (fun t => (t : ℝ)) hu hn
    exact ⟨x, by exact_mod_cast hx.2, fun t ht htx hts => htx.not_ge (hmin t ⟨hts, ht⟩)⟩
  · exact ⟨1, one_pos, fun t ht _ hts => hn ⟨t, hts, ht⟩⟩

/-- Every small-coefficient construction can additionally enforce the
finite-exception conditions of the paper at every stage. -/
theorem stage_step {P : ℕ → (ℕ → ℚ) → Prop} (hp : Step P) :
    Step (fun n a => P n a ∧ Stage n a) := by
  intro n hn a ha η hη
  let g := old a n
  let h := fun i => g i * X
  have gd : ∀ i, (g i).natDegree = n - i.val := fun i =>
    reversal_degree (ha _ i.isLt).ne' _
  have gp : ∀ i, (g i).natDegree ≠ 0 := by
    intro i
    rw [gd]
    omega
  have hd : ∀ i, (h i).natDegree = n - i.val + 1 := by
    intro i
    dsimp only [h]
    rw [natDegree_mul_X (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero (gp i))), gd]
  have gi : Function.Injective g := by
    intro i j he
    have e := congrArg natDegree he
    rw [gd, gd] at e
    exact Fin.ext (by omega)
  have hi : Function.Injective h := by
    intro i j he
    have e := congrArg natDegree he
    rw [hd, hd] at e
    exact Fin.ext (by omega)
  obtain ⟨s, hs, hgood⟩ := regular_shift g gp gi
  obtain ⟨u, hu, hm⟩ := morse_lemma h (by intro i; rw [hd]; omega) hi
  obtain ⟨δ, hδ, havoid⟩ := avoid (hs.union hu)
  obtain ⟨t, ht, ht', hprop⟩ := hp n hn a ha (min η δ) (lt_min hη hδ)
  obtain ⟨htη, htδ⟩ := lt_min_iff.mp ht'
  have he := havoid t ht htδ
  refine ⟨t, ht, htη, ?_⟩
  intro b hb hbt
  have he₀ : old b n = g := by
    funext i
    exact reversal_agree hb i.val (n - i.val) (by omega)
  have he₁ : nextRow b n = fun i => h i + C (t : ℂ) * X := by
    funext i
    have heq : n+1 - i.val = n - i.val + 1 := by omega
    have heq' : i.val + (n - i.val) = n := by omega
    have heq'' : reversal b i.val (n - i.val) = g i := congrFun he₀ i
    rw [nextRow, heq, reversal, heq'', heq', hbt, add_mul]
  refine ⟨hprop b hb hbt, ?_⟩
  rw [Stage, he₀, he₁, hbt]
  exact ⟨hgood _ (fun h => he (Or.inl h)), hm _ (fun h => he (Or.inr h))⟩

/-- The section prescription can be realized while keeping every
subsequent reversed family Morse with disjoint critical values. -/
theorem realize_morse (B : Set ℕ) {ε : ℕ → ℝ} (hε : ∀ n, 2 ≤ n → 0 < ε n) :
    ∃ a : ℕ → ℚ, Realization B ε a ∧ ∀ n, 2 ≤ n → Stage n a := by
  obtain ⟨a, h₀, h₁, ha, h⟩ := construct (stage_step (pattern_step B)) hε
  exact ⟨a, ⟨⟨h₀, h₁⟩, ha, fun n hn => (h n hn).1, fun n hn => (h n hn).2.1⟩,
    fun n hn => (h n hn).2.2⟩

end TaylorGalois.Hutchinson.Morse

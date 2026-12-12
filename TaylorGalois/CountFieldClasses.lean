import TaylorGalois.BinomialCount
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# Signed square classes in a number field

For fixed numerator `a` we use pairs `(j,e)` with `j=0,1` and `e` positive
squarefree such that `(-1)^j a e` is a square in the ground field.
This indexes the contributing classes in §4.6 directly by their final
squarefree parameters. The orthogonality of their roots under the trace
pairing bounds the number of pairs by the field degree.
-/

open Polynomial Finset
namespace TaylorGalois.Binomial.CountField

theorem factor_exists {m : ℕ} (hm : 0 < m) :
    ∃ e t : ℕ, Squarefree e ∧ 0 < t ∧ m = e * t^2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : Squarefree m
    · exact ⟨m, 1, hs, one_pos, by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,u,hu⟩ := hs
    have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hu; omega)
    have hu1 : u < m := by
      rw [hu]
      have hpp : 1 < p*p := by nlinarith [hp.two_le]
      simpa using Nat.mul_lt_mul_of_pos_right hpp hu0
    obtain ⟨e,t,he,ht,h⟩ := ih u hu1 hu0
    refine ⟨e, p*t, he, Nat.mul_pos hp.pos ht, ?_⟩
    rw [hu,h]
    ring

theorem eq_of_squarefree_mul {e d : ℕ} (he : Squarefree e) (hd : Squarefree d)
    (hs : IsSquare (e*d)) : e = d := by
  have aux {e d : ℕ} (he : Squarefree e) (hs : IsSquare (e*d)) : e ∣ d := by
    obtain ⟨v,hv⟩ := hs
    have hdiv : e ∣ v ^ 2 := ⟨d, by rw [pow_two, ← hv]⟩
    obtain ⟨w,hw⟩ := (he.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp hdiv
    refine ⟨w*w, Nat.mul_left_cancel (Nat.pos_of_ne_zero he.ne_zero) ?_⟩
    rw [hv,hw]
    ring
  exact Nat.dvd_antisymm (aux he hs) (aux hd (mul_comm e d ▸ hs))

theorem factor_unique {e d v w : ℕ} (he : Squarefree e) (hd : Squarefree d)
    (hv : 0 < v) (h : e*v^2 = d*w^2) : e = d := by
  apply eq_of_squarefree_mul he hd
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨d * (w : ℚ) / v, ?_⟩
  have h' := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at h' ⊢
  have hv' : (v : ℚ) ≠ 0 := by positivity
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hv' hv')]
  linear_combination (d:ℚ) * h'

/-- Each pair identifies one residue class of degrees and one positive
squarefree parameter. The condition on the numerator handles zero separately. -/
def Class (F : Type*) [Field F] (a : ℤ) (k : ℕ × ℕ) : Prop :=
  a ≠ 0 ∧ k.1 ≤ 1 ∧ Squarefree k.2 ∧ IsSquare ((-1:F)^k.1 * a * k.2)

private def code (a : ℤ) (i : ℕ × ℕ) : ℚ := (-1:ℚ)^i.1 * a * i.2

variable {F : Type*} [Field F] [NumberField F] {a : ℤ} {i j : ℕ × ℕ}

omit [NumberField F] in
private theorem Class.code_ne (hi : Class F a i) : code a i ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Int.cast_ne_zero.mpr hi.1)) (Nat.cast_ne_zero.mpr hi.2.2.1.ne_zero)

omit [NumberField F] in
private theorem Class.distinct (hi : Class F a i) (hj : Class F a j) (hij : i ≠ j) :
    ¬ IsSquare (code a i * code a j) := by
  intro hs
  have ha : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hi.1
  have hs' : IsSquare ((-1:ℚ)^(i.1 + j.1) * ((i.2 * j.2 : ℕ) : ℚ)) := by
    obtain ⟨x,hx⟩ := hs
    refine ⟨x / a, ?_⟩
    rw [div_mul_div_comm, ← hx, eq_div_iff (mul_ne_zero ha ha)]
    unfold code
    rw [pow_add, Nat.cast_mul]
    ring
  have h1 : i.1 = j.1 := by
    by_contra h
    have he : i.1 + j.1 = 1 := by have := hi.2.1; have := hj.2.1; omega
    rw [he,pow_one,neg_one_mul] at hs'
    have hp : 0 < ((i.2 * j.2 : ℕ) : ℚ) := Nat.cast_pos.mpr
      (Nat.mul_pos (Nat.pos_of_ne_zero hi.2.2.1.ne_zero) (Nat.pos_of_ne_zero hj.2.2.1.ne_zero))
    exact (neg_neg_of_pos hp).not_ge hs'.nonneg
  rw [h1, (show Even (j.1+j.1) from ⟨_,rfl⟩).neg_one_pow, one_mul,
    Rat.isSquare_natCast_iff] at hs'
  exact hij (Prod.ext h1 (eq_of_squarefree_mul hi.2.2.1 hj.2.2.1 hs'))

private theorem trace_quadratic {x : F} {q : ℚ} (hq : ¬ IsSquare q)
    (hx : x^2 = algebraMap ℚ F q) : Algebra.trace ℚ F x = 0 := by
  have hi := IsIntegral.of_finite ℚ x
  have hm : x ∉ (algebraMap ℚ F).range := by
    rintro ⟨y, hy⟩
    apply hq
    exact ⟨y, (algebraMap ℚ F).injective (by rw [map_mul,hy,← sq,hx])⟩
  have he : X^2 - C q = minpoly ℚ x := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
      (monic_X_pow_sub_C q (by decide))
    · exact minpoly.dvd ℚ x (by simp [hx])
    · rw [natDegree_X_pow_sub_C]
      exact (minpoly.two_le_natDegree_iff hi).mpr hm
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, ← he, nextCoeff_of_natDegree_pos
    (by rw [natDegree_X_pow_sub_C]; decide),natDegree_X_pow_sub_C]
  norm_num [coeff_X_pow, coeff_C]

/-- The square roots of the admitted products are linearly independent
over the rationals by pairwise trace orthogonality. -/
theorem class_independent (F : Type*) [Field F] [NumberField F] (a : ℤ) :
    ∃ v : {k // Class F a k} → F, (∀ k, v k * v k = (-1:F)^k.val.1 * a * k.val.2) ∧
      LinearIndependent ℚ v := by
  classical
  let I := {k // Class F a k}
  have hroot (k : I) : ∃ v : F, v*v = (-1:F)^k.val.1 * a * k.val.2 := by
    obtain ⟨x,hx⟩ := k.property.2.2.2
    exact ⟨x,hx.symm⟩
  choose v hv using hroot
  refine ⟨v, hv, ?_⟩
  have hv' (k : I) : v k * v k = algebraMap ℚ F (code a k.val) := by
    rw [hv]
    simp [code]
  have ortho (k l : I) (h : k ≠ l) : Algebra.trace ℚ F (v k * v l) = 0 := by
    apply trace_quadratic (k.property.distinct l.property (fun he => h (Subtype.ext he)))
    rw [map_mul, mul_pow, sq, sq, hv', hv']
  have diag (k : I) : Algebra.trace ℚ F (v k * v k) ≠ 0 := by
    rw [hv',Algebra.trace_algebraMap,nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') k.property.code_ne
  rw [linearIndependent_iff']
  intro s g hs k hk
  have h : Algebra.trace ℚ F ((∑ l ∈ s, g l • v l) * v k) = 0 := by
    rw [hs,zero_mul,map_zero]
  rw [sum_mul, map_sum, sum_eq_single_of_mem k hk] at h
  · rw [smul_mul_assoc, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (diag k)
  · intro l _ hl
    rw [smul_mul_assoc, map_smul, ortho l k hl, smul_zero]

theorem classes_finite (F : Type*) [Field F] [NumberField F] (a : ℤ) :
    {k | Class F a k}.Finite := by
  obtain ⟨v,_,h⟩ := class_independent F a
  exact Set.finite_coe_iff.mp h.finite

noncomputable def classes (F : Type*) [Field F] [NumberField F] (a : ℤ) : Finset (ℕ × ℕ) :=
  (classes_finite F a).toFinset

@[simp] theorem mem_classes : i ∈ classes F a ↔ Class F a i :=
  Set.Finite.mem_toFinset _

theorem card_classes (F : Type*) [Field F] [NumberField F] (a : ℤ) :
    (classes F a).card ≤ Module.finrank ℚ F := by
  classical
  obtain ⟨v,_,h⟩ := class_independent F a
  let f : ↥(classes F a) → {i // Class F a i} := fun i => ⟨i.val, mem_classes.mp i.property⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun x : {i // Class F a i} => x.val) he)
  have := (h.comp f hf).fintype_card_le_finrank
  rwa [Fintype.card_coe] at this

end TaylorGalois.Binomial.CountField

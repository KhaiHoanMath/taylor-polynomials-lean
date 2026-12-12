import TaylorGalois.CountFieldClasses

/-!
# Counting signed square classes

The test is only imposed in the region where the affine numerator is
positive, which eliminates an initial interval of degrees. Its solutions
split as a disjoint union indexed by the square classes of the ground field.
-/

open Finset
open scoped Classical
noncomputable section
namespace TaylorGalois.Binomial.CountField

variable {F : Type*} [Field F] [NumberField F]
  {a : ℤ} {b n : ℕ} {k l : ℕ × ℕ}

/-- The sign-restricted square test of §4.6. -/
def test (F : Type*) [Field F] (a : ℤ) (b n : ℕ) : Prop :=
  Even n ∧ 0 < a + b*(n:ℤ) ∧ IsSquare ((-1:F)^(n/2) * a * ((a:F) + b*(n:F)))

/-- A parametrization with degree residue `2*k.1` and squarefree part `k.2`. -/
def pattern (a : ℤ) (b : ℕ) (k : ℕ × ℕ) (n : ℕ) : Prop :=
  n%4 = 2*k.1 ∧ ∃ v : ℕ, 0 < v ∧ a + b*(n:ℤ) = (k.2:ℤ)*(v:ℤ)^2

omit [NumberField F] in
theorem isSquare_mul_sq {x y : F} (hy : y ≠ 0) :
    IsSquare (x*y^2) ↔ IsSquare x := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z/y, ?_⟩
    rw [div_mul_div_comm, ← hz, sq, mul_div_cancel_right₀ _ (mul_ne_zero hy hy)]
  · rintro ⟨z,hz⟩
    exact ⟨z*y, by rw [hz]; ring⟩

private theorem square_iff {e v j : ℕ} (hr : n%4 = 2*j) (hv : 0 < v)
    (h : a + b*(n:ℤ) = (e:ℤ)*(v:ℤ)^2) :
    IsSquare ((-1:F)^(n/2) * a * ((a:F) + b*(n:F))) ↔
      IsSquare ((-1:F)^j * a * e) := by
  have hσ : (-1:F)^(n/2) = (-1:F)^j := by
    rw [show n/2 = j + (n/4 + n/4) by omega, pow_add,
      (show Even (n/4 + n/4) from ⟨_,rfl⟩).neg_one_pow, mul_one]
  have h' := congrArg (Int.cast : ℤ → F) h
  push_cast at h'
  rw [hσ,h',← mul_assoc,isSquare_mul_sq (Nat.cast_ne_zero.mpr hv.ne' : (v:F) ≠ 0)]

theorem test_iff (ha : a ≠ 0) :
    test F a b n ↔ ∃ k ∈ classes F a, pattern a b k n := by
  constructor
  · rintro ⟨he,hpos,hs⟩
    obtain ⟨e,v,he',hv,h⟩ := factor_exists (m := (a+b*(n:ℤ)).toNat) (by omega)
    have h' : a + b*(n:ℤ) = (e:ℤ)*(v:ℤ)^2 := by
      rw [← Int.toNat_of_nonneg hpos.le,h]
      push_cast
      rfl
    have hr : n%4 = 2*((n/2)%2) := by rw [Nat.even_iff] at he; omega
    exact ⟨((n/2)%2,e), mem_classes.mpr ⟨ha, by dsimp; omega, he',
      (square_iff hr hv h').mp hs⟩, hr, v, hv, h'⟩
  · rintro ⟨k,hk,hr,v,hv,h⟩
    have hc := mem_classes.mp hk
    have he : 0 < k.2 := Nat.pos_of_ne_zero hc.2.2.1.ne_zero
    exact ⟨by rw [Nat.even_iff]; omega, by rw [h]; positivity,
      (square_iff hr hv h).mpr hc.2.2.2⟩

theorem pattern_unique (hk : k ∈ classes F a) (hl : l ∈ classes F a)
    (hp : pattern a b k n) (hq : pattern a b l n) : k = l := by
  obtain ⟨hr,v,hv,h⟩ := hp
  obtain ⟨hs,w,_,g⟩ := hq
  refine Prod.ext (by omega) (factor_unique (mem_classes.mp hk).2.2.1
    (mem_classes.mp hl).2.2.1 hv (w := w) ?_)
  exact_mod_cast h.symm.trans g

/-- Cardinality in the interval of positive degrees `[1,X]`. -/
def count (P : ℕ → Prop) (X : ℕ) : ℕ := ((Icc 1 X).filter P).card

theorem count_test (F : Type*) [Field F] [NumberField F]
    (ha : a ≠ 0) (b X : ℕ) :
    count (test F a b) X = ∑ k ∈ classes F a, count (pattern a b k) X := by
  let s (k : ℕ × ℕ) := (Icc 1 X).filter (pattern a b k)
  have h : (Icc 1 X).filter (test F a b) = (classes F a).biUnion s := by
    ext n
    simp only [s,mem_filter,mem_biUnion,test_iff ha]
    exact ⟨fun ⟨hi,k,hk,hp⟩ => ⟨k,hk,hi,hp⟩, fun ⟨k,hk,hi,hp⟩ => ⟨hi,k,hk,hp⟩⟩
  unfold count
  rw [h, card_biUnion]
  intro k hk l hl hne
  apply disjoint_left.mpr
  intro n hn hm
  exact hne (pattern_unique hk hl (mem_filter.mp hn).2 (mem_filter.mp hm).2)

end TaylorGalois.Binomial.CountField

import TaylorGalois.TailNewtonWeight
import TaylorGalois.ReciprocalRow

/-!
# Degree divisibility from a single Newton edge

The proof is entirely over the coefficient field: multiplicativity of the
first and last weighted minima forces every factor to have the same edge
slope. An integral valuation then gives the denominator divisibility.
-/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial Finset Reciprocal Tail
open scoped Classical

variable {K : Type*} [Field K] {v : DiscreteOrder K} {a b : ℤ}

/-- Every nonzero polynomial has first and last indices attaining a fixed
weighted coefficient minimum. -/
theorem exists_weightInterval (f : K[X]) (hf : f ≠ 0) :
    ∃ l r w, WeightInterval v (a := a) (b := b) f l r w := by
  obtain ⟨t, ht, hmin⟩ := exists_min_image f.support
    (coefficientWeight v (a := a) (b := b) f) (support_nonempty.mpr hf)
  let w := coefficientWeight v (a := a) (b := b) f t
  let s := f.support.filter (fun i => coefficientWeight v (a := a) (b := b) f i = w)
  have hs : s.Nonempty := ⟨t, mem_filter.mpr ⟨ht, rfl⟩⟩
  obtain ⟨l, hl, hleft⟩ := exists_min_image s id hs
  obtain ⟨r, hr, hright⟩ := exists_max_image s id hs
  refine ⟨l, r, w, (mem_support_iff.mp (mem_filter.mp hl).1),
    (mem_support_iff.mp (mem_filter.mp hr).1), (mem_filter.mp hl).2,
    (mem_filter.mp hr).2, ?_, ?_⟩
  · intro i hi
    exact hmin i (mem_support_iff.mpr hi)
  · intro i hi hne
    have hlo := hmin i (mem_support_iff.mpr hne)
    apply lt_of_le_of_ne hlo
    intro he
    have him : i ∈ s := mem_filter.mpr ⟨mem_support_iff.mpr hne, he.symm⟩
    have hl' := hleft i him
    have hr' := hright i him
    simp only [id_eq] at hl' hr'
    rcases hi with hi | hi <;> omega

/-- A single edge running from the constant coefficient to the leading
coefficient forces the same endpoint equality in each factor. -/
theorem factor_single_edge {f g : K[X]} (ha : 0 < a) {w : ℤ}
    (h : WeightInterval v (a := a) (b := b) (f * g) 0 (f * g).natDegree w) :
    a * (v.val (f.coeff 0) - v.val f.leadingCoeff) = b * f.natDegree := by
  have hfg : f * g ≠ 0 := fun hz => h.left_ne (by simp [hz])
  obtain ⟨hf, hg⟩ := mul_ne_zero_iff.mp hfg
  obtain ⟨l, r, t, H⟩ := exists_weightInterval (v := v) (a := a) (b := b) f hf
  obtain ⟨l', r', t', H'⟩ := exists_weightInterval (v := v) (a := a) (b := b) g hg
  obtain ⟨hl, hr, _⟩ := h.unique (H.mul ha H')
  have hr1 := le_natDegree_of_ne_zero H.right_ne
  have hr2 := le_natDegree_of_ne_zero H'.right_ne
  rw [natDegree_mul hf hg] at hr
  have hl0 : l = 0 := by omega
  have hrn : r = f.natDegree := by omega
  have he := H.left_eq.trans H.right_eq.symm
  rw [hl0, hrn] at he
  simp only [coefficientWeight, Nat.cast_zero, mul_zero, add_zero, coeff_natDegree] at he
  linarith

/-- The reduced denominator of the slope divides the degree of every
nonzero polynomial factor. -/
theorem factor_degree_dvd_of_single_edge {f : K[X]} {A B : ℕ} (hA : 0 < A)
    {w : ℤ} (h : WeightInterval v (a := A) (b := B) f 0 f.natDegree w)
    {g : K[X]} (hg : g ∣ f) :
    A / A.gcd B ∣ g.natDegree := by
  obtain ⟨q, rfl⟩ := hg
  have he := factor_single_edge (v := v) (a := (A : ℤ)) (b := (B : ℤ))
    (by exact_mod_cast hA) h
  have hd : A ∣ B * g.natDegree := by
    apply Int.natCast_dvd_natCast.mp
    exact ⟨v.val (g.coeff 0) - v.val g.leadingCoeff, he.symm⟩
  have hG : 0 < A.gcd B := Nat.gcd_pos_of_pos_left B hA
  have hc := Nat.coprime_div_gcd_div_gcd hG
  apply hc.dvd_of_dvd_mul_right
  have hd' : A / A.gcd B ∣ B * g.natDegree / A.gcd B :=
    Nat.div_dvd_div (Nat.gcd_dvd_left A B) hd
  rwa [Nat.mul_comm B g.natDegree, Nat.mul_div_assoc _ (Nat.gcd_dvd_right A B)] at hd'

end TaylorGalois.Factorial

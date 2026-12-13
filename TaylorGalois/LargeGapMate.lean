import TaylorGalois.LargeGapEnergy
import TaylorGalois.SchinzelMirror

/-!
# Reciprocal-product rigidity from short end windows

This is the truncation-to-rigidity step in §4 of Sawin--Shusterman--Stoll,
*Acta Arithmetica* 192 (2020), 111--139.  The two end windows need not cover
the polynomial: equality in the coefficient energy bound forces every omitted
coefficient to vanish.  Thus the argument treats even and odd degrees uniformly.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.LargeGap
open Polynomial Finset

/-- The first `m` indices and their reflection in degree `A`. -/
def endIndices (A m : ℕ) : Finset ℕ :=
  range m ∪ (range m).image (revAt A)

theorem mem_endIndices {A m i : ℕ} :
    i ∈ endIndices A m ↔ i < m ∨ revAt A i < m := by
  simp only [endIndices, mem_union, mem_range, mem_image]
  constructor
  · rintro (hi | ⟨j, hj, rfl⟩)
    · exact Or.inl hi
    · exact Or.inr (by simpa only [revAt_invol] using hj)
  · rintro (hi | hi)
    · exact Or.inl hi
    · exact Or.inr ⟨revAt A i, hi, revAt_invol⟩

theorem disjoint_end_ranges {A m : ℕ} (hsep : 2*m ≤ A+1) :
    Disjoint (range m) ((range m).image (revAt A)) := by
  apply Finset.disjoint_left.mpr
  intro i hi him
  obtain ⟨j, hj, hji⟩ := mem_image.mp him
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hjA : j ≤ A := by omega
  rw [revAt_le hjA] at hji
  omega

/-- The energy of the two end windows is the energy on their union. -/
theorem end_weight_eq_sum {p : ℤ[X]} {A m : ℕ}
    (hd : p.natDegree = A) (ht : p.natTrailingDegree = 0)
    (hm : 0 < m) (hsep : 2*m ≤ A+1) :
    weight (low p (m-1)) + weight (low p.mirror (m-1)) =
      ∑ i ∈ endIndices A m, p.coeff i ^ 2 := by
  rw [weight_low, weight_low, Nat.sub_add_cancel hm, endIndices,
    sum_union (disjoint_end_ranges hsep), sum_image (revAt A).injective.injOn]
  simp only [coeff_mirror, hd, ht, add_zero]

/-- Disjoint end windows never carry more energy than the whole polynomial. -/
theorem end_weight_le {p : ℤ[X]} {A m : ℕ}
    (hd : p.natDegree = A) (ht : p.natTrailingDegree = 0)
    (hm : 0 < m) (hsep : 2*m ≤ A+1) :
    weight (low p (m-1)) + weight (low p.mirror (m-1)) ≤ weight p := by
  rw [end_weight_eq_sum hd ht hm hsep]
  exact sum_sq_le_weight p _

/-- Equality in the end-window bound annihilates every omitted coefficient. -/
theorem coeff_eq_zero_of_end_weight {p : ℤ[X]} {A m : ℕ}
    (hd : p.natDegree = A) (ht : p.natTrailingDegree = 0)
    (hm : 0 < m) (hsep : 2*m ≤ A+1)
    (hw : weight p = weight (low p (m-1)) + weight (low p.mirror (m-1)))
    {i : ℕ} (hi : i ∉ endIndices A m) : p.coeff i = 0 := by
  have hs := sum_sq_le_weight p (insert i (endIndices A m))
  rw [sum_insert hi, ← end_weight_eq_sum hd ht hm hsep] at hs
  have hz : p.coeff i ^ 2 = 0 := by linarith [sq_nonneg (p.coeff i)]
  exact sq_eq_zero_iff.mp hz

theorem mirror_eq_reflect_of_endpoints {p : ℤ[X]} {A : ℕ}
    (hd : p.natDegree = A) (ht : p.natTrailingDegree = 0) :
    p.mirror = p.reflect A := by
  ext i
  simp only [coeff_mirror, coeff_reflect, hd, ht, add_zero]

/-- When the end windows exhaust the energy, they reconstruct the polynomial. -/
theorem eq_reflect_low_add_low_of_end_weight {p : ℤ[X]} {A m : ℕ}
    (hd : p.natDegree = A) (ht : p.natTrailingDegree = 0)
    (hm : 0 < m) (hsep : 2*m ≤ A+1)
    (hw : weight p = weight (low p (m-1)) + weight (low p.mirror (m-1))) :
    p = (low p.mirror (m-1)).reflect A + low p (m-1) := by
  ext i
  simp only [coeff_add, coeff_reflect, coeff_low, coeff_mirror, hd, ht,
    add_zero, revAt_invol]
  by_cases hi : i ≤ m-1
  · have hi' : i < m := by omega
    have hr : ¬ revAt A i ≤ m-1 := by
      intro hr
      have hiA : i ≤ A := by omega
      rw [revAt_le hiA] at hr
      omega
    simp [hi, hr]
  · by_cases hr : revAt A i ≤ m-1
    · simp [hi, hr]
    · have hni : i ∉ endIndices A m := by
        rw [mem_endIndices]
        omega
      simp [hi, hr, coeff_eq_zero_of_end_weight hd ht hm hsep hw hni]

theorem weight_neg (p : ℤ[X]) : weight (-p) = weight p :=
  Schinzel.mate_sqsum (Schinzel.mate_neg p)

/-- A canonical description of all bounded-energy truncated factorizations
forces reciprocal-product rigidity.  This statement makes no assumption about
the coefficients between the two windows; their vanishing is a conclusion. -/
theorem mate_rigid_of_truncation {F c d : ℤ[X]} {A m : ℕ}
    (hF : F.natDegree = A) (hF0 : F.natTrailingDegree = 0)
    (hm : 0 < m) (hsep : 2*m ≤ A+1)
    (hc : low F.mirror (m-1) = c) (hd : low F (m-1) = d)
    (hweight : weight F = weight c + weight d)
    (htrunc : ∀ a b : ℤ[X], a.natDegree < m → b.natDegree < m →
      (∀ i < m, (a*b).coeff i = (c*d).coeff i) →
      weight a + weight b ≤ weight c + weight d →
      (a=c ∧ b=d) ∨ (a= -c ∧ b= -d) ∨
        (a=d ∧ b=c) ∨ (a= -d ∧ b= -c))
    {G : ℤ[X]} (h : F*F.mirror = G*G.mirror) :
    G = F ∨ G = -F ∨ G = F.mirror ∨ G = -F.mirror := by
  have hG : G.natDegree = A := (Schinzel.mate_degree h).symm.trans hF
  have hG0 : G.natTrailingDegree = 0 := (Schinzel.mate_trailing h).symm.trans hF0
  have hw : weight G = weight F := (Schinzel.mate_sqsum h).symm
  let a := low G.mirror (m-1)
  let b := low G (m-1)
  have ha : a.natDegree < m := (low_degree G.mirror (m-1)).trans_lt (by omega)
  have hb : b.natDegree < m := (low_degree G (m-1)).trans_lt (by omega)
  have hab : ∀ i < m, (a*b).coeff i = (c*d).coeff i := by
    intro i hi
    have hi' : i ≤ m-1 := by omega
    change (low G.mirror (m-1) * low G (m-1)).coeff i = _
    rw [low_mul_coeff hi', mul_comm G.mirror G, ← h,
      ← hc, ← hd, low_mul_coeff hi', mul_comm F.mirror F]
  have hwb : weight a + weight b ≤ weight c + weight d := by
    have he := end_weight_le hG hG0 hm hsep
    change weight b + weight a ≤ weight G at he
    rw [hw, hweight] at he
    simpa only [add_comm] using he
  have hFreconstruct : F = c.reflect A + d := by
    have he : weight F = weight (low F (m-1)) + weight (low F.mirror (m-1)) := by
      rw [hd, hc, hweight, add_comm]
    simpa only [hc, hd] using eq_reflect_low_add_low_of_end_weight hF hF0 hm hsep he
  have hFmirror : F.mirror = d.reflect A + c := by
    rw [mirror_eq_reflect_of_endpoints hF hF0, hFreconstruct, reflect_add,
      reflect_reflect, add_comm]
  rcases htrunc a b ha hb hab hwb with hcan | hcan | hcan | hcan
  all_goals
    have he : weight G = weight b + weight a := by
      simpa only [hcan.1, hcan.2, weight_neg, add_comm] using hw.trans hweight
    have hGreconstruct : G = a.reflect A + b :=
      eq_reflect_low_add_low_of_end_weight hG hG0 hm hsep he
  · exact Or.inl (hGreconstruct.trans (by rw [hcan.1, hcan.2, ← hFreconstruct]))
  · right; left
    rw [hGreconstruct, hcan.1, hcan.2, reflect_neg, hFreconstruct, neg_add]
  · right; right; left
    exact hGreconstruct.trans (by rw [hcan.1, hcan.2, ← hFmirror])
  · right; right; right
    rw [hGreconstruct, hcan.1, hcan.2, reflect_neg, hFmirror, neg_add]

end TaylorGalois.LargeGap

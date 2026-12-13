import TaylorGalois.TailSwanFormula
import TaylorGalois.TailSwanLinear
import TaylorGalois.TailTrinomial
import TaylorGalois.BaseChange

/-! # Swan's formula over the rationals -/

namespace TaylorGalois.Tail
open Polynomial

/-- Swan's trinomial discriminant formula for coprime s and t. -/
theorem swan {A s t : ℕ} (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (ha : A = s+t) (a b : ℚ) :
    (threeTerm A s a b).discr = (-1:ℚ)^(A*(A-1)/2)*b^(s-1) *
      ((A:ℚ)^A*b^t - (-1:ℚ)^A*(t:ℚ)^t*(s:ℚ)^s*a^A) := by
  let φ := algebraMap ℚ ℂ
  have he : (threeTerm A s a b).map φ = Swan.tri A s (φ a) (φ b) := by
    simp [threeTerm,Swan.tri,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  have hdeg : (threeTerm A s a b).natDegree = A := by
    rw [← natDegree_map_eq_of_injective φ.injective,he,Swan.tri_degree (by omega)]
  apply φ.injective
  rw [← discr_map_field φ _ (by omega),he,Swan.discr_tri hs ht hc ha]
  simp only [map_mul,map_pow,map_sub,map_neg,map_one,map_natCast]

/-- The discriminant of the quotient, in a form valid in singular cases. -/
theorem swan_quotient {A s t : ℕ} {a b : ℚ} {Q : ℚ[X]}
    (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t) (ha : A = s+t)
    (hQ : 0 < Q.natDegree) (he : Q*(X-1) = threeTerm A s a b) :
    (Q.eval 1)^2 * Q.discr = (-1:ℚ)^(A*(A-1)/2)*b^(s-1) *
      ((A:ℚ)^A*b^t - (-1:ℚ)^A*(t:ℚ)^t*(s:ℚ)^s*a^A) := by
  rw [← Swan.discr_linear _ hQ, map_one, he, swan hs ht hc ha]

end TaylorGalois.Tail

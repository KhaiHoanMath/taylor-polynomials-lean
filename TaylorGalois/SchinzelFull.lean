import TaylorGalois.SchinzelNormSix
import TaylorGalois.SchinzelSixTerm
import TaylorGalois.SchinzelAssembly

/-!
# Schinzel's irreducibility theorem for the signed quotient

For coprime A and k with A ≥ 3 and 0 < k < A, the quotient
(X^A - 2 X^k + 1)/(X-1) is irreducible unless (A,k) is (7,2) or (7,5).
The exceptional factorizations are checked separately in TailSections.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Schinzel
open Polynomial

/-- The only reciprocal-product mates of a nonexceptional numerator are trivial. -/
theorem numerator_rigidity {A k : ℕ} (hk : 0 < k) (hkA : k < A)
    (hc : A.Coprime k) (hex : ¬(A=7 ∧ (k=2 ∨ k=5)))
    (H : ℤ[X]) (hH : numerator A k*(numerator A k).mirror = H*H.mirror) :
    H = numerator A k ∨ H = -numerator A k ∨
      H = (numerator A k).mirror ∨ H = -(numerator A k).mirror := by
  obtain ⟨G,hGH,hm,h0,hd,hv,hn,hprod⟩ := normalized_mate hk hkA hH
  have hG : G = numerator A k ∨ G = (numerator A k).mirror := by
    rcases norm_six_shape (by omega : 0 < A) hm h0 hd hv hn with htri | hsix
    · obtain ⟨j,hj,hjA,hjG⟩ := htri
      have hmate : numerator A j*(numerator A j).mirror =
          numerator A k*(numerator A k).mirror := by
        rw [← hjG]
        exact hprod.symm
      rcases trinomial_mate hj hjA hk hkA hmate with h | h
      · exact Or.inl (hjG.trans (by rw [h]))
      · exact Or.inr (hjG.trans (by rw [h, numerator_mirror hk hkA]))
    · obtain ⟨a,b,c,d,e₁,e₂,e₃,e₄,ha,hab,hbc,hcd,hdA,
          he₁,he₂,he₃,he₄,hshape⟩ := hsix
      have ht : G.natTrailingDegree = 0 :=
        natTrailingDegree_eq_zero.mpr (Or.inr (by rw [h0]; exact one_ne_zero))
      obtain ⟨j,hj,hAj,hkj⟩ := six_term_exception hk hkA ha hab hbc hcd hdA
        he₁ he₂ he₃ he₄ hshape hd ht hprod
      have hjA : j ∣ A := by rw [hAj]; exact dvd_mul_left _ _
      have hjk : j ∣ k := by
        rcases hkj with h | h
        · rw [h]; exact dvd_mul_left _ _
        · rw [h]; exact dvd_mul_left _ _
      have hj1 : j = 1 := Nat.eq_one_of_dvd_one (by
        simpa only [hc.gcd_eq_one] using Nat.dvd_gcd hjA hjk)
      subst j
      apply False.elim
      apply hex
      simpa only [Nat.mul_one] using And.intro hAj hkj
  rcases hGH with hGH | hGH
  · rcases hG with hG | hG
    · exact Or.inl (hGH.symm.trans hG)
    · exact Or.inr (Or.inr (Or.inl (hGH.symm.trans hG)))
  · rcases hG with hG | hG
    · exact Or.inr (Or.inl (neg_eq_iff_eq_neg.mp (hGH.symm.trans hG)))
    · exact Or.inr (Or.inr (Or.inr (neg_eq_iff_eq_neg.mp (hGH.symm.trans hG))))

/-- Schinzel's signed quotient theorem, with its exact two exceptions. -/
theorem signedQuotient_irreducible {A k : ℕ} {f : ℤ[X]}
    (hA : 3 ≤ A) (hk : 0 < k) (hkA : k < A)
    (hc : A.Coprime k) (hex : ¬(A=7 ∧ (k=2 ∨ k=5)))
    (hf : f*(X-1) = numerator A k) : Irreducible f :=
  quotient_irreducible_of_mates hA hk hkA hc hf (numerator_rigidity hk hkA hc hex)

end TaylorGalois.Schinzel

import TaylorGalois.SchinzelHexPolynomial

/-!
# The exceptional six-term mates in Schinzel's theorem

The even distance multiplicities force the support, up to reflection, to be
{0,a,2a,3a,6a,7a}. Evaluation at one and four explicit correlation
coefficients then force k=2a or k=5a.

This is an independent formalization of the argument on pp.292–294 of
Schinzel, Colloquium Mathematicum 9 (1962), taking account of the correction
in volume 12 (1964), p.289. The coefficient identities below are expanded
directly, so do not depend on the corrected printed sign.

Original: https://matwbn.icm.edu.pl/ksiazki/cm/cm9/cm9138.pdf
Correction: https://matwbn.icm.edu.pl/ksiazki/cm/cm12/cm12218.pdf
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.Schinzel
open Polynomial

private def hexBase (u v w z : ℤ) : ℤ[X] :=
  1+C u*X+C v*X^2+C w*X^3+C z*X^6+X^7

private def hexReverse (u v w z : ℤ) : ℤ[X] :=
  X^7+C u*X^6+C v*X^5+C w*X^4+C z*X+1

private theorem small_eight (u v w z : ℤ) :
    (hexBase u v w z * hexReverse u v w z).coeff 8 = u+u*v+v*w+z := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [hexBase,hexReverse,Finset.sum_range_succ,coeff_C_mul_X_pow,coeff_X_pow,coeff_one,coeff_X]
  ring

private theorem small_nine (u v w z : ℤ) :
    (hexBase u v w z * hexReverse u v w z).coeff 9 = v+u*w := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [hexBase,hexReverse,Finset.sum_range_succ,coeff_C_mul_X_pow,coeff_X_pow,coeff_one,coeff_X]
  ring

private theorem small_eleven (u v w z : ℤ) :
    (hexBase u v w z * hexReverse u v w z).coeff 11 = v*z+w := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [hexBase,hexReverse,Finset.sum_range_succ,coeff_C_mul_X_pow,coeff_X_pow,coeff_one,coeff_X]
  ring

private theorem small_twelve (u v w z : ℤ) :
    (hexBase u v w z * hexReverse u v w z).coeff 12 = u*z+v := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [hexBase,hexReverse,Finset.sum_range_succ,coeff_C_mul_X_pow,coeff_X_pow,coeff_one,coeff_X]
  ring

/-- The coefficient signs select the two exceptional middle exponents. -/
private theorem canonical_exception {a k : ℕ} {u v w z : ℤ} {G : ℤ[X]}
    (ha : 0 < a) (hk : 0 < k) (hkA : k < 7*a)
    (hu : u^2=1) (hv : v^2=1) (hw : w^2=1) (hz : z^2=1)
    (hshape : G = 1+C u*X^a+C v*X^(2*a)+C w*X^(3*a)+C z*X^(6*a)+X^(7*a))
    (hdeg : G.natDegree = 7*a) (htrail : G.natTrailingDegree = 0)
    (hprod : numerator (7*a) k * (numerator (7*a) k).mirror = G*G.mirror) :
    k = 2*a ∨ k = 5*a := by
  have hmirror := hex_mirror ha (by omega : a < 2*a) (by omega : 2*a < 3*a)
    (by omega : 3*a < 6*a) (by omega : 6*a < 7*a) hshape hdeg htrail
  have hsub₁ : 7*a-a = 6*a := by omega
  have hsub₂ : 7*a-2*a = 5*a := by omega
  have hsub₃ : 7*a-3*a = 4*a := by omega
  have hsub₄ : 7*a-6*a = a := by omega
  rw [hsub₁,hsub₂,hsub₃,hsub₄] at hmirror
  have hG : G = expand ℤ a (hexBase u v w z) := by
    rw [hshape]
    simp only [hexBase,map_add,map_mul,map_one,map_pow,expand_C,expand_X,← pow_mul]
    simp only [Nat.mul_comm]
  have hGm : G.mirror = expand ℤ a (hexReverse u v w z) := by
    rw [hmirror]
    simp only [hexReverse,map_add,map_mul,map_one,map_pow,expand_C,expand_X,← pow_mul]
    simp only [Nat.mul_comm]
  have hcoeff (j : ℕ) : (G*G.mirror).coeff (j*a) =
      (hexBase u v w z * hexReverse u v w z).coeff j := by
    rw [hGm,hG,← map_mul,coeff_expand_mul ha]
  have h8 : (G*G.mirror).coeff (8*a) = u+u*v+v*w+z :=
    (hcoeff 8).trans (small_eight u v w z)
  have h9 : (G*G.mirror).coeff (9*a) = v+u*w :=
    (hcoeff 9).trans (small_nine u v w z)
  have h11 : (G*G.mirror).coeff (11*a) = v*z+w :=
    (hcoeff 11).trans (small_eleven u v w z)
  have h12 : (G*G.mirror).coeff (12*a) = u*z+v :=
    (hcoeff 12).trans (small_twelve u v w z)
  have hsum : 1+u+v+w+z+1 = 0 := by
    have hh := congrArg (fun p : ℤ[X] => p.eval 1) hprod
    simp only [eval_mul,mirror_eval_one,numerator_eval_one,zero_mul] at hh
    have he : G.eval 1 = 0 := mul_self_eq_zero.mp hh.symm
    simpa only [hshape,eval_add,eval_one,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
      using he
  have hn8 := numerator_correlation_nonpos hk hkA ha (by omega : a < 7*a)
  have hn11 := numerator_correlation_nonpos hk hkA (by omega : 0 < 4*a) (by omega : 4*a < 7*a)
  have hn12 := numerator_correlation_nonpos hk hkA (by omega : 0 < 5*a) (by omega : 5*a < 7*a)
  rw [hprod,show 7*a+a=8*a by omega,h8] at hn8
  rw [hprod,show 7*a+4*a=11*a by omega,h11] at hn11
  rw [hprod,show 7*a+5*a=12*a by omega,h12] at hn12
  have hsign : u=1 ∧ v= -1 ∧ w= -1 ∧ z= -1 := by
    rcases sq_eq_one_iff.mp hu with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hv with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hw with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hz with rfl | rfl <;>
      norm_num at *
  obtain ⟨hu,hv,hw,hz⟩ := hsign
  have h := congrArg (fun p : ℤ[X] => p.coeff (9*a)) hprod
  rw [h9,show 9*a=7*a+2*a by omega,
    numerator_correlation_coeff hk hkA (by omega : 0 < 2*a) (by omega : 2*a < 7*a),
    hu,hv,hw] at h
  by_cases hk2 : k = 2*a
  · exact Or.inl hk2
  · by_cases hk5 : k = 5*a
    · exact Or.inr hk5
    · have hne : 7*a-k ≠ 2*a := by omega
      simp only [if_neg hk2,if_neg hne] at h
      norm_num at h

/-- Six-term reciprocal mates occur only in the exceptional degree-seven pattern. -/
theorem six_term_exception {A k a b c d : ℕ} {ε₁ ε₂ ε₃ ε₄ : ℤ} {G : ℤ[X]}
    (hk : 0 < k) (hkA : k < A) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hdA : d < A)
    (hε₁ : ε₁^2 = 1) (hε₂ : ε₂^2 = 1) (hε₃ : ε₃^2 = 1) (hε₄ : ε₄^2 = 1)
    (hshape : G = 1+C ε₁*X^a+C ε₂*X^b+C ε₃*X^c+C ε₄*X^d+X^A)
    (hdeg : G.natDegree = A) (htrail : G.natTrailingDegree = 0)
    (hprod : numerator A k * (numerator A k).mirror = G*G.mirror) :
    ∃ j, 0 < j ∧ A = 7*j ∧ (k = 2*j ∨ k = 5*j) := by
  have hp := hex_evenCounts hk hkA ha hab hbc hcd hdA hε₁ hε₂ hε₃ hε₄
    hshape hdeg htrail hprod
  obtain ⟨hA,hd,hbcases⟩ := support_shape ha hab hbc hcd hdA hp
  refine ⟨a,ha,hA,?_⟩
  rcases hbcases with ⟨hb,hc⟩ | ⟨hb,hc⟩
  · rw [hA,hb,hc,hd] at hshape
    rw [hA] at hkA hdeg hprod
    exact canonical_exception ha hk hkA hε₁ hε₂ hε₃ hε₄ hshape hdeg htrail hprod
  · have hmir := hex_mirror ha hab hbc hcd hdA hshape hdeg htrail
    have hmirshape : G.mirror =
        1+C ε₄*X^a+C ε₃*X^(2*a)+C ε₂*X^(3*a)+C ε₁*X^(6*a)+X^(7*a) := by
      rw [hmir,hA,hb,hc,hd]
      rw [show 7*a-a=6*a by omega,show 7*a-4*a=3*a by omega,
        show 7*a-5*a=2*a by omega,show 7*a-6*a=a by omega]
      ac_rfl
    have hmirprod : numerator (7*a) k * (numerator (7*a) k).mirror =
        G.mirror*G.mirror.mirror := by
      rw [mirror_mirror,mul_comm G.mirror,← hprod,hA]
    exact canonical_exception ha hk (by omega) hε₄ hε₃ hε₂ hε₁ hmirshape
      (by rw [mirror_natDegree,hdeg,hA])
      (by rw [mirror_natTrailingDegree,htrail]) hmirprod

end TaylorGalois.Schinzel

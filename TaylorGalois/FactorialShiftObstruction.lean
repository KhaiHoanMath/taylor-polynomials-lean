import TaylorGalois.FactorialNewtonDegree
import TaylorGalois.FactorialValuation

/-!
# A prime-power obstruction for shifted factorial denominators

Weighted coefficient minima give the local irreducibility lemma used in
the Schur--Filaseta arguments. Internal integer multipliers may vanish or
have nonzero prime-adic valuation: only a lower coefficient bound is used.
The factorial shift is arbitrary.
-/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial Finset Reciprocal Tail
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

/-- A factor of degree at most `A` has a horizontal minimum beginning at
zero when the original polynomial has all its nonconstant coefficients
strictly above the line of slope `-1/A` through its constant coefficient.
Consequently the original polynomial attains its minimum valuation before
its last `degree g` coefficients. -/
theorem factor_minimum_before_tail {f g : ℚ[X]} {A : ℕ}
    (hA : 0 < A) (h0 : f.coeff 0 ≠ 0) (h0v : padicValRat p (f.coeff 0)=0)
    (hw : ∀ j, 0 < j → f.coeff j ≠ 0 →
      0 < (A:ℤ)*padicValRat p (f.coeff j)+j)
    (hg : g ∣ f) (hdeg : g.natDegree ≤ A) :
    ∃ l, l ≤ f.natDegree-g.natDegree ∧ f.coeff l ≠ 0 ∧
      padicValRat p (f.coeff l) ≤ padicValRat p f.leadingCoeff := by
  have hf : f ≠ 0 := fun hz => h0 (by simp [hz])
  have Hs : WeightInterval (pOrder p) (a := A) (b := 1) f 0 0 0 := by
    refine ⟨h0,h0,?_,?_,?_,?_⟩
    · simp [coefficientWeight,pOrder,h0v]
    · simp [coefficientWeight,pOrder,h0v]
    · intro j hj
      by_cases hj0 : j=0
      · subst j; simp [coefficientWeight,pOrder,h0v]
      · simpa [coefficientWeight,pOrder] using (hw j (by omega) hj).le
    · intro j hj hjf
      simpa [coefficientWeight,pOrder] using hw j (by omega) hjf
  obtain ⟨q,he⟩ := hg
  have hg0 : g ≠ 0 := fun hz => hf (by rw [he,hz,zero_mul])
  have hq0 : q ≠ 0 := fun hz => hf (by rw [he,hz,mul_zero])
  have hgc : g.coeff 0 ≠ 0 := fun hz => h0 (by rw [he,mul_coeff_zero,hz,zero_mul])
  have hsum : g.natDegree+q.natDegree=f.natDegree := by
    rw [←natDegree_mul hg0 hq0,←he]
  obtain ⟨l,r,w,H⟩ := exists_weightInterval (v := pOrder p) (a := 1) (b := 0) f hf
  obtain ⟨L,R,W,Hg⟩ := exists_weightInterval (v := pOrder p) (a := 1) (b := 0) g hg0
  obtain ⟨L',R',W',Hq⟩ := exists_weightInterval (v := pOrder p) (a := 1) (b := 0) q hq0
  obtain ⟨Ls,Rs,Ws,Hgs⟩ := exists_weightInterval (v := pOrder p) (a := A) (b := 1) g hg0
  obtain ⟨Ls',Rs',Ws',Hqs⟩ := exists_weightInterval (v := pOrder p) (a := A) (b := 1) q hq0
  have Hprod := Hg.mul (by decide : (0:ℤ)<1) Hq
  have Hsprod := Hgs.mul (by exact_mod_cast hA : (0:ℤ)<A) Hqs
  rw [←he] at Hprod Hsprod
  have Hmin := H.unique Hprod
  have Hsmin := Hs.unique Hsprod
  have hRs : Rs=0 := by omega
  have hL : L=0 := by
    by_contra! hL
    have hLdeg := le_natDegree_of_ne_zero Hg.left_ne
    have hweight := Hgs.outside L (Or.inr (by omega)) Hg.left_ne
    have hconstant := Hgs.right_eq
    rw [hRs] at hconstant
    change (A:ℤ)*padicValRat p (g.coeff 0)+(1:ℤ)*0=Ws at hconstant
    change Ws < (A:ℤ)*padicValRat p (g.coeff L)+(1:ℤ)*L at hweight
    have hzero := Hg.outside 0 (Or.inl (by omega)) hgc
    have hleft := Hg.left_eq
    change W < (1:ℤ)*padicValRat p (g.coeff 0)+(0:ℤ)*0 at hzero
    change (1:ℤ)*padicValRat p (g.coeff L)+(0:ℤ)*L=W at hleft
    have hgap : padicValRat p (g.coeff L)+1 ≤ padicValRat p (g.coeff 0) := by omega
    have hLA : (L:ℤ) ≤ A := by exact_mod_cast hLdeg.trans hdeg
    have hA' : (0:ℤ) ≤ A := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hgap hA']
  have hLq := le_natDegree_of_ne_zero Hq.left_ne
  refine ⟨l,by omega,H.left_ne,?_⟩
  have hlead := H.lower f.natDegree (leadingCoeff_ne_zero.mpr hf)
  have hleft := H.left_eq
  simpa only [coefficientWeight,pOrder,one_mul,zero_mul,add_zero,coeff_natDegree] using
    hleft.trans_le hlead

/-- The shifted factorial points lie strictly above a line with denominator
`p-s-1`; this is enough for every factor degree below `p-s`. -/
theorem factorial_shift_weight_pos {s j : ℕ} (hs : s+1 < p) (hj : 0 < j)
    {v : ℤ} (hv : -(padicValNat p (j+s).factorial : ℤ) ≤ v) :
    0 < ((p-s-1:ℕ):ℤ)*v+j := by
  have hleg := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p
    (by omega : j+s ≠ 0)
  have he : p-1=(p-s-1)+s := by omega
  have hsmall : (p-s-1)*padicValNat p (j+s).factorial < j := by
    by_cases hz : padicValNat p (j+s).factorial=0
    · simp [hz,hj]
    · have hpos : 1 ≤ padicValNat p (j+s).factorial := by omega
      have hm := Nat.mul_le_mul_left s hpos
      rw [he,add_mul] at hleg
      omega
  have hsmall' : ((p-s-1:ℕ):ℤ)*(padicValNat p (j+s).factorial : ℤ) < j :=
    by exact_mod_cast hsmall
  have hA : (0:ℤ) ≤ (p-s-1:ℕ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hv hA]

/-- The local Schur--Filaseta obstruction for an arbitrary factorial shift.
The valuation of the leading coefficient cannot be smaller than the
factorial lower bound before a factor's final block. -/
theorem factorial_shift_factor_obstruction {f g : ℚ[X]} {s : ℕ}
    (h0 : f.coeff 0 ≠ 0) (h0v : padicValRat p (f.coeff 0)=0)
    (hv : ∀ j, f.coeff j ≠ 0 →
      -(padicValNat p (j+s).factorial : ℤ) ≤ padicValRat p (f.coeff j))
    (hg : g ∣ f) (hk : 0 < g.natDegree) (hpk : g.natDegree+s < p) :
    -(padicValNat p (f.natDegree-g.natDegree+s).factorial : ℤ) ≤
      padicValRat p f.leadingCoeff := by
  have hs : s+1 < p := by omega
  obtain ⟨l,hl,hln,hval⟩ := factor_minimum_before_tail (p := p)
    (A := p-s-1) (by omega) h0 h0v
    (fun j hj hfj => factorial_shift_weight_pos hs hj (hv j hfj)) hg (by omega)
  have hmono := factorial_valuation_mono (p := p) (Nat.add_le_add_right hl s)
  have hcoeff := hv l hln
  omega

end TaylorGalois.Factorial

import TaylorGalois.FactorialNewtonDegree
import TaylorGalois.FactorialValuation
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Associated

/-!
# Schur's obstruction with gaps in the support

The internal coefficients may vanish. Every coefficient that remains has
the reciprocal-factorial valuation. This includes signed arithmetic
subsections of the exponential series after expansion of the variable.
-/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial Finset Reciprocal Tail
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

/-- Schur's small-factor obstruction needs only the valuations on the
support; no consecutive-support assumption is required. -/
theorem small_factor_degree_le_mod_of_support {f g : ℚ[X]}
    (h0 : f.coeff 0 ≠ 0)
    (hv : ∀ j, f.coeff j ≠ 0 → padicValRat p (f.coeff j)=-(padicValNat p j.factorial : ℤ))
    (hg : g ∣ f) (hgp : g.natDegree < p) : g.natDegree ≤ f.natDegree % p := by
  let n := f.natDegree
  have hp := (Fact.out : p.Prime)
  have hA : 0 < p-1 := by have := hp.two_le; omega
  have h0v : padicValRat p (f.coeff 0)=0 := by simpa using hv 0 h0
  have hf : f ≠ 0 := fun hz => h0 (by simp [hz])
  have hfn : f.coeff n ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hweight (j : ℕ) (hj : f.coeff j ≠ 0) (hj0 : j ≠ 0) :
      0 < coefficientWeight (pOrder p) (a := (p-1 : ℕ)) (b := 1) f j := by
    have hb := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hj0
    have hb' : ((p-1 : ℕ) : ℤ)*padicValNat p j.factorial < j := by exact_mod_cast hb
    change 0 < ((p-1 : ℕ) : ℤ)*padicValRat p (f.coeff j)+(1 : ℤ)*j
    rw [hv j hj]
    linarith
  have Hs : WeightInterval (pOrder p) (a := (p-1 : ℕ)) (b := 1) f 0 0 0 := by
    refine ⟨h0,h0,?_,?_,?_,?_⟩
    · change ((p-1 : ℕ) : ℤ)*padicValRat p (f.coeff 0)+(1 : ℤ)*0=0
      simp [h0v]
    · change ((p-1 : ℕ) : ℤ)*padicValRat p (f.coeff 0)+(1 : ℤ)*0=0
      simp [h0v]
    · intro j hj
      by_cases hj0 : j=0
      · subst j
        change 0 ≤ ((p-1 : ℕ) : ℤ)*padicValRat p (f.coeff 0)+(1 : ℤ)*0
        simp [h0v]
      · exact (hweight j hj hj0).le
    · intro j hj hjf
      exact hweight j hjf (by omega)
  obtain ⟨l,r,w,H⟩ := exists_weightInterval (v := pOrder p) (a := 1) (b := 0) f hf
  have hrn : r ≤ n := le_natDegree_of_ne_zero H.right_ne
  have hwn : w=-(padicValNat p n.factorial : ℤ) := by
    have hle : w ≤ padicValRat p (f.coeff n) := by
      simpa [coefficientWeight,pOrder] using H.lower n hfn
    have he : padicValRat p (f.coeff r)=w := by
      simpa [coefficientWeight,pOrder] using H.right_eq
    rw [hv n hfn] at hle
    rw [hv r H.right_ne] at he
    have hmono := factorial_valuation_mono (p := p) hrn
    omega
  have hr : r=n := by
    by_contra h
    have hlt : w < padicValRat p (f.coeff n) := by
      simpa [coefficientWeight,pOrder] using H.outside n (Or.inr (by omega)) hfn
    rw [hwn,hv n hfn] at hlt
    omega
  have hl : p*(n/p) ≤ l := by
    by_contra! h
    have hlt := factorial_valuation_lt_before_last_block (p := p) h
    have he : padicValRat p (f.coeff l)=w := by
      simpa [coefficientWeight,pOrder] using H.left_eq
    rw [hv l H.left_ne,hwn] at he
    omega
  obtain ⟨q,he⟩ := hg
  have hg0 : g ≠ 0 := fun hz => hf (by rw [he,hz,zero_mul])
  have hq0 : q ≠ 0 := fun hz => hf (by rw [he,hz,mul_zero])
  have hgc : g.coeff 0 ≠ 0 := fun hz => h0 (by rw [he,mul_coeff_zero,hz,zero_mul])
  have hgl : g.coeff g.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have hsum : g.natDegree+q.natDegree=n := by rw [←natDegree_mul hg0 hq0,←he]
  obtain ⟨L,R,W,Hg⟩ := exists_weightInterval (v := pOrder p) (a := 1) (b := 0) g hg0
  obtain ⟨L',R',W',Hq⟩ := exists_weightInterval (v := pOrder p) (a := 1) (b := 0) q hq0
  obtain ⟨Ls,Rs,Ws,Hgs⟩ := exists_weightInterval (v := pOrder p)
    (a := (p-1 : ℕ)) (b := 1) g hg0
  obtain ⟨Ls',Rs',Ws',Hqs⟩ := exists_weightInterval (v := pOrder p)
    (a := (p-1 : ℕ)) (b := 1) q hq0
  rw [he] at H Hs
  have HH := H.unique (Hg.mul (by decide) Hq)
  have HHs := Hs.unique (Hgs.mul (by exact_mod_cast hA) Hqs)
  have hRs : Rs=0 := by omega
  have hR : R=g.natDegree := by
    have hgR := le_natDegree_of_ne_zero Hg.right_ne
    have hqR := le_natDegree_of_ne_zero Hq.right_ne
    omega
  have hval : padicValRat p (g.coeff 0) ≤ padicValRat p (g.coeff g.natDegree) := by
    by_cases hgdeg : g.natDegree=0
    · simp [hgdeg]
    have hs := Hgs.outside g.natDegree (Or.inr (by omega)) hgl
    have hew := Hgs.right_eq
    rw [hRs] at hew
    change ((p-1 : ℕ) : ℤ)*padicValRat p (g.coeff 0)+(1 : ℤ)*0=Ws at hew
    change Ws < ((p-1 : ℕ) : ℤ)*padicValRat p (g.coeff g.natDegree)+(1 : ℤ)*g.natDegree at hs
    have hag : (g.natDegree : ℤ) ≤ (p-1 : ℕ) := by exact_mod_cast (show g.natDegree ≤ p-1 by omega)
    have haZ : (0 : ℤ) < (p-1 : ℕ) := by exact_mod_cast hA
    by_contra! hbad
    have hbad' : padicValRat p (g.coeff g.natDegree)+1 ≤ padicValRat p (g.coeff 0) := by omega
    nlinarith [mul_le_mul_of_nonneg_left hbad' haZ.le]
  have hW : W=padicValRat p (g.coeff g.natDegree) := by
    have hew := Hg.right_eq
    rw [hR] at hew
    simpa [coefficientWeight,pOrder] using hew.symm
  have hL : L=0 := by
    by_contra! h
    have hs : W < padicValRat p (g.coeff 0) := by
      simpa [coefficientWeight,pOrder] using Hg.outside 0 (Or.inl (by omega)) hgc
    rw [hW] at hs
    omega
  have hLq := le_natDegree_of_ne_zero Hq.left_ne
  have hmod := Nat.mod_add_div n p
  change g.natDegree ≤ n%p
  omega

omit [Fact p.Prime] in
/-- The Schur irreducibility argument for arbitrary gaps, isolated from
its consecutive-integer prime supply. -/
theorem irreducible_of_support_valuations
    (hSylvester : ∀ {N r : ℕ}, 0 < r → r < N →
      ∃ p : ℕ, p.Prime ∧ r < p ∧ p ∣ N.ascFactorial r)
    {f : ℚ[X]} (hn : 0 < f.natDegree) (h0 : f.coeff 0 ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → ∀ j, f.coeff j ≠ 0 →
      padicValRat p (f.coeff j)=-(padicValNat p j.factorial : ℤ)) : Irreducible f := by
  have hf : f ≠ 0 := fun hz => h0 (by simp [hz])
  have nofactor {g : ℚ[X]} (hg : g ∣ f) (hgp : 0 < g.natDegree)
      (hg2 : 2*g.natDegree ≤ f.natDegree) : False := by
    let a := g.natDegree
    let n := f.natDegree
    obtain ⟨p,hp,hpa,hpd⟩ := hSylvester (N := n-a+1) (r := a) hgp (by omega)
    rw [Nat.ascFactorial_eq_prod_range] at hpd
    obtain ⟨i,hi,hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => n-a+1+i)).mp hpd
    have hi' : i < a := mem_range.mp hi
    let u := n-a+1+i
    have hu : u ≤ n := by dsimp [u]; omega
    have hdelta : n-u < a := by dsimp [u]; omega
    have humod : u%p=0 := Nat.mod_eq_zero_of_dvd hpi
    have hmod : n%p=n-u := by
      calc
        n%p=(u+(n-u))%p := by congr 1; omega
        _=(n-u)%p := by rw [Nat.add_mod,humod,zero_add,Nat.mod_mod]
        _=n-u := Nat.mod_eq_of_lt (by omega)
    let : Fact p.Prime := ⟨hp⟩
    have hsmall := small_factor_degree_le_mod_of_support (p := p) h0 (hv p hp) hg hpa
    change a ≤ n%p at hsmall
    rw [hmod] at hsmall
    omega
  refine ⟨?_,?_⟩
  · intro hu
    have hz := natDegree_eq_zero_of_isUnit hu
    omega
  · intro g q he
    have hg0 : g ≠ 0 := fun hz => hf (by rw [he,hz,zero_mul])
    have hq0 : q ≠ 0 := fun hz => hf (by rw [he,hz,mul_zero])
    by_cases hg : g.natDegree=0
    · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hg0,hg]; simp))
    by_cases hq : q.natDegree=0
    · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq0,hq]; simp))
    have hsum : g.natDegree+q.natDegree=f.natDegree := by rw [←natDegree_mul hg0 hq0,←he]
    rcases le_total g.natDegree q.natDegree with hle | hle
    · exact (nofactor ⟨q,he⟩ (by omega) (by omega)).elim
    · exact (nofactor (g := q) ⟨g,he.trans (mul_comm _ _)⟩ (by omega) (by omega)).elim

end TaylorGalois.Factorial

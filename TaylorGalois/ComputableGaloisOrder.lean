import TaylorGalois.ComputableGaloisOrderChecker

/-!
# Total exact Galois-order and separability computation

The unbounded search is proved to terminate for every polynomial code.
For nonzero polynomials it returns the exact group order; the zero
polynomial is assigned order zero and is correctly marked nonseparable.
-/

namespace TaylorGalois.Frequency.Programs.GaloisOrderCode
open PolynomialCode CertificateCode CertificateSearch GaloisCode

def certificate (P : PolynomialCode) : Packet := searchTotal check check_complete P

def result (P : PolynomialCode) (c : Packet) : Bool × ℕ :=
  bif zeroTest P then (false,0)
  else (distinct P (integerLift c.1) c.2.1,degree (integerLift c.1))

theorem result_primrec : Primrec₂ result := by
  change Primrec (fun p : PolynomialCode × Packet => result p.1 p.2)
  unfold result
  fun_prop

def summary (P : PolynomialCode) : Bool × ℕ := result P (certificate P)

theorem certificate_computable : Computable certificate :=
  searchTotal_computable check_primrec.to_comp check_complete

theorem summary_computable : Computable summary :=
  result_primrec.to_comp.comp Computable.id certificate_computable

theorem summary_separable (P : PolynomialCode) :
    (summary P).1=true ↔ (value P).Separable := by
  by_cases hp : value P=0
  · simp [summary,result,(zeroTest_iff P).mpr hp,hp,Polynomial.not_separable_zero]
  have hz : zeroTest P=false := Bool.eq_false_iff.mpr ((zeroTest_iff P).not.mpr hp)
  have hc := check_sound P (certificate P) hp (searchTotal_spec check check_complete P)
  simpa only [summary,result,hz,Bool.cond_false] using hc.2

theorem summary_order (P : PolynomialCode) (hp : value P≠0) :
    (summary P).2=Nat.card (value P).Gal := by
  have hz : zeroTest P=false := Bool.eq_false_iff.mpr ((zeroTest_iff P).not.mpr hp)
  have hc := check_sound P (certificate P) hp (searchTotal_spec check check_complete P)
  simpa only [summary,result,hz,Bool.cond_false] using hc.1

end TaylorGalois.Frequency.Programs.GaloisOrderCode

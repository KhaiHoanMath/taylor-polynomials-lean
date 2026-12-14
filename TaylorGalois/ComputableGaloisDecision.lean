import TaylorGalois.ComputableGaloisChecker

/-!
# A total verified decision of rational full symmetry

The unbounded search enumerates finite positive and negative certificates.
Both soundness and completeness have been proved. Its output is therefore
computable without a Galois-decision oracle or supplied completeness
hypothesis. No runtime bound is asserted.
-/

namespace TaylorGalois.Frequency.Programs.GaloisCode
open CertificateSearch

def certificate (P : PolynomialCode) : Packet :=
  searchTotal check check_complete P

/-- True precisely for a separable polynomial with the full symmetric
permutation action on its actual roots over the rationals. -/
def symmetricTest (P : PolynomialCode) : Bool := (certificate P).1

theorem certificate_computable : Computable certificate :=
  searchTotal_computable check_primrec.to_comp check_complete

theorem symmetricTest_computable : Computable symmetricTest :=
  Computable.fst.comp certificate_computable

theorem symmetricTest_iff (P : PolynomialCode) :
    symmetricTest P=true ↔ GaloisModel.Symmetric (PolynomialCode.value P) :=
  check_sound P (certificate P) (searchTotal_spec check check_complete P)

end TaylorGalois.Frequency.Programs.GaloisCode

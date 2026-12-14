import TaylorGalois.ComputableGaloisDecision

/-!
# Kernel-checked examples of two-sided Galois certificates

These examples check concrete packets, including the rejection of a false
negative certificate. They do not execute the unbounded certificate search.
-/

namespace TaylorGalois.Frequency.Programs.GaloisCode.Examples
open PolynomialCode RationalCode

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def zero : RationalCode := ((0,0),0)
private def one : RationalCode := ((1,0),0)
private def negOne : RationalCode := ((0,1),0)
private def negTwo : RationalCode := ((0,2),0)
private def x : PolynomialCode := [zero,one]
private def negX : PolynomialCode := [zero,negOne]

/-- The two roots of `X² - 2` are interchanged by `α ↦ -α`. -/
def quadratic : PolynomialCode := [negTwo,zero,one]

def quadraticPacket : Packet :=
  (true,quadratic,[x,negX],[[x,negX],[negX,x]])

theorem quadratic_passes : check quadratic quadraticPacket=true := by decide

/-- The positive checker certifies the actual full Galois action. -/
theorem quadratic_symmetric : GaloisModel.Symmetric (value quadratic) :=
  (check_sound quadratic quadraticPacket quadratic_passes).mp rfl

/-- Relabeling the same root-containing field as a negative certificate
is rejected: its degree equals `2!`, rather than falling below it. -/
theorem false_quadratic_negative_rejected :
    check quadratic (false,quadratic,[x,negX],[])=false := by decide

/-- `X³-1` splits in the quadratic cyclotomic field. -/
def cubic : PolynomialCode := [negOne,zero,zero,one]

def cubicPacket : Packet :=
  (false,[one,one,one],[[one],x,[zero,zero,one]],[])

theorem cubic_passes : check cubic cubicPacket=true := by decide

theorem cubic_not_symmetric : ¬GaloisModel.Symmetric (value cubic) := by
  intro h
  have := (check_sound cubic cubicPacket cubic_passes).mpr h
  cases this

/-- The repeated-root branch also works when the auxiliary-field degree
is not below `2!`; containment alone never justifies degree equality. -/
theorem repeated_root_passes :
    check [zero,zero,one] (false,quadratic,[[],[]],[])=true := by decide

theorem zero_negative_passes : check [] (false,[],[],[])=true := by decide

theorem zero_positive_rejected : check [] (true,[],[],[])=false := by decide

/-- Constant nonzero polynomials have the full trivial root action. -/
theorem constant_positive_passes : check [one] (true,x,[],[])=true := by decide

end TaylorGalois.Frequency.Programs.GaloisCode.Examples

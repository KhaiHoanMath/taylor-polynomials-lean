import TaylorGalois.ComputableGaloisClassification
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Field.ZMod

/-!
# Exact-order and alternating-label certificate examples

Concrete finite packets are reduced by the kernel. In particular the
cyclic cubic has exact order three and the full alternating action.
No unbounded certificate search is executed in these tests.
-/

namespace TaylorGalois.Frequency.Programs.GaloisOrderCode.Examples
open PolynomialCode Polynomial

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private def z : RationalCode := ((0,0),0)
private def o : RationalCode := ((1,0),0)
private def negOne : RationalCode := ((0,1),0)
private def negTwo : RationalCode := ((0,2),0)
private def negThree : RationalCode := ((0,3),0)
private def two : RationalCode := ((2,0),0)
private def x : PolynomialCode := [z,o]
private def negX : PolynomialCode := [z,negOne]

def quadratic : PolynomialCode := [negTwo,z,o]

def quadraticPacket : Packet := (quadratic,[x,negX],[x,negX])

/-- `X³-3X-1` and its three conjugate roots in a primitive cubic model. -/
def cyclicCubic : PolynomialCode := [negOne,negThree,z,o]

def cyclicRoots : List PolynomialCode := [x,[two,z,negOne],[negTwo,negOne,o]]

def cyclicPacket : Packet := (cyclicCubic,cyclicRoots,cyclicRoots)

private theorem cyclic_integer_irreducible :
    irreducibleIntegerTest cyclicCubic=true := by
  have hmQ : (value (integerLift cyclicCubic)).Monic :=
    (monicTest_iff _).mp (by decide)
  rw [integerLift_value] at hmQ
  have hm : (integerValue cyclicCubic).Monic :=
    (FaithfulSMul.algebraMap_injective ℤ ℚ).monic_map_iff.mpr hmQ
  have hd : (integerValue cyclicCubic).natDegree=3 := by
    have hh : degree (integerLift cyclicCubic)=3 := by decide
    rwa [degree_eq,integerLift_value,hm.natDegree_map] at hh
  refine (irreducibleIntegerTest_iff _).mpr ⟨hm,?_⟩
  apply hm.isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ hm
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [hm.natDegree_map,hd]
    decide
  have hn : ∀ y : ZMod 2, ¬(-1+y*(-3+y*y)=0) := by decide
  intro y
  simpa [cyclicCubic,integerValue,negOne,negThree,z,o,IsRoot,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_neg,
    Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_C] using hn y

theorem quadratic_order_passes : check quadratic quadraticPacket=true := by decide

/-- An auxiliary degree cannot certify the group order without that many
distinct induced root actions. -/
theorem duplicate_actions_rejected : check quadratic (quadratic,[x,negX],[x,x])=false := by decide

private theorem check_of_parts (P M : PolynomialCode) (e w : List PolynomialCode)
    (hi : irreducibleIntegerTest M=true)
    (hl : CertificateCode.listingTest (integerLift M) P e=true)
    (ha : actions P (integerLift M) e w=true) :
    check P (M,e,w)=true := by
  simp only [check,Bool.or_eq_true,Bool.and_eq_true]
  exact Or.inr ⟨hi,hl,ha⟩

theorem cyclic_order_passes : check cyclicCubic cyclicPacket=true :=
  check_of_parts cyclicCubic cyclicCubic cyclicRoots cyclicRoots
    cyclic_integer_irreducible (by decide) (by decide)

private theorem cyclic_ne_zero : value cyclicCubic≠0 := by
  intro h
  have hh := (zeroTest_iff cyclicCubic).mpr h
  have hz : zeroTest cyclicCubic=false := by decide
  simp [hz] at hh

/-- The finite packet proves the exact order of the actual Galois group. -/
theorem cyclic_group_order : Nat.card (value cyclicCubic).Gal=3 := by
  have hc := (check_sound cyclicCubic cyclicPacket cyclic_ne_zero cyclic_order_passes).1
  exact hc.symm.trans (by decide)

theorem cyclic_alternating : GaloisModel.Alternating (value cyclicCubic) := by
  have hc := check_sound cyclicCubic cyclicPacket cyclic_ne_zero cyclic_order_passes
  have hd : GaloisCode.distinct cyclicCubic (integerLift cyclicPacket.1) cyclicPacket.2.1=true := by decide
  have hs := hc.2.mp hd
  have hn : 2≤(value cyclicCubic).natDegree := by rw [← degree_eq];decide
  refine ⟨hs,(GaloisModel.alternating_iff_card hs hn).mpr ?_⟩
  rw [cyclic_group_order,← degree_eq]
  decide

/-- The total verified classifier therefore returns the alternating label. -/
theorem cyclic_alternating_label : alternatingTest cyclicCubic=true :=
  (alternatingTest_iff cyclicCubic).mpr cyclic_alternating

/-- A repeated-root polynomial still receives its exact (trivial) group
order, while the independent root-list test rejects separability. -/
theorem repeated_exact_order_passes : check [z,z,o] (x,[[],[]],[[]])=true := by decide

theorem repeated_not_distinct : GaloisCode.distinct [z,z,o] x [[],[]]=false := by decide

end TaylorGalois.Frequency.Programs.GaloisOrderCode.Examples

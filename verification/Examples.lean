import TaylorGalois

/-!
# Executable checks

These run Lean's evaluator. The correctness proofs and their axiom audit
are independent of these small regression tests.
-/

namespace Checks
open TaylorGalois.Binomial.CountField.Enumeration
open TaylorGalois.Prescription.Effective

/-- Basis 1 of the rational integers. -/
def rational : Table 1 := fun _ => 1

/-- Multiplication by 1 and by the generator with square -d. -/
def quadratic (d : ℤ) : Table 2 := fun i =>
  if i = 0 then 1 else !![0,-d;1,0]

#guard enumerate rational = {(0,1)}
#guard enumerate (quadratic 1) = {(0,1),(1,1)}
#guard enumerate (quadratic 5) = {(0,1),(1,5)}
#guard evaluate rational 1 2 999 = 1415/2002
#guard evaluate (quadratic 5) 1 2 100 = 1038/1015
#guard vanishes rational (-1) 2
#guard !vanishes rational 1 2
-- At s = -1/2, symmetry is eventual over ℚ and ℚ(i).
-- Over ℚ(√3) the positive class 3 contributes at degrees 2 mod 4.
#guard vanishes (quadratic 1) (-1) 2
#guard !vanishes (quadratic (-3)) (-1) 2
#guard alternatingTest rational 1 2 4
#guard !alternatingTest rational 1 2 10
#guard alternatingTest rational 1 2 12
#guard alternatingTest (quadratic 5) 1 2 2

-- Compare X²+1 and (X+1)².
#guard irreducibleTest (build 3 (fun i => if i = 1 then (0:ℤ) else 1))
#guard !irreducibleTest (build 3 (fun i => if i = 1 then (2:ℤ) else 1))

-- The degree cutoff rounds a rational radius up.
#guard diskDegree (5/2) 1 = 3
#guard ((diskPolynomial (fun n => (n+1:ℚ)) (5/2) 1).coeff 3) = 4
#guard ((diskPolynomial (fun n => (n+1:ℚ)) (5/2) 1).coeff 4) = 0

theorem smallBounds : ValidApprox (fun _ _ => 1/16) :=
  ⟨fun _ => 1/16, by intros; simp, by intros; norm_num⟩

#guard precision (fun _ _ => 1/16) smallBounds 2 (by decide) = 6
#guard (List.range 3).map (realizeLabels (fun _ => true)) = [1,1,1/36]
#guard (List.range 3).map (coefficientsQ (fun _ => false) (fun _ _ => 1/16) smallBounds) =
  [1,1,1/17424]
#guard (approximateDisk (fun _ => false) (fun _ _ => 1/16) smallBounds 2 1).coeff 2 = 1/17424
#guard (List.range 6).map (TaylorGalois.Frequency.singleLabels (fun _ => 1/2)) =
  [false,false,true,false,true,false]

end Checks

/- A certificate in ℚ(√2) for the quadratic step. The last two tests
deliberately supply the identity instead of a swap and a bound below
the proposed coefficient, respectively. -/
open TaylorGalois.Prescription.Effective Polynomial

namespace CertificateTest

def t : ℚ := 73/1444

def minPoly : ℤ[X] := minus (mono 2 1) (rat 2)

def rowRoot (j : ℕ) : ℚ[X] :=
  plus (rat (-1/2)) (mono 1 (if j = 0 then 6/19 else -6/19))

def stage : StagePacket 2 :=
  ⟨minPoly,
    fun i j => if i.val = 0 then rowRoot j.val else rat (-t),
    fun i j => rat (if i.val = 0 then if j.val = 0 then -1/38 else -73/114 else -t/2)⟩

def swaps (pass : Bool) : SwapPacket (updateAt (fun _ => 1) 1 t) 1 :=
  ⟨minPoly,
    fun i j => if i.isSome then times (rat t⁻¹) (rowRoot j.val) else rat (-j.val:ℚ),
    fun _ j k => mono 1 (if !pass || j.val == k.val then 1 else -1)⟩

def packet (pass : Bool) : Packet (fun _ => 1) 1 := ⟨t,0,stage,swaps pass⟩

#guard decide (validStage (updateAt (fun _ => 1) 1 t) 2 stage)
#guard decide (validSwaps (updateAt (fun _ => 1) 1 t) 1 0 (swaps true))
#guard decide (good (fun _ => true) (fun _ => 1) 1 (1/16) (packet true))
#guard !decide (good (fun _ => true) (fun _ => 1) 1 (1/16) (packet false))
#guard !decide (good (fun _ => true) (fun _ => 1) 1 (1/32) (packet true))

end CertificateTest

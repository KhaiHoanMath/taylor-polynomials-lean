import Init

/-!
# Integer bounds for the discrete Fourier transform at denominator 210

All computations below use kernel reduction. The packed natural numbers
are only witnesses. The proof checks a local product-to-sum identity at
every pair of half-indices and both starting values. The companion
module turns these integer identities into certified bounds for cosines.
-/

namespace TaylorGalois.Fourier26

def scale : Nat := 1000000000000

/-- Pack the entries for inexpensive random access during kernel reduction. -/
private def pack (base : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => a + base * pack base t

/-- Candidates for scale times the cosine at angles 0 to π/2, step π/210. -/
private def quarter : Nat := pack 1099511627776
  [1000000000000, 999888101810, 999552432284, 998993066541, 998210129768, 997203797181,
   995974293995, 994521895368, 992846926342, 990949761768, 988830826225, 986490593924,
   983929588599, 981148383394, 978147600734, 974927912182, 971490038293, 967834748451,
   963962860696, 959875241543, 955572805786, 951056516295, 946327383799, 941386466661,
   936234870640, 930873748644, 925304300474, 919527772551, 913545457643, 907358694568,
   900968867902, 894377407666, 887585789005, 880595531857, 873408200617, 866025403784,
   858448793602, 850680065687, 842720958654, 834573253721, 826238774316, 817719385664,
   809016994375, 800133548011, 791071034656, 781831482468, 772416959225, 762829571862,
   753071466004, 743144825477, 733051871830, 722794863827, 712376096951, 701797902884,
   691062648987, 680172737771, 669130606359, 657938725940, 646599601216, 635115769842,
   623489801859, 611724299115, 599821894688, 587785252292, 575617065686, 563320058064,
   550896981452, 538350616091, 525683769811, 512899277406, 500000000000, 486988824404,
   473868662473, 460642450451, 447313148316, 433883739118, 420357228310, 406736643076,
   393025031654, 379225462653, 365341024366, 351374824081, 337329987383, 323209657454,
   309016994375, 294755174411, 280427389306, 266036845567, 251586763745, 237080377715,
   222520933956, 207911690818, 193255917796, 178556894799, 163817911415, 149042266176,
   134233265818, 119394224540, 104528463268, 89639308903, 74730093586, 59804153945,
   44864830351, 29915466169, 14959407015, 0]

/-- Reflect the first quadrant and add the scale to make all entries unsigned. -/
def digit (k : Nat) : Nat :=
  let r := min k (420-k)
  let a := (quarter >>> (40 * min r (210-r))) % 1099511627776
  if r ≤ 105 then scale + a else scale - a

/-- Ten times one plus the even dual weight on half the frequency grid. -/
private def dualDigits : Nat := pack 32
  [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 3, 0, 0, 0, 0, 0, 0, 0, 12,
   20, 20, 20, 20, 20, 20, 20, 12, 0, 0, 0, 0, 0, 0, 0, 6, 20, 20, 20, 20, 20,
   20, 20, 17, 0, 0, 0, 0, 0, 0, 0, 1, 20, 20, 20, 20, 20, 20, 20, 20, 0, 0,
   0, 0, 0, 0, 0, 0, 18, 20, 20, 20, 20, 20, 20, 20, 4, 0, 0, 0, 0, 0, 0,
   0, 15, 20, 20, 20, 20, 20, 20, 20, 7, 0, 0, 0, 0, 0, 0, 0, 11, 20, 20, 20,
   20]

def dual (t : Nat) : Nat :=
  (dualDigits >>> (5 * min t (210-t))) % 32

def weight (j : Nat) : Nat := (j+1) * (26-j)

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

/-- Check the entries from 0 to n-1. -/
def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every f n && f n

theorem each {n : Nat} {f : Nat → Bool} (h : every f n = true) {j : Nat} (hj : j < n) :
    f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    by_cases he : j = n
    · exact he.symm ▸ h.2
    · exact ih h.1 (by omega)

def checkDigit (i : Nat) : Bool :=
  let a := digit (i / 2)
  let b := digit ((i+1) / 2)
  let u := scale * (digit i + digit (i % 2) + 2*a + 2*b)
  let v := 2*a*b + 4*scale*scale
  decide (digit i ≤ 2*scale) && decide (u ≤ v + 5*scale) && decide (v ≤ u + 5*scale)

theorem digit_zero : digit 0 = 2000000000000 := by decide +kernel
theorem digit_one : digit 1 = 1999888101810 := by decide +kernel
theorem weights_total : total weight 13 = 1638 := by decide +kernel

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem digit_cert : every checkDigit 420 = true := by decide +kernel

def raw (t : Nat) : Nat :=
  total (fun j => weight j * digit (((25-2*j)*t) % 420)) 13

/-- Radius in units of 1638 * scale, including the cosine error. -/
def radius (t : Nat) : Nat :=
  (raw t - 1638*scale) + (1638*scale - raw t) + 1638*20000000

def majorant (q l : Nat) : Nat :=
  total (fun k => radius ((210 / q) * k + q*l)) q

def checkBlock (q l : Nat) : Bool :=
  let x := majorant q l
  let den := 1638*scale
  if q == 210 then decide (5*x < 72*den)
  else decide (100*x*x < 51*q*den*den)

def checkDivisor (q : Nat) : Bool :=
  if 1 < q ∧ 210 % q = 0 then every (checkBlock q) (210 / q) else true

theorem upper_cert : every checkDivisor 211 = true := by decide +kernel

def dualLeft (j t : Nat) : Nat :=
  dual t * digit ((2*j*t) % 420) + 10*scale

def dualRight (j t : Nat) : Nat :=
  10*digit ((2*j*t) % 420) + dual t * scale

def checkDual (j : Nat) : Bool :=
  decide (146*scale + 210*10*20000000 + total (dualRight j) 210 < total (dualLeft j) 210)

theorem dual_range : every (fun t => decide (dual t ≤ 20)) 210 = true := by decide +kernel

theorem dual_cert : every checkDual 13 = true := by decide +kernel

end TaylorGalois.Fourier26

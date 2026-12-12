import TaylorGalois.SekiBiasWeights
import TaylorGalois.WindowHighVal

/-!
# A finite weight certificate for modulus five

The list below compares two Chebyshev ratios at scales N and N/2.
The four error thresholds are 10, 14, 23 and 150. For each of the
four nonzero residues, the signed weight is checked exactly below
the last threshold. Beyond it a uniform bound follows by counting
the terms that can contribute negatively for that residue.
-/

namespace TaylorGalois.Primes.Five
open High

def weights : List Item :=
  [(2,1,2,1), (2,1,3,1), (2,1,4,1), (4,2,1,2), (4,2,3,4),
  (2,3,2,1), (2,3,2,3), (2,3,2,4), (2,4,1,3), (2,4,2,3),
  (2,4,4,3), (5,6,3,1), (2,6,4,2), (1,7,3,1), (4,7,3,2),
  (2,10,1,4), (1,10,2,3), (2,11,1,3), (1,11,2,3), (1,12,1,3),
  (3,12,1,4), (2,13,2,4), (1,14,1,2), (2,14,1,4), (2,15,4,1),
  (1,15,4,3), (5,22,4,3), (1,23,2,1)]

theorem weights_valid : Valid weights := by decide +kernel

theorem weights_size : size weights = 62 := by decide +kernel

def fee (t : ℕ) : ℤ :=
  (if 10 ≤ t then 2 else 0) + (if 14 ≤ t then 1 else 0) +
    (if 23 ≤ t then 7 else 0) + (if 150 ≤ t then 24 else 0)

def reward (r t : ℕ) : ℤ := if t = 1 ∧ r = 1 then 8 else 0

private theorem lowPenalty : ∀ r : Fin 5, Good r → penalty r weights ≤ 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem checkWeights : ∀ t : Fin 150, ∀ r : Fin 5, Good r →
    2 * High.slope t.val ≤ 2 * High.slope (t.val/2) + score r t weights + fee t + reward r t := by
  decide +kernel

theorem certificate {r : ℕ} (hr : Good r) (t : ℕ) :
    2 * High.slope t ≤ 2 * High.slope (t/2) + score r t weights + fee t + reward r t := by
  by_cases ht : t < 150
  · exact checkWeights ⟨t,ht⟩ ⟨r,hr.2⟩ hr
  have hp : penalty r weights ≤ 32 := lowPenalty ⟨r,hr.2⟩ hr
  have := score_lb r t weights
  have := (slope_control t).1.2
  have := (slope_control (t/2)).1.1
  unfold fee reward
  split_ifs <;> omega

end TaylorGalois.Primes.Five


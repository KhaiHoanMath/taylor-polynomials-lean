import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime pairs for an unconditional range of Galois groups

Whenever j and 2j+1 are prime and j+3 ≤ n < 2j, the reciprocal
half-row has a Newton slope with denominator j. Jordan's theorem
then applies. These certificates are independent of any asymptotic
statement on the distribution of Sophie Germain primes.
-/

namespace TaylorGalois.Central

def Pair (n : ℕ) : Prop :=
  ∃ j : ℕ, j.Prime ∧ (2*j+1).Prime ∧ n < 2*j ∧ j+3 ≤ n

private theorem window {a : ℕ} (j : ℕ) (hj : j.Prime) (hp : (2*j+1).Prime)
    (ha : j+3 ≤ a) (rest : ∀ n, 2*j ≤ n → n ≤ 10000000 → Pair n) :
    ∀ n, a ≤ n → n ≤ 10000000 → Pair n := by
  intro n hn htop
  rcases lt_or_ge n (2*j) with h|h
  · exact ⟨j,hj,hp,h,ha.trans hn⟩
  · exact rest n h htop

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem prime_pairs : ∀ n, 26 ≤ n → n ≤ 10000000 → Pair n := by
  refine window 23 (by norm_num) (by norm_num) (by decide) ?_
  refine window 41 (by norm_num) (by norm_num) (by decide) ?_
  refine window 53 (by norm_num) (by norm_num) (by decide) ?_
  refine window 89 (by norm_num) (by norm_num) (by decide) ?_
  refine window 173 (by norm_num) (by norm_num) (by decide) ?_
  refine window 293 (by norm_num) (by norm_num) (by decide) ?_
  refine window 509 (by norm_num) (by norm_num) (by decide) ?_
  refine window 1013 (by norm_num) (by norm_num) (by decide) ?_
  refine window 2003 (by norm_num) (by norm_num) (by decide) ?_
  refine window 3911 (by norm_num) (by norm_num) (by decide) ?_
  refine window 7691 (by norm_num) (by norm_num) (by decide) ?_
  refine window 15269 (by norm_num) (by norm_num) (by decide) ?_
  refine window 30449 (by norm_num) (by norm_num) (by decide) ?_
  refine window 60779 (by norm_num) (by norm_num) (by decide) ?_
  refine window 121403 (by norm_num) (by norm_num) (by decide) ?_
  refine window 242681 (by norm_num) (by norm_num) (by decide) ?_
  refine window 485123 (by norm_num) (by norm_num) (by decide) ?_
  refine window 970061 (by norm_num) (by norm_num) (by decide) ?_
  refine window 1940069 (by norm_num) (by norm_num) (by decide) ?_
  refine window 3880091 (by norm_num) (by norm_num) (by decide) ?_
  refine window 7760171 (by norm_num) (by norm_num) (by decide) ?_
  intros
  omega

theorem prime_pair_small {n : ℕ} (h : (8 ≤ n ∧ n ≤ 9) ∨ (14 ≤ n ∧ n ≤ 21)) :
    Pair n := by
  rcases h with h|h
  · exact ⟨5,by norm_num,by norm_num,by omega,by omega⟩
  · exact ⟨11,by norm_num,by norm_num,by omega,by omega⟩

end TaylorGalois.Central

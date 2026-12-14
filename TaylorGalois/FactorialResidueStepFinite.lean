import TaylorGalois.FactorialPrimeCheck

/-!
# Finite Newton contact certificates for steps four, six and twelve

Thirty-three small prime/contact triples cover every degree from 50 to
8999. The checker verifies primality, the actual contact divisibility,
and all endpoint inequalities. Its soundness theorem then interpolates
each closed interval. The certificate is reduced by Lean's kernel.
-/

namespace TaylorGalois.Mittag.ResidueStepCertificate
open TaylorGalois.Factorial

/-- Upper endpoint, prime, and Newton contact index. -/
abbrev Row := ℕ × ℕ × ℕ

def check (m stop lo : ℕ) : List Row → Bool
  | [] => decide (stop ≤ lo)
  | (hi,p,j)::rest => (primeCheck p && decide (lo ≤ hi ∧ m < p ∧ hi < 2*p ∧
      p+3 ≤ lo ∧ m*hi+1 < p^2 ∧ j < p ∧ j+p ≤ lo ∧ p ∣ m*j+1)) &&
      check m stop (hi+1) rest

theorem check_sound {m stop lo n : ℕ} {rows : List Row}
    (h : check m stop lo rows=true) (hlo : lo ≤ n) (hhi : n < stop) :
    ∃ p j : ℕ, p.Prime ∧ m < p ∧ n < 2*p ∧ p+3 ≤ n ∧
      m*n+1 < p^2 ∧ j < p ∧ j+p ≤ n ∧ p ∣ m*j+1 := by
  induction rows generalizing lo with
  | nil => simp only [check,decide_eq_true_eq] at h; omega
  | cons row rest ih =>
    rcases row with ⟨hi,p,j⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨⟨hp,_,hmp,hupper,hgap,hsq,hj,hcontact,hdiv⟩,hrest⟩
    by_cases hni : n ≤ hi
    · refine ⟨p,j,primeCheck_sound hp,hmp,hni.trans_lt hupper,
        hgap.trans hlo,?_,hj,hcontact.trans hlo,hdiv⟩
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left m hni) 1).trans_lt hsq
    · exact ih hrest (by omega)

private def fourRows : List Row :=
  [(73,37,9), (105,53,13), (145,73,18), (225,113,28),
   (361,181,45), (561,281,70), (897,449,112), (1417,709,177),
   (2257,1129,282), (3601,1801,450), (5721,2861,715), (8999,4561,1140)]

private def sixRows : List Row :=
  [(85,43,7), (145,73,12), (217,109,18), (361,181,30),
   (613,307,51), (1045,523,87), (1765,883,147), (2977,1489,248),
   (5101,2551,425), (8725,4363,727), (8999,7477,1246)]

private def twelveRows : List Row :=
  [(73,37,3), (121,61,5), (217,109,9), (385,193,16),
   (697,349,29), (1225,613,51), (2257,1129,94), (4105,2053,171),
   (7537,3769,314), (8999,6949,579)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem four_checked : check 4 9000 50 fourRows=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem six_checked : check 6 9000 50 sixRows=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem twelve_checked : check 12 9000 50 twelveRows=true := by decide +kernel

/-- Fully checked contact primes in the finite range needed to connect
the small cutoff fifty to the infinite residue-prime supply. -/
theorem prime_contact {m n B : ℕ} (hm : m=4 ∨ m=6 ∨ m=12)
    (hn : 50 ≤ n) (hu : n < 9000) (hBn : 2*B ≤ n) :
    ∃ p j : ℕ, p.Prime ∧ B < p ∧ m < p ∧ n < 2*p ∧ p+3 ≤ n ∧
      m*n+1 < p^2 ∧ j < p ∧ j+p ≤ n ∧ p ∣ m*j+1 := by
  have H : ∃ p j : ℕ, p.Prime ∧ m < p ∧ n < 2*p ∧ p+3 ≤ n ∧
      m*n+1 < p^2 ∧ j < p ∧ j+p ≤ n ∧ p ∣ m*j+1 := by
    rcases hm with rfl | rfl | rfl
    · exact check_sound four_checked hn hu
    · exact check_sound six_checked hn hu
    · exact check_sound twelve_checked hn hu
  obtain ⟨p,j,hp,hmp,hl,hgap,hsq,hj,hcontact,hdiv⟩ := H
  exact ⟨p,j,hp,by omega,hmp,hl,hgap,hsq,hj,hcontact,hdiv⟩

end TaylorGalois.Mittag.ResidueStepCertificate

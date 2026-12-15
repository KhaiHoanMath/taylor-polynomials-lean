import TaylorGalois.NumericalLossThetaBudget
import TaylorGalois.NumericalLossTotient
import Mathlib.NumberTheory.PrimeCounting

/-!
# Actual progression theta sums and the wide prime packet

The interval count is deduced from bounds on the actual finite theta sums
at its endpoints. Those two bounds remain explicit hypotheses.
-/

noncomputable section
namespace TaylorGalois.Primes.NumericalLoss
open Finset
open scoped Classical

def primePrefix (Q r : ℕ) (x : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊x⌋₊).filter fun p => p ≡ r [MOD Q]

def theta (Q r : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ primePrefix Q r x, Real.log p

def intervalPacket (Q r : ℕ) (U V : ℝ) : Finset ℕ :=
  primePrefix Q r V \ primePrefix Q r U

theorem mem_primePrefix {Q r p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ primePrefix Q r x ↔ p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ r [MOD Q] := by
  simp only [primePrefix, mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hx]
  tauto

theorem primePrefix_mono (Q r : ℕ) {U V : ℝ} (hUV : U ≤ V) :
    primePrefix Q r U ⊆ primePrefix Q r V := by
  intro p hp
  obtain ⟨hpL, hmod⟩ := mem_filter.mp hp
  obtain ⟨hpU, hprime⟩ := Nat.mem_primesLE.mp hpL
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨hpU.trans (Nat.floor_mono hUV), hprime⟩, hmod⟩

theorem mem_intervalPacket {Q r p : ℕ} {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    p ∈ intervalPacket Q r U V ↔
      p.Prime ∧ U < (p : ℝ) ∧ (p : ℝ) ≤ V ∧ p ≡ r [MOD Q] := by
  rw [intervalPacket, mem_sdiff, mem_primePrefix hV, mem_primePrefix hU]
  constructor
  · rintro ⟨⟨hp, hpV, hmod⟩, hnot⟩
    exact ⟨hp, lt_of_not_ge (fun hpU => hnot ⟨hp, hpU, hmod⟩), hpV, hmod⟩
  · rintro ⟨hp, hpU, hpV, hmod⟩
    exact ⟨⟨hp, hpV, hmod⟩, fun h => hpU.not_ge h.2.1⟩

theorem intervalPacket_mass (Q r : ℕ) {U V : ℝ} (hUV : U ≤ V) :
    (∑ p ∈ intervalPacket Q r U V, Real.log p)=theta Q r V-theta Q r U := by
  unfold intervalPacket theta
  exact sum_sdiff_eq_sub (primePrefix_mono Q r hUV)

/-- The two displayed inequalities concern the actual theta sums. All
floor endpoints, prime membership, and sum/count conversions are proved. -/
theorem intervalPacket_card_of_theta_bounds {Q r : ℕ} {n kappa : ℝ}
    (hn : Real.exp 60 ≤ n) (hQ : 0 < Q) (h6 : 6 ∣ Q)
    (hQlog : (Q : ℝ) ≤ 5*Real.log n)
    (hk : 3/16 ≤ kappa) (hkupper : kappa ≤ (5/48)*Real.log n)
    (hU : |theta Q r (6*kappa*n)-(6*kappa*n)/(Q.totient : ℝ)| <
      (6*kappa*n)/(160*Real.log (6*kappa*n)))
    (hV : |theta Q r (7*kappa*n)-(7*kappa*n)/(Q.totient : ℝ)| <
      (7*kappa*n)/(160*Real.log (7*kappa*n))) :
    (4/5)*(kappa*n/((Q.totient : ℝ)*Real.log n)) <
      ((intervalPacket Q r (6*kappa*n) (7*kappa*n)).card : ℝ) := by
  have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
  have hk0 : 0 < kappa := by linarith
  have hphi : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hphi3 : 3*(Q.totient : ℝ) ≤ Q := by exact_mod_cast three_mul_totient_le h6
  have hphilog : (Q.totient : ℝ) ≤ (5/3)*Real.log n := by linarith
  have hmem (p : ℕ) (hp : p ∈ intervalPacket Q r (6*kappa*n) (7*kappa*n)) :=
    (mem_intervalPacket (by positivity : (0 : ℝ) ≤ 6*kappa*n)
      (by positivity : (0 : ℝ) ≤ 7*kappa*n)).mp hp
  exact card_gt_four_fifths_of_theta_bounds _ hn hk hkupper hphi hphilog
    (fun p hp => (hmem p hp).1) (fun p hp => (hmem p hp).2.2.1)
    (intervalPacket_mass Q r (by nlinarith)) hU hV

end TaylorGalois.Primes.NumericalLoss

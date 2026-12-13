import TaylorGalois.RandomDistinctTail
import TaylorGalois.RandomMultiplicityTail
import TaylorGalois.RandomDivisorCount
import TaylorGalois.RandomSmoothParameters

/-!
# Polynomial decay for an excessive smooth divisor count

The probability that the smooth part has more than ℓ^(18/25) monic
divisors is bounded by an explicit negative power of ℓ, plus twice the
actual averaged discrepancy. This uses sharp distinct-factor moments and
square-divisor witnesses for the repeated multiplicities.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

theorem eventMass_or_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (E F : Ω → Prop) :
    eventMass w (fun x => E x ∨ F x) ≤ eventMass w E+eventMass w F := by
  unfold eventMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases he : E x <;> by_cases hf : F x <;> simp [he,hf,hw x]

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

theorem smooth_divisor_count_geometric_tail {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ K k t : ℕ) (hk : k ≤ K) (hmk : k*ℓ ≤ m) (hmt : 2*ℓ*t ≤ m) (i : I)
    {θ : ℝ} (hθ : 0 ≤ θ) (hmean : 1+Real.log ℓ ≤ θ*(K+1-k : ℕ)) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => 2^(K+2*t) < (monicDivisors
        (factorPart (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
          (monicPolynomial a))).card) ≤
      θ^k+(3/4 : ℝ)^t+2*jointBoundedDiscrepancy q p n m := by
  let S := unitPrimePolynomialsUpTo (ZMod (q i)) ℓ
  let B : (Fin n → Fin L) → (ZMod (q i))[X] := fun a =>
    factorPart (fun P => P ∈ S) (monicPolynomial a)
  have hc (a : Fin n → Fin L) (ha : 2^(K+2*t) < (monicDivisors (B a)).card) :
      K ≤ distinctPrimeCount (B a) ∨ 2*t ≤ repeatedPrimeCount (B a) := by
    by_contra h
    push Not at h
    have hh := monicDivisors_card_le_of_multiplicity (Nat.le_of_lt h.1) (Nat.le_of_lt h.2)
    exact (not_lt_of_ge hh) ha
  have hcover := eventMass_mono (w := vectorMass (fun _ : Fin n => p))
    (vectorMass_nonneg (fun _ a => hp a)) hc
  have hor := eventMass_or_le (vectorMass_nonneg (fun _ a => hp a))
    (fun a : Fin n → Fin L => K ≤ distinctPrimeCount (B a))
    (fun a => 2*t ≤ repeatedPrimeCount (B a))
  have hω := coordinate_distinct_prime_tail q hp n m ℓ K k hk hmk i hθ hmean
  have hrep := repeated_prime_factor_tail q hp n m ℓ t hmt i
  calc
    _ ≤ eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => K ≤ distinctPrimeCount (B a) ∨ 2*t ≤ repeatedPrimeCount (B a)) := hcover
    _ ≤ _ := hor.trans (by linarith [hω,hrep])

theorem smooth_divisor_count_power_tail {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ : ℕ) (hlog : 1000 ≤ Real.log ℓ)
    (hm : 2*ℓ*smoothMomentOrder ℓ ≤ m) (i : I) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => (ℓ : ℝ)^(18/25 : ℝ) < ((monicDivisors
        (factorPart (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
          (monicPolynomial a))).card : ℝ)) ≤
      (400/199 : ℝ)*(ℓ : ℝ)^(-1/40000 : ℝ)+
        2*jointBoundedDiscrepancy q p n m := by
  obtain ⟨hk,hmean⟩ := smooth_parameter_mean ℓ hlog
  have hmk : smoothMomentOrder ℓ*ℓ ≤ m := by
    have hh : ℓ*smoothMomentOrder ℓ ≤ 2*(ℓ*smoothMomentOrder ℓ) := by omega
    have hsmall : smoothMomentOrder ℓ*ℓ ≤ 2*ℓ*smoothMomentOrder ℓ := by
      simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hh
    exact hsmall.trans hm
  have hc (a : Fin n → Fin L) (ha : (ℓ : ℝ)^(18/25 : ℝ) <
      ((monicDivisors (factorPart
        (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
        (monicPolynomial a))).card : ℝ)) :
      2^(smoothDistinctThreshold ℓ+2*smoothMomentOrder ℓ) <
        (monicDivisors (factorPart
          (fun P => P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ)
          (monicPolynomial a))).card := by
    have hh := (smooth_divisor_threshold_le ℓ hlog).trans_lt ha
    exact_mod_cast hh
  have hcover := eventMass_mono (w := vectorMass (fun _ : Fin n => p))
    (vectorMass_nonneg (fun _ a => hp a)) hc
  have htail := smooth_divisor_count_geometric_tail q hp n m ℓ
    (smoothDistinctThreshold ℓ) (smoothMomentOrder ℓ) (smoothMomentOrder ℓ)
    hk hmk hm i (by norm_num : (0 : ℝ) ≤ 199/200) hmean
  have hℓ : 1 ≤ ℓ := by
    by_contra hh
    have hz : ℓ=0 := by omega
    norm_num [hz] at hlog
  have hr := smooth_geometric_rate ℓ hℓ
  have hpw : (3/4 : ℝ)^smoothMomentOrder ℓ ≤ (199/200 : ℝ)^smoothMomentOrder ℓ :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact hcover.trans (htail.trans (by linarith))

end TaylorGalois.RandomPolynomial

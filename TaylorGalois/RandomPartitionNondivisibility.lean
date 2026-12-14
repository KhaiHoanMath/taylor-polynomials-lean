import TaylorGalois.RandomPartitionNonmultiples
import TaylorGalois.RandomPartitionLargeParts
import TaylorGalois.RandomPartitionAnatomyParameters
import TaylorGalois.RandomPartitionPairUniform

/-!
# Quantitative nondivisibility simultaneously for every integer

With a power-saving exception probability, every r≥2 fails to divide
logarithmically many parts in the interval [n^(1-2α),n/log n]. The
existential quantifier over r is inside the probability event. A
large-gcd cover reduces the unbounded set of divisors to a finite union.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.RandomPolynomial
open Finset Filter Polynomial
open scoped BigOperators Classical Topology

theorem positive_law_fourPrime_nondivisibility_bound {L : ℕ}
    (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) {α : ℝ} (hα : 0 < α) (hα1 : 2*α ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin 4,
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∃ r : ℕ, 2 ≤ r ∧ (nondividingPartCount
          (factorPartition (monicPolynomial (R := ZMod (q i)) a))
            (partIntervalStart n (2*α)) (logPartCutoff n) r : ℝ) ≤
              (α/128)*Real.log n) ≤ (4+6*Real.exp 5)*(n : ℝ)^(-α/256) := by
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [positive_law_fourPrime_nonmultiples_bound q hc hprod hL hp hs h hα hα1,
    positive_law_fourPrime_large_parts_bound q hc hprod hL hp hs h
      (by positivity : 0 < 2*α) hα1,
    positive_law_partition_large_gcd_bound q hc hprod hL hp hs h,
    eventually_anatomy_gcd_power_bound hα, eventually_logPartCutoff_quarter,
    hlog.eventually_ge_atTop (128/α), eventually_ge_atTop 1]
      with n hsingle hparts hgcd hpower hcut hlarge hn i
  let rho := fun a : Fin n → Fin L => factorPartition (monicPolynomial (R := ZMod (q i)) a)
  let a := partIntervalStart n (2*α)
  let m := logPartCutoff n
  let R := anatomyGcdCutoff n α
  let T := (α/128)*Real.log n
  let C := 3*Real.exp 5
  let w := vectorMass (fun _ : Fin n => p)
  have hw : ∀ x, 0 ≤ w x := vectorMass_nonneg (fun _ x => (hp x).le)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hC : 0 ≤ C := by positivity
  have hT : 1 ≤ T := by
    dsimp only [Function.comp_apply] at hlarge
    have hh := (div_le_iff₀ hα).mp hlarge
    dsimp [T]
    nlinarith only [hh]
  have hcover := partition_nondivisibility_mass_le hw rho
    (a := a) (m := m) (R := R) (partIntervalStart_pos hn (2*α)) T
  have hG : eventMass w (fun x => ∃ k l : ℕ,
      1 ≤ k ∧ k ≤ m ∧ 1 ≤ l ∧ l ≤ m ∧ R < k.gcd l ∧
        ({k,l} : Multiset ℕ) ≤ rho x) ≤ 4*(n : ℝ)^(-α/256) :=
    (hgcd i m R hcut hpower.1).trans hpower.2
  have hB : eventMass w (fun x => (intervalPartCount (rho x) a m : ℝ) ≤ T+1) ≤
      C*(n : ℝ)^(-α/256) := by
    have hh : eventMass w (fun x => (intervalPartCount (rho x) a m : ℝ) ≤ T+1) ≤
        eventMass w (fun x => (intervalPartCount (rho x) a m : ℝ) ≤
          ((2*α)/32)*Real.log n) := by
      apply eventMass_mono hw
      intro x hx
      dsimp [T] at hT hx
      linarith only [hx,hT]
    have hb : eventMass w (fun x => (intervalPartCount (rho x) a m : ℝ) ≤
        ((2*α)/32)*Real.log n) ≤ C*(n : ℝ)^(-(2*α)/32) := by
      convert hparts i using 1 <;> congr
    apply (hh.trans hb).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hα])) hC
  have hS : (∑ r ∈ Icc 2 R, eventMass w
      (fun x => (nondividingPartCount (rho x) a m r : ℝ) ≤ T)) ≤
        C*(n : ℝ)^(-α/256) := by
    have hcard : (Icc 2 R).card ≤ R := by simp only [Nat.card_Icc]; omega
    calc
      _ ≤ ∑ _r ∈ Icc 2 R, C*(n : ℝ)^(-α/64) := by
        apply sum_le_sum
        intro r hr
        exact hsingle i r (mem_Icc.mp hr).1
      _ = ((Icc 2 R).card : ℝ)*(C*(n : ℝ)^(-α/64)) := by simp
      _ ≤ (R : ℝ)*(C*(n : ℝ)^(-α/64)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = C*((R : ℝ)*(n : ℝ)^(-α/64)) := by ring
      _ ≤ C*((n : ℝ)^(α/128)*(n : ℝ)^(-α/64)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (anatomyGcdCutoff_le n α) (by positivity)) hC
      _ = C*(n : ℝ)^(-α/128) := by
        rw [← Real.rpow_add hn0]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hα])) hC
  apply hcover.trans
  calc
    _ ≤ 4*(n : ℝ)^(-α/256) + C*(n : ℝ)^(-α/256) + C*(n : ℝ)^(-α/256) :=
      add_le_add (add_le_add hG hB) hS
    _ = _ := by dsimp [C]; ring

end TaylorGalois.RandomPolynomial

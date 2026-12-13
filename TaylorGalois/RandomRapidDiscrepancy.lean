import TaylorGalois.RandomFourPrimeBoundedDiscrepancy
import TaylorGalois.RandomDiscrepancyLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Faster-than-polynomial discrepancy decay through half the degree

A square-root cutoff turns the explicit three-term estimate into a sum
of geometric sequences multiplied by fixed powers. The argument retains
an arbitrary positive coefficient law; its contraction constant is not
assumed to have an effective numerical value.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 150000
namespace TaylorGalois.RandomPolynomial
open Filter Finset
open scoped Topology BigOperators Classical

/-- A square-root cutoff in a finite discrepancy bound gives every polynomial rate. -/
theorem rapid_decay_of_half_degree_bound (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {β s : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hs : 0 ≤ s) (hs1 : s < 1)
    (hbound : ∀ n B : ℕ, B ≤ n/2 →
      f n ≤ (n+1 : ℝ)^8 * ((210 : ℝ)^B * β^(n/B) + 2*s^B)) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^k * f n) atTop (𝓝 0) := by
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1/210) hβ1
  let T := t+2
  have hT : 0 < T := by omega
  have hT2 : 2 ≤ T := by omega
  let r := (210 : ℝ) * β^T
  have hr : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hp : β^T ≤ β^t := pow_le_pow_of_le_one hβ hβ1.le (by omega)
    dsimp [r]
    nlinarith [hp.trans_lt ht]
  let b : ℕ → ℕ := fun n => Nat.sqrt (n/T)
  have hbtop : Tendsto b atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a^2*T)] with n hn
    apply Nat.le_sqrt'.mpr
    exact (Nat.le_div_iff_mul_le hT).mpr hn
  let K := 2*(k+8)
  let C : ℝ := (4*(T : ℝ))^(k+8)
  have hlim : Tendsto (fun n : ℕ => C *
      ((b n : ℝ)^K * r^(b n) + 2*((b n : ℝ)^K * s^(b n)))) atTop (𝓝 0) := by
    have h₁ := (tendsto_pow_const_mul_const_pow_of_lt_one K hr hr1).comp hbtop
    have h₂ := (tendsto_pow_const_mul_const_pow_of_lt_one K hs hs1).comp hbtop
    simpa only [Function.comp_apply,mul_zero,zero_add] using
      (h₁.add (h₂.const_mul 2)).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun n => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hf n)
  · filter_upwards [hbtop.eventually (eventually_ge_atTop 1)] with n hb
    have hb0 : 0 < b n := by omega
    have hbpow : (b n)^2 ≤ n/T := Nat.sqrt_le' (n/T)
    have hlow : T*(b n)^2 ≤ n := by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hT).mp hbpow
    have hdiv : T*b n ≤ n/b n := by
      apply (Nat.le_div_iff_mul_le hb0).mpr
      simpa only [pow_two,Nat.mul_assoc] using hlow
    have hbself : b n ≤ (b n)^2 := by nlinarith
    have htwo : 2*b n ≤ n :=
      (Nat.mul_le_mul_right (b n) hT2).trans ((Nat.mul_le_mul_left T hbself).trans hlow)
    have hhalf : b n ≤ n/2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      simpa only [Nat.mul_comm] using htwo
    have hupper : n < T*((b n)+1)^2 := by
      have hh := (Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_sqrt' (n/T))
      simpa only [Nat.succ_eq_add_one,Nat.mul_comm] using hh
    have hquad : (b n+1)^2 ≤ 4*(b n)^2 := by nlinarith
    have hupper' : n+1 ≤ 4*T*(b n)^2 := by
      have hh := (Nat.succ_le_of_lt hupper).trans (Nat.mul_le_mul_left T hquad)
      simpa only [Nat.mul_assoc,Nat.mul_left_comm] using hh
    have hu : (n : ℝ)+1 ≤ 4*(T : ℝ)*(b n : ℝ)^2 := by exact_mod_cast hupper'
    have hfirst : (210 : ℝ)^(b n)*β^(n/b n) ≤ r^(b n) := by
      calc
        _ ≤ (210 : ℝ)^(b n)*β^(T*b n) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hβ hβ1.le hdiv) (by positivity)
        _ = _ := by simp only [r,mul_pow,pow_mul]
    have hfn : f n ≤ (n+1 : ℝ)^8 * (r^(b n)+2*s^(b n)) :=
      (hbound n (b n) hhalf).trans
        (mul_le_mul_of_nonneg_left (add_le_add hfirst le_rfl) (by positivity))
    calc
      _ ≤ (n : ℝ)^k * ((n+1 : ℝ)^8 * (r^(b n)+2*s^(b n))) :=
        mul_le_mul_of_nonneg_left hfn (by positivity)
      _ ≤ (n+1 : ℝ)^(k+8) * (r^(b n)+2*s^(b n)) := by
        rw [pow_add,← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k) (by positivity)
      _ ≤ (4*(T : ℝ)*(b n : ℝ)^2)^(k+8) * (r^(b n)+2*s^(b n)) := by
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hu (k+8)) (by positivity)
      _ = _ := by
        dsimp [C,K]
        simp only [mul_pow,pow_mul]
        ring

/-- The actual four-prime averaged discrepancy through degree floor(n/2)
decays faster than every fixed inverse polynomial. -/
theorem positive_law_fourPrime_half_discrepancy_rapid {L : ℕ} (q : Fin 4 → ℕ)
    [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^k * jointBoundedDiscrepancy q p n (n/2)) atTop (𝓝 0) := by
  obtain ⟨β,hβ,hβ1,hall⟩ := positive_law_fourPrime_bounded_discrepancy q hc hprod hL hp hs h
  apply rapid_decay_of_half_degree_bound
    (fun n => jointBoundedDiscrepancy q p n (n/2))
    (fun n => jointBoundedDiscrepancy_nonneg q p n (n/2)) hβ hβ1
    (show 0 ≤ (199/200 : ℝ)^2 by positivity)
    (show (199/200 : ℝ)^2 < 1 by norm_num) _ k
  intro n B hB
  have hh := hall n (n/2) B (n/2) (by omega)
  rw [Nat.min_eq_left hB,Nat.sub_self,pow_zero,one_mul] at hh
  have hl : (199/200 : ℝ)^(2*(n/2)) ≤ (199/200 : ℝ)^(2*B) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left 2 hB)
  calc
    _ ≤ ((n/2 : ℕ)+1 : ℝ)^8 * ((210 : ℝ)^B*β^(n/B)+2*(199/200 : ℝ)^(2*B)) :=
      hh.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ ≤ (n+1 : ℝ)^8 * ((210 : ℝ)^B*β^(n/B)+2*((199/200 : ℝ)^2)^B) := by
      rw [pow_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.add_le_add_right (Nat.div_le_self n 2) 1

/-- Uniform inverse-polynomial bounds, in the usual constant-over-power form. -/
theorem positive_law_fourPrime_half_discrepancy_bound {L : ℕ} (q : Fin 4 → ℕ)
    [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      jointBoundedDiscrepancy q p n (n/2) ≤ K/(n : ℝ)^k := by
  obtain ⟨K,hK⟩ := (positive_law_fourPrime_half_discrepancy_rapid q hc hprod hL hp hs h k).bddAbove_range
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro n hn
  apply (le_div_iff₀ (pow_pos (by exact_mod_cast hn : (0 : ℝ) < n) k)).mpr
  rw [mul_comm]
  exact (hK (Set.mem_range_self n)).trans (le_max_left _ _)

end TaylorGalois.RandomPolynomial

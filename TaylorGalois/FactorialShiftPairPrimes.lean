import TaylorGalois.PrimeSupplyAP
import Mathlib.Tactic

/-! # A common proportional prime interval for a dense block of pairs -/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag.PairPrimes
open Finset Filter PrimeSupply
open scoped Classical Topology

def window (j n : ℕ) : Finset ℕ :=
  band (1 : ZMod 1) ((2*(j:ℝ)+3)/4) (j:ℝ) n

theorem endpoints {j : ℕ} (hj : 2 ≤ j) :
    0 < (2*(j:ℝ)+3)/4 ∧ (2*(j:ℝ)+3)/4 < j := by
  have : (2:ℝ) ≤ j := by exact_mod_cast hj
  constructor <;> linarith

theorem mem_window {j n p : ℕ} (hj : 2 ≤ j) (hp : p ∈ window j n) :
    p.Prime ∧ (2*j+3)*n < 4*p ∧ p ≤ j*n := by
  obtain ⟨hpr,hl,hu,_⟩ := (mem_band (1 : ZMod 1) (endpoints hj).1
    (endpoints hj).2).mp hp
  refine ⟨hpr,?_,?_⟩
  · have h : (2*(j:ℝ)+3)*n < 4*p := by nlinarith
    exact_mod_cast h
  · exact_mod_cast hu

private theorem log_le_binary {n : ℕ} (hn : 0 < n) :
    Real.log n ≤ (Nat.log 2 n+1:ℕ) := by
  have hlt : (n:ℝ) < 2^(Nat.log 2 n+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hn) hlt.le
  rw [Real.log_pow] at hlog
  exact hlog.trans (mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

theorem eventual_supply {j : ℕ} (hj : 2 ≤ j) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      n ≤ K*(Nat.log 2 n+1)*(window j n).card := by
  let w : ℝ := (j:ℝ)-(2*(j:ℝ)+3)/4
  have hw : 0 < w := sub_pos.mpr (endpoints hj).2
  have hlim : Tendsto (fun n : ℕ =>
      (∑ p ∈ window j n, Real.log p)/(n:ℝ)) atTop (𝓝 w) := by
    simpa [window,w] using band_limit (1 : ZMod 1) isUnit_one
      (endpoints hj).1 (endpoints hj).2
  obtain ⟨K,hK⟩ := exists_nat_gt (4/w)
  have hK' : 4 < (K:ℝ)*w := (div_lt_iff₀ hw).mp hK
  have hKpos : 0 < K := by
    by_contra hn
    have : K=0 := by omega
    norm_num [this] at hK'
  refine ⟨K,hKpos,?_⟩
  filter_upwards [hlim.eventually (lt_mem_nhds (show w/2<w by linarith)),
    eventually_ge_atTop j] with n ht hn
  have hnpos : 0 < n := by omega
  have hm : w/2*(n:ℝ) < ∑ p ∈ window j n, Real.log p :=
    (lt_div_iff₀ (Nat.cast_pos.mpr hnpos)).mp ht
  have hmass : (∑ p ∈ window j n, Real.log p) ≤
      (window j n).card*(2*((Nat.log 2 n+1:ℕ):ℝ)) := by
    calc
      _ ≤ ∑ _p ∈ window j n, 2*((Nat.log 2 n+1:ℕ):ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpr,_,hpu⟩ := mem_window hj hp
        have hpn : p ≤ n^2 := hpu.trans (by nlinarith)
        have hlog := Real.log_le_log (Nat.cast_pos.mpr hpr.pos)
          (show (p:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hpn)
        rw [Real.log_pow] at hlog
        calc
          Real.log p ≤ 2*Real.log n := by
            simpa only [Nat.cast_ofNat] using hlog
          _ ≤ 2*((Nat.log 2 n+1:ℕ):ℝ) :=
            mul_le_mul_of_nonneg_left (log_le_binary hnpos) (by norm_num)
      _ = _ := by simp
  have hreal : (n:ℝ) ≤ K*((Nat.log 2 n+1:ℕ):ℝ)*(window j n).card := by
    have hc := mul_le_mul_of_nonneg_right hK'.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have hh := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg K : (0:ℝ) ≤ K)
    have hlt := mul_lt_mul_of_pos_left hm (Nat.cast_pos.mpr hKpos : (0:ℝ) < K)
    nlinarith
  exact_mod_cast hreal

theorem quotient_tendsto {D : ℕ} (hD : 0 < D) :
    Tendsto (fun X : ℕ => X/D) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop (N*D)] with X hX
  exact (Nat.le_div_iff_mul_le hD).mpr hX

theorem rescaled_supply {j D : ℕ} (hj : 2 ≤ j) (hD : 0 < D) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      X ≤ K*(Nat.log 2 X+1)*(window j (X/D)).card := by
  obtain ⟨K,hK,hcount⟩ := eventual_supply hj
  refine ⟨2*D*K,by positivity,?_⟩
  filter_upwards [(quotient_tendsto hD).eventually hcount,
    eventually_ge_atTop D] with X hcount hX
  have hL : 1 ≤ X/D := (Nat.one_le_div_iff hD).mpr hX
  have ht := Nat.lt_mul_div_succ X hD
  have hbound : X ≤ (2*D)*(X/D) := by nlinarith
  have hlog : Nat.log 2 (X/D)+1 ≤ Nat.log 2 X+1 :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.div_le_self X D)) 1
  calc
    _ ≤ (2*D)*(X/D) := hbound
    _ ≤ (2*D)*(K*(Nat.log 2 (X/D)+1)*(window j (X/D)).card) :=
      Nat.mul_le_mul_left _ hcount
    _ ≤ _ := by
      simpa only [mul_assoc] using
        Nat.mul_le_mul_left (2*D)
          (Nat.mul_le_mul_right (window j (X/D)).card
            (Nat.mul_le_mul_left K hlog))

end TaylorGalois.Mittag.PairPrimes

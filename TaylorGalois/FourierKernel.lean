import TaylorGalois.FourierDual
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# A modified Dirichlet kernel for the larger moduli

Subtracting the thirteenth harmonic leaves the lower Fourier moments
unchanged and reduces the maximum absolute value to at most 18.
-/

namespace TaylorGalois.Fourier26
open Real Finset
noncomputable section

set_option maxHeartbeats 1200000

def dirichlet (x : ℝ) (n : ℕ) :=
  1 + 2 * ∑ j ∈ range n, cos ((j+1:ℝ)*x)

def modified (x : ℝ) := dirichlet x 12 - 8*cos (13*x)

theorem modified_upper (x : ℝ) : modified x ≤ 18 := by
  let u := 13*x/2
  let f := fun j : ℕ => cos ((j+1:ℝ)*x)
  have hu : (∑ j ∈ range 12, (f j + f (12-1-j))) ≤ ∑ _ ∈ range 12, 2*|cos u| := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    unfold f
    rw [cos_add_cos]
    rw [show ((j+1:ℝ)*x + ((↑(12-1-j : ℕ):ℝ)+1)*x)/2 = u by
      rw [Nat.cast_sub (by omega)]; unfold u; push_cast; ring]
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  rw [sum_add_distrib, sum_range_reflect, sum_const, card_range, nsmul_eq_mul] at hu
  push_cast at hu
  change 1 + 2 * ∑ j ∈ range 12, f j - 8*cos (13*x) ≤ 18
  rw [show 13*x = 2*u by unfold u; ring, cos_two_mul, ← sq_abs]
  nlinarith only [hu, sq_nonneg (4*|cos u|-3)]

private theorem kernel_mul (y : ℝ) (n : ℕ) :
    dirichlet (2*y) n * sin y = sin ((2*(n:ℝ)+1)*y) := by
  unfold dirichlet
  induction n with
  | zero => simp
  | succ n ih =>
    let z := (n+1:ℝ)*(2*y)
    rw [sum_range_succ, Nat.cast_succ]
    rw [show (2*((n:ℝ)+1)+1)*y = z+y by unfold z; ring, sin_add]
    rw [show (2*(n:ℝ)+1)*y = z-y by unfold z; ring, sin_sub] at ih
    unfold z at *
    linarith only [ih]

private theorem sin_min :
    1/10 ≤ sin (π/25) := by
  have h : 1/10 ≤ π/25 := by linarith [pi_gt_three]
  have h' : π/25 ≤ 1 := by linarith [pi_lt_four]
  have hb := sin_bound (x := π/25) (by rw [abs_of_nonneg (by linarith)]; exact h')
  rw [abs_le, abs_of_nonneg (by linarith)] at hb
  have ha : π/25 ≤ 1/5 := by linarith [pi_lt_four]
  have hc : (π/25)^3 ≤ (1/5:ℝ)^3 := by gcongr
  have hd : (π/25)^5 ≤ (1/5:ℝ)^5 := by gcongr
  linarith [pi_gt_three]

private theorem near_edge (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ π/2) :
    -10 * sin y ≤ sin (25*y) := by
  rcases le_total y (π/25) with h|h
  · have hs := sin_nonneg_of_nonneg_of_le_pi hy (by linarith)
    linarith [sin_nonneg_of_nonneg_of_le_pi (x := 25*y) (by linarith) (by linarith)]
  · have hs := sin_min.trans (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos]) hy' h)
    linarith [neg_one_le_sin (25*y)]

theorem modified_lower (x : ℝ) (hx : 0 ≤ x) (hx' : x < 2*π) :
    -18 ≤ modified x := by
  have hd : -10 ≤ dirichlet x 12 := by
    rcases hx.eq_or_lt with h|h
    · subst x
      norm_num [dirichlet]
    let y := x/2
    have hy : 0 < y := by unfold y; linarith
    have hy' : y < π := by unfold y; linarith
    have ht := kernel_mul y 12
    rw [show (2*((12:ℕ):ℝ)+1) = 25 by norm_num, show 2*y = x by unfold y; ring] at ht
    apply le_of_mul_le_mul_right _ (sin_pos_of_pos_of_lt_pi hy hy')
    rw [ht]
    rcases le_total y (π/2) with he|he
    · exact near_edge y hy.le he
    · have hs := near_edge (π-y) (by linarith) (by linarith)
      have hq : sin (25*π-25*y) = sin (25*y) := by
        convert sin_nat_mul_pi_sub (25*y) 25 using 1 <;> norm_num
      rw [sin_pi_sub, mul_sub, hq] at hs
      exact hs
  unfold modified
  linarith [cos_le_one (13*x)]

theorem modified_bound (P t : ℕ) (ht : t < P) :
    |modified (grid P t)| ≤ 18 := by
  have hp : 0 < P := by omega
  have hp' : 0 < (P : ℝ) := by exact_mod_cast hp
  have ht' : (t : ℝ) / P < 1 := by rw [div_lt_one hp']; exact_mod_cast ht
  rw [abs_le]
  exact ⟨modified_lower _ (by unfold grid; positivity)
    (mul_lt_of_lt_one_right (by positivity) ht'), modified_upper _⟩


private theorem moment_zero {P k : ℕ} (hk : 0 < k) (hk' : k < P) :
    ∑ t ∈ range P, cos (k * grid P t) = 0 := by
  have hp : P ≠ 0 := by omega
  have hp' : (P:ℂ) ≠ 0 := by exact_mod_cast hp
  let a : ℂ := 2 * π * Complex.I * k / P
  have hn : Complex.exp a ≠ 1 := by
    rw [ne_eq, show Complex.exp a = 1 ↔ P ∣ k from Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hp]
    exact fun hd => hk'.not_ge (Nat.le_of_dvd hk hd)
  have hpow : Complex.exp a ^ P = 1 := by
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_nat_mul_two_pi_mul_I k using 2
    unfold a
    field_simp
  have hs : ∑ t ∈ range P, Complex.exp a ^ t = 0 := by
    have h := geom_sum_mul (Complex.exp a) P
    rw [hpow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn)
  rw [← Complex.zero_re, ← hs, Complex.re_sum]
  refine sum_congr rfl ?_
  intro t _
  rw [← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  unfold a grid
  push_cast
  ring

private theorem moment {P k : ℕ} (hk : k < P) :
    ∑ t ∈ range P, cos (k * grid P t) = if k = 0 then (P:ℝ) else 0 := by
  by_cases h : k = 0
  · simp [h]
  · rw [if_neg h, moment_zero (by omega) hk]

private theorem cross_moment {P k j : ℕ} (hk : 0 < k) (hjk : k+j < P) :
    ∑ t ∈ range P, 2*cos (k*grid P t) * cos (j*grid P t) =
      if k = j then (P:ℝ) else 0 := by
  have h : ∀ x : ℝ, 2*cos (k*x) * cos (j*x) =
      cos ((↑(k+j):ℝ)*x) + cos ((k:ℝ)*x - j*x) := by
    intro x
    rw [Nat.cast_add, add_mul, cos_add, cos_sub]
    ring
  simp_rw [h]
  rw [sum_add_distrib, moment_zero (by omega) hjk, zero_add]
  rcases le_total j k with he|he
  · have hh : ∀ x : ℝ, (k:ℝ)*x - j*x = (↑(k-j):ℝ)*x := by
      intro x
      rw [Nat.cast_sub he, sub_mul]
    simp_rw [hh]
    rw [moment (by omega : k-j < P)]
    simp only [show k-j=0 ↔ k=j by omega]
  · have hh : ∀ x : ℝ, cos ((k:ℝ)*x - j*x) = cos ((↑(j-k):ℝ)*x) := by
      intro x
      rw [Nat.cast_sub he, sub_mul, ← neg_sub, cos_neg]
    simp_rw [hh]
    rw [moment (by omega : j-k < P)]
    simp only [show j-k=0 ↔ k=j by omega]

theorem modified_moment {P j : ℕ} (hp : 330 ≤ P) (hj : j ≤ 12) :
    ∑ t ∈ range P, modified (grid P t)*cos (j*grid P t) = (P:ℝ) := by
  have hx : ∀ x : ℝ, modified x * cos (j*x) =
      cos (j*x) + (∑ i ∈ range 12, 2*cos ((↑(i+1):ℝ)*x) * cos (j*x))
        - 4*(2*cos ((↑(13:ℕ):ℝ)*x)*cos (j*x)) := by
    intro x
    unfold modified dirichlet
    rw [← sum_mul, ← mul_sum]
    push_cast
    ring
  simp_rw [hx]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_comm,
    cross_moment (by decide : 0 < 13) (by omega : 13+j < P), if_neg (by omega : 13 ≠ j),
    mul_zero, sub_zero, moment (by omega : j < P)]
  have h : ∀ i ∈ range 12,
      ∑ t ∈ range P, 2*cos ((↑(i+1):ℝ)*grid P t) * cos (j*grid P t) =
        if i+1 = j then (P:ℝ) else 0 := by
    intro i hi
    have := mem_range.mp hi
    exact cross_moment (by omega) (by omega)
  rw [sum_congr rfl h]
  by_cases he : j = 0
  · simp [he]
  · rw [if_neg he, zero_add,
      sum_eq_single_of_mem (j-1) (mem_range.mpr (by omega)) (fun i _ hne => if_neg (by omega)),
      if_pos (by omega)]

theorem fails_above_330 {P L : ℕ} {μ : ℕ → ℝ} (hP : 330 ≤ P) (hL : L ≤ 25)
    (hμ : ∀ j < L, 0 ≤ μ j) (h₁ : ∑ j ∈ range L, μ j = 1) :
    ¬ Passes P L μ := by
  refine fails_of_dual (by omega) hL hμ h₁ (fun t => modified (grid P t)/18) ?_ ?_
  · intro t ht
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 18)]
    exact (div_le_one (by norm_num : (0:ℝ) < 18)).mpr (modified_bound P t ht)
  · intro j hj
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div, modified_moment hP hj, le_div_iff₀ (by norm_num : (0:ℝ) < 18)]
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) P)
    have hp : (330:ℝ) ≤ P := by exact_mod_cast hP
    nlinarith [sq_nonneg (Real.sqrt P - 18)]

/-- Sort the four distinct primes in increasing order. -/
def FourPrimes (P : ℕ) : Prop :=
  ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
    a < b ∧ b < c ∧ c < d ∧ a*b*c*d = P

theorem prime_gap {P : ℕ} (hP : FourPrimes P) : P = 210 ∨ 330 ≤ P := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hbc,hcd,rfl⟩ := hP
  have h : ∀ p : ℕ, p.Prime → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ 11 ≤ p := by
    intro p hp
    by_cases h₁ : 11 ≤ p
    · omega
    have ht : ∀ n : Fin 11, n.val.Prime → n.val = 2 ∨ n.val = 3 ∨ n.val = 5 ∨ n.val = 7 :=
      by decide +kernel
    exact (ht ⟨p, by omega⟩ hp).elim (fun hh => Or.inl hh) fun hh => by
      dsimp at hh
      omega
  have h₁ := h a ha
  have h₂ := h b hb
  have h₃ := h c hc
  have h₄ := h d hd
  by_cases he : 11 ≤ d
  · right
    change 2*3*5*11 ≤ a*b*c*d
    gcongr <;> omega
  · left
    rw [show a = 2 by omega, show b = 3 by omega, show c = 5 by omega, show d = 7 by omega]

/-- Exact least length of an interval carrying a probability distribution
which passes the four-prime Fourier test. The forward implication even
allows the mass function to vanish on a subset of the interval. -/
theorem four_prime_iff (L : ℕ) :
    (∃ (P : ℕ) (μ : ℕ → ℝ), FourPrimes P ∧ (∀ j < L, 0 ≤ μ j) ∧
      (∑ j ∈ range L, μ j) = 1 ∧ Passes P L μ) ↔ 26 ≤ L := by
  constructor
  · rintro ⟨P,μ,hP,hμ,h₁,hpass⟩
    by_contra! he
    rcases prime_gap hP with rfl|hp
    · exact fails_at_210 (by omega) hμ h₁ hpass
    · exact fails_above_330 hp (by omega) hμ h₁ hpass
  · intro hl
    exact ⟨210, spread L, ⟨2,3,5,7, by decide⟩,
      fun j hj => (spread_pos hl hj).le, spread_sum hl, spread_passes hl⟩

/-- Translation of the underlying interval leaves the norm unchanged. -/
theorem translate_norm (L : ℕ) (μ : ℕ → ℝ) (a : ℤ) (x : ℝ) :
    ‖∑ j ∈ range L, (μ j : ℂ) * wave (2 * π * ((j:ℝ)+1+a) * x)‖ =
      ‖spectrum L μ x‖ := by
  have h : (∑ j ∈ range L, (μ j : ℂ) * wave (2 * π * ((j:ℝ)+1+a) * x)) =
      spectrum L μ x * wave (2*π*a*x) := by
    unfold spectrum
    rw [sum_mul]
    refine sum_congr rfl ?_
    intro j _
    rw [show 2 * π * ((j:ℝ)+1+a) * x = 2 * π * ((j:ℝ)+1) * x + 2 * π * a * x by ring,
      wave_add, ← mul_assoc]
  rw [h, norm_mul, norm_wave, mul_one]

private theorem root_lower {a n k : ℕ} (hk : k ≠ 0) (h : a^k ≤ n) :
    (a:ℝ) ≤ (n:ℝ)^((k:ℝ)⁻¹) := by
  have h' : (a:ℝ)^k ≤ (n:ℝ) := by exact_mod_cast h
  have ht := rpow_le_rpow (by positivity) h' (by positivity : 0 ≤ (k:ℝ)⁻¹)
  rwa [pow_rpow_inv_natCast (by positivity) hk] at ht

/-- Explicit size and Fourier bounds for Theorem 8, (2.9), of
Bary-Soroker, Koukoulopoulos and Kozma. This only verifies the hypotheses
of the random-polynomial estimate. -/
theorem FourierTest.bsk {L n : ℕ} {w : Fin L → ℝ} (hw : FourierTest w)
    (hn : 200^10 ≤ n) (hl : L^3 ≤ n) :
    (L:ℝ) ≤ Real.exp ((n:ℝ)^(1/3:ℝ)) ∧ (210:ℝ) ≤ (n:ℝ)^(1/4:ℝ) ∧
    ∀ q r : ℕ, q*r = 210 → 1 < q → ∀ l : ℤ,
      (∑ k ∈ range q, ‖∑ j : Fin L, (w j : ℂ) *
        wave (2 * π * (j.val+1:ℝ) * ((k:ℝ)/q+l/r))‖) ≤
          (1 - (n:ℝ)^(-(1/10:ℝ))) * Real.sqrt q := by
  have hL := root_lower (by decide : 3 ≠ 0) hl
  have hP := root_lower (a := 210) (n := n) (by decide : 4 ≠ 0)
    ((by decide : 210^4 ≤ 200^10).trans hn)
  have hN := root_lower (by decide : 10 ≠ 0) hn
  push_cast at hL hP hN
  simp only [one_div]
  refine ⟨hL.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)),
    hP, ?_⟩
  intro q r hqr hq l
  refine (hw q r hqr hq l).le.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [rpow_neg (by positivity)]
  have ht := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 200) hN
  rw [one_div] at ht
  linarith

end
end TaylorGalois.Fourier26

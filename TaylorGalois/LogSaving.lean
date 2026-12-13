import TaylorGalois.LogMain
import TaylorGalois.ExtremalLog

/-!
# The logarithmic remainder under prime supply in growing progressions

The hypothesis is the same one-prime consequence of Siegel–Walfisz used
for the comparison of reciprocal arrays, specialized to b = 2 and C = 0.
-/

namespace TaylorGalois.Polylog
open Filter Finset Sieve Extremal Binomial.CountField
open scoped Classical

variable (F : Type*) [Field F] [NumberField F] {c : ℚ} {k : ℕ}

private theorem transfer_window (hp : PolylogPrimes 2 0) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, PrimeWindow 2 0 (n/2)
      (4*((Nat.log 2 n+1)^3*(Nat.log 2 n+1)^D)^2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hp (2+2*((3+D)*2)))
  filter_upwards [eventually_ge_atTop (2*N),eventually_ge_atTop 4] with n hn hn'
  let L := Nat.log 2 (n/2)+1
  have hL : 2 ≤ L := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) (by omega))
  have hlog : Nat.log 2 n+1 ≤ L^2 := by
    rw [Nat.log_of_one_lt_of_le (by decide) (by omega)]
    change L+1 ≤ L^2
    nlinarith
  have hbound : 4*((Nat.log 2 n+1)^3*(Nat.log 2 n+1)^D)^2 ≤ L^(2+2*((3+D)*2)) := by
    rw [← pow_add,← pow_mul,pow_add L, pow_mul L]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hlog _)
  exact fun m hm hm' => hN (n/2) (by omega) m hm (hm'.trans hbound)

private theorem saving_windows (hp : PolylogPrimes 2 0) (hc : c ≠ 0) (hk : 0 < k) (D : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      ((Icc n (n+n/8)).filter (Residual F c k)).card * (Nat.log 2 n+1)^D ≤ C*n.sqrt := by
  obtain ⟨C,hC⟩ := candidate_scale (T:=twists F) (fun _ hδ => (mem_twists.mp hδ).1.ne_zero)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((residual_class F hk (tested F hc hk)).and (transfer_window hp D))
  refine ⟨C,?_⟩
  filter_upwards [hC 1,eventually_ge_atTop N] with n hw hn
  apply hw _ _ (by positivity) (.inr rfl) _ (filter_subset _ _)
  intro m hm
  obtain ⟨hm',hres⟩ := mem_filter.mp hm
  have hmn := (mem_Icc.mp hm').1
  obtain ⟨hr,hwin⟩ := hN m (hn.trans hmn)
  obtain ⟨δ,hδ,d,t,hd,ht,he,hpass,hne⟩ := hr hres
  have hL := Nat.add_le_add_right (Nat.log_mono_right (b:=2) hmn) 1
  refine ⟨δ,hδ,d,t,hd,ht,he,?_,hpass⟩
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hL 3)
    (Nat.pow_le_pow_left hL D)) 2).trans ?_
  exact le_of_not_ge (fun hb => hne (principal_of_window hwin hd hb hpass))


/-- The logarithmic gain of Proposition 4.24, including the refinement in
weight one outside the twisted squares. -/
theorem residual_log (hp : PolylogPrimes 2 0) (hc : c ≠ 0) (hk : 0 < k) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      (count (Residual F c k) ⌊X⌋₊ : ℝ) ≤ C*√X / (1+Real.log X)^B := by
  let D := ⌈B⌉₊
  obtain ⟨C,hC⟩ := saving_windows F hp hc hk D
  refine ⟨(2:ℝ)^D * ((4 + 6*8*(C*4^D) : ℕ) : ℝ),by positivity,?_⟩
  have h' := global_log_bound (P:=fun (_ : Unit) => Residual F c k) (U:=fun _ => True)
    (D:=D) (c:=C) (by decide : 0 < 8) (hC.mono fun _ h _ _ => h)
  exact (real_log_bound (Nat.le_ceil B) h').mono fun _ h => h () trivial

theorem higher_log (hp : PolylogPrimes 2 0) (hc : c ≠ 0) (hk : 2 ≤ k) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      (count (Exceptional F c k) ⌊X⌋₊ : ℝ) ≤ C*√X / (1+Real.log X)^B := by
  have h : Residual F c k = Exceptional F c k := by
    funext n
    simp [Residual,show k ≠ 1 by omega]
  rw [← h]
  exact residual_log F hp hc (by omega) B

end TaylorGalois.Polylog

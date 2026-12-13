import TaylorGalois.LogTests
import TaylorGalois.ExtremalEscape
import TaylorGalois.ProgressionIntervals

/-!
# The principal class and the two prime intervals

A fixed nonprincipal quadratic character takes the value -1 at a prime
between n/2 and n in every sufficiently large degree n.  The prime
number theorem in fixed progressions suffices, since the modulus can
depend on a fixed bound for the square class.
-/

namespace TaylorGalois.Polylog
open Sieve Extremal Filter Finset
open scoped Classical

variable {n R : ℕ} {d : ℤ}

theorem principal_of_window (h : PrimeWindow 2 0 (n/2) (4*R))
    (hd : Squarefree d) (hR : d.natAbs ≤ R) (hp : Pass n d) : d = 1 := by
  by_contra hne
  obtain ⟨x,hx⟩ := negative_of_ne hd squarefree_one hne
  rw [mul_one] at hx
  obtain ⟨p,hp',he,hl,hu⟩ := h _ (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hd.ne_zero))
    (Nat.mul_le_mul_left 4 hR) x (coprime_period hx).symm
  rw [add_zero] at hl
  have hl' : n/2 < p := by exact_mod_cast hl
  have hv := hp p hp' (by omega) (by omega)
  rw [chi_congr he,hx] at hv
  contradiction

theorem eventually_principal (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℤ, Squarefree d → d.natAbs ≤ R → Pass n d → d = 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (eventually_primes PrimeSupply.nearby_primes (by decide : 2 ≤ 2) 0 (4*R))
  filter_upwards [eventually_ge_atTop (2*N)] with n hn
  exact fun _ => principal_of_window (hN (n/2) (by omega))

theorem eventually_not_extra : ∀ᶠ n : ℕ in atTop, ¬Extra n 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (PrimeSupply.nearby_primes 4 3 2 (by decide) (by decide) (by decide))
  filter_upwards [eventually_ge_atTop (3*N)] with n hn h
  obtain ⟨p,hp,he,hl,hu⟩ := hN (n/3) (by omega)
  have h₁ := h p hp (by omega) (by omega)
  have h₂ : chi (-1) p = -1 := by
    rw [chi_congr (d := -1) (show p ≡ 3 [MOD 4*(-1:ℤ).natAbs] from he)]
    rw [chi,if_pos (by decide : Odd 3),jacobiSym.neg _ (by decide : Odd 3),
      jacobiSym.one_left, mul_one, ZMod.χ₄_nat_three_mod_four (by decide)]
  omega

variable (F : Type*) [Field F] [NumberField F] {c : ℚ} {k : ℕ}

/-- A single property of the local discriminant used by both versions of the count. -/
def Tested (c : ℚ) (k : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Exceptional F c k n →
    ∃ δ ∈ twists F, ∃ (d : ℤ) (t : ℕ), Squarefree d ∧ 0 < t ∧
      δ.natAbs*n = d.natAbs*t^2 ∧ Pass n d ∧ (2 ≤ k → Extra n d)

theorem residual_class (hk : 0 < k) (h : Tested F c k) :
    ∀ᶠ n : ℕ in atTop, Residual F c k n →
      ∃ δ ∈ twists F, ∃ (d : ℤ) (t : ℕ), Squarefree d ∧ 0 < t ∧
        δ.natAbs*n = d.natAbs*t^2 ∧ Pass n d ∧ d ≠ 1 := by
  filter_upwards [h,eventually_not_extra] with n hn hne hex
  obtain ⟨δ,hδ,d,t,hd,ht,he,hp,hq⟩ := hn hex.1
  refine ⟨δ,hδ,d,t,hd,ht,he,hp,?_⟩
  rintro rfl
  by_cases hk' : k = 1
  · exact hex.2 hk' (one_class F hδ (by simpa using he))
  · exact hne (hq (by omega))

theorem residual_scaled (hk : 0 < k) (h : Tested F c k) :
    ∃ C : ℕ, ∀ J : ℕ, 0 < J → ∃ D : ℕ, ∀ X : ℕ,
      ((Icc 1 X).filter (Residual F c k)).card * J ≤ D + C*X.sqrt := by
  obtain ⟨C,hC⟩ := candidate_windows (T := twists F) (fun _ hδ => (mem_twists.mp hδ).1.ne_zero)
  refine ⟨6*8*C,fun J hJ => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hC J hJ)
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((residual_class F hk h).and (eventually_principal (J^2)))
  let B := max N M
  refine ⟨4*B*J,fun X => ?_⟩
  have hw : ∀ n ≥ B, ((Icc n (n+n/8)).filter (Residual F c k)).card * J ≤ C*1*n.sqrt := by
    intro n hn
    rw [mul_one]
    apply hN n ((le_max_left _ _).trans hn) _ (filter_subset _ _)
    intro m hm
    obtain ⟨hm',he⟩ := mem_filter.mp hm
    obtain ⟨ht,hp⟩ := hM m ((le_max_right _ _).trans (hn.trans (mem_Icc.mp hm').1))
    obtain ⟨δ,hδ,d,t,hd,ht',he',hpass,hne⟩ := ht he
    exact ⟨δ,hδ,d,t,hd,ht',he',le_of_not_ge (fun hl => hne (hp d hd hl hpass)),hpass⟩
  simpa only [mul_one] using
    global_scaled_bound (w := fun _ => 1) (by decide) monotone_const hw X

end TaylorGalois.Polylog

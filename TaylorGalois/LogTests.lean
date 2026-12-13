import TaylorGalois.LogCount
import TaylorGalois.PolylogSymmetric

/-! # From the local character computations to the exceptional classes -/

namespace TaylorGalois.Polylog
open Filter Finset Sieve
open scoped Classical

variable (F : Type*) [Field F] [NumberField F] {c : ℚ} {k : ℕ}

def Exceptional (c : ℚ) (k n : ℕ) : Prop :=
  Central.image ((L c k n).map (Rat.castHom F)) ≠ ⊤

/-- The possible principal classes at weight one. -/
def Principal (n : ℕ) : Prop :=
  ∃ δ ∈ twists F, ∃ u : ℕ, n = δ.natAbs*u^2

/-- At higher weight the second interval will discard all principal classes. -/
def Residual (c : ℚ) (k n : ℕ) : Prop :=
  Exceptional F c k n ∧ (k = 1 → ¬ Principal F n)

theorem one_class {δ : ℤ} {n t : ℕ} (hδ : δ ∈ twists F) (he : δ.natAbs*n = t^2) :
    Principal F n := by
  have hs := Int.squarefree_natAbs.mpr (mem_twists.mp hδ).1
  obtain ⟨u,hu⟩ := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (show δ.natAbs ∣ t^2 from ⟨n,he.symm⟩)
  refine ⟨δ,hδ,u,Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs.ne_zero) ?_⟩
  rw [he,hu]
  ring

variable {n p : ℕ}

private theorem unit_at (hc : c ≠ 0) (h₁ : 3*c.num.natAbs ≤ n) (h₂ : 3*c.den ≤ n)
    (hp : n < 3*p) : padicValRat p c = 0 := by
  have ha : ¬ p ∣ c.num.natAbs := Nat.not_dvd_of_pos_of_lt
    (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hc)) (by omega)
  have hd : ¬ p ∣ c.den := Nat.not_dvd_of_pos_of_lt c.den_pos (by omega)
  simp [padicValRat,padicValInt,padicValNat.eq_zero_of_not_dvd ha,
    padicValNat.eq_zero_of_not_dvd hd]

/-- All bad degrees admit *one* twist and *one* signed class for both tests. -/
theorem exceptional_tests (hc : c ≠ 0) (hk : 0 < k)
    (first : ∀ {n p : ℕ} {δ d : ℤ} {t : ℕ}, Test c k n p p → Odd k → Odd n → 2 < p →
      ¬ (p:ℤ) ∣ δ → IsSquare ((δ:ℚ)*(L c k n).discr) →
      δ * (-1)^(n/2) * (n:ℤ) = d * (t:ℤ)^2 → chi d p = 1)
    (second : ∀ {n p : ℕ} {δ d : ℤ} {t : ℕ}, Test c k n p (2*p) → Odd k → Odd n → 2 < p →
      ¬ (p:ℤ) ∣ δ → IsSquare ((δ:ℚ)*(L c k n).discr) →
      δ * (-1)^(n/2) * (n:ℤ) = d * (t:ℤ)^2 → chi (-d) p = 1) :
    ∀ᶠ n : ℕ in atTop, Exceptional F c k n →
      ∃ δ ∈ twists F, ∃ (d : ℤ) (t : ℕ), Squarefree d ∧ 0 < t ∧
        δ.natAbs*n = d.natAbs*t^2 ∧ Pass n d ∧ (2 ≤ k → Extra n d) := by
  filter_upwards [eventually_alternating F hc hk,eventually_symmetric F hc hk,
    eventually_ge_atTop (3*k),eventually_ge_atTop (3*c.num.natAbs),
    eventually_ge_atTop (3*c.den),eventually_ge_atTop (3*(twists F).sup Int.natAbs),
    eventually_ge_atTop 9] with n ha hs h₀ h₁ h₂ h₃ hn hex
  have ho : Odd k := Nat.not_even_iff_odd.mp fun he => hex (hs (.inl he)).2
  have ho' : Odd n := Nat.not_even_iff_odd.mp fun he => hex (hs (.inr he)).2
  obtain ⟨δ,hδ,hsq⟩ := discriminant_twist ha.1 ha.2 hex
  have hz := (mem_twists.mp hδ).1.ne_zero
  have hx : δ * (-1)^(n/2) * (n:ℤ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hz (pow_ne_zero _ (by decide))) (by omega)
  obtain ⟨d,t,hd,ht,he⟩ := signed_factor hx
  have hδ' : δ.natAbs ≤ (twists F).sup Int.natAbs := le_sup hδ
  have hnd (p : ℕ) (hp : n < 3*p) : ¬ (p:ℤ) ∣ δ := by
    intro h
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natAbs_dvd_natAbs.mpr h)
    omega
  refine ⟨δ,hδ,d,t,hd,ht,?_,?_,?_⟩
  · simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_neg,
      Int.natAbs_one,one_pow,mul_one] using congrArg Int.natAbs he
  · intro p hp hl hr
    exact first ⟨hp,hk,by omega,hr,by omega,.inl rfl,unit_at hc h₁ h₂ (by omega)⟩
      ho ho' (by omega) (hnd p (by omega)) hsq he
  · intro hk' p hp hl hr
    exact second ⟨hp,hk,by omega,hr,by omega,.inr ⟨rfl,hk'⟩,unit_at hc h₁ h₂ hl⟩
      ho ho' (by omega) (hnd p hl) hsq he

end TaylorGalois.Polylog

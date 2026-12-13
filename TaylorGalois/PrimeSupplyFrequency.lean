import TaylorGalois.PrimeSupplyWeighted
import TaylorGalois.SieveWindow

/-!
# Frequency consequences of a square-root bound with prime exclusions

Pass from counts at integer endpoints to arbitrary real endpoints.
The frequency limit also uses eventual separability and the fact
that every sufficiently late polynomial has its prescribed degree.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Filter Finset Polynomial Frequency Central
open scoped Classical Topology

variable {a : ℤ} {b c : ℕ} {v : ℕ → ℕ → ℚ}
variable (F : Type*) [Field F] [NumberField F]

private theorem window_sqrt {n : ℕ} (hn : 1 ≤ n) : (n+n/1).sqrt ≤ 3*n.sqrt := by
  have hs : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa using hn)
  have h₁ : n < (n.sqrt + 1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  rw [Nat.div_one]
  apply Nat.le_of_lt_succ
  rw [Nat.sqrt_lt']
  nlinarith

/-- The combined conclusions, with the bound stated for real cutoffs. -/
def LargeWithCount (f : ℕ → F[X]) : Prop :=
  (∀ᶠ n : ℕ in atTop, Irreducible (f n) ∧ alt (f n) ≤ image (f n) ∧
    (Odd n → image (f n) = ⊤)) ∧
  (∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 0 ≤ X →
    (((Icc 1 ⌊X⌋₊).filter fun n ↦ image (f n) ≠ ⊤).card : ℝ) ≤ K * Real.sqrt X) ∧
  Tendsto (triple (Means.S f) (Means.A f) (Means.O f)) atTop (𝓝 (1,0,0))

/-- Combine the large-group argument and the discrete sieve estimate. -/
theorem Rare.conclusions_of_count (hr : Rare a b c v)
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hv : ∀ n, 1 ≤ n → ∀ i ≤ n, v n i ≠ 0)
    (hc : ∃ K : ℕ, ∀ X : ℕ,
      ((Icc 1 X).filter fun m ↦ image (sectionRow F a b v m) ≠ ⊤).card ≤ K * X.sqrt) :
    LargeWithCount F (sectionRow F a b v) := by
  obtain ⟨K,hK⟩ := hc
  have hg := hr.eventually_large F h hb hv
  refine ⟨hg,?_,?_⟩
  · refine ⟨(K : ℝ)+1, by positivity, fun X hx ↦ ?_⟩
    have hX := Nat.cast_le (α:=ℝ) |>.mpr (hK ⌊X⌋₊)
    rw [Nat.cast_mul] at hX
    refine hX.trans (mul_le_mul (by linarith) ?_ (by positivity) (by positivity))
    apply Real.le_sqrt_of_sq_le
    exact le_trans (by exact_mod_cast Nat.sqrt_le' ⌊X⌋₊) (Nat.floor_le hx)
  · refine Sieve.triple_of_windows (f := sectionRow F a b v) (N := 1) (c := 3*K)
      (by decide : 0 < 1) ?_ ?_
    · intro n hn
      refine le_trans (card_le_card (filter_subset_filter _
        (Icc_subset_Icc hn le_rfl))) ((hK _).trans ?_)
      refine (Nat.mul_le_mul_left K (window_sqrt hn)).trans ?_
      rw [← mul_assoc,mul_comm K 3]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
    · filter_upwards [hg,eventually_ge_atTop 2,eventually_ge_atTop (bound a b 0)] with n hgn hn hl
      obtain ⟨S,hs,hS⟩ := witness_product h hb hl ∅ (by simp)
      obtain ⟨p,hp⟩ : S.Nonempty := by
        by_contra! hz
        rw [hz,prod_empty] at hs
        exact hs.not_ge (Nat.one_le_pow _ _ (by decide))
      obtain ⟨_,j,_,w⟩ := hS p hp
      refine ⟨hgn.1.separable,?_⟩
      rw [sectionRow,natDegree_map,w.degree (hv n (by omega))]
      exact hn

end TaylorGalois.Reciprocal

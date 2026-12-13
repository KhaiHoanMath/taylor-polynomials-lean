import TaylorGalois.LogEscape
import TaylorGalois.PolylogCharacter
import TaylorGalois.ExtremalAttainment

/-!
# Unconditional results for the logarithm and higher polylogarithms

For every fixed weight the nonsymmetric degrees have density zero,
with a square-root upper bound.  The residual set, after excluding the
principal classes at weight one only, has size o(√X).  No estimate
uniform in growing arithmetic progressions enters these assertions.
-/

namespace TaylorGalois.Polylog
open Filter Finset Sieve Frequency Topology Polynomial Binomial.CountField
open scoped Classical

variable (F : Type*) [Field F] [NumberField F] {c : ℚ} {k : ℕ}

theorem tested (hc : c ≠ 0) (hk : 0 < k) : Tested F c k :=
  exceptional_tests F hc hk
    (fun w ho hn hp hδ hs he => w.first_chi hc ho hn hp hδ hs he)
    (fun w ho hn hp hδ hs he => w.second_chi hc ho hn hp hδ hs he)

theorem candidate (hc : c ≠ 0) (hk : 0 < k) :
    ∀ᶠ n in atTop, Exceptional F c k n → ∃ δ ∈ twists F, Candidate 1 n δ := by
  filter_upwards [tested F hc hk] with n hn hex
  obtain ⟨δ,hδ,d,t,hd,ht,he,hp,_⟩ := hn hex
  exact ⟨δ,hδ,d,t,hd,ht,he,by rw [one_pow]; exact Int.natAbs_pos.mpr hd.ne_zero,hp⟩

/-- The square-root assertion in Proposition 4.24, including k = 1. -/
theorem sqrt_count (hc : c ≠ 0) (hk : 0 < k) :
    ∃ C : ℕ, ∀ X : ℕ, count (Exceptional F c k) X ≤ C*X.sqrt :=
  candidate_count (fun _ hδ => (mem_twists.mp hδ).1.ne_zero) (candidate F hc hk)

theorem sqrt_count_real (hc : c ≠ 0) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X → (count (Exceptional F c k) ⌊X⌋₊ : ℝ) ≤ C*√X := by
  obtain ⟨C,hC⟩ := sqrt_count F hc hk
  refine ⟨(C:ℝ)+1,by positivity,fun X hX => ?_⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr (hC ⌊X⌋₊)
  rw [Nat.cast_mul] at h
  refine h.trans (mul_le_mul (by linarith) ?_ (by positivity) (by positivity))
  exact Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast Nat.sqrt_le' ⌊X⌋₊) (Nat.floor_le hX))

theorem density_one (hc : c ≠ 0) (hk : 0 < k) :
    let f := fun n => (L c k n).map (Rat.castHom F)
    Tendsto (triple (Means.S f) (Means.A f) (Means.O f)) atTop (𝓝 (1,0,0)) := by
  obtain ⟨C,hC⟩ := candidate_windows (T:=twists F) (fun _ hδ => (mem_twists.mp hδ).1.ne_zero)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hC 1 (by decide))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (candidate F hc hk)
  apply triple_of_windows (N:=max N M) (c:=C) (by decide : 0 < 8)
  · intro n hn
    have h : ((Icc n (n+n/8)).filter (Exceptional F c k)).card * 1 ≤ C*n.sqrt := by
      apply hN n (by omega) _ (filter_subset _ _)
      intro m hm
      obtain ⟨hm',he⟩ := mem_filter.mp hm
      exact hM m ((le_max_right _ _).trans (hn.trans (mem_Icc.mp hm').1)) he
    rw [mul_one] at h
    refine le_trans (card_le_card ?_) (h.trans (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right C (by positivity : 0 < (Nat.log 2 n+1)^3))))
    intro m hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
  · filter_upwards [eventually_alternating F hc hk,eventually_ge_atTop 2] with n ha hn
    refine ⟨ha.1.separable,?_⟩
    rw [natDegree_map_eq_of_injective (Rat.castHom F).injective,degree hc]
    exact hn

/-- A qualitative saving for every positive weight, with no unproved
input on the distribution of primes. -/
theorem residual_limit (hc : c ≠ 0) (hk : 0 < k) :
    Tendsto (Extremal.rate (Residual F c k)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := residual_scaled F hk (tested F hc hk)
  refine tendsto_order.2 ⟨fun _ hb => Eventually.of_forall fun _ =>
    hb.trans_le (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)), ?_⟩
  intro ε he
  obtain ⟨J,hJ⟩ := exists_nat_gt (((C:ℝ)+1)/ε)
  have hj : 0 < J := by exact_mod_cast (lt_trans (by positivity) hJ : (0:ℝ) < J)
  have heJ : (C:ℝ)+1 < ε * J := by rw [mul_comm ε]; exact (div_lt_iff₀ he).mp hJ
  obtain ⟨D,hD⟩ := hC J hj
  filter_upwards [eventually_ge_atTop ((D:ℝ)^2),eventually_gt_atTop 0] with x hd hx
  have hD' := Real.le_sqrt_of_sq_le hd
  have hsqrt : (↑⌊x⌋₊.sqrt : ℝ) ≤ √x :=
    Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast Nat.sqrt_le' ⌊x⌋₊) (Nat.floor_le hx.le))
  have hr : (count (Residual F c k) ⌊x⌋₊ : ℝ)*J ≤ (D:ℝ)+C*(↑⌊x⌋₊.sqrt:ℝ) := by
    unfold count
    exact_mod_cast hD ⌊x⌋₊
  rw [Extremal.rate,div_lt_iff₀ (Real.sqrt_pos.mpr hx)]
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg J : (0:ℝ) ≤ J)
  calc
    _ ≤ _ := hr
    _ ≤ √x + C * √x := add_le_add hD' (mul_le_mul_of_nonneg_left hsqrt (by positivity))
    _ = ((C:ℝ)+1)*√x := by ring
    _ < (ε*J)*√x := mul_lt_mul_of_pos_right heJ (Real.sqrt_pos.mpr hx)
    _ = _ := by ring

theorem higher_limit (hc : c ≠ 0) (hk : 2 ≤ k) :
    Tendsto (Extremal.rate (Exceptional F c k)) atTop (𝓝 0) := by
  have h : Residual F c k = Exceptional F c k := by
    funext n
    simp [Residual,show k ≠ 1 by omega]
  rw [← h]
  exact residual_limit F hc (by omega)

end TaylorGalois.Polylog

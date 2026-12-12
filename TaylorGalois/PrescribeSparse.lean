import TaylorGalois.PrescribeSmooth
import TaylorGalois.PrescribeTranslated

/-!
# Simultaneous irreducibility outside a sparse set

For polynomials g and h with disjoint critical values this proves that
g(Y) - h(-1/k^p) is irreducible for all positive integers k outside a
sparse set. If g = h is Morse the same holds after removing the diagonal.
Here p is chosen so the pole at zero can be cleared with integral weights.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset

variable {g h : ℂ[X]} {p m : ℕ} {L : ℂ}
    {b : Prop} [Decidable b]

/-- A condition for a translated polynomial, allowing the diagonal
as the only coincidence in the pointed case. -/
def CriticalSeparation (g h : ℂ[X]) (b : Prop) : Prop :=
  ∀ y z, g.eval y = h.eval z → g.derivative.eval y = 0 → h.derivative.eval z = 0 →
    b ∧ y = z ∧ g.derivative.derivative.eval y ≠ 0

theorem CriticalSeparation.condition (hc : CriticalSeparation g h b)
    (hm : b → m = p) (L : ℂ) : CriticalCondition g h p m L (diagonal b (-L)) := by
  intro t y ht he hy hz
  obtain ⟨hB,rfl,hne⟩ := hc y _ he hy hz
  refine ⟨?_,hne⟩
  rw [diagonal,if_pos hB,eval_sub,eval_X,eval_C,hm hB,inv_pow]
  field_simp
  ring

theorem split_scaled (hg : g.Monic) (hd : 0 < g.natDegree)
    (hs : SimpleZeros g) (hh : h.eval 0 = 0)
    (hb : m * g.natDegree = p * h.natDegree)
    (hp : 0 < p) (hm : 0 < m) (hL : L ≠ 0) :
    ∃ x : ℂ → ℕ → ℂ, (∀ i ∈ g.roots.toFinset, Branch (x i)) ∧
      (∀ i ∈ g.roots.toFinset, ∀ j ∈ g.roots.toFinset, i ≠ j →
        Tendsto (fun k => ‖x i k - x j k‖) atTop atTop) ∧
      (∀ᶠ k : ℕ in atTop, partialProduct x g.roots.toFinset k = scaled g h p m L k) ∧
      (h = g → m = p → ∀ᶠ k : ℕ in atTop, x 0 k = -L) := by
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := branches hs hh hp hm hL
  refine ⟨x,hx,h₁,?_,h₃⟩
  filter_upwards [h₂,eventually_injective h₁,eventually_gt_atTop 0] with k hk hi hk'
  refine (partialProduct_eq (scaled_monic hg hd) (scaled_degree.trans hs.card.symm) hi ?_).symm
  intro i hi'
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
  have hne := mul_ne_zero hL (pow_ne_zero m hn)
  have he := scaled_eval (L:=L) hb hn (x i k / (L * (k:ℂ)^m))
  rw [mul_div_cancel₀ _ hne,hk i hi',sub_self,mul_zero] at he
  exact he

private theorem sparse_complex (hg : g.Monic) (hd : 2 ≤ g.natDegree)
    (hs : SimpleZeros g) (hh : h.eval 0 = 0) (hh' : h ≠ 0)
    (hb : m * g.natDegree = p * h.natDegree)
    (hp : 0 < p) (hm : 0 < m) {L : ℕ} (hL : L ≠ 0)
    (hc : CriticalSeparation g h b) (hpt : b → h = g ∧ m = p)
    (hi : ∀ k : ℕ, IntegralCoeffs (scaled g h p m L k)) :
    ∃ F : ℕ → ℂ[X], (∀ᶠ k : ℕ in atTop, F k * diagonal b (-(L:ℂ)) = scaled g h p m L k) ∧
      Sparse (fun k => ¬ IrreducibleOverQ (F k)) := by
  classical
  have hL' : (L:ℂ) ≠ 0 := by exact_mod_cast hL
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := split_scaled hg (by omega) hs hh hb hp hm hL'
  let I := g.roots.toFinset
  let U := if b then I.erase 0 else I
  have hI : 2 ≤ I.card := hs.card.symm ▸ hd
  have hu : U ⊆ I := by
    unfold U
    split
    · exact erase_subset _ _
    · exact Subset.rfl
  have hU : U.Nonempty := by
    apply card_pos.mp
    unfold U
    split
    · by_cases h₀ : (0:ℂ) ∈ I
      · rw [card_erase_of_mem h₀]; omega
      · rw [erase_eq_of_notMem h₀]; omega
    · omega
  have he : ∀ᶠ k : ℕ in atTop, partialProduct x U k * diagonal b (-(L:ℂ)) =
      scaled g h p m L k := by
    by_cases hB : b
    · obtain ⟨he,hmp⟩ := hpt hB
      have hz : (0:ℂ) ∈ I :=
        Multiset.mem_toFinset.mpr ((mem_roots hg.ne_zero).mpr (by rw [← he];exact hh))
      filter_upwards [h₂,h₃ he hmp] with k hk hk'
      rw [← hk,diagonal,if_pos hB,← hk']
      unfold U
      rw [if_pos hB,partialProduct,prod_erase_mul _ _ hz]
      rfl
    · filter_upwards [h₂] with k hk
      simpa only [diagonal,U,if_neg hB,mul_one] using hk
  refine ⟨partialProduct x U,he,sparse_reducible hU (fun i hi => hx i (hu hi))
    (fun i hi j hj => h₁ i (hu hi) j (hu hj)) ?_
    (no_scaled_intersection hg (by omega) hh' hb hp hm hL'
      (hc.condition (fun h => (hpt h).2) _) he)⟩
  filter_upwards [he] with k hk
  exact integral_of_mul (monic_prod_X_sub_C (fun i => x i k) U) (diagonal_monic _ _)
    (hk.symm ▸ hi k) (diagonal_integral b L)

/-- The exceptional set is closed under taking finite unions. -/
theorem sparse_translated {g h : ℚ[X]} (hg : g.Monic) (hd : 2 ≤ g.natDegree)
    (hs : SimpleZeros (g.map (algebraMap ℚ ℂ)))
    (hh : h.eval 0 = 0) (hh' : h ≠ 0)
    (hb : m * g.natDegree = p * h.natDegree)
    (hp : 0 < p) (hm : 0 < m)
    (hc : CriticalSeparation (g.map (algebraMap ℚ ℂ)) (h.map (algebraMap ℚ ℂ)) b)
    (hpt : b → h = g ∧ m = p) :
    Sparse (fun k : ℕ => ¬ Irreducible (translated g h b p k)) := by
  let φ := algebraMap ℚ ℂ
  obtain ⟨L,hL,hi⟩ := uniform_integral hg (by omega) h
  have hh₀ : (h.map φ).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero,hh,map_zero]
  have hi' (k : ℕ) : IntegralCoeffs (scaled (g.map φ) (h.map φ) p m L k) := by
    have h := hi p m k
    rw [scaled_map _ hg.ne_zero,map_natCast,map_natCast] at h
    exact h
  obtain ⟨F,hF,hF'⟩ := sparse_complex (hg.map φ) (by rwa [natDegree_map]) hs hh₀
    (Polynomial.map_ne_zero hh') (by rwa [natDegree_map,natDegree_map]) hp hm hL hc
    (fun h => ⟨congrArg (Polynomial.map φ) (hpt h).1,(hpt h).2⟩) hi'
  exact sparse_transfer hpt hb hg.ne_zero hF hF'

end TaylorGalois.Prescription.Specialization

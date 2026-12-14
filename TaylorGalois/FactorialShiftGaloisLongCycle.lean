import TaylorGalois.FactorialShiftGaloisPrimeCycle
import TaylorGalois.FactorialShiftGaloisOrbit
import TaylorGalois.FactorialShiftGaloisTame
import TaylorGalois.FactorialShiftGaloisCyclic

/-!
# The actual long inertia cycle of a shifted exponential section

The zero reduction class is one orbit of length `p-s`. It has fewer
than `p` roots, and every other root is fixed. The wild inertia kernel
therefore acts trivially; faithfulness makes inertia cyclic, and its
generator supplies the required single cycle.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace TaylorGalois.Mittag
open NumberField Polynomial Reciprocal Tail MulAction Equiv Set
open scoped Classical

/-- The long cycle in Weinbaum's fixed positive shift argument. -/
theorem shifted_long_cycle {s n p : ℕ} (hp : p.Prime)
    (hs : 0 < s) (hsp : s < p) (hlo : p ≤ n+s)
    (hhi : n+s < 2*p) (hsq : n+s < p^2) (hd : 2 ≤ p-s)
    (hsep : (shiftedExpSection s n).Separable) :
    ∃ σ : Gal((ThreeTerm.overQ (shiftedExpIntegral s n)).SplittingField/ℚ),
      (toPermHom Gal((ThreeTerm.overQ (shiftedExpIntegral s n)).SplittingField/ℚ)
        ((ThreeTerm.overQ (shiftedExpIntegral s n)).rootSet
          (ThreeTerm.overQ (shiftedExpIntegral s n)).SplittingField) σ).IsCycle ∧
      (toPermHom Gal((ThreeTerm.overQ (shiftedExpIntegral s n)).SplittingField/ℚ)
        ((ThreeTerm.overQ (shiftedExpIntegral s n)).rootSet
          (ThreeTerm.overQ (shiftedExpIntegral s n)).SplittingField) σ).support.card=p-s := by
  let q := ThreeTerm.overQ (shiftedExpIntegral s n)
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Normal ℚ L := SplittingField.instNormal q
  let : IsGalois ℚ L := ⟨⟩
  let : FaithfulSMul Gal(L/ℚ) (q.rootSet L) := faithful_root_action q
  let : Fact p.Prime := ⟨hp⟩
  let hm := shiftedExpIntegral_monic s n
  have hsepI : q.Separable := shifted_integral_separable hsep
  have h0 : q.coeff 0 ≠ 0 := by
    change ((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).coeff 0 ≠ 0
    rw [coeff_map]
    change ((shiftedExpIntegral s n).coeff 0 : ℚ) ≠ 0
    exact Int.cast_ne_zero.mpr (ne_of_gt (shiftedExpIntegral_coeff_pos s n (j := 0) (by omega)))
  obtain ⟨w,hw⟩ := shifted_integral_initial_edge hp hs hsp hlo hsq
  obtain ⟨P,hP,e,he,_,hv⟩ := index_dvd_order L hp
  let F := 𝓞 L ⧸ P.asIdeal
  let : Field F := Ideal.Quotient.field P.asIdeal
  let : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk P.asIdeal) p, Ideal.Quotient.eq_zero_iff_mem]
    exact (hP p).mpr dvd_rfl)
  have hN : n+s=1*p+(n+s-p) := by omega
  have hr : n+s-p < p := by omega
  have hcast : Int.castRingHom F=algebraMap ℤ F := Subsingleton.elim _ _
  have hcount : ((shiftedExpIntegral s n).map (algebraMap ℤ F)).rootMultiplicity 0=p-s := by
    simpa only [one_mul,hcast] using shiftedExpIntegral_zero_rootMultiplicity F
      (by simpa only [one_mul] using hsp.le) hN hr
  have hsimple : ∀ a : F, a ≠ 0 →
      ((shiftedExpIntegral s n).map (algebraMap ℤ F)).rootMultiplicity a ≤ 1 := by
    intro a ha
    exact shiftedExpIntegral_nonzero_rootMultiplicity_le_one F
      (by simpa only [one_mul] using hsp.le) hN ha
  obtain ⟨β,horbit,hcard⟩ := initial_edge_zero_orbit hp (by omega : 0 < p-s) hm hsepI h0
    (SplittingField.splits q) hw P hP e he hv hcount
  let I := P.asIdeal.inertia Gal(L/ℚ)
  have hfix : ∀ σ : I, ∀ γ ∉ orbit I β, σ • γ=γ := by
    intro σ γ hγ
    apply inertia_fixes_outside_zero hm hsepI (SplittingField.splits q) P hsimple σ γ
    simpa only [← horbit] using hγ
  have hsmall : ∀ γ : q.rootSet L, (orbit I γ).ncard < p := by
    intro γ
    by_cases hγ : γ ∈ integralZeroFiber hm P
    · have hle := orbit_ncard_le_of_fixed (integralZeroFiber_fixed hm P) hγ
      have hc := integralZeroFiber_card hm hsepI (SplittingField.splits q) P
      rw [hcount] at hc
      exact hle.trans_lt (by rw [hc]; omega)
    · have hfixed : γ ∈ fixedPoints I (q.rootSet L) := by
        intro σ
        apply hfix σ γ
        change γ ∉ orbit (P.asIdeal.inertia Gal(L/ℚ)) β
        rw [horbit]
        exact hγ
      have hc : (orbit I γ).ncard=1 := by
        change Nat.card (orbit I γ)=1
        rw [Nat.card_eq_fintype_card]
        exact (mem_fixedPoints_iff_card_orbit_eq_one (M := I) (a := γ)).mp hfixed
      rw [hc]
      exact hp.one_lt
  let : FaithfulSMul Gal(L/ℚ) (𝓞 L) := IsGaloisGroup.faithful (𝓞 ℚ)
  obtain ⟨χ,hW,hC,_⟩ := Inertia.exists_wild_character (G := Gal(L/ℚ)) hp P.ne_bot
  let : IsCyclic (I ⧸ χ.ker) := hC
  let : IsCyclic I := isCyclic_of_small_orbits_and_cyclic_tame_quotient
    (X := q.rootSet L) hp χ.ker hW hsmall
  obtain ⟨σ,hσ,_,hc⟩ := exists_cycle_of_cyclic_action (G := I) β
    (by rw [hcard]; omega) hfix
  exact ⟨σ.val,hσ,hc.trans hcard⟩

end TaylorGalois.Mittag

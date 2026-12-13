import TaylorGalois.CatShortLocal
import TaylorGalois.PermutationGalois
import TaylorGalois.PermutationCatalan
import TaylorGalois.Seki
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Global obstruction to two conjugate Catalan blocks

For a half-size block B the integer D = (n-A)(n-B') cannot be zero,
by transitivity. At the same time it is smaller in absolute value than
9n² and divisible by every prime in the full Catalan interval. Three
such primes force D = 0. The argument applies already for n ≥ 24.
-/

open NumberField Polynomial Finset Equiv MulAction
open scoped Pointwise Classical
noncomputable section
namespace TaylorGalois.Catalan.Pair
open TraceProduct (trace)
variable {n : ℕ}

section Extension
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [hK : Fact (((Q ℚ n).map (algebraMap ℚ K)).Splits)]
    {B : Set ((Q ℚ n).rootSet K)}

omit [IsGalois ℚ K] in
theorem total_sum (hn : 1 ≤ n) (hs : (Q ℚ n).Separable) :
    ∑ i : (Q ℚ n).rootSet K, whole i = -1 := by
  have he : (Q (𝓞 K) n).nextCoeff = 1 := by
    rw [Polynomial.nextCoeff, (Q_monic n).2,if_neg (by omega),coeff_Q hn,c_one,Nat.cast_one]
  rw [whole_factor hs hK.out,prod_X_sub_C_nextCoeff] at he
  exact neg_eq_iff_eq_neg.mp he

theorem shifted_integer (hB : IsBlock (Gal.galActionHom (Q ℚ n) K).range B)
    (hh : 2 * B.ncard = Nat.card ((Q ℚ n).rootSet K)) :
    ∃ D : ℤ, (D:𝓞 K) = shifted n whole B := by
  have hf (σ : Gal(K/ℚ)) : σ • shifted n whole B = shifted n whole B :=
    invariant hB hh (σ := MulSemiringAction.toRingHom _ _ σ)
      (g := action (n := n) σ) (fun i => (action_whole σ i).symm)
  simpa using (invariant_integers (K := K)).1 _ hf

theorem shifted_dvd (hs : (Q ℚ n).Separable)
    (hB : IsBlock (Gal.galActionHom (Q ℚ n) K).range B)
    (hh : 2 * B.ncard = n) {D : ℤ} (hD : (D:𝓞 K) = shifted n whole B)
    {p : ℕ} (hp : p.Prime) (hl : n+1 < p) (hu : p ≤ 2*n)
    (htame : ¬ p ∣ Nat.card Gal(K/ℚ)) : p ∣ D.natAbs := by
  obtain ⟨P,hP⟩ := Reciprocal.prime_above K hp
  have hz : (D:𝓞 K) ∈ P.asIdeal := hD.symm ▸ shifted_mem P hp hl hu hP hs htame hB hh
  apply (hP D.natAbs).mp
  rw [← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 D with hd | hd
  · rwa [abs_of_nonneg hd]
  · rw [abs_of_nonpos hd,Int.cast_neg]
    exact P.asIdeal.neg_mem hz


theorem obstruction (hn : 24 ≤ n) (hi : Irreducible (Q ℚ n))
    (hB : IsBlock (Gal.galActionHom (Q ℚ n) K).range B) (hh : 2 * B.ncard = n)
    (htame : ∀ p : ℕ, p.Prime → n+1 < p → p ≤ 2*n → ¬p ∣ Nat.card Gal(K/ℚ)) :
    False := by
  let G := (Gal.galActionHom (Q ℚ n) K).range
  have : IsPretransitive G ((Q ℚ n).rootSet K) := gal_range_pretransitive (Q ℚ n) hi
  have hc : Nat.card ((Q ℚ n).rootSet K) = n := by
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hi.separable hK.out,(Q_monic n).2]
  have hh' := hh.trans hc.symm
  have ha (g : G) : ∃ σ : 𝓞 K →+* 𝓞 K, ∀ i : (Q ℚ n).rootSet K, σ (whole i) = whole (g • i) := by
    obtain ⟨_,τ,rfl⟩ := g
    obtain ⟨σ,rfl⟩ := Gal.restrict_surjective (Q ℚ n) K τ
    exact ⟨MulSemiringAction.toRingHom _ _ σ,fun i => (action_whole σ i).symm⟩
  have hne : B.Nonempty := (Set.ncard_pos B.toFinite).mp (by omega)
  have hne' : Bᶜ.Nonempty := (Set.ncard_pos Bᶜ.toFinite).mp (by have := Set.ncard_add_ncard_compl B; omega)
  obtain ⟨D,hD⟩ := shifted_integer hB hh'
  have h0 := ne_zero (n := n) hB hh' hne hne' (total_sum (by omega) hi.separable) ha
  apply h0
  rw [← hD,Int.cast_eq_zero]
  refine force_zero hn ?_ (fun p hp hl hu => shifted_dvd hi.separable hB hh hD hp hl hu
    (htame p hp hl hu))
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  apply bound (φ.toRingHom.comp (algebraMap (𝓞 K) K)) (by omega) hc hh _ hD
  intro i
  change ‖φ i.val‖ < 4
  apply norm_lt_four (by omega : 1 ≤ n)
  have h := (mem_rootSet.mp i.property).2
  rw [← eval_map_algebraMap,map_Q] at h
  rw [← map_Q φ.toRingHom]
  exact Polynomial.IsRoot.map (f := φ.toRingHom) h

end Extension

/-- No half-size block in the actual Galois action. -/
theorem no_half (hn : 24 ≤ n)
    [Fact (((Q ℚ n).map (algebraMap ℚ (Q ℚ n).SplittingField)).Splits)]
    (B : Set ((Q ℚ n).rootSet (Q ℚ n).SplittingField))
    (hB : IsBlock (Gal.galActionHom (Q ℚ n) (Q ℚ n).SplittingField).range B) (hh : 2 * B.ncard = n) : False := by
  let K := (Q ℚ n).SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal (Q ℚ n)
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  let hK : Fact (((Q ℚ n).map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits (Q ℚ n)⟩
  have hi := irreducible_Q (by omega : 0 < n)
  refine obstruction (K := K) hn hi hB hh ?_
  intro p hp hl _ hd
  have hdiv : Nat.card Gal(K/ℚ) ∣ Nat.card (Equiv.Perm ((Q ℚ n).rootSet K)) :=
    Subgroup.card_dvd_of_injective _ (Gal.galActionHom_injective (Q ℚ n) K)
  rw [Nat.card_perm] at hdiv
  have h := hp.dvd_factorial.mp (hd.trans hdiv)
  rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hi.separable hK.out,(Q_monic n).2] at h
  omega

/-- The short proof of symmetry, with the prime supply in packet form. -/
theorem symmetric_of_primes (hn : 33 ≤ n) (packet : HasPacket n) :
    Central.image (Q ℚ n) = ⊤ := by
  let f := Q ℚ n
  let K := f.SplittingField
  let hK : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits f⟩
  have hi := irreducible_Q (by omega : 0 < n)
  let G : Subgroup (Perm (f.rootSet K)) := Central.image f
  have : IsPretransitive G (f.rootSet K) :=
    gal_range_pretransitive (E := K) f hi
  have hc : Nat.card (f.rootSet K) = n := by
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hi.separable hK.out,(Q_monic n).2]
  apply symmetric_of_packet (G := G) hn hc packet (no_half (n := n) (by omega))
  rintro p ⟨hp,hl,hb⟩
  exact image_cycle_rat hp hl (by omega) (by omega) hi.separable

end TaylorGalois.Catalan.Pair

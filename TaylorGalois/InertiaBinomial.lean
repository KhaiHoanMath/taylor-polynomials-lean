import TaylorGalois.InertiaRoot
import TaylorGalois.BinomialNumberField
import TaylorGalois.AffineSplitting

/-!
# The inertia element for binomial sections

The change of variable x ↦ (1 - x)/t commutes with all automorphisms over
the ground field, so the two orbits found for the reciprocal section give
the same cycle lengths on the roots of the scaled binomial section.
-/

open Polynomial NumberField IsDedekindDomain
open TaylorGalois.Reciprocal TaylorGalois.Binomial
open scoped Classical

namespace TaylorGalois.Inertia

variable {F : Type*} [Field F] [NumberField F] {a : ℤ} {d n p j : ℕ}

/-- The inertia element on the actual roots of a scaled binomial section. -/
theorem scaled_cycles (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a)
    (w : Witness a d n p j)
    (hu : ∀ Q : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ Q.asIdeal ^ 2)
    {t : F} (ht : t ≠ 0) :
    ∃ δ ∈ Central.image (scaled ((a : F)/d) t n),
      δ.cycleType = part j + part (n - j) := by
  let s : F := (a : F)/d
  let g := scaled s t n
  let f := row a d n (multiplier n)
  let K := g.SplittingField
  let u : K → K := fun x => algebraMap F K t⁻¹ * (1 - x)
  have hs : Admissible s := admissible_rat F hd ha
  have hg : g.natDegree = n := natDegree_scaled hs ht n
  have hfin (i : ℕ) (hi : i ≤ n) : multiplier n i ≠ 0 := multiplier_ne_zero hi
  have hf : f.natDegree = n := w.degree hfin
  have hmap : (T s n).map (algebraMap F K) = f.map (algebraMap ℚ K) := by
    unfold s
    rw [T_rat_map F a hd, map_map]
    exact congrArg (fun i => f.map i) (Subsingleton.elim _ _)
  have hsplit : (f.map (algebraMap ℚ K)).Splits := by
    rw [← hmap]
    exact T_splits hs ht (SplittingField.splits g)
  have hinj : Function.Injective u := by
    intro x y hxy
    have ht' := (map_ne_zero_iff _ (algebraMap F K).injective).mpr (inv_ne_zero ht)
    have h : 1 - x = 1 - y := mul_left_cancel₀ ht' hxy
    exact sub_right_inj.mp h
  have hcomm (τ : Gal(K/F)) (x : K) : τ (u x) = u (τ x) := by
    unfold u
    rw [map_mul, τ.commutes, map_sub, map_one]
  have hr (x : K) (hx : (f.map (algebraMap ℚ K)).IsRoot x) : u x ∈ g.rootSet K := by
    let l : F[X] := C t⁻¹ * (1 - X)
    have hcomp : g.comp l = C (b (s+1) n) * T s n := by
      rw [show g = scaled s t n from rfl, scaled, comp_assoc, mul_comp, C_comp, X_comp,
        ← affine_B hs]
      simp [l, ← mul_assoc, ← map_mul, ht]
    have hx' : aeval x (T s n) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hmap]
      exact hx
    have hl : aeval x l = u x := by
      rw [show l = C t⁻¹ * (1 - X) from rfl, map_mul, aeval_C, map_sub, map_one, aeval_X]
    have hne : g ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hg
      exact (w.pos.trans_le w.le).ne hg
    rw [mem_rootSet_of_ne hne, ← hl, ← aeval_comp, hcomp, map_mul, hx', mul_zero]
  have : Fact p.Prime := ⟨w.prime⟩
  have edge : TwoEdge (pOrder p) f j :=
    w.twoEdge hfin (fun _ hi => multiplier_unit w.prime w.large hi)
  simpa only [hf] using image_cycleType edge (hf.trans_lt w.large) hu g
    (hg.trans hf.symm).le hsplit u hinj hcomm hr

/-- The unscaled binomial sections. -/
theorem binomial_cycles (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a)
    (w : Witness a d n p j)
    (hu : ∀ Q : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ Q.asIdeal ^ 2) :
    ∃ δ ∈ Central.image (B ((a : F)/d) n), δ.cycleType = part j + part (n - j) := by
  rw [← scaled_one ((a : F)/d) n]
  exact scaled_cycles hd ha w hu (t := (1 : F)) one_ne_zero

/-- The central-binomial sections, including the endpoint prime 2n+1. -/
theorem central_cycles (hn : 2 ≤ n) (hp : p.Prime) (hl : n < p) (hr : p ≤ 2*n+1)
    (hu : ∀ Q : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ Q.asIdeal ^ 2) :
    ∃ δ ∈ Central.image (central F n), δ.cycleType = part (p/2) + part (n - p/2) := by
  have he : (1 : F) / 2 = ((1:ℤ):F) / ((2:ℕ):F) := by norm_num
  rw [central_eq_scaled F n, he]
  exact scaled_cycles (by decide : 2 ≠ (0:ℕ)) (by decide : ¬((2:ℕ):ℤ) ∣ 1)
      (half_witness hn hp hl hr) hu (t := (4:F)) (by norm_num)

end TaylorGalois.Inertia

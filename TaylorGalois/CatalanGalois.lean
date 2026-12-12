import TaylorGalois.CatalanGlobal
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Galois-theoretic exclusion of two blocks for the Catalan reciprocal

Over any finite Galois extension of the rationals, two equal-size blocks
of roots of `Q n` with `n ≥ 24` cannot be permuted transitively. The
hypotheses are stated as a factorization and the natural Galois action on
its factors. No hypotheses about ramification or the primes are required.
-/

open Polynomial NumberField

namespace TaylorGalois.Catalan
noncomputable section

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- A coefficient automorphism preserves the unordered pair of factors. -/
def Preserves (σ : R →+* R) (x y : ι → R) : Prop :=
  ((block x).map σ = block x ∧ (block y).map σ = block y) ∨
  ((block x).map σ = block y ∧ (block y).map σ = block x)

private theorem coeff_action {σ : R →+* R} {x y : ι → R}
    (h : (block x).map σ = block y) (j : ℕ) :
    σ ((block x).coeff j) = (block y).coeff j := by
  rw [← coeff_map, h]

private theorem trace_action {σ : R →+* R} {x y : ι → R}
    (h : (block x).map σ = block y) : σ (tr x) = tr y := by
  rw [map_tr]
  apply neg_injective
  rw [← block_next, ← block_next, ← map_block, h]

/-- Joint invariants of an unordered pair of integral factors descend to
integers. In particular this applies to the product of the two traces. -/
theorem integral_invariants {Γ : Type*} (act : Γ → R →+* R)
    (fixed : ∀ z : R, (∀ σ, act σ z = z) → ∃ m : ℤ, (m : R) = z)
    {x y : ι → R} (hp : ∀ σ, Preserves (act σ) x y) :
    Invariants x y ∧ ∃ T : ℤ, (T : R) = tr x * tr y := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply fixed
    intro σ
    rcases hp σ with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rw [map_add, coeff_action hx, coeff_action hy]
    exact add_comm _ _
  · apply fixed
    intro σ
    rcases hp σ with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rw [map_add, map_mul, map_mul, coeff_action hx, coeff_action hy,
        trace_action hx, trace_action hy]
    exact add_comm _ _
  · intro j
    apply fixed
    intro σ
    rcases hp σ with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      simp only [map_mul, map_sub, coeff_action hx, coeff_action hy]
    ring
  · intro j
    apply fixed
    intro σ
    rcases hp σ with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rw [map_pow, map_sub, coeff_action hx, coeff_action hy]
    ring
  · apply fixed
    intro σ
    rcases hp σ with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rw [map_mul, trace_action hx, trace_action hy]
    exact mul_comm _ _

private theorem unit_of_reverse_unit {f : ℚ[X]} (hc : f.coeff 0 ≠ 0)
    (hu : IsUnit f.reverse) : IsUnit f := by
  have hd : f.natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← natDegree_eq_zero_of_isUnit hu]
    apply le_natDegree_of_ne_zero
    rw [coeff_reverse, revAt_le le_rfl, Nat.sub_self]
    exact hc
  rw [eq_C_of_natDegree_eq_zero hd] at hu ⊢
  simpa only [reverse_C] using hu

/-- The irreducibility statement used below follows from Seki's statement
for the original Catalan section by reversing a hypothetical factorization. -/
theorem irreducible_Q_of_P {n : ℕ} (hn : 0 < n) (hi : Irreducible (P ℚ n)) :
    Irreducible (Q ℚ n) := by
  refine ⟨not_isUnit_of_natDegree_pos _ (by rwa [(Q_monic n).2]), ?_⟩
  intro f g hfg
  have hc : (Q ℚ n).coeff 0 ≠ 0 := by
    have he := coeff_Q (R := ℚ) (le_refl n)
    rw [Nat.sub_self] at he
    rw [he]
    exact Nat.cast_ne_zero.mpr (c_pos n).ne'
  rw [hfg, mul_coeff_zero] at hc
  rw [← reverse_Q, hfg, reverse_mul_of_domain] at hi
  exact (hi.isUnit_or_isUnit rfl).imp (unit_of_reverse_unit (left_ne_zero_of_mul hc))
    (unit_of_reverse_unit (right_ne_zero_of_mul hc))

section NumberField

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

private def restrictAut (σ : L ≃ₐ[ℚ] L) : 𝓞 L →+* 𝓞 L :=
  RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom

private theorem fixed_integer (z : 𝓞 L) (h : ∀ σ, restrictAut σ z = z) :
    ∃ m : ℤ, (m : 𝓞 L) = z := by
  have hf : ∀ σ : L ≃ₐ[ℚ] L, σ (z : L) = (z : L) := fun σ ↦
    congrArg (algebraMap (𝓞 L) L) (h σ)
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (z : L)).mpr hf
  have hi : IsIntegral ℤ (z : L) := RingOfIntegers.isIntegral_coe z
  rw [← hq] at hi
  have hq' : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ L)).mp hi
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hq'
  refine ⟨m, RingOfIntegers.ext ?_⟩
  calc
    ((m : 𝓞 L) : L) = (m : L) := map_intCast (algebraMap (𝓞 L) L) m
    _ = algebraMap ℚ L q := by rw [← hm]; simp
    _ = (z : L) := hq

omit [IsGalois ℚ L] [NumberField L] in
private theorem lift_integral {n : ℕ} {x y : ι → L} (h : Q L n = block x * block y) :
    ∃ u : ι → 𝓞 L, (algebraMap (𝓞 L) L) ∘ u = x := by
  have hi (i : ι) : IsIntegral ℤ (x i) := by
    refine ⟨Q ℤ n, (Q_monic n).1, ?_⟩
    rw [eval₂_eq_eval_map, map_Q, h, eval_mul,
      show (block x).eval (x i) = 0 from root_block x i, zero_mul]
  exact ⟨fun i ↦ ⟨x i, hi i⟩, rfl⟩

omit [IsGalois ℚ L] in
private theorem lift_action {x y : ι → L} {u v : ι → 𝓞 L}
    (hu : (algebraMap (𝓞 L) L) ∘ u = x) (hv : (algebraMap (𝓞 L) L) ∘ v = y)
    {σ : L ≃ₐ[ℚ] L} (h : (block x).map σ.toRingEquiv.toRingHom = block y) :
    (block u).map (restrictAut σ) = block v := by
  apply Polynomial.map_injective (algebraMap (𝓞 L) L) RingOfIntegers.coe_injective
  rw [map_block, map_block, map_block, hv]
  rw [← hu, map_block] at h
  exact h

/-- The two-block obstruction in §5 for any finite Galois extension of ℚ.
The sole action hypotheses say that every automorphism preserves the pair
and that some automorphism exchanges the factors. -/
theorem no_two_blocks {n : ℕ} (hn : 24 ≤ n) (hcard : 2 * Fintype.card ι = n)
    {x y : ι → L} (h : Q L n = block x * block y)
    (hp : ∀ σ : L ≃ₐ[ℚ] L, Preserves σ.toRingEquiv.toRingHom x y)
    (hs : ∃ σ : L ≃ₐ[ℚ] L, (block x).map σ.toRingEquiv.toRingHom = block y) : False := by
  obtain ⟨u, hu⟩ := lift_integral h
  obtain ⟨v, hv⟩ := lift_integral (x := y) (y := x) (h.trans (mul_comm _ _))
  have h' : Q (𝓞 L) n = block u * block v := by
    apply Polynomial.map_injective (algebraMap (𝓞 L) L) RingOfIntegers.coe_injective
    rw [map_Q, Polynomial.map_mul, map_block, map_block, hu, hv, h]
  have hp' : ∀ σ, Preserves (restrictAut σ) u v := by
    intro σ
    rcases hp σ with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Or.inl ⟨lift_action hu hu hx, lift_action hv hv hy⟩
    · exact Or.inr ⟨lift_action hu hv hx, lift_action hv hu hy⟩
  obtain ⟨inv,T,hT⟩ := integral_invariants restrictAut fixed_integer hp'
  obtain ⟨σ,hσ⟩ := hs
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact no_exchange (φ.toRingHom.comp (algebraMap (𝓞 L) L)) hn hcard h' inv hT
    (restrictAut σ) (trace_action (lift_action hu hv hσ))

/-- Seki's irreducibility hypothesis suffices. A fixed factor would descend
to a proper rational factor, so the action necessarily exchanges the blocks. -/
theorem no_two_blocks_of_irreducible {n : ℕ} (hn : 24 ≤ n)
    (hcard : 2 * Fintype.card ι = n) (hi : Irreducible (Q ℚ n))
    {x y : ι → L} (h : Q L n = block x * block y)
    (hp : ∀ σ : L ≃ₐ[ℚ] L, Preserves σ.toRingEquiv.toRingHom x y) : False := by
  apply no_two_blocks hn hcard h hp
  by_contra hs
  have hf : ∀ σ : L ≃ₐ[ℚ] L,
      (block x).map σ.toRingEquiv.toRingHom = block x ∧
      (block y).map σ.toRingEquiv.toRingHom = block y := by
    intro σ
    exact (hp σ).resolve_right fun hσ ↦ hs ⟨σ,hσ.1⟩
  have lift (z : ι → L)
      (hz : ∀ σ : L ≃ₐ[ℚ] L, (block z).map σ.toRingEquiv.toRingHom = block z) :
      block z ∈ Polynomial.lifts (algebraMap ℚ L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    exact fun σ ↦ coeff_action (hz σ) j
  obtain ⟨A,hA,hAd⟩ := exists_natDegree_eq_of_mem_lifts (lift x fun σ ↦ (hf σ).1)
  obtain ⟨B,hB,hBd⟩ := exists_natDegree_eq_of_mem_lifts (lift y fun σ ↦ (hf σ).2)
  have hab : Q ℚ n = A * B := by
    apply Polynomial.map_injective (algebraMap ℚ L) (algebraMap ℚ L).injective
    rw [map_Q, Polynomial.map_mul, hA, hB, h]
  rw [block_degree] at hAd hBd
  exact (hi.isUnit_or_isUnit hab).elim
    (not_isUnit_of_natDegree_pos A (by omega))
    (not_isUnit_of_natDegree_pos B (by omega))

end NumberField
end
end TaylorGalois.Catalan

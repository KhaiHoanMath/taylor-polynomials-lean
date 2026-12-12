import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The obstruction to preserving an arbitrary prefix for one more step

A separable nontrivial composition cannot have the full symmetric action.
This applies directly to the translated binomial prefix in §7, without
an irreducibility assumption or any assumption on the constant term.
-/

open Polynomial

namespace TaylorGalois.Frequency

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Normal F E]

theorem composition_not_full {p f g : F[X]} (hc : p = f.comp g)
    (hf : 1 < f.natDegree) (hg : 1 < g.natDegree)
    (hp : p.Separable) [hs : Fact ((p.map (algebraMap F E)).Splits)] :
    (Gal.galActionHom p E).range ≠ ⊤ := by
  classical
  have hd : Fintype.card (p.rootSet E) = f.natDegree * g.natDegree := by
    rw [card_rootSet_eq_natDegree hp hs.out, hc, natDegree_comp]
  have hf₀ : f ≠ 0 := ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega)
  let w : p.rootSet E → f.rootSet E := fun z =>
    ⟨aeval z.val g, by
      rw [mem_rootSet_of_ne hf₀, ← aeval_comp, ← hc]
      exact (mem_rootSet_of_ne hp.ne_zero).mp z.property⟩
  have hcard : Fintype.card (f.rootSet E) < Fintype.card (p.rootSet E) := by
    rw [hd, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    refine (ncard_rootSet_le _ _).trans_lt ?_
    simpa using Nat.mul_lt_mul_of_pos_left hg (show 0 < f.natDegree by omega)
  obtain ⟨x, y, hxy, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt w hcard
  have hpair : aeval x.val g = aeval y.val g := congrArg Subtype.val heq
  intro hall
  have hcst (z : p.rootSet E) : aeval z.val g = aeval x.val g := by
    by_cases hxz : x = z
    · rw [hxz]
    have hswap : Equiv.swap y z ∈ (Gal.galActionHom p E).range := by simp [hall]
    obtain ⟨σ, hσ⟩ := hswap
    obtain ⟨γ, rfl⟩ := Gal.restrict_surjective p E σ
    have hγ (u : p.rootSet E) : (Equiv.swap y z u).val = γ u.val := by
      rw [← hσ, Gal.galActionHom_restrict]
    have h := congrArg γ hpair
    rw [← aeval_algHom_apply, ← aeval_algHom_apply, ← hγ x, ← hγ y,
      Equiv.swap_apply_of_ne_of_ne hxy hxz, Equiv.swap_apply_left] at h
    exact h.symm
  let G := g.map (algebraMap F E) - C (aeval x.val g)
  have hdG : G.natDegree = g.natDegree := by
    unfold G
    rw [natDegree_sub_C, natDegree_map]
  have hG : G ≠ 0 := ne_zero_of_natDegree_gt (hdG.symm ▸ (show 0 < g.natDegree by omega))
  have hsub : p.rootSet E ⊆ G.rootSet E := by
    intro z hz
    rw [mem_rootSet_of_ne hG, coe_aeval_eq_eval]
    unfold G
    rw [eval_sub, eval_map_algebraMap, eval_C, sub_eq_zero]
    exact hcst ⟨z, hz⟩
  have hle := (Set.ncard_le_ncard hsub).trans (ncard_rootSet_le G E)
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hd, hdG] at hle
  exact (show g.natDegree < f.natDegree * g.natDegree from
    by simpa using Nat.mul_lt_mul_of_pos_right hf (show 0 < g.natDegree by omega)).not_ge hle

/-- For composite `d = a*b`, the prefix with reversal `(X+1)^d - 1`
cannot be followed immediately by a full symmetric section. -/
theorem translated_binomial_not_full {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (c : F) {p : F[X]} (he : p = (X + C 1)^(a*b) - C c)
    (hp : p.Separable) [Fact ((p.map (algebraMap F E)).Splits)] :
    (Gal.galActionHom p E).range ≠ ⊤ := by
  refine composition_not_full (f := X^b - C c) (g := (X + C 1)^a) ?_ ?_ ?_ hp
  · rw [he, sub_comp, pow_comp, X_comp, C_comp, pow_mul]
  · rwa [natDegree_sub_C, natDegree_X_pow]
  · rwa [natDegree_pow, natDegree_X_add_C, Nat.mul_one]

end TaylorGalois.Frequency

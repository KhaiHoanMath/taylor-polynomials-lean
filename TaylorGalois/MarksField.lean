import TaylorGalois.Marks
import TaylorGalois.MarksFieldLifting

/-!
# Frobenius marks count degree-one primes

Reduce the coset embeddings of a fixed field. At a good prime these
reductions remain distinct, and Frobenius fixes an embedding label
precisely when its kernel has norm p. The equivalence below is uniform in
the choice of a reduction and an arithmetic Frobenius lift.
-/

noncomputable section
namespace TaylorGalois.Marks
open NumberField IsDedekindDomain IntermediateField Filter MulAction

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable (H : Subgroup Gal(K/ℚ)) {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

omit [IsGalois ℚ K] in
theorem fixed_iff_norm (ρ : 𝓞 K →+* k) (σ : Gal(K/ℚ))
    (hσ : ∀ x : 𝓞 K, ρ (σ • x) = ρ x ^ p) (hi : Function.Injective (reduceEmbedding H ρ))
    (q : Gal(K/ℚ) ⧸ H) :
    σ • q = q ↔ Ideal.absNorm (RingHom.ker (reduceEmbedding H ρ q)) = p := by
  have he (x : 𝓞 (fixedField H)) :
      reduceEmbedding H ρ (σ • q) x = reduceEmbedding H ρ q x ^ p := by
    simp only [reduceEmbedding,RingHom.comp_apply,embedding_smul,hσ]
  rw [ker_norm_iff]
  exact ⟨fun h x => by rw [← he,h],fun h => hi (RingHom.ext fun x => (he x).trans (h x))⟩

/-- A fixed coset maps to the kernel of its reduced embedding. -/
def fixedCosetEquiv (ρ : 𝓞 K →+* k) (σ : Gal(K/ℚ))
    (hσ : ∀ x : 𝓞 K, ρ (σ • x) = ρ x ^ p) (hi : Function.Injective (reduceEmbedding H ρ)) :
    fixedBy (Gal(K/ℚ) ⧸ H) σ ≃ PrimesOfNorm (fixedField H) p := by
  let f : fixedBy (Gal(K/ℚ) ⧸ H) σ → PrimesOfNorm (fixedField H) p :=
    fun q => ⟨⟨RingHom.ker (reduceEmbedding H ρ q.val),RingHom.ker_isPrime _,
      ker_ne_bot p _⟩,(fixed_iff_norm H ρ σ hσ hi q.val).mp q.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro q r he
    exact Subtype.ext (hi (eq_of_ker_eq _ _ (f q).property
      (congrArg (fun v : PrimesOfNorm (fixedField H) p => v.val.asIdeal) he)))
  · intro v
    obtain ⟨q,hq⟩ := exists_reduced_embedding H ρ v
    have hfix := (fixed_iff_norm H ρ σ hσ hi q).mpr (by rw [hq];exact v.property)
    exact ⟨⟨q,hfix⟩,Subtype.ext (HeightOneSpectrum.ext hq)⟩

/-- A mark is the number of primes of norm p in the fixed field,
outside a finite set of rational primes. -/
theorem fixed_points_of_frobenius (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (H : Subgroup Gal(K/ℚ)) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (k : Type) [Field k] [Finite k] [CharP k p]
      (ρ : 𝓞 K →+* k) (σ : Gal(K/ℚ)), (∀ x : 𝓞 K, ρ (σ • x) = ρ x ^ p) →
      mark H σ = Nat.card (PrimesOfNorm (fixedField H) p) := by
  filter_upwards [eventually_injective H] with p hp hpr k _ _ _ ρ σ hσ
  let : Fact p.Prime := ⟨hpr⟩
  exact Nat.card_congr (fixedCosetEquiv H ρ σ hσ (hp k ρ))

end TaylorGalois.Marks

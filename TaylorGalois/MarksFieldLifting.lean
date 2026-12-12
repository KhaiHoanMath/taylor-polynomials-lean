import TaylorGalois.MarksFieldCosets

/-!
# Every degree-one place is a reduced embedding

Lift a prime in the fixed field to the Galois closure, then move it
to the chosen reduction prime by transitivity.
-/

noncomputable section
namespace TaylorGalois.Marks
open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

omit [NumberField K] in
theorem over_of_mem (I : Ideal (𝓞 K)) [hi : I.IsPrime] (hm : (p:𝓞 K) ∈ I) :
    I.LiesOver (Ideal.span ({(p:ℤ)} : Set ℤ)) := by
  have hp := (Fact.out : p.Prime)
  have hne : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hs := (Ideal.span_singleton_prime hne).mpr (Nat.prime_iff_prime_int.mp hp)
  have hmax := hs.isMaximal (mt Ideal.span_singleton_eq_bot.mp hne)
  have hu : (I.under ℤ).IsPrime := inferInstance
  refine ⟨hmax.eq_of_le hu.ne_top ?_⟩
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_under,map_natCast]
  exact hm

variable [IsGalois ℚ K] (H : Subgroup Gal(K/ℚ))

theorem exists_reduced_embedding (ρ : 𝓞 K →+* k) (v : PrimesOfNorm (fixedField H) p) :
    ∃ q : Gal(K/ℚ) ⧸ H, RingHom.ker (reduceEmbedding H ρ q) = v.val.asIdeal := by
  let I := v.val.asIdeal
  have hp : (p:𝓞 (fixedField H)) ∈ I := v.property ▸ Ideal.absNorm_mem I
  have hi : I.IsPrime := v.val.isPrime
  have hov := over_of_mem I hp
  obtain ⟨⟨J,hj,hji⟩⟩ := (inferInstance : Nonempty (Ideal.primesOver I (𝓞 K)))
  let P := Ideal.span ({(p:ℤ)} : Set ℤ)
  have hjp : J.LiesOver P := Ideal.LiesOver.trans J I P
  have hk : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  have hρ : (RingHom.ker ρ).LiesOver P := over_of_mem _ (by
    rw [RingHom.mem_ker,map_natCast,CharP.cast_eq_zero k p])
  obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup P J (RingHom.ker ρ) Gal(K/ℚ)
  refine ⟨↑g,Eq.symm ?_⟩
  apply (hi.isMaximal v.val.ne_bot).eq_of_le (RingHom.ker_isPrime _).ne_top
  intro x hx
  rw [Ideal.over_def J I,Ideal.mem_under] at hx
  rw [reduceEmbedding,embedding_mk,RingHom.mem_ker,RingHom.comp_apply,conjugate_apply,
    ← RingHom.mem_ker,← hg]
  exact Ideal.smul_mem_pointwise_smul g _ J hx

end TaylorGalois.Marks

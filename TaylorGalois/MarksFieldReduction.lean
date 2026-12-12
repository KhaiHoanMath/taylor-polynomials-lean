import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Degree-one primes and reduction homomorphisms

For a reduction into a field of characteristic p, its kernel has absolute
norm p precisely when the image is contained in the prime field. In that
case the kernel determines the reduction uniquely.
-/

noncomputable section
namespace TaylorGalois.Marks
open NumberField IsDedekindDomain Filter

variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

/-- The nonzero primes of norm p in a number field. -/
abbrev PrimesOfNorm (L : Type) [Field L] [NumberField L] (p : ℕ) :=
  {v : HeightOneSpectrum (𝓞 L) // Ideal.absNorm v.asIdeal = p}

theorem ker_ne_bot (p : ℕ) [Fact p.Prime] [CharP k p] (ρ : 𝓞 K →+* k) :
    RingHom.ker ρ ≠ ⊥ := by
  intro he
  have hm : (p:𝓞 K) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr (by
    rw [map_natCast,CharP.cast_eq_zero k p])
  rw [he,Ideal.mem_bot] at hm
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast hm)

theorem ker_norm_iff (ρ : 𝓞 K →+* k) :
    Ideal.absNorm (RingHom.ker ρ) = p ↔ ∀ x, ρ x ^ p = ρ x := by
  classical
  have he : Ideal.absNorm (RingHom.ker ρ) = Nat.card ρ.range :=
    Nat.card_congr (RingHom.quotientKerEquivRange ρ).toEquiv
  rw [he]
  let : CharP ρ.range p := ⟨fun n => by
    rw [← Subtype.coe_inj]
    exact CharP.cast_eq_zero_iff k p n⟩
  let f : ZMod p →+* ρ.range := ZMod.castHom (dvd_refl p) _
  have hi : Function.Injective f := f.injective
  have : Finite ρ.range := by
    have h : Ideal.absNorm (RingHom.ker ρ) ≠ 0 :=
      mt Ideal.absNorm_eq_zero_iff.mp (ker_ne_bot p ρ)
    rw [he] at h
    exact Nat.finite_of_card_ne_zero h
  constructor
  · intro h x
    have hs := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,(Nat.card_zmod p).trans h.symm⟩).2
    obtain ⟨z,hz⟩ := hs (ρ.rangeRestrict x)
    have hx : ρ x = (f z:k) := congrArg Subtype.val hz.symm
    rw [hx,← Subring.coe_pow,← map_pow,ZMod.pow_card]
  · intro h
    have hs : Function.Surjective f := by
      rintro ⟨x,y,rfl⟩
      obtain ⟨z,hz⟩ := (mem_bot_iff_intCast p k).mp
        ((Subfield.mem_bot_iff_pow_eq_self k p).mpr (h y))
      exact ⟨z,Subtype.ext (by rw [map_intCast];exact hz)⟩
    exact ((Nat.bijective_iff_injective_and_card f).mp ⟨hi,hs⟩).2.symm.trans (Nat.card_zmod p)

theorem eq_of_ker_eq (ρ τ : 𝓞 K →+* k) (h : Ideal.absNorm (RingHom.ker ρ) = p)
    (he : RingHom.ker ρ = RingHom.ker τ) : ρ = τ := by
  ext x
  obtain ⟨z,hz⟩ := (mem_bot_iff_intCast p k).mp
    ((Subfield.mem_bot_iff_pow_eq_self k p).mpr ((ker_norm_iff ρ).mp h x))
  have hm : x - z ∈ RingHom.ker ρ := RingHom.mem_ker.mpr (by rw [map_sub,map_intCast,hz,sub_self])
  rw [he,RingHom.mem_ker,map_sub,map_intCast,hz,sub_eq_zero] at hm
  exact hm.symm

theorem reduction_separates {x y : 𝓞 K} (h : x ≠ y) :
    ∀ᶠ p : ℕ in atTop, ∀ (k : Type) [Field k] [CharP k p] (ρ : 𝓞 K →+* k),
      ρ x ≠ ρ y := by
  let I := Ideal.span ({x-y} : Set (𝓞 K))
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (sub_ne_zero.mpr h)
  have hpos := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  filter_upwards [eventually_gt_atTop I.absNorm] with p hp k _ _ ρ hρ
  have hle : I ≤ RingHom.ker ρ := (Ideal.span_singleton_le_iff_mem _).mpr
    (RingHom.mem_ker.mpr (by rw [map_sub,hρ,sub_self]))
  have hm := hle (Ideal.absNorm_mem I)
  rw [RingHom.mem_ker,map_natCast,CharP.cast_eq_zero_iff k p] at hm
  exact (not_le_of_gt hp) (Nat.le_of_dvd hpos hm)

end TaylorGalois.Marks

import TaylorGalois.CountFieldClasses
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# A finite discriminant bound for the square classes of a number field

Suppose `x² = D` with `|D|` squarefree. Multiplication by `x y` on the ring
of integers is nilpotent modulo each prime dividing `D`. Its trace vanishes
there. The trace pairing then detects ramification, by the adjugate identity
in any integral basis. This works at the prime two as well.
-/

namespace TaylorGalois.Binomial.CountField.Enumeration
open NumberField Module Finset Matrix

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (b : Basis (Fin n) ℤ (𝓞 F))

include b
theorem degree : finrank ℚ F = n := by
  rw [← RingOfIntegers.rank,finrank_eq_card_basis b,Fintype.card_fin]

theorem det_trace : (Algebra.traceMatrix ℤ b).det = discr F :=
  discr_eq_discr F b

/-- Cramer's rule for the coordinates in an integral basis. -/
theorem coordinate (x : 𝓞 F) (i : Fin n) :
    discr F * b.repr x i =
      ∑ j, (Algebra.traceMatrix ℤ b).adjugate i j * Algebra.trace ℤ (𝓞 F) (b j * x) := by
  let T := Algebra.traceMatrix ℤ b
  let u : Fin n → ℤ := fun j => b.repr x j
  have he : T *ᵥ u = fun j => Algebra.trace ℤ (𝓞 F) (b j * x) := by
    ext j
    simp only [T,u,mulVec,dotProduct,Algebra.traceMatrix_apply,Algebra.traceForm_apply]
    conv_rhs => rw [← b.sum_repr x,mul_sum,map_sum]
    simp only [mul_smul_comm,map_smul,smul_eq_mul,mul_comm]
  have ht := congrArg (fun v => T.adjugate *ᵥ v) he
  simp only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at ht
  rw [← det_trace b]
  exact congrFun ht i

omit [NumberField F] in
private theorem divides_trace {D : ℤ} {x : 𝓞 F} (hx : x^2 = (D : 𝓞 F))
    {p : ℕ} (hp : p.Prime) (hd : (p:ℤ) ∣ D) (y : 𝓞 F) :
    (p:ℤ) ∣ Algebra.trace ℤ (𝓞 F) (y * x) := by
  let : Fact p.Prime := ⟨hp⟩
  let ρ : 𝓞 F →+* Matrix (Fin n) (Fin n) (ZMod p) :=
    (Int.castRingHom (ZMod p)).mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom
  have hn : IsNilpotent (ρ (y*x)) := by
    refine ⟨2,?_⟩
    rw [← map_pow,mul_pow,hx,map_mul,map_intCast]
    have hzero := (CharP.intCast_eq_zero_iff (ZMod p) p D).mpr hd
    have hm : (D : Matrix (Fin n) (Fin n) (ZMod p)) = 0 := by
      ext i j
      simp [Matrix.intCast_apply,hzero]
    rw [hm,mul_zero]
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p, Algebra.trace_eq_matrix_trace b]
  simpa only [ρ, RingHom.comp_apply,RingHom.mapMatrix_apply,Matrix.trace,
    diag_apply,Matrix.map_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    Int.coe_castRingHom,Int.cast_sum] using ht

private theorem cast_dvd {a d : ℤ} (h : (a : 𝓞 F) ∣ (d : 𝓞 F)) : a ∣ d := by
  obtain ⟨M,hM⟩ := map_dvd (Algebra.leftMulMatrix b) h
  have hpos : 0 < n := (degree b) ▸ finrank_pos
  let i : Fin n := ⟨0,hpos⟩
  rw [map_intCast,map_intCast,← zsmul_eq_mul] at hM
  refine ⟨M i i,?_⟩
  simpa [Matrix.intCast_apply, zsmul_eq_mul] using congrArg (fun A => A i i) hM

theorem radicand_dvd {D : ℤ} (hs : Squarefree D.natAbs)
    {x : 𝓞 F} (hx : x^2 = (D : 𝓞 F)) : D.natAbs ∣ (discr F).natAbs := by
  have hd := Int.natAbs_ne_zero.mpr (discr_ne_zero F)
  rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hd]
  intro p hp
  obtain ⟨hpr,hpD,_⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨hpr,?_,hd⟩
  rw [← Int.natCast_dvd]
  by_contra hnd
  have hc (i : Fin n) : (p:ℤ) ∣ b.repr x i := by
    apply ((Nat.prime_iff_prime_int.mp hpr).dvd_mul.mp _).resolve_left hnd
    rw [coordinate b]
    exact dvd_sum fun j _ => dvd_mul_of_dvd_right
      (divides_trace b hx hpr (Int.natCast_dvd.mpr hpD) (b j)) _
  have hx' : (p:𝓞 F) ∣ x := by
    rw [← b.sum_repr x]
    apply dvd_sum
    intro i _
    rw [zsmul_eq_mul]
    exact dvd_mul_of_dvd_left (by simpa using map_dvd (Int.castRingHom (𝓞 F)) (hc i)) _
  have hd' : (((p*p:ℕ):ℤ):𝓞 F) ∣ (D:𝓞 F) := by
    rw [← hx]
    push_cast
    simpa [sq] using pow_dvd_pow_of_dvd hx' 2
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hpr (Int.natCast_dvd.mp (cast_dvd b hd'))

end TaylorGalois.Binomial.CountField.Enumeration

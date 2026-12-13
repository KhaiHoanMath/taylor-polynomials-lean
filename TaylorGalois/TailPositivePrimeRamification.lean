import TaylorGalois.TailPrimeNormInertia
import TaylorGalois.TailPositiveSymmetric
import TaylorGalois.TailTrinomialInertia

/-!
# The long ramified factor at a prime final coefficient

The root of the reversed positive section has prime norm `N+1`.
Its defining equation identifies a prime of the root field with
ramification index `n+1-k`. This includes wild ramification.
-/

noncomputable section
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField
open scoped Classical

/-- A root field has a prime above `p` with the indicated exact index. -/
def PrimeRamifiedRoot (q : ℚ[X]) (p m : ℕ) : Prop :=
  letI : NumberField q.SplittingField := NumberField.of_module_finite ℚ _
  ∃ β : q.rootSet q.SplittingField,
    ∃ P : Ideal (𝓞 ℚ⟮(β : q.SplittingField)⟯),
      P.IsPrime ∧ (p : 𝓞 ℚ⟮(β : q.SplittingField)⟯) ∈ P ∧
        P.ramificationIdx ℤ = m

/-- The distinguished prime additionally has absolute norm `p` and residue degree one. -/
def PrimeRamifiedRootWithNorm (q : ℚ[X]) (p m : ℕ) : Prop :=
  letI : NumberField q.SplittingField := NumberField.of_module_finite ℚ _
  ∃ β : q.rootSet q.SplittingField,
    ∃ P : Ideal (𝓞 ℚ⟮(β : q.SplittingField)⟯),
      P.IsPrime ∧ (p : 𝓞 ℚ⟮(β : q.SplittingField)⟯) ∈ P ∧
        P.ramificationIdx ℤ = m ∧ P.absNorm = p ∧ P.inertiaDeg ℤ = 1

set_option backward.isDefEq.respectTransparency false in
/-- Prime norm realizes the long local degree of the Taylor section. -/
theorem positive_prime_ramified_root_with_norm {N k n : ℕ} (hp : (N+1).Prime)
    (hk : 0 < k) (hn : k ≤ n) (hc : k.Coprime (n+1)) :
    PrimeRamifiedRootWithNorm (ThreeTerm.overQ (integral N k n).reverse) (N+1) (n+1-k) := by
  let f := (integral N k n).reverse
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  have hq : q = (positive N k n).reverse := integral_reverse_map N k n
  have hm : f.Monic := by
    apply monic_of_injective (algebraMap ℤ ℚ).injective_int
    change q.Monic
    rw [hq]
    exact reverse_positive_monic N hk hn
  have hi : Irreducible (positive N k n) :=
    (positive_irreducible_iff hp hk hn).mpr hc
  have h0 : (positive N k n).coeff 0 ≠ 0 := by
    simp [positive, sectionPoly, Prescription.trunc, Prescription.coeff_segment,
      coefficients, hk]
  have hir : Irreducible q := hq.symm ▸ Prescription.Specialization.irreducible_reverse hi h0
  have hd : q.natDegree = n := by rw [hq, reverse_positive_degree N hk hn]
  have hcard := card_rootSet_eq_natDegree (K := L) hir.separable (SplittingField.splits q)
  obtain ⟨β⟩ : Nonempty (q.rootSet L) := Fintype.card_pos_iff.mp (by rw [hcard, hd]; omega)
  let K := ℚ⟮(β : L)⟯
  let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite ℚ (β : L))
  have hmin : minpoly ℚ pb.gen = q := by
    rw [show pb = IntermediateField.adjoin.powerBasis
      (IsIntegral.of_finite ℚ (β : L)) from rfl,
      IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
    exact (minpoly.eq_of_irreducible_of_monic hir (mem_rootSet.mp β.property).2
      (hm.map (algebraMap ℤ ℚ))).symm
  have hInt : IsIntegral ℤ pb.gen := by
    apply (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
    exact (ThreeTerm.integralRoot hm β).property
  have hq0 : q.coeff 0 = N+1 := by
    have h := congrArg (fun r : ℚ[X] => r.eval 0) (reverse_positive_identity N hn)
    rw [← hq] at h
    have hmpos : n+1-k ≠ 0 := by omega
    simp [threeTerm, hmpos] at h
    rw [← coeff_zero_eq_eval_zero] at h
    linarith
  have hNorm : |Algebra.norm ℚ pb.gen| = (N+1 : ℕ) := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hmin, hq0, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_nonneg (by positivity)]
    push_cast
    rfl
  let α : 𝓞 K := ⟨pb.gen, hInt⟩
  have hN : (Algebra.norm ℤ α).natAbs = N+1 := by
    have hcoe : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ pb.gen :=
      Algebra.coe_norm_int α
    have hcast : (((Algebra.norm ℤ) α).natAbs : ℚ) = (N+1 : ℕ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, hcoe]
      exact hNorm
    exact_mod_cast hcast
  let P : Ideal (𝓞 K) := Ideal.span {α}
  have hNP : P.absNorm = N+1 := by
    simpa only [P, Ideal.absNorm_span_singleton] using hN
  have hpP : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm
    (by rw [hNP]; exact (Nat.irreducible_iff_nat_prime _).mpr hp)
  have hp_mem : (N+1 : 𝓞 K) ∈ P := by
    simpa only [hNP, Nat.cast_add, Nat.cast_one] using Ideal.absNorm_mem P
  have hα : α ∈ P := Ideal.subset_span (Set.mem_singleton α)
  have hu : α^k + (N : 𝓞 K) ∉ P := by
    intro hu
    have hpow : α^k ∈ P := Ideal.pow_mem_of_mem P hα k hk
    have hNM : (N : 𝓞 K) ∈ P := by
      simpa using P.sub_mem hu hpow
    have h1 : (1 : 𝓞 K) ∈ P := by simpa using P.sub_mem hp_mem hNM
    exact hpP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  have hrel : α^(n+1-k) * (α^k + N) = N+1 := by
    have hroot : aeval pb.gen q = 0 := by
      simpa only [hmin] using minpoly.aeval ℚ pb.gen
    have h := congrArg (aeval pb.gen) (reverse_positive_identity N hn)
    rw [← hq] at h
    simp only [map_mul, hroot, zero_mul, threeTerm, map_add, map_pow,
      aeval_X, map_neg, map_natCast, map_one] at h
    apply RingOfIntegers.coe_injective
    simp only [map_mul, map_pow, map_add, map_natCast, map_one]
    change pb.gen^(n+1-k) * (pb.gen^k + (N : K)) = (N : K)+1
    have he : pb.gen^(n+1-k) * pb.gen^k = pb.gen^(n+1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    linear_combination he - h
  obtain ⟨P', hP', _, hpP', heP', hNP', hfP'⟩ := ramification_of_prime_norm_full α hp hN
    (α^k + N) hu (by simpa only [Nat.cast_add, Nat.cast_one] using hrel)
  exact ⟨β, P', hP', by simpa only [Nat.cast_add, Nat.cast_one] using hpP',
    heP', hNP', hfP'⟩

/-- Prime norm realizes the long local degree of the Taylor section. -/
theorem positive_prime_ramified_root {N k n : ℕ} (hp : (N+1).Prime)
    (hk : 0 < k) (hn : k ≤ n) (hc : k.Coprime (n+1)) :
    PrimeRamifiedRoot (ThreeTerm.overQ (integral N k n).reverse) (N+1) (n+1-k) := by
  obtain ⟨β, P, hP, hpP, heP, _, _⟩ := positive_prime_ramified_root_with_norm hp hk hn hc
  exact ⟨β, P, hP, hpP, heP⟩

end TaylorGalois.Tail

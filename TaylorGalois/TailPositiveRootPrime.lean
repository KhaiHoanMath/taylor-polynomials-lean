import TaylorGalois.TailPrimeNormInertia
import TaylorGalois.TailPositiveSymmetric

/-!
# The distinguished prime in every positive-section root field

The norm and ramification computation is uniform in the chosen primitive
root. This supplies residue degree one as well as the long ramification
index for discriminant bounds in arbitrary conjugate root fields.
-/

noncomputable section
namespace TaylorGalois.Tail
open NumberField Polynomial

variable {K : Type*} [Field K] [NumberField K]

theorem positive_root_prime_data (pb : PowerBasis ℚ K) (hi : IsIntegral ℤ pb.gen)
    {N k n : ℕ} (hp : (N+1).Prime) (hk : 0 < k) (hn : k ≤ n)
    (hmin : minpoly ℚ pb.gen = (positive N k n).reverse) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ (N+1 : 𝓞 K) ∈ P ∧
      P.ramificationIdx ℤ = n+1-k ∧ P.absNorm = N+1 ∧ P.inertiaDeg ℤ = 1 := by
  let q := (positive N k n).reverse
  have hq0 : q.coeff 0 = N+1 := by
    have h := congrArg (fun r : ℚ[X] => r.eval 0) (reverse_positive_identity N hn)
    have hmpos : n+1-k ≠ 0 := by omega
    simp [threeTerm, hmpos] at h
    rw [← coeff_zero_eq_eval_zero] at h
    dsimp [q]
    linarith
  have hNorm : |Algebra.norm ℚ pb.gen| = (N+1 : ℕ) := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hmin, hq0, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_nonneg (by positivity)]
    push_cast
    rfl
  let α : 𝓞 K := ⟨pb.gen, hi⟩
  have hN : (Algebra.norm ℤ α).natAbs = N+1 := by
    have hcoe : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ pb.gen := Algebra.coe_norm_int α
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
    have hNM : (N : 𝓞 K) ∈ P := by simpa using P.sub_mem hu hpow
    have h1 : (1 : 𝓞 K) ∈ P := by simpa using P.sub_mem hp_mem hNM
    exact hpP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  have hrel : α^(n+1-k) * (α^k + N) = N+1 := by
    have hroot : aeval pb.gen q = 0 := by
      simpa only [hmin] using minpoly.aeval ℚ pb.gen
    change aeval pb.gen (positive N k n).reverse = 0 at hroot
    have h := congrArg (aeval pb.gen) (reverse_positive_identity N hn)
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
  exact ⟨P', hP', by simpa only [Nat.cast_add, Nat.cast_one] using hpP', heP', hNP', hfP'⟩

end TaylorGalois.Tail

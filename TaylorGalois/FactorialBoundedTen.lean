import TaylorGalois.FactorialBoundedEventual
import TaylorGalois.FactorialSmallBoundCertificate

/-!
# The exact first-family cutoff for multiplier bounds through ten

Sylvester's theorem restricts the prime divisors of a hypothetical
leading multiplier. The deletion estimate then leaves only three finite
blocks; their prime-power obstructions are checked separately by the kernel.
Internal integer multipliers remain completely unrestricted.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Finset Central
open scoped Classical

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

private theorem small_block_cases : ∀ K ∈ range 10, ∀ A ∈ range 11,
    0 < A → 50-K+1 ≤ A*(K-1).factorial →
    (∃ p ∈ range 11, p.Prime ∧ K < p ∧ p ∣ A) →
    (K=4 ∧ A=10) ∨ (K=5 ∧ A=7) ∨ (K=6 ∧ A=7) := by decide +kernel

private theorem small_block_impossible {N K A : ℕ} (hN : 50 ≤ N)
    (hA : 0 < A) (hA10 : A ≤ 10) (hKA : K < A)
    (hp : ∃ p, p.Prime ∧ K < p ∧ p ∣ A)
    (hb : N-K+1 ≤ A*(K-1).factorial)
    (hlarge : ∀ p r, p.Prime → K < p → p^r ∣ N.descFactorial K → p^r ∣ A) : False := by
  have hc := small_block_cases K (mem_range.mpr (by omega)) A (mem_range.mpr (by omega)) hA
    ((Nat.add_le_add_right (Nat.sub_le_sub_right hN K) 1).trans hb)
    (by
      obtain ⟨p,hp,hpK,hd⟩ := hp
      exact ⟨p,mem_range.mpr (by have := Nat.le_of_dvd hA hd; omega),hp,hpK,hd⟩)
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · norm_num at hb
    obtain ⟨p,r,hp,hpk,hd,ha⟩ := Factorial.tail_ten_four hN (by omega)
    exact ha (hlarge p r hp hpk hd)
  · norm_num at hb
    obtain ⟨p,r,hp,hpk,hd,ha⟩ := Factorial.tail_seven_five hN (by omega)
    exact ha (hlarge p r hp hpk hd)
  · norm_num at hb
    obtain ⟨p,r,hp,hpk,hd,ha⟩ := Factorial.tail_seven_six hN (by omega)
    exact ha (hlarge p r hp hpk hd)

/-- A proper first-family factor forces an actual prime divisor of the
leading multiplier above its expanded degree. -/
theorem first_factor_leading_prime {m n : ℕ} {b : ℕ → ℤ} (hm : 0 < m)
    (h0 : (b 0).natAbs=1) (hb : b n ≠ 0) {g : ℚ[X]}
    (hg : g ∣ sectionPoly m 0 n b) (hk : 0 < g.natDegree)
    (hk2 : 2*g.natDegree ≤ n) :
    ∃ p, p.Prime ∧ m*g.natDegree < p ∧ p ∣ (b n).natAbs := by
  let K := m*g.natDegree
  let D := m*n
  have hK : 0 < K := Nat.mul_pos hm hk
  have hKD : 2*K ≤ D := by dsimp [K,D]; nlinarith
  obtain ⟨p,hp,hpK,hpd⟩ := Nat.exists_prime_gt_and_dvd_ascFactorial
    (n := D-K+1) (k := K) hK (by omega)
  have he : (D-K+1).ascFactorial K=D.descFactorial K := by
    rw [←Nat.add_descFactorial_eq_ascFactorial]
    congr 1
    omega
  rw [he] at hpd
  refine ⟨p,hp,hpK,?_⟩
  simpa only [pow_one] using factor_tail_prime_power_dvd hp hm h0 hb hg hk
    (by simpa only [Nat.add_zero] using hpK) (r := 1)
    (by simpa only [pow_one,Nat.add_zero] using hpd)

/-- The first family is irreducible in expanded degree at least fifty
whenever the nonzero leading multiplier has absolute value at most ten. -/
theorem first_irreducible_of_top_le_ten {m n : ℕ} {b : ℕ → ℤ} (hm : 0 < m)
    (hN : 50 ≤ m*n) (h0 : (b 0).natAbs=1) (hb : b n ≠ 0)
    (hB : (b n).natAbs ≤ 10) : Irreducible (sectionPoly m 0 n b) := by
  have hn : 0 < n := by nlinarith
  by_contra hi
  have hd := sectionPoly_degree_of_top (m := m) (s := 0) hb
  have hf : sectionPoly m 0 n b ≠ 0 := fun h => by simp [h] at hd; omega
  obtain ⟨g,hg,hk,hk2⟩ := exists_small_factor_of_not_irreducible hf (by omega) hi
  rw [hd] at hk2
  apply small_block_impossible hN (Int.natAbs_pos.mpr hb) hB
    (first_factor_degree_lt_leading hm h0 hb hg hk hk2)
    (first_factor_leading_prime hm h0 hb hg hk hk2)
    (first_factor_block_bound hm h0 hb hg hk hk2)
  intro p r hp hpk hpr
  exact factor_tail_prime_power_dvd hp hm h0 hb hg hk
    (by simpa only [Nat.add_zero] using hpk)
    (by simpa only [Nat.add_zero] using hpr)

/-- The original first-family numerical range is now closed for all
coefficient bounds through ten, over every field satisfying `baseBound`. -/
theorem first_bounded_alternating_bound_le_ten (F : Type*) [Field F] [NumberField F]
    {m n B : ℕ} {b : ℕ → ℤ} (hb : Bounded B b) (hB : B ≤ 10)
    (hm : 0 < m) (hn : 50 ≤ n) (hmn : 4*m ≤ n) (hBn : 2*B ≤ n)
    (hF : Factorial.baseBound F ≤ n) :
    alt ((sectionPoly m 0 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 0 n b).map (algebraMap ℚ F)) :=
  first_alternating_field F hb hm hn hmn hBn hF
    (first_irreducible_of_top_le_ten hm (hn.trans (Nat.le_mul_of_pos_left n hm))
      hb.constant (hb.nonzero n) ((hb.bound n).trans hB))

end TaylorGalois.Mittag

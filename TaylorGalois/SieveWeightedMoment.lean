import TaylorGalois.SieveMean
import TaylorGalois.CountFieldCorr

/-!
# A prime second moment with constant loss for small square classes

On multiples of k an off-diagonal product of characters still has
bounded partial sums, by complete multiplicativity. On the diagonal
we bound the squared character by one. The divisor weight therefore
saves an entire harmonic sum in the main term.
-/

open Finset
namespace TaylorGalois.Sieve.Weight
noncomputable section

private theorem count_multiples (N : ℕ) {k : ℕ} (hk : 0 < k) :
    |progression N k (fun _ => 1) - (N:ℝ) / k| ≤ 1 := by
  rw [multiples N hk]
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hlo := Nat.cast_div_le (m := N) (n := k) (α := ℝ)
  have hhi : (N:ℝ) / k ≤ ((N / k:ℕ):ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity : 0 < (k:ℝ)), mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ N hk).le
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem off_diag {d e : ℤ} (hd : Squarefree d) (he : Squarefree e) (hne : d ≠ e)
    (N : ℕ) {k : ℕ} (hk : 0 < k) :
    |progression N k (fun i => (chi d i:ℝ) * chi e i)| ≤
      4*(d.natAbs:ℝ)*e.natAbs := by
  have hc : |∑ i ∈ Icc 1 (N/k), chi d i * chi e i| ≤ 4*(d.natAbs:ℤ)*e.natAbs := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (show 1 ≤ N/k+1 from Nat.le_add_left _ _)]
    have hzero : chi d 0 = 0 := by simp [chi]
    simpa [hzero] using correlation_abs hd he hne (N/k+1)
  rw [multiples N hk]
  have hm : (∑ x ∈ Icc 1 (N/k), (chi d (k*x):ℝ)*chi e (k*x)) =
      (chi d k:ℝ)*chi e k * (∑ i ∈ Icc 1 (N/k), (chi d i:ℝ)*chi e i) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [chi_mul,chi_mul,Int.cast_mul,Int.cast_mul]
    ring
  rw [hm,abs_mul,abs_mul]
  have hk' : |(chi d k:ℝ)| * |(chi e k:ℝ)| ≤ 1 :=
    mul_le_one₀ (by exact_mod_cast chi_abs d k) (abs_nonneg _) (by exact_mod_cast chi_abs e k)
  refine (mul_le_of_le_one_left (abs_nonneg _) hk').trans ?_
  have hh := (Int.cast_le (R := ℝ)).mpr hc
  simp only [Int.cast_abs, Int.cast_mul, Int.cast_sum, Int.cast_natCast, Int.cast_ofNat] at hh
  exact hh

theorem pair_bound {d e : ℤ} {R : ℕ}
    (hd : Squarefree d ∧ d.natAbs ≤ R) (he : Squarefree e ∧ e.natAbs ≤ R) (N z : ℕ) :
    (∑ i ∈ Icc 1 N, weight z i^2 * ((chi d i:ℝ) * chi e i)) ≤
      (if d=e then N * mass z else 0) + (z:ℝ)^6 * (4 * (R:ℝ)^2) := by
  split
  · rename_i hde
    subst e
    have hr : (1:ℝ) ≤ R := by
      exact_mod_cast (show 1 ≤ R from (Int.natAbs_pos.mpr hd.1.ne_zero).trans_le hd.2)
    refine le_trans ?_ (upper z (Nat.cast_nonneg N) (by nlinarith : 0 ≤ 4*(R:ℝ)^2)
      (fun k hk => (count_multiples N hk).trans (by nlinarith)))
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hi : |(chi d i:ℝ)| ≤ 1 := by exact_mod_cast chi_abs d i
    have ⟨hl,hu⟩ := abs_le.mp hi
    nlinarith
  · rename_i hne
    simpa only [zero_mul] using upper z (N:=N) (f:=fun i => (chi d i:ℝ) * chi e i)
      (le_refl (0:ℝ)) (by positivity : 0 ≤ 4 * (R:ℝ)^2) (fun k hk => by
        rw [zero_div, sub_zero]
        refine (off_diag hd.1 he.1 hne N hk).trans ?_
        rw [sq, ← mul_assoc]
        gcongr
        · exact hd.2
        · exact he.2)

/-- The upper bound for the second moment does not require a prescribed
value of the characters at the primes. -/
theorem prime_square_sum_le {D : Finset ℤ} {P : Finset ℕ} {R N z : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ z < p ∧ p ≤ N)
    (hd : ∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ R) :
    mass z^2 * (∑ p ∈ P, (∑ d ∈ D, (chi d p:ℝ))^2) ≤
      (D.card:ℝ) * ((N:ℝ) * mass z) + (D.card:ℝ)^2 * ((z:ℝ)^6 * (4 * (R:ℝ)^2)) := by
  let f (i : ℕ) := weight z i ^ 2 * (∑ d ∈ D, (chi d i:ℝ)) ^ 2
  have hs : P ⊆ Icc 1 N := fun p h => mem_Icc.mpr ⟨(hp p h).1.pos, (hp p h).2.2⟩
  calc
    _ = ∑ i ∈ P, f i := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by
        unfold f
        rw [at_prime (hp i hi).1 (hp i hi).2.1]
    _ ≤ ∑ i ∈ Icc 1 N, f i := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by unfold f; positivity)
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ i ∈ Icc 1 N, weight z i^2 * ((chi d i:ℝ)*chi e i) := by
      simp only [f,sq,sum_mul_sum]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ d ∈ D, ∑ e ∈ D,
        ((if d=e then N * mass z else 0) + (z:ℝ)^6 * (4 * (R:ℝ)^2)) :=
      sum_le_sum fun d h => sum_le_sum fun e he => pair_bound (hd d h) (hd e he) N z
    _ = _ := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq]
      rw [sum_congr rfl (fun d h => if_pos h :
        ∀ d ∈ D, (if d ∈ D then N * mass z else 0) = N * mass z),sum_const,nsmul_eq_mul]
      ring

theorem prime_square_sum_eq {D : Finset ℤ} {P : Finset ℕ}
    (hc : ∀ d ∈ D, ∀ p ∈ P, chi d p = 1) :
    (∑ p ∈ P, (∑ d ∈ D, (chi d p:ℝ))^2) = (P.card:ℝ) * (D.card:ℝ)^2 := by
  have he (p : ℕ) (hp : p ∈ P) : (∑ d ∈ D, (chi d p:ℝ))^2 = (D.card:ℝ)^2 := by
    have ha : ∀ d ∈ D, (chi d p : ℝ) = 1 := by intros d h; exact_mod_cast hc d h p hp
    rw [sum_congr rfl ha]
    simp
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]

theorem second_moment {D : Finset ℤ} {P : Finset ℕ} {R N z : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ z < p ∧ p ≤ N)
    (hd : ∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ R)
    (hc : ∀ d ∈ D, ∀ p ∈ P, chi d p = 1) :
    (P.card:ℝ) * (mass z)^2 * D.card^2 ≤
      (D.card:ℝ) * ((N:ℝ) * mass z) + (D.card:ℝ)^2 * ((z:ℝ)^6 * (4 * (R:ℝ)^2)) := by
  have h := prime_square_sum_le hp hd
  rwa [prime_square_sum_eq hc, ← mul_assoc, mul_comm (mass z ^ 2)] at h

end
end TaylorGalois.Sieve.Weight

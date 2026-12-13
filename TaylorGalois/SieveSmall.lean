import TaylorGalois.SieveMass
import TaylorGalois.SieveWeightedMoment
import Mathlib.Data.Nat.Log

/-!
# A uniform bound for small quadratic classes

A set P of primes between n and Bn with at least n/(K(1+log₂ n))
elements can have at most 256 KB distinct signed squarefree numbers of
size up to A(1+log₂ n)^6 that are residues at every member of P.
The bound holds from a threshold depending only on A and K.
-/

open Finset Filter
namespace TaylorGalois.Sieve
open Weight

private theorem pow_bound (k : ℕ) (hk : 20 ≤ k) : (k+1)^3 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega

private theorem cost {A K L k : ℕ} (hk : 20 ≤ k) (hK : 8*K*A^2*16^13 ≤ k)
    (hL : L ≤ 16*(k+1)) :
    2 * ((2^k)^6 * (4 * (A*L^6)^2)) * (K * L) ≤ 2^(16*k) := by
  calc
    _ = (2^k)^6 * (8*K*A^2 * L^13) := by ring
    _ ≤ (2^k)^6 * (8*K*A^2 * (16*(k+1))^13) := by gcongr
    _ = (2^k)^6 * (8*K*A^2*16^13 * (k+1)^13) := by ring
    _ ≤ (2^k)^6 * ((k+1)^2 * (k+1)^13) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hK.trans (by nlinarith)))
    _ = (2^k)^6 * ((k+1)^3)^5 := by ring
    _ ≤ (2^k)^6 * (2^k)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_bound k hk) 5)
    _ ≤ 2^(16*k) := by
      rw [← pow_add, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      omega

private theorem finish {p d w B n K L E : ℝ}
    (hp : 0 ≤ p) (hd : 0 ≤ d) (hw : 1 ≤ w) (hn : 0 < n) (hK : 0 ≤ K)
    (hL : L ≤ 128*w) (hcard : n ≤ K*L*p) (he : 2*E ≤ p)
    (h : p * w^2 * d^2 ≤ d * (B*n*w) + d^2 * E) (hb : 0 ≤ B) :
    d ≤ 256*K*B := by
  by_cases hz : d = 0
  · rw [hz]
    positivity
  have hd' : 0 < d := lt_of_le_of_ne hd (Ne.symm hz)
  have hw' : 0 < w := by linarith
  have h₁ : p*w*d ≤ 2*(B*n) := by
    apply le_of_mul_le_mul_right _ (mul_pos hd' hw')
    have h₂ : 2 * E ≤ p * w^2 := he.trans (le_mul_of_one_le_right hp (by nlinarith))
    linarith only [h, mul_le_mul_of_nonneg_right h₂ (sq_nonneg d)]
  apply le_of_mul_le_mul_right _ hn
  calc
    _ ≤ d * (K * (128*w) * p) := by gcongr; exact hcard.trans (by gcongr)
    _ = 128*K*(p*w*d) := by ring
    _ ≤ 128*K*(2*(B*n)) := by gcongr
    _ = _ := by ring

/-- A lower bound for the unweighted prime second moment, with a
fixed loss M, costs the same factor in the bound for small classes. -/
theorem small_classes_of_second_moment (B K A M : ℕ) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ n < 2*p ∧ p ≤ B*n) →
      n ≤ K*(Nat.log 2 n+1)*P.card → ∀ D : Finset ℤ,
      (∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ A * (Nat.log 2 n+1)^6) →
      (P.card:ℝ) / M * (D.card:ℝ)^2 ≤ ∑ p ∈ P, (∑ d ∈ D, (chi d p:ℝ))^2 →
      D.card ≤ 256*(M*K)*B := by
  let T := max 20 (8*(M*K)*A^2*16^13)
  filter_upwards [eventually_ge_atTop ((2:ℕ)^(16*T)),eventually_gt_atTop 0] with n hn hn'
  intro P hp hc D hd ht
  let L := Nat.log 2 n + 1
  let k := Nat.log 2 n / 16
  let z := 2^k
  have hk : T ≤ k := by
    have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
    unfold k
    omega
  have hk₀ : 20 ≤ k := (le_max_left _ _).trans hk
  have hL : L ≤ 16*(k+1) := by unfold L k; omega
  have hz : 2^(16*k) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_div_le (Nat.log 2 n) 16)).trans
      (Nat.pow_log_le_self _ hn'.ne')
  have hzn : 2*z ≤ n := by
    unfold z
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+1 ≤ 16*k)).trans hz
  have he : M * (2*(z^6*(4*(A*L^6)^2))) ≤ P.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_mul_pos_right (hn'.trans_le hc))
    rw [mul_comm P.card]
    refine le_trans (le_of_eq ?_) ((cost (A := A) (K := M*K) hk₀
      ((le_max_right _ _).trans hk) hL).trans (hz.trans hc))
    unfold z
    ring
  have htest : ∀ p ∈ P, p.Prime ∧ z < p ∧ p ≤ B*n :=
    fun p h => ⟨(hp p h).1,by have := (hp p h).2.1; omega,(hp p h).2.2⟩
  have hm := (mul_le_mul_of_nonneg_left ht (sq_nonneg (mass z))).trans
    (Weight.prime_square_sum_le htest hd)
  rw [← mul_assoc, mul_comm (mass z ^ 2), Nat.cast_mul] at hm
  have hc' : (n:ℝ) ≤ (↑(M*K:ℕ):ℝ) * L * ((P.card:ℝ) / M) := by
    calc
      _ ≤ (K:ℝ)*L*P.card := by exact_mod_cast hc
      _ = _ := by rw [Nat.cast_mul]; field_simp
  have he' : 2 * ((z:ℝ)^6 * (4 * (↑(A * L^6:ℕ):ℝ)^2)) ≤ (P.card:ℝ) / M := by
    rw [le_div_iff₀ (by positivity : 0 < (M:ℝ)), mul_comm _ (M:ℝ)]
    exact_mod_cast he
  have hwm : (k:ℝ) ≤ 4 * mass z := mass_lower _
  have hkl : (20:ℝ) ≤ k := by exact_mod_cast hk₀
  have hwl : (L:ℝ) ≤ 128 * mass z := by
    have hll : (L:ℝ) ≤ 16*((k:ℝ)+1) := by exact_mod_cast hL
    linarith
  have hf := finish (K:=(↑(M*K:ℕ):ℝ)) (n:=(n:ℝ)) (p:=(P.card:ℝ)/M)
    (by positivity) (Nat.cast_nonneg _) (by linarith)
    (by positivity) (Nat.cast_nonneg _) hwl hc' he' hm (Nat.cast_nonneg _)
  exact_mod_cast hf

theorem small_classes_above_half (B K A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ n < 2*p ∧ p ≤ B*n) →
      n ≤ K*(Nat.log 2 n+1)*P.card → ∀ D : Finset ℤ,
      (∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ A * (Nat.log 2 n+1)^6) →
      (∀ d ∈ D, ∀ p ∈ P, chi d p = 1) → D.card ≤ 256*K*B := by
  filter_upwards [small_classes_of_second_moment B K A 1 (by decide)] with n hn
  intro P hp hc D hd ht
  have h : (P.card:ℝ) / 1 * (D.card:ℝ)^2 ≤ ∑ p ∈ P, (∑ d ∈ D, (chi d p:ℝ))^2 := by
    rw [Weight.prime_square_sum_eq ht, div_one]
  simpa only [one_mul] using hn P hp hc D hd (by simpa only [Nat.cast_one] using h)

theorem small_classes_scaled (B K A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ B*n) →
      n ≤ K*(Nat.log 2 n+1)*P.card → ∀ D : Finset ℤ,
      (∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ A * (Nat.log 2 n+1)^6) →
      (∀ d ∈ D, ∀ p ∈ P, chi d p = 1) → D.card ≤ 256*K*B := by
  filter_upwards [small_classes_above_half B K A] with n hn
  exact fun P hp => hn P fun p h => ⟨(hp p h).1,by have := (hp p h).2.1; omega,(hp p h).2.2⟩

theorem small_classes (B K : ℕ) :
    ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ B*n) →
      n ≤ K*(Nat.log 2 n+1)*P.card → ∀ D : Finset ℤ,
      (∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ (Nat.log 2 n+1)^6) →
      (∀ d ∈ D, ∀ p ∈ P, chi d p = 1) → D.card ≤ c := by
  exact ⟨256*K*B, by simpa only [one_mul] using small_classes_scaled B K 1⟩

end TaylorGalois.Sieve

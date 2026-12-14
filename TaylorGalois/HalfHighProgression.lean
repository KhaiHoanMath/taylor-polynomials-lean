import TaylorGalois.PrimeSupplyPower

/-!
# The cost of a prime residue class in the upper half-integral window

For a prime `q ≥ 5`, the fourth power of a factorial retains the saving
from `v_q(L!) ≤ L/(q-1)`.  The factor `16*q` also supplies the powers of
two in a progression of step `2*q`.  At degree at least `2^80`, this
bounds the prime product in any single residue class in `(3n/2,2n]`
by `2^(4251*n/10000)`.
-/

namespace TaylorGalois.Primes.HalfHigh
open Nat Finset PrimeSupply

private theorem fourth_support {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q)
    (L p : ℕ) (hp : p.Prime) (hd : p ∣ 2 * q) :
    p ^ (4 * L.factorial.factorization p) ∣ (16 * q) ^ L := by
  rcases hp.dvd_mul.mp hd with hd | hd
  · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    subst p
    have hv : L.factorial.factorization 2 ≤ L := by
      simpa using factorization_factorial_le_div_pred Nat.prime_two L
    apply Nat.pow_dvd_of_le_of_pow_dvd (Nat.mul_le_mul_left 4 hv)
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by norm_num) L
  · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
    subst p
    have hv := factorization_factorial_le_div_pred hq L
    have hval : 4 * L.factorial.factorization q ≤ L := by
      exact (Nat.mul_le_mul (by omega : 4 ≤ q - 1) hv).trans
        (Nat.mul_div_le L (q - 1))
    exact Nat.pow_dvd_of_le_of_pow_dvd hval
      (pow_dvd_pow_of_dvd (dvd_mul_left q 16) L)

private def progressionBase (q : ℕ) : ℕ := 16 * q * (24 * q) ^ 4

private theorem progressionBase_step {q : ℕ} (hq : 1 ≤ q) :
    progressionBase (q + 1) ≤ 32 * progressionBase q := by
  have h : q + 1 ≤ 2 * q := by omega
  calc
    _ ≤ progressionBase (2 * q) := Nat.mul_le_mul
      (Nat.mul_le_mul_left 16 h) (Nat.pow_le_pow_left (Nat.mul_le_mul_left 24 h) 4)
    _ = _ := by unfold progressionBase; ring

private theorem progressionBase_bound (q : ℕ) (hq : 5 ≤ q) :
    progressionBase q ^ 5 ≤ 2 ^ (34 * q) := by
  induction q, hq using Nat.le_induction with
  | base => decide +kernel
  | succ q hq ih =>
    calc
      _ ≤ (32 * progressionBase q) ^ 5 := Nat.pow_le_pow_left
        (progressionBase_step (by omega)) 5
      _ = 2 ^ 25 * progressionBase q ^ 5 := by rw [mul_pow]; norm_num
      _ ≤ 2 ^ 25 * 2 ^ (34 * q) := Nat.mul_le_mul_left _ ih
      _ ≤ 2 ^ (34 * (q + 1)) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem small_modulus {n q : ℕ} (hn : 2 ^ 80 ≤ n) (hq : q ≤ n.sqrt) :
    34000 * q + 10000 ≤ n := by
  have hs : 100000 ≤ n.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hs2 := Nat.sqrt_le' n
  nlinarith

private theorem progression_exponent {n q : ℕ} (hn : 2 ^ 80 ≤ n)
    (_hq : 0 < q) (hsq : q ≤ n.sqrt) :
    34 * q * (n / (4 * q) + 2) ≤ 20 * (4251 * n / 10000) := by
  have hsmall := small_modulus hn hsq
  have hdiv := Nat.mul_div_le n (4 * q)
  have hfloor := Nat.lt_mul_div_succ (4251 * n) (by decide : 0 < 10000)
  nlinarith

/-- A single residue class modulo `2*q` costs less than 0.4251 bits per
degree in the upper window.  The residue may be any integer. -/
theorem prime_residue_product {n q : ℕ} {a : ℤ} {S : Finset ℕ}
    (hn : 2 ^ 80 ≤ n) (hq : q.Prime) (h5 : 5 ≤ q) (hsq : q ≤ n.sqrt)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 * n < 2 * p ∧ p ≤ 2 * n ∧
      (p : ℤ) ≡ a [ZMOD (2 * q : ℕ)]) :
    (∏ p ∈ S, p) ≤ 2 ^ (4251 * n / 10000) := by
  let d := 2 * q
  let T := n / (4 * q)
  let B := 3 * n / (4 * q)
  let r := (a % (d : ℤ)).toNat
  let A := r + d * B
  let L := T + 2
  have hd : 0 < d := by dsimp [d]; omega
  have hd4 : 0 < 4 * q := by omega
  have hsmall := small_modulus hn hsq
  have hTlow : 4 * q * T ≤ n := Nat.mul_div_le n (4 * q)
  have hTup : n < 4 * q * (T + 1) := Nat.lt_mul_div_succ n hd4
  have hBlow : 4 * q * B ≤ 3 * n := Nat.mul_div_le (3 * n) (4 * q)
  have hBup : 3 * n < 4 * q * (B + 1) := Nat.lt_mul_div_succ (3 * n) hd4
  have hB : B ≤ 3 * T + 2 := by
    have hh : 3 * n < (3 * T + 3) * (4 * q) := by nlinarith
    have := (Nat.div_lt_iff_lt_mul hd4).mpr hh
    dsimp [B]
    omega
  have hBpos : 0 < B := Nat.div_pos (by nlinarith) hd4
  have hr0 : 0 ≤ a % (d : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hd.ne')
  have hr : r < d := by
    have he := Int.emod_lt_of_pos a (show (0 : ℤ) < d by exact_mod_cast hd)
    exact_mod_cast (show ((a % (d : ℤ)).toNat : ℤ) < d by rw [Int.toNat_of_nonneg hr0]; exact he)
  have hApos : 0 < A := by dsimp [A]; exact Nat.add_pos_right _ (Nat.mul_pos hd hBpos)
  have hL : L ≤ n := by
    have hh : n / (4 * q) ≤ n / 2 := Nat.div_le_div_left (by omega) (by decide)
    dsimp [L, T]
    omega
  have hterms : ∀ i < L,
      0 < ((A : ℤ) + (d : ℤ) * i).natAbs ∧
        ((A : ℤ) + (d : ℤ) * i).natAbs ≤ (8 * q) * L := by
    intro i hi
    have he : ((A : ℤ) + (d : ℤ) * i).natAbs = A + d * i := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Int.natAbs_natCast]
    rw [he]
    refine ⟨lt_of_lt_of_le hApos (Nat.le_add_right _ _), ?_⟩
    have hi' : i ≤ T + 1 := by dsimp [L] at hi; omega
    have hb' := Nat.mul_le_mul_left d hB
    have hi'' := Nat.mul_le_mul_left d hi'
    dsimp [A, L, d] at *
    nlinarith
  have hs : ∀ p ∈ S, p.Prime ∧ L < p ∧
      ∃ i < L, (p : ℤ) ∣ (A : ℤ) + (d : ℤ) * i := by
    intro p hp
    obtain ⟨hprime, hlo, hhi, hmod⟩ := hS p hp
    have hpr : p % d = r := by
      have he : (p : ℤ) % (d : ℤ) = a % (d : ℤ) := hmod
      have h := congrArg Int.toNat he
      simpa only [← Int.natCast_emod, Int.toNat_natCast] using h
    have hBp : B ≤ p / d := by
      apply (Nat.le_div_iff_mul_le hd).mpr
      dsimp [d]
      nlinarith
    have htop : 2 * n < (B + T + 2) * d := by dsimp [d]; nlinarith
    have hptop : p / d < B + T + 2 :=
      (Nat.div_lt_iff_lt_mul hd).mpr (hhi.trans_lt htop)
    refine ⟨hprime, by omega, p / d - B, by dsimp [L]; omega, ?_⟩
    have hdecomp := Nat.mod_add_div p d
    have hcancel := Nat.sub_add_cancel hBp
    have he : A + d * (p / d - B) = p := by
      dsimp [A]
      rw [← hpr]
      nlinarith
    rw [← Nat.cast_mul, ← Nat.cast_add, he]
  have hfour : (∏ p ∈ S, p) ^ 4 ≤ progressionBase q ^ L := by
    simpa only [progressionBase, d, show 8 * q * 3 = 24 * q by omega] using
      large_factors_power (a := (A : ℤ)) (d := d) (k := 4) (e := 16 * q)
        (D := 8 * q) (by omega) (fourth_support hq h5 L) hterms hs
  have hp20 : (∏ p ∈ S, p) ^ 20 ≤ 2 ^ (34 * q * L) := by
    have hh := Nat.pow_le_pow_left hfour 5
    have hb := Nat.pow_le_pow_left (progressionBase_bound q h5) L
    rw [← pow_mul, ← pow_mul] at hh
    rw [← pow_mul, ← pow_mul] at hb
    rw [show L * 5 = 5 * L by omega] at hh
    exact hh.trans hb
  have hpow : (∏ p ∈ S, p) ^ 20 ≤ (2 ^ (4251 * n / 10000)) ^ 20 := by
    apply hp20.trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      (by simpa only [L, T, Nat.mul_comm (4251 * n / 10000) 20] using
        progression_exponent hn hq.pos hsq)
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 20 ≠ 0)).mp hpow

end TaylorGalois.Primes.HalfHigh

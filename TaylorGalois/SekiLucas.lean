/-
The order criterion is adapted from Mathlib.NumberTheory.LucasPrimality.
Copyright (c) 2020 Bolton Bailey. All rights reserved.
Released under the Apache 2.0 license.
-/
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Data.Nat.Totient

/-!
# Lucas certificates for prime values of the Catalan sections

We convert a short list of factors of p − 1 and a witness of multiplicative
order p − 1 to a primality proof. Modular exponentiation is by squaring.
All certificate checks are carried out by the kernel.
-/

namespace TaylorGalois.Catalan.Seki

/-- Repeated squaring with an explicit bound on the number of bits. -/
def powMod (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, a, e => (powMod p k (a * a % p) (e/2) * (if e % 2 = 1 then a else 1)) % p

theorem powMod_eq (p k a e : ℕ) (he : e < 2^k) :
    (powMod p k a e : ZMod p) = (a : ZMod p)^e := by
  induction k generalizing a e with
  | zero =>
    have he0 : e = 0 := by rw [pow_zero] at he; omega
    simp [powMod, he0]
  | succ k ih =>
    rw [pow_succ] at he
    rw [powMod, ZMod.natCast_mod, Nat.cast_mul, ih _ _ (by omega), ZMod.natCast_mod,
      Nat.cast_mul, ← sq, ← pow_mul]
    split
    · rw [← pow_succ, show 2 * (e/2) + 1 = e by omega]
    · rw [Nat.cast_one, mul_one, show 2 * (e/2) = e by omega]

private theorem mem_of_prime_dvd_prod (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil =>
    rw [List.prod_nil] at hd
    exact (hq.not_dvd_one hd).elim
  | cons a l ih =>
    rw [List.prod_cons] at hd
    rw [List.mem_cons]
    rcases hq.dvd_or_dvd hd with ha | hd
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hq (hl a (by simp))).mp ha)
    · exact .inr (ih (fun p hp ↦ hl p (by simp [hp])) hd)

theorem prime_of_lucas {p : ℕ} (a k : ℕ) (l : List ℕ)
    (hl : ∀ q ∈ l, Nat.Prime q)
    (h : 1 < p ∧ p ≤ 2^k ∧ l.prod = p-1 ∧ powMod p k a (p-1) = 1 ∧
      (l.all fun q ↦ powMod p k a ((p-1)/q) % p != 1) = true) : p.Prime := by
  obtain ⟨hp, hk, hf, ha, hd⟩ := h
  have hpow : (a : ZMod p)^(p-1) = 1 := by
    rw [← powMod_eq p k _ _ (by omega), ha, Nat.cast_one]
  have hdiv : ∀ q : ℕ, q.Prime → q ∣ p-1 → (a : ZMod p)^((p-1)/q) ≠ 1 := by
    intro q hq hq' h
    rw [← hf] at hq'
    have hqmem := mem_of_prime_dvd_prod l hl hq hq'
    have hne := List.all_eq_true.mp hd q hqmem
    rw [bne_iff_ne] at hne
    rw [← powMod_eq p k _ _ ((Nat.div_le_self _ q).trans_lt (by omega))] at h
    apply hne
    rw [← ZMod.val_natCast, h, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp]
  let : NeZero p := ⟨by omega⟩
  let u : (ZMod p)ˣ := Units.mkOfMulEqOne (a : ZMod p) ((a : ZMod p)^(p-1-1))
    (by rw [← pow_succ', Nat.sub_add_cancel (by omega), hpow])
  have ho : orderOf (a : ZMod p) = p-1 :=
    orderOf_eq_of_pow_and_pow_div_prime (by omega) hpow hdiv
  rw [Nat.prime_iff_card_units]
  apply (Nat.card_units_zmod_lt_sub_one hp).antisymm
  rw [← ho, show orderOf (a : ZMod p) = orderOf u from
    orderOf_injective (Units.coeHom _) Units.val_injective u]
  exact orderOf_le_card_univ

end TaylorGalois.Catalan.Seki


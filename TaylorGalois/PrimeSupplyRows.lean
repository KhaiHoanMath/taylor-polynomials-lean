import TaylorGalois.PrimeSupplyBounds
import TaylorGalois.BinomialNumberField

/-!
# Unconditional irreducibility in Theorems B and C

The elementary large-prime estimate suffices for this part of each
theorem. In particular, no theorem on the distribution of primes in
specified congruence classes is needed. All bounds are uniform in the
row multipliers.
-/

namespace TaylorGalois.PrimeSupply
open Finset Reciprocal

variable {a : ℤ} {b C n p q i j : ℕ}

/-- A convenient threshold for irreducibility. -/
def bound (a : ℤ) (b C : ℕ) : ℕ :=
  max (max (2 ^ 80) (b ^ 4)) (max (100 * a.natAbs) (100 * C))

theorem nonintegral (h : a.natAbs.Coprime b) (hb : 2 ≤ b) : ¬(b : ℤ) ∣ a := by
  rw [Int.natCast_dvd]
  intro hd
  have := h.symm.eq_one_of_dvd hd
  omega

private theorem too_large {x : ℕ} (hx : 0 < x) (hl : x ≤ (n + 1) * n)
    (hp : n < p) (hq : n < q) : ¬p * q ∣ x := by
  intro hd
  have := Nat.le_of_dvd hx hd
  have := Nat.mul_le_mul hp hq
  rw [Nat.mul_succ, Nat.succ_eq_add_one] at this
  omega

private theorem initial_point (h : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    ∃ A : ℕ, 0 < A ∧ A.Coprime b ∧ (A : ℤ) = a + b * (a.natAbs : ℤ) := by
  have ha : a ≠ 0 := by
    intro ha
    exact nonintegral h hb (ha.symm ▸ dvd_zero _)
  have hd := Int.natAbs_ne_zero.mpr ha
  have hl := Nat.mul_le_mul_right a.natAbs hb
  have hp : 0 < a + (b : ℤ) * a.natAbs := by
    rw [← Int.natCast_mul]; omega
  let A := (a + (b : ℤ) * a.natAbs).toNat
  have hA : (A : ℤ) = a + b * (a.natAbs : ℤ) := Int.toNat_of_nonneg hp.le
  refine ⟨A, by omega, Nat.coprime_of_dvd ?_, hA⟩
  intro p hpr hpa hpb
  have hd₁ := Int.natCast_dvd_natCast.mpr hpa
  rw [hA] at hd₁
  have hd₂ : (p : ℤ) ∣ (b : ℤ) * a.natAbs :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpb) _
  have hd₃ : p ∣ a.natAbs := Int.natCast_dvd.mp (by simpa using dvd_sub hd₁ hd₂)
  exact hpr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd₃ h) hpb

/-- A weighted form of the witness theorem, allowing a set of forbidden indices. -/
theorem witness_product (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    (s : Finset ℕ) (hs : s.card ≤ n.sqrt) :
    ∃ S : Finset ℕ, 2 ^ (n / 32) < (∏ p ∈ S, p) ∧
      ∀ p ∈ S, n + C < p ∧ ∃ j ∉ s, Witness a b n p j := by
  unfold bound at hn
  obtain ⟨A, hA, hcop, hcast⟩ := initial_point h hb
  let d := a.natAbs
  have hd : 0 < d := by
    have ha : a ≠ 0 := fun hz => nonintegral h hb (hz.symm ▸ dvd_zero _)
    exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha)
  let m := n - d
  have hd' : 100 * d ≤ n := by omega
  have hmd : d + m = n := by omega
  have hcast' (i : ℕ) : ((A + b * i : ℕ) : ℤ) = a + b * ((d + i : ℕ) : ℤ) := by
    push_cast
    rw [hcast]; unfold d; ring
  have hB : 100 * (A + b * m) ≤ 100 * (b * n) + n := by
    have hBm := hcast' m
    rw [hmd, ← Int.natCast_mul] at hBm
    omega
  have hbn : b ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) b).trans (by omega)
  have hB' : A + b * m ≤ (n + 1) * n := by
    have := Nat.mul_le_mul_right n hbn
    rw [Nat.add_mul]
    omega
  let S := above (progression A b m) (n + C)
  have exists_i : ∀ p ∈ S, ∃ i ≤ m, p ∣ A + b * i := fun p hp =>
    ((prime_factor_iff hA).mp (mem_filter.mp hp).1).2
  choose! f hf hdvd using exists_i

  have hpos (i : ℕ) : 0 < A + b * i := Nat.add_pos_left hA _
  have hbound : ∀ p ∈ S, A + b * f p ≤ (n + 1) * n :=
    fun p hp => le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left b (hf p hp)) A) hB'
  have hinj : Set.InjOn (fun p => d + f p) (S : Set ℕ) := by
    intro p hp q hq he
    have he' : f p = f q := Nat.add_left_cancel he
    obtain ⟨h₁, hp'⟩ := mem_filter.mp hp
    obtain ⟨h₂, hq'⟩ := mem_filter.mp hq
    by_contra hne
    have hpr := Nat.prime_of_mem_primeFactors h₁
    have hqr := Nat.prime_of_mem_primeFactors h₂
    have hpq := hpr.coprime_iff_not_dvd.mpr
      (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpr hqr).mp hd))
    apply too_large (hpos _) (hbound p hp) (by omega : n < p) (by omega : n < q)
    exact hpq.mul_dvd_of_dvd_of_dvd (hdvd p hp) (by rw [he']; exact hdvd q hq)
  let bad := S.filter fun p => d + f p ∈ s
  have hcard : bad.card ≤ n.sqrt := by
    apply le_trans _ hs
    refine card_le_card_of_injOn (fun p => d + f p) (fun p hp => (mem_filter.mp hp).2) ?_
    exact fun x hx y hy => hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1
  refine ⟨S \ bad, large_product hA hcop hb (by omega) (by omega) (by omega)
    (by omega) (by omega) hB bad hcard, ?_⟩
  intro p hpm
  obtain ⟨hp, hn'⟩ := mem_sdiff.mp hpm
  have hnot : d + f p ∉ s := fun hm => hn' (mem_filter.mpr ⟨hp, hm⟩)
  obtain ⟨hp', hpl⟩ := mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hp'
  have hle := hf p hp
  refine ⟨hpl, d + f p, hnot, hpr, by omega, ?_, by omega, by omega, ?_⟩
  · rw [Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · obtain ⟨c, hc⟩ := hdvd p hp
    refine ⟨(c : ℤ), ?_, ?_⟩
    · rw [Int.natCast_dvd_natCast]
      intro hdiv
      apply too_large (hpos _) (hbound p hp) (by omega : n < p) (by omega : n < p)
      rw [hc]
      exact Nat.mul_dvd_mul_left p hdiv
    · rw [← hcast', hc, Int.natCast_mul, mul_comm]

/-- There are more than `√n` admissible indices, in the sense that any
set of at most `√n` indices can be avoided. -/
theorem witness_outside (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    (s : Finset ℕ) (hs : s.card ≤ n.sqrt) :
    ∃ p j : ℕ, n + C < p ∧ j ∉ s ∧ Witness a b n p j := by
  obtain ⟨S, hp, hS⟩ := witness_product h hb hn s hs
  have hne : S.Nonempty := by
    by_contra! h'
    rw [h', prod_empty] at hp
    exact not_lt_of_ge (show 0 < 2 ^ (n / 32) by positivity) hp
  obtain ⟨p, hpm⟩ := hne
  obtain ⟨hl, j, hj, w⟩ := hS p hpm
  exact ⟨p, j, hl, hj, w⟩

/-- Two distinct noncomplementary interior indices. -/
theorem witnesses (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b C ≤ n) :
    ∃ p q j k : ℕ, Witness a b n p j ∧ Witness a b n q k ∧
      n + C < p ∧ n + C < q ∧ j < n ∧ k < n ∧ j ≠ k ∧ j + k ≠ n := by
  have hs : 3 ≤ n.sqrt := Nat.le_sqrt.mpr (by unfold bound at hn; omega)
  obtain ⟨p, j, hp, hj, wp⟩ := witness_outside h hb hn {n} (by simp; omega)
  have hcard : ({n, j, n-j} : Finset ℕ).card ≤ n.sqrt := by
    have h₁ := card_insert_le n {j, n-j}
    have h₂ := card_insert_le j {n-j}
    rw [card_singleton] at h₂
    omega
  obtain ⟨q, k, hq, hk, wq⟩ := witness_outside h hb hn _ hcard
  simp only [mem_insert, mem_singleton] at hj hk
  have := wp.le
  have := wq.le
  exact ⟨p, q, j, k, wp, wq, hp, hq, by omega⟩


end TaylorGalois.PrimeSupply

namespace TaylorGalois
open PrimeSupply Reciprocal

variable {a : ℤ} {b n C : ℕ} {u : ℕ → ℚ}

/-- Theorem B, irreducibility over the rationals. -/
theorem Reciprocal.row_irreducible_of_bound
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n + C < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    Irreducible (row a b n u) := by
  obtain ⟨p, q, j, k, wp, wq, hp, hq, -, -, hj, hs⟩ := witnesses h hb hn
  exact row_irreducible wp wq hj hs hu (hv p wp.prime hp) (hv q wq.prime hq)

/-- Theorem B, irreducibility over a number field. -/
theorem Reciprocal.row_irreducible_field_of_bound (F : Type*) [Field F] [NumberField F]
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    (hF : UnramifiedAbove F n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n + C < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    Irreducible ((row a b n u).map (Rat.castHom F)) := by
  obtain ⟨p, q, j, k, wp, wq, hp, hq, -, -, hj, hs⟩ := witnesses h hb hn
  exact row_irreducible_field F wp wq hj hs (hF p wp.prime wp.large)
    (hF q wq.prime wq.large) hu (hv p wp.prime hp) (hv q wq.prime hq)

/-- Theorem C, irreducibility over the rationals. -/
theorem Binomial.irreducible_B_of_bound
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b 0 ≤ n) :
    Irreducible (Binomial.B ((a : ℚ) / b) n) := by
  obtain ⟨p, q, j, k, wp, wq, -, -, -, -, hj, hs⟩ := witnesses h hb hn
  exact Binomial.irreducible_B_of_witnesses (by omega) (nonintegral h hb) wp wq hj hs

/-- Theorem C, irreducibility over a number field. -/
theorem Binomial.irreducible_B_field_of_bound (F : Type*) [Field F] [NumberField F]
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b 0 ≤ n)
    (hF : UnramifiedAbove F n) : Irreducible (Binomial.B ((a : F) / b) n) := by
  obtain ⟨p, q, j, k, wp, wq, -, -, -, -, hj, hs⟩ := witnesses h hb hn
  exact Binomial.irreducible_B_field_of_witnesses F (by omega) (nonintegral h hb) wp wq hj hs hF

end TaylorGalois


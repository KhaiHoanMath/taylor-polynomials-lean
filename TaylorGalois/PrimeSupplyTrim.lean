import TaylorGalois.PrimeSupplyRows
import TaylorGalois.SekiPrimorial

/-!
# Prime products on selected index progressions

We may prescribe indices of the form `u + e*i`. The corresponding
denominators are `g * (A + d*i)`, where the new progression is primitive.
The lower bound keeps its dependence on the size of the step. This
will allow us to rule out concentration on multiples of a block divisor.
-/

namespace TaylorGalois.PrimeSupply
open Finset Nat Reciprocal

variable {a : ℤ} {b C n A d m w g u e z : ℕ}

/-- Small prime powers and an additional `3√n` exceptions together
can be paid for by the same exponential error term. -/
theorem trimmed_cost {B : ℕ} (hb : 2 ≤ b) (hn : 2 ^ 80 ≤ n) (hn' : b ^ 4 ≤ n)
    (hB : B ≤ (b + 1) * n) :
    B ^ (B.sqrt + 3 * n.sqrt) ≤ 2 ^ (n / 512) := by
  let D := (b + 1) * n
  have hd : n ≤ D := Nat.le_mul_of_pos_left n (by omega)
  have hs := small_cost_refined hn hn' (B := D) le_rfl
  have hl : B.sqrt + 3 * n.sqrt ≤ (D.sqrt + n.sqrt) * 2 := by
    have h₁ := Nat.sqrt_le_sqrt (show B ≤ D from hB)
    have h₂ := Nat.sqrt_le_sqrt hd
    omega
  calc
    _ ≤ D ^ (B.sqrt + 3 * n.sqrt) := Nat.pow_le_pow_left hB _
    _ ≤ D ^ ((D.sqrt + n.sqrt) * 2) := Nat.pow_le_pow_right (by omega) hl
    _ ≤ (2 ^ (n / 1024)) ^ 2 := by rw [pow_mul]; exact Nat.pow_le_pow_left hs 2
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem trimmed_upper {k : ℕ} (hb : 2 ≤ b)
    (hC : n / 512 + 160 * (n + C) / 100 ≤ k) (hn : 2 ^ 80 ≤ n) (hn' : b ^ 4 ≤ n)
    (hA : 0 < A) (hc : A.Coprime d) (_hd : 2 ≤ d)
    (hB : A + d * m ≤ (b + 1) * n) (h₁ : w ≤
      ∏ p ∈ (progression A d m).primeFactors, excess (progression A d m) m p)
    (s : Finset ℕ) (hs : s.card ≤ 3 * n.sqrt) :
    w ≤ 2 ^ k * ∏ p ∈ above (progression A d m) (n + C) \ s, p := by
  let P := progression A d m
  let B := A + d * m
  let S := above P (n + C)
  have h₂ := h₁.trans (excess_prod_primorial (N := n + C) hA hc)
  have hcost := trimmed_cost hb hn hn' hB
  have hbad : ∏ p ∈ S ∩ s, p ≤ B ^ (3 * n.sqrt) := by
    calc
      _ ≤ ∏ _p ∈ S ∩ s, B := by
        apply prod_le_prod'
        intro p hp
        obtain ⟨-, i, hi, hpi⟩ := (prime_factor_iff hA).mp (mem_filter.mp (mem_inter.mp hp).1).1
        exact (Nat.le_of_dvd (Nat.add_pos_left hA _) hpi).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left d hi) A)
      _ = B ^ (S ∩ s).card := by rw [prod_const]
      _ ≤ _ := Nat.pow_le_pow_right (Nat.add_pos_left hA _) ((card_le_card inter_subset_right).trans hs)
  have h₃ : B ^ B.sqrt * (∏ p ∈ S ∩ s, p) ≤ 2 ^ (n / 512) :=
    (Nat.mul_le_mul_left _ hbad).trans (by rwa [← pow_add])
  apply h₂.trans
  change B ^ B.sqrt * (∏ p ∈ S, p) * primorial (n + C) ≤ _
  rw [← prod_inter_mul_prod_sdiff S s, ← Nat.mul_assoc, Nat.mul_right_comm]
  apply Nat.mul_le_mul_right
  apply le_trans (Nat.mul_le_mul h₃ (Primes.primorial_refined (by omega)))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem no_double {x p q : ℕ} (hx : 0 < x) (hl : x ≤ (n + 1) * n)
    (hp : n < p) (hq : n < q) : ¬p * q ∣ x := by
  intro hd
  have := Nat.le_of_dvd hx hd
  have := Nat.mul_le_mul hp hq
  rw [Nat.mul_succ, Nat.succ_eq_add_one] at this
  omega


/-- Lower bound on the product of useful primes, on a prescribed
progression of indices. -/
theorem spread_product_margin {k margin : ℕ} (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    (hcost : n / 512 + 160 * (n + C + margin) / 100 ≤ k)
    (hA : 0 < A) (hc : A.Coprime d) (hd : 2 ≤ d)
    (hu : 0 < u) (he : 0 < e) (hm : u + e * m ≤ n)
    (hg : 0 < g) (ha : a + (b : ℤ) * u = (g : ℤ) * A)
    (hstep : b * e = g * d) (h₁ : w ≤
      ∏ p ∈ (progression A d m).primeFactors, excess (progression A d m) m p)
    (s : Finset ℕ) (hs : s.card ≤ 3 * n.sqrt) :
    ∃ S : Finset ℕ, w ≤ 2 ^ k * (∏ p ∈ S, p) ∧
      ∀ p ∈ S, n + C + margin < p ∧ ∃ i ≤ m, u + e * i ∉ s ∧ Witness a b n p (u + e * i) := by
  unfold bound at hn
  have hbn : b ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) b).trans (by omega)
  have hcast (i : ℕ) :
      ((g * (A + d * i) : ℕ) : ℤ) = a + b * ((u + e * i : ℕ) : ℤ) := by
    have hstep' : (b : ℤ) * e = (g : ℤ) * d := by exact_mod_cast hstep
    push_cast
    rw [mul_add (b : ℤ), ← add_assoc, ha, ← mul_assoc (b : ℤ), hstep']; ring
  have hB : g * (A + d * m) ≤ (b + 1) * n := by
    have hb' := Nat.mul_le_mul_left b hm
    have hcast' := hcast m
    rw [← Int.natCast_mul] at hcast'
    rw [Nat.add_mul]
    omega
  have hB' : A + d * m ≤ (b + 1) * n := (Nat.le_mul_of_pos_left _ hg).trans hB
  let S := above (progression A d m) (n + (C + margin))
  have exists_i : ∀ p ∈ S, ∃ i ≤ m, p ∣ A + d * i := fun _ hp =>
    ((prime_factor_iff hA).mp (mem_filter.mp hp).1).2
  choose! f hf hdvd using exists_i
  have hdv (p : ℕ) (hp : p ∈ S) : p ∣ g * (A + d * f p) :=
    dvd_mul_of_dvd_right (hdvd p hp) _
  have hpos (i : ℕ) : 0 < g * (A + d * i) := Nat.mul_pos hg (Nat.add_pos_left hA _)
  have hbound : ∀ p ∈ S, g * (A + d * f p) ≤ (n + 1) * n := by
    intro p hp
    exact (Nat.mul_le_mul_left g (Nat.add_le_add_left (Nat.mul_le_mul_left d (hf p hp)) A)).trans
      (hB.trans (Nat.mul_le_mul_right n (Nat.add_le_add_right hbn _)))
  have hinj : Set.InjOn (fun p => u + e * f p) (S : Set ℕ) := by
    intro p hp q hq hpeq
    have he' : f p = f q := Nat.eq_of_mul_eq_mul_left he (Nat.add_left_cancel hpeq)
    obtain ⟨h₁, hp'⟩ := mem_filter.mp hp
    obtain ⟨h₂, hq'⟩ := mem_filter.mp hq
    by_contra hne
    have hpr := Nat.prime_of_mem_primeFactors h₁
    have hqr := Nat.prime_of_mem_primeFactors h₂
    have hpq := (Nat.coprime_primes hpr hqr).mpr hne
    apply no_double (hpos _) (hbound p hp) (by omega : n < p) (by omega : n < q)
    exact hpq.mul_dvd_of_dvd_of_dvd (hdv p hp) (by rw [he']; exact hdv q hq)
  let bad := S.filter fun p => u + e * f p ∈ s
  have hcard : bad.card ≤ 3 * n.sqrt := by
    apply le_trans _ hs
    refine card_le_card_of_injOn (fun p => u + e * f p) (fun _ hp => (mem_filter.mp hp).2) ?_
    exact fun _ hx _ hy => hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1
  refine ⟨S \ bad, trimmed_upper (C := C + margin) hb (by omega) (by omega) (by omega) hA hc hd hB' h₁ bad hcard, ?_⟩
  intro p hpm
  obtain ⟨hp, hn'⟩ := mem_sdiff.mp hpm
  have hnot : u + e * f p ∉ s := fun h => hn' (mem_filter.mpr ⟨hp, h⟩)
  obtain ⟨hp', hpl⟩ := mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hp'
  have hle := (Nat.add_le_add_left (Nat.mul_le_mul_left e (hf p hp)) u).trans hm
  refine ⟨by omega, f p, hf p hp, hnot, hpr, by omega, ?_, by omega, hle, ?_⟩
  · rw [Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · obtain ⟨c, heq⟩ := hdv p hp
    refine ⟨(c : ℤ), ?_, ?_⟩
    · rw [Int.natCast_dvd_natCast]
      intro hdiv
      apply no_double (hpos _) (hbound p hp) (by omega : n < p) (by omega : n < p)
      rw [heq]
      exact Nat.mul_dvd_mul_left p hdiv
    · rw [← hcast, heq, Int.natCast_mul, mul_comm]


/-- Lower bound on the product of useful primes, on a prescribed
progression of indices. -/
theorem spread_product_of_excess (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    (hA : 0 < A) (hc : A.Coprime d) (hd : 2 ≤ d)
    (hu : 0 < u) (he : 0 < e) (hm : u + e * m ≤ n)
    (hg : 0 < g) (ha : a + (b : ℤ) * u = (g : ℤ) * A)
    (hstep : b * e = g * d) (h₁ : w ≤
      ∏ p ∈ (progression A d m).primeFactors, excess (progression A d m) m p)
    (s : Finset ℕ) (hs : s.card ≤ 3 * n.sqrt) :
    ∃ S : Finset ℕ, w ≤ 2 ^ (809 * n / 500) * (∏ p ∈ S, p) ∧
      ∀ p ∈ S, n + C < p ∧ ∃ i ≤ m, u + e * i ∉ s ∧ Witness a b n p (u + e * i) := by
  simpa only [Nat.add_zero] using spread_product_margin (margin := 0) (k := 809 * n / 500)
    hb hn (by unfold bound at hn; omega) hA hc hd hu he hm hg ha hstep h₁ s hs

/-- Lower bound on the product of useful primes, on a prescribed
progression of indices. -/
theorem spread_product (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    (hA : 0 < A) (hc : A.Coprime d) (hd : 2 ≤ d)
    (hu : 0 < u) (he : 0 < e) (hm : u + e * m ≤ n)
    (hg : 0 < g) (ha : a + (b : ℤ) * u = (g : ℤ) * A)
    (hstep : b * e = g * d) (hz : z.Prime) (hzd : z ∣ d) (hw : w * m ! ≤ progression A d m)
    (s : Finset ℕ) (hs : s.card ≤ 3 * n.sqrt) :
    ∃ S : Finset ℕ, w * z ^ (m !).factorization z ≤ 2 ^ (809 * n / 500) * (∏ p ∈ S, p) ∧
      ∀ p ∈ S, n + C < p ∧ ∃ i ≤ m, u + e * i ∉ s ∧ Witness a b n p (u + e * i) := by
  exact spread_product_of_excess hb hn hA hc hd hu he hm hg ha hstep
    (excess_prod_lower_of_le hA hc hz hzd hw) s hs

theorem spread_witness (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    (hA : 0 < A) (hc : A.Coprime d) (hd : 2 ≤ d)
    (hu : 0 < u) (he : 0 < e) (hm : u + e * m ≤ n)
    (hg : 0 < g) (ha : a + (b : ℤ) * u = (g : ℤ) * A)
    (hstep : b * e = g * d) (hz : z.Prime) (hzd : z ∣ d) (hw : w * m ! ≤ progression A d m)
    (hbig : 2 ^ (809 * n / 500) < w * z ^ (m !).factorization z)
    (s : Finset ℕ) (hs : s.card ≤ 3 * n.sqrt) :
    ∃ p i : ℕ, i ≤ m ∧ u + e * i ∉ s ∧ n + C < p ∧ Witness a b n p (u + e * i) := by
  obtain ⟨S, hprod, hS⟩ := spread_product hb hn hA hc hd hu he hm hg ha hstep hz hzd hw s hs
  have hne : S.Nonempty := by
    by_contra! h'
    rw [h', prod_empty, Nat.mul_one] at hprod
    exact hbig.not_ge hprod
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hl, i, hi, hnot, w⟩ := hS p hp
  exact ⟨p, i, hi, hnot, hl, w⟩

theorem positive_shift (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hu : a.natAbs ≤ u) :
    ∃ A : ℕ, 0 < A ∧ A.Coprime b ∧ a + (b : ℤ) * u = A := by
  have ha : a ≠ 0 := fun hz => nonintegral h hb (hz.symm ▸ dvd_zero _)
  have ha' := Int.natAbs_ne_zero.mpr ha
  have hl := Nat.mul_le_mul_right u hb
  have hp : 0 < a + (b : ℤ) * u := by rw [← Int.natCast_mul]; omega
  let A := (a + (b : ℤ) * u).toNat
  have hA : (A : ℤ) = a + b * (u : ℤ) := Int.toNat_of_nonneg hp.le
  refine ⟨A, by omega, Nat.coprime_of_dvd ?_, hA.symm⟩
  intro p hpr hpa hpb
  have hd₁ := Int.natCast_dvd_natCast.mpr hpa
  rw [hA] at hd₁
  have hd₂ : (p : ℤ) ∣ (b : ℤ) * u :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpb) _
  have hd₃ : p ∣ a.natAbs := Int.natCast_dvd.mp (by simpa using dvd_sub hd₁ hd₂)
  exact hpr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd₃ h) hpb

end TaylorGalois.PrimeSupply


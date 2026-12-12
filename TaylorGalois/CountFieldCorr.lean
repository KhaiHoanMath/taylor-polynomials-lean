import TaylorGalois.ReciprocalCharacters
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Squarefree

/-!
# Correlation of quadratic characters

For distinct signed squarefree integers `d` and `e`, the product character
has period `4 * |d * e|`. The Chinese remainder theorem isolates a prime
dividing exactly one parameter, and the supplementary laws handle the
prime two and opposite signs. In each case a residue of character value
`-1` pairs the complete character sum with its negative.
-/

namespace TaylorGalois.Sieve
open Finset

/-- The Jacobi symbol, extended by zero to even denominators. -/
def chi (d : ℤ) (m : ℕ) : ℤ := if Odd m then jacobiSym d m else 0

theorem chi_mul (d : ℤ) (m n : ℕ) : chi d (m*n) = chi d m * chi d n := by
  by_cases hm : Odd m
  · by_cases hn : Odd n
    · simp only [chi, if_pos (hm.mul hn), if_pos hm, if_pos hn,
        jacobiSym.mul_right' d hm.pos.ne' hn.pos.ne']
    · simp [chi, Nat.odd_mul, hn]
  · simp [chi, Nat.odd_mul, hm]

theorem chi_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) (d : ℤ) :
    chi d p = Reciprocal.primeSymbol d p := by
  rw [chi, if_pos ho, Reciprocal.primeSymbol, dif_pos hp]
  exact (@jacobiSym.legendreSym.to_jacobiSym p ⟨hp⟩ d).symm

theorem chi_abs (d : ℤ) (m : ℕ) : |chi d m| ≤ 1 := by
  unfold chi
  split
  · rcases jacobiSym.trichotomy d m with h|h|h <;> rw [h] <;> decide
  · decide

theorem chi_mul_left (d e : ℤ) (m : ℕ) : chi (d*e) m = chi d m * chi e m := by
  simp only [chi, jacobiSym.mul_left]
  split <;> simp

theorem chi_congr {d : ℤ} {m n : ℕ} (h : m ≡ n [MOD 4*d.natAbs]) : chi d m = chi d n := by
  have h₂ : m % 2 = n % 2 := h.of_dvd ((show 2 ∣ 4 by decide).trans (dvd_mul_right _ _))
  have ho : Odd m ↔ Odd n := by rw [Nat.odd_iff, Nat.odd_iff, h₂]
  by_cases hn : Odd n
  · rw [chi, chi, if_pos (ho.mpr hn), if_pos hn, jacobiSym.mod_right d (ho.mpr hn),
      jacobiSym.mod_right d hn]
    exact congrArg (jacobiSym d) h
  · simp [chi, ho, hn]

private theorem chi_at_one (d : ℤ) {m : ℕ} (h : m ≡ 1 [MOD 4*d.natAbs]) :
    chi d m = 1 := by
  rw [chi_congr h, chi, if_pos odd_one, jacobiSym.one_right]

/-- A single prime factor of odd multiplicity can be isolated by a
congruence on the denominator. -/
private theorem negative_at_prime {p : ℕ} (hp : p.Prime) {d : ℤ} (h : ¬ p ∣ d.natAbs) :
    ∃ a : ℕ, chi ((p : ℤ)*d) a = -1 := by
  rcases hp.eq_two_or_odd' with h₂ | ho
  · subst p
    let a := 1 + 4*d.natAbs
    have ha : a ≡ 1 [MOD 4*d.natAbs] := by simp [Nat.ModEq, a]
    have hoa : Odd a := by rw [Nat.odd_iff]; unfold a; omega
    have ha₈ : a % 8 = 5 := by unfold a; omega
    refine ⟨a, ?_⟩
    rw [chi_mul_left, chi_at_one d ha, mul_one, chi, if_pos hoa,
      Nat.cast_ofNat, jacobiSym.at_two hoa, ZMod.χ₈_nat_eq_if_mod_eight,
      Nat.odd_iff.mp hoa, ha₈]
    decide
  · let : Fact p.Prime := ⟨hp⟩
    obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by rw [ZMod.ringChar_zmod_n]; exact ho.ne_two_of_dvd_nat (dvd_refl _))
    have hc : p.Coprime (4*d.natAbs) :=
      ((Nat.coprime_two_right.mpr ho).mul_right (Nat.coprime_two_right.mpr ho)).mul_right
        (hp.coprime_iff_not_dvd.mpr h)
    obtain ⟨a,ha,h1⟩ := Nat.chineseRemainder hc x.val 1
    have h₄ : a % 4 = 1 :=
      h1.of_dvd (dvd_mul_right 4 _)
    have ha' : Odd a := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one h₄)
    refine ⟨a, ?_⟩
    rw [chi_mul_left, chi_at_one d h1, mul_one, chi, if_pos ha',
      jacobiSym.quadratic_reciprocity_one_mod_four' ho h₄]
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rwa [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ p).mpr ha, ZMod.natCast_zmod_val]

private theorem negative_of_factor {p : ℕ} {d e : ℤ} (hd : Squarefree d)
    (hp : p.Prime) (hpd : p ∣ d.natAbs) (hpe : ¬ p ∣ e.natAbs) :
    ∃ a : ℕ, chi (d*e) a = -1 := by
  obtain ⟨b,rfl⟩ := Int.natCast_dvd.mpr hpd
  have hpb : ¬ p ∣ b.natAbs := by
    rintro ⟨c,hc⟩
    have hb := Int.squarefree_natAbs.mpr hd
    rw [Int.natAbs_mul, Int.natAbs_natCast, hc, ← mul_assoc] at hb
    exact hp.not_isUnit (hb p (dvd_mul_right _ _))
  rw [mul_assoc]
  apply negative_at_prime hp
  rw [Int.natAbs_mul]
  exact fun h => (hp.dvd_mul.mp h).elim hpb hpe

private theorem negative_of_opposite {e : ℤ} (he : e ≠ 0) :
    ∃ a : ℕ, chi (-e*e) a = -1 := by
  let a := 4*e.natAbs - 1
  have hp := Int.natAbs_pos.mpr he
  have ho : Odd a := by rw [Nat.odd_iff]; unfold a; omega
  have h₄ : a % 4 = 3 := by unfold a; omega
  have hc : e.gcd a = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
    have h₁ := Nat.gcd_dvd_left e.natAbs a
    have h₂ := Nat.gcd_dvd_right e.natAbs a
    have h₃ := Nat.dvd_sub (h₁.trans (dvd_mul_left _ 4)) h₂
    rw [show 4*e.natAbs - a = 1 by unfold a; omega] at h₃
    exact Nat.eq_one_of_dvd_one h₃
  refine ⟨a, ?_⟩
  rw [neg_mul, ← sq, chi, if_pos ho, jacobiSym.neg _ ho,
    jacobiSym.sq_one' hc, mul_one, ZMod.χ₄_nat_three_mod_four h₄]

/-- Distinct signed squarefree numerators give distinct characters even
on the residues prime to the common period. -/
theorem negative_of_ne {d e : ℤ} (hd : Squarefree d) (he : Squarefree e) (hne : d ≠ e) :
    ∃ a : ℕ, chi (d*e) a = -1 := by
  by_cases h : d.natAbs = e.natAbs
  · rw [(Int.natAbs_eq_natAbs_iff.mp h).resolve_left hne]
    exact negative_of_opposite he.ne_zero
  have hd' := Int.squarefree_natAbs.mpr hd
  have he' := Int.squarefree_natAbs.mpr he
  have h' : d.natAbs.primeFactors ≠ e.natAbs.primeFactors := by
    intro h1
    apply h
    calc
      _ = ∏ p ∈ d.natAbs.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd').symm
      _ = ∏ p ∈ e.natAbs.primeFactors, p := by rw [h1]
      _ = _ := Nat.prod_primeFactors_of_squarefree he'
  obtain ⟨p,hp⟩ := not_forall.mp (mt Finset.ext h')
  by_cases hpd : p ∈ d.natAbs.primeFactors
  · obtain ⟨hp',hdp,_⟩ := Nat.mem_primeFactors.mp hpd
    apply negative_of_factor hd hp' hdp
    exact fun hpe => hp (iff_of_true hpd (Nat.mem_primeFactors.mpr ⟨hp',hpe,he'.ne_zero⟩))
  · have hpe : p ∈ e.natAbs.primeFactors := by tauto
    obtain ⟨hp',hep,_⟩ := Nat.mem_primeFactors.mp hpe
    rw [mul_comm]
    apply negative_of_factor he hp' hep
    exact fun h => hpd (Nat.mem_primeFactors.mpr ⟨hp',h,hd'.ne_zero⟩)

private theorem coprime_period {d : ℤ} {a : ℕ} (ha : chi d a = -1) :
    (4*d.natAbs).Coprime a := by
  have ho : Odd a := by
    by_contra h
    rw [chi, if_neg h] at ha
    contradiction
  have hc : d.gcd a = 1 := by
    by_contra h
    rw [chi, if_pos ho, jacobiSym.eq_zero_iff.mpr ⟨ho.pos.ne',h⟩] at ha
    contradiction
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast] at hc
  have h₂ := Nat.coprime_two_right.mpr ho
  exact ((h₂.mul_right h₂).mul_right (show d.natAbs.Coprime a from hc).symm).symm

/-- Multiplication by a residue with character value minus one permutes
a full set of residues and reverses the sign of the sum. -/
private theorem complete_sum {d : ℤ} (hd : d ≠ 0) {a : ℕ} (ha : chi d a = -1) :
    (∑ i ∈ range (4*d.natAbs), chi d i) = 0 := by
  let M := 4*d.natAbs
  let f : ℕ → ℕ := fun i => a*i % M
  have hm : 0 < M := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hd)
  have hi : Set.InjOn f (range M) := by
    intro i hi j hj he
    have he' : a*i ≡ a*j [MOD M] := he
    exact (he'.cancel_left_of_coprime (coprime_period ha)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have he : (range M).image f = range M := by
    apply eq_of_subset_of_card_le _ (card_image_iff.mpr hi).ge
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mod_lt _ hm)
  have h : (∑ i ∈ range M, chi d i) = -∑ i ∈ range M, chi d i := calc
    _ = ∑ i ∈ (range M).image f, chi d i := by rw [he]
    _ = ∑ i ∈ range M, chi d (f i) := sum_image hi
    _ = ∑ i ∈ range M, -chi d i := by
      refine sum_congr rfl fun i _ => ?_
      have hf : f i ≡ a*i [MOD 4*d.natAbs] := Nat.mod_mod _ _
      rw [chi_congr hf, chi_mul, ha, neg_one_mul]
    _ = _ := sum_neg_distrib (chi d)
  change (∑ i ∈ range M, chi d i) = 0
  omega

private theorem partial_sum {d : ℤ} (hd : d ≠ 0) {a : ℕ} (ha : chi d a = -1) (N : ℕ) :
    |∑ i ∈ range N, chi d i| ≤ ((4*d.natAbs : ℕ) : ℤ) := by
  let M := 4*d.natAbs
  have hm : 0 < M := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hd)
  have hz : (∑ i ∈ range M, chi d i) = 0 := complete_sum hd ha
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h : N < M
    · calc
        _ ≤ ∑ i ∈ range N, |chi d i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ range N, (1 : ℤ) := sum_le_sum fun i _ => chi_abs _ i
        _ = (N : ℤ) := by simp
        _ ≤ (M : ℤ) := by exact_mod_cast h.le
    · rw [show N = M + (N-M) by omega, sum_range_add, hz, zero_add]
      have ht (i : ℕ) : chi d (M+i) = chi d i := by
        apply chi_congr
        change (M+i) % M = i % M
        simp
      simp_rw [ht]
      exact ih (N-M) (by omega)

/-- The correlation of distinct signed squarefree numerators is bounded
in absolute value by one common period, independently of the cutoff. -/
theorem correlation_abs {d e : ℤ} (hd : Squarefree d) (he : Squarefree e) (hne : d ≠ e)
    (N : ℕ) : |∑ i ∈ range N, chi d i * chi e i| ≤ 4*(d.natAbs : ℤ)*e.natAbs := by
  obtain ⟨a,ha⟩ := negative_of_ne hd he hne
  have hs := partial_sum (mul_ne_zero hd.ne_zero he.ne_zero) ha N
  simpa only [chi_mul_left, Int.natAbs_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hs

theorem correlation {d e : ℤ} (hd : Squarefree d) (he : Squarefree e) (hne : d ≠ e)
    (N : ℕ) : (∑ i ∈ range N, chi d i * chi e i) ≤ 16*(d.natAbs : ℤ)*e.natAbs := by
  refine (le_abs_self _).trans ((correlation_abs hd he hne N).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by decide : (4 : ℤ) ≤ 16) (Int.natCast_nonneg _))
    (Int.natCast_nonneg _)

end TaylorGalois.Sieve

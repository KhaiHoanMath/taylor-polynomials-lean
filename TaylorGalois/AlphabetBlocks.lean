import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# A two-block construction over a bounded alphabet

The first block of length k starts with a prescribed prefix, including
the constant 1. The second block complements each letter x by L+1-x.
Every subsequent coefficient is 1. The resulting sections of degree
n ≥ 2k have a proper cyclotomic factor whenever gcd(k,n+1) > 1.
No restriction on the prime factorization of k is needed.
-/

noncomputable section
namespace TaylorGalois.Alphabet
open Finset Polynomial Filter

/-- The coordinates start immediately after the constant coefficient. -/
abbrev Word (L : ℕ) := ℕ → Fin L

variable {L : ℕ} [NeZero L]

/-- Letters are stored starting at zero. The value in the polynomial is one greater. -/
def letter (w : Word L) (i : ℕ) : Fin L :=
  if i = 0 then 0 else w (i - 1)

def row (K : Type*) [Field K] (w : Word L) (n : ℕ) : K[X] :=
  ∑ j ∈ range (n+1), C ((letter w j).val + 1 : K) * X^j

theorem coeff_row (K : Type*) [Field K] (w : Word L) (n i : ℕ) :
    (row K w n).coeff i = if i ≤ n then (letter w i).val + 1 else 0 := by
  simp only [row, finsetSum_coeff, coeff_C_mul_X_pow]
  simp

theorem degree_row (K : Type*) [Field K] [CharZero K] (w : Word L) (n : ℕ) :
    (row K w n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      simp [coeff_row, not_le.mpr hi]
  · rw [coeff_row, if_pos le_rfl]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

def balance (w : Word L) (k : ℕ) : Word L := fun i =>
  if i+1 < k then w i else
    if i+1 < k+k then (letter w (i+1-k)).rev else 0

theorem balance_prefix (w : Word L) {i k : ℕ} (h : i+1 < k) :
    balance w k i = w i := if_pos h

private theorem first_letter (w : Word L) {k i : ℕ} (hi : i < k) :
    letter (balance w k) i = letter w i := by
  cases i with
  | zero => rfl
  | succ i => simpa [letter] using balance_prefix w hi

private theorem second_letter (w : Word L) {k i : ℕ} (hi : i < k) :
    letter (balance w k) (k+i) = (letter w i).rev := by
  have h : 1 ≤ k+i := by omega
  rw [letter, if_neg (by omega), balance, Nat.sub_add_cancel h, if_neg (by omega),
      if_pos (by omega), Nat.add_sub_cancel_left]

private theorem later_letter (w : Word L) {k i : ℕ} (hk : 0 < k) :
    letter (balance w k) (k+k+i) = 0 := by
  have h : 1 ≤ k+k+i := by omega
  rw [letter, if_neg (by omega), balance, Nat.sub_add_cancel h, if_neg (by omega),
      if_neg (by omega)]

section Algebra
variable (K : Type*) [Field K]

/-- A congruence modulo X^k-1 expressed as an exact polynomial identity. -/
theorem paired (w : Word L) {k : ℕ} :
    (∑ i ∈ range (k+k), C ((letter (balance w k) i).val + 1 : K) * X^i) =
      C ((L : K)+1) * (∑ i ∈ range k, (X : K[X])^i) +
      (X^k-1) * ∑ i ∈ range k, C (((letter w i).rev.val : K)+1) * X^i := by
  rw [sum_range_add, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [first_letter w (mem_range.mp hi), second_letter w (mem_range.mp hi), pow_add]
  have h : ((letter w i).val : K) + ((letter w i).rev.val : K) + 1 = (L : K) := by
    rw [← Nat.cast_add, ← Nat.cast_succ]
    apply congrArg (Nat.cast (R := K))
    have := (letter w i).isLt
    change (letter w i).val + (L - ((letter w i).val + 1)) + 1 = L
    omega
  rw [← h, map_add, map_add, map_add, map_add, map_add, map_one]
  ring

theorem factor (w : Word L) {k n d : ℕ} (hk : 0 < k) (hn : k+k ≤ n+1)
    (hd : d ≠ 1) (hk' : d ∣ k) (hn' : d ∣ n+1) :
    cyclotomic d K ∣ row K (balance w k) n := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
  have hd₂ := dvd_add hk' hk'
  have hdt : d ∣ t := by rw [ht] at hn'; exact (Nat.dvd_add_right hd₂).mp hn'
  have hg := cyclotomic_dvd_geom_sum_of_dvd K hk' hd
  have hX : cyclotomic d K ∣ X^k-1 := by
    rw [← geom_sum_mul (X : K[X]) k]
    exact dvd_mul_of_dvd_left hg _
  rw [row, ht, sum_range_add, paired]
  apply dvd_add (dvd_add (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_left hX _))
  convert dvd_mul_of_dvd_right (cyclotomic_dvd_geom_sum_of_dvd K hdt hd)
    ((X : K[X])^(k+k)) using 1
  simp [later_letter w hk, pow_add, mul_sum]

theorem reducible [CharZero K] (w : Word L) {k n : ℕ}
    (hk : 1 < k) (hn : k+k ≤ n) (hc : ¬ k.Coprime (n+1)) :
    ¬ Irreducible (row K (balance w k) n) := by
  let d := k.gcd (n+1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd' : d ≠ 1 := hc
  have hdiv := factor K w (by omega : 0 < k) (by omega : k+k ≤ n+1)
    hd' (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  intro hirr
  rcases hirr.dvd_iff.mp hdiv with hu | ha
  · have he := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_cyclotomic] at he
    exact (Nat.totient_pos.mpr hd).ne' he
  · have hle := natDegree_le_of_dvd ha.dvd (cyclotomic_ne_zero d K)
    rw [natDegree_cyclotomic, degree_row] at hle
    have : d ≤ k := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left ..)
    exact (by omega : d < n).not_ge (hle.trans (Nat.totient_le d))
end Algebra

private theorem totient_mul_le (a b : ℕ) : (a*b).totient ≤ a*b.totient := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a ≤ 1
    · interval_cases a <;> simp
    obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
    have hlt := Nat.div_lt_self (show 0 < a by omega) hp.one_lt
    specialize ih (a / p) hlt
    have he := Nat.mul_div_cancel' hpa
    calc
      _ = (p * (a / p * b)).totient := by rw [← mul_assoc, he]
      _ ≤ p * (a / p * b).totient := by
        by_cases hh : p ∣ a / p * b
        · rw [Nat.totient_mul_of_prime_of_dvd hp hh]
        · rw [Nat.totient_mul_of_prime_of_not_dvd hp hh]
          exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ p * (a / p * b.totient) := Nat.mul_le_mul_left _ ih
      _ = a * b.totient := by rw [← mul_assoc, he]

/-- The harmonic series gives arbitrarily small totient ratios.
Use k=m! and sum φ(k)/j ≤ φ(k/j) over j=1,...,m. -/
theorem small_ratio {T : ℝ} (M : ℕ) :
    ∃ k : ℕ, M < k ∧ T * (k.totient : ℝ) < k := by
  obtain ⟨m,hm,hT⟩ := ((eventually_gt_atTop M).and
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop T))).exists
  let k := m.factorial
  have hk : 0 < k := Nat.factorial_pos _
  refine ⟨k,hm.trans_le (Nat.self_le_factorial _),?_⟩
  calc
    _ < (∑ i ∈ range m, (1 / (i+1) : ℝ)) * k.totient :=
      mul_lt_mul_of_pos_right hT (by exact_mod_cast Nat.totient_pos.mpr hk)
    _ ≤ ∑ i ∈ range m, ((k/(i+1)).totient : ℝ) := by
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      have hdiv : i + 1 ∣ k := Nat.dvd_factorial (by omega) (mem_range.mp hi)
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity),mul_comm]
      norm_cast
      have h := totient_mul_le (i+1) (k/(i+1))
      rwa [Nat.mul_div_cancel' hdiv] at h
    _ = ∑ j ∈ (range m).image (· + 1), ((k/j).totient : ℝ) := by
      rw [sum_image (by intro i hi j hj h; exact Nat.succ.inj h)]
    _ ≤ ∑ j ∈ k.divisors, ((k/j).totient : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        exact Nat.mem_divisors.mpr
          ⟨Nat.dvd_factorial (by omega) (mem_range.mp hi),hk.ne'⟩
      · intros; positivity
    _ = k := by exact_mod_cast (Nat.sum_div_divisors k Nat.totient).trans (Nat.sum_totient _)

end TaylorGalois.Alphabet

import TaylorGalois.Prescription
import TaylorGalois.TwoMeans
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Sections with one change of coefficient (§6)

The positive and signed families have the same geometric divisor. We work
with the original Taylor sections in both cases. For the frequency theorem
the sole remaining input is symmetry at all sufficiently large degrees
for which the two exponents of the trinomial are coprime.
-/

noncomputable section
namespace TaylorGalois.Tail

open Prescription Polynomial Finset Frequency Filter Topology

def coefficients (a b : ℚ) (k i : ℕ) : ℚ := if i < k then a else b

abbrev sectionPoly (a b : ℚ) (k : ℕ) := trunc (coefficients a b k)

/-- Sections of (1 + N X^k)/(1-X), including the case N=1. -/
abbrev positive (N k : ℕ) := sectionPoly 1 (N+1) k

/-- Sections of (2 X^k - 1)/(1-X). -/
abbrev signed (k : ℕ) := sectionPoly (-1) 1 k

theorem generating_series (a b : ℚ) {k : ℕ} (hk : 0 < k) :
    (1 - PowerSeries.X) * PowerSeries.mk (coefficients a b k) =
      PowerSeries.C a + PowerSeries.C (b-a) * PowerSeries.X^k := by
  conv_lhs => rw [sub_mul, one_mul, ← pow_one (PowerSeries.X : PowerSeries ℚ)]
  apply PowerSeries.ext
  intro i
  rw [map_sub, map_add]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_C]
  cases i with
  | zero => simp [coefficients, hk, hk.ne]
  | succ i =>
    simp only [Nat.succ_ne_zero, Nat.succ_le_succ_iff, Nat.zero_le, Nat.succ_sub_one,
      ↓reduceIte, coefficients]
    split_ifs <;> first | omega | ring

theorem section_degree {a b : ℚ} {k n : ℕ} (hb : b ≠ 0) (hn : k ≤ n) :
    (sectionPoly a b k n).natDegree = n := by
  apply degree_segment
  simp [coefficients, not_lt.mpr hn, hb]

def geom (m : ℕ) : ℚ[X] := ∑ i ∈ range m, X^i

theorem coeff_geom (m i : ℕ) : (geom m).coeff i = if i < m then 1 else 0 := by
  simp [geom, finsetSum_coeff, coeff_X_pow]

theorem geom_degree {m : ℕ} (hm : 0 < m) : (geom m).natDegree = m-1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by
      rw [coeff_geom, if_neg (by omega)])
  · rw [coeff_geom, if_pos (by omega)]
    exact one_ne_zero

theorem section_split (a b : ℚ) {k n : ℕ} (hn : k ≤ n) :
    sectionPoly a b k n = C b * geom (n+1) + C (a-b) * geom k := by
  ext i
  simp only [sectionPoly, trunc, coeff_segment, Nat.zero_add, coeff_add, coeff_C_mul,
    coeff_geom, coefficients]
  split_ifs <;> first | omega | ring

theorem trinomial (a b : ℚ) {k n : ℕ} (hn : k ≤ n) :
    sectionPoly a b k n * (X - 1) = C b * X^(n+1) + C (a-b) * X^k - C a := by
  rw [section_split a b hn, add_mul, mul_assoc, mul_assoc (C (a-b)), geom, geom,
    geom_sum_mul, geom_sum_mul, map_sub]
  ring

theorem geom_dvd_geom {d m : ℕ} (hd : d ∣ m) : geom d ∣ geom m := by
  have hx : (X : ℚ[X]) - 1 ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℚ)
  apply (mul_dvd_mul_iff_right hx).mp
  rw [geom, geom, geom_sum_mul, geom_sum_mul]
  exact dvd_pow_sub_one_of_dvd hd

/-- The full geometric divisor, including all its cyclotomic factors. -/
theorem geom_dvd_section (a b : ℚ) {k n : ℕ} (hn : k ≤ n) :
    geom (k.gcd (n+1)) ∣ sectionPoly a b k n := by
  rw [section_split a b hn]
  exact dvd_add (dvd_mul_of_dvd_right (geom_dvd_geom (Nat.gcd_dvd_right ..)) _)
    (dvd_mul_of_dvd_right (geom_dvd_geom (Nat.gcd_dvd_left ..)) _)

theorem reducible {a b : ℚ} {k n : ℕ} (hb : b ≠ 0) (hk : 0 < k) (hn : k ≤ n)
    (hc : ¬ k.Coprime (n+1)) : ¬ Irreducible (sectionPoly a b k n) := by
  let d := k.gcd (n+1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hk
  have hle : d ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_left ..)
  have hne : d ≠ 1 := hc
  have hdeg : (geom d).natDegree = d-1 := geom_degree hd
  intro hi
  rcases hi.dvd_iff.mp (geom_dvd_section a b hn) with hu | ha
  · have he : (geom d).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    omega
  · have hz : geom d ≠ 0 := fun h => by rw [h, natDegree_zero] at hdeg; omega
    have ht := natDegree_le_of_dvd ha.dvd hz
    rw [section_degree hb hn, hdeg] at ht
    omega

theorem positive_reducible (N : ℕ) {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (hc : ¬ k.Coprime (n+1)) : ¬ Irreducible (positive N k n) :=
  reducible (by positivity) hk hn hc

theorem signed_reducible {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (hc : ¬ k.Coprime (n+1)) : ¬ Irreducible (signed k n) :=
  reducible one_ne_zero hk hn hc

theorem signed_two : signed 2 6 = (X^3 + X + 1) * (X^3 + X^2 - 1) := by
  rw [signed, section_split _ _ (by decide : 2 ≤ 6)]
  norm_num [geom, sum_range_succ, map_ofNat]
  ring

theorem signed_five : signed 5 6 = (X^3 - X - 1) * (X^3 + X^2 + 1) := by
  rw [signed, section_split _ _ (by decide : 5 ≤ 6)]
  norm_num [geom, sum_range_succ, map_ofNat]
  ring

theorem positive_eleven :
    positive 11 4 4 = (1 + 3*X + 4*X^2) * (1 - 2*X + 3*X^2) := by
  rw [positive, section_split _ _ (by decide : 4 ≤ 4)]
  norm_num [geom, sum_range_succ, map_ofNat]
  ring

private theorem proper_product {f g h : ℚ[X]} (he : f = g * h)
    (hg : g.eval 2 ≠ g.eval 0) (hh : h.eval 2 ≠ h.eval 0) : ¬ Irreducible f := by
  have hu : ∀ p : ℚ[X], IsUnit p → p.eval 2 = p.eval 0 := by
    intro p hp
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hp), eval_C, eval_C]
  intro hi
  exact (hi.2 he).elim (fun u => hg (hu _ u)) (fun u => hh (hu _ u))

theorem signed_exceptions : ¬ Irreducible (signed 2 6) ∧ ¬ Irreducible (signed 5 6) := by
  constructor
  · apply proper_product signed_two <;> norm_num
  · apply proper_product signed_five <;> norm_num

theorem positive_eleven_reducible : ¬ Irreducible (positive 11 4 4) := by
  apply proper_product positive_eleven <;> norm_num

/-- The shift by one sends a complete residue system to [1,k+1). -/
theorem coprime_density {k : ℕ} (hk : 0 < k) :
    Tendsto (freq {n : ℕ | k.Coprime (n+1)}) atTop (𝓝 ((k.totient : ℝ) / k)) := by
  let I := (range k).filter (fun t => k.Coprime (t+1))
  have hI : I.card = k.totient := by
    rw [← Nat.filter_coprime_Ico_eq_totient k 1]
    apply card_bij (fun i _ => i+1)
    · intro i hi
      obtain ⟨hi,hc⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩, hc⟩
    · intro i _ j _ hij
      omega
    · intro j hj
      obtain ⟨hj,hc⟩ := mem_filter.mp hj
      have := mem_Ico.mp hj
      have he : j-1+1 = j := by omega
      exact ⟨j-1, mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [he]; exact hc⟩, he⟩
  have he : {n : ℕ | k.Coprime (n+1)} = {n | n % k ∈ I} := by
    ext n
    simp only [Set.mem_ofPred_eq, I, mem_filter, mem_range, Nat.mod_lt n hk, true_and]
    have heq : n+1 = n%k+1+k*(n/k) := by have := Nat.mod_add_div n k; omega
    conv_lhs => rw [heq]
    exact Nat.coprime_add_mul_left_right ..
  rw [he, ← hI]
  exact tendsto_of_error (y := proportion {n | n%k ∈ I})
    (tendsto_freq_proportion (S := {n | n%k ∈ I}) (B := {n | n%k ∈ I})
      (Eventually.of_forall fun _ => Iff.rfl)) (periodic_density hk I (filter_subset _ _))

/-- The two exceptional signed factorizations, or any finite list of exceptional
degrees, do not affect this implication about the actual Galois groups. -/
theorem frequency {a b : ℚ} {k : ℕ} (hb : b ≠ 0) (hk : 0 < k)
    (hs : ∀ᶠ n in atTop, k.Coprime (n+1) → Means.symmetric (sectionPoly a b k n)) :
    let f := sectionPoly a b k
    Tendsto (triple (Means.S f) (Means.A f) (Means.O f)) atTop
      (𝓝 ((k.totient : ℝ) / k, 0, 1 - (k.totient : ℝ) / k)) := by
  let f := sectionPoly a b k
  apply Prescribed.tendsto _ (coprime_density hk)
  unfold Prescribed
  filter_upwards [hs, eventually_ge_atTop k, eventually_ge_atTop 8] with n hsym hn h₈
  have hd : 8 ≤ (f n).natDegree := by rw [section_degree hb hn]; exact h₈
  obtain ⟨hS, hA⟩ := Means.labels (f n) hd
  have hc : Means.witness (f n) → k.Coprime (n+1) := fun hw =>
    Classical.byContradiction fun hnco => reducible hb hk hn hnco hw.1
  change (Means.symmetric (f n) ↔ k.Coprime (n+1)) ∧ ¬Means.alternating (f n) ∧
    (¬(Means.symmetric (f n) ∨ Means.alternating (f n)) ↔ ¬ k.Coprime (n+1))
  have hiff : Means.symmetric (f n) ↔ k.Coprime (n+1) :=
    ⟨fun h => hc (hS.mp h).1, hsym⟩
  have hna : ¬Means.alternating (f n) := fun h =>
    (hS.mp (hsym (hc (hA.mp h).1))).2 (hA.mp h).2
  exact ⟨hiff, hna, by simp [hna, hiff]⟩

end TaylorGalois.Tail

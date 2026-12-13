import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.NormNum.Prime

/-!
# Elementary arithmetic behind the middle half-integral certificates

Pairs of primes with a difference supported on 2 and 3 supply indices
that cannot both be divisible by any integer at least two. A short
common interval bounds multiples of the larger factor by three. These
facts replace a scan through every possible prime-divisor residue class.
-/

namespace TaylorGalois.Primes.HalfBlock
open Finset

/-- The reduced residue class modulo twelve selected by an odd numerator. -/
def residue (a : ℤ) : ℕ :=
  if a % 12 = 1 then 11 else if a % 12 = 3 then 5 else
    if a % 12 = 5 then 7 else if a % 12 = 7 then 5 else
      if a % 12 = 9 then 11 else 1

theorem residue_mem (a : ℤ) : residue a = 1 ∨ residue a = 5 ∨ residue a = 7 ∨ residue a = 11 := by
  unfold residue
  split <;> try { omega }
  split <;> try { omega }
  split <;> try { omega }
  split <;> try { omega }
  split <;> omega

theorem index_coprime_six {a : ℤ} {p j : ℕ} (ha : ¬(2 : ℤ) ∣ a)
    (hp : p % 12 = residue a) (he : a + 2 * (j : ℤ) = p) : j.Coprime 6 := by
  have hr : a % 12 = 1 ∨ a % 12 = 3 ∨ a % 12 = 5 ∨
      a % 12 = 7 ∨ a % 12 = 9 ∨ a % 12 = 11 := by omega
  have h2 : ¬2 ∣ j := by
    rcases hr with h | h | h | h | h | h <;> simp [residue, h] at hp <;> omega
  have h3 : ¬3 ∣ j := by
    rcases hr with h | h | h | h | h | h <;> simp [residue, h] at hp <;> omega
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm

/-- A 2,3-smooth prime difference prevents a common nontrivial divisor
of the two distinguished indices. -/
theorem smooth_pair_avoids {a : ℤ} {p q j k m s t : ℕ} (hm : 2 ≤ m)
    (hj : j.Coprime 6) (hp : a + 2 * (j : ℤ) = p)
    (hq : a + 2 * (k : ℤ) = q) (he : p + 2^s * 3^t = q) :
    ¬m ∣ j ∨ ¬m ∣ k := by
  by_cases hmj : m ∣ j
  · right
    intro hmk
    let l := m.minFac
    have hl : l.Prime := Nat.minFac_prime (by omega : m ≠ 1)
    have hlj : l ∣ j := (Nat.minFac_dvd m).trans hmj
    have hlk : l ∣ k := (Nat.minFac_dvd m).trans hmk
    have hd : (l : ℤ) ∣ (k : ℤ) - j :=
      Int.dvd_sub (Int.natCast_dvd_natCast.mpr hlk) (Int.natCast_dvd_natCast.mpr hlj)
    have he' : ((2^s * 3^t : ℕ) : ℤ) = 2 * ((k : ℤ) - j) := by
      have heZ : (p : ℤ) + (2^s * 3^t : ℕ) = q := by exact_mod_cast he
      omega
    have hpow : l ∣ 2^s * 3^t := by
      rw [← Int.natCast_dvd_natCast, he']
      exact dvd_mul_of_dvd_right hd 2
    have h6 : l ∣ 6 := by
      rcases hl.dvd_mul.mp hpow with h | h
      · exact (hl.dvd_of_dvd_pow h).trans (by decide : 2 ∣ 6)
      · exact (hl.dvd_of_dvd_pow h).trans (by decide : 3 ∣ 6)
    exact hl.ne_one (Nat.eq_one_of_dvd_coprimes (hj.of_dvd_left hlj) (dvd_refl l) h6)
  exact Or.inl hmj

theorem congruent_of_index_multiple {a : ℤ} {p q j k r ρ : ℕ}
    (hp : p % 12 = ρ) (hq : q % 12 = ρ)
    (he : a + 2 * (j : ℤ) = p) (hf : a + 2 * (k : ℤ) = q)
    (hj : j.Coprime 6) (hrj : r ∣ j) (hrk : r ∣ k) : p ≡ q [MOD 12*r] := by
  have hr6 : r.Coprime 6 := hj.of_dvd_left hrj
  have hr2 : r.Coprime 2 := hr6.of_dvd_right (by decide : 2 ∣ 6)
  have h12 : (12 : ℕ).Coprime r := by
    simpa using (hr6.mul_right hr2).symm
  apply (Nat.modEq_and_modEq_iff_modEq_mul h12).mp
  refine ⟨hp.trans hq.symm, Nat.modEq_iff_dvd.mpr ?_⟩
  have hd : (r : ℤ) ∣ (k : ℤ) - j :=
    Int.dvd_sub (Int.natCast_dvd_natCast.mpr hrk) (Int.natCast_dvd_natCast.mpr hrj)
  have hz : (q : ℤ) - p = 2 * ((k : ℤ) - j) := by omega
  rw [hz]
  exact dvd_mul_of_dvd_right hd 2

/-- At most three large-factor multiples occur in a common prime window
of width less than `36*s`, where the larger factor is at least `s`. -/
theorem card_large_multiples_le_three {a : ℤ} {ρ lo s r : ℕ}
    {S : Finset ℕ} {j : ℕ → ℕ} (hs : 0 < s) (hr : s ≤ r)
    (hwin : ∀ p ∈ S, lo ≤ p ∧ p < lo + 36*s)
    (hmod : ∀ p ∈ S, p % 12 = ρ)
    (hind : ∀ p ∈ S, a + 2 * (j p : ℤ) = p ∧ (j p).Coprime 6) :
    (S.filter fun p ↦ r ∣ j p).card ≤ 3 := by
  let T := S.filter fun p ↦ r ∣ j p
  have hmap (p : ℕ) (hp : p ∈ T) : (p-lo)/(12*s) ∈ range 3 := by
    have h := hwin p (mem_filter.mp hp).1
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 12*s)).mpr
    omega
  have hinj : Set.InjOn (fun p : ℕ ↦ (p-lo)/(12*s)) T := by
    intro p hp q hq heq
    dsimp only at heq
    obtain ⟨hpS, hpr⟩ := mem_filter.mp hp
    obtain ⟨hqS, hqr⟩ := mem_filter.mp hq
    have hpw := hwin p hpS
    have hqw := hwin q hqS
    have hpm := Nat.mod_lt (p-lo) (by omega : 0 < 12*s)
    have hqm := Nat.mod_lt (q-lo) (by omega : 0 < 12*s)
    have hpd := Nat.mod_add_div (p-lo) (12*s)
    have hqd := Nat.mod_add_div (q-lo) (12*s)
    rw [heq] at hpd
    have hcong := congruent_of_index_multiple (hmod p hpS) (hmod q hqS)
      (hind p hpS).1 (hind q hqS).1 (hind p hpS).2 hpr hqr
    rcases lt_trichotomy p q with hlt | hsame | hlt
    · have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hcong.dvd'
      omega
    · exact hsame
    · have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hcong.symm.dvd'
      omega
  simpa using card_le_card_of_injOn (fun p : ℕ ↦ (p-lo)/(12*s)) hmap hinj

/-- Endpoints of a finite collection of pairs. -/
def endpoints (P : Finset (ℕ × ℕ)) : Finset ℕ := P.image Prod.fst ∪ P.image Prod.snd

/-- Distinct pairs have no common endpoint. -/
def Separated (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P,
    x.1 = y.1 ∨ x.1 = y.2 ∨ x.2 = y.1 ∨ x.2 = y.2 → x = y

/-- From each smooth pair retain one prime avoiding a given smaller factor. -/
theorem select_pairs {a : ℤ} {m : ℕ} {j : ℕ → ℕ} {P : Finset (ℕ × ℕ)}
    (hm : 2 ≤ m) (hsep : Separated P)
    (hsmooth : ∀ x ∈ P, ∃ s t : ℕ, x.1 + 2^s * 3^t = x.2)
    (hind : ∀ p ∈ endpoints P, a + 2 * (j p : ℤ) = p ∧ (j p).Coprime 6) :
    ∃ S : Finset ℕ, S.card = P.card ∧ S ⊆ endpoints P ∧ ∀ p ∈ S, ¬m ∣ j p := by
  classical
  let f (x : ℕ × ℕ) := if m ∣ j x.1 then x.2 else x.1
  have hf (x : ℕ × ℕ) (hx : x ∈ P) : f x ∈ endpoints P ∧ ¬m ∣ j (f x) := by
    have hx₁ : x.1 ∈ endpoints P := mem_union_left _ (mem_image.mpr ⟨x, hx, rfl⟩)
    have hx₂ : x.2 ∈ endpoints P := mem_union_right _ (mem_image.mpr ⟨x, hx, rfl⟩)
    obtain ⟨s, t, he⟩ := hsmooth x hx
    have hnot := smooth_pair_avoids hm (hind x.1 hx₁).2 (hind x.1 hx₁).1 (hind x.2 hx₂).1 he
    by_cases h : m ∣ j x.1
    · simpa only [f, if_pos h] using And.intro hx₂ (hnot.resolve_left (not_not.mpr h))
    · simpa only [f, if_neg h] using And.intro hx₁ h
  have hinj : Set.InjOn f P := by
    intro x hx y hy he
    by_cases hx' : m ∣ j x.1 <;> by_cases hy' : m ∣ j y.1 <;>
      simp only [f, hx', hy', if_true, if_false] at he <;>
      first
      | exact hsep x hx y hy (Or.inl he)
      | exact hsep x hx y hy (Or.inr (Or.inl he))
      | exact hsep x hx y hy (Or.inr (Or.inr (Or.inl he)))
      | exact hsep x hx y hy (Or.inr (Or.inr (Or.inr he)))
  refine ⟨P.image f, card_image_of_injOn hinj, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact (hf x hx).1
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact (hf x hx).2

end TaylorGalois.Primes.HalfBlock

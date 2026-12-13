import TaylorGalois.RandomSmoothPart
import Mathlib.Data.Multiset.Replicate

/-!
# Square-divisor witnesses for repeated prime factors

If the excess of the prime-factor count with multiplicity over the
distinct-prime count is at least 2t, a divisor with exactly t prime factors
has its square dividing the polynomial.  This elementary alternative to
an additive-function estimate is useful for upper tails of the divisor
count of a smooth polynomial.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

theorem exists_half_multiset {α : Type*} [DecidableEq α] (s : Multiset α) :
    ∃ t : Multiset α, t+t ≤ s ∧ s.card ≤ s.toFinset.card + 2*t.card := by
  induction s using Multiset.strongInductionOn with
  | ih s ih =>
    by_cases hn : s.Nodup
    · refine ⟨0, by simp, ?_⟩
      simp only [Multiset.card_zero, mul_zero, add_zero,
        Multiset.toFinset_card_of_nodup hn]
      exact le_rfl
    · rw [Multiset.nodup_iff_ne_cons_cons] at hn
      push Not at hn
      obtain ⟨a,u,rfl⟩ := hn
      obtain ⟨t,ht,hcard⟩ := ih u
        ((Multiset.lt_cons_self _ _).trans (Multiset.lt_cons_self _ _))
      refine ⟨a ::ₘ t, ?_, ?_⟩
      · simpa only [Multiset.cons_add, Multiset.add_cons] using
          Multiset.cons_le_cons a (Multiset.cons_le_cons a ht)
      · have hdistinct : u.toFinset.card ≤ (a ::ₘ a ::ₘ u).toFinset.card := by
          apply Finset.card_le_card
          intro b hb
          simp only [Multiset.mem_toFinset, Multiset.mem_cons] at hb ⊢
          exact Or.inr (Or.inr hb)
        simp only [Multiset.card_cons] at *
        omega

theorem exists_submultiset_card {α : Type*} (s : Multiset α) {t : ℕ} (ht : t ≤ s.card) :
    ∃ u : Multiset α, u ≤ s ∧ u.card = t := by
  refine ⟨(s.toList.take t : Multiset α), ?_, ?_⟩
  · calc
      _ ≤ (s.toList : Multiset α) := Multiset.coe_le.mpr (List.take_sublist _ _).subperm
      _ = s := Multiset.coe_toList s
  · simp only [Multiset.coe_card, List.length_take, Multiset.length_toList,
      Nat.min_eq_left ht]

theorem exists_square_submultiset {α : Type*} [DecidableEq α] (s : Multiset α) {t : ℕ}
    (ht : 2*t ≤ s.card-s.toFinset.card) :
    ∃ u : Multiset α, u+u ≤ s ∧ u.card = t := by
  obtain ⟨v,hv,hcard⟩ := exists_half_multiset s
  have hdistinct := Multiset.toFinset_card_le s
  have htv : t ≤ v.card := by omega
  obtain ⟨u,hu,huc⟩ := exists_submultiset_card v htv
  exact ⟨u,(add_le_add hu hu).trans hv,huc⟩

variable {K : Type*} [Field K]

/-- Total prime multiplicity, with the convention Ω(0)=0 inherited from
`normalizedFactors`. Only monic nonzero polynomials are used below. -/
def primeMultiplicity (f : K[X]) : ℕ := (normalizedFactors f).card

/-- The number of distinct monic prime factors. -/
def distinctPrimeCount (f : K[X]) : ℕ := (normalizedFactors f).toFinset.card

/-- Multiplicity beyond the first copy of each prime factor. -/
def repeatedPrimeCount (f : K[X]) : ℕ := primeMultiplicity f-distinctPrimeCount f

theorem primeMultiplicity_eq_distinct_add_repeated (f : K[X]) :
    primeMultiplicity f = distinctPrimeCount f+repeatedPrimeCount f := by
  exact (Nat.add_sub_of_le (Multiset.toFinset_card_le (normalizedFactors f))).symm

/-- The witness preserves the selected prime pool and has an explicit degree
budget. In particular its square has degree at most 2ℓt. -/
theorem repeatedPrimeCount_square_witness (S : K[X] → Prop) {f : K[X]}
    (hf : f.Monic) {ℓ t : ℕ}
    (hℓ : ∀ P, S P → Irreducible P → P.natDegree ≤ ℓ)
    (ht : 2*t ≤ repeatedPrimeCount (factorPart S f)) :
    ∃ D : K[X], D.Monic ∧ D^2 ∣ f ∧ primeMultiplicity D = t ∧
      D.natDegree ≤ ℓ*t ∧ factorPart S D = D := by
  obtain ⟨u,hu,hcard⟩ := exists_square_submultiset
    (normalizedFactors (factorPart S f))
    (show 2*t ≤ (normalizedFactors (factorPart S f)).card -
      (normalizedFactors (factorPart S f)).toFinset.card by
        simpa only [repeatedPrimeCount, primeMultiplicity, distinctPrimeCount] using ht)
  have humem (P : K[X]) (hP : P ∈ u) : P ∈ normalizedFactors f ∧ S P := by
    have hp := Multiset.mem_of_le hu (Multiset.mem_add.mpr (Or.inl hP))
    rwa [normalizedFactors_factorPart, Multiset.mem_filter] at hp
  have hmono : u.prod.Monic := by
    have hm := monic_multiset_prod_of_monic u id
      (fun P hP => monic_of_mem_normalizedFactors (humem P hP).1)
    simpa only [id_eq, Multiset.map_id'] using hm
  have hnf : normalizedFactors u.prod = u := by
    rw [normalizedFactors_prod_eq u (fun P hP =>
      irreducible_of_normalized_factor P (humem P hP).1)]
    calc
      _ = u.map (fun P => P) := Multiset.map_congr rfl
        (fun P hP => normalize_normalized_factor P (humem P hP).1)
      _ = _ := Multiset.map_id' _
  refine ⟨u.prod,hmono,?_,?_,?_,?_⟩
  · have hh := Multiset.prod_dvd_prod_of_le hu
    rw [Multiset.prod_add, monic_prod_normalizedFactors K (factorPart_monic S f)] at hh
    have hp : u.prod^2 ∣ factorPart S f := by simpa only [pow_two] using hh
    exact hp.trans (factorPart_dvd S hf)
  · simpa only [primeMultiplicity,hnf] using hcard
  · rw [natDegree_multiset_prod_of_monic u
      (fun P hP => monic_of_mem_normalizedFactors (humem P hP).1)]
    have hh := Multiset.sum_map_le_sum_map natDegree (fun _ : K[X] => ℓ)
      (fun P hP => hℓ P (humem P hP).2
        (irreducible_of_normalized_factor P (humem P hP).1))
    have he : (u.map (fun _ : K[X] => ℓ)).sum = ℓ*t := by
      calc
        _ = u.card * ℓ := by simp
        _ = _ := by rw [hcard, Nat.mul_comm]
    exact hh.trans_eq he
  · apply (factorPart_eq_self_iff S hmono).mpr
    intro P hP
    rw [hnf] at hP
    exact (humem P hP).2

end TaylorGalois.RandomPolynomial

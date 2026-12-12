import TaylorGalois.BinomialDiscriminant
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# Counting even degrees with square binomial discriminant

The numerical bound of Section 4 follows by recording the sign, the
square-class representative and a nonnegative integral square root.
We first allow any prescribed finite collection of representatives.
For the rationals the singleton collection consisting of 1 suffices.

The exact rational count is computed from complete periods of one
quadratic congruence and two endpoint corrections. Negative parameters
also have explicit local obstructions at odd primes and at two.
-/

namespace TaylorGalois.Binomial

open Finset

/-- The finite counting argument with prescribed square-class representatives.
The bound holds without any Galois group assumptions. -/
theorem square_class_count {a : ℤ} {d X D : ℕ} (hd : d ≠ 0) (ha : a ≠ 0)
    (W : Finset ℤ) (A : Finset ℕ) (hX : ∀ n ∈ A, n ≤ X)
    (hA : ∀ n ∈ A, ∃ δ ∈ W, δ ≠ 0 ∧ δ.natAbs ≤ D ∧
      IsSquare (δ * ((-1 : ℤ)^(n/2) * a * (a + d * (n : ℤ))))) :
    A.card ≤ 2 * W.card * (Nat.sqrt (D * a.natAbs * (a.natAbs + d*X)) + 1) := by
  let σ (n : ℕ) := (-1 : ℤ)^(n/2)
  let L (n : ℕ) := σ n * a * (a + d * (n : ℤ))
  have hw : ∀ n ∈ A, ∃ δ : ℤ, ∃ v : ℕ,
      δ ∈ W ∧ δ ≠ 0 ∧ δ.natAbs ≤ D ∧ δ * L n = (v : ℤ) * v := by
    intro n hn
    obtain ⟨δ, hδ, hnz, hD, v, hv⟩ := hA n hn
    refine ⟨δ, v.natAbs, hδ, hnz, hD, ?_⟩
    rw [Int.natCast_natAbs, ← abs_mul, abs_of_nonneg (mul_self_nonneg v)]
    exact hv
  choose! δ v hv using hw
  let F (n : ℕ) := ((σ n, δ n), v n)
  let S := (({1,-1} : Finset ℤ) ×ˢ W) ×ˢ range (Nat.sqrt (D * a.natAbs * (a.natAbs + d*X)) + 1)
  have hm : Set.MapsTo F ↑A ↑S := by
    intro n hn
    obtain ⟨hδ, _, hD, hvn⟩ := hv n hn
    have hs : σ n = 1 ∨ σ n = -1 := neg_one_pow_eq_or ℤ _
    have hs' : (σ n).natAbs = 1 := by rcases hs with h | h <;> simp [h]
    refine mem_product.mpr ⟨mem_product.mpr ⟨?_, hδ⟩, mem_range.mpr ?_⟩
    · simpa only [mem_insert, mem_singleton] using hs
    · apply Nat.lt_succ_of_le
      apply Nat.le_sqrt.mpr
      have he : v n * v n = (δ n * L n).natAbs := by
        rw [hvn, Int.natAbs_mul, Int.natAbs_natCast]
      rw [he, Int.natAbs_mul]
      unfold L
      rw [Int.natAbs_mul, Int.natAbs_mul, hs', one_mul, ← mul_assoc]
      refine Nat.mul_le_mul (Nat.mul_le_mul_right _ hD) ((Int.natAbs_add_le _ _).trans ?_)
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left d (hX n hn))
  have hi : Set.InjOn F ↑A := by
    intro i hi j hj he
    obtain ⟨hsd, hroot⟩ := Prod.mk.inj he
    obtain ⟨hs, hδ⟩ := Prod.mk.inj hsd
    have hL : δ i * L i = δ j * L j := by
      rw [(hv i hi).2.2.2, (hv j hj).2.2.2, hroot]
    rw [hδ] at hL
    have h := mul_left_cancel₀ (hv j hj).2.1 hL
    unfold L at h
    rw [hs] at h
    have hs0 : σ j ≠ 0 := pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0)
    have heq := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd : (d : ℤ) ≠ 0)
      (add_left_cancel (mul_left_cancel₀ (mul_ne_zero hs0 ha) h))
    exact_mod_cast heq
  have hc := card_le_card_of_injOn F hm hi
  simpa only [S, card_product, card_range, show ({1,-1} : Finset ℤ).card = 2 by decide] using hc

/-- Unconditional square-root bound for even degrees with square
discriminant over the rationals, valid for either sign of the numerator. -/
theorem square_discr_count {a : ℤ} {d X : ℕ} (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a)
    (A : Finset ℕ)
    (hA : ∀ n ∈ A, 2 ≤ n ∧ n ≤ X ∧ Even n ∧ IsSquare (B ((a : ℚ) / d) n).discr) :
    A.card ≤ 2 * (Nat.sqrt (a.natAbs * (a.natAbs + d*X)) + 1) := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  have h : ∀ n ∈ A, ∃ δ ∈ ({1} : Finset ℤ), δ ≠ 0 ∧ δ.natAbs ≤ 1 ∧
      IsSquare (δ * ((-1 : ℤ)^(n/2) * a * (a + d * (n : ℤ)))) := by
    intro n hn
    obtain ⟨h2, _, he, hq⟩ := hA n hn
    refine ⟨1, mem_singleton_self _, one_ne_zero, le_rfl, ?_⟩
    rw [one_mul, ← Rat.isSquare_intCast_iff]
    push_cast
    exact (isSquare_discr_rat_iff ℚ hd ha h2 he).mp hq
  simpa using square_class_count hd ha0 {1} A (fun n hn => (hA n hn).2.1) h


private theorem square_mul_squarefree {e m : ℤ}
    (he : Squarefree e) (he0 : 0 < e) (hm : 0 < m) :
    IsSquare (e * m) ↔ ∃ v : ℕ, 0 < v ∧ m = e * (v : ℤ)^2 := by
  constructor
  · rintro ⟨u, hu⟩
    have hd : e ∣ u^2 := ⟨m, by rw [pow_two, ← hu]⟩
    obtain ⟨v, rfl⟩ := (he.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp hd
    have hv : m = e * v^2 := by
      apply mul_left_cancel₀ he0.ne'
      rw [hu]
      ring
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
      exact hm.ne' hv
    exact ⟨v.natAbs, Int.natAbs_pos.mpr hv0, by rw [Int.natCast_natAbs, sq_abs, hv]⟩
  · rintro ⟨v, _, rfl⟩
    exact ⟨e * v, by ring⟩

/-- The squarefree parametrization in the proof of the exceptional count.
Writing `δa = (-1)^j e t²`, the only possible class of degrees modulo
four is `2(j mod 2)`. In this class one counts positive integral `v`. -/
theorem twisted_square_parameter {a δ e t : ℤ} {d j n : ℕ}
    (hn : Even n) (hpos : 0 < a + d * (n : ℤ))
    (he : Squarefree e) (he0 : 0 < e) (ht : t ≠ 0)
    (ha : δ * a = (-1 : ℤ)^j * e * t^2) :
    IsSquare ((δ : ℚ) * ((-1 : ℚ)^(n/2) * a * ((a : ℚ) + d * (n : ℚ)))) ↔
      n % 4 = 2 * (j % 2) ∧ ∃ v : ℕ, 0 < v ∧ a + d * (n : ℤ) = e * (v : ℤ)^2 := by
  let M := a + d * (n : ℤ)
  let z := (-1 : ℤ)^(n/2+j) * e * M
  have heq : (δ : ℚ) * ((-1 : ℚ)^(n/2) * a * ((a : ℚ) + d * (n : ℚ))) =
      (z : ℚ) * ((t : ℚ) * t) := by
    have hcast := congrArg (Int.cast : ℤ → ℚ) ha
    unfold z M
    push_cast at hcast ⊢
    rw [pow_add]
    linear_combination ((-1 : ℚ)^(n/2) * ((a : ℚ) + d * (n : ℚ))) * hcast
  have hiff : IsSquare ((z : ℚ) * ((t : ℚ) * t)) ↔ IsSquare (z : ℚ) := by
    refine ⟨?_, fun h => h.mul ⟨(t : ℚ), rfl⟩⟩
    rintro ⟨x, hx⟩
    have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht
    exact ⟨x / t, by rw [div_mul_div_comm, ← hx, mul_div_cancel_right₀ _ (mul_ne_zero ht' ht')]⟩
  rw [heq, hiff, Rat.isSquare_intCast_iff]
  unfold z M
  obtain ⟨k,hk⟩ := hn
  rcases Nat.even_or_odd (n/2+j) with h | h
  · rw [h.neg_one_pow, one_mul, square_mul_squarefree he he0 hpos]
    have hr : n % 4 = 2 * (j % 2) := by obtain ⟨u,hu⟩ := h; omega
    exact (and_iff_right hr).symm
  · have hr : n % 4 ≠ 2 * (j % 2) := by obtain ⟨u,hu⟩ := h; omega
    simp only [h.neg_one_pow, neg_mul, one_mul, hr, false_and, iff_false]
    rintro ⟨u,hu⟩
    exact (neg_neg_of_pos (mul_pos he0 hpos)).not_ge (by rw [hu]; exact mul_self_nonneg u)

/-- Specialization to the rational discriminant, with either sign of `a`. -/
theorem square_discr_parameter {a e t : ℤ} {d j n : ℕ}
    (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a) (hn : 2 ≤ n) (heven : Even n)
    (hpos : 0 < a + d * (n : ℤ))
    (he : Squarefree e) (he0 : 0 < e) (ht : t ≠ 0)
    (h : a = (-1 : ℤ)^j * e * t^2) :
    IsSquare (B ((a : ℚ) / d) n).discr ↔
      n % 4 = 2 * (j % 2) ∧ ∃ v : ℕ, 0 < v ∧ a + d * (n : ℤ) = e * (v : ℤ)^2 := by
  rw [isSquare_discr_rat_iff ℚ hd ha hn heven]
  simpa using twisted_square_parameter (δ := 1) heven hpos he he0 ht ((one_mul a).trans h)

/-- For either sign of a nonintegral rational parameter, the congruence in
Section 4 is necessary and sufficient for arbitrarily large even degrees
with square discriminant. The proof gives an explicit lift of each solution. -/
theorem unbounded_square_discr_iff {a e t : ℤ} {d j : ℕ}
    (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a) (he : Squarefree e) (he0 : 0 < e) (ht : t ≠ 0)
    (h : a = (-1 : ℤ)^j * e * t^2) :
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ Even n ∧ IsSquare (B ((a : ℚ) / d) n).discr) ↔
    ∃ v : ℕ, (4 * (d : ℤ)) ∣ e * (v : ℤ)^2 - (a + d * ((2 * (j % 2) : ℕ) : ℤ)) := by
  let r := 2 * (j % 2)
  have hd' : 1 ≤ (d : ℤ) := by omega
  constructor
  · intro H
    obtain ⟨n, hn, hn2, hne, hs⟩ := H (a.natAbs + 1)
    have hpos : 0 < a + d * (n : ℤ) := by
      have hl : (n : ℤ) ≤ d * (n : ℤ) := le_mul_of_one_le_left (by omega) hd'
      omega
    obtain ⟨hr, v, _, hv⟩ := (square_discr_parameter hd ha hn2 hne hpos he he0 ht h).mp hs
    have hdiv : (n : ℤ) = (r : ℤ) + 4 * ((n/4 : ℕ) : ℤ) := by
      exact_mod_cast (show n = r + 4*(n/4) by unfold r; omega)
    refine ⟨v, ((n/4 : ℕ) : ℤ), ?_⟩
    rw [← hv, hdiv]
    unfold r
    ring
  · rintro ⟨v, k, hk⟩ N
    let u := N + 2 + k.natAbs
    let w := v + 4 * d * u
    let m := k + e * (2 * (v : ℤ) * u + 4 * (d : ℤ) * (u : ℤ)^2)
    have hu : 1 ≤ (u : ℤ) := by unfold u; omega
    have hstep : (u : ℤ) ≤ e * (2 * (v : ℤ) * u + 4 * (d : ℤ) * (u : ℤ)^2) := by
      calc
        (u : ℤ) ≤ (u : ℤ)^2 := by
          rw [pow_two]
          exact le_mul_of_one_le_left (by omega) hu
        _ ≤ 4 * (d : ℤ) * (u : ℤ)^2 := le_mul_of_one_le_left (sq_nonneg _) (by omega)
        _ ≤ 2 * (v : ℤ) * u + 4 * (d : ℤ) * (u : ℤ)^2 := le_add_of_nonneg_left (by positivity)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by omega)
    have hm : (N : ℤ) + 2 ≤ m := by
      have hbound : (N : ℤ) + 2 ≤ k + (u : ℤ) := by unfold u; omega
      unfold m
      omega
    let n := r + 4 * m.toNat
    have hn : N ≤ n ∧ 2 ≤ n ∧ Even n ∧ n % 4 = r := by
      unfold n r
      rw [Nat.even_iff]
      omega
    have hn' : (n : ℤ) = (r : ℤ) + 4 * m := by
      unfold n
      simp only [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ m), Nat.cast_ofNat]
    have hw : a + d * (n : ℤ) = e * (w : ℤ)^2 := by
      rw [hn']
      unfold r m w
      push_cast at hk ⊢
      linear_combination -hk
    have hw0 : 0 < w := by
      unfold w
      exact Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
    have hpos : 0 < a + d * (n : ℤ) := by rw [hw]; positivity
    exact ⟨n, hn.1, hn.2.1, hn.2.2.1,
      (square_discr_parameter hd ha hn.2.1 hn.2.2.1 hpos he he0 ht h).mpr
        ⟨hn.2.2.2, w, hw0, hw⟩⟩

/-- The negative example with infinitely many exceptional degrees. -/
theorem neg_fifth_unbounded (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ Even n ∧ IsSquare (B (-1/5 : ℚ) n).discr := by
  have h := (unbounded_square_discr_iff (a := -1) (d := 5) (e := 1) (t := 1) (j := 1)
    (by decide) (by decide) squarefree_one (by decide) (by decide) (by decide)).mpr
    ⟨3, 0, by decide⟩ N
  simpa using h

private theorem parameter_bound {M e : ℤ} {v : ℕ} (he : 0 < e) (hv : 0 < v) :
    v ≤ Nat.sqrt (M.toNat / e.toNat) ↔ e * (v : ℤ)^2 ≤ M := by
  have he' : 0 < e.toNat := by omega
  rw [Nat.le_sqrt', Nat.le_div_iff_mul_le he', ← Nat.cast_le (α := ℤ),
    Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg he.le, mul_comm]
  have hpos : 0 < e * (v : ℤ)^2 := by positivity
  omega

open scoped Classical in
/-- Exact finite count after the sign threshold `a + dn > 0`. The right
side is the count of positive solutions to the paper's congruence modulo
`4d` between the two degree cutoffs. The upper endpoint uses integer
division and integer square root even when the interval is empty. -/
theorem square_discr_count_eq {a e t : ℤ} {d j : ℕ}
    (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a)
    (he : Squarefree e) (he0 : 0 < e) (ht : t ≠ 0)
    (h : a = (-1 : ℤ)^j * e * t^2) (X : ℕ) :
    ((Icc 2 X).filter (fun n : ℕ => Even n ∧ 0 < a + d * (n : ℤ) ∧
      IsSquare (B ((a : ℚ) / d) n).discr)).card =
    ((Icc 1 (Nat.sqrt ((a + d * (X : ℤ)).toNat / e.toNat))).filter (fun v : ℕ =>
      a + d * (2 : ℤ) ≤ e * (v : ℤ)^2 ∧
      4 * (d : ℤ) ∣ e * (v : ℤ)^2 - (a + d * ((2 * (j % 2) : ℕ) : ℤ)))).card := by
  let r := 2 * (j % 2)
  let A := (Icc 2 X).filter (fun n : ℕ => Even n ∧ 0 < a + d * (n : ℤ) ∧
    IsSquare (B ((a : ℚ) / d) n).discr)
  let V := (Icc 1 (Nat.sqrt ((a + d * (X : ℤ)).toNat / e.toNat))).filter (fun v : ℕ =>
    a + d * (2 : ℤ) ≤ e * (v : ℤ)^2 ∧
    4 * (d : ℤ) ∣ e * (v : ℤ)^2 - (a + d * (r : ℤ)))
  have hd' : 0 < (d : ℤ) := by omega
  have hw : ∀ n ∈ A, ∃ v ∈ V, a + d * (n : ℤ) = e * (v : ℤ)^2 := by
    intro n hn
    obtain ⟨hnI, hne, hpos, hs⟩ := mem_filter.mp hn
    obtain ⟨hn2, hnX⟩ := mem_Icc.mp hnI
    obtain ⟨hr, v, hv0, hv⟩ := (square_discr_parameter hd ha hn2 hne hpos he he0 ht h).mp hs
    have hdiv : (n : ℤ) = (r : ℤ) + 4 * ((n/4 : ℕ) : ℤ) := by
      exact_mod_cast (show n = r + 4*(n/4) by unfold r; omega)
    refine ⟨v, mem_filter.mpr ⟨mem_Icc.mpr ⟨hv0, ?_⟩, ?_, ?_⟩, hv⟩
    · rw [parameter_bound he0 hv0, ← hv]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by omega) hd'.le)
    · rw [← hv]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by omega) hd'.le)
    · refine ⟨((n/4 : ℕ) : ℤ), ?_⟩
      rw [← hv, hdiv]
      ring
  choose f hf hfeq using hw
  refine card_bij f hf ?_ ?_
  · intro n hn m hm heq
    have hm' := hfeq m hm
    rw [← heq, ← hfeq n hn] at hm'
    have hh := mul_left_cancel₀ hd'.ne' (add_left_cancel hm')
    exact_mod_cast hh.symm
  · intro v hv
    obtain ⟨hvI, hv2, k, hk⟩ := mem_filter.mp hv
    obtain ⟨hv0, hvX⟩ := mem_Icc.mp hvI
    rw [parameter_bound he0 (show 0 < v from hv0)] at hvX
    let y := (r : ℤ) + 4*k
    have heq : a + d * y = e * (v : ℤ)^2 := by
      unfold y
      linear_combination -hk
    have hy2 : 2 ≤ y := by
      by_contra! hy
      have := mul_lt_mul_of_pos_left hy hd'
      omega
    have hyX : y ≤ (X : ℤ) := by
      by_contra! hy
      have := mul_lt_mul_of_pos_left hy hd'
      omega
    let n := y.toNat
    have hn : (n : ℤ) = y := Int.toNat_of_nonneg (by omega)
    have hn2 : 2 ≤ n := by omega
    have hnr : n % 4 = r := by unfold y r at hn; unfold r; omega
    have hne : Even n := by rw [Nat.even_iff]; unfold r at hnr; omega
    have hp : 0 < e * (v : ℤ)^2 := by
      have : 0 < v := hv0
      positivity
    rw [← hn] at heq
    have hpos : 0 < a + d * (n : ℤ) := by rw [heq]; exact hp
    have hmem : n ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨hn2, by omega⟩, hne, hpos,
      (square_discr_parameter hd ha hn2 hne hpos he he0 ht h).mpr ⟨hnr, v, hv0, heq⟩⟩
    refine ⟨n, hmem, ?_⟩
    have hs := mul_left_cancel₀ he0.ne' ((hfeq n hmem).symm.trans heq)
    apply Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
    exact_mod_cast hs

private theorem negative_square_equation {a : ℤ} {d n : ℕ}
    (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a) (ha0 : a < 0) (hpos : 0 < a + d * (n : ℤ))
    (hn : 2 ≤ n) (he : Even n) (hs : IsSquare (B ((a : ℚ) / d) n).discr) :
    ∃ u : ℤ, -a * (a + d * (n : ℤ)) = u * u := by
  have hi : IsSquare ((-1 : ℤ)^(n/2) * a * (a + d * (n : ℤ))) := by
    rw [← Rat.isSquare_intCast_iff]
    push_cast
    exact (isSquare_discr_rat_iff ℚ hd ha hn he).mp hs
  obtain ⟨u, hu⟩ := hi
  rcases Nat.even_or_odd (n/2) with h | h
  · rw [h.neg_one_pow, one_mul] at hu
    exact False.elim ((mul_neg_of_neg_of_pos ha0 hpos).not_ge (by rw [hu]; exact mul_self_nonneg u))
  · rw [h.neg_one_pow, neg_one_mul] at hu
    exact ⟨u, hu⟩

/-- For negative parameters in lowest terms, an even denominator rules
out all even exceptional degrees after the sign threshold. -/
theorem negative_even_denominator {a : ℤ} {d n : ℕ}
    (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a) (ha0 : a < 0) (hpos : 0 < a + d * (n : ℤ))
    (hodd : Odd a) (hden : Even d) (hn : 2 ≤ n) (he : Even n) :
    ¬ IsSquare (B ((a : ℚ) / d) n).discr := by
  intro hs
  obtain ⟨u, hu⟩ := negative_square_equation hd ha ha0 hpos hn he hs
  obtain ⟨s, hs⟩ := hodd
  obtain ⟨k, hk⟩ := he
  obtain ⟨r, hr⟩ := hden
  have h4 : u * u = 4 * (-(s*s + s + a*r*k)) - 1 := by
    rw [← hu, hs, hk, hr]
    push_cast
    ring
  rcases Int.even_or_odd u with ⟨x, hx⟩ | ⟨x, hx⟩
  · have : u * u = 4 * (x*x) := by rw [hx]; ring
    omega
  · have : u * u = 4 * (x*x+x) + 1 := by rw [hx]; ring
    omega

theorem neg_half_nonsquare {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    ¬ IsSquare (B (-1/2 : ℚ) n).discr := by
  simpa using negative_even_denominator (a := -1) (d := 2) (n := n)
    (by decide) (by decide) (by decide) (by norm_num; omega)
    ⟨-1, by decide⟩ ⟨1, rfl⟩ hn he

/-- An odd prime factor congruent to 3 modulo 4 in the reduced denominator
gives a second obstruction, by reduction of the square equation. -/
theorem negative_prime_obstruction {a : ℤ} {d n p : ℕ}
    (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a) (ha0 : a < 0) (hpos : 0 < a + d * (n : ℤ))
    (hp : p.Prime) (hpd : p ∣ d) (hpa : ¬ (p : ℤ) ∣ a) (hp4 : p % 4 = 3)
    (hn : 2 ≤ n) (he : Even n) : ¬ IsSquare (B ((a : ℚ) / d) n).discr := by
  intro hs
  obtain ⟨u, hu⟩ := negative_square_equation hd ha ha0 hpos hn he hs
  let : Fact (p.Prime) := ⟨hp⟩
  have ha' : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hpa
  have hd' : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
  have heq : (u : ZMod p)^2 = -(a : ZMod p)^2 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hu
    push_cast at h
    rw [hd', zero_mul, add_zero, neg_mul] at h
    rw [sq, sq, h]
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' ha' heq hp4

private theorem periodic_count {m : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ v, P (v + m) ↔ P v) (R : ℕ) :
    ((Icc 1 R).filter P).card =
      R / m * ((Icc 1 m).filter P).card + ((Icc 1 (R % m)).filter P).card := by
  let S (t : ℕ) := (Icc 1 t).filter P
  have hstep (t : ℕ) : (S (m+t)).card = (S m).card + (S t).card := by
    let f (v : ℕ) := v + m
    have hu : S (m+t) = S m ∪ (S t).image f := by
      ext v
      simp only [S, mem_filter, mem_Icc, mem_union, mem_image]
      constructor
      · rintro ⟨⟨hv, hvt⟩, hp⟩
        rcases le_or_gt v m with h | h
        · exact Or.inl ⟨⟨hv, h⟩, hp⟩
        · have hvm : v-m+m = v := by omega
          exact Or.inr ⟨v-m, ⟨⟨by omega, by omega⟩, (hP _).mp (by rw [hvm]; exact hp)⟩, hvm⟩
      · rintro (⟨⟨hv, hvt⟩, hp⟩ | ⟨u, ⟨⟨hu, hut⟩, hp⟩, rfl⟩)
        · exact ⟨⟨hv, by omega⟩, hp⟩
        · exact ⟨⟨by change 1 ≤ u + m; omega, by change u + m ≤ m+t; omega⟩, (hP _).mpr hp⟩
    have hd : Disjoint (S m) ((S t).image f) := by
      rw [disjoint_left]
      intro v hv h
      obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      have hm := (mem_Icc.mp (mem_filter.mp hv).1).2
      have hu' := (mem_Icc.mp (mem_filter.mp hu).1).1
      change u + m ≤ m at hm
      omega
    have hi : Function.Injective f := fun _ _ h => Nat.add_right_cancel h
    rw [hu, card_union_of_disjoint hd, card_image_of_injective _ hi]
  have hall (q : ℕ) : (S (m*q + R%m)).card = q * (S m).card + (S (R%m)).card := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show m*(q+1) + R%m = m + (m*q + R%m) by ring, hstep, ih, Nat.succ_mul]
      omega
  simpa only [Nat.div_add_mod, S] using hall (R/m)

open scoped Classical in
/-- The residue-class formula with exact endpoint corrections. The number
`c (4*d)` is the number of solutions in a complete period. The lower
correction is constant once the upper endpoint reaches `L`, and the
remaining partial period always has fewer than `4*d` entries. -/
theorem square_discr_period_count {a e t : ℤ} {d j : ℕ}
    (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a)
    (he : Squarefree e) (he0 : 0 < e) (ht : t ≠ 0)
    (h : a = (-1 : ℤ)^j * e * t^2) (X : ℕ) :
    let r := 2 * (j % 2)
    let P := fun v : ℕ => 4 * (d : ℤ) ∣ e * (v : ℤ)^2 - (a + d * (r : ℤ))
    let c := fun Y : ℕ => ((Icc 1 Y).filter P).card
    let R := Nat.sqrt ((a + d * (X : ℤ)).toNat / e.toNat)
    let L := Nat.sqrt ((a + d * (2 : ℤ) - 1).toNat / e.toNat)
    ((Icc 2 X).filter (fun n : ℕ => Even n ∧ 0 < a + d * (n : ℤ) ∧
      IsSquare (B ((a : ℚ) / d) n).discr)).card + c (min L R) =
      R / (4*d) * c (4*d) + c (R % (4*d)) := by
  intro r P c R L
  rw [square_discr_count_eq hd ha he he0 ht h]
  have hp (v : ℕ) : P (v+4*d) ↔ P v := by
    let z := a + d * (r : ℤ)
    have hh : e * ((v+4*d : ℕ) : ℤ)^2 - z = e * (v : ℤ)^2 - z +
        4 * (d : ℤ) * (e * (2 * (v : ℤ) + 4*d)) := by push_cast; ring
    change (4 * (d : ℤ) ∣ e * ((v+4*d : ℕ) : ℤ)^2 - z) ↔ _
    rw [hh, dvd_add_left (dvd_mul_right _ _)]
  let A := (Icc 1 R).filter (fun v : ℕ => a + d * (2 : ℤ) ≤ e * (v : ℤ)^2 ∧ P v)
  let B := (Icc 1 (min L R)).filter P
  have hu : (Icc 1 R).filter P = A ∪ B := by
    ext v
    simp only [A, B, mem_union, mem_filter, mem_Icc, le_min_iff]
    by_cases hv : 0 < v
    · have hL : v ≤ L ↔ e * (v : ℤ)^2 ≤ a + d * (2 : ℤ) - 1 := parameter_bound he0 hv
      by_cases hpv : P v <;> simp only [hpv, and_true, and_false, or_self]
      omega
    · simp [show ¬1 ≤ v by omega]
  have hd' : Disjoint A B := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨hI, hv2, _⟩ := mem_filter.mp hv
    have hv0 : 0 < v := (mem_Icc.mp hI).1
    have hvL := (le_min_iff.mp (mem_Icc.mp (mem_filter.mp hv').1).2).1
    have hL : v ≤ L ↔ e * (v : ℤ)^2 ≤ a + d * (2 : ℤ) - 1 := parameter_bound he0 hv0
    omega
  have hh := periodic_count hp R
  rw [hu, card_union_of_disjoint hd'] at hh
  exact hh

/-- The remaining 2-adic obstruction for an odd denominator. In the
squarefree decomposition `a = -e t²`, an odd `e` and an even `t`
mean that the 2-adic valuation of the numerator is positive and even. -/
theorem negative_even_square_factor {a e t : ℤ} {d n : ℕ}
    (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a) (he : Squarefree e) (he0 : 0 < e)
    (ht : t ≠ 0) (h : a = -e * t^2) (hpos : 0 < a + d * (n : ℤ))
    (hden : Odd d) (hoe : Odd e) (het : Even t) (hn : 2 ≤ n) (hne : Even n) :
    ¬ IsSquare (B ((a : ℚ) / d) n).discr := by
  intro hs
  have ha' : a = (-1 : ℤ)^1 * e * t^2 := by simpa using h
  obtain ⟨hr, v, _, hv⟩ := (square_discr_parameter hd ha hn hne hpos he he0 ht ha').mp hs
  obtain ⟨q, hq⟩ : ∃ q, n = 4*q + 2 := ⟨n/4, by omega⟩
  obtain ⟨k, hk⟩ := het
  obtain ⟨p, hp⟩ := hden
  obtain ⟨m, hm⟩ := hoe
  have h4 : e * (v : ℤ)^2 = 4 * (-e*k^2 + (d : ℤ)*q + p) + 2 := by
    rw [← hv, h, hk, hp, hq]
    push_cast
    ring
  rcases Nat.even_or_odd v with ⟨x, hx⟩ | ⟨x, hx⟩
  · have : e * (v : ℤ)^2 = 4 * (e * (x : ℤ)^2) := by rw [hx]; push_cast; ring
    omega
  · have : e * (v : ℤ)^2 = 2 * (m + 2 * e * x * ((x : ℤ)+1)) + 1 := by
      rw [hm, hx]
      push_cast
      ring
    omega

end TaylorGalois.Binomial

import TaylorGalois.ReciprocalRow
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting degrees with prescribed square classes

This is the finite counting step in §4.  An explicit bound is given in
terms of the character second moment. The analytic upper bound on that
moment (the quadratic large sieve) is not assumed as an axiom.
-/

namespace TaylorGalois.Reciprocal

open Finset

/-- The sign can take only two values. It is convenient to use the sign
itself in place of splitting the degrees into four residue classes. -/
def discSign (n : ℕ) : ℤ := (-1 : ℤ) ^ (n / 2)

theorem discSign_abs (n : ℕ) : (discSign n).natAbs = 1 := by
  simp [discSign, Int.natAbs_pow]


/-- The product of the two odd Eisenstein square-class representatives. -/
def edgeClass (n j : ℕ) : ℤ := (-1 : ℤ)^(n / 2 - 1) * j * ((n : ℤ) - j)

/-- The local congruence reducing the product of edge representatives
to the single linear expression used in the quadratic sieve. -/
theorem Witness.local_congruence {a : ℤ} {b n p j : ℕ}
    (w : Witness a b n p j) (hn : 2 ≤ n) :
    (p : ℤ) ∣ (b : ℤ)^2 * edgeClass n j -
        discSign n * a * (a + (b : ℤ) * n) := by
  obtain ⟨c, _, e⟩ := w.special
  have hs : discSign n = (-1 : ℤ)^(n / 2 - 1) * (-1) := by
    unfold discSign
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n / 2)]
  refine ⟨(-1 : ℤ)^(n/2-1)*c*(a + (b : ℤ) * ((n : ℤ) - j)), ?_⟩
  rw [hs, edgeClass]
  calc
    _ = (-1 : ℤ)^(n/2-1) * (a + (b : ℤ)*j) * (a + (b : ℤ) * ((n : ℤ) - j)) := by ring
    _ = _ := by rw [e]; ring

/-- The linear discriminant expression is a unit at every interior
witness. Coprimality of n and j is not required. -/
theorem Witness.disc_not_dvd {a : ℤ} {b n p j : ℕ}
    (w : Witness a b n p j) (hj : j < n) :
    ¬(p : ℤ) ∣ discSign n * a * (a + (b : ℤ) * n) := by
  intro h
  have hp := Nat.prime_iff_prime_int.mp w.prime
  have h₁ := (hp.dvd_or_dvd h).resolve_right (w.not_dvd le_rfl hj.ne')
  have h₂ := (hp.dvd_or_dvd h₁).resolve_right w.a_unit
  rw [Int.natCast_dvd, discSign_abs] at h₂
  exact w.prime.not_dvd_one h₂

/-- The upper bound for the positive square root in the identity
`δ (-1)^(n/2) a(a+bn) = d t²`. -/
def rootBound (δ a : ℤ) (b Y : ℕ) : ℕ :=
  Nat.sqrt (δ.natAbs * a.natAbs * (a.natAbs + b*Y))

theorem root_le {δ a d : ℤ} {b n Y t : ℕ} (hn : n ≤ Y) (hd : d ≠ 0)
    (h : δ * discSign n * a * (a + b*(n : ℤ)) = d*(t : ℤ)^2) :
    t ≤ rootBound δ a b Y := by
  have he := congrArg Int.natAbs h
  simp only [Int.natAbs_mul, discSign_abs, mul_one, Int.natAbs_pow,
    Int.natAbs_natCast] at he
  have hm : (a + (b : ℤ)*n).natAbs ≤ a.natAbs + b*Y := by
    apply le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left b hn) _
  apply Nat.le_sqrt'.mpr
  calc
    t^2 ≤ d.natAbs * t^2 := Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hd)
    _ = _ := he.symm
    _ ≤ _ := Nat.mul_le_mul_left _ hm

variable {δ a : ℤ} {b Y B : ℕ}
  {S P : Finset ℕ} {d : ℕ → ℤ} {t : ℕ → ℕ}

/-- A sign, a square class and a positive root determine the degree. Keeping
the root cutoff independent of the degree allows one to sum by class size. -/
theorem card_of_bounded_roots {R : ℕ} (hδ : δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : ∀ n ∈ S, 0 < t n) (hR : ∀ n ∈ S, t n ≤ R)
    (he : ∀ n ∈ S, δ * discSign n * a * (a + b*(n : ℤ)) = d n * (t n : ℤ)^2) :
    S.card ≤ (S.image d).card * (2 * R) := by
  let T := (S.image d) ×ˢ (({-1,1} : Finset ℤ) ×ˢ Icc 1 (R))
  have hc : T.card = (S.image d).card * (2 * R) := by
    simp [T, card_product, Nat.card_Icc]
  rw [← hc]
  apply card_le_card_of_injOn (fun n => (d n, discSign n, t n))
  · intro n hn
    have hsign : discSign n ∈ ({-1,1} : Finset ℤ) := by
      have h₁ := discSign_abs n
      rw [mem_insert, mem_singleton]
      omega
    exact mem_product.mpr ⟨mem_image_of_mem d hn,
      mem_product.mpr ⟨hsign, mem_Icc.mpr ⟨ht n hn, hR n hn⟩⟩⟩
  · intro m hm n hn e
    simp only [Prod.mk.injEq] at e
    have h₁ := he m hm
    rw [e.1, e.2.1, e.2.2, ← he n hn] at h₁
    have hs : discSign n ≠ 0 := Int.natAbs_ne_zero.mp (by simp [discSign_abs])
    have h₂ := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hδ hs) ha) h₁
    have h₃ := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hb) (add_left_cancel h₂)
    exact_mod_cast h₃

/-- A fixed square class contributes at most two degrees per positive
root. Each sign and root determine the degree by a linear equation. -/
theorem card_of_classes (hδ : δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hS : ∀ n ∈ S, n ≤ Y)
    (hd : ∀ n ∈ S, d n ≠ 0) (ht : ∀ n ∈ S, 0 < t n)
    (he : ∀ n ∈ S, δ * discSign n * a * (a + b*(n : ℤ)) = d n * (t n : ℤ)^2) :
    S.card ≤ (S.image d).card * (2 * rootBound δ a b Y) := by
  exact card_of_bounded_roots hδ ha hb ht
    (fun n hn => root_le (hS n hn) (hd n hn) (he n hn)) he

/-- The finite second-moment bound. Each nontrivial class contributes
the square of the number of test primes. The trivial class is added
separately. No division by a possibly empty set of primes is needed. -/
theorem classes_second_moment {D : Finset ℤ} {χ : ℤ → ℕ → ℤ}
    (htest : ∀ n ∈ S, d n ≠ 1 → d n ∈ D ∧ ∀ p ∈ P, χ (d n) p = 1)
    (hsieve : ∑ z ∈ D, (∑ p ∈ P, χ z p).natAbs^2 ≤ B) :
    (S.image d).card * P.card^2 ≤ B + P.card^2 := by
  let E := (S.image d).erase 1
  have aux : ∀ z ∈ E, z ∈ D ∧ ∀ p ∈ P, χ z p = 1 := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := mem_erase.mp hz
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hz₂
    exact htest n hn hz₁
  have hs : E ⊆ D := fun z hz => (aux z hz).1
  have hh : E.card * P.card^2 ≤ B := by
    calc
      _ = ∑ _z ∈ E, P.card^2 := by simp
      _ = ∑ z ∈ E, (∑ p ∈ P, χ z p).natAbs^2 := by
        refine sum_congr rfl ?_
        intro z hz
        have hx : ∑ p ∈ P, χ z p = ∑ _p ∈ P, (1 : ℤ) :=
          sum_congr rfl (aux z hz).2
        rw [hx]; simp
      _ ≤ ∑ z ∈ D, (∑ p ∈ P, χ z p).natAbs^2 :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := hsieve
  have he : (S.image d).card ≤ E.card + 1 := by
    have : (S.image d).card - 1 ≤ E.card := pred_card_le_card_erase
    omega
  exact (Nat.mul_le_mul_right (P.card^2) he).trans (by rw [add_mul, one_mul]; omega)

/-- Explicit bound for one fixed twist δ of the discriminant. -/
theorem exception_bound {D : Finset ℤ} {χ : ℤ → ℕ → ℤ}
    (hδ : δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hS : ∀ n ∈ S, n ≤ Y)
    (hd : ∀ n ∈ S, d n ≠ 0) (ht : ∀ n ∈ S, 0 < t n)
    (he : ∀ n ∈ S, δ * discSign n * a * (a + b*(n : ℤ)) = d n * (t n : ℤ)^2)
    (htest : ∀ n ∈ S, d n ≠ 1 → d n ∈ D ∧ ∀ p ∈ P, χ (d n) p = 1)
    (hsieve : ∑ z ∈ D, (∑ p ∈ P, χ z p).natAbs^2 ≤ B) :
    S.card * P.card^2 ≤ (B + P.card^2) * (2 * rootBound δ a b Y) := by
  have hc := card_of_classes hδ ha hb hS hd ht he
  have hm := classes_second_moment htest hsieve
  exact (Nat.mul_le_mul_right (P.card^2) hc).trans (by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ hm)

end TaylorGalois.Reciprocal

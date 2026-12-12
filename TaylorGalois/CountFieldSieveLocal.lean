import TaylorGalois.SieveAmplify
import TaylorGalois.CountFieldSieveTwists
import Mathlib.Tactic.Choose

/-!
# Counting degrees that satisfy the local square tests

A prime count of order `n/log n` ensures that the cubic term in the
amplified character estimate beats its quadratic error for large `n`.
Degrees with prescribed twist are counted by the squarefree part of the
linear expression and its positive root.
-/

namespace TaylorGalois.Sieve
open Finset Filter Reciprocal

private theorem log_growth (k : ℕ) (hk : 20 ≤ k) : k*(k+1)^3 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega

/-- The size condition of the cubic amplification follows from the prime
count alone, uniformly for all sufficiently large windows. -/
theorem eventually_cube (A K : ℕ) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ K*(Nat.log 2 n+1)*m → 192*(A*n)^2 ≤ m^3 := by
  let C := 192*A^2*K^3
  filter_upwards [eventually_ge_atTop (2^(max 20 C)), eventually_gt_atTop 0] with n hn hn'
  intro m hm
  have hk : max 20 C ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have h : C*(Nat.log 2 n+1)^3 ≤ n :=
    (Nat.mul_le_mul_right _ ((le_max_right _ _).trans hk)).trans
      ((log_growth _ ((le_max_left _ _).trans hk)).trans (Nat.pow_log_le_self _ hn'.ne'))
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.pos_of_mul_pos_right (hn'.trans_le hm)) 3)
  calc
    _ = C*(Nat.log 2 n+1)^3 * n^2 := by unfold C; ring
    _ ≤ n * n^2 := Nat.mul_le_mul_right _ h
    _ = n^3 := by ring
    _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left hm _

variable {T : Finset ℤ} {a δ : ℤ} {b n m : ℕ} {P S : Finset ℕ}

/-- A uniform bound for all twists in the fixed list `T` and all degrees
from `n` through `2n`. -/
def height (T : Finset ℤ) (a : ℤ) (b : ℕ) : ℕ :=
  T.sup Int.natAbs * a.natAbs * (a.natAbs + b*2)

private theorem height_le (hδ : δ ∈ T) (hn : 0 < n) :
    δ.natAbs * a.natAbs * (a.natAbs + b*(2*n)) ≤ height T a b*n := by
  calc
    _ ≤ T.sup Int.natAbs * a.natAbs * (a.natAbs*n + b*(2*n)) := by
      apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_sup hδ))
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hn) _
    _ = _ := by unfold height; ring

private theorem root_estimate (hδ : δ ∈ T) (hn : 0 < n) :
    rootBound δ a b (2*n) ≤ (height T a b+1)*2*n.sqrt := by
  let A := height T a b
  have hn' : n < (n.sqrt+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have hz := Nat.sqrt_pos.mpr hn
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
  refine (Nat.sqrt_le' _).trans ((height_le hδ hn).trans ?_)
  rw [mul_assoc, mul_pow]
  exact Nat.mul_le_mul (show A ≤ (A+1)^2 by nlinarith)
    (hn'.le.trans (Nat.pow_le_pow_left (by omega) 2))

private theorem numerator_le (hδ : δ ∈ T) (hn : 0 < n) (hm : m ≤ 2*n) :
    (δ * discSign m * a * (a + b*(m:ℤ))).natAbs ≤ height T a b*n := by
  simp only [Int.natAbs_mul, discSign_abs, mul_one]
  refine le_trans ?_ (height_le hδ hn)
  apply Nat.mul_le_mul_left
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left b hm) _

/-- The local square test for every prime in the common list. -/
def Tests (a δ : ℤ) (b : ℕ) (P : Finset ℕ) (m : ℕ) : Prop :=
  ∀ p ∈ P, ∃ j, Witness a b m p j ∧
    ∃ u : ZMod p, u ≠ 0 ∧ (δ : ZMod p) * (edgeClass m j : ZMod p) = u^2

/-- Transfer a bound on the number of simultaneous character classes
to degrees with one fixed twist. All estimates here are finite. -/
theorem card_of_tests {H : ℕ} (hδ : δ ∈ T) (hd : δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hn : 0 < n) (hP : P.Nonempty) (hS : ∀ m ∈ S, 2 ≤ m ∧ m ≤ 2*n)
    (hloc : ∀ m ∈ S, Tests a δ b P m)
    (hclass : ∀ D : Finset ℤ, (∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ height T a b*n) →
      (∀ d ∈ D, ∀ p ∈ P, chi d p = 1) → D.card ≤ H) :
    S.card ≤ H*(2*((height T a b+1)*2*n.sqrt)) := by
  obtain ⟨q,hq⟩ := hP
  have hne (m : ℕ) (hm : m ∈ S) : δ * discSign m * a * (a + b*(m:ℤ)) ≠ 0 := by
    obtain ⟨j,w,_⟩ := hloc m hm q hq
    have hs : discSign m ≠ 0 := Int.natAbs_ne_zero.mp (by rw [discSign_abs]; decide)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd hs) ha) (w.denominator_ne le_rfl)
  choose! d t hsf ht he using fun m hm => signed_factor (hne m hm)
  have hh : (S.image d).card ≤ H := by
    apply hclass
    · intro z hz
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
      refine ⟨hsf m hm,le_trans ?_ (numerator_le hδ hn (hS m hm).2)⟩
      rw [he m hm, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (pow_pos (ht m hm) _)
    · intro z hz p hp
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
      obtain ⟨j,w,hw⟩ := hloc m hm p hp
      have ho := w.prime.eq_two_or_odd'.resolve_left
        (ne_of_gt (lt_of_le_of_lt (hS m hm).1 w.large))
      rw [chi_prime w.prime ho]
      exact w.symbol_test (hS m hm).1 (he m hm) hw
  exact (card_of_classes hd ha hb (fun m hm => (hS m hm).2)
    (fun m hm => (hsf m hm).ne_zero) ht he).trans
    (Nat.mul_le_mul hh (Nat.mul_le_mul_left _ (root_estimate hδ hn)))

/-- The constant depends only on the fixed twists, progression and
prime supply bounds. -/
def testConstant (T : Finset ℤ) (a : ℤ) (b B K : ℕ) : ℕ :=
  T.card * 48 * ((B+1)*K)^3 * (height T a b+1)

/-- The aggregated count for finitely many possible twists. The test
primes all lie in a single list shared by the degrees under consideration. -/
theorem local_bound {B K : ℕ} (hT : ∀ δ ∈ T, δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hn : 0 < n) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ B*n)
    (hk : n ≤ K*(Nat.log 2 n+1)*P.card) (hl : 192*(height T a b*n)^2 ≤ P.card^3)
    (hS : ∀ m ∈ S, 2 ≤ m ∧ m ≤ 2*n)
    (hloc : ∀ m ∈ S, ∃ δ ∈ T, Tests a δ b P m) :
    S.card ≤ testConstant T a b B K * (Nat.log 2 n+1)^3 * n.sqrt := by
  classical
  have hP : P.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le hk))
  let R (δ : ℤ) := S.filter (Tests a δ b P)
  have hu : S ⊆ T.biUnion R := by
    intro m hm
    obtain ⟨δ,hδ,ht⟩ := hloc m hm
    exact mem_biUnion.mpr ⟨δ,hδ,mem_filter.mpr ⟨hm,ht⟩⟩
  let H := 12*((B+1)*K*(Nat.log 2 n+1))^3
  have hclass (D : Finset ℤ) (hd : ∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ height T a b*n)
      (hc : ∀ d ∈ D, ∀ p ∈ P, chi d p = 1) : D.card ≤ H := class_bound hn hp hd hc hk hl
  calc
    _ ≤ ∑ δ ∈ T, (R δ).card := (card_le_card hu).trans card_biUnion_le
    _ ≤ ∑ _ ∈ T, H*(2*((height T a b+1)*2*n.sqrt)) := by
      refine sum_le_sum fun δ hδ => card_of_tests hδ (hT δ hδ) ha hb hn hP ?_ ?_ hclass
      · exact fun m hm => hS m (mem_filter.mp hm).1
      · exact fun m hm => (mem_filter.mp hm).2
    _ = _ := by
      rw [sum_const, smul_eq_mul]
      unfold H testConstant
      ring

/-- No cubic lower bound on the prime count remains in this form. -/
theorem eventual_local_bound (hT : ∀ δ ∈ T, δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (B K : ℕ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ B*n) →
      n ≤ K*(Nat.log 2 n+1)*P.card → ∀ S : Finset ℕ, (∀ m ∈ S, 2 ≤ m ∧ m ≤ 2*n) →
        (∀ m ∈ S, ∃ δ ∈ T, Tests a δ b P m) →
          S.card ≤ testConstant T a b B K * (Nat.log 2 n+1)^3 * n.sqrt := by
  filter_upwards [eventually_cube (height T a b) K, eventually_gt_atTop 0] with n hg hn
  exact fun P hp hk S hS hloc => local_bound hT ha hb hn hp hk (hg P.card hk) hS hloc

end TaylorGalois.Sieve

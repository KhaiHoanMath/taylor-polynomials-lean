import TaylorGalois.FactorialShiftClosePairs

/-!
# A fixed multiplicative interval containing many discriminant pairs

Finite positive-density sets have a positive-density part in one of
finitely many intervals whose upper endpoint is less than twice the lower
endpoint. That part admits a common interval of discriminant test primes.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag.PairIntervals
open Finset Filter
open scoped Classical BigOperators

def block (S : Finset ℕ) (X K j : ℕ) : Finset ℕ :=
  S.filter (fun n => j*(X/K) ≤ n ∧ n < (j+1)*(X/K))

theorem exists_dense_block (S : Finset ℕ) (X d : ℕ)
    (hS : S ⊆ Icc 0 X) (hd : 0 < d) (hX : 8*d ≤ X)
    (hcard : X ≤ d*S.card) :
    ∃ j ∈ Ico 2 (16*d), X/(32*d^2) < (block S X (8*d) j).card := by
  let K := 8*d
  let L := X/K
  have hK : 0 < K := by dsimp [K]; omega
  have hL : 1 ≤ L := (Nat.one_le_div_iff hK).mpr hX
  have hLX : K*L ≤ X := by simpa [L,Nat.mul_comm] using Nat.div_mul_le_self X K
  have hXL : X < K*(L+1) := by
    simpa [L,Nat.mul_comm] using Nat.lt_mul_div_succ X hK
  have hX2 : X < (2*K)*L := by nlinarith
  let T := S.filter (fun n => n < 2*L)
  have hT : T.card ≤ 2*L := by
    calc
      _ ≤ (range (2*L)).card := card_le_card (by
        intro n hn
        exact mem_range.mpr (mem_filter.mp hn).2)
      _ = _ := card_range _
  have hcover : S ⊆ T ∪ (Ico 2 (2*K)).biUnion (block S X K) := by
    intro n hn
    apply mem_union.mpr
    by_cases hsmall : n < 2*L
    · exact Or.inl (mem_filter.mpr ⟨hn,hsmall⟩)
    · right
      have hnX := (mem_Icc.mp (hS hn)).2
      have hlo : 2 ≤ n/L := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr (by omega)
      have hhi : n/L < 2*K := (Nat.div_lt_iff_lt_mul (by omega : 0 < L)).mpr
        (by nlinarith)
      apply mem_biUnion.mpr
      refine ⟨n/L,mem_Ico.mpr ⟨hlo,hhi⟩,?_⟩
      apply mem_filter.mpr
      refine ⟨hn,?_,?_⟩
      · exact Nat.div_mul_le_self n L
      · have ht := Nat.lt_mul_div_succ n (by omega : 0 < L)
        simpa [Nat.mul_comm] using ht
  by_contra hnone
  push Not at hnone
  have hbound (j : ℕ) (hj : j ∈ Ico 2 (2*K)) :
      (block S X K j).card ≤ X/(32*d^2) :=
    hnone j (by simpa [K,←Nat.mul_assoc] using hj)
  have htotal : S.card ≤ 2*L+(2*K)*(X/(32*d^2)) := by
    calc
      _ ≤ (T ∪ (Ico 2 (2*K)).biUnion (block S X K)).card := card_le_card hcover
      _ ≤ T.card+((Ico 2 (2*K)).biUnion (block S X K)).card := card_union_le _ _
      _ ≤ 2*L+∑ j ∈ Ico 2 (2*K), (block S X K j).card :=
        Nat.add_le_add hT card_biUnion_le
      _ ≤ 2*L+(Ico 2 (2*K)).card*(X/(32*d^2)) := by
        apply Nat.add_le_add_left
        simpa using sum_le_sum hbound
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
        simp only [Nat.card_Ico]
        omega)) _
  have hmul := Nat.mul_le_mul_left d htotal
  have hquot := Nat.div_mul_le_self X (32*d^2)
  dsimp [K] at hLX hmul
  nlinarith

theorem frequently_dense_block (S : ℕ → Finset ℕ) (d : ℕ)
    (hS : ∀ X, S X ⊆ Icc 0 X) (hd : 0 < d)
    (hcard : ∃ᶠ X : ℕ in atTop, X ≤ d*(S X).card) :
    ∃ j ∈ Ico 2 (16*d), ∃ᶠ X : ℕ in atTop,
      X/(32*d^2) < (block (S X) X (8*d) j).card := by
  apply (Filter.frequently_exists_finset (Ico 2 (16*d))).mp
  apply (hcard.and_eventually (eventually_ge_atTop (8*d))).mono
  intro X hX
  exact exists_dense_block (S X) X d (hS X) hd hX.2 hX.1

/-- One prime window works for every member of the selected block. -/
theorem common_prime_window {S : Finset ℕ} {X K j n p s h : ℕ}
    (hn : n ∈ block S X K j) (_hj : 2 ≤ j)
    (hL : 0 < X/K) (hlarge : 2*(s+h) ≤ X/K)
    (hp : (2*j+3)*(X/K) < 4*p) (hpu : p ≤ j*(X/K)) :
    s < p ∧ p ≤ n+s ∧ n+h+s < 2*p := by
  obtain ⟨_,hlo,hhi⟩ := mem_filter.mp hn
  constructor
  · nlinarith
  constructor
  · omega
  · nlinarith

end TaylorGalois.Mittag.PairIntervals

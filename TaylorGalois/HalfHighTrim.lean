import TaylorGalois.HalfCompositeWindow
import TaylorGalois.InertiaShiftBounds

/-!
# Endpoint trimming for the upper half-integral window

An arbitrary subset of the upper prime window retains a usable Newton
vertex after deleting one short endpoint strip, a set of at most
`8*sqrt n-4` primes, and a set with controlled prime product.  This
form is used for both reduced residue classes and the full window.
-/

namespace TaylorGalois.Primes.HalfHigh
open Nat Finset PrimeSupply Reciprocal
open scoped Classical

private theorem endpoint_cost {n x L : ℕ} (hx : 0 < x) (hL : L ≤ n)
    (hD : x + L ≤ 200 * L) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ n < p ∧ x ≤ p ∧ p < x + L) :
    (∏ p ∈ S, p) ≤ 2 ^ (10 * L) := by
  apply le_trans (b := (200 * 3) ^ L) ?_
    ((Nat.pow_le_pow_left (by decide : 200 * 3 ≤ 2 ^ 10) L).trans_eq
      (by rw [← pow_mul]))
  have hcast (i : ℕ) : (x : ℤ) + ((1 : ℕ) : ℤ) * (i : ℤ) = ((x + i : ℕ) : ℤ) := by
    simp
  rw [← one_mul 200]
  apply large_factors_upper (a := (x : ℤ)) (by decide)
  · intro i hi
    rw [hcast, Int.natAbs_natCast]
    omega
  intro p hp
  obtain ⟨hpr, hnp, hlo, hhi⟩ := hS p hp
  refine ⟨hpr, by omega, p - x, by omega, ?_⟩
  rw [hcast, Nat.add_sub_of_le hlo]

/-- A prime-product surplus survives all endpoint and exceptional-set
losses.  The retained prime belongs to the original set `P`. -/
theorem prime_after_exclusions {a : ℤ} {n k e : ℕ} {P E B : Finset ℕ}
    (hn : 2 ^ 80 ≤ n) (ha : 100 * a.natAbs ≤ n)
    (hP : P ⊆ (window n).filter (fun p => 3 * n < 2 * p))
    (hprod : 2 ^ k < ∏ p ∈ P, p)
    (hE : E.card + 4 ≤ 8 * n.sqrt)
    (hBpos : ∀ p ∈ B, 1 ≤ p) (hB : (∏ p ∈ B, p) ≤ 2 ^ e)
    (hk : 10 * (n / 100 + 8) + n / 1000 + e ≤ k) :
    ∃ p, p ∈ P ∧ p.Prime ∧ 3 * n < 2 * p ∧ p ≤ 2 * n ∧
      3 * (n : ℤ) + 2 * a + 7 ≤ 2 * p ∧ (p : ℤ) + 4 ≤ 2 * n + a ∧
        p ∉ E ∪ B := by
  let L := n / 100 + 8
  let x := if 0 ≤ a then 3 * n / 2 else 2 * n + 1 - L
  let A := if 0 ≤ a then Ioc (2 * n - 4) (2 * n)
    else Ioc (3 * n / 2) (3 * n / 2 + 4)
  let T := P.filter (fun p => x ≤ p ∧ p < x + L)
  have hp (p) (h : p ∈ P) :
      p.Prime ∧ n + 1 < p ∧ p ≤ 2 * n ∧ 3 * n < 2 * p := by
    obtain ⟨hwin, hhi⟩ := mem_filter.mp (hP h)
    obtain ⟨hmem, hpr⟩ := mem_filter.mp hwin
    exact ⟨hpr, (mem_Ioc.mp hmem).1, (mem_Ioc.mp hmem).2, hhi⟩
  have hAc : A.card ≤ 4 := by
    unfold A
    split <;> rw [Nat.card_Ioc] <;> omega
  have hx : 0 < x := by unfold x L; split <;> omega
  have hL : L ≤ n := by unfold L; omega
  have hD : x + L ≤ 200 * L := by unfold x L; split <;> omega
  have ht : (∏ p ∈ T, p) ≤ 2 ^ (10 * L) := endpoint_cost hx hL hD (by
    intro p h
    obtain ⟨hP', hx⟩ := mem_filter.mp h
    have hh := hp p hP'
    exact ⟨hh.1, by omega, hx⟩)
  by_contra! hnone
  have hcover : P \ T ⊆ A ∪ (E ∪ B) := by
    intro p h
    obtain ⟨hP', hT⟩ := mem_sdiff.mp h
    have hh := hp p hP'
    by_cases he : p ∈ E ∪ B
    · exact mem_union_right _ he
    apply mem_union_left
    have hno := hnone p hP' hh.1 hh.2.2.2 hh.2.2.1
    have hbad : ¬(3 * (n : ℤ) + 2 * a + 7 ≤ 2 * p ∧ (p : ℤ) + 4 ≤ 2 * n + a) :=
      fun h => he (hno h.1 h.2)
    have ht' : ¬(x ≤ p ∧ p < x + L) := fun h => hT (mem_filter.mpr ⟨hP', h⟩)
    have habs : a ≤ (a.natAbs : ℤ) := Int.le_natAbs
    have habs' : -a ≤ (a.natAbs : ℤ) := by
      simpa only [Int.natAbs_neg] using (Int.le_natAbs : -a ≤ ((-a).natAbs : ℤ))
    unfold A x L at *
    split_ifs at * <;> simp only [mem_Ioc] <;> omega
  let U := (P \ T).filter (fun p => p ∈ A ∪ E)
  have hUsub : U ⊆ A ∪ E := fun _ h => (mem_filter.mp h).2
  have hUc : U.card ≤ 8 * n.sqrt :=
    (card_le_card hUsub).trans ((card_union_le A E).trans (by omega))
  have hUwin : U ⊆ window n := fun p h =>
    (mem_filter.mp (hP (mem_sdiff.mp (mem_filter.mp h).1).1)).1
  have hu : (∏ p ∈ U, p) ≤ 2 ^ (n / 1000) := Shift.small_set_bound hn hUwin hUc
  have hVsub : (P \ T) \ U ⊆ B := by
    intro p h
    obtain ⟨hpR, hpU⟩ := mem_sdiff.mp h
    have hh := hcover hpR
    have hnot : p ∉ A ∪ E := fun h => hpU (mem_filter.mpr ⟨hpR, h⟩)
    rcases mem_union.mp hh with ha | hrest
    · exact (hnot (mem_union_left _ ha)).elim
    rcases mem_union.mp hrest with he | hb
    · exact (hnot (mem_union_right _ he)).elim
    · exact hb
  have hv : (∏ p ∈ (P \ T) \ U, p) ≤ 2 ^ e :=
    (prod_le_prod_of_subset_of_one_le' hVsub (fun p hp _ => hBpos p hp)).trans hB
  have hrest : (∏ p ∈ P \ T, p) ≤ 2 ^ (n / 1000 + e) := by
    rw [← prod_inter_mul_prod_sdiff (P \ T) U,
      inter_eq_right.mpr (filter_subset _ _), pow_add]
    exact Nat.mul_le_mul hu hv
  have hupper : (∏ p ∈ P, p) ≤ 2 ^ (10 * L + n / 1000 + e) := by
    rw [← prod_inter_mul_prod_sdiff P T, inter_eq_right.mpr (filter_subset _ _)]
    exact (Nat.mul_le_mul ht hrest).trans_eq (by rw [← pow_add]; congr 1; omega)
  exact hprod.not_ge (hupper.trans (Nat.pow_le_pow_right (by decide) hk))

end TaylorGalois.Primes.HalfHigh

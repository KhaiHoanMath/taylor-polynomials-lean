import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# An isolated large prime in a partition

Small parts carrying large primes cannot share one of those primes when
the small-part gcd event is absent. They also have multiplicity one.
The union of the large primes of the remaining large parts has a finite
cardinality budget, so sufficiently many selected small parts force an
isolated prime. The argument retains all multiplicities in its hypotheses.
-/

noncomputable section
set_option Elab.async false

namespace TaylorGalois.PartitionAnatomy

open Finset
open scoped BigOperators Classical

def SmallGcdControl (ρ : Multiset ℕ) (L R : ℕ) : Prop :=
  ∀ d e, 1 ≤ d → d ≤ L → 1 ≤ e → e ≤ L →
    ({d, e} : Multiset ℕ) ≤ ρ → d.gcd e ≤ R

theorem smallGcdControl_of_not_event {ρ : Multiset ℕ} {L R : ℕ}
    (h : ¬ ∃ d e : ℕ, 1 ≤ d ∧ d ≤ L ∧ 1 ≤ e ∧ e ≤ L ∧
      R < d.gcd e ∧ ({d, e} : Multiset ℕ) ≤ ρ) : SmallGcdControl ρ L R := by
  intro d e hd hdL he heL hle
  by_contra! hc
  exact h ⟨d, e, hd, hdL, he, heL, hc, hle⟩

private theorem pair_le_of_distinct_mem {ρ : Multiset ℕ} {d e : ℕ}
    (hd : d ∈ ρ) (he : e ∈ ρ) (hne : d ≠ e) : ({d, e} : Multiset ℕ) ≤ ρ := by
  exact (Multiset.cons_le_of_notMem (by simpa using hne)).mpr
    ⟨hd, Multiset.singleton_le.mpr he⟩

private theorem pair_self_le_of_count {ρ : Multiset ℕ} {d : ℕ}
    (hd : 2 ≤ ρ.count d) : ({d, d} : Multiset ℕ) ≤ ρ := by
  apply Multiset.le_iff_count.mpr
  intro e
  by_cases he : e = d
  · subst e
    simpa [Multiset.count_cons] using hd
  · simp [he]

theorem count_eq_one_of_large_prime {ρ : Multiset ℕ} {L R d p : ℕ}
    (hpos : ∀ e ∈ ρ, 0 < e) (hgc : SmallGcdControl ρ L R)
    (hd : d ∈ ρ) (hdL : d ≤ L) (hRp : R < p) (hpd : p ∣ d) :
    ρ.count d = 1 := by
  have hdpos := hpos d hd
  have hmem := Multiset.count_pos.mpr hd
  have hple := Nat.le_of_dvd hdpos hpd
  by_contra hcount
  have hpair := pair_self_le_of_count (by omega : 2 ≤ ρ.count d)
  have hh := hgc d d hdpos hdL hdpos hdL hpair
  simp only [Nat.gcd_self] at hh
  omega

theorem eq_of_small_parts_common_large_prime {ρ : Multiset ℕ} {L R d e p : ℕ}
    (hpos : ∀ k ∈ ρ, 0 < k) (hgc : SmallGcdControl ρ L R)
    (hd : d ∈ ρ) (he : e ∈ ρ) (hdL : d ≤ L) (heL : e ≤ L)
    (hRp : R < p) (hpd : p ∣ d) (hpe : p ∣ e) : d = e := by
  by_contra hne
  have hdpos := hpos d hd
  have hepos := hpos e he
  have hg := hgc d e hdpos hdL hepos heL (pair_le_of_distinct_mem hd he hne)
  have hpg : p ≤ d.gcd e := Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left e hdpos) (Nat.dvd_gcd hpd hpe)
  omega

/-- The finite collision-budget form of the isolated-prime selection. -/
theorem exists_isolated_prime_of_budget {ρ : Multiset ℕ} {B L R q K : ℕ}
    (hpos : ∀ d ∈ ρ, 0 < d) (hBL : B ≤ L) (hgc : SmallGcdControl ρ L R)
    (hlarge : (ρ.filter (fun d => L < d)).card ≤ q)
    (hprimes : ∀ d ∈ ρ, L < d →
      (d.primeFactors.filter (fun p => R < p)).card ≤ K)
    (hmany : q * K < (ρ.filter (fun d => d ≤ B ∧
      ∃ p, p.Prime ∧ R < p ∧ p ∣ d)).card) :
    ∃ d p, d ∈ ρ ∧ d ≤ B ∧ p.Prime ∧ R < p ∧ p ∣ d ∧
      ρ.count d = 1 ∧ ∀ e ∈ ρ, p ∣ e → e = d := by
  let V := ρ.filter (fun d => d ≤ B ∧ ∃ p, p.Prime ∧ R < p ∧ p ∣ d)
  let S := V.toFinset
  let A := (ρ.filter (fun d => L < d)).toFinset
  let T := A.biUnion (fun d => d.primeFactors.filter (fun p => R < p))
  have hv (d : ℕ) (hd : d ∈ V) :
      d ∈ ρ ∧ d ≤ B ∧ ∃ p, p.Prime ∧ R < p ∧ p ∣ d :=
    Multiset.mem_filter.mp hd
  have hnodup : V.Nodup := by
    apply Multiset.nodup_iff_count_eq_one.mpr
    intro d hd
    obtain ⟨hdρ, hdB, p, hp, hRp, hpd⟩ := hv d hd
    change (ρ.filter (fun k => k ≤ B ∧ ∃ p, p.Prime ∧ R < p ∧ p ∣ k)).count d = 1
    rw [Multiset.count_filter_of_pos (p := fun k : ℕ => k ≤ B ∧
      ∃ p, p.Prime ∧ R < p ∧ p ∣ k) (a := d) (s := ρ) (show d ≤ B ∧
      ∃ p, p.Prime ∧ R < p ∧ p ∣ d from ⟨hdB, p, hp, hRp, hpd⟩)]
    exact count_eq_one_of_large_prime hpos hgc hdρ (hdB.trans hBL) hRp hpd
  have hScard : q * K < S.card := by
    simpa only [S, Multiset.toFinset_card_of_nodup hnodup] using hmany
  have hAcard : A.card ≤ q := (Multiset.toFinset_card_le _).trans hlarge
  have hTcard : T.card ≤ q * K := by
    calc
      T.card ≤ ∑ d ∈ A, (d.primeFactors.filter (fun p => R < p)).card := card_biUnion_le
      _ ≤ ∑ _d ∈ A, K := by
        apply sum_le_sum
        intro d hd
        have hd' := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hd)
        exact hprimes d hd'.1 hd'.2
      _ = A.card * K := by simp
      _ ≤ q * K := Nat.mul_le_mul_right K hAcard
  have hp (x : S) : ∃ p, p.Prime ∧ R < p ∧ p ∣ x.val :=
    (hv x.val (Multiset.mem_toFinset.mp x.property)).2.2
  choose p hp using hp
  have hinj : Function.Injective p := by
    intro x y heq
    apply Subtype.ext
    have hx := hv x.val (Multiset.mem_toFinset.mp x.property)
    have hy := hv y.val (Multiset.mem_toFinset.mp y.property)
    exact eq_of_small_parts_common_large_prime hpos hgc hx.1 hy.1
      (hx.2.1.trans hBL) (hy.2.1.trans hBL) (hp x).2.1 (hp x).2.2
      (heq ▸ (hp y).2.2)
  have hex : ∃ x : S, p x ∉ T := by
    by_contra! hnone
    have hcard : S.card ≤ T.card := by
      simpa using card_le_card_of_injOn (s := S.attach) p
        (fun x _ => hnone x) (fun x _ y _ he => hinj he)
    omega
  obtain ⟨x, hx⟩ := hex
  have hxd := hv x.val (Multiset.mem_toFinset.mp x.property)
  refine ⟨x.val, p x, hxd.1, hxd.2.1, (hp x).1, (hp x).2.1,
    (hp x).2.2,
    count_eq_one_of_large_prime hpos hgc hxd.1 (hxd.2.1.trans hBL)
      (hp x).2.1 (hp x).2.2, ?_⟩
  intro e he hpe
  by_cases heL : e ≤ L
  · exact (eq_of_small_parts_common_large_prime hpos hgc hxd.1 he
      (hxd.2.1.trans hBL) heL (hp x).2.1 (hp x).2.2 hpe).symm
  · exact False.elim (hx (mem_biUnion.mpr ⟨e,
      Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨he, by omega⟩),
      mem_filter.mpr ⟨(hp x).1.mem_primeFactors hpe (hpos e he).ne', (hp x).2.1⟩⟩))

/-- There are at most three parts strictly larger than one quarter
of the total degree, with multiplicity counted. -/
theorem large_parts_card_le_three {ρ : Multiset ℕ} {n : ℕ} (hs : ρ.sum ≤ n) :
    (ρ.filter (fun d => n / 4 < d)).card ≤ 3 := by
  let V := ρ.filter (fun d => n / 4 < d)
  change V.card ≤ 3
  have hlow : V.card * (n / 4 + 1) ≤ V.sum := by
    simpa using Multiset.card_nsmul_le_sum
      (s := V) (a := n / 4 + 1) (by
        intro d hd
        have := (Multiset.mem_filter.mp hd).2
        omega)
  have hsum : V.sum ≤ n := by
    obtain ⟨W, hW⟩ := Multiset.le_iff_exists_add.mp
      (Multiset.filter_le (fun d => n / 4 < d) ρ)
    dsimp [V]
    rw [hW, Multiset.sum_add] at hs
    omega
  have hrem := Nat.mod_lt n (by decide : 0 < 4)
  have hdiv := Nat.mod_add_div n 4
  by_contra! hc
  have hfour := Nat.mul_le_mul_right (n / 4 + 1) (show 4 ≤ V.card by omega)
  omega

end TaylorGalois.PartitionAnatomy

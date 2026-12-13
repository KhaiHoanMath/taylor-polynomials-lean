import TaylorGalois.HalfBlockLists
import TaylorGalois.HalfBlockPrime

/-! # Kernel verification of whole finite prime lists

The constructors below keep numerical certificates compact: each literal
list has one Boolean verification proof.  Every implication from that
Boolean test to the mathematical prime-data interface is proved here.
-/

namespace TaylorGalois.Primes.HalfBlock

def primeCheck (n s : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < (s+1)^2) &&
    (List.range (s+1)).all (fun m ↦ decide (m < 2 ∨ n % m ≠ 0))

theorem prime_of_check {n s : ℕ} (h : primeCheck n s = true) : n.Prime := by
  obtain ⟨hn, ht⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn, hs⟩ := of_decide_eq_true hn
  exact prime_of_trial n s hn hs ht

def pairCheck (L U lo s ρ r : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  (primeCheck x.1.1 r && primeCheck x.1.2 r) && decide
    ((3*U < 2*x.1.1 ∧ 100*x.1.1+1000 ≤ 199*L ∧
      x.1.1 % 12 = ρ ∧ lo ≤ x.1.1 ∧ x.1.1 < lo+36*s) ∧
     (3*U < 2*x.1.2 ∧ 100*x.1.2+1000 ≤ 199*L ∧
      x.1.2 % 12 = ρ ∧ lo ≤ x.1.2 ∧ x.1.2 < lo+36*s) ∧
     x.1.1+2^x.2.1*3^x.2.2 = x.1.2)

def PairData.ofCheckedList {L U w ρ : ℕ} (s lo r : ℕ)
    (l : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (hs : 0 < s) (hsq : s*s ≤ L) (hc : w+3 ≤ l.length)
    (hsep : (l.map Prod.fst).Pairwise Apart)
    (hv : l.all (pairCheck L U lo s ρ r) = true) : PairData L U w ρ :=
  PairData.ofList s lo (l.map Prod.fst) hs hsq (by simpa using hc) hsep (by
    apply List.forall_iff_forall_mem.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have h := List.all_eq_true.mp hv y hy
    obtain ⟨hpq, hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hpq
    obtain ⟨hpw, hqw, he⟩ := of_decide_eq_true hr
    exact ⟨⟨prime_of_check hp, hpw⟩, ⟨prime_of_check hq, hqw⟩, y.2.1, y.2.2, he⟩)

def shortCheck (L U r p : ℕ) : Bool :=
  primeCheck p r && decide (31*U < 20*p ∧ 4*p ≤ 7*L)

def ShortData.ofCheckedList {L U w : ℕ} (r : ℕ) (l : List ℕ)
    (hn : l.Nodup) (hc : w+4 ≤ l.length)
    (hv : l.all (shortCheck L U r) = true) : ShortData L U w :=
  ShortData.ofList l hn hc (by
    apply List.forall_iff_forall_mem.mpr
    intro p hp
    obtain ⟨hpr, hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hv p hp)
    exact ⟨prime_of_check hpr, of_decide_eq_true hb⟩)

end TaylorGalois.Primes.HalfBlock

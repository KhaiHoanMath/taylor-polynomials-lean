import TaylorGalois.HalfBlockData
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Basic

/-! # Compact list certificates for the middle half-integral prime data -/

namespace TaylorGalois.Primes.HalfBlock

/-- Two pairs have no common endpoint. -/
def Apart (x y : ℕ × ℕ) : Prop :=
  x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2

instance : DecidableRel Apart := fun x y ↦ inferInstanceAs (Decidable
  (x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2))

instance : Std.Symm Apart where
  symm _ _ h := ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

private theorem nodup_of_apart {l : List (ℕ × ℕ)} (h : l.Pairwise Apart) : l.Nodup :=
  h.imp fun {_ _} hxy he ↦ hxy.1 (congrArg Prod.fst he)

/-- A list constructor shares each prime proof instead of copying it
through the elimination tree of a large finite-set membership proof. -/
def PairData.ofList {L U w ρ : ℕ} (s lo : ℕ) (l : List (ℕ × ℕ))
    (hs : 0 < s) (hsq : s*s ≤ L) (hc : w+3 ≤ l.length)
    (hsep : l.Pairwise Apart)
    (hv : l.Forall fun x ↦ InWindow L U lo s ρ x.1 ∧ InWindow L U lo s ρ x.2 ∧
      ∃ e f : ℕ, x.1+2^e*3^f = x.2) : PairData L U w ρ where
  s := s
  lo := lo
  pairs := l.toFinset
  positive := hs
  square := hsq
  count := by simpa only [List.toFinset_card_of_nodup (nodup_of_apart hsep)] using hc
  separated := by
    intro x hx y hy he
    by_contra hne
    have h := hsep.forall (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hne
    rcases he with he | he | he | he
    · exact h.1 he
    · exact h.2.1 he
    · exact h.2.2.1 he
    · exact h.2.2.2 he
  valid := fun x hx ↦ List.forall_iff_forall_mem.mp hv x (List.mem_toFinset.mp hx)

def ShortData.ofList {L U w : ℕ} (l : List ℕ)
    (hn : l.Nodup) (hc : w+4 ≤ l.length)
    (hv : l.Forall fun p ↦ p.Prime ∧ 31*U < 20*p ∧ 4*p ≤ 7*L) : ShortData L U w where
  primes := l.toFinset
  count := by simpa only [List.toFinset_card_of_nodup hn] using hc
  valid := fun p hp ↦ List.forall_iff_forall_mem.mp hv p (List.mem_toFinset.mp hp)

end TaylorGalois.Primes.HalfBlock

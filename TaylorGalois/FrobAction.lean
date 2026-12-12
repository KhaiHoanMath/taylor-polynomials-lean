import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Card

/-!
# Frobenius powers from factorization modulo a prime

A separable split reduction identifies its roots with the labels of
the permutation. Iterating Frobenius detects both powers equal to
the identity and lower bounds on the numbers of fixed points.
-/

namespace TaylorGalois.Central

open Polynomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Algebra (ZMod p) k]
  {α : Type*} [Fintype α] {f : (ZMod p)[X]} {σ : Equiv.Perm α} {r : α → k}

private theorem frob_roots
    (hfac : f.map (algebraMap (ZMod p) k) = ∏ i, (X - C (r i))) :
    (f.map (algebraMap (ZMod p) k)).roots = Finset.univ.val.map r := by
  rw [hfac, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map r), Multiset.map_map]
  rfl

private theorem frob_splits
    (hfac : f.map (algebraMap (ZMod p) k) = ∏ i, (X - C (r i))) :
    (f.map (algebraMap (ZMod p) k)).Splits := by
  rw [hfac]
  exact Splits.prod (fun i _ => Splits.X_sub_C (r i))

/-- Separability rules out repeated labels of roots. -/
theorem frob_labels_injective (hsep : f.Separable)
    (hfac : f.map (algebraMap (ZMod p) k) = ∏ i, (X - C (r i))) :
    Function.Injective r := by
  have hn := nodup_roots (hsep.map (f := algebraMap (ZMod p) k))
  rw [frob_roots hfac] at hn
  exact fun i j hij => Multiset.inj_on_of_nodup_map hn i (by simp) j (by simp) hij

/-- The fixed points of the m-th power are precisely the labels of
roots satisfying the finite-field equation. -/
theorem frob_fixed_iff (hsep : f.Separable)
    (hfac : f.map (algebraMap (ZMod p) k) = ∏ i, (X - C (r i)))
    (hf : ∀ i, r (σ i) = r i ^ p) (m : ℕ) (i : α) :
    (σ ^ m) i = i ↔ (X^(p^m) - X : k[X]).IsRoot (r i) := by
  have he : r ((σ ^ m) i) = r i ^ (p ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' σ, Equiv.Perm.mul_apply, hf, ih, pow_succ p, pow_mul]
  rw [IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero, ← he]
  exact (frob_labels_injective hsep hfac).eq_iff.symm

/-- Detect the powers of a Frobenius permutation equal to the identity
by one divisibility test in the prime-field polynomial ring. -/
theorem frob_pow_eq_one_iff_dvd (hsep : f.Separable)
    (hfac : f.map (algebraMap (ZMod p) k) = ∏ i, (X - C (r i)))
    (hf : ∀ i, r (σ i) = r i ^ p) (m : ℕ) :
    σ ^ m = 1 ↔ f ∣ X^(p^m) - X := by
  have hn := (hsep.map (f := algebraMap (ZMod p) k)).ne_zero
  rw [← map_dvd_map' (algebraMap (ZMod p) k), Polynomial.map_sub, Polynomial.map_pow, map_X]
  constructor
  · intro hσ
    by_cases hz : (X^(p^m) - X : k[X]) = 0
    · rw [hz]
      exact dvd_zero _
    apply (frob_splits hfac).dvd_of_roots_le_roots hn
    apply (Multiset.le_iff_subset (nodup_roots hsep.map)).mpr
    rw [frob_roots hfac]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (mem_roots hz).mpr ((frob_fixed_iff hsep hfac hf m i).mp (by rw [hσ]; rfl))
  · intro hd
    apply Equiv.Perm.ext
    intro i
    apply (frob_fixed_iff hsep hfac hf m i).mpr
    have hx : r i ∈ (f.map (algebraMap (ZMod p) k)).roots := by
      rw [frob_roots hfac]
      exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    exact ((mem_roots hn).mp hx).dvd hd

/-- A common factor of the reduction and the finite-field equation
contributes its full degree to the fixed points of this power. -/
theorem natDegree_le_fixed_frob (hsep : f.Separable)
    (hfac : f.map (algebraMap (ZMod p) k) = ∏ i, (X - C (r i)))
    (hf : ∀ i, r (σ i) = r i ^ p) {m : ℕ} {h : (ZMod p)[X]}
    (hh : h ∣ f) (hd : h ∣ X^(p^m) - X) :
    h.natDegree ≤ {i | (σ ^ m) i = i}.ncard := by
  have hn := (hsep.map (f := algebraMap (ZMod p) k)).ne_zero
  have hh' := Polynomial.map_dvd (algebraMap (ZMod p) k) hh
  have hs := (frob_splits hfac).of_dvd hn hh'
  have hd' := Polynomial.map_dvd (algebraMap (ZMod p) k) hd
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X] at hd'
  have he : (h.rootSet k).ncard = h.natDegree := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree (hsep.of_dvd hh) hs
  rw [← he]
  refine le_trans (Set.ncard_le_ncard (t := r '' {i | (σ ^ m) i = i}) ?_) Set.ncard_image_le
  intro x hx
  have hroot : (h.map (algebraMap (ZMod p) k)).IsRoot x := by
    rw [IsRoot, eval_map_algebraMap]
    exact (mem_rootSet'.mp hx).2
  have hmem := (mem_roots hn).mpr (hroot.dvd hh')
  rw [frob_roots hfac] at hmem
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hmem
  exact ⟨i, (frob_fixed_iff hsep hfac hf m i).mpr (hroot.dvd hd'), rfl⟩

end TaylorGalois.Central

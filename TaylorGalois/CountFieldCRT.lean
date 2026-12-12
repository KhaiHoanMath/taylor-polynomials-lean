import TaylorGalois.CountFieldPeriod
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Chinese remaindering for the rational leading coefficient

We count solutions in the residue ring itself. The multiplicativity
and unit-scaling arguments will be applied separately at odd and even
prime powers.
-/

open Finset
open scoped Classical
noncomputable section
namespace TaylorGalois.Binomial.CountField

variable {m n d t : ℕ} {a z : ℤ}

/-- Number of solutions of `d*x² = z` modulo `m`. -/
def num (m d : ℕ) (z : ℤ) : ℕ := Nat.card {x : ZMod m // (d:ZMod m)*x^2 = z}

theorem num_eq_card [NeZero m] (d : ℕ) (z : ℤ) :
    num m d z = ((univ : Finset (ZMod m)).filter (fun x => (d:ZMod m)*x^2 = z)).card := by
  rw [num, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem num_congr {z w : ℤ} (h : (z:ZMod m) = w) (d : ℕ) :
    num m d z = num m d w := by rw [num,num,h]

theorem num_mul (h : m.Coprime n) (d : ℕ) (z : ℤ) :
    num (m*n) d z = num m d z * num n d z := by
  let e := ZMod.chineseRemainder h
  unfold num
  rw [← Nat.card_prod]
  refine Nat.card_congr ((e.toEquiv.subtypeEquiv ?_).trans Equiv.subtypeProdEquivProd)
  intro x
  change ((d:ZMod (m*n))*x^2 = z) ↔
    (d:ZMod m)*(e x).1^2 = z ∧ (d:ZMod n)*(e x).2^2 = z
  rw [← e.injective.eq_iff,map_mul,map_natCast,map_pow,map_intCast,Prod.ext_iff]
  simp

theorem num_unit (hd : d.Coprime m) (ht : t.Coprime m) (z : ℤ) :
    num m d ((d:ℤ)*t^2*z) = num m 1 z := by
  let u := ZMod.unitOfCoprime t ht
  have hu : IsUnit ((d:ZMod m)*(t:ZMod m)^2) :=
    (ZMod.unitOfCoprime d hd).isUnit.mul (u.isUnit.pow _)
  symm
  refine Nat.card_congr ((Units.mulLeft u).subtypeEquiv ?_)
  intro x
  change ((↑(1:ℕ):ZMod m)*x^2 = z) ↔
    (d:ZMod m)*((t:ZMod m)*x)^2 = (↑((d:ℤ)*t^2*z):ZMod m)
  push_cast
  rw [one_mul, mul_pow, ← mul_assoc]
  exact ⟨fun h => by rw [h], hu.mul_left_cancel⟩

theorem num_one (d : ℕ) (z : ℤ) : num 1 d z = 1 := by
  rw [num_eq_card]
  rw [filter_true_of_mem (fun _ _ => Subsingleton.elim _ _),card_univ,ZMod.card]

theorem num_eq_zero [NeZero m] :
    num m d z = 0 ↔ ∀ x : ZMod m, (d:ZMod m)*x^2 ≠ z := by
  rw [num_eq_card, card_eq_zero]
  simp [Finset.ext_iff]

theorem count_congruence_eq_num {b : ℕ} (hb : 0 < b) (a : ℤ) (k : ℕ × ℕ) :
    count (congruence a b k) (4*b) = num (4*b) k.2 (a+b*((2*k.1:ℕ):ℤ)) := by
  let m := 4*b
  have hm : 0 < m := by unfold m; positivity
  have : NeZero (4*b) := ⟨hm.ne'⟩
  have hc (v : ℕ) : congruence a b k v ↔
      (k.2:ZMod m)*(v:ZMod m)^2 = ↑(a+b*((2*k.1:ℕ):ℤ)) := by
    rw [congruence, ← show (m:ℤ) = 4*(b:ℤ) by unfold m; push_cast; rfl,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero]
  rw [num_eq_card]
  unfold count
  apply card_bij (fun (v:ℕ) _ => (v:ZMod m))
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _, (hc v).mp (mem_filter.mp hv).2⟩
  · intro v hv w hw h
    have hv' : 1 ≤ v ∧ v ≤ m := mem_Icc.mp (mem_filter.mp hv).1
    have hw' : 1 ≤ w ∧ w ≤ m := mem_Icc.mp (mem_filter.mp hw).1
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rcases hv'.2.eq_or_lt with h1|h1 <;> rcases hw'.2.eq_or_lt with h2|h2
    · omega
    · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at h
      omega
    · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt h1] at h
      omega
    · rwa [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at h
  · intro x hx
    obtain ⟨v,hv,h⟩ : ∃ v : ℕ, (1 ≤ v ∧ v ≤ m) ∧ (v:ZMod m) = x := by
      by_cases h : x.val = 0
      · refine ⟨m,⟨hm,le_rfl⟩,?_⟩
        have h' := ZMod.natCast_zmod_val x
        rw [h,Nat.cast_zero] at h'
        exact (ZMod.natCast_self m).trans h'
      · exact ⟨x.val,⟨Nat.pos_of_ne_zero h,(ZMod.val_lt x).le⟩,ZMod.natCast_zmod_val x⟩
    refine ⟨v, mem_filter.mpr ⟨mem_Icc.mpr hv, (hc v).mpr ?_⟩, h⟩
    rw [h]
    exact (mem_filter.mp hx).2

end TaylorGalois.Binomial.CountField

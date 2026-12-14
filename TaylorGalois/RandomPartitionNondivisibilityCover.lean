import TaylorGalois.RandomBonferroni
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# A finite cover for failure of many nondivisible parts

The counts retain multiplicity. A divisor larger than the gcd threshold
can divide at most one occurrence in the selected interval, unless the
large-gcd event occurs. Thus only finitely many smaller divisors need a
probabilistic union bound.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Finset
open scoped BigOperators Classical

def intervalPartCount (rho : Multiset ℕ) (a m : ℕ) : ℕ :=
  (rho.filter (fun k => k ≤ m ∧ a ≤ k)).card

def nondividingPartCount (rho : Multiset ℕ) (a m r : ℕ) : ℕ :=
  ((rho.filter (fun k => k ≤ m ∧ a ≤ k)).filter (fun k => ¬r ∣ k)).card

theorem nondividingPartCount_eq (rho : Multiset ℕ) (a m r : ℕ) :
    nondividingPartCount rho a m r =
      (rho.filter (fun k => k ≤ m ∧ (a ≤ k ∧ ¬r ∣ k))).card := by
  simp only [nondividingPartCount, Multiset.filter_filter]
  congr 1
  apply Multiset.filter_congr
  intro k _
  tauto

private theorem exists_pair_of_card {s : Multiset ℕ} (h : 2 ≤ s.card) :
    ∃ k l : ℕ, ({k,l} : Multiset ℕ) ≤ s := by
  obtain ⟨k,hk⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s.card)
  have he : 0 < (s.erase k).card := by
    rw [Multiset.card_erase_of_mem hk, Nat.pred_eq_sub_one]
    omega
  obtain ⟨l,hl⟩ := Multiset.card_pos_iff_exists_mem.mp he
  refine ⟨k,l,?_⟩
  have hh := Multiset.cons_le_cons k (Multiset.singleton_le.mpr hl)
  simpa only [Multiset.insert_eq_cons, Multiset.cons_erase hk] using hh

theorem large_gcd_of_many_divisible_parts {rho : Multiset ℕ} {a m R r : ℕ}
    (ha : 1 ≤ a) (hr : R < r) {T : ℝ}
    (hsmall : (nondividingPartCount rho a m r : ℝ) ≤ T)
    (hmany : T+1 < (intervalPartCount rho a m : ℝ)) :
    ∃ k l : ℕ, 1 ≤ k ∧ k ≤ m ∧ 1 ≤ l ∧ l ≤ m ∧
      R < k.gcd l ∧ ({k,l} : Multiset ℕ) ≤ rho := by
  let S := rho.filter (fun k => k ≤ m ∧ a ≤ k)
  let V := S.filter (fun k => r ∣ k)
  have hsplit : V.card + nondividingPartCount rho a m r = intervalPartCount rho a m := by
    have he := congrArg Multiset.card (Multiset.filter_add_not (fun k => r ∣ k) S)
    simpa only [V, S, nondividingPartCount, intervalPartCount, Multiset.card_add] using he
  have hV : 2 ≤ V.card := by
    have hs : (V.card : ℝ) + nondividingPartCount rho a m r = intervalPartCount rho a m :=
      by exact_mod_cast hsplit
    have hgt : (1 : ℝ) < V.card := by linarith only [hs,hsmall,hmany]
    exact_mod_cast hgt
  obtain ⟨k,l,hkl⟩ := exists_pair_of_card hV
  have hkm : k ∈ V := Multiset.mem_of_le hkl (by simp)
  have hlm : l ∈ V := Multiset.mem_of_le hkl (by simp)
  obtain ⟨hkS,hkr⟩ := Multiset.mem_filter.mp hkm
  obtain ⟨hlS,hlr⟩ := Multiset.mem_filter.mp hlm
  obtain ⟨_,hkm,hak⟩ := Multiset.mem_filter.mp hkS
  obtain ⟨_,hlm,hal⟩ := Multiset.mem_filter.mp hlS
  have hrg : r ≤ k.gcd l := Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left l (by omega)) (Nat.dvd_gcd hkr hlr)
  exact ⟨k,l,ha.trans hak,hkm,ha.trans hal,hlm,hr.trans_le hrg,
    hkl.trans ((Multiset.filter_le _ _).trans (Multiset.filter_le _ _))⟩

private theorem eventMass_or_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (P Q : Ω → Prop) :
    eventMass w (fun x => P x ∨ Q x) ≤ eventMass w P + eventMass w Q := by
  unfold eventMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq,hw x]

private theorem eventMass_exists_mem_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (s : Finset ℕ) (P : ℕ → Ω → Prop) :
    eventMass w (fun x => ∃ r ∈ s, P r x) ≤ ∑ r ∈ s, eventMass w (P r) := by
  unfold eventMass
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases hx : ∃ r ∈ s, P r x
  · obtain ⟨r,hr,hP⟩ := hx
    rw [if_pos ⟨r,hr,hP⟩]
    calc
      _ = (if P r x then w x else 0) := by rw [if_pos hP]
      _ ≤ ∑ j ∈ s, if P j x then w x else 0 := by
        apply single_le_sum _ hr
        intro j _
        split <;> simp_all
  · rw [if_neg hx]
    exact sum_nonneg (fun j _ => by split <;> simp_all)

/-- An explicit finite cover of the failure event, valid for every
nonnegative finite law and every real count threshold. -/
theorem partition_nondivisibility_mass_le {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (rho : Ω → Multiset ℕ)
    {a m R : ℕ} (ha : 1 ≤ a) (T : ℝ) :
    eventMass w (fun x => ∃ r : ℕ, 2 ≤ r ∧
      (nondividingPartCount (rho x) a m r : ℝ) ≤ T) ≤
      eventMass w (fun x => ∃ k l : ℕ, 1 ≤ k ∧ k ≤ m ∧ 1 ≤ l ∧ l ≤ m ∧
        R < k.gcd l ∧ ({k,l} : Multiset ℕ) ≤ rho x) +
      eventMass w (fun x => (intervalPartCount (rho x) a m : ℝ) ≤ T+1) +
      ∑ r ∈ Icc 2 R, eventMass w
        (fun x => (nondividingPartCount (rho x) a m r : ℝ) ≤ T) := by
  let G := fun x => ∃ k l : ℕ, 1 ≤ k ∧ k ≤ m ∧ 1 ≤ l ∧ l ≤ m ∧
    R < k.gcd l ∧ ({k,l} : Multiset ℕ) ≤ rho x
  let B := fun x => (intervalPartCount (rho x) a m : ℝ) ≤ T+1
  let E := fun x => ∃ r ∈ Icc 2 R,
    (nondividingPartCount (rho x) a m r : ℝ) ≤ T
  have hcover : eventMass w (fun x => ∃ r : ℕ, 2 ≤ r ∧
      (nondividingPartCount (rho x) a m r : ℝ) ≤ T) ≤
      eventMass w (fun x => G x ∨ B x ∨ E x) := by
    apply eventMass_mono hw
    rintro x ⟨r,hr,hcount⟩
    by_cases hB : B x
    · exact Or.inr (Or.inl hB)
    by_cases hR : r ≤ R
    · exact Or.inr (Or.inr ⟨r,mem_Icc.mpr ⟨hr,hR⟩,hcount⟩)
    exact Or.inl (large_gcd_of_many_divisible_parts ha (by omega) hcount (lt_of_not_ge hB))
  have hE := eventMass_exists_mem_le hw (Icc 2 R)
    (fun r x => (nondividingPartCount (rho x) a m r : ℝ) ≤ T)
  calc
    _ ≤ eventMass w G + eventMass w (fun x => B x ∨ E x) :=
      hcover.trans (eventMass_or_le hw G (fun x => B x ∨ E x))
    _ ≤ eventMass w G + (eventMass w B + eventMass w E) :=
      add_le_add le_rfl (eventMass_or_le hw B E)
    _ ≤ _ := by linarith only [hE]

end TaylorGalois.RandomPolynomial

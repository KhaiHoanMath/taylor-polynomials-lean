import TaylorGalois.PrescribeBaseChange
import TaylorGalois.FrequencyTransfer
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Prescribed frequency triples over every number field

Use the actual permutation images on the roots. An alternating group
of degree at least three is neither a symmetric group nor a point
stabilizer. Each base change can alter only finitely many section groups.
-/

noncomputable section
namespace TaylorGalois.Prescription
open Polynomial Equiv Filter Topology Specialization

section Groups
variable {X : Type} [Fintype X] [DecidableEq X]

theorem fixed_ne_top (hx : 1 < Fintype.card X) (x : X) :
    MulAction.stabilizer (Perm X) x ≠ ⊤ := by
  obtain ⟨y,hy⟩ := Fintype.exists_ne_of_one_lt_card hx x
  intro he
  have hm : swap x y ∈ MulAction.stabilizer (Perm X) x := by rw [he];trivial
  exact hy ((swap_apply_left x y).symm.trans (MulAction.mem_stabilizer_iff.mp hm))

theorem fixed_ne_alt (hx : 2 < Fintype.card X) (x : X) :
    MulAction.stabilizer (Perm X) x ≠ alternatingGroup X := by
  have hc : 1 < Fintype.card {y : X // y ≠ x} := by
    rw [Fintype.card_subtype_compl (fun y => y = x)]
    simp
    omega
  let : Nontrivial {y : X // y ≠ x} := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨y,z,hyz⟩ := exists_pair_ne {y : X // y ≠ x}
  have hm : swap y.val z.val ∈ MulAction.stabilizer (Perm X) x :=
    MulAction.mem_stabilizer_iff.mpr (swap_apply_of_ne_of_ne (Ne.symm y.property) (Ne.symm z.property))
  intro he
  rw [he,Perm.mem_alternatingGroup,Perm.sign_swap (Subtype.val_injective.ne hyz)] at hm
  exact (by decide : (-1:ℤˣ) ≠ 1) hm

theorem top_ne_alt (hx : 1 < Fintype.card X) :
    (⊤ : Subgroup (Perm X)) ≠ alternatingGroup X := by
  let : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp hx
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  intro he
  have hm : swap x y ∈ alternatingGroup X := by rw [← he];trivial
  rw [Perm.mem_alternatingGroup,Perm.sign_swap hxy] at hm
  exact (by decide : (-1:ℤˣ) ≠ 1) hm

end Groups

variable {a : ℕ → ℚ} {B : Set ℕ} {ε : ℕ → ℝ}

def symmetricAt (a : ℕ → ℚ) (F : IntermediateField ℚ Qbar) :=
  {n | (trunc a n).Separable ∧ groupOver F (trunc a n) = ⊤}

def alternatingAt (a : ℕ → ℚ) (F : IntermediateField ℚ Qbar) :=
  {n | (trunc a n).Separable ∧
    groupOver F (trunc a n) = alternatingGroup ((trunc a n).rootSet Qbar)}

def otherAt (a : ℕ → ℚ) (F : IntermediateField ℚ Qbar) :=
  (symmetricAt a F ∪ alternatingAt a F)ᶜ

def frequencies (a : ℕ → ℚ) (F : IntermediateField ℚ Qbar) :=
  Frequency.triple (symmetricAt a F) (alternatingAt a F) (otherAt a F)

theorem GaloisRealization.prescribed (h : GaloisRealization B ε a)
    (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F] :
    Frequency.Prescribed B (symmetricAt a F) (alternatingAt a F) (otherAt a F) := by
  unfold Frequency.Prescribed
  filter_upwards [h.eventually_same F,eventually_ge_atTop 3] with n he hn
  have hs : (trunc a n).Separable := by
    rw [← separable_map (algebraMap ℚ ℝ)]
    exact (h.finite_roots 0 n).2.2.1
  have hc : 2 < Fintype.card ((trunc a n).rootSet Qbar) := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,trunc,h.root_count]
    exact hn
  by_cases hB : n ∈ B
  · rw [h.ordinary n (by omega) (.inr hB)] at he
    have hne := top_ne_alt (lt_trans (by decide : 1 < 2) hc)
    simp [symmetricAt,alternatingAt,otherAt,hs,hB,he,hne]
  obtain ⟨_,_,x,_,_,_,_,_,_,hx⟩ := h.pointed n hn hB
  rw [hx] at he
  have ht := fixed_ne_top (lt_trans (by decide : 1 < 2) hc) x
  have ha := fixed_ne_alt hc x
  simp [symmetricAt,alternatingAt,otherAt,hs,hB,he,ht,ha]

theorem GaloisRealization.frequency_limit (h : GaloisRealization B ε a)
    (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F] {t : ℝ}
    (ht : Tendsto (Frequency.freq B) atTop (𝓝 t)) :
    Tendsto (frequencies a F) atTop (𝓝 (t,0,1-t)) :=
  (h.prescribed F).tendsto ht

/-- Every prescribed interval of limit points is attained simultaneously
over all number fields, with all of Theorem A's other conclusions. -/
theorem frequency_interval (hε : ∀ n, 2 ≤ n → 0 < ε n)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    ∃ (B : Set ℕ) (a : ℕ → ℚ), B ⊆ Set.Ici 3 ∧ GaloisRealization B ε a ∧
      ∀ (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F] (z : ℝ × ℝ × ℝ),
      MapClusterPt z atTop (frequencies a F) ↔ ∃ t ∈ Set.Icc α β, z = (t,0,1-t) := by
  obtain ⟨B,hB,hc⟩ := Frequency.exists_triple_cluster hα hαβ hβ
  obtain ⟨a,ha⟩ := theorem_A B hε
  exact ⟨B,a,hB,ha,fun F _ => hc _ _ _ (ha.prescribed F)⟩

end TaylorGalois.Prescription

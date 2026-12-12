import TaylorGalois.CatFrobMain
import TaylorGalois.InertiaAll
import TaylorGalois.SieveMain
import TaylorGalois.PrescribeMain

/-!
# Permutation images on exactly n letters

Relabel the actual roots in Theorems A–E by Fin n. This makes the
degree and the absence of repeated roots explicit in each conclusion.
-/

noncomputable section

namespace TaylorGalois.Letters
open Polynomial Equiv Central PrimeSupply
open scoped Classical

variable {F : Type*} [Field F] {f : F[X]} {n : ℕ}

def relabel {α : Type*} (e : α ≃ Fin n) (G : Subgroup (Perm α)) :=
  G.map (e.permCongrHom : Perm α →* Perm (Fin n))

theorem relabel_top {α : Type*} (e : α ≃ Fin n) :
    relabel e ⊤ = ⊤ :=
  Subgroup.map_top_of_surjective _ e.permCongrHom.surjective

theorem relabel_alt {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ Fin n) :
    relabel e (alternatingGroup α) = alternatingGroup (Fin n) := by
  simp [relabel,Subgroup.ext_iff,Subgroup.map_equiv_eq_comap_symm]

theorem relabel_fixed {α : Type*} (e : α ≃ Fin n) (x : α) :
    relabel e (MulAction.stabilizer (Perm α) x) =
      MulAction.stabilizer (Perm (Fin n)) (e x) := by
  ext g
  rw [relabel,Subgroup.map_equiv_eq_comap_symm,Subgroup.mem_comap,
    MulAction.mem_stabilizer_iff,MulAction.mem_stabilizer_iff]
  change e.symm (g (e x)) = x ↔ g (e x) = e x
  exact e.symm_apply_eq

def numbering (hs : f.Separable) (hd : f.natDegree = n) :
    f.rootSet f.SplittingField ≃ Fin n :=
  Fintype.equivFinOfCardEq ((card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd)

section Prescription
open Prescription Prescription.Specialization

/-- The pointed case fixes one letter and freely permutes all the rest. -/
theorem prescription {a : ℕ → ℚ} {B : Set ℕ} {ε : ℕ → ℝ} (h : GaloisRealization B ε a)
    {r : ℕ} (hn : 2 ≤ n) :
    let p := segment a r n
    ∃ e : p.rootSet Qbar ≃ Fin n,
      let G := relabel e (Gal.galActionHom p Qbar).range
      ((0 < r ∨ n = 2 ∨ n ∈ B) → G = ⊤) ∧
      (r = 0 → 3 ≤ n → n ∉ B → ∃ i : Fin n, G = MulAction.stabilizer (Perm (Fin n)) i) := by
  have hc := h.root_count r n
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at hc
  refine ⟨Fintype.equivFinOfCardEq hc,?_,?_⟩
  · intro ho
    have hg : (Gal.galActionHom (segment a r n) Qbar).range = ⊤ := by
      rcases r with _|r
      · exact h.ordinary n hn (ho.resolve_left (by omega))
      exact h.proper_symmetric _ _ (by omega) hn
    rw [hg,relabel_top]
  · rintro rfl hn' hb
    obtain ⟨_,_,x,_,_,_,_,_,_,hx⟩ := h.pointed n hn' hb
    unfold trunc at hx
    rw [hx]
    exact ⟨_,relabel_fixed _ x⟩

end Prescription

variable (K : Type*) [Field K] [NumberField K] {a : ℤ} {b : ℕ}

theorem reciprocal {C : ℝ} (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C)
    {u : ℕ → ℕ → ℚ} (hu : Reciprocal.Admissible C u) (hn : threshold K a b C ≤ n) :
    let p := Reciprocal.sectionRow K a b u n
    ∃ e : p.rootSet p.SplittingField ≃ Fin n,
      alternatingGroup (Fin n) ≤ relabel e (image p) ∧ (Odd n → relabel e (image p) = ⊤) := by
  obtain ⟨hi,ha,ho⟩ := Reciprocal.classification K h hb hC u hu n hn
  have hl := (threshold_spec K hb hC hn).1
  obtain ⟨_,_,_,_,_,w,_⟩ := (indices_all h hb hl).short
  have hd : (Reciprocal.sectionRow K a b u n).natDegree = n := by
    rw [Reciprocal.sectionRow,natDegree_map,w.degree (hu n (by unfold bound at hl; omega)).1]
  let e := numbering hi.separable hd
  refine ⟨e,?_,fun hodd => ?_⟩
  · rw [← relabel_alt e]
    exact Subgroup.map_mono ha
  rw [ho hodd,relabel_top]

private theorem cases_on_letters (hs : f.Separable) (hd : f.natDegree = n)
    (P : Prop) [Decidable P] (hA : P → image f = alt f) (hS : ¬P → image f = ⊤) :
    ∃ e : f.rootSet f.SplittingField ≃ Fin n,
      relabel e (image f) = if P then alternatingGroup (Fin n) else ⊤ := by
  refine ⟨numbering hs hd,?_⟩
  split
  · rw [hA ‹_›]
    exact relabel_alt _
  · rw [hS ‹_›,relabel_top]

theorem binomial (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : threshold K a b 0 ≤ n) :
    let p := Binomial.B ((a:K)/b) n
    ∃ e : p.rootSet p.SplittingField ≃ Fin n,
      relabel e (image p) =
        if Even n ∧ IsSquare ((-1:K)^(n/2) * a * (a + b*(n:K))) then alternatingGroup (Fin n)
        else ⊤ := by
  obtain ⟨hi,ha,hs⟩ := Binomial.group_at_threshold K h hb hn
  have hd := Binomial.natDegree_B (Binomial.admissible_rat K (by omega) (nonintegral h hb)) n
  refine cases_on_letters hi.separable hd _ ?_ ?_
  · exact ha.mpr
  · exact hs.mpr

theorem central_rat (hn : 1 ≤ n) :
    let p := Binomial.central ℚ n
    ∃ e : p.rootSet p.SplittingField ≃ Fin n,
      relabel e (image p) =
        if ∃ r : ℕ, 1 ≤ r ∧ n = 2*r*(r+1) then alternatingGroup (Fin n) else ⊤ := by
  obtain ⟨ha,hs⟩ := exact_all hn
  exact cases_on_letters (Binomial.separable_central ℚ n)
    (Binomial.natDegree_central ℚ n) (Exceptional n) ha hs

theorem central_field (hn : ramificationBound K ≤ n) :
    let p := Binomial.central K n
    ∃ e : p.rootSet p.SplittingField ≃ Fin n,
      relabel e (image p) =
        if Even n ∧ IsSquare ((-1:K)^(n/2) * (2*(n:K) + 1)) then alternatingGroup (Fin n)
        else ⊤ := by
  obtain ⟨ha,hs⟩ := field_of_ramificationBound K hn
  refine cases_on_letters (Binomial.separable_central K n) (Binomial.natDegree_central K n) _ ?_ ?_
  · exact ha
  · exact hs

theorem catalan_field (hn : ramificationBound K ≤ n) :
    let p := Catalan.P K n
    ∃ e : p.rootSet p.SplittingField ≃ Fin n, relabel e (image p) = ⊤ :=
  ⟨numbering (Catalan.separable_P_field K ((ramificationBound_spec K).1.trans hn))
    (Catalan.natDegree_P_field K n),by rw [Catalan.symmetric_P_field K hn,relabel_top]⟩

theorem catalan_rat (hn : 1 ≤ n) :
    let p := Catalan.P ℚ n
    ∃ e : p.rootSet p.SplittingField ≃ Fin n, relabel e (image p) = ⊤ :=
  ⟨numbering (Catalan.separable_P_field ℚ hn) (Catalan.natDegree_P n),
    by rw [Catalan.symmetric_P hn]; exact relabel_top _⟩

end TaylorGalois.Letters
end

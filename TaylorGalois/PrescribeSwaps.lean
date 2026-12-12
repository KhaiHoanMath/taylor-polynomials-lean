import TaylorGalois.PrescribeAction

/-!
# Independent transpositions by specialization

The labels are divided into rows, each of constant weight. A positive
weight means the roots separate under scaling. At weight zero the
criterion allows old, fixed coordinates. The conclusion gives each
transposition in a positive-weight row while fixing *all* other labels.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset Equiv

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ρ] {r : ι → ρ}
  {J : Finset (ι × ι)} {a b : ι}

def pairs (r : ι → ρ) : Finset (ι × ι) :=
  univ.filter fun i => r i.1 = r i.2 ∧ i.1 ≠ i.2

def ordered (r : ι → ρ) (J : Finset (ι × ι)) : Prop :=
  oriented J ∧ ∀ i j, r i = r j ∧ i ≠ j ↔ (i,j) ∈ J ∨ (j,i) ∈ J

omit [Fintype ι] [DecidableEq ρ] [DecidableEq ι] in
theorem ordered.mem (h : ordered r J) {e : ι × ι} (he : e ∈ J) :
    r e.1 = r e.2 ∧ e.1 ≠ e.2 := (h.2 _ _).mpr (Or.inl he)

omit [Fintype ι] [DecidableEq ρ] [DecidableEq ι] in
theorem ordered.respects (h : ordered r J) {σ : Perm ι} (hσ : ∀ i, r (σ i) = r i) :
    respects J σ := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := h.mem hi
  exact (h.2 _ _).mp ⟨by rw [hσ,hσ,h₁],σ.injective.ne h₂⟩

theorem ordered.product (h : ordered r J) (x : ι → ℕ → ℂ) (k : ℕ) :
    (∏ e ∈ pairs r, (x e.1 k - x e.2 k)) = (-1:ℂ)^J.card * vand J x k ^ 2 := by
  let S := J.image Prod.swap
  have he : pairs r = J ∪ S := by
    ext ⟨i,j⟩
    simp only [pairs,mem_filter,mem_univ,true_and,mem_union,h.2]
    have hs : (i,j) ∈ S ↔ (j,i) ∈ J := by
      unfold S
      rw [mem_image]
      constructor
      · rintro ⟨⟨a,b⟩,ha,e⟩
        cases e
        exact ha
      · exact fun hj => ⟨(j,i),hj,rfl⟩
    rw [hs]
  have hd : Disjoint J S := by
    rw [disjoint_left]
    intro i hi h'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
    exact h.1 _ ha hi
  rw [he,prod_union hd]
  unfold S
  rw [prod_image (by exact Prod.swap_injective.injOn)]
  have hh : (∏ a ∈ J, (x a.swap.1 k - x a.swap.2 k)) = (-1:ℂ)^J.card * vand J x k := by
    simp only [Prod.fst_swap,Prod.snd_swap,← prod_const,vand,← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  rw [hh]
  unfold vand
  ring

omit [DecidableEq ι] in
private theorem upward {u : ι → ℕ} {σ : Perm ι} (h : ∀ i, u (σ i) ≤ u i) (i : ι) :
    u (σ i) = u i := by
  by_contra hn
  have he : ∑ j, u (σ j) < ∑ j, u j :=
    sum_lt_sum (fun j _ => h j) ⟨i,mem_univ _,lt_of_le_of_ne (h i) hn⟩
  exact he.ne (Equiv.sum_comp σ u)

theorem orient_for_swap (hr : r a = r b) (hn : a ≠ b) :
    ∃ J : Finset (ι × ι), ordered r J ∧ (a,b) ∈ J ∧
      ∀ σ : Perm ι, (∀ i, r (σ i) = r i) → σ ≠ 1 → σ ≠ swap a b →
        ∃ e ∈ J.erase (a,b), σ e.1 = e.2 := by
  classical
  let f := Fintype.equivFin ι
  let u : ι → ℕ := fun i => (f (if i = b then a else i)).val
  have ht (i j : ι) (h : u i = u j) : i = j ∨ (i = a ∧ j = b) ∨ (j = a ∧ i = b) := by
    have h' := f.injective (Fin.ext h)
    split at h' <;> split at h' <;> grind
  have hu : u a = u b := by simp [u,hn]
  let J := (univ : Finset (ι × ι)).filter
    fun e => r e.1 = r e.2 ∧ (u e.1 < u e.2 ∨ (e.1 = a ∧ e.2 = b))
  have hJ (i j : ι) : (i,j) ∈ J ↔ r i = r j ∧ (u i < u j ∨ (i = a ∧ j = b)) := by
    simp [J]
  have hj : ordered r J := by
    constructor
    · rintro ⟨i,j⟩ hij
      change (j,i) ∉ J
      rw [hJ] at hij ⊢
      grind
    · intro i j
      rw [hJ,hJ]
      have := ht i j
      grind
  refine ⟨J,hj,(hJ a b).mpr ⟨hr,Or.inr ⟨rfl,rfl⟩⟩,?_⟩
  intro σ hσ h₁ h₂
  by_contra h
  have hl (i : ι) : u (σ i) ≤ u i := by
    by_contra! hh
    have hne : (i,σ i) ≠ (a,b) := by
      intro e
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj e
      rw [he₂,he₁] at hh
      exact hh.ne hu
    exact h ⟨(i,σ i),mem_erase.mpr ⟨hne,(hJ _ _).mpr ⟨(hσ i).symm,Or.inl hh⟩⟩,rfl⟩
  have he (i : ι) := ht (σ i) i (upward hl i)
  have hne := σ.injective.ne hn
  by_cases hₐ : σ a = a
  · apply h₁
    ext i
    change σ i = i
    have := he i
    have := he b
    grind
  · apply h₂
    ext i
    have h := he i
    have h' := he b
    rw [Equiv.swap_apply_def]
    grind

end TaylorGalois.Prescription.Specialization

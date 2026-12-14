import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.Perm.Support

/-!
# Orbital graphs and pair distinguishers

These are the concrete group-action objects used in the elementary
primitive-group support argument. No coherent-configuration bound is
assumed. Two ordered pairs have the same color precisely when an actual
group element sends one to the other.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PrimitiveOrbital
open Finset MulAction SimpleGraph
open scoped Classical Pointwise

variable {G α : Type*} [Group G] [MulAction G α]

def PairOrbit (G : Type*) [Group G] [MulAction G α] (a b x y : α) : Prop :=
  ∃ g : G, g • a = x ∧ g • b = y

theorem pairOrbit_refl (a b : α) : PairOrbit G a b a b := ⟨1, by simp⟩

theorem PairOrbit.symm {a b x y : α} (h : PairOrbit G a b x y) :
    PairOrbit G x y a b := by
  obtain ⟨g, rfl, rfl⟩ := h
  exact ⟨g⁻¹, by simp⟩

theorem PairOrbit.trans {a b x y u v : α} (h : PairOrbit G a b x y)
    (h' : PairOrbit G x y u v) : PairOrbit G a b u v := by
  obtain ⟨g, rfl, rfl⟩ := h
  obtain ⟨h, rfl, rfl⟩ := h'
  exact ⟨h*g, by simp [mul_smul]⟩

theorem pairOrbit_smul (g : G) (a b x y : α) :
    PairOrbit G (g • a) (g • b) (g • x) (g • y) ↔ PairOrbit G a b x y := by
  constructor
  · intro h
    exact (PairOrbit.trans ⟨g, rfl, rfl⟩ h).trans ⟨g⁻¹, by simp⟩
  · intro h
    exact (PairOrbit.trans ⟨g⁻¹, by simp⟩ h).trans ⟨g, rfl, rfl⟩

theorem pairOrbit_smul_right (g : G) (a b x y : α) :
    PairOrbit G a b (g • x) (g • y) ↔ PairOrbit G a b x y := by
  constructor
  · intro h
    exact h.trans ⟨g⁻¹, by simp⟩
  · intro h
    exact h.trans ⟨g, rfl, rfl⟩

def orbitalGraph (G : Type*) [Group G] [MulAction G α] (a b : α) : SimpleGraph α where
  Adj x y := x ≠ y ∧ (PairOrbit G a b x y ∨ PairOrbit G a b y x)
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem orbitalGraph_smul (a b : α) (g : G) (x y : α) :
    (orbitalGraph G a b).Adj (g • x) (g • y) ↔ (orbitalGraph G a b).Adj x y := by
  simp only [orbitalGraph, ne_eq, smul_left_cancel_iff,
    pairOrbit_smul_right]

def orbitalAut (a b : α) (g : G) : orbitalGraph G a b ≃g orbitalGraph G a b where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := fun {x y} => orbitalGraph_smul a b g x y

theorem orbitalGraph_adj (a b : α) (hab : a ≠ b) : (orbitalGraph G a b).Adj a b :=
  ⟨hab, Or.inl (pairOrbit_refl a b)⟩

def distinguishers [Fintype α] (G : Type*) [Group G] [MulAction G α] (x y : α) : Finset α :=
  univ.filter fun z => ¬ PairOrbit G x z y z

theorem mem_distinguishers [Fintype α] {x y z : α} :
    z ∈ distinguishers G x y ↔ ¬ PairOrbit G x z y z := by
  simp [distinguishers]

theorem distinguishers_self [Fintype α] (x : α) : distinguishers G x x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact (mem_distinguishers.mp hz) (pairOrbit_refl x z)

theorem distinguishers_symm [Fintype α] (x y : α) :
    distinguishers G x y = distinguishers G y x := by
  ext z
  simp only [mem_distinguishers]
  exact not_congr ⟨PairOrbit.symm, PairOrbit.symm⟩

theorem distinguishers_triangle [Fintype α] (x y z : α) :
    distinguishers G x z ⊆ distinguishers G x y ∪ distinguishers G y z := by
  intro u hu
  by_contra h
  have hxy : PairOrbit G x u y u := by
    by_contra hxy
    exact h (mem_union_left _ (mem_distinguishers.mpr hxy))
  have hyz : PairOrbit G y u z u := by
    by_contra hyz
    exact h (mem_union_right _ (mem_distinguishers.mpr hyz))
  exact (mem_distinguishers.mp hu) (hxy.trans hyz)

theorem card_distinguishers_triangle [Fintype α] (x y z : α) :
    (distinguishers G x z).card ≤
      (distinguishers G x y).card + (distinguishers G y z).card :=
  (card_le_card (distinguishers_triangle x y z)).trans (card_union_le _ _)

theorem card_distinguishers_smul [Fintype α] (g : G) (x y : α) :
    (distinguishers G (g • x) (g • y)).card = (distinguishers G x y).card := by
  symm
  apply card_bij (fun z _ => g • z)
  · intro z hz
    exact mem_distinguishers.mpr (fun h =>
      (mem_distinguishers.mp hz) ((pairOrbit_smul g x z y z).mp h))
  · intro z hz u hu he
    exact MulAction.injective g he
  · intro z hz
    refine ⟨g⁻¹ • z, ?_, by simp⟩
    apply mem_distinguishers.mpr
    intro h
    apply mem_distinguishers.mp hz
    simpa using (pairOrbit_smul g x (g⁻¹ • z) y (g⁻¹ • z)).mpr h

theorem card_distinguishers_of_pairOrbit [Fintype α] {a b x y : α}
    (h : PairOrbit G a b x y) :
    (distinguishers G x y).card = (distinguishers G a b).card := by
  obtain ⟨g, rfl, rfl⟩ := h
  exact card_distinguishers_smul g a b

theorem card_distinguishers_of_adj [Fintype α] {a b x y : α}
    (h : (orbitalGraph G a b).Adj x y) :
    (distinguishers G x y).card = (distinguishers G a b).card := by
  rcases h.2 with h|h
  · exact card_distinguishers_of_pairOrbit h
  · rw [distinguishers_symm x y]
    exact card_distinguishers_of_pairOrbit h

/-- A point fixed by an element cannot distinguish a point from its image. -/
theorem distinguishers_subset_support [Fintype α] [DecidableEq α]
    {H : Subgroup (Equiv.Perm α)} (g : H) (x : α) :
    distinguishers H x (g • x) ⊆ g.val.support := by
  intro z hz
  apply Equiv.Perm.mem_support.mpr
  intro hfix
  exact (mem_distinguishers.mp hz) ⟨g, rfl, hfix⟩

end TaylorGalois.PrimitiveOrbital

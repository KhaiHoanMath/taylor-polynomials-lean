import TaylorGalois.PrescribeOrbit
import TaylorGalois.PrescribeDiscriminant

/-!
# Simultaneous specialization of a finite collection of covers

The old splitting fields can be packaged in a single constant cover.
For each new cover every root has a meromorphic expansion at infinity.
The disjointness of the critical-value sets ensures that the product
of the individual discriminant polynomials is still squarefree.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset Equiv

/-- A labelled row of roots in a single common integer parameter. -/
structure Cover where
  I : Finset ℂ
  X : ℂ → ℕ → ℂ
  w : ℕ
  z : ℂ → ℂ
  D : ℂ[X]
  branch : ∀ i ∈ I, Branch (X i)
  limits : ∀ i ∈ I, Tendsto (fun k : ℕ => X i k / (k:ℂ)^w) atTop (𝓝 (z i))
  distinct : Set.InjOn z I
  simple : SimpleZeros D
  discr : ∀ᶠ k : ℕ in atTop, differences I (fun i => X i k) = D.eval (k:ℂ)
  integral : ∀ᶠ k : ℕ in atTop, ∃ P : ℤ[X], P.Monic ∧
    ∀ y, (P.map (algebraMap ℤ ℂ)).eval y = 0 ↔ ∃ i ∈ I, X i k = y

namespace Cover

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

abbrev Label (A : ρ → Cover) := Σ i : ρ, ↥(A i).I

def coord (A : ρ → Cover) (a : Label A) : ℕ → ℂ := (A a.1).X a.2.val

def index (A : ρ → Cover) (a : Label A) := a.1

def weight (A : ρ → Cover) (i : ρ) := (A i).w

def leading (A : ρ → Cover) (a : Label A) := (A a.1).z a.2.val

theorem difference_product (A : ρ → Cover) (k : ℕ) :
    differenceProduct (index A) (coord A) k =
      ∏ i, differences (A i).I (fun a => (A i).X a k) := by
  classical
  unfold differences
  have h (i : ρ) := prod_sigma' (A i).I (fun a => (A i).I.erase a)
    (fun a b => (A i).X a k - (A i).X b k)
  simp only [h]
  rw [prod_sigma']
  unfold differenceProduct
  refine prod_bij (fun e _ => ⟨e.1.1,⟨e.1.2.val,e.2.2.val⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i,a⟩,⟨j,b⟩⟩ he
    obtain ⟨hi,hne⟩ := (mem_filter.mp he).2
    change i = j at hi
    subst j
    exact mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr ⟨a.property,mem_erase.mpr
      ⟨fun e => hne (by have he : b = a := Subtype.ext e; rw [he]),b.property⟩⟩⟩
  · rintro ⟨⟨i,a⟩,⟨j,b⟩⟩ he ⟨⟨l,c⟩,⟨m,d⟩⟩ hf hh
    have hi : i = j := (mem_filter.mp he).2.1
    have hj : l = m := (mem_filter.mp hf).2.1
    subst j m
    have hi' : i = l := congrArg Sigma.fst hh
    subst l
    have h₁ : a.val = c.val := congrArg (fun e : (Σ _ : ρ, Σ _ : ℂ, ℂ) => e.2.1) hh
    have h₂ : b.val = d.val := congrArg (fun e : (Σ _ : ρ, Σ _ : ℂ, ℂ) => e.2.2) hh
    rw [Subtype.ext h₁,Subtype.ext h₂]
  · rintro ⟨i,a,b⟩ he
    obtain ⟨ha,hb⟩ := mem_sigma.mp (mem_sigma.mp he).2
    obtain ⟨hne,hb⟩ := mem_erase.mp hb
    refine ⟨(⟨i,⟨a,ha⟩⟩,⟨i,⟨b,hb⟩⟩),mem_filter.mpr ⟨mem_univ _,rfl,?_⟩,rfl⟩
    intro hh
    exact hne (congrArg (fun e : Label A => e.2.val) hh.symm)
  · rintro ⟨⟨i,a⟩,⟨j,b⟩⟩ he
    have hi : i = j := (mem_filter.mp he).2.1
    subst j
    rfl

theorem symmetric_family (A : ρ → Cover) (hd : ∀ i j, i ≠ j → ∀ z,
    (A i).D.eval z = 0 → (A j).D.eval z ≠ 0) :
    SymmetricFamily (index A) (weight A) (coord A) (leading A) (∏ i, (A i).D) := by
  refine ⟨fun a => (A a.1).branch a.2 a.2.property,
    fun a => (A a.1).limits a.2 a.2.property,?_,?_,?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ he hne hh
    change i = j at he
    subst j
    exact hne (by rw [Subtype.ext ((A i).distinct a.property b.property hh)])
  · exact (SimpleZeros.prod _ _ (fun i _ => (A i).simple) (fun i _ j _ => hd i j)).squarefree
  · filter_upwards [eventually_all.mpr (fun i => (A i).discr)] with k hk
    rw [eval_prod,difference_product]
    exact prod_congr rfl fun i _ => hk i

omit [DecidableEq ρ] in
theorem certified (A : ρ → Cover) :
    ∀ᶠ k in atTop, Certified (index A) (fun i => coord A i k) := by
  filter_upwards [eventually_all.mpr (fun i => (A i).integral)] with k hk
  rintro ⟨i,a⟩
  obtain ⟨P,hP,he⟩ := hk i
  refine ⟨P,hP,fun y => ?_⟩
  rw [he]
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨⟨i,⟨b,hb⟩⟩,rfl,h⟩
  · rintro ⟨⟨j,b⟩,hj,h⟩
    change j = i at hj
    subst j
    exact ⟨b.val,b.property,h⟩

theorem simultaneous (A : ρ → Cover) (hd : ∀ i j, i ≠ j → ∀ z,
    (A i).D.eval z = 0 → (A j).D.eval z ≠ 0) :
    ∃ᶠ k in atTop, Independent (index A) (weight A) (fun a => coord A a k) :=
  (symmetric_family A hd).specialize (certified A)

end Cover
end TaylorGalois.Prescription.Specialization

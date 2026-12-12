import TaylorGalois.PrescribeGenerator
import TaylorGalois.PrescribeInteger
import TaylorGalois.PrescribeListing

/-!
# Finite models for the certificate tests

The auxiliary polynomial defines a number field. Each coordinate and
each conjugate is represented by a rational polynomial in its generator.
The tests only use arithmetic on those representatives.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial Finset Specialization

theorem model_mk {M : ℚ[X]} {α : Qbar} (hm : M.Monic) (hi : Irreducible M)
    (h : Root M α) : Model M α :=
  ⟨hm,h,generator_dvd hi h,fun _ hb => generator_lift hi h hb⟩

theorem model_of_pass {P : ℤ[X]} (h : irreducibleTest P = true) :
    ∃ α, Model (liftInt P) α := by
  obtain ⟨hp,hi⟩ := (irreducibleTest_iff P).mp h
  rw [liftInt_eq]
  let M := P.map (algebraMap ℤ ℚ)
  have hd : (M.map (algebraMap ℚ Qbar)).degree ≠ 0 := by
    rw [degree_eq_natDegree (hi.ne_zero |> Polynomial.map_ne_zero),natDegree_map]
    exact_mod_cast hi.natDegree_pos.ne'
  obtain ⟨α,hα⟩ := IsAlgClosed.exists_root _ hd
  exact ⟨α,model_mk (hp.map _) hi hα⟩

theorem model_exists {ι : Type} [Finite ι] (x : ι → Qbar) :
    ∃ (P : ℤ[X]) (α : Qbar) (e : ι → ℚ[X]), irreducibleTest P = true ∧
      Model (liftInt P) α ∧ (∀ i, aeval α (e i) = x i) ∧
      ∀ φ : AutQ, ∃ f : ℚ[X], aeval α f = φ α := by
  obtain ⟨P,α,hP,hi,h,he,hg⟩ := generator_exists (Set.range x) (Set.finite_range x)
  choose e he using fun i => he _ (Set.mem_range_self i)
  exact ⟨P,α,e,(irreducibleTest_iff _).mpr ⟨hP,hi⟩,
    by rw [liftInt_eq];exact model_mk (hP.map _) hi h, he,hg⟩

theorem model_exists_family {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    (x : (i : ι) → κ i → Qbar) :
    ∃ (P : ℤ[X]) (α : Qbar) (e : (i : ι) → κ i → ℚ[X]), irreducibleTest P = true ∧
      Model (liftInt P) α ∧ (∀ i j, aeval α (e i j) = x i j) ∧
      ∀ φ : AutQ, ∃ f : ℚ[X], aeval α f = φ α := by
  obtain ⟨P,α,e,hP,hα,he,hg⟩ := model_exists (fun i : Σ i, κ i => x i.1 i.2)
  exact ⟨P,α,fun i j => e ⟨i,j⟩,hP,hα,fun i j => he ⟨i,j⟩,hg⟩

def swapCode (M x y z : ℚ[X]) :=
  if same M z x then y else if same M z y then x else z

theorem Model.swapCode_eq {M : ℚ[X]} {α : Qbar} (h : Model M α) (x y z : ℚ[X]) :
    aeval α (swapCode M x y z) = Equiv.swap (aeval α x) (aeval α y) (aeval α z) := by
  simp only [swapCode,Equiv.swap_apply_def,h.same_iff]
  split <;> first | rfl | (split <;> rfl)

theorem conjugate_eval {α : Qbar} {φ : AutQ} {b : ℚ[X]} (hb : aeval α b = φ α)
    (f : ℚ[X]) : aeval α (compose f b) = φ (aeval α f) := by
  rw [compose_eq,aeval_comp,hb,aeval_algHom_apply]

end TaylorGalois.Prescription.Effective

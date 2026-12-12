import TaylorGalois.PrescribeExceptional
import TaylorGalois.PrescribeJoint
import TaylorGalois.EntirePrescription

/-!
# Prescribed symmetric groups, distinguished roots and disjoint splitting fields

Theorem A of the manuscript, with all conditions on the same sequence.
We allow arbitrary values of the membership predicate below 3, as these
values never affect the construction.

The Galois group is stated as a permutation image on the actual roots
in a fixed algebraic closure. The pointed image is precisely the stabilizer
of the one rational root, which is a negative integer.
-/

noncomputable section
namespace TaylorGalois.Prescription
open Polynomial Equiv Filter Topology Specialization

/-- The full factorization and the permutation image at a pointed index. -/
def PointedImage (P : ℚ[X]) (n : ℕ) : Prop :=
  ∃ (u : ℕ) (Q : ℚ[X]) (x : P.rootSet Qbar), 0 < u ∧ Irreducible Q ∧
    Q.natDegree = n-1 ∧ P = Q * (X - C (-(u:ℚ))) ∧
    (∀ y : ℚ, P.IsRoot y ↔ y = -(u:ℚ)) ∧ (x:Qbar) = -(u:Qbar) ∧
    (Gal.galActionHom P Qbar).range = MulAction.stabilizer (Perm (P.rootSet Qbar)) x

/-- Analytic conclusions for a power series with the indicated coefficients.
The maximum modulus is characterized on each circle in the plane. -/
def AnalyticConclusions (b : ℕ → ℝ) : Prop :=
  (Hutchinson.series b).radius = ⊤ ∧
  (∀ z : ℂ, HasSum (fun j => (b j : ℂ) * z^j) (Hutchinson.entire b z)) ∧
  (∀ z : ℂ, AnalyticAt ℂ (Hutchinson.entire b) z) ∧
  (∀ R : ℝ, 0 ≤ R → IsGreatest ((fun z : ℂ => ‖Hutchinson.entire b z‖) ''
    Metric.sphere (0 : ℂ) R) (Hutchinson.maximumModulus b R)) ∧
  Tendsto (fun R : ℝ => Real.log (Real.log (Hutchinson.maximumModulus b R)) /
    Real.log R) atTop (𝓝 0) ∧
  Set.Infinite {x : ℝ | x < 0 ∧ Hutchinson.entire b (x : ℂ) = 0} ∧
  (∀ z : ℂ, Hutchinson.entire b z = 0 →
    z.im = 0 ∧ z.re < 0 ∧ deriv (Hutchinson.entire b) z ≠ 0) ∧
  ∀ k, ∃! z : ℂ, z.re ∈ Hutchinson.gap b k ∧ Hutchinson.entire b z = 0

/-- All conclusions of the prescription theorem. The inherited fields
`start`, `pos` and `bounds` give the normalization, positivity and the three
strict inequalities on the coefficients. -/
structure GaloisRealization (B : Set ℕ) (ε : ℕ → ℝ) (a : ℕ → ℚ) : Prop
    extends FactorRealization B ε a where
  ordinary : ∀ n, 2 ≤ n → (n = 2 ∨ n ∈ B) →
    (Gal.galActionHom (trunc a n) Qbar).range = ⊤
  pointed : ∀ n, 3 ≤ n → n ∉ B → PointedImage (trunc a n) n
  analytic : AnalyticConclusions (fun j => (a j : ℝ))
  finite_roots : ∀ r d, let f := (segment a r d).map (algebraMap ℚ ℝ)
    f.natDegree = d ∧ f.Splits ∧ f.Separable ∧ ∀ x ∈ f.roots, x < 0
  root_count : ∀ r d, ((segment a r d).rootSet Qbar).ncard = d
  proper_symmetric : ∀ r d, 0 < r → 2 ≤ d →
    (Gal.galActionHom (segment a r d) Qbar).range = ⊤
  splitting : ∀ i, IsSplittingField ℚ (K a i) (block a i)
  totally_real : ∀ i, ∀ σ : K a i →ₐ[ℚ] ℂ, ∀ x : K a i, (σ x).im = 0
  jointly_disjoint : ∀ I : Finset (ℕ × ℕ), (∀ i ∈ I, i.1+2 ≤ i.2) →
    Module.finrank ℚ ↥(⨆ i ∈ I, K a i) = ∏ i ∈ I, Module.finrank ℚ (K a i)

variable {a : ℕ → ℚ} {B : Set ℕ} {ε : ℕ → ℝ} {u : ℕ → ℕ}

theorem SwapRealization.pointed_image (h : SwapRealization B ε a u) {n : ℕ}
    (hn : 3 ≤ n) (hB : n ∉ B) : PointedImage (trunc a n) n := by
  obtain ⟨v,Q,hv,hQ,hd,he,hy⟩ := h.factors.exceptional hn hB
  obtain ⟨x,hx,hg⟩ := h.pointed_symmetric hn hB
  have hev : u (n-1) = v := by exact_mod_cast neg_injective ((hy _).mp (h.pointed_index hn hB).2)
  exact ⟨v,Q,x,hv,hQ,hd,he,hy,by rw [hx,hev],hg⟩

theorem SwapRealization.galois (h : SwapRealization B ε a u) : GaloisRealization B ε a := by
  have hr := h.factors.toRealization
  have hp (i) : 0 < (a i:ℝ) := by exact_mod_cast h.pos i
  refine ⟨h.factors,fun _ => h.ordinary_symmetric,fun _ => h.pointed_image,?_,
    hr.real_roots,?_,h.proper_symmetric,fun i => rootField_splitting _,?_,h.jointly_disjoint⟩
  · have ha := hr.entire 0
    simp only [Nat.zero_add] at ha
    exact ⟨ha.1,Hutchinson.entire_hasSum hp h.ratios,ha.2⟩
  · intro r d
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree (h.separable r d) (IsAlgClosed.splits _)).trans (h.degree r d)
  · intro i σ x
    exact Hutchinson.segment_totally_real (p := block a i) hp h.ratios (map_segment a i.1 (i.2-i.1)) (K a i) σ x

/-- **Theorem A.** Every prescription is realized with the two prescribed
initial coefficients, the pointwise bounds, the full analytic conclusions,
the exact Galois images, and joint linear disjointness. -/
theorem theorem_A (B : Set ℕ) {ε : ℕ → ℝ} (hε : ∀ n, 2 ≤ n → 0 < ε n) :
    ∃ a : ℕ → ℚ, GaloisRealization B ε a := by
  obtain ⟨a,_,h⟩ := realize_swaps B hε
  exact ⟨a,h.galois⟩

end TaylorGalois.Prescription

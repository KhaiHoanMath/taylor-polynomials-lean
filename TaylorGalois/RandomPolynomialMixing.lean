import TaylorGalois.RandomFourierGap
import TaylorGalois.RandomPowerBasisCharacters
import TaylorGalois.RandomBlockProducts
import Mathlib.Algebra.BigOperators.Fin

/-!
# Geometric mixing of random polynomial remainders

A positive law on the alphabet {1,…,L}, L ≥ 2, has a common strict Fourier
contraction modulo any fixed positive integer P. In every quotient by a
monic polynomial with unit constant coefficient, each block of powers
contains a direction on which every nontrivial character contracts.
Consequently the probability of each prescribed polynomial remainder
is within β^(n/d) of its uniform mass P^(-d), where d is the modulus degree.

This independently formalizes the basic mixing argument in Section 5 of
Bary-Soroker, Koukoulopoulos and Kozma, *Irreducibility of random
polynomials: general measures*, https://arxiv.org/abs/2007.14567.
The stronger averaged-modulus estimates and the factor-degree and Galois
sieves are separate mathematical ingredients.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

/-- A uniform scalar Fourier gap bounds the distribution of any power-basis sum. -/
theorem powerBasis_sum_discrepancy_le {P L : ℕ} [NeZero P]
    {R : Type*} [CommRing R] [Algebra (ZMod P) R] [Fintype R]
    (pb : PowerBasis (ZMod P) R) (hu : IsUnit pb.gen)
    {p : ℕ → Fin L → ℝ} (hp : ∀ i a, 0 ≤ p i a)
    (hs : ∀ i, ∑ a, p i a = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hgap : ∀ i, ∀ χ : AddChar (ZMod P) ℂ, χ ≠ 0 →
      ‖coefficientTransform (p i) (residueLetter (P := P)) χ‖ ≤ β)
    (n : ℕ) (x : R) :
    |sumProbability (fun i : Fin n => p i.val)
      (fun i a => (a.val+1) • pb.gen^i.val) x - (Fintype.card R : ℝ)⁻¹| ≤
      β^(n/pb.dim) := by
  classical
  apply sumProbability_discrepancy_le_of_transform_bound
    (p := fun i : Fin n => p i.val) (fun i => hs i.val)
    (fun i a => (a.val+1) • pb.gen^i.val) x (pow_nonneg hβ _)
  intro ψ hψ
  let v : ℕ → ℝ := fun i =>
    ‖coefficientTransform (p i) (fun a : Fin L => (a.val+1) • pb.gen^i) ψ‖
  have h0 (i : ℕ) : 0 ≤ v i := norm_nonneg _
  have h1 (i : ℕ) : v i ≤ 1 :=
    coefficientTransform_norm_le_one (hp i) (hs i) _ ψ
  have hb (r : ℕ) : ∃ j < pb.dim, v (r*pb.dim+j) ≤ β := by
    obtain ⟨i,hi⟩ := powerBasis_character_block pb hu ψ hψ (r*pb.dim)
    exact ⟨i.val,i.isLt,scalar_transform_bound (hgap _) ψ hi⟩
  change (∏ i : Fin n, v i.val) ≤ β^(n/pb.dim)
  rw [Fin.prod_univ_eq_prod_range v n]
  exact product_range_le_pow_div v pb.dim n hβ h0 h1 hb

/-- A monic random polynomial with positive alphabet coefficients. -/
def monicPolynomial {R : Type*} [Semiring R] {L n : ℕ}
    (a : Fin n → Fin L) : R[X] :=
  X^n + ∑ i : Fin n, C ((a i).val+1 : R) * X^i.val

/-- The leading coefficient is one for every coefficient vector. -/
theorem monicPolynomial_monic {R : Type*} [Semiring R] {L n : ℕ}
    (a : Fin n → Fin L) : (monicPolynomial (R := R) a).Monic :=
  monic_X_pow_add (degree_sum_fin_lt (fun i : Fin n => ((a i).val+1 : R)))

/-- Over a nontrivial coefficient ring, the degree is the sampled length. -/
theorem monicPolynomial_natDegree {R : Type*} [Semiring R] [Nontrivial R] {L n : ℕ}
    (a : Fin n → Fin L) : (monicPolynomial (R := R) a).natDegree = n := by
  apply natDegree_eq_of_degree_eq_some
  rw [monicPolynomial,degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow n
  · simpa only [degree_X_pow] using
      degree_sum_fin_lt (fun i : Fin n => ((a i).val+1 : R))

/-- The probability of a prescribed congruence is an explicit finite weighted sum. -/
def remainderProbability {P L : ℕ} (p : Fin L → ℝ) (n : ℕ)
    (f C : (ZMod P)[X]) : ℝ :=
  ∑ a : Fin n → Fin L,
    if f ∣ monicPolynomial a - C then vectorMass (fun _ => p) a else 0

/-- Reduction of the random polynomial is a deterministic leading term plus an independent sum. -/
theorem mk_monicPolynomial {P L n : ℕ} (f : (ZMod P)[X]) (a : Fin n → Fin L) :
    AdjoinRoot.mk f (monicPolynomial a) = (AdjoinRoot.root f)^n +
      ∑ i : Fin n, ((a i).val+1) • (AdjoinRoot.root f)^i.val := by
  simp only [monicPolynomial,map_add,map_sum,map_mul,map_pow,AdjoinRoot.mk_X,
    map_natCast,map_one,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

/-- The congruence event is exactly the event used in finite Fourier inversion. -/
theorem remainderProbability_eq_sumProbability {P L : ℕ} (p : Fin L → ℝ) (n : ℕ)
    (f C : (ZMod P)[X]) :
    remainderProbability p n f C = sumProbability (fun _ : Fin n => p)
      (fun i a => (a.val+1) • (AdjoinRoot.root f)^i.val)
      (AdjoinRoot.mk f C - (AdjoinRoot.root f)^n) := by
  classical
  have he (a : Fin n → Fin L) : (f ∣ monicPolynomial a - C) ↔
      (∑ i : Fin n, ((a i).val+1) • (AdjoinRoot.root f)^i.val) =
        AdjoinRoot.mk f C - (AdjoinRoot.root f)^n := by
    rw [← AdjoinRoot.mk_eq_mk,mk_monicPolynomial]
    exact eq_sub_iff_add_eq'.symm
  simp only [remainderProbability,sumProbability,he]
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

/-- The degree-d quotient has exactly P^d elements, including composite P. -/
theorem card_adjoinRoot {P : ℕ} [NeZero P] {f : (ZMod P)[X]} (hf : f.Monic)
    [Fintype (AdjoinRoot f)] : Fintype.card (AdjoinRoot f) = P^f.natDegree := by
  let pb := AdjoinRoot.powerBasis' hf
  calc
    Fintype.card (AdjoinRoot f) = Fintype.card (Fin pb.dim → ZMod P) :=
      Fintype.card_congr pb.basis.equivFun.toEquiv
    _ = P^f.natDegree := by simp [pb,ZMod.card]

/-- A specified scalar Fourier gap gives a geometric bound for every monic quotient. -/
theorem remainderProbability_discrepancy_le {P L : ℕ} [NeZero P]
    {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    {β : ℝ} (hβ : 0 ≤ β)
    (hgap : ∀ χ : AddChar (ZMod P) ℂ, χ ≠ 0 →
      ‖coefficientTransform p (residueLetter (P := P)) χ‖ ≤ β)
    {f : (ZMod P)[X]} (hf : f.Monic) (h0 : IsUnit (f.coeff 0))
    (n : ℕ) (C : (ZMod P)[X]) :
    |remainderProbability p n f C - ((P : ℝ)^f.natDegree)⁻¹| ≤ β^(n/f.natDegree) := by
  let pb := AdjoinRoot.powerBasis' hf
  let : Fintype (AdjoinRoot f) := Module.fintypeOfFintype pb.basis
  have h := powerBasis_sum_discrepancy_le pb
    (adjoinRoot_root_isUnit_of_coeff_zero f h0) (fun _ => hp) (fun _ => hs) hβ
    (fun _ => hgap) n (AdjoinRoot.mk f C - (AdjoinRoot.root f)^n)
  rw [card_adjoinRoot hf,Nat.cast_pow] at h
  simpa only [remainderProbability_eq_sumProbability,pb,AdjoinRoot.powerBasis'] using h

/-- Every strictly positive interval law has one geometric mixing constant,
valid for all quotient polynomials and all coefficient lengths. -/
theorem positive_law_remainder_mixing {P L : ℕ} [NeZero P] (hL : 2 ≤ L)
    {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ ∀ (f : (ZMod P)[X]), f.Monic →
      IsUnit (f.coeff 0) → ∀ (n : ℕ) (C : (ZMod P)[X]),
      |remainderProbability p n f C - ((P : ℝ)^f.natDegree)⁻¹| ≤
        β^(n/f.natDegree) := by
  obtain ⟨β,hβ,hβ1,hgap⟩ := exists_residue_spectral_gap (P := P) hL hp hs
  exact ⟨β,hβ,hβ1,fun _ hf h0 n C =>
    remainderProbability_discrepancy_le (fun a => (hp a).le) hs hβ hgap hf h0 n C⟩

end TaylorGalois.RandomPolynomial

import TaylorGalois.RandomCharacterNumerator

/-!
# Joint divisor discrepancy as a reciprocal-series Fourier sum

This is the proper-numerator form of the actual congruence discrepancy.
The change of variables uses the proved quotient-character correspondence;
only the all-zero numerator tuple is removed. Individual numerators may
vanish, and no independence between the finite-field reductions is assumed.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 80000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators PowerSeries Classical

/-- The product of coefficient Fourier norms attached to a tuple of reciprocal series. -/
def seriesFourierWeight {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) (p : Fin L → ℝ) (n : ℕ) (S : ∀ i, (ZMod (q i))⟦X⟧) : ℝ :=
  ∏ j : Fin n, ‖intervalFourier p
    (∑ i, ((PowerSeries.coeff (j.val+1) (S i)).val : ℝ)/q i)‖

theorem seriesFourierWeight_nonneg {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) (p : Fin L → ℝ) (n : ℕ) (S : ∀ i, (ZMod (q i))⟦X⟧) :
    0 ≤ seriesFourierWeight q p n S := prod_nonneg fun _ _ => norm_nonneg _

theorem sum_erase_equiv_zero {A B : Type*} [Fintype A] [Fintype B]
    [Zero A] [Zero B] [DecidableEq A] [DecidableEq B] (e : A ≃ B) (he : e 0 = 0) (F : B → ℝ) :
    (∑ x ∈ (univ : Finset A).erase 0, F (e x)) =
      ∑ y ∈ (univ : Finset B).erase 0, F y := by
  have hs : (∑ x : A, F (e x)) = ∑ y : B, F y :=
    Fintype.sum_bijective e e.bijective _ _ (fun _ => rfl)
  have h₁ := sum_erase_add (univ : Finset A) (fun x => F (e x)) (mem_univ 0)
  have h₂ := sum_erase_add (univ : Finset B) F (mem_univ 0)
  rw [he,hs] at h₁
  exact add_right_cancel (h₁.trans h₂.symm)

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (f : ∀ i, (ZMod (q i))[X]) [∀ i, Fintype (AdjoinRoot (f i))]

/-- The genuine joint congruence discrepancy, parametrized by proper numerators. -/
theorem jointRemainderProbability_reciprocal_discrepancy
    (hf : ∀ i, (f i).Monic)
    {p : Fin L → ℝ} (hs : ∑ a, p a = 1) (n : ℕ)
    (C : ∀ i, (ZMod (q i))[X]) :
    |jointRemainderProbability q p n f C - (∏ i, (q i : ℝ)^((f i).natDegree))⁻¹| ≤
      (∏ i, (q i : ℝ)^((f i).natDegree))⁻¹ *
        ∑ G ∈ (univ : Finset (∀ i, degreeLT (ZMod (q i)) ((f i).natDegree))).erase 0,
          seriesFourierWeight q p n
            (fun i => reciprocalSeries ((f i).natDegree) (G i) (f i)) := by
  let e : (∀ i, AddChar (AdjoinRoot (f i)) ℂ) ≃
      (∀ i, degreeLT (ZMod (q i)) ((f i).natDegree)) :=
    Equiv.piCongrRight (fun i =>
      characterNumeratorEquiv (f i) (hf i))
  have he : e 0 = 0 := by
    funext i
    apply Subtype.ext
    change (characterNumerator (f i) 0).val = 0
    rw [characterNumerator_zero]
    rfl
  have hw (ψ : ∀ i, AddChar (AdjoinRoot (f i)) ℂ) :
      (∏ j : Fin n, ‖intervalFourier p
        (∑ i, ((scalarPhase (q := q i) (ψ i) ((AdjoinRoot.root (f i))^j.val)).val : ℝ)/q i)‖) =
      seriesFourierWeight q p n
        (fun i => reciprocalSeries ((f i).natDegree) (e ψ i) (f i)) := by
    unfold seriesFourierWeight
    apply prod_congr rfl
    intro j _
    congr 2
    apply sum_congr rfl
    intro i _
    have hh : scalarPhase (q := q i) (ψ i) ((AdjoinRoot.root (f i))^j.val) =
        PowerSeries.coeff (j.val+1) (reciprocalSeries ((f i).natDegree) (e ψ i) (f i)) := by
      change scalarPhase (q := q i) (ψ i) ((AdjoinRoot.root (f i))^j.val) =
        PowerSeries.coeff (j.val+1)
          (reciprocalSeries ((f i).natDegree) (characterNumerator (f i) (ψ i)).val (f i))
      exact (characterNumerator_coeff (f i) (hf i) (ψ i) j.val).symm
    rw [hh]
  have hweight :
      (∑ ψ ∈ (univ : Finset (∀ i, AddChar (AdjoinRoot (f i)) ℂ)).erase 0,
        ∏ j : Fin n, ‖intervalFourier p
          (∑ i, ((scalarPhase (q := q i) (ψ i) ((AdjoinRoot.root (f i))^j.val)).val : ℝ)/q i)‖) =
      ∑ G ∈ (univ : Finset (∀ i, degreeLT (ZMod (q i)) ((f i).natDegree))).erase 0,
        seriesFourierWeight q p n (fun i => reciprocalSeries ((f i).natDegree) (G i) (f i)) := by
    calc
      _ = ∑ ψ ∈ (univ : Finset (∀ i, AddChar (AdjoinRoot (f i)) ℂ)).erase 0,
          seriesFourierWeight q p n (fun i => reciprocalSeries ((f i).natDegree) (e ψ i) (f i)) :=
        sum_congr rfl (fun ψ _ => hw ψ)
      _ = _ := sum_erase_equiv_zero e he (fun G => seriesFourierWeight q p n
        (fun i => reciprocalSeries (f i).natDegree (G i) (f i)))
  have h := jointRemainderProbability_interval_discrepancy q f hf hs n C
  rw [hweight] at h
  exact h

/-- Actual joint discrepancy with externally specified denominator degrees. -/
theorem jointRemainderProbability_reciprocal_discrepancy_of_degree
    (hf : ∀ i, (f i).Monic) (d : I → ℕ) (hd : ∀ i, (f i).natDegree = d i)
    {p : Fin L → ℝ} (hs : ∑ a, p a = 1) (n : ℕ)
    (C : ∀ i, (ZMod (q i))[X]) :
    |jointRemainderProbability q p n f C - (∏ i, (q i : ℝ)^(d i))⁻¹| ≤
      (∏ i, (q i : ℝ)^(d i))⁻¹ *
        ∑ G ∈ (univ : Finset (∀ i, degreeLT (ZMod (q i)) (d i))).erase 0,
          seriesFourierWeight q p n
            (fun i => reciprocalSeries (d i) (G i) (f i)) := by
  have he : (fun i => (f i).natDegree) = d := funext hd
  subst d
  exact jointRemainderProbability_reciprocal_discrepancy q f hf hs n C

end TaylorGalois.RandomPolynomial

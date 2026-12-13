import TaylorGalois.RandomIrreducibility

/-!
# Reducibility bounds in every positive degree

Finitely many initial degrees are absorbed into a finite nonnegative sum.
This preserves the explicit exponent in the closed uniform-law and
positive-law results.
-/
noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset Filter
open scoped Classical BigOperators Topology

private theorem power_bound_of_eventually {f : ℕ → ℝ} {A c : ℝ}
    (hA : 0≤A) (hf : ∀ n,0≤f n)
    (h : ∀ᶠ n : ℕ in atTop,f n≤A*(n:ℝ)^(-c)) :
    ∃ B : ℝ,0≤B ∧ ∀ n : ℕ,1≤n → f n≤B/(n:ℝ)^c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let C : ℝ := ∑ i ∈ range N,f i*(i:ℝ)^c
  have hC : 0≤C := sum_nonneg fun i _ =>
    mul_nonneg (hf i) (Real.rpow_nonneg (Nat.cast_nonneg i) _)
  refine ⟨A+C,by linarith,?_⟩
  intro n hn
  have hnR : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hx : (0:ℝ)<(n:ℝ)^c := Real.rpow_pos_of_pos hnR _
  by_cases hlarge : N≤n
  · calc
      _ ≤ A*(n:ℝ)^(-c) := hN n hlarge
      _ = A/(n:ℝ)^c := by rw [Real.rpow_neg (Nat.cast_nonneg n),div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hx.le
  · have hsingle : f n*(n:ℝ)^c≤C := single_le_sum
      (fun i _ => mul_nonneg (hf i) (Real.rpow_nonneg (Nat.cast_nonneg i) _))
      (mem_range.mpr (by omega))
    apply (le_div_iff₀ hx).mpr
    linarith

/-- The uniform law on `{1, ..., L}`, for `L ≥ 35`, in every positive degree. -/
theorem uniform_law_irreducibility_bound {L : ℕ} (hL : 35≤L) :
    ∃ B : ℝ,0≤B ∧ ∀ n : ℕ,1≤n →
      eventMass (vectorMass (fun _ : Fin n => fun _ : Fin L => (L:ℝ)⁻¹))
        (fun a => ¬Irreducible (monicPolynomial (R := ℚ) a)) ≤
        B/(n:ℝ)^(1/1000000:ℝ) := by
  apply power_bound_of_eventually irreducibilityConstant_pos.le
    (fun n => eventMass_nonneg (vectorMass_nonneg (fun _ _ => by positivity)) _)
  simpa only [neg_div] using uniform_law_irreducibility_eventually hL

/-- A strictly positive law from 26 letters, with the same explicit exponent. -/
theorem exists_positive_law_irreducibility_bound {L : ℕ} (hL : 26≤L) :
    ∃ p : Fin L → ℝ, (∀ a,0<p a) ∧ (∑ a,p a=1) ∧
      ∃ B : ℝ,0≤B ∧ ∀ n : ℕ,1≤n →
        eventMass (vectorMass (fun _ : Fin n => p))
          (fun a => ¬Irreducible (monicPolynomial (R := ℚ) a)) ≤
          B/(n:ℝ)^(1/1000000:ℝ) := by
  obtain ⟨p,hp,hs,h⟩ := exists_positive_law_irreducibility hL
  refine ⟨p,hp,hs,?_⟩
  apply power_bound_of_eventually irreducibilityConstant_pos.le
    (fun n => eventMass_nonneg (vectorMass_nonneg (fun _ a => (hp a).le)) _)
  simpa only [neg_div] using h

/-- The uniform-law bound for the actual iid word model. -/
theorem uniform_law_iid_irreducibility_bound {L : ℕ} (hL : 35≤L) :
    letI : NeZero L := ⟨by omega⟩
    ∃ B : ℝ,0≤B ∧ ∀ n : ℕ,1≤n →
      (Alphabet.iid (fun _ : Fin L => (L:ℝ)⁻¹)
        {w | ¬Irreducible (Alphabet.monicRow w n)}).toReal ≤
        B/(n:ℝ)^(1/1000000:ℝ) := by
  let : NeZero L := ⟨by omega⟩
  obtain ⟨B,hB,h⟩ := uniform_law_irreducibility_bound hL
  have hpos : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  have hp : ∀ _ : Fin L,0<(L:ℝ)⁻¹ := fun _ => inv_pos.mpr hpos
  have hs : ∑ _ : Fin L,(L:ℝ)⁻¹=1 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  refine ⟨B,hB,?_⟩
  intro n hn
  rw [iid_monicRow_event hp hs n (fun f => ¬Irreducible f)]
  exact h n hn

/-- The positive-law existence bound for the actual iid word model. -/
theorem exists_positive_law_iid_irreducibility_bound {L : ℕ} (hL : 26≤L) :
    letI : NeZero L := ⟨by omega⟩
    ∃ p : Fin L → ℝ, (∀ a,0<p a) ∧ (∑ a,p a=1) ∧
      ∃ B : ℝ,0≤B ∧ ∀ n : ℕ,1≤n →
        (Alphabet.iid p {w | ¬Irreducible (Alphabet.monicRow w n)}).toReal ≤
          B/(n:ℝ)^(1/1000000:ℝ) := by
  let : NeZero L := ⟨by omega⟩
  obtain ⟨p,hp,hs,B,hB,h⟩ := exists_positive_law_irreducibility_bound hL
  refine ⟨p,hp,hs,B,hB,?_⟩
  intro n hn
  rw [iid_monicRow_event hp hs n (fun f => ¬Irreducible f)]
  exact h n hn

end TaylorGalois.RandomPolynomial

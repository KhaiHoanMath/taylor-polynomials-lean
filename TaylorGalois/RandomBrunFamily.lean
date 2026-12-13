import TaylorGalois.RandomPolynomialBrun

/-! # Polynomial Brun sieve retaining individual modulus errors

Keep each actual modulus error before summing over smooth representations.
Their bounded fibers then control the combined discrepancy.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 500000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical
variable {I A : Type*} [Fintype I] [Fintype A] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

private theorem eventMass_restrict {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (D E : Ω → Prop) [DecidablePred D] :
    eventMass (fun x => if D x then w x else 0) E =
      eventMass w (fun x => D x ∧ E x) := by
  apply sum_congr rfl
  intro x _
  by_cases hd : D x <;> by_cases he : E x <;> simp [hd,he]

omit [Fintype A] in
private theorem restricted_divisor_intersection (p : Fin L → ℝ) (n : ℕ)
    (D : ∀ i, (ZMod (q i))[X]) (hD : ∀ i, (D i).Monic)
    (F : A → ∀ i, (ZMod (q i))[X])
    (hc : Pairwise fun a b => ∀ i, IsCoprime (F a i) (F b i)) (s : Finset A) :
    eventMass (fun a : Fin n → Fin L =>
      if ∀ i, D i ∣ monicPolynomial a then vectorMass (fun _ => p) a else 0)
      (fun a => ∀ b ∈ s, ∀ i, D i*F b i ∣ monicPolynomial a) =
    jointRemainderProbability q p n (fun i => D i*tupleProduct F s i) 0 := by
  rw [eventMass_restrict,jointRemainderProbability_zero_eq_eventMass]
  congr 1
  funext a
  exact propext (tupleProduct_prefactor_dvd_iff F hc D
    (fun i => monicPolynomial (R := ZMod (q i)) a) (fun i => (hD i).ne_zero) s).symm

theorem joint_polynomial_brun_individual_errors {p : Fin L → ℝ} (hp : ∀ x, 0 ≤ p x)
    (n v : ℕ) (D : ∀ i, (ZMod (q i))[X]) (hD : ∀ i, (D i).Monic)
    (F : A → ∀ i, (ZMod (q i))[X]) (hF : ∀ a i, (F a i).Monic)
    (hc : Pairwise fun a b => ∀ i, IsCoprime (F a i) (F b i))
    (hn : ∀ a, ∃ i, 0 < (F a i).natDegree) (s : Finset A)
    (hv : 6*(∑ b ∈ s,(degreeNorm q (fun i => (F b i).natDegree))⁻¹) ≤ 2*v+1) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => (∀ i, D i ∣ monicPolynomial a) ∧
        ∀ b ∈ s, ¬∀ i, D i*F b i ∣ monicPolynomial a) ≤
      2*(degreeNorm q (fun i => (D i).natDegree))⁻¹ *
        (∏ b ∈ s,(1-(degreeNorm q (fun i => (F b i).natDegree))⁻¹)) +
      ∑ k ∈ range (2*v+1), ∑ J ∈ s.powersetCard k,
        |jointRemainderProbability q p n (fun i => D i*tupleProduct F J i) 0 -
          (degreeNorm q (fun i => (D i*tupleProduct F J i).natDegree))⁻¹| := by
  let t : A → ℝ := fun b => (degreeNorm q (fun i => (F b i).natDegree))⁻¹
  let c : ℝ := (degreeNorm q (fun i => (D i).natDegree))⁻¹
  let w : (Fin n → Fin L) → ℝ := fun a =>
    if ∀ i, D i ∣ monicPolynomial a then vectorMass (fun _ => p) a else 0
  let E : A → (Fin n → Fin L) → Prop := fun b a =>
    ∀ i, D i*F b i ∣ monicPolynomial a
  have hw (a : Fin n → Fin L) : 0 ≤ w a := by
    dsimp [w]
    split
    · exact vectorMass_nonneg (fun _ j => hp j) a
    · exact le_rfl
  have ht (b : A) : 0 ≤ t b := (inv_pos.mpr (degreeNorm_pos q _)).le
  have ht1 (b : A) : t b ≤ 1 := degreeNorm_inv_le_one q _
  have hc0 : 0 ≤ c := (inv_pos.mpr (degreeNorm_pos q _)).le
  have hb := brun_upper hw ht ht1 hc0 s E v
  have hmain : eventMass w (fun a => ∀ b ∈ s, ¬ E b a) =
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => (∀ i, D i ∣ monicPolynomial a) ∧
          ∀ b ∈ s, ¬ ∀ i, D i*F b i ∣ monicPolynomial a) := by
    exact eventMass_restrict (vectorMass (fun _ : Fin n => p))
      (fun a => ∀ i, D i ∣ monicPolynomial a)
      (fun a => ∀ b ∈ s, ¬ ∀ i, D i*F b i ∣ monicPolynomial a)
  rw [hmain] at hb
  have hnorm (J : Finset A) :
      (degreeNorm q (fun i => (D i*tupleProduct F J i).natDegree))⁻¹ = c*∏ b ∈ J, t b := by
    rw [degreeNorm_tuple_mul q D (tupleProduct F J) hD (tupleProduct_monic F hF J),
      degreeNorm_tupleProduct q F hF J]
    simp only [c,t,mul_inv_rev,prod_inv_distrib,mul_comm]
  have he := elementaryWeight_le_euler s ht
    (fun b => degreeNorm_inv_le_half q _ (hn b)) (2*v+1) (by exact_mod_cast hv)
  calc
    _ ≤ c*((∏ b ∈ s,(1-t b))+elementaryWeight s t (2*v+1)) +
        ∑ k ∈ range (2*v+1), ∑ J ∈ s.powersetCard k,
          |eventMass w (fun a => ∀ b ∈ J,E b a)-c*(∏ b ∈ J,t b)| := hb
    _ ≤ c*((∏ b ∈ s,(1-t b))+(∏ b ∈ s,(1-t b))) +
        ∑ k ∈ range (2*v+1), ∑ J ∈ s.powersetCard k,
          |eventMass w (fun a => ∀ b ∈ J,E b a)-c*(∏ b ∈ J,t b)| :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hc0) le_rfl
    _ = _ := by
      congr 1
      · dsimp only [c,t]
        ring
      · apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro J _
        rw [restricted_divisor_intersection q p n D hD F hc J,hnorm]

end TaylorGalois.RandomPolynomial

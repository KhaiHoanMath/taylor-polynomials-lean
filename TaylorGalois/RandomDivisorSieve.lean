import TaylorGalois.RandomBrun
import TaylorGalois.RandomDivisorProducts

/-!
# A Brun sieve for actual simultaneous polynomial divisibility

The coefficients use one common finite sample vector in all residue fields.
For pairwise coprime divisor tuples, this theorem bounds the probability of
a prescribed divisor with no extra factor from a finite family. Its error
is the already defined actual averaged discrepancy, with an explicit
truncation factor. This is a finite upper-bound sieve, not an assumed
factorization or Galois-group estimate.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {I A : Type*} [Fintype I] [Fintype A] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

theorem jointRemainderProbability_zero_eq_eventMass (p : Fin L → ℝ) (n : ℕ)
    (D : ∀ i, (ZMod (q i))[X]) :
    jointRemainderProbability q p n D 0 =
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∀ i, D i ∣ monicPolynomial a) := by
  simp only [jointRemainderProbability,eventMass,Pi.zero_apply,sub_zero]
  apply sum_congr rfl
  intro a _
  by_cases ha : ∀ i, D i ∣ monicPolynomial a
  · simp only [if_pos ha]
  · simp only [if_neg ha]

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

/-- A finite polynomial Brun bound with the actual Δ error. All reductions use
the same sampled coefficient vector; no independence of reductions is assumed. -/
theorem joint_polynomial_brun_upper {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a)
    (n m ℓ v : ℕ) (D : ∀ i, (ZMod (q i))[X])
    (hD : ∀ i, (D i).Monic) (hD0 : ∀ i, (D i).coeff 0 ≠ 0)
    (F : A → ∀ i, (ZMod (q i))[X]) (hF : ∀ a i, (F a i).Monic)
    (hF0 : ∀ a i, (F a i).coeff 0 ≠ 0)
    (hc : Pairwise fun a b => ∀ i, IsCoprime (F a i) (F b i))
    (hn : ∀ a, ∃ i, 0 < (F a i).natDegree)
    (hℓ : ∀ a i, (F a i).natDegree ≤ ℓ)
    (hm : ∀ i, (D i).natDegree+(2*v)*ℓ ≤ m) (s : Finset A) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => (∀ i, D i ∣ monicPolynomial a) ∧
        ∀ b ∈ s, ¬ ∀ i, D i*F b i ∣ monicPolynomial a) ≤
      (degreeNorm q (fun i => (D i).natDegree))⁻¹ *
        ((∏ b ∈ s, (1-(degreeNorm q (fun i => (F b i).natDegree))⁻¹)) +
          elementaryWeight s (fun b => (degreeNorm q (fun i => (F b i).natDegree))⁻¹) (2*v+1)) +
        (2*v+1 : ℝ)*jointBoundedDiscrepancy q p n m := by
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
  have herr (k : ℕ) (hk : k ∈ range (2*v+1)) :
      (∑ J ∈ s.powersetCard k, |eventMass w (fun a => ∀ b ∈ J, E b a)-c*(∏ b ∈ J, t b)|) ≤
        jointBoundedDiscrepancy q p n m := by
    let G : s.powersetCard k → ∀ i, (ZMod (q i))[X] :=
      fun J i => D i*tupleProduct F J.val i
    have hG (J : s.powersetCard k) (i : I) : (G J i).Monic :=
      (hD i).mul (tupleProduct_monic F hF J.val i)
    have hG0 (J : s.powersetCard k) (i : I) : (G J i).coeff 0 ≠ 0 := by
      dsimp only [G]
      rw [mul_coeff_zero]
      exact mul_ne_zero (hD0 i) (tupleProduct_const_ne_zero F hF0 J.val i)
    have hGd (J : s.powersetCard k) (i : I) : (G J i).natDegree ≤ m := by
      dsimp only [G]
      rw [natDegree_mul (hD i).ne_zero (tupleProduct_monic F hF J.val i).ne_zero]
      have hcard : J.val.card = k := (mem_powersetCard.mp J.property).2
      calc
        _ ≤ (D i).natDegree+J.val.card*ℓ :=
          Nat.add_le_add_left (tupleProduct_degree_le F hF hℓ J.val i) _
        _ ≤ (D i).natDegree+(2*v)*ℓ := by
          rw [hcard]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right ℓ (by simpa using Nat.le_of_lt_succ (mem_range.mp hk))) _
        _ ≤ m := hm i
    have hGi : Function.Injective G := by
      intro J H he
      apply Subtype.ext
      apply tupleProduct_injective F hc hn
      funext i
      exact mul_left_cancel₀ (hD i).ne_zero (congrFun he i)
    have hh := sum_divisor_errors_le_discrepancy q p n m G hG hG0 hGd hGi
    calc
      _ = ∑ J : s.powersetCard k,
          |jointRemainderProbability q p n (G J) 0-
            (degreeNorm q (fun i => (G J i).natDegree))⁻¹| := by
        rw [← sum_coe_sort]
        apply sum_congr rfl
        intro J _
        dsimp only [G]
        rw [show eventMass w (fun a => ∀ b ∈ J.val, E b a) =
          jointRemainderProbability q p n (fun i => D i*tupleProduct F J.val i) 0 from
            restricted_divisor_intersection q p n D hD F hc J.val,hnorm]
      _ ≤ _ := hh
  calc
    _ ≤ c*((∏ b ∈ s, (1-t b))+elementaryWeight s t (2*v+1)) +
        ∑ k ∈ range (2*v+1), ∑ J ∈ s.powersetCard k,
          |eventMass w (fun a => ∀ b ∈ J, E b a)-c*(∏ b ∈ J, t b)| := hb
    _ ≤ c*((∏ b ∈ s, (1-t b))+elementaryWeight s t (2*v+1)) +
        ∑ _k ∈ range (2*v+1), jointBoundedDiscrepancy q p n m :=
      add_le_add le_rfl (sum_le_sum herr)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one,c,t]

end TaylorGalois.RandomPolynomial

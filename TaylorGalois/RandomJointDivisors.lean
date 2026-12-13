import TaylorGalois.RandomPolynomialMixing

/-!
# Exact Fourier identities for simultaneous polynomial congruences

The same finite coefficient vector is reduced modulo an arbitrary finite
family of polynomial moduli, possibly over different residue rings. This
module proves the exact joint Fourier identity and the corresponding
nontrivial-character discrepancy bound. No independence between the
reductions is assumed: their dependence is retained in each Fourier factor.

The normalization is the product of the actual quotient cardinalities.
This is the finite-character side of the divisor-discrepancy argument in
Section 4 of Bary-Soroker, Koukoulopoulos and Kozma,
https://arxiv.org/abs/2007.14567. Identifying these characters with reduced
reciprocal-series fractions is a further algebraic step.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

section ProductCharacters
variable {I : Type*} [Fintype I] {R : I → Type*} [∀ i, AddCommGroup (R i)]

/-- A tuple of characters acts on the product by multiplying its values. -/
def productCharacter (ψ : ∀ i, AddChar (R i) ℂ) : AddChar (∀ i, R i) ℂ where
  toFun x := ∏ i, ψ i (x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp only [Pi.add_apply,AddChar.map_add_eq_mul,prod_mul_distrib]

@[simp] theorem productCharacter_apply (ψ : ∀ i, AddChar (R i) ℂ) (x : ∀ i, R i) :
    productCharacter ψ x = ∏ i, ψ i (x i) := rfl

@[simp] theorem productCharacter_zero :
    productCharacter (0 : ∀ i, AddChar (R i) ℂ) = 0 := by
  ext x
  simp [productCharacter]

@[simp] theorem productCharacter_single (ψ : ∀ i, AddChar (R i) ℂ)
    (i : I) (x : R i) : productCharacter ψ (Pi.single i x) = ψ i x := by
  change (∏ j, ψ j (Pi.single i x j)) = _
  rw [prod_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    exact (ψ j).map_zero_eq_one
  · simp

theorem productCharacter_injective :
    Function.Injective (productCharacter (R := R)) := by
  intro ψ χ h
  funext i
  apply AddChar.ext
  intro x
  simpa only [productCharacter_single] using DFunLike.congr_fun h (Pi.single i x)

variable [∀ i, Fintype (R i)]

theorem productCharacter_bijective :
    Function.Bijective (productCharacter (R := R)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨productCharacter_injective,by simp only [Fintype.card_pi,AddChar.card_eq]⟩

/-- Every character of a finite product is uniquely a product of coordinate characters. -/
def productCharacterEquiv : (∀ i, AddChar (R i) ℂ) ≃ AddChar (∀ i, R i) ℂ :=
  Equiv.ofBijective productCharacter productCharacter_bijective

theorem sum_productCharacter {M : Type*} [AddCommMonoid M]
    (F : AddChar (∀ i, R i) ℂ → M) :
    (∑ ψ : ∀ i, AddChar (R i) ℂ, F (productCharacter ψ)) = ∑ χ, F χ :=
  Fintype.sum_bijective productCharacter productCharacter_bijective _ _ (fun _ => rfl)

theorem sum_erase_productCharacter (F : AddChar (∀ i, R i) ℂ → ℝ) :
    (∑ ψ ∈ (univ : Finset (∀ i, AddChar (R i) ℂ)).erase 0,
      F (productCharacter ψ)) =
    ∑ χ ∈ (univ : Finset (AddChar (∀ i, R i) ℂ)).erase 0, F χ := by
  have h₁ := sum_erase_add (univ : Finset (∀ i, AddChar (R i) ℂ))
    (fun ψ => F (productCharacter ψ)) (mem_univ 0)
  have h₂ := sum_erase_add (univ : Finset (AddChar (∀ i, R i) ℂ)) F (mem_univ 0)
  rw [productCharacter_zero,sum_productCharacter] at h₁
  exact add_right_cancel (h₁.trans h₂.symm)

end ProductCharacters

section JointDivisors
variable {I : Type*} {L : ℕ}

/-- Probability that one sampled coefficient vector satisfies all the congruences. -/
def jointRemainderProbability (q : I → ℕ) (p : Fin L → ℝ) (n : ℕ)
    (f C : ∀ i, (ZMod (q i))[X]) : ℝ :=
  ∑ a : Fin n → Fin L,
    if ∀ i, f i ∣ monicPolynomial a - C i then vectorMass (fun _ => p) a else 0

/-- The joint congruence event is an equality in the product of the quotient rings. -/
theorem jointRemainderProbability_eq_sumProbability (q : I → ℕ) (p : Fin L → ℝ)
    (n : ℕ) (f C : ∀ i, (ZMod (q i))[X]) :
    jointRemainderProbability q p n f C =
      sumProbability (fun _ : Fin n => p)
        (fun j a i => (a.val+1) • (AdjoinRoot.root (f i))^j.val)
        (fun i => AdjoinRoot.mk (f i) (C i) - (AdjoinRoot.root (f i))^n) := by
  have he (a : Fin n → Fin L) :
      (∀ i, f i ∣ monicPolynomial a - C i) ↔
      (∑ j : Fin n, fun i => ((a j).val+1) • (AdjoinRoot.root (f i))^j.val) =
        (fun i => AdjoinRoot.mk (f i) (C i) - (AdjoinRoot.root (f i))^n) := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    simp only [Finset.sum_apply]
    rw [← AdjoinRoot.mk_eq_mk,mk_monicPolynomial]
    exact eq_sub_iff_add_eq'.symm
  simp only [jointRemainderProbability,sumProbability,he]
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

variable [Fintype I] (q : I → ℕ) [∀ i, NeZero (q i)]
    (f : ∀ i, (ZMod (q i))[X]) [∀ i, Fintype (AdjoinRoot (f i))]

/-- The product quotient has the expected cardinality, also for composite moduli. -/
theorem card_jointQuotient (hf : ∀ i, (f i).Monic) :
    Fintype.card (∀ i, AdjoinRoot (f i)) = ∏ i, q i^(f i).natDegree := by
  rw [Fintype.card_pi]
  exact prod_congr rfl fun i _ => card_adjoinRoot (hf i)

/-- Exact joint divisor identity. No positivity or normalization of the finite weights
is needed for this algebraic identity, and the reductions are not assumed independent. -/
theorem jointRemainderProbability_fourier (hf : ∀ i, (f i).Monic)
    (p : Fin L → ℝ) (n : ℕ) (C : ∀ i, (ZMod (q i))[X]) :
    (jointRemainderProbability q p n f C : ℂ) =
      (∏ i, (q i : ℂ)^(f i).natDegree)⁻¹ *
        ∑ ψ : ∀ i, AddChar (AdjoinRoot (f i)) ℂ,
          (∏ i, ψ i ((AdjoinRoot.root (f i))^n - AdjoinRoot.mk (f i) (C i))) *
            ∏ j : Fin n, ∑ a : Fin L, (p a : ℂ) *
              ∏ i, ψ i ((a.val+1) • (AdjoinRoot.root (f i))^j.val) := by
  rw [jointRemainderProbability_eq_sumProbability,sumProbability_fourier,
    card_jointQuotient q f hf,Nat.cast_prod]
  simp only [Nat.cast_pow]
  congr 1
  rw [← sum_productCharacter]
  apply sum_congr rfl
  intro ψ _
  simp only [productCharacter_apply,Pi.neg_apply,neg_sub,coefficientTransform]

/-- Joint discrepancy is bounded by the sum over all nontrivial tuples of characters. -/
theorem jointRemainderProbability_discrepancy_le (hf : ∀ i, (f i).Monic)
    {p : Fin L → ℝ} (hs : ∑ a, p a = 1) (n : ℕ)
    (C : ∀ i, (ZMod (q i))[X]) :
    |jointRemainderProbability q p n f C - (∏ i, (q i : ℝ)^(f i).natDegree)⁻¹| ≤
      (∏ i, (q i : ℝ)^(f i).natDegree)⁻¹ *
        ∑ ψ ∈ (univ : Finset (∀ i, AddChar (AdjoinRoot (f i)) ℂ)).erase 0,
          ∏ j : Fin n, ‖∑ a : Fin L, (p a : ℂ) *
            ∏ i, ψ i ((a.val+1) • (AdjoinRoot.root (f i))^j.val)‖ := by
  have h := sumProbability_discrepancy_le (fun _ : Fin n => hs)
    (fun (j : Fin n) (a : Fin L) i => (a.val+1) • (AdjoinRoot.root (f i))^j.val)
    (fun i => AdjoinRoot.mk (f i) (C i) - (AdjoinRoot.root (f i))^n)
  rw [← jointRemainderProbability_eq_sumProbability,card_jointQuotient q f hf,
    Nat.cast_prod] at h
  simp only [Nat.cast_pow] at h
  rw [← sum_erase_productCharacter] at h
  simpa only [productCharacter_apply,coefficientTransform] using h

end JointDivisors
end TaylorGalois.RandomPolynomial

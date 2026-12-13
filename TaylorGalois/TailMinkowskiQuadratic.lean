import TaylorGalois.TailMinkowski

/-!
# The quadratic exception in the discriminant bound

In degree two the determinant of the two conjugates of an integral
basis is a square root of the discriminant. The nonidentity automorphism
negates this determinant. In particular a quadratic discriminant of
absolute value four must be negative, and its square root generates
the field.
-/

namespace TaylorGalois.Tail
open Module NumberField
open scoped IntermediateField

variable (K : Type*) [Field K] [NumberField K]

private theorem skew_root (hr : finrank ℚ K = 2) :
    ∃ (δ : K) (σ : Gal(K/ℚ)), δ^2 = (discr K : K) ∧ σ δ = -δ := by
  classical
  let : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := hr }
  have hcard : Nat.card Gal(K/ℚ) = 2 := (IsGalois.card_aut_eq_finrank ℚ K).trans hr
  obtain ⟨σ,hσ,hu⟩ := (Nat.card_eq_two_iff' 1).mp hcard
  have hall : (Finset.univ : Finset Gal(K/ℚ)) = {1,σ} := by
    ext τ
    by_cases ht : τ = 1
    · simp [ht]
    · simp [hu τ ht]
  let T (x : K) := algebraMap ℚ K (Algebra.trace ℚ K x)
  have hT (x : K) : T x = x + σ x := by
    unfold T
    rw [trace_eq_sum_automorphisms, hall, Finset.sum_pair (Ne.symm hσ)]
    rfl
  let e := Fintype.equivFinOfCardEq ((finrank_eq_card_basis (integralBasis K)).symm.trans hr)
  let b : Fin 2 → K := integralBasis K ∘ e.symm
  refine ⟨b 0 * T (b 1) - b 1 * T (b 0), σ, ?_, ?_⟩
  · rw [← map_intCast (algebraMap ℚ K), coe_discr K, ← Algebra.discr_reindex ℚ _ e]
    change _ = algebraMap ℚ K (Algebra.discr ℚ b)
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, map_sub, map_mul]
    simp only [T] at hT ⊢
    simp only [hT, map_mul]
    ring
  · have hf (x : K) : σ (T x) = T x := σ.commutes _
    rw [map_sub, map_mul, map_mul, hf, hf, hT, hT]
    ring

/-- A nontrivial field in the borderline case has discriminant −4.
It is generated over ℚ by a square root of −1. -/
theorem two_power_quadratic {e : ℕ} (hd : (discr K).natAbs ∣ 2^e)
    (he : e ≤ finrank ℚ K) (hr : 1 < finrank ℚ K) :
    finrank ℚ K = 2 ∧ discr K = -4 ∧
      ∃ i : K, i^2 = -1 ∧ ℚ⟮i⟯ = ⊤ := by
  have hr' : finrank ℚ K = 2 := le_antisymm (two_power_le K hd he) hr
  have he' : e = 2 := by have := two_exponent_lower K hd hr; omega
  subst e
  have ha : (discr K).natAbs = 4 := by
    have h₁ := Nat.le_of_dvd (by decide : 0 < 2^2) hd
    have h₂ := NumberField.abs_discr_gt_two hr
    rw [← Int.natCast_natAbs] at h₂
    have h₃ : (discr K).natAbs ≠ 3 := by
      intro h
      rw [h] at hd
      exact (by decide : ¬ 3 ∣ 2^2) hd
    omega
  obtain ⟨δ,σ,hδ,hσ⟩ := skew_root K hr'
  have htwo : σ (2:K) = 2 := map_ofNat σ 2
  have hnf : σ δ ≠ δ := by
    intro hf
    have h0 : (2:K)*δ = 0 := by
      have hneg : -δ = δ := hσ.symm.trans hf
      linear_combination -hneg
    have hz := (mul_eq_zero.mp h0).resolve_left (by norm_num)
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hδ
    exact discr_ne_zero K (Int.cast_eq_zero.mp hδ.symm)
  have hd' : discr K = -4 := by
    by_contra hn
    have hp : discr K = 4 := by omega
    have ht : δ^2 = (2:K)^2 := by rw [hδ,hp]; norm_num
    apply hnf
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with hi|hi
    · rw [hi,htwo]
    · rw [hi,map_neg,htwo]
  refine ⟨hr',hd',δ/2,?_,?_⟩
  · rw [div_pow,hδ,hd']
    norm_num
  · let : IsSimpleOrder (IntermediateField ℚ K) :=
      IntermediateField.isSimpleOrder_of_finrank_prime ℚ K
        (show (finrank ℚ K).Prime by rw [hr']; exact Nat.prime_two)
    rcases eq_bot_or_eq_top ℚ⟮δ/2⟯ with hbot|htop
    · have hi : δ/2 ∈ (⊥ : IntermediateField ℚ K) := by
        rw [← hbot]
        exact IntermediateField.mem_adjoin_simple_self ℚ _
      obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp hi
      have hfix : σ (δ/2) = δ/2 := by rw [← hq]; exact σ.commutes q
      apply (hnf ?_).elim
      rw [map_div₀,htwo] at hfix
      exact (div_left_inj' (by norm_num : (2:K) ≠ 0)).mp hfix
    · exact htop

end TaylorGalois.Tail

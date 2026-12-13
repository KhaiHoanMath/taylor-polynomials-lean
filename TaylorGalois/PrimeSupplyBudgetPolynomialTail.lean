import TaylorGalois.PrimeSupplyBudgetPolynomialGroup
import TaylorGalois.PrimeSupplyBudgetTail

/-!
# The general appendix bound for polynomially weighted tails

Requiring witness indices to lie after the exceptional prefix removes
the earlier condition `|a| + b * J ≤ n`. The prefix length now enters
only through `100 * J ≤ n`, as in the appendix. Prefix coefficients
need only have numerator and denominator bounded by the section degree.
-/

namespace TaylorGalois.Reciprocal.PolynomialWeights
open PrimeSupply Finset Polynomial
open scoped Classical

variable {a : ℤ} {b n p j D J r : ℕ} {A : ℤ[X]} {u : ℕ → ℚ}

private theorem prefix_val_formula (w : Witness a b n p j)
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hu : ∀ i, u i ≠ 0)
    (hpre : ∀ i < J, (u i).num.natAbs ≤ n ∧ (u i).den ≤ n)
    {i : ℕ} (hi : i < J) :
    padicValRat p (weights a b u i) = (padicValInt p (a + (b : ℤ) * i) : ℤ) := by
  have : Fact p.Prime := ⟨w.prime⟩
  have ha' : a ≠ 0 := by simpa using denom_ne ha hb 0
  have hni := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (hu i)))
  have hnum := Nat.not_dvd_of_pos_of_lt hni ((hpre i hi).1.trans_lt w.large)
  have hden := Nat.not_dvd_of_pos_of_lt (u i).den_pos ((hpre i hi).2.trans_lt w.large)
  have hv : padicValRat p (u i) = 0 := by
    simp [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hnum,
      padicValNat.eq_zero_of_not_dvd hden]
  have hneq := Int.cast_ne_zero (α := ℚ) |>.mpr (denom_ne ha hb i)
  unfold weights
  rw [padicValRat.div (mul_ne_zero (hu i) hneq) (Int.cast_ne_zero.mpr ha'),
    padicValRat.mul (hu i) hneq, hv, padicValRat.of_int, padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd w.a_unit]
  simp

/-- At a witness index past the prefix, only prime divisors of the
top polynomial evaluation must be removed. -/
theorem explicit_exclusions_after_tail
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hD : 0 < D)
    (hu : ∀ i, u i ≠ 0) (he : HasTail a b A D J r u)
    (hk₀ : specialNumerator A a b ≠ 0)
    (hn : 1 ≤ n) (hD' : D ≤ n) (hJn : J ≤ n)
    (hk : (specialNumerator A a b).natAbs ≤ n)
    (hA : (A.natDegree + 1) * height A ≤ n)
    (hpre : ∀ i < J, (u i).num.natAbs ≤ n ∧ (u i).den ≤ n) :
    ∃ E : Finset ℕ, E.card ≤ A.natDegree ∧
      ∀ p j, p ∉ E → J ≤ j → Witness a b n p j → GoodWeights n p j (weights a b u) := by
  let M := (A.eval (n : ℤ)).natAbs
  have hm : M ≠ 0 := Int.natAbs_ne_zero.mpr (tail_ne hu he hJn)
  let E := M.primeFactors.filter fun p ↦ n < p
  have hp (p : ℕ) (hp : p ∈ E) : p.Prime ∧ n < p :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have hc : E.card ≤ A.natDegree := by
    refine le_trans ?_ (lost_primes hm (top_eval_bound (height_bound A) hA hn) E hp)
    apply card_le_card
    exact fun p hp ↦ mem_filter.mpr ⟨hp, Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1⟩
  refine ⟨E, hc, ?_⟩
  intro p j hout hJj w
  have htail := fun i (hi : J ≤ i) (hi' : i ≤ n) ↦ tail_val w ha hb hD hD' hu he hi hi'
  have hinit := fun i (hi : i < J) ↦ prefix_val_formula w ha hb hu hpre hi
  constructor
  · intro i hi
    rcases lt_or_ge i J with hi' | hi'
    · rw [hinit i hi']
      exact Int.natCast_nonneg _
    · rw [htail i hi' hi]
      exact Int.natCast_nonneg _
  · intro i hi
    have hil : i ≤ n := by have := w.le; rcases hi with rfl | rfl | rfl <;> omega
    rcases lt_or_ge i J with hi' | hi'
    · rw [hinit i hi', padicValInt.eq_zero_of_not_dvd (w.not_dvd hil (by omega))]
      rfl
    rw [htail i hi' hil]
    suffices ¬(p : ℤ) ∣ A.eval (i : ℤ) by rw [padicValInt.eq_zero_of_not_dvd this]; rfl
    rcases hi with rfl | rfl | rfl
    · rw [Int.natCast_dvd]
      apply Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (tail_ne hu he hi'))
      apply lt_of_le_of_lt _ w.large
      rw [Nat.cast_zero, ← coeff_zero_eq_eval_zero]
      exact (height_bound A 0 (Nat.zero_le _)).trans
        ((Nat.le_mul_of_pos_left _ (by positivity : 0 < A.natDegree + 1)).trans hA)
    · exact not_dvd_special w hk hk₀
    · intro hd
      exact hout (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨w.prime, Int.natCast_dvd.mp hd, hm⟩, w.large⟩)

variable (F : Type*) [Field F] [NumberField F]

/-- An elementary explicit bound with linear dependence on the prefix
length, independent of the reduced denominator multiplying that length. -/
noncomputable def tailThreshold (a : ℤ) (b : ℕ) (A : ℤ[X]) (D J : ℕ) (u : ℕ → ℚ) : ℕ :=
  max (bound a b 0) (max (ramificationBound F) (max D (max (100 * J)
    (max (specialNumerator A a b).natAbs (max ((A.natDegree + 2) ^ 2)
      (max ((A.natDegree + 1) * height A) (prefixHeight u J)))))))

/-- Effective polynomial-tail Galois groups with the improved linear
prefix bound, for every reduced denominator at least two. -/
theorem group_at_tailThreshold
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hD : 0 < D)
    (hu : ∀ i, u i ≠ 0) (he : HasTail a b A D J r u)
    (hk₀ : specialNumerator A a b ≠ 0)
    (hn : tailThreshold F a b A D J u ≤ n) :
    let g := (∑ i ∈ range (n + 1), monomial i (u i)).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  simp only [tailThreshold, max_le_iff] at hn
  obtain ⟨hl, hF, hD', hJ, hk, hd, hm, hpre⟩ := hn
  have hr : UnramifiedAbove F n :=
    fun p hp hpn ↦ (ramificationBound_spec F).2 p hp (hF.trans_lt hpn)
  have hpre' (i : ℕ) (hi : i < J) : (u i).num.natAbs ≤ n ∧ (u i).den ≤ n :=
    max_le_iff.mp ((le_sup (f := fun i ↦ max (u i).num.natAbs (u i).den)
      (mem_range.mpr hi)).trans hpre)
  obtain ⟨E, hE, hw⟩ := explicit_exclusions_after_tail ha hb hD hu he hk₀
    (by unfold bound at hl; omega) hD' (by omega) hk hm hpre'
  have hc : E.card + 2 ≤ n.sqrt :=
    (Nat.add_le_add_right hE 2).trans (Nat.le_sqrt'.mpr hd)
  have hu' := fun i (_ : i ≤ n) ↦ weights_ne ha hb hu i
  rw [← row_weights ha hb n]
  exact group_of_card_after_tail F ha hb hl hr hu' hJ hc (fun p j _ ↦ hw p j)

/-- The general appendix maximum for polynomial weights. The numerical
inequalities list exactly the additional quantities inserted into `H`;
the base exponential threshold is the one already proved in the project. -/
theorem group_at_appendix_bound
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hD : 0 < D)
    (hu : ∀ i, u i ≠ 0) (he : HasTail a b A D J r u)
    (hk₀ : specialNumerator A a b ≠ 0)
    (hn : threshold F a b 0 ≤ n)
    (hJ : 100 * J ≤ n) (hD' : 100 * D ≤ n)
    (hk : 100 * (specialNumerator A a b).natAbs ≤ n)
    (hd : 100 * (A.natDegree + 2) ^ 2 ≤ n)
    (hm : 100 * ((A.natDegree + 1) * height A) ≤ n)
    (hpre : 100 * prefixHeight u J ≤ n) :
    let g := (∑ i ∈ range (n + 1), monomial i (u i)).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  obtain ⟨hl, hF⟩ := threshold_spec F hb le_rfl hn
  have hF' := ramificationBound_le F (by unfold bound at hl; omega : 1 ≤ n) hF
  have hl' : bound a b 0 ≤ n := by simpa using hl
  apply group_at_tailThreshold F ha hb hD hu he hk₀
  unfold tailThreshold
  omega

end TaylorGalois.Reciprocal.PolynomialWeights

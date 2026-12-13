import TaylorGalois.AlphabetFields
import TaylorGalois.FourierLaw
import TaylorGalois.SekiTransfer
import TaylorGalois.PrescribeReverse
import Mathlib.Probability.ProductMeasure

/-!
# The bounded-alphabet theorem from the four-prime random-polynomial estimate

The harmonic summability, Baire category, cyclotomic, number-field and Fourier
arguments are formal proofs. The only external input to the assembled result
is the one-degree probability estimate on monic polynomials, formulated as
'FourPrimeEstimate'. It is a hypothesis, not an axiom of the development.
-/

noncomputable section
namespace TaylorGalois.Alphabet
open Polynomial Filter Topology MeasureTheory Fourier26
open scoped Classical ENNReal

variable {L : ℕ} [NeZero L]

/-- The coefficient distribution, indexed by the letter minus one. -/
def distribution (p : Fin L → ℝ) : Measure (Fin L) :=
  Measure.sum fun i => ENNReal.ofReal (p i) • Measure.dirac i

def iid (p : Fin L → ℝ) : Measure (Word L) :=
  Measure.infinitePi (fun _ : ℕ => distribution p)

omit [NeZero L] in
theorem distribution_prob {p : Fin L → ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) :
    IsProbabilityMeasure (distribution p) := by
  constructor
  rw [distribution, Measure.sum_apply_of_countable, tsum_fintype]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hp i).le), hs, ENNReal.ofReal_one]

omit [NeZero L] in
theorem distribution_singleton (p : Fin L → ℝ) (j : Fin L) :
    distribution p {j} = ENNReal.ofReal (p j) := by
  simp [distribution, Set.indicator_apply]

omit [NeZero L] in
theorem iid_full_support {p : Fin L → ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) :
    (iid p).IsOpenPosMeasure := by
  let := distribution_prob hp hs
  constructor
  rintro U ho ⟨w,hw⟩
  obtain ⟨I,u,hi,hU⟩ := isOpen_pi_iff.mp ho w hw
  have hsub : (I : Set ℕ).pi (fun i => {w i}) ⊆ U :=
    (Set.pi_mono (fun i hi' => Set.singleton_subset_iff.mpr (hi i hi').2)).trans hU
  apply ne_of_gt
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [iid, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp_rw [distribution_singleton]
  exact bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr
    fun i _ => ENNReal.ofReal_ne_zero_iff.mpr (hp (w i)))

/-- The polynomial with the deterministic monic coefficient at the top. -/
def monicRow (w : Word L) (n : ℕ) := (row ℚ w n).reverse

theorem monicRow_spec (w : Word L) (n : ℕ) :
    (monicRow w n).Monic ∧ (monicRow w n).natDegree = n ∧
    ∀ i < n, (monicRow w n).coeff i = ((w (n-i-1)).val+1 : ℚ) := by
  have htop : (monicRow w n).coeff n = 1 := by
    rw [monicRow, coeff_reverse, degree_row, revAt_le le_rfl, Nat.sub_self, coeff_row]
    simp [letter]
  have hdeg : (monicRow w n).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero
      ((reverse_natDegree_le _).trans_eq (degree_row ℚ w n)) (htop ▸ one_ne_zero)
  refine ⟨?_,hdeg,?_⟩
  · rwa [Monic, leadingCoeff, hdeg]
  intro i hi
  rw [monicRow, coeff_reverse, degree_row, revAt_le hi.le, coeff_row, if_pos (by omega)]
  simp [letter,show n-i ≠ 0 by omega]

private theorem good_witness {f : ℚ[X]} (hn : 8 ≤ f.natDegree) :
    Means.symmetric f ∨ Means.alternating f ↔ Means.witness f := by
  obtain ⟨hs,ha⟩ := Means.labels f hn
  rw [hs,ha,← and_or_left]
  exact and_iff_left (or_comm.mp (Classical.em _))

theorem reversal (w : Word L) {n : ℕ} (hn : 8 ≤ n) :
    n ∈ Means.O (row ℚ w) ↔ n ∈ Means.O (monicRow w) := by
  have hdeg := (monicRow_spec w n).2.1
  have hi : Irreducible (row ℚ w n) ↔ Irreducible (monicRow w n) := by
    refine ⟨fun h => Prescription.Specialization.irreducible_reverse h (by simp [coeff_row,letter]),
      fun h => ?_⟩
    have he : (monicRow w n).reverse = row ℚ w n := by
      rw [reverse, hdeg, monicRow, reverse, degree_row, reflect_reflect]
    rw [← he]
    apply Prescription.Specialization.irreducible_reverse h
    rw [monicRow, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < (row ℚ w n).natDegree by rw [degree_row]; omega))
  have hw : Means.witness (row ℚ w n) ↔ Means.witness (monicRow w n) := by
    unfold Means.witness
    rw [degree_row, hdeg, hi, monicRow, Transfer.card_Gal_reverse]
  change ¬ (Means.symmetric (row ℚ w n) ∨ Means.alternating (row ℚ w n)) ↔
    ¬ (Means.symmetric (monicRow w n) ∨ Means.alternating (monicRow w n))
  rw [good_witness (by rwa [degree_row]), good_witness (by rwa [hdeg]), hw]

/-- One-degree estimate for the reversed polynomials. -/
def MonicEstimate (p : Fin L → ℝ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ n : ℕ, 8 ≤ n →
    (iid p {w | n ∈ Means.O (monicRow w)}).toReal ≤ K / (n : ℝ)^c

/-- The specialization of Bary-Soroker, Koukoulopoulos and Kozma,
Theorem 8, at the product 2·3·5·7. -/
def FourPrimeEstimate (L : ℕ) [NeZero L] : Prop :=
  ∀ p : Fin L → ℝ, (∀ j, 0 < p j) → ∑ j, p j = 1 → FourierTest p → MonicEstimate p

theorem power_of_monic {p : Fin L → ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (h : MonicEstimate p) : PowerBound (iid p) := by
  let := distribution_prob hp hs
  let : IsProbabilityMeasure (iid p) := by unfold iid; infer_instance
  obtain ⟨c,K,hc,hK,H⟩ := h
  refine ⟨c,K+8^c,hc,by positivity,fun n hn => ?_⟩
  by_cases h₈ : 8 ≤ n
  · have he : {w : Word L | n ∈ Means.O (row ℚ w)} = {w | n ∈ Means.O (monicRow w)} :=
      Set.ext (fun w => reversal w h₈)
    rw [he]
    exact (H n h₈).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
  · have h₁ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    apply le_trans (b := (1:ℝ))
    · simpa using (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := iid p) (s := {w | n ∈ Means.O (row ℚ w)})))
    rw [one_le_div (by positivity)]
    exact (Real.rpow_le_rpow h₁.le (by exact_mod_cast (by omega : n ≤ 8)) hc.le).trans
      (le_add_of_nonneg_left hK)



omit [NeZero L] in
/-- This lemma takes a finite prefix in the form of the first m entries
of an arbitrary word. -/
theorem extend_of_dense {P : Word L → Prop} (h : Dense {w | P w})
    (w : Word L) (m : ℕ) : ∃ v : Word L, (∀ i < m, v i = w i) ∧ P v := by
  let U := (↑(Finset.range m) : Set ℕ).pi fun i => {w i}
  have ho : IsOpen U := isOpen_set_pi (Finset.finite_toSet _) fun _ _ => isOpen_discrete _
  obtain ⟨v,hv,hv'⟩ := h.exists_mem_open ho ⟨w,fun _ _ => rfl⟩
  exact ⟨v,fun i hi => hv' i (Finset.mem_range.mpr hi),hv⟩

/-- Both sides of the category versus probability conclusion for a specified
positive law. For the uniform law, this theorem takes the uniform monic
estimate of Bary-Soroker, Koukoulopoulos and Kozma as its input. -/
theorem proposition_of_monic (F : Type*) [Field F] [NumberField F]
    {p : Fin L → ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (h : MonicEstimate p) :
    IsProbabilityMeasure (iid p) ∧ (iid p).IsOpenPosMeasure ∧
    (∀ᵐ w ∂iid p, Tendsto (rate F w) atTop (𝓝 0)) ∧
    Dense {w : Word L | oscillates F w} ∧ IsGδ {w : Word L | oscillates F w} := by
  let _ := distribution_prob hp hs
  let hprob : IsProbabilityMeasure (iid p) := by unfold iid; infer_instance
  let hopen := iid_full_support hp hs
  exact ⟨hprob,hopen,proposition_of_powerBound F (iid p) (power_of_monic hp hs h)⟩

/-- Proposition 2.12, category and measure assertions at L ≥ 26, conditional
only on the displayed four-prime estimate. The same sequences work in every
number field by 'oscillates_iff' and 'zero_iff'. -/
theorem proposition_2_12 (F : Type*) [Field F] [NumberField F]
    (hL : 26 ≤ L) (h : FourPrimeEstimate L) :
    (∀ w : Word L, (series w).radius = 1) ∧
    Dense {w : Word L | oscillates F w} ∧ IsGδ {w : Word L | oscillates F w} ∧
    (∀ (w : Word L) (m : ℕ), ∃ v : Word L, (∀ i < m, v i = w i) ∧ oscillates F v) ∧
    ∃ p : Fin L → ℝ, (∀ j, 0 < p j) ∧ (∑ j, p j) = 1 ∧ FourierTest p ∧
      IsProbabilityMeasure (iid p) ∧ (iid p).IsOpenPosMeasure ∧
      ∀ᵐ w ∂iid p, Tendsto (rate F w) atTop (𝓝 0) := by
  obtain ⟨p,hp,hs,hf⟩ := exists_law hL
  obtain ⟨hi,ho,ha,hd,hg⟩ := proposition_of_monic F hp hs (h p hp hs hf)
  exact ⟨series_radius,hd,hg,extend_of_dense hd,p,hp,hs,hf,hi,ho,ha⟩

/-- Specialization of the uniform estimate in Theorems 1(a) and 6 of
Bary-Soroker, Koukoulopoulos and Kozma. -/
def UniformEstimate : Prop :=
  ∀ L : ℕ, ∀ [NeZero L], 35 ≤ L → MonicEstimate (fun _ : Fin L => (L:ℝ)⁻¹)

theorem uniform_ae_zero (F : Type*) [Field F] [NumberField F]
    (hL : 35 ≤ L) (h : UniformEstimate) :
    ∀ᵐ w ∂iid (fun _ : Fin L => (L:ℝ)⁻¹), Tendsto (rate F w) atTop (𝓝 0) := by
  have hp (i : Fin L) : 0 < (L:ℝ)⁻¹ := by positivity
  have hs : (∑ _ : Fin L, (L:ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_inv_cancel₀ (by positivity)]
  exact (proposition_of_monic F hp hs (h L hL)).2.2.1

end TaylorGalois.Alphabet

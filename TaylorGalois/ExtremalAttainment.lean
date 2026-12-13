import TaylorGalois.SieveMain

/-!
# Attainment of the square-root constant

Use the signed binomial array inside the reciprocal-row model itself.
The count of its nonsymmetric degrees has a bounded remainder with
the same coefficient as the binomial section. The comparison between
the permutation groups is made in a common algebraic closure.
-/

namespace TaylorGalois.Extremal
open Polynomial Filter Topology Central Reciprocal Binomial Binomial.CountField
open scoped Classical

variable (F : Type*) [Field F] [NumberField F] {a : ℤ} {b : ℕ} {C : ℝ}

/-- The nonsymmetric event in the row model, with the exact convention
of Theorem B. -/
def rowBad (a : ℤ) (b : ℕ) (u : ℕ → ℕ → ℚ) (n : ℕ) : Prop :=
  image (sectionRow F a b u n) ≠ ⊤

/-- The same array is admissible for every nonnegative shift. -/
theorem multiplier_admissible (hC : 0 ≤ C) : Reciprocal.Admissible C multiplier := by
  intro n _
  refine ⟨fun _ h => multiplier_ne_zero h, ?_⟩
  intro p hp hpn i hi
  exact multiplier_unit hp (by exact_mod_cast (show (n:ℝ) < p by linarith)) hi

private theorem same_top {K E : Type*} [Field K] [Field E] [Algebra K E]
    (f : K[X]) [h : Fact ((f.map (algebraMap K E)).Splits)] (hs : f.Separable) :
    image f = ⊤ ↔ (Gal.galActionHom f E).range = ⊤ := by
  have he : Nat.card (Gal.galActionHom f E).range = Nat.card f.Gal :=
    (Nat.card_congr (MonoidHom.ofInjective (Gal.galActionHom_injective f E)).toEquiv).symm
  have h₁ : Nat.card (f.rootSet E) = f.natDegree := by
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hs h.out]
  have h₂ : Nat.card (f.rootSet f.SplittingField) = f.natDegree := by
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hs (SplittingField.splits f)]
  rw [← Subgroup.card_eq_iff_eq_top,← Subgroup.card_eq_iff_eq_top,card_image,he,
    Nat.card_perm,Nat.card_perm,h₁,h₂]

theorem rowBad_multiplier_iff (ha : a.natAbs.Coprime b) (hb : 2 ≤ b)
    {n : ℕ} (hn : PrimeSupply.threshold F a b 0 ≤ n) :
    rowBad F a b multiplier n ↔ exceptional F a b n := by
  have hs := admissible_rat F (by omega : b ≠ 0) (PrimeSupply.nonintegral ha hb)
  let s := (a:F)/b
  let E := AlgebraicClosure F
  let : Fact (((T s n).map (algebraMap F E)).Splits) := ⟨IsAlgClosed.splits _⟩
  let : Fact (((B s n).map (algebraMap F E)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hi := (group_at_threshold F ha hb hn).1
  have ht := ((irreducible_B_iff hs n).mp hi).separable
  apply not_congr
  exact (Iff.of_eq (congrArg (fun f : F[X] => image f = ⊤)
    (T_rat_map F a (by omega : b ≠ 0) n).symm)).trans
    ((same_top (E := E) _ ht).trans ((gal_B_transfer E hs n).2.trans
      (same_top (E := E) _ (separable_B hs n)).symm))

/-- Unconditional attainment, including the bounded remainder. -/
theorem multiplier_sqrtCount (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    SqrtCount (rowBad F a b multiplier) (constant F a b) := by
  apply (sqrtCount_exceptional ha hb (lowerBound F ha hb)).congr
  filter_upwards [eventually_ge_atTop (PrimeSupply.threshold F a b 0)] with n hn
  exact (rowBad_multiplier_iff F ha hb hn).symm

/-- Normalization at a real cutoff, matching the limsup in the paper. -/
noncomputable def rate (P : ℕ → Prop) (X : ℝ) : ℝ :=
  (count P ⌊X⌋₊ : ℝ) / √X

theorem rate_limit {P : ℕ → Prop} {c : ℝ} (hc : SqrtCount P c) :
    Tendsto (rate P) atTop (𝓝 c) := by
  obtain ⟨D,hD⟩ := hc.isBigO_real.bound
  have hd := (tendsto_const_nhds (x := D)).div_atTop Real.tendsto_sqrt_atTop
  have hl := (tendsto_const_nhds (x := c)).sub hd
  have hu := (tendsto_const_nhds (x := c)).add hd
  rw [sub_zero] at hl
  rw [add_zero] at hu
  have hb : ∀ᶠ x : ℝ in atTop, c - D / √x ≤ rate P x ∧ rate P x ≤ c + D / √x := by
    filter_upwards [hD,eventually_gt_atTop 0] with x hx hx'
    simp only [Real.norm_eq_abs,abs_one,mul_one,abs_le] at hx
    have hs := Real.sqrt_pos.mpr hx'
    rw [rate,le_div_iff₀ hs,div_le_iff₀ hs,sub_mul,add_mul,div_mul_cancel₀ _ hs.ne']
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

/-- The signed binomial array realizes the full asymptotic limit. -/
theorem multiplier_limit (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    Tendsto (rate (rowBad F a b multiplier)) atTop (𝓝 (constant F a b)) :=
  rate_limit (multiplier_sqrtCount F ha hb)

/-- The comparison cost counts degrees exceptional only on the row side. -/
def excess (F E : Type*) [Field F] [NumberField F] [Field E] (a : ℤ) (b : ℕ)
    (u : ℕ → ℕ → ℚ) (n : ℕ) : Prop :=
  rowBad F a b u n ∧ ¬exceptional E a b n

theorem rate_le_add (E : Type*) [Field E] (u : ℕ → ℕ → ℚ) (X : ℝ) :
    rate (rowBad F a b u) X ≤ rate (exceptional E a b) X + rate (excess F E a b u) X := by
  have hcard (N : ℕ) : count (rowBad F a b u) N ≤
      count (exceptional E a b) N + count (excess F E a b u) N := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro n hn
    obtain ⟨hin,hx⟩ := Finset.mem_filter.mp hn
    by_cases h : exceptional E a b n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hin,hx,h⟩)
  unfold rate
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard ⌊X⌋₊) (Real.sqrt_nonneg _)

/-- The binomial coefficient is an upper bound as soon as the extra
degrees are negligible on the square-root scale. -/
theorem limsup_le (E : Type*) [Field E] [NumberField E]
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) {u : ℕ → ℕ → ℚ}
    (he : Tendsto (rate (excess F E a b u)) atTop (𝓝 0)) :
    limsup (rate (rowBad F a b u)) atTop ≤ constant E a b := by
  have ht := (rate_limit (sqrtCount_exceptional ha hb (lowerBound E ha hb))).add he
  rw [add_zero] at ht
  have hnn : ∀ᶠ X in atTop, 0 ≤ rate (rowBad F a b u) X :=
    Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  refine le_trans ?_ ht.limsup_eq.le
  exact limsup_le_limsup (Eventually.of_forall (rate_le_add F E u))
    (isBoundedUnder_of_eventually_ge hnn).isCoboundedUnder_le ht.isBoundedUnder_le

/-- The set of upper limits as the entire triangular array varies. -/
def upperLimits (a : ℤ) (b : ℕ) (C : ℝ) : Set ℝ :=
  {z | ∃ u, Reciprocal.Admissible C u ∧ limsup (rate (rowBad F a b u)) atTop = z}

/-- The leading coefficient is itself attained, with no analytic
comparison assumption. -/
theorem constant_mem (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) :
    constant F a b ∈ upperLimits F a b C :=
  ⟨multiplier,multiplier_admissible hC,(multiplier_limit F ha hb).limsup_eq⟩

theorem greatest_of_negligible (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C)
    (he : ∀ u, Reciprocal.Admissible C u →
      Tendsto (rate (excess F F a b u)) atTop (𝓝 0)) :
    IsGreatest (upperLimits F a b C) (constant F a b) := by
  refine ⟨constant_mem F ha hb hC, ?_⟩
  rintro z ⟨u,hu,rfl⟩
  exact limsup_le F F ha hb (he u hu)

end TaylorGalois.Extremal
